//! The SQL interpretation of a [`Plan`]: a temporary table per shared
//! relation, then one query with a branch per check.
//!
//! A relation's columns follow its [`Sort`], each term spread over the five
//! columns of [`crate::validator::sql::term`]: `f_*` for the focus, `v_*` for
//! the value, `p` for a triple's predicate and `path` for a row's path
//! override. A relation several consumers read is a `CREATE TEMPORARY TABLE`,
//! written and computed once (rudof#6), and a relation read once is the
//! subquery that reads it; the query is `SELECT <check 0's rows> UNION ALL
//! SELECT <check 1's rows> …` over them.
//!
//! Tables and not CTEs because an engine plans a table from its statistics
//! and a CTE blind: on the Health-RI profile DuckDB turns the `EXISTS` over
//! materialized CTEs into cross products and spills past 20 GB at 395,000
//! triples, where the same relations as tables take 3.5 s and 0.5 GB. One
//! statement also cost a second or more of optimizer time per schema.
//!
//! The algebra's predicates are two-valued (a row passes a filter only when
//! its predicate is true), and SQL's are three-valued: every test that can be
//! `NULL` (an incomparable comparison, a regular expression on a `NULL`) is
//! read through [`known_true`] before anything negates it.

use crate::algebra::{Check, CmpOp, Col, Expr as AExpr, Key, Kind, Op, Plan, Pred, RelId, Sort};
use crate::validator::sql::SqlCompileError;
use crate::validator::sql::ast::{
    SelectBuilder, and, and_all, balanced, boolean, case, col, compare, count_star, cte, cte_ref, derived, eq, exists,
    function, is_not_null, item, join, known_true, left_join, not, not_eq, null, number, one_of, or, or_all, query,
    string, union, union_all_of, with,
};
use crate::validator::sql::dialect::Dialect;
use crate::validator::sql::reach::Reaches;
use crate::validator::sql::term::{BLANK, EncodedTerm, IRI, LITERAL, TRIPLE, TermExpr, compare_terms, well_formed_for};
use crate::validator::sql::triples::{PREDICATE_COLUMN, Triples};
use rudof_rdf::rdf_core::vocabs::RdfVocab;
use sqlparser::ast::{BinaryOperator, Expr, Query, SelectItem, SetExpr, TableFactor};
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};

/// The deepest a statement nests the subqueries of inline relations: a
/// longer chain is cut into tables, as a parser recurses once per level.
const NESTING: usize = 16;

/// The column of a rows relation that overrides the result path (`sh:closed`).
const PATH_COLUMN: &str = "path";

/// The public names of the plan's columns, in order: the index of the check
/// a row belongs to, the focus term, the value term and the path override.
pub const RESULT_COLUMNS: [&str; 10] = [
    "check",
    "focus_kind",
    "focus_value",
    "focus_datatype",
    "focus_lang",
    "value_kind",
    "value_value",
    "value_datatype",
    "value_lang",
    "path",
];

/// The columns of a relation of `sort`, read under `alias`.
fn items(sort: Sort, alias: &str) -> Vec<SelectItem> {
    let f = TermExpr::columns(alias, "f");
    let v = TermExpr::columns(alias, "v");
    match sort {
        Sort::Nodes => f.items("f"),
        Sort::Pairs => pair(&f, &v),
        Sort::Rows => row(&f, &v, col(alias, PATH_COLUMN)),
        Sort::Triples => triple(&f, col(alias, PREDICATE_COLUMN), &v),
    }
}

fn pair(f: &TermExpr, v: &TermExpr) -> Vec<SelectItem> {
    let mut out = f.items("f");
    out.extend(v.items("v"));
    out
}

fn row(f: &TermExpr, v: &TermExpr, path: Expr) -> Vec<SelectItem> {
    let mut out = pair(f, v);
    out.push(item(path, PATH_COLUMN));
    out
}

fn triple(s: &TermExpr, p: Expr, o: &TermExpr) -> Vec<SelectItem> {
    let mut out = s.items("f");
    out.push(item(p, PREDICATE_COLUMN));
    out.extend(o.items("v"));
    out
}

/// A relation of `sort` with no rows.
fn empty(sort: Sort) -> Query {
    let none = TermExpr::constant(&EncodedTerm::default());
    let projection = match sort {
        Sort::Nodes => none.items("f"),
        Sort::Pairs => pair(&none, &none),
        Sort::Rows => row(&none, &TermExpr::null(), null()),
        Sort::Triples => triple(&none, string(""), &none),
    };
    SelectBuilder::new(projection).filter(boolean(false)).into_query()
}

/// The statement of a plan with no checks: the result columns, and no row.
fn no_results() -> SetExpr {
    let projection = RESULT_COLUMNS.iter().map(|c| item(null(), c)).collect();
    SelectBuilder::new(projection).filter(boolean(false)).into_set_expr()
}

fn one() -> Vec<SelectItem> {
    vec![SelectItem::UnnamedExpr(number(1))]
}

fn binary(op: CmpOp) -> BinaryOperator {
    match op {
        CmpOp::Lt => BinaryOperator::Lt,
        CmpOp::LtEq => BinaryOperator::LtEq,
        CmpOp::Gt => BinaryOperator::Gt,
        CmpOp::GtEq => BinaryOperator::GtEq,
    }
}

fn kind(k: Kind) -> &'static str {
    match k {
        Kind::Iri => IRI,
        Kind::Blank => BLANK,
        Kind::Literal => LITERAL,
        Kind::TripleTerm => TRIPLE,
    }
}

/// Renders the relations of one plan over one triples relation, for one dialect.
pub(crate) struct Renderer<'a, D: ?Sized> {
    plan: &'a Plan,
    triples: &'a Triples,
    dialect: &'a D,
    /// Whether each relation is a table of the script, read by name.
    named: Vec<bool>,
    /// The body of each relation read once, until its reader takes it.
    inline: Vec<Cell<Option<Query>>>,
    /// This script's number, in its tables' names: two scripts on one
    /// connection (a validation that overlaps another, or one whose teardown
    /// never ran) never meet on a table.
    run: u64,
    /// The columns a predicate being rendered reads a node's text of, `(alias, prefix)`: each is
    /// one join of the dictionary under [`spelling`], added by [`Self::filter`], where a scalar
    /// lookup per mention made the engine scan the dictionary once for each (forty-five times in
    /// one `sh:minInclusive` of the UniProt shapes, every vertex table each time).
    /// `None` outside a filter, where a node is spelled by a lookup.
    spelled: RefCell<Option<BTreeSet<(String, String)>>>,
    /// Over a mapping, the vertex types each relation's nodes can come from: a node's text is
    /// read from those types' subjects only.
    reaches: Option<Reaches<'a>>,
    /// The relations of the filter being rendered, by alias: what a class membership in its
    /// predicate is tested among ([`Self::member_among`]). Empty outside a filter.
    sources: RefCell<Vec<(String, TableFactor, RelId)>>,
}

/// The alias of the dictionary's join that spells the node in `alias`'s `prefix` columns.
fn spelling(alias: &str, prefix: &str) -> String {
    format!("{alias}_{prefix}_text")
}

/// The number of the next script; one counter for the process, so every
/// script on a connection the process holds is named apart.
static RUNS: AtomicU64 = AtomicU64::new(0);

impl<'a, D> Renderer<'a, D>
where
    D: Dialect + ?Sized,
{
    pub(crate) fn new(plan: &'a Plan, triples: &'a Triples, dialect: &'a D) -> Self {
        Self {
            plan,
            triples,
            dialect,
            named: vec![false; plan.len()],
            inline: (0..plan.len()).map(|_| Cell::new(None)).collect(),
            run: RUNS.fetch_add(1, Ordering::Relaxed),
            spelled: RefCell::default(),
            reaches: triples.mapping().map(|m| Reaches::new(plan, m)),
            sources: RefCell::default(),
        }
    }

    /// The table of a shared relation, under a prefix of its own so that it
    /// does not shadow a host table, and this script's number.
    fn name(&self, id: RelId) -> String {
        format!("shacl_{}_{id}", self.run)
    }

    /// The tables of the script: every relation `roots` reach that more than
    /// one consumer reads (or that reads itself, a closure) as a temporary
    /// table, inputs first, each with its name. Every other relation is
    /// inline, as the one subquery that reads it; a root is read once, by the
    /// query of [`Self::checks`], [`Self::fragment`] or [`Self::subjects`].
    pub(crate) fn tables(&mut self, roots: &[RelId]) -> Result<Vec<(String, Query)>, SqlCompileError> {
        let reached = self.plan.reached(roots);
        let mut readers = vec![0usize; self.plan.len()];
        for id in reached
            .iter()
            .flat_map(|id| self.plan.op(*id).inputs())
            .chain(roots.iter().copied())
        {
            readers[id.index()] += 1;
        }
        // Over a mapping, a predicate that only restrictions read is no table: each reads the
        // maps of its own nodes' vertex types, joined to those nodes, and never the predicate
        // whole. As one table, a Shape Fragment's `rdf:type`, which every class walk restricts,
        // was the type of each of the human proteome's 8 M vertices, 1 GB. *What would reverse
        // it:* a restriction that reads every map of a predicate many times over.
        //
        // Such a restriction reads its nodes twice: their ids bound the maps it reads, and the
        // pairs read are joined to them ([`Self::relation`]). So its nodes are a table, read
        // once by each, where inline they were one subquery that only the first could take.
        let mut restricted = vec![0usize; self.plan.len()];
        if self.reaches.is_some() {
            for id in &reached {
                if let Op::Restrict { pairs, nodes } = self.plan.op(*id)
                    && matches!(self.plan.op(*pairs), Op::Predicate(_))
                {
                    restricted[pairs.index()] += 1;
                    readers[nodes.index()] += 1;
                }
            }
        }
        // How deep each inline relation nests the subqueries it reads; a
        // relation that would nest deeper than `NESTING` is a table instead.
        let mut depth = vec![0usize; self.plan.len()];
        for id in &reached {
            // A class extent is a table even when one consumer reads it: inline, it is the
            // subclass closure and every `rdf:type` of the graph, and a consumer that reads it
            // under `EXISTS` (`sh:class` inside `sh:or`) has DuckDB rebuild it per branch. On the
            // human Swiss-Prot proteome (32.5 M triples) the inline form ran DuckDB-wasm out of its
            // 4 GB; as tables the report query peaks near 250 MB. *What would reverse it:* a
            // compilation that reads class membership from the storage (a GraphAr vertex type is
            // a class) instead of from `rdf:type` triples, which makes the extent cheap inline.
            let named = (readers[id.index()] > 1 && restricted[id.index()] < readers[id.index()])
                || matches!(self.plan.op(*id), Op::Closure { .. } | Op::Class(_));
            let nested = 1 + self
                .plan
                .op(*id)
                .inputs()
                .iter()
                .map(|input| depth[input.index()])
                .max()
                .unwrap_or(0);
            self.named[id.index()] = named || nested > NESTING;
            depth[id.index()] = if self.named[id.index()] { 0 } else { nested };
        }
        // Over a mapping, a class extent that only membership tests of a row's own nodes read is
        // no table: each test reads the instances among its own nodes ([`Self::member_among`]).
        let mut whole = vec![false; self.plan.len()];
        if self.reaches.is_some() {
            for root in roots {
                whole[root.index()] = true;
            }
            for id in &reached {
                let op = self.plan.op(*id);
                let mut read = Vec::new();
                if let Some(pred) = op_pred(op) {
                    pred.relations(&mut read);
                }
                let mut tested = Vec::new();
                if let Some(pred) = op_pred(op) {
                    tested_by_column(pred, &mut tested);
                }
                for input in op.inputs() {
                    // An input the operator reads other than by a column's membership.
                    let by_pred = read.iter().filter(|r| **r == input).count();
                    let by_column = tested.iter().filter(|r| **r == input).count();
                    let direct = op.inputs().iter().filter(|r| **r == input).count() - by_pred;
                    if direct > 0 || by_pred > by_column {
                        whole[input.index()] = true;
                    }
                }
            }
        }
        // Inputs before their readers (the plan's ids are a topological
        // order), each body built once and without recursion.
        let mut tables = Vec::new();
        for id in &reached {
            if self.reaches.is_some() && matches!(self.plan.op(*id), Op::Class(_)) && !whole[id.index()] {
                continue;
            }
            let body = self.relation(*id)?;
            if self.named[id.index()] {
                // A closure reads itself: the recursive CTE of its own table.
                let body = match self.plan.op(*id) {
                    Op::Closure { .. } => with(
                        vec![cte(&self.name(*id), body)],
                        true,
                        SelectBuilder::new(items(self.plan.sort(*id), "c"))
                            .from(cte_ref(&self.name(*id), "c"))
                            .into_query(),
                    ),
                    _ => body,
                };
                tables.push((self.name(*id), body));
            } else {
                *self.inline[id.index()].get_mut() = Some(body);
            }
        }
        Ok(tables)
    }

    /// The query of the rows of every check under the public
    /// [`RESULT_COLUMNS`], tagged with the check's index, as one `UNION ALL`; and the tables the
    /// script creates for it first.
    ///
    /// Where nodes are ids, each check's rows are a table of their own, and the report spells
    /// the nodes of those rows alone: the dictionary is read by a semi-join that the few ids of
    /// the results drive. Its join in one query of every check held the whole dictionary in
    /// memory for each (3.8 GB for the UniProt shapes on the human proteome, which then fit
    /// nowhere under 2 GB). What would reverse it: an engine that plans that join from the small
    /// side on its own.
    pub(crate) fn checks(&self, checks: &[Check]) -> Result<(Vec<(String, Query)>, Query), SqlCompileError> {
        let dictionary = self.triples.dictionary_factor("d").is_some();
        let mut tables = Vec::new();
        let mut selects = Vec::with_capacity(checks.len());
        for (index, check) in checks.iter().enumerate() {
            let f = TermExpr::columns("r", "f");
            let v = TermExpr::columns("r", "v");
            let mut projection = vec![item(string(&index.to_string()), RESULT_COLUMNS[0])];
            projection.extend(f.items("f"));
            projection.extend(v.items("v"));
            projection.push(item(col("r", PATH_COLUMN), RESULT_COLUMNS[9]));
            let select = SelectBuilder::new(projection).from(self.from(check.rows, "r")?);
            if dictionary {
                let name = format!("shacl_{}_check{index}", self.run);
                tables.push((name.clone(), select.into_query()));
                selects.push(SelectBuilder::new(vec![SelectItem::Wildcard(Default::default())])
                    .from(cte_ref(&name, "r"))
                    .into_set_expr());
            } else {
                selects.push(select.into_set_expr());
            }
        }
        let Some(rows) = union_all_of(selects, true) else {
            return Ok((tables, query(no_results())));
        };
        let (mut f, mut v) = (TermExpr::columns("r", "f"), TermExpr::columns("r", "v"));
        let mut joins = Vec::new();
        if dictionary {
            // The text of the nodes the rows hold, and of no other.
            let held = query(union(
                SelectBuilder::new(vec![item(col("r", "f_id"), "id")])
                    .from(derived(query(rows.clone()), "r"))
                    .into_set_expr(),
                SelectBuilder::new(vec![item(col("r", "v_id"), "id")])
                    .from(derived(query(rows.clone()), "r"))
                    .into_set_expr(),
                false,
            ));
            let text = format!("shacl_{}_text", self.run);
            // Of the vertex types the checks' nodes can come from ([`Reaches`]).
            let reach = self.reaches.as_ref().and_then(|reaches| {
                checks.iter().try_fold(BTreeSet::new(), |mut types, check| {
                    types.extend(reaches.of(check.rows, true)?);
                    types.extend(reaches.of(check.rows, false)?);
                    Some(types)
                })
            });
            let dictionary = match &reach {
                Some(types) => self.triples.dictionary_among(types, "d"),
                None => self.triples.dictionary_factor("d"),
            };
            let body = match self.triples.mapping() {
                // The ids a table of their own, which every vertex type's read tests its rows by.
                Some(m) => {
                    let ids = format!("shacl_{}_held", self.run);
                    tables.push((ids.clone(), held));
                    let parts = m.dictionary_at(&crate::validator::sql::mapping::Among {
                        ids: SelectBuilder::new(vec![item(col("h", "id"), "id")])
                            .from(cte_ref(&ids, "h"))
                            .into_query(),
                        types: reach.clone(),
                    })?;
                    let mut read = Vec::new();
                    for (k, part) in parts.into_iter().enumerate() {
                        let name = format!("shacl_{}_text{k}", self.run);
                        tables.push((name.clone(), part));
                        read.push(
                            SelectBuilder::new(vec![SelectItem::Wildcard(Default::default())])
                                .from(cte_ref(&name, "t"))
                                .into_set_expr(),
                        );
                    }
                    match union_all_of(read, true) {
                        Some(body) => query(body),
                        None => SelectBuilder::new(vec![item(number(0), "id"), item(string(""), "value")])
                            .filter(boolean(false))
                            .into_query(),
                    }
                },
                None => SelectBuilder::new(vec![item(col("d", "id"), "id"), item(col("d", "value"), "value")])
                    .from(dictionary.expect("checked"))
                    .filter(Expr::InSubquery {
                        expr: Box::new(col("d", "id")),
                        subquery: Box::new(held),
                        negated: false,
                    })
                    .into_query(),
            };
            tables.push((text.clone(), body));
            let spelled = |t: &TermExpr, d: &str| case(vec![(eq(t.id.clone(), number(0)), t.lex.clone())], col(d, "value"));
            f.lex = spelled(&f, "df");
            v.lex = spelled(&v, "dv");
            joins.push(left_join(cte_ref(&text, "df"), eq(col("df", "id"), col("r", "f_id"))));
            joins.push(left_join(cte_ref(&text, "dv"), eq(col("dv", "id"), col("r", "v_id"))));
        }
        let projection = vec![
            item(col("r", RESULT_COLUMNS[0]), RESULT_COLUMNS[0]),
            item(f.kind, RESULT_COLUMNS[1]),
            item(f.lex, RESULT_COLUMNS[2]),
            item(f.datatype, RESULT_COLUMNS[3]),
            item(f.lang, RESULT_COLUMNS[4]),
            item(v.kind, RESULT_COLUMNS[5]),
            item(v.lex, RESULT_COLUMNS[6]),
            item(v.datatype, RESULT_COLUMNS[7]),
            item(v.lang, RESULT_COLUMNS[8]),
            item(col("r", PATH_COLUMN), RESULT_COLUMNS[9]),
        ];
        let mut report = SelectBuilder::new(projection).from(derived(query(rows), "r"));
        for j in joins {
            report = report.join(j);
        }
        Ok((tables, report.into_query()))
    }

    /// The rows of the triples relation that are triples of `fragment`.
    pub(crate) fn fragment(&self, fragment: RelId) -> Result<Query, SqlCompileError> {
        if self.reaches.is_none() {
            return Ok(self.triples.among(self.from(fragment, "m")?));
        }
        // Over a mapping the fragment is triples of the data already, by id: a vertex is its id
        // (its type and index, by the mapping's offsets), and only a term that is no vertex is
        // spelled. A host writes them back as a graph through the same mapping's schema, which
        // has every vertex's IRI already; spelling each from the dictionary held the text of the
        // whole fragment in one `DISTINCT` (1.4 M triples of the human proteome, over 512 MB).
        let (f, v) = (TermExpr::columns("m", "f"), TermExpr::columns("m", "v"));
        let items = vec![
            item(f.kind.clone(), "s_type"),
            item(f.id.clone(), "s_id"),
            item(f.lex.clone(), "s_value"),
            item(col("m", PREDICATE_COLUMN), PREDICATE_COLUMN),
            item(v.kind.clone(), "o_type"),
            item(v.id.clone(), "o_id"),
            item(v.lex.clone(), "o_value"),
            item(v.datatype.clone(), "o_datatype"),
            item(v.lang.clone(), "o_lang"),
        ];
        // A relation is a set already: a `DISTINCT` here was a second hash table of it all.
        Ok(SelectBuilder::new(items).from(self.from(fragment, "m")?).into_query())
    }

    /// The nodes of `nodes` a subject can be, as a focus relation spells them.
    pub(crate) fn subjects(&self, nodes: RelId) -> Result<Query, SqlCompileError> {
        Ok(Triples::subjects(self.from(nodes, "m")?))
    }

    /// The relation `id` read under `alias`: its table when it has one, else its
    /// body as a subquery, handed to its one reader.
    fn from(&self, id: RelId, alias: &str) -> Result<TableFactor, SqlCompileError> {
        Ok(if self.named[id.index()] {
            cte_ref(&self.name(id), alias)
        } else {
            let body = self.inline[id.index()].take();
            derived(
                body.ok_or_else(|| internal("a relation read once was read twice"))?,
                alias,
            )
        })
    }

    /// The body of the relation `id`.
    fn relation(&self, id: RelId) -> Result<Query, SqlCompileError> {
        let sort = self.plan.sort(id);
        let x = |alias: &str| TermExpr::columns(alias, "f");
        let v = |alias: &str| TermExpr::columns(alias, "v");
        Ok(match self.plan.op(id) {
            Op::Empty(sort) => empty(*sort),
            Op::Constants(nodes) => {
                let mut bodies = Vec::new();
                for node in nodes {
                    bodies.push(SelectBuilder::new(self.triples.object(node)?.items("f")).into_set_expr());
                }
                match union_all_of(bodies, true) {
                    Some(body) => query(body),
                    None => empty(Sort::Nodes),
                }
            },
            Op::Predicate(iri) => {
                let select = SelectBuilder::new(pair(&TermExpr::columns("m", "s"), &TermExpr::columns("m", "o")));
                // Already a set over a mapping ([`Mapping::triples_among`]).
                let select = if self.triples.predicate_is_set() { select } else { select.distinct() };
                let demand = self.reaches.as_ref().and_then(|r| r.demand(id));
                select
                    .from(derived(self.triples.predicate_among(iri, demand.as_ref()), "m"))
                    .into_query()
            },
            Op::Scope => SelectBuilder::new(TermExpr::columns("m", "n").items("f"))
                .distinct()
                .from(derived(
                    self.triples
                        .scope()
                        .ok_or_else(|| SqlCompileError::Internal("a scoped plan with no focus relation".to_owned()))?,
                    "m",
                ))
                .into_query(),
            Op::Class(iri) => SelectBuilder::new(TermExpr::columns("m", "n").items("f"))
                .distinct()
                .from(derived(self.triples.class_extent(iri), "m"))
                .into_query(),
            // An RDF graph is a set (RDF 1.1 Concepts §3) and the relation may
            // be a bag (a view with a triple in two of its rows).
            Op::Triples => SelectBuilder::new(triple(
                &TermExpr::columns("m", "s"),
                col("m", PREDICATE_COLUMN),
                &TermExpr::columns("m", "o"),
            ))
            .distinct()
            .from(derived(self.triples.all(), "m"))
            .into_query(),
            Op::AllNodes => {
                let triples = derived(self.triples.all(), "t");
                let subjects = SelectBuilder::new(TermExpr::columns("t", "s").items("f")).from(triples.clone());
                let objects = SelectBuilder::new(TermExpr::columns("t", "o").items("f")).from(triples);
                query(union(subjects.into_set_expr(), objects.into_set_expr(), false))
            },
            Op::Union(rels) => {
                let bodies = rels
                    .iter()
                    .map(|r| {
                        Ok(SelectBuilder::new(items(sort, "u"))
                            .from(self.from(*r, "u")?)
                            .into_set_expr())
                    })
                    .collect::<Result<Vec<SetExpr>, SqlCompileError>>()?;
                query(union_all_of(bodies, true).ok_or_else(|| internal("an empty union"))?)
            },
            Op::Distinct(r) => SelectBuilder::new(items(sort, "d"))
                .distinct()
                .from(self.from(*r, "d")?)
                .into_query(),
            Op::Focus(r) => SelectBuilder::new(x("a").items("f"))
                .from(self.from(*r, "a")?)
                .into_query(),
            Op::Values(r) => SelectBuilder::new(v("a").items("f"))
                .from(self.from(*r, "a")?)
                .into_query(),
            Op::Identity(r) => SelectBuilder::new(pair(&x("a"), &x("a")))
                .from(self.from(*r, "a")?)
                .into_query(),
            Op::Inverse(r) => SelectBuilder::new(pair(&v("a"), &x("a")))
                .from(self.from(*r, "a")?)
                .into_query(),
            // A predicate restricted to some subjects is filtered before its duplicates are
            // removed, not after: the set is the same, and the `DISTINCT` then holds the
            // restricted pairs, not every pair of the predicate. Distinct first, the human
            // proteome's `up:range` (0.8 M edges, ten columns) was one hash table that ran out
            // of 256 MB, to keep 89 k pairs. And it is a join, not `EXISTS`: the `DISTINCT` makes
            // the bag a join yields a set again, and DuckDB plans a correlated `EXISTS` as a
            // delim join that buffers its whole outer side, the 0.8 M edges again; a join builds
            // its hash table on the smaller side, the nodes.
            //
            // *What would reverse it:* an engine that pushes a semijoin below a `DISTINCT` itself.
            Op::Restrict { pairs, nodes }
                if !self.named[pairs.index()]
                    && matches!(self.plan.op(*pairs), Op::Predicate(_)) =>
            {
                let Op::Predicate(iri) = self.plan.op(*pairs) else {
                    unreachable!()
                };
                let (s, o) = (TermExpr::columns("a", "s"), TermExpr::columns("a", "o"));
                let select = SelectBuilder::new(pair(&s, &o));
                // Of the maps whose subjects can be among the nodes ([`Reaches::demand`]), read
                // as a bag: the duplicates an edge table or a list can hold go after the join too.
                let subjects = self.reaches.as_ref().and_then(|r| r.of(*nodes, true));
                let select = if self.triples.predicate_is_set_among(iri, subjects.as_ref()) {
                    select
                } else {
                    select.distinct()
                };
                // Each map read only between the least and greatest of the nodes' ids, tested on
                // its stored index ([`crate::validator::sql::mapping::Among`]), then joined to
                // them: the join alone, on the id each row makes, let DuckDB skip nothing, and a
                // `sh:node` over `up:recommendedName` read every `up:fullName` of Swiss-Prot
                // (1.2 M) for each window of 8,192 proteins.
                let ids = self.reaches.as_ref().map(|_| -> Result<Query, SqlCompileError> {
                    Ok(SelectBuilder::new(vec![item(col("n", "f_id"), "id")])
                        .from(self.from(*nodes, "n")?)
                        .into_query())
                });
                let ids = ids.transpose()?;
                select
                    .from(derived(self.triples.predicate_at(iri, subjects.as_ref(), true, ids.as_ref()), "a"))
                    .join(join(self.from(*nodes, "n")?, x("n").same(&s)))
                    .into_query()
            }
            Op::Restrict { pairs, nodes } => SelectBuilder::new(items(Sort::Pairs, "a"))
                .from(self.from(*pairs, "a")?)
                .filter(member(x("a").key(), self.from(*nodes, "n")?, x("n").key()))
                .into_query(),
            Op::Compose(a, b) => SelectBuilder::new(pair(&x("a"), &v("b")))
                .from(self.from(*a, "a")?)
                .join(join(self.from(*b, "b")?, v("a").same(&x("b"))))
                .into_query(),
            Op::Closure { base, step } => {
                if !self.dialect.supports_recursive_cte() {
                    return Err(SqlCompileError::Unsupported(format!(
                        "sh:zeroOrMorePath and sh:oneOrMorePath on {}, which has no WITH RECURSIVE",
                        self.dialect.name()
                    )));
                }
                // `UNION`, not `UNION ALL`: the recursion stops on cycles.
                let seed = SelectBuilder::new(items(Sort::Pairs, "b")).from(self.from(*base, "b")?);
                let more = SelectBuilder::new(pair(&x("c"), &v("s")))
                    .from(self.from(id, "c")?)
                    .join(join(self.from(*step, "s")?, v("c").same(&x("s"))));
                query(union(seed.into_set_expr(), more.into_set_expr(), false))
            },
            Op::Filter(r, pred) => self
                .filter(
                    SelectBuilder::new(items(sort, "a")).from(self.from(*r, "a")?),
                    pred,
                    &Scope::new("a"),
                    &[("a", *r)],
                )?
                .into_query(),
            Op::PairRows { pairs, with_value } => {
                let value = if *with_value { v("a") } else { TermExpr::null() };
                SelectBuilder::new(row(&x("a"), &value, null()))
                    .from(self.from(*pairs, "a")?)
                    .into_query()
            },
            Op::RowPairs(r) => SelectBuilder::new(pair(&x("a"), &v("a")))
                .from(self.from(*r, "a")?)
                .filter(is_not_null(v("a").kind))
                .into_query(),
            Op::RowTriples(r) => SelectBuilder::new(triple(&x("a"), col("a", PATH_COLUMN), &v("a")))
                .from(self.from(*r, "a")?)
                .filter(and(is_not_null(v("a").kind), is_not_null(col("a", PATH_COLUMN))))
                .into_query(),
            Op::Arcs {
                pairs,
                predicate,
                inverse,
            } => {
                let (s, o) = if *inverse { (v("a"), x("a")) } else { (x("a"), v("a")) };
                SelectBuilder::new(triple(&s, string(predicate.as_str()), &o))
                    .from(self.from(*pairs, "a")?)
                    .into_query()
            },
            Op::NodeRows(r) => SelectBuilder::new(row(&x("a"), &TermExpr::null(), null()))
                .from(self.from(*r, "a")?)
                .into_query(),
            Op::Repeat { rel, bag } => SelectBuilder::new(items(sort, "a"))
                .from(self.from(*rel, "a")?)
                .join(join(self.from(*bag, "b")?, x("b").same(&x("a"))))
                .into_query(),
            Op::Count {
                focus,
                pairs,
                counted,
                op,
                bound,
            } => {
                let f = x("a");
                let mut projection = f.items("f");
                projection.push(item(count_star(), "n"));
                let counts = self
                    .filter(
                        SelectBuilder::new(projection).from(self.from(*pairs, "a")?),
                        counted,
                        &Scope::new("a"),
                        &[("a", *pairs)],
                    )?
                    .group_by(f.parts().to_vec())
                    .into_query();
                let n = function("COALESCE", vec![col("c", "n"), number(0)]);
                SelectBuilder::new(row(&x("F"), &TermExpr::null(), null()))
                    .from(self.from(*focus, "F")?)
                    .join(left_join(derived(counts, "c"), x("c").same(&x("F"))))
                    .filter(compare(n, binary(*op), number(*bound)))
                    .into_query()
            },
            Op::Duplicates { pairs, key } => {
                // One row per focus node and key held by more than one value.
                let (f, value) = (x("a"), v("a"));
                let mut group = f.parts().to_vec();
                let held = match key {
                    Key::Lang => {
                        group.push(function("LOWER", vec![value.lang.clone()]));
                        and(value.is_kind(LITERAL), not_eq(value.lang, string("")))
                    },
                    Key::Term => {
                        group.extend(value.parts());
                        boolean(true)
                    },
                };
                SelectBuilder::new(row(&f, &TermExpr::null(), null()))
                    .from(self.from(*pairs, "a")?)
                    .filter(held)
                    .group_by(group)
                    .having(compare(count_star(), BinaryOperator::Gt, number(1)))
                    .into_query()
            },
            Op::Outgoing {
                pairs,
                triples,
                allowed,
                by_type,
            } => {
                let p = col("t", PREDICATE_COLUMN);
                let mut permitted = one_of(p.clone(), allowed.iter().map(|a| string(a.as_str())).collect());
                // A property a class of the value node permits: read from the
                // data's `rdf:type`, so the triples are read once.
                if !by_type.is_empty() {
                    let types = self.triples.predicate(&RdfVocab::rdf_type());
                    let class = TermExpr::columns("ty", "o");
                    let by_class = or_all(by_type.iter().map(|(class_iri, properties)| {
                        and(
                            class.same(&self.triples.constant(&[
                                IRI.to_owned(),
                                class_iri.as_str().to_owned(),
                                String::new(),
                                String::new(),
                            ])),
                            one_of(p.clone(), properties.iter().map(|q| string(q.as_str())).collect()),
                        )
                    }));
                    permitted = or(
                        permitted,
                        exists(
                            SelectBuilder::new(one())
                                .from(derived(types, "ty"))
                                .filter(and(TermExpr::columns("ty", "s").same(&v("a")), by_class))
                                .into_query(),
                        ),
                    );
                }
                SelectBuilder::new(row(&x("a"), &v("t"), p.clone()))
                    .from(self.from(*pairs, "a")?)
                    .join(join(self.from(*triples, "t")?, x("t").same(&v("a"))))
                    .filter(not(permitted))
                    .into_query()
            },
            Op::PairJoin { left, right, pred } => {
                let scope = Scope {
                    row: "a",
                    other: Some("o"),
                };
                self.filter(
                    SelectBuilder::new(pair(&x("a"), &v("a")))
                        .from(self.from(*left, "a")?)
                        .join(join(self.from(*right, "o")?, x("o").same(&x("a")))),
                    pred,
                    &scope,
                    &[("a", *left), ("o", *right)],
                )?
                .into_query()
            },
        })
    }

    /// `t` with its node's text in `lex` ([`Triples::spelled`]); a node of a row's columns is read
    /// from the join of the dictionary [`Self::filter`] adds for it.
    fn spell(&self, t: &TermExpr) -> TermExpr {
        let column = match &t.id {
            Expr::CompoundIdentifier(parts) if parts.len() == 2 => {
                parts[1].value.strip_suffix("_id").map(|prefix| (parts[0].value.clone(), prefix.to_owned()))
            },
            _ => None,
        };
        let filtering = self.spelled.borrow().is_some();
        match (column, self.triples.dictionary_factor("d")) {
            (Some((alias, prefix)), Some(_)) if filtering => {
                let mut out = t.clone();
                out.lex = case(
                    vec![(eq(t.id.clone(), number(0)), t.lex.clone())],
                    col(&spelling(&alias, &prefix), "value"),
                );
                if let Some(spelled) = self.spelled.borrow_mut().as_mut() {
                    spelled.insert((alias, prefix));
                }
                out
            },
            _ => self.triples.spelled(t),
        }
    }

    /// `select` filtered by `pred`, read in `scope`, with the joins of the dictionary that spell
    /// the nodes it reads the text of.
    fn filter(
        &self,
        mut select: SelectBuilder,
        pred: &Pred,
        scope: &Scope,
        relations: &[(&str, RelId)],
    ) -> Result<SelectBuilder, SqlCompileError> {
        let outer = self.spelled.replace(Some(BTreeSet::new()));
        let sources = relations
            .iter()
            .filter_map(|(alias, rel)| select.relation(alias).map(|f| ((*alias).to_owned(), f.clone(), *rel)))
            .collect();
        let outer_sources = self.sources.replace(sources);
        let condition = self.pred(pred, scope);
        self.sources.replace(outer_sources);
        let spelled = self.spelled.replace(outer).unwrap_or_default();
        for (alias, prefix) in spelled {
            let name = spelling(&alias, &prefix);
            let id = format!("{prefix}_id");
            // The text of the nodes the relation holds, and of no other: a semi-join its ids
            // drive, where a join of the whole dictionary held all of it in memory.
            // And only of the vertex types its nodes can come from ([`Reaches`]).
            let reach = relations
                .iter()
                .find(|(a, _)| *a == alias)
                .zip(self.reaches.as_ref())
                .and_then(|((_, rel), reaches)| match prefix.as_str() {
                    "f" => reaches.of(*rel, true),
                    "v" => reaches.of(*rel, false),
                    _ => None,
                });
            let dictionary = match &reach {
                Some(types) => self.triples.dictionary_among(types, "d"),
                None => self.triples.dictionary_factor("d"),
            };
            let mut text = SelectBuilder::new(vec![item(col("d", "id"), "id"), item(col("d", "value"), "value")])
                .from(dictionary.expect("spelled only with a dictionary"));
            if let Some(relation) = select.relation(&alias) {
                text = text.filter(Expr::InSubquery {
                    expr: Box::new(col("d", "id")),
                    subquery: Box::new(
                        SelectBuilder::new(vec![SelectItem::UnnamedExpr(col(&alias, &id))])
                            .from(relation.clone())
                            .into_query(),
                    ),
                    negated: false,
                });
            }
            select = select.join(left_join(derived(text.into_query(), &name), eq(col(&name, "id"), col(&alias, &id))));
        }
        Ok(select.filter(condition?))
    }

    /// Over a mapping, `e` an instance of the class `r` extends, tested among the nodes the
    /// filter's own relation holds in `e`'s column: the class's instances read only at those
    /// nodes' rows, of the vertex types they can be of ([`crate::validator::sql::mapping::Among`]).
    /// Read whole, the extent was every instance of the class, each time a script ran: a table
    /// of every protein of Swiss-Prot, and, validated a window of nodes at a time, the type
    /// columns of every annotation again for each window (343 MB a class on the human proteome).
    /// `None` where the test is the extent's ([`member`]).
    ///
    /// *What would reverse it:* a relation so large that reading its nodes twice, once for the
    /// test and once for the filter, costs more than the extent.
    fn member_among(&self, e: &AExpr, r: RelId, scope: &Scope) -> Result<Option<Expr>, SqlCompileError> {
        let (Some(reaches), Op::Class(iri)) = (self.reaches.as_ref(), self.plan.op(r)) else {
            return Ok(None);
        };
        let (alias, prefix) = match e {
            AExpr::Col(Col::F) => (scope.row, "f"),
            AExpr::Col(Col::V) => (scope.row, "v"),
            AExpr::Col(Col::O) => match scope.other {
                Some(other) => (other, "v"),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        let sources = self.sources.borrow();
        let Some((_, relation, rel)) = sources.iter().find(|(a, _, _)| a == alias) else {
            return Ok(None);
        };
        let id = col(alias, &format!("{prefix}_id"));
        let among = crate::validator::sql::mapping::Among {
            ids: SelectBuilder::new(vec![item(col(alias, &format!("{prefix}_id")), "id")])
                .from(relation.clone())
                .into_query(),
            types: reaches.of(*rel, prefix == "f"),
        };
        let extent = self.triples.class_extent_among(iri, Some(&among));
        Ok(Some(known_true(and(
            not_eq(id.clone(), number(0)),
            Expr::InSubquery {
                expr: Box::new(id),
                subquery: Box::new(
                    SelectBuilder::new(vec![SelectItem::UnnamedExpr(col("m", "n_id"))])
                        .from(derived(extent, "m"))
                        .into_query(),
                ),
                negated: false,
            },
        ))))
    }

    fn expr(&self, e: &AExpr, scope: &Scope) -> Result<TermExpr, SqlCompileError> {
        Ok(match e {
            AExpr::Col(Col::F) => TermExpr::columns(scope.row, "f"),
            AExpr::Col(Col::V) => TermExpr::columns(scope.row, "v"),
            AExpr::Col(Col::O) => TermExpr::columns(
                scope
                    .other
                    .ok_or_else(|| internal("the column O outside a pair join"))?,
                "v",
            ),
            AExpr::Const(object) => self.triples.object(object)?,
            AExpr::Triple(s, p, o) => TermExpr::triple(
                &self.spell(&self.expr(s, scope)?),
                p,
                &self.spell(&self.expr(o, scope)?),
            ),
        })
    }

    /// The predicate as a two-valued SQL condition.
    fn pred(&self, pred: &Pred, scope: &Scope) -> Result<Expr, SqlCompileError> {
        let preds = |ps: &[Pred]| ps.iter().map(|p| self.pred(p, scope)).collect::<Result<Vec<_>, _>>();
        Ok(match pred {
            Pred::True => boolean(true),
            Pred::And(ps) => and_all(preds(ps)?),
            Pred::Or(ps) => or_all(preds(ps)?),
            Pred::Not(p) => not(self.pred(p, scope)?),
            Pred::ExactlyOne(ps) => {
                let ones = preds(ps)?
                    .into_iter()
                    .map(|p| case(vec![(p, number(1))], number(0)))
                    .collect();
                let count = balanced(ones, &|a, b| compare(a, BinaryOperator::Plus, b)).unwrap_or_else(|| number(0));
                eq(count, number(1))
            },
            Pred::KindIn(e, kinds) => one_of(
                self.expr(e, scope)?.kind,
                kinds.iter().map(|k| string(kind(*k))).collect(),
            ),
            Pred::Datatype(e, datatypes) => {
                let t = self.expr(e, scope)?;
                let names: Vec<String> = datatypes.iter().map(|d| d.as_str().to_owned()).collect();
                and_all([
                    t.is_kind(LITERAL),
                    one_of(t.datatype.clone(), names.iter().map(|d| string(d)).collect()),
                    well_formed_for(self.dialect, &t, &names)?,
                ])
            },
            Pred::LangIn(e, langs) => {
                let t = self.expr(e, scope)?;
                let tag = function("LOWER", vec![t.lang.clone()]);
                let any = or_all(langs.iter().map(|l| {
                    let l = l.to_string().to_lowercase();
                    or(
                        eq(tag.clone(), string(&l)),
                        Expr::Like {
                            negated: false,
                            any: false,
                            expr: Box::new(tag.clone()),
                            pattern: Box::new(string(&format!("{l}-%"))),
                            escape_char: None,
                        },
                    )
                }));
                and_all([t.is_kind(LITERAL), not_eq(t.lang, string("")), any])
            },
            Pred::Regex(e, pattern, flags) => {
                let t = self.spell(&self.expr(e, scope)?);
                let matches = self.dialect.regex_match(t.lex.clone(), pattern, flags.as_deref())?;
                and(t.is_not_kind(BLANK), known_true(matches))
            },
            Pred::StrLen(e, op, n) => {
                let t = self.spell(&self.expr(e, scope)?);
                let holds = compare(self.dialect.char_length(t.lex.clone()), binary(*op), number(*n));
                and(t.is_not_kind(BLANK), known_true(holds))
            },
            Pred::Compare(a, op, b) => known_true(compare_terms(
                self.dialect,
                &self.spell(&self.expr(a, scope)?),
                binary(*op),
                &self.spell(&self.expr(b, scope)?),
            )?),
            Pred::Same(a, b) => self.expr(a, scope)?.same(&self.expr(b, scope)?),
            Pred::Member(e, r) if let Some(test) = self.member_among(e, *r, scope)? => test,
            Pred::Member(e, r) => member(
                self.expr(e, scope)?.key(),
                self.from(*r, "m")?,
                TermExpr::columns("m", "f").key(),
            ),
            Pred::PairMember(a, b, r) => {
                let both = |a: Expr, b: Expr| compare(compare(a, BinaryOperator::StringConcat, string("\u{2}")), BinaryOperator::StringConcat, b);
                member(
                    both(self.expr(a, scope)?.key(), self.expr(b, scope)?.key()),
                    self.from(*r, "m")?,
                    both(TermExpr::columns("m", "f").key(), TermExpr::columns("m", "v").key()),
                )
            },
        })
    }
}

/// The predicate an operator tests its rows by.
fn op_pred(op: &Op) -> Option<&Pred> {
    match op {
        Op::Filter(_, p) | Op::PairJoin { pred: p, .. } | Op::Count { counted: p, .. } => Some(p),
        _ => None,
    }
}

/// The relations `pred` tests a column of the row against ([`Pred::Member`] of a column), once
/// per test.
fn tested_by_column(pred: &Pred, out: &mut Vec<RelId>) {
    match pred {
        Pred::And(ps) | Pred::Or(ps) | Pred::ExactlyOne(ps) => ps.iter().for_each(|p| tested_by_column(p, out)),
        Pred::Not(p) => tested_by_column(p, out),
        Pred::Member(AExpr::Col(_), r) => out.push(*r),
        _ => {},
    }
}

/// Whether `key` is one of the keys `of` takes over `relation` ([`TermExpr::key`]); unknown is
/// no, as `EXISTS` read it.
fn member(key: Expr, relation: TableFactor, of: Expr) -> Expr {
    known_true(Expr::InSubquery {
        expr: Box::new(key),
        subquery: Box::new(SelectBuilder::new(vec![SelectItem::UnnamedExpr(of)]).from(relation).into_query()),
        negated: false,
    })
}

/// The aliases a predicate's columns are read under.
struct Scope {
    /// The row's alias: `F` and `V`.
    row: &'static str,
    /// The other relation's alias in a pair join: `O`.
    other: Option<&'static str>,
}

impl Scope {
    fn new(row: &'static str) -> Self {
        Self { row, other: None }
    }
}

fn internal(message: &str) -> SqlCompileError {
    SqlCompileError::Internal(message.to_owned())
}
