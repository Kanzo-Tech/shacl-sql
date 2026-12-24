//! [`Triples`]: the data, as one `(s, p, o)` relation.
//!
//! The relation has the columns `s_type, s_id, s_value, p, o_type, o_id, o_value,
//! o_datatype, o_lang`: each term
//! spread over the columns of [`crate::validator::sql::term`] (a subject has
//! no datatype or language) and `p` the predicate IRI.
//!
//! **The dictionary.** A host may name a dictionary relation `(id, value)`, HDT's dictionary for
//! the nodes: every IRI and blank node of the data under an id from 1 (a blank node's value is
//! its label). The triples then spell
//! a node by its id, with an empty value; the compiler looks a shapes constant up once and a node's
//! text up only where a constraint reads it. Without a dictionary every id is 0 and nodes are
//! spelled out. A GraphAr host has its dictionary already: a vertex's id is its type's offset (the
//! vertex counts before it, in the graph's order) plus its `_graphArVertexIndex`, plus 1. It may be a table or
//! a view, over any tables a host holds; the engine reads nothing else.
//! `rdf:type` and `rdfs:subClassOf` are ordinary triples here, so class
//! extents follow the data's own class hierarchy.
//!
//! What the relations built here hold:
//!
//! | relation | columns |
//! |---|---|
//! | [`predicate`](Triples::predicate) (pairs) | `s_type, s_value, s_datatype, s_lang, o_type, o_value, o_datatype, o_lang` |
//! | [`class_extent`](Triples::class_extent) (nodes) | `n_type, n_value, n_datatype, n_lang` |
//! | [`all`](Triples::all) | the pair columns plus `p` |
//! | [`subjects`](Triples::subjects) (nodes) | `s_type, s_value`, a focus relation's |
//!
//! The relation may hold a triple twice (a view over several source rows);
//! the compiler reads it as the set an RDF graph is, making it distinct where
//! multiplicity would change a result.

use crate::validator::sql::SqlCompileError;
use crate::validator::sql::ast::{
    SelectBuilder, and, and_all, boolean, case, col, cte, cte_ref, derived, eq, exists, function, item, join, number, one_of,
    not_eq, parse_object_name, is_null, query, scalar, string, table, union, with,
};
use crate::validator::sql::term::{BLANK, EncodedTerm, IRI, TermExpr, encode_object};
use rudof_rdf::rdf_core::term::Object;
use crate::validator::sql::mapping::{Among, Mapping};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};
use rudof_iri::IriS;
use rudof_rdf::rdf_core::vocabs::{RdfVocab, RdfsVocab};
use sqlparser::ast::{Expr, ObjectName, Query, SelectItem, TableFactor};

/// The predicate column.
pub(crate) const PREDICATE_COLUMN: &str = "p";

/// The columns of the relation, in order.
pub(crate) const COLUMNS: [&str; 9] = [
    "s_type",
    "s_id",
    "s_value",
    "p",
    "o_type",
    "o_id",
    "o_value",
    "o_datatype",
    "o_lang",
];

/// The relation a SQL object name names (`triples`, `"job".triples`,
/// `"My Triples"`).
pub(crate) fn relation(name: &str) -> Result<ObjectName, SqlCompileError> {
    parse_object_name(name).map_err(|e| SqlCompileError::Relation(format!("{name}: {e}")))
}

/// The `(s, p, o)` relation the data is read from, and the relation of the
/// focus nodes validation is restricted to, if any.
#[derive(Debug, Clone)]
pub(crate) struct Triples {
    source: Source,
    focus: Option<ObjectName>,
    dictionary: Option<ObjectName>,
    /// The IRIs the shapes name, in a mapped graph: looked up in the dictionary once, by one
    /// table of the script ([`Self::constants`]), and not once per reference.
    named: RefCell<BTreeSet<String>>,
    /// That table's name.
    constants_name: String,
    /// Over a mapping, the subclass closure of each class a class extent reads, as the lists of
    /// [`Self::class_extent`], each a table of the script ([`Self::closures`]), by class.
    closures: RefCell<std::collections::BTreeMap<String, (String, Query)>>,
    /// The name of the view of a mapped graph's dictionary ([`Self::view`]): one definition
    /// the script reads by name, where inlining its union of every vertex table into each
    /// lookup made the report query megabytes long.
    dictionary_name: String,
}

static CONSTANT_TABLES: AtomicU64 = AtomicU64::new(0);

/// Where the triples are: one relation, or a property graph read through its mapping.
#[derive(Debug, Clone)]
enum Source {
    Table(ObjectName),
    Mapping(Mapping),
}

impl Triples {
    /// The relation named `table`, a SQL object name (`triples`,
    /// `"job".triples`, `"My Triples"`), and `focus`, the name of a relation
    /// whose `s_type, s_id, s_value` are nodes, spelled as the triples' subjects.
    pub(crate) fn new(table: &str, focus: Option<&str>) -> Result<Self, SqlCompileError> {
        Ok(Self {
            source: Source::Table(relation(table)?),
            focus: focus.map(relation).transpose()?,
            dictionary: None,
            named: RefCell::default(),
            constants_name: String::new(),
            closures: RefCell::default(),
            dictionary_name: String::new(),
        })
    }

    /// The property graph `mapping` describes, its nodes spelled by their vertex ids.
    pub(crate) fn mapped(mapping: Mapping, focus: Option<&str>) -> Result<Self, SqlCompileError> {
        // Every reference is checked here, so that no later read fails.
        mapping.dictionary()?;
        mapping.triples(None, &derived(mapping.dictionary()?, "d"))?;
        let n = CONSTANT_TABLES.fetch_add(1, Ordering::Relaxed);
        Ok(Self {
            source: Source::Mapping(mapping),
            focus: focus.map(relation).transpose()?,
            dictionary: None,
            named: RefCell::default(),
            constants_name: format!("shacl_nodes_{n}"),
            closures: RefCell::default(),
            dictionary_name: format!("shacl_dictionary_{n}"),
        })
    }

    /// The view of a mapped graph's dictionary, `id, value`, for the script to create before
    /// anything that reads it: `None` unless the graph is mapped.
    pub(crate) fn view(&self) -> Option<(String, Query)> {
        let Source::Mapping(m) = &self.source else {
            return None;
        };
        Some((self.dictionary_name.clone(), m.dictionary().expect("checked in mapped")))
    }

    /// The table of the IRIs the shapes name that are vertices, `id, value`, for the script to
    /// create before any other: `None` unless the graph is mapped.
    pub(crate) fn constants(&self) -> Option<(String, Query)> {
        let Source::Mapping(m) = &self.source else {
            return None;
        };
        let named = self.named.borrow();
        let among: Vec<&str> = named.iter().map(String::as_str).collect();
        let values = if named.is_empty() {
            vec![string("")]
        } else {
            named.iter().map(|v| string(v)).collect()
        };
        Some((
            self.constants_name.clone(),
            SelectBuilder::new(vec![item(col("d", "id"), "id"), item(col("d", "value"), "value")])
                .from(derived(m.dictionary_of(Some(&among)).expect("checked in mapped"), "d"))
                .filter(one_of(col("d", "value"), values))
                .into_query(),
        ))
    }

    /// The tables of the subclass closures class extents read, after [`Self::constants`], whose
    /// table they read. A class's closure is the same wherever its extent is tested; inline, each
    /// test recomputed it, and three tests of one `sh:or` held three joins of every
    /// `rdfs:subClassOf` edge at once (Swiss-Prot's 371 k, half of one window's 128 MB).
    pub(crate) fn closures(&self) -> Vec<(String, Query)> {
        self.closures.borrow().values().cloned().collect()
    }

    /// Whether the pairs of a predicate are a set as read, with no `DISTINCT`: over a mapping
    /// they are ([`Mapping::triples_among`]).
    pub(crate) fn predicate_is_set(&self) -> bool {
        self.mapping().is_some()
    }

    /// The mapping the triples are read through, if they are.
    pub(crate) fn mapping(&self) -> Option<&Mapping> {
        match &self.source {
            Source::Mapping(m) => Some(m),
            Source::Table(_) => None,
        }
    }

    /// The dictionary of the vertex types `types` only, under `alias`; the whole dictionary
    /// where the triples are not mapped.
    pub(crate) fn dictionary_among(&self, types: &std::collections::BTreeSet<usize>, alias: &str) -> Option<TableFactor> {
        match &self.source {
            Source::Mapping(m) => Some(derived(m.dictionary_among(types).expect("checked in mapped"), alias)),
            Source::Table(_) => self.dictionary_factor(alias),
        }
    }

    /// The dictionary under `alias`: the host's relation, or the mapping's vertices.
    pub(crate) fn dictionary_factor(&self, alias: &str) -> Option<TableFactor> {
        match (&self.source, &self.dictionary) {
            (Source::Mapping(_), _) => Some(cte_ref(&self.dictionary_name, alias)),
            (Source::Table(_), Some(d)) => Some(table(d, alias)),
            (Source::Table(_), None) => None,
        }
    }

    /// The same relation, its nodes spelled by their ids in the dictionary `dictionary`.
    pub(crate) fn with_dictionary(mut self, dictionary: &str) -> Result<Self, SqlCompileError> {
        self.dictionary = Some(relation(dictionary)?);
        Ok(self)
    }

    /// The term `encoded`, as the triples spell it: a node by its id when there is a
    /// dictionary.
    pub(crate) fn constant(&self, encoded: &EncodedTerm) -> TermExpr {
        let mut t = TermExpr::constant(encoded);
        let factor = match &self.source {
            Source::Mapping(_) => {
                if encoded[0] == IRI || encoded[0] == BLANK {
                    self.named.borrow_mut().insert(encoded[1].clone());
                }
                Some(cte_ref(&self.constants_name, "d"))
            },
            Source::Table(_) => self.dictionary_factor("d"),
        };
        if let Some(dictionary) = factor
            && (encoded[0] == IRI || encoded[0] == BLANK)
        {
            let lookup = SelectBuilder::new(vec![SelectItem::UnnamedExpr(col("d", "id"))])
                .from(dictionary)
                .filter(eq(col("d", "value"), string(&encoded[1])))
                .into_query();
            // A node the dictionary lacks is no node of the data: spelled out, id 0, it equals
            // none of them and the report still reads its text (`sh:targetNode` of an absent IRI).
            t.id = function("COALESCE", vec![scalar(lookup.clone()), number(0)]);
            t.lex = case(vec![(is_null(scalar(lookup)), string(&encoded[1]))], string(""));
        }
        t
    }

    /// A shapes-graph value as a term.
    pub(crate) fn object(&self, object: &Object) -> Result<TermExpr, SqlCompileError> {
        Ok(self.constant(&encode_object(object)?))
    }

    /// `t` with its node's text in `lex`, read from the dictionary: for what reads a node's
    /// lexical form (a pattern, a length, an order, the report), never for equality.
    pub(crate) fn spelled(&self, t: &TermExpr) -> TermExpr {
        // A literal's id is the constant 0 and its text is already in `lex`: a lookup there would
        // still cost the engine a scan of the dictionary, which in a mapped graph is every vertex
        // table.
        let Some(dictionary) = self.dictionary_factor("d").filter(|_| t.id != number(0)) else {
            return t.clone();
        };
        let lookup = SelectBuilder::new(vec![SelectItem::UnnamedExpr(col("d", "value"))])
            .from(dictionary)
            .filter(eq(col("d", "id"), t.id.clone()))
            .into_query();
        let mut out = t.clone();
        out.lex = case(vec![(eq(t.id.clone(), number(0)), t.lex.clone())], scalar(lookup));
        out
    }

    /// The nodes of the focus relation, `n_type, n_value, n_datatype, n_lang`; `None` when
    /// validation is not restricted.
    pub(crate) fn scope(&self) -> Option<Query> {
        let focus = self.focus.as_ref()?;
        Some(
            SelectBuilder::new(Self::subject("t").items("n"))
                .from(table(focus, "t"))
                .into_query(),
        )
    }

    pub(crate) fn subject(alias: &str) -> TermExpr {
        let mut t = TermExpr::columns(alias, "s");
        t.datatype = string("");
        t.lang = string("");
        t
    }

    /// [`Self::predicate`], of the subjects of the vertex types `subjects` only where the
    /// triples are mapped and `subjects` is given.
    pub(crate) fn predicate_among(&self, predicate: &IriS, subjects: Option<&std::collections::BTreeSet<usize>>) -> Query {
        self.predicate_among_as(predicate, subjects, false)
    }

    /// [`Self::predicate_among`] as a bag, a triple maybe more than once, where the triples
    /// are mapped and `bag`.
    pub(crate) fn predicate_among_as(
        &self,
        predicate: &IriS,
        subjects: Option<&std::collections::BTreeSet<usize>>,
        bag: bool,
    ) -> Query {
        self.predicate_at(predicate, subjects, bag, None)
    }

    /// [`Self::predicate_among_as`], over a mapping read only between the least and greatest of
    /// the subject ids `among` holds, for a reader that joins the pairs to them after (see
    /// [`Among`]).
    pub(crate) fn predicate_at(
        &self,
        predicate: &IriS,
        subjects: Option<&std::collections::BTreeSet<usize>>,
        bag: bool,
        among: Option<&Query>,
    ) -> Query {
        match &self.source {
            Source::Mapping(m) => m
                .triples_among(
                    Some(predicate.as_str()),
                    subjects,
                    &self.dictionary_factor("d").expect("a mapping has one"),
                    bag,
                    among,
                )
                .expect("checked in mapped"),
            Source::Table(_) => self.predicate(predicate),
        }
    }

    /// Whether the pairs of `predicate` among `subjects` are a set as each map reads them
    /// ([`Mapping::is_set_among`]); over the triple table they are not.
    pub(crate) fn predicate_is_set_among(
        &self,
        predicate: &IriS,
        subjects: Option<&std::collections::BTreeSet<usize>>,
    ) -> bool {
        self.mapping().is_some_and(|m| m.is_set_among(predicate.as_str(), subjects))
    }

    /// The subject and object of every triple with `predicate`.
    pub(crate) fn predicate(&self, predicate: &IriS) -> Query {
        let table_name = match &self.source {
            Source::Mapping(m) => {
                return m
                    .triples(Some(predicate.as_str()), &self.dictionary_factor("d").expect("a mapping has one"))
                    .expect("checked in mapped");
            },
            Source::Table(t) => t,
        };
        let mut items = Self::subject("t").items("s");
        items.extend(TermExpr::columns("t", "o").items("o"));
        SelectBuilder::new(items)
            .from(table(table_name, "t"))
            .filter(eq(col("t", PREDICATE_COLUMN), string(predicate.as_str())))
            .into_query()
    }

    /// Every triple: the pair columns plus `p`.
    pub(crate) fn all(&self) -> Query {
        let mut items = Self::subject("t").items("s");
        items.push(item(col("t", PREDICATE_COLUMN), PREDICATE_COLUMN));
        items.extend(TermExpr::columns("t", "o").items("o"));
        SelectBuilder::new(items).from(self.relation("t")).into_query()
    }

    /// The triples under `alias`, in the relation's columns.
    fn relation(&self, alias: &str) -> TableFactor {
        match &self.source {
            Source::Table(t) => table(t, alias),
            Source::Mapping(m) => derived(
                m.triples(None, &self.dictionary_factor("d").expect("a mapping has one"))
                    .expect("checked in mapped"),
                alias,
            ),
        }
    }

    /// The rows of the relation, in its seven columns, whose triple is one of
    /// the triples relation `among`.
    pub(crate) fn among(&self, among: TableFactor) -> Query {
        let items = COLUMNS.iter().map(|c| item(col("t", c), c)).collect();
        let same = and_all([
            Self::subject("t").same(&TermExpr::columns("m", "f")),
            eq(col("t", PREDICATE_COLUMN), col("m", PREDICATE_COLUMN)),
            TermExpr::columns("t", "o").same(&TermExpr::columns("m", "v")),
        ]);
        SelectBuilder::new(items)
            .from(self.relation("t"))
            .filter(exists(
                SelectBuilder::new(vec![SelectItem::UnnamedExpr(number(1))])
                    .from(among)
                    .filter(same)
                    .into_query(),
            ))
            .into_query()
    }

    /// The nodes of the nodes relation `among` that a subject can be, IRIs
    /// and blank nodes, in a focus relation's columns `s_type, s_id, s_value`.
    pub(crate) fn subjects(among: TableFactor) -> Query {
        let node = TermExpr::columns("m", "f");
        let items = [node.kind.clone(), node.id, node.lex]
            .into_iter()
            .zip(["s_type", "s_id", "s_value"])
            .map(|(e, c)| item(e, c))
            .collect();
        SelectBuilder::new(items)
            .from(among)
            .filter(one_of(node.kind, vec![string(IRI), string(BLANK)]))
            .into_query()
    }

    /// The SHACL instances of `class` (SHACL §1.1): the subjects of
    /// `rdf:type C` for `class` and every class below it by `rdfs:subClassOf`.
    pub(crate) fn class_extent(&self, class: &IriS) -> Query {
        self.class_extent_among(class, None)
    }

    /// [`Self::class_extent`], over a mapping only the instances among the nodes `among`.
    pub(crate) fn class_extent_among(&self, class: &IriS, among: Option<&Among>) -> Query {
        let class_term = self.constant(&[IRI.to_owned(), class.as_str().to_owned(), String::new(), String::new()]);
        // WITH RECURSIVE sub AS (class UNION the subclasses of a sub)
        let seed = SelectBuilder::new(class_term.items("c"));
        // The edges as a bag: the recursive `UNION` removes what comes twice, after the join to
        // the few classes reached so far. A set, each group's `DISTINCT` hashed every
        // `rdfs:subClassOf` edge first (Swiss-Prot's 371 k, 87 MB for a closure of one class).
        // And a semi-join of the edges to the classes reached, by key, not a join: DuckDB 2.0
        // built the join's hash table on the edges, which held all of Swiss-Prot's under 64 MB
        // where the semi-join's holds the few classes reached.
        let step = SelectBuilder::new(TermExpr::columns("e", "s").items("c"))
            .from(derived(self.predicate_among_as(&RdfsVocab::rdfs_subclass_of_str(), None, true), "e"))
            .filter(Expr::InSubquery {
                expr: Box::new(TermExpr::columns("e", "o").key()),
                subquery: Box::new(
                    SelectBuilder::new(vec![SelectItem::UnnamedExpr(TermExpr::columns("sub", "c").key())])
                        .from(cte_ref("sub", "sub"))
                        .into_query(),
                ),
                negated: false,
            });
        let sub = query(union(seed.into_set_expr(), step.into_set_expr(), false));
        if let Source::Mapping(m) = &self.source {
            let dictionary = self.dictionary_factor("d").expect("a mapping has one");
            // The closure as two lists, made once: its vertices' ids and its spelled IRIs.
            let classes = |column: &str, filter: Expr| {
                scalar(
                    SelectBuilder::new(vec![SelectItem::UnnamedExpr(function(
                        "list",
                        vec![col("c", column)],
                    ))])
                    .from(cte_ref("sub", "c"))
                    .filter(filter)
                    .into_query(),
                )
            };
            let lists = SelectBuilder::new(vec![
                item(classes("c_id", not_eq(col("c", "c_id"), number(0))), "ids"),
                item(
                    classes(
                        "c_value",
                        and(
                            eq(col("c", "c_id"), number(0)),
                            eq(col("c", "c_type"), string(IRI)),
                        ),
                    ),
                    "spelled",
                ),
            ])
            .into_query();
            let name = {
                let mut closures = self.closures.borrow_mut();
                let next = format!("{}_class{}", self.constants_name, closures.len());
                closures
                    .entry(class.as_str().to_owned())
                    .or_insert_with(|| (next, with(vec![cte("sub", sub.clone())], true, lists.clone())))
                    .0
                    .clone()
            };
            let typed = m
                .instances(RdfVocab::rdf_type().as_str(), class.as_str(), &dictionary, &name, among)
                .expect("checked in mapped");
            let instances = match typed {
                Some(typed) => SelectBuilder::new(TermExpr::columns("i", "n").items("n"))
                    .distinct()
                    .from(derived(typed, "i"))
                    .into_query(),
                // No map can type a node of the class, or none of the nodes `among` holds: no
                // instances. Not the predicate's relation, which is every `rdf:type` pair when
                // some map makes one, and made every typed node an instance of a class the data
                // never names (`sh:or ( [ sh:class A ] [ sh:class B ] )` with no B conformed).
                None => SelectBuilder::new(TermExpr::columns("i", "s").items("n"))
                    .from(derived(self.predicate(&RdfVocab::rdf_type()), "i"))
                    .filter(boolean(false))
                    .into_query(),
            };
            return instances;
        }
        let instances = SelectBuilder::new(TermExpr::columns("t", "s").items("n"))
            .distinct()
            .from(derived(self.predicate(&RdfVocab::rdf_type()), "t"))
            .join(join(
                cte_ref("sub", "sub"),
                TermExpr::columns("t", "o").same(&TermExpr::columns("sub", "c")),
            ))
            .into_query();
        with(vec![cte("sub", sub)], true, instances)
    }
}
