//! [`Mapping`]: the data as a property graph and the mapping that reads it as RDF.
//!
//! A host that stores a property graph (GraphAr: a table per vertex type, a table of
//! `(source, destination)` indices per edge type) hands the compiler the graph's RML mapping,
//! resolved to its tables: which column is a vertex type's subject, and which table and column
//! makes each predicate. The compiler then reads a predicate from the maps that make it, a node
//! as its vertex id, and never builds the triples relation: what RDF the data is, the mapping
//! says; what is stored, the tables hold.
//!
//! A node is its vertex id, `offset + index + 1` — the type's offset (the vertex counts before
//! it), plus the row's index in its type, from 1 so that 0 stays a literal's (see
//! [`crate::validator::sql::term`]). Its IRI is read from the subject column only where a
//! constraint needs the text, and for the report.
//!
//! *What would reverse it:* a mapping whose subjects are not one column per vertex type (an RML
//! template over several columns); the subject then is the template's expression, and the
//! dictionary a view of it.

use crate::validator::sql::ast::{
    SelectBuilder, and, boolean, case, cast, col, compare, cte_ref, derived, eq, function, ident, is_not_null, is_null, item,
    number, query, scalar, string, table, union_all_of,
};
use crate::validator::sql::term::{BLANK, IRI, LITERAL, TRIPLE, TermExpr};
use crate::validator::sql::triples::PREDICATE_COLUMN;
use sqlparser::ast::{CastKind, DataType, Statement};
use sqlparser::dialect::GenericDialect;
use sqlparser::parser::Parser;
use crate::validator::sql::SqlCompileError;
use crate::validator::sql::triples::relation as relation_name;
use serde::Deserialize;
use sqlparser::ast::{BinaryOperator, Expr, Query, SelectItem, SetExpr, TableFactor};

/// The property graph and its mapping to RDF.
#[derive(Debug, Clone, Deserialize)]
pub struct Mapping {
    /// The vertex types, each with its offset in the id space.
    pub vertices: Vec<Vertex>,
    /// Every triples map's predicate-object map, resolved to a table.
    pub maps: Vec<PropertyMap>,
}

/// A vertex type: a table whose rows are nodes.
#[derive(Debug, Clone, Deserialize)]
pub struct Vertex {
    /// The table (a SQL object name).
    pub table: String,
    /// The column of a row's index in its type.
    pub index: String,
    /// The column of the node's IRI, or blank node label (`rml:reference` of the subject map).
    pub subject: String,
    /// Whether the subject map makes blank nodes.
    #[serde(default)]
    pub blank: bool,
    /// The vertex ids before this type's.
    pub offset: i64,
    /// Bounds of the subject column, `[min, max]`, when the storage keeps them (a Parquet
    /// column's statistics): a lookup of a given IRI skips the types it cannot be in. Without
    /// them, a shapes graph's few constants were looked up in every subject of the graph (205 of
    /// the 230 MB the browser read for the human proteome).
    #[serde(default)]
    pub min: Option<String>,
    #[serde(default)]
    pub max: Option<String>,
}

impl Vertex {
    /// Whether the subject `value` may be one of this type's.
    fn may_hold(&self, value: &str) -> bool {
        self.min.as_deref().is_none_or(|min| min <= value) && self.max.as_deref().is_none_or(|max| value <= max)
    }
}

/// The nodes a read is for: `ids`, a query of one column `id`, their vertex ids, and the
/// vertex types they can be of, when known. A map of a type outside them is not read, and a map
/// of one is read only at the rows of those ids, tested on its stored index column.
///
/// The test is on the column, not on the id the row makes, because DuckDB then bounds the scan
/// of the map by the least and greatest of the ids before it reads (join filter pushdown), and
/// a Parquet reader skips every row group outside those bounds. That is what lets a validation
/// of a few nodes read a few row groups of the graph, wherever it is stored: a local file, or
/// one read by HTTP range requests.
///
/// A reader that joins the rows to the nodes afterwards needs only those bounds, not the test of
/// each id ([`Self::within`]): a test of each id is a hash table of the ids for each map read,
/// and DuckDB builds every one of a `UNION ALL` before it reads any, so Swiss-Prot's 21 maps of
/// `up:citation` read for one window of 8,192 proteins took 60 MB for 21 tables of the same ids,
/// and 40 MB bounded by them.
///
/// *What would reverse it:* an engine that pushes those bounds through an expression of the
/// column; or storage without statistics per row group, where no bound skips anything.
#[derive(Debug, Clone)]
pub(crate) struct Among {
    pub(crate) ids: Query,
    pub(crate) types: Option<std::collections::BTreeSet<usize>>,
}

/// A vertex of a map: a type, and the column of the row's index in it.
#[derive(Debug, Clone, Deserialize)]
pub struct NodeRef {
    /// The vertex type, by position in [`Mapping::vertices`].
    pub vertex: usize,
    /// The column of the index (`_graphArVertexIndex`, `_graphArSrcIndex`, ...).
    pub index: String,
}

/// A datatype or a language: a constant of the mapping, or a column (`rml:datatypeMap`).
#[derive(Debug, Clone, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Spec {
    Constant(String),
    Column(String),
    /// A SQL expression over the map's row, `q`.
    Expr(String),
}

/// What a map makes of a row. A value is a SQL expression over the row, `q` (a column's name
/// is one): the lexical form a mapping spells, which for a number or a date is the mapping's
/// own rendering, not the engine's.
#[derive(Debug, Clone, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum Object {
    /// A literal.
    Literal {
        value: String,
        datatype: Spec,
        #[serde(default)]
        lang: Option<Spec>,
    },
    /// A vertex, by its index (an edge's destination).
    Node(NodeRef),
    /// An IRI spelled out; it is the vertex of that IRI where there is one. `vertices: false`
    /// states that none of its values is a vertex's IRI (a column of classes), so none is
    /// looked up.
    Iri {
        value: String,
        #[serde(default = "yes")]
        vertices: bool,
    },
    /// One IRI for every row (`rml:class`, a constant object map), with its vertex id when the
    /// IRI is a vertex's: the host resolves it once.
    Constant {
        iri: String,
        #[serde(default)]
        id: Option<i64>,
    },
    /// An RDF 1.2 triple term, in N-Triples.
    Triple { value: String },
}

/// A predicate-object map: the rows of `table`, each a triple `(subject, predicate, object)`.
#[derive(Debug, Clone, Deserialize)]
pub struct PropertyMap {
    /// A table (a SQL object name), or a `SELECT` (an RML logical source that is a query,
    /// such as one that unnests a list column).
    pub table: String,
    pub subject: NodeRef,
    pub predicate: String,
    pub object: Object,
}

impl Mapping {
    pub fn from_json(text: &str) -> Result<Self, SqlCompileError> {
        serde_json::from_str(text).map_err(|e| SqlCompileError::Relation(format!("the mapping: {e}")))
    }

    fn vertex(&self, at: usize) -> Result<&Vertex, SqlCompileError> {
        self.vertices
            .get(at)
            .ok_or_else(|| SqlCompileError::Relation(format!("the mapping names vertex type {at}, which it lacks")))
    }

    /// The node of the vertex `node` reads, as a term: its id, its text left out.
    fn node(&self, alias: &str, node: &NodeRef) -> Result<TermExpr, SqlCompileError> {
        let v = self.vertex(node.vertex)?;
        let id = compare(
            compare(number(v.offset), BinaryOperator::Plus, cast_big(col(alias, &node.index))),
            BinaryOperator::Plus,
            number(1),
        );
        Ok(TermExpr {
            kind: string(if v.blank { BLANK } else { IRI }),
            id,
            lex: string(""),
            datatype: string(""),
            lang: string(""),
        })
    }

    /// The dictionary: every vertex's id and text, `id, value`.
    pub(crate) fn dictionary(&self) -> Result<Query, SqlCompileError> {
        self.dictionary_of(None)
    }

    /// Whether the class `iri` (a mapping's constant, with its vertex id `id` where it is a
    /// vertex) can be `class` or one of its subclasses. The closure is the data's, so this is
    /// decided at compile time only by what cannot be in it: a class other than `class` is in
    /// it only as the subject of an `rdfs:subClassOf` triple, and a mapped subject is a vertex
    /// of a type some map of `rdfs:subClassOf` reads its subjects from. A constant class that is
    /// no such vertex is out, with its whole table, before the data is read.
    pub(crate) fn may_be_subclass(&self, iri: &str, id: Option<i64>, class: &str) -> bool {
        let sub_class_of = rudof_rdf::rdf_core::vocabs::RdfsVocab::rdfs_subclass_of_str();
        iri == class
            || id.and_then(|id| self.vertex_of(id)).is_some_and(|t| {
                self.maps
                    .iter()
                    .any(|m| m.predicate == sub_class_of.as_str() && m.subject.vertex == t)
            })
    }


    /// The vertex type of the id `id`: the one whose ids, after its offset, it falls among.
    pub(crate) fn vertex_of(&self, id: i64) -> Option<usize> {
        self.vertices
            .iter()
            .enumerate()
            .filter(|(_, v)| v.offset < id)
            .max_by_key(|(_, v)| v.offset)
            .map(|(at, _)| at)
    }

    /// The part of the dictionary of the vertex types `types` (see [`crate::validator::sql::reach`]).
    pub(crate) fn dictionary_among(&self, types: &std::collections::BTreeSet<usize>) -> Result<Query, SqlCompileError> {
        self.dictionary_where(|at, _| types.contains(&at))
    }

    /// The part of the dictionary that may hold `values`: the types whose subject bounds admit
    /// one of them; every type when `values` is `None`.
    pub(crate) fn dictionary_of(&self, values: Option<&[&str]>) -> Result<Query, SqlCompileError> {
        self.dictionary_where(|_, v| values.is_none_or(|values| values.iter().any(|x| v.may_hold(x))))
    }

    /// The dictionary of the vertex types `keep` admits.
    fn dictionary_where(&self, keep: impl Fn(usize, &Vertex) -> bool) -> Result<Query, SqlCompileError> {
        let mut bodies = Vec::new();
        for (at, v) in self.vertices.iter().enumerate() {
            if !keep(at, v) {
                continue;
            }
            let node = self.node(
                "v",
                &NodeRef {
                    vertex: at,
                    index: v.index.clone(),
                },
            )?;
            bodies.push(
                SelectBuilder::new(vec![item(node.id, "id"), item(col("v", &v.subject), "value")])
                    .from(table(&relation_name(&v.table)?, "v"))
                    .into_set_expr(),
            );
        }
        Ok(match union_all_of(bodies, true) {
            Some(body) => query(body),
            None => SelectBuilder::new(vec![item(number(0), "id"), item(string(""), "value")])
                .filter(boolean(false))
                .into_query(),
        })
    }

    /// The dictionary's rows of the ids `among` holds ([`Among`]): each vertex type's subject
    /// read at those ids' rows alone, by its index column. The report's text was the dictionary
    /// filtered by the results' ids, a test of the id each row makes, which the engine evaluates
    /// after reading every subject of every type the results can be of: 128 MB for each window
    /// of 8,192 proteins of the human proteome, whose results spell a few hundred nodes.
    ///
    /// One query per vertex type, for the host to run one after another: as one `UNION ALL`,
    /// DuckDB held every branch's scan and semi-join at once, and the 66 types the human
    /// proteome's results can be of ran out of 96 MB where each alone takes a few.
    pub(crate) fn dictionary_at(&self, among: &Among) -> Result<Vec<Query>, SqlCompileError> {
        let mut bodies = Vec::new();
        for (at, v) in self.vertices.iter().enumerate() {
            if among.types.as_ref().is_some_and(|t| !t.contains(&at)) {
                continue;
            }
            let node = NodeRef {
                vertex: at,
                index: v.index.clone(),
            };
            let id = self.node("q", &node)?.id;
            let m = PropertyMap {
                table: v.table.clone(),
                subject: node,
                predicate: String::new(),
                object: Object::Constant {
                    iri: String::new(),
                    id: None,
                },
            };
            bodies.push(
                SelectBuilder::new(vec![item(id, "id"), item(col("q", &v.subject), "value")])
                    .from(table(&relation_name(&v.table)?, "q"))
                    .filter(self.subject_among(&m, &among.ids, true)?)
                    .into_query(),
            );
        }
        Ok(bodies)
    }

    /// The triples of one map, as the pair columns `s_*`, `o_*`; `p` too when `with_p`.
    /// The vertex ids the nodes of type `at` take: after its offset, and up to the next type's.
    fn span(&self, at: usize) -> Result<(i64, Option<i64>), SqlCompileError> {
        let v = self.vertex(at)?;
        let next = self.vertices.iter().map(|w| w.offset).filter(|o| *o > v.offset).min();
        Ok((v.offset, next))
    }

    /// Whether the subject of the map's row `q` is one of the ids `among` holds (a one-column
    /// query): its index among theirs, less the offset, so that the test is on the stored
    /// column, which the engine prunes by ([`Among`]).
    /// When not `exact`, it is only between the least and greatest of them ([`Among`]).
    fn subject_among(&self, m: &PropertyMap, among: &Query, exact: bool) -> Result<Expr, SqlCompileError> {
        self.index_among(m, col("q", &m.subject.index), among, exact)
    }

    /// [`Self::subject_among`] of the index `index`, an expression of the map's subject index.
    fn index_among(&self, m: &PropertyMap, index: Expr, among: &Query, exact: bool) -> Result<Expr, SqlCompileError> {
        let (offset, next) = self.span(m.subject.vertex)?;
        let id = col("a", "id");
        let mut within = compare(id.clone(), BinaryOperator::Gt, number(offset));
        if let Some(next) = next {
            within = and(within, compare(id.clone(), BinaryOperator::LtEq, number(next)));
        }
        let of = |e: Expr| {
            SelectBuilder::new(vec![SelectItem::UnnamedExpr(compare(e, BinaryOperator::Minus, number(offset + 1)))])
                .from(derived(among.clone(), "a"))
                .filter(within.clone())
                .into_query()
        };
        let index = Box::new(cast_big(index));
        Ok(if exact {
            Expr::InSubquery { expr: index, subquery: Box::new(of(id)), negated: false }
        } else {
            Expr::Between {
                expr: index,
                negated: false,
                low: Box::new(scalar(of(function("min", vec![id.clone()])))),
                high: Box::new(scalar(of(function("max", vec![id])))),
            }
        })
    }

    /// The triples of one map, as the pair columns `s_*`, `o_*`, and `p` too when `with_p`; only
    /// those whose subject is among the ids of `among`, or, when not `exact`, between the least
    /// and greatest of them ([`Among`]).
    fn map_among(
        &self,
        m: &PropertyMap,
        dictionary: &TableFactor,
        with_p: bool,
        among: Option<&Query>,
        exact: bool,
    ) -> Result<Query, SqlCompileError> {
        let mut from = source(&m.table)?;
        // A logical source that is a query is tested inside it, before what it computes: an
        // `UNNEST` of a list column, which DuckDB pushes no filter below, unnested the whole
        // column for a test of a few rows (Swiss-Prot's 518 k `type` lists, per class tested).
        if let (Some(among), TableFactor::Derived { subquery, .. }) = (among, &mut from)
            && let SetExpr::Select(select) = subquery.body.as_mut()
            && select.projection.iter().any(|p| projects(p, &m.subject.index))
        {
            let test = self.index_among(m, Expr::Identifier(ident(&m.subject.index)), among, exact)?;
            select.selection = Some(match select.selection.take() {
                Some(w) => and(w, test),
                None => test,
            });
        }
        let subject = self.node("q", &m.subject)?;
        let (object, present) = match &m.object {
            Object::Literal { value, datatype, lang } => {
                let value = expr(value)?;
                let object = TermExpr {
                    kind: string(LITERAL),
                    id: number(0),
                    lex: cast_text(value.clone()),
                    datatype: spec(datatype)?,
                    lang: lang.as_ref().map(spec).transpose()?.unwrap_or_else(|| string("")),
                };
                (object, is_not_null(value))
            },
            Object::Node(node) => (self.node("q", node)?, is_not_null(col("q", &node.index))),
            Object::Iri { value, vertices: false } => {
                let value = cast_text(expr(value)?);
                (spelled_iri(value.clone()), is_not_null(value))
            },
            Object::Iri { value, vertices: true } => {
                let value = cast_text(expr(value)?);
                // The vertex of that IRI, where the data has one: one term for one node.
                let lookup = SelectBuilder::new(vec![SelectItem::UnnamedExpr(col("d", "id"))])
                    .from(dictionary.clone())
                    .filter(eq(col("d", "value"), value.clone()))
                    .into_query();
                let found = scalar(lookup);
                let object = TermExpr {
                    kind: string(IRI),
                    id: function("COALESCE", vec![found.clone(), number(0)]),
                    lex: case(vec![(is_null(found), value.clone())], string("")),
                    datatype: string(""),
                    lang: string(""),
                };
                (object, is_not_null(value))
            },
            Object::Constant { iri, id: None } => (spelled_iri(string(iri)), boolean(true)),
            Object::Constant { iri: _, id: Some(id) } => (
                TermExpr {
                    kind: string(IRI),
                    id: number(*id),
                    lex: string(""),
                    datatype: string(""),
                    lang: string(""),
                },
                boolean(true),
            ),
            Object::Triple { value } => {
                let value = cast_text(expr(value)?);
                let object = TermExpr {
                    kind: string(TRIPLE),
                    id: number(0),
                    lex: value.clone(),
                    datatype: string(""),
                    lang: string(""),
                };
                (object, is_not_null(value))
            },
        };
        let mut items = subject.items("s");
        if with_p {
            items.push(item(string(&m.predicate), PREDICATE_COLUMN));
        }
        items.extend(object.items("o"));
        let mut condition = and(is_not_null(col("q", &m.subject.index)), present);
        if let Some(among) = among {
            condition = and(condition, self.subject_among(m, among, exact)?);
        }
        Ok(SelectBuilder::new(items).from(from).filter(condition).into_query())
    }

    /// The subjects, `n_*`, of the maps of `predicate` whose object is one of a set of nodes,
    /// the instances of a class: `predicate` is `rdf:type` and the set the class and its
    /// subclasses. `among` names a one-row relation of the set as two lists, `ids` (its vertices'
    /// ids) and `spelled` (the IRIs that are no vertex's). A map whose object is a constant
    /// (`rml:class`) is its whole table or none of it, decided once by that constant; a map
    /// whose object varies is filtered row by row against the lists. No row of the data is
    /// joined to the set: DuckDB, which cannot estimate a recursive closure, built its hash
    /// table on the data's side of that join, every `rdf:type` of the graph in five text
    /// columns. On Swiss-Prot that was `sh:targetClass up:Gene` spilling 3.4 GB under 4 GB;
    /// on the human proteome one vertex type's 2.3 M `rdf:type` rows alone ran out of 256 MB.
    ///
    /// *What would reverse it:* an engine whose optimizer bounds a recursive CTE's size, so
    /// that the closure is the build side of a join; or an `rml:class` that is not a constant.
    pub(crate) fn instances(
        &self,
        predicate: &str,
        class: &str,
        dictionary: &TableFactor,
        among: &str,
        nodes: Option<&Among>,
    ) -> Result<Option<Query>, SqlCompileError> {
        let list = |column: &str| {
            scalar(
                SelectBuilder::new(vec![SelectItem::UnnamedExpr(col("k", column))])
                    .from(cte_ref(among, "k"))
                    .into_query(),
            )
        };
        let has = |column: &str, value: Expr| function("list_contains", vec![list(column), value]);
        let mut bodies = Vec::new();
        for m in self.maps.iter().filter(|m| m.predicate == predicate) {
            if nodes.is_some_and(|n| n.types.as_ref().is_some_and(|t| !t.contains(&m.subject.vertex))) {
                continue;
            }
            let ids = nodes.map(|n| &n.ids);
            let subject = self.node("q", &m.subject)?;
            let body = match &m.object {
                Object::Constant { iri, id } if !self.may_be_subclass(iri, *id, class) => continue,
                Object::Constant { iri, id } => {
                    let member = match id {
                        Some(id) => has("ids", number(*id)),
                        None => has("spelled", string(iri)),
                    };
                    let mut condition = and(is_not_null(col("q", &m.subject.index)), member);
                    if let Some(ids) = ids {
                        condition = and(condition, self.subject_among(m, ids, true)?);
                    }
                    SelectBuilder::new(subject.items("n")).from(source(&m.table)?).filter(condition)
                }
                _ => {
                    let o = TermExpr::columns("t", "o");
                    let member = case(
                        vec![(
                            compare(o.id.clone(), BinaryOperator::NotEq, number(0)),
                            has("ids", o.id.clone()),
                        )],
                        and(o.is_kind(IRI), has("spelled", o.lex.clone())),
                    );
                    SelectBuilder::new(TermExpr::columns("t", "s").items("n"))
                        .from(derived(self.map_among(m, dictionary, false, ids, true)?, "t"))
                        .filter(member)
                }
            };
            bodies.push(body.into_set_expr());
        }
        Ok(union_all_of(bodies, true).map(query))
    }

    /// The pairs of every map with `predicate`, or every map's triples when `None`.
    pub(crate) fn triples(&self, predicate: Option<&str>, dictionary: &TableFactor) -> Result<Query, SqlCompileError> {
        self.triples_among(predicate, None, dictionary, false, None)
    }

    /// Whether one group of maps, of one predicate and one vertex type of subjects, makes no
    /// triple twice: two maps can make one triple only with objects that may be equal (not two
    /// distinct constants), and one map only when it is not a column of its vertex type's own
    /// table read row by row (an edge table, an unnested list).
    ///
    /// *What would reverse it:* a vertex table with two rows of one index.
    fn is_set(&self, group: &[&PropertyMap]) -> bool {
        let row_wise = |m: &PropertyMap| {
            self.vertices.get(m.subject.vertex).is_some_and(|v| v.table == m.table && v.index == m.subject.index)
        };
        let constants: Option<std::collections::BTreeSet<&str>> = group
            .iter()
            .map(|m| match &m.object {
                Object::Constant { iri, .. } if row_wise(m) => Some(iri.as_str()),
                _ => None,
            })
            .collect();
        match group {
            [m] => row_wise(m),
            _ => constants.is_some_and(|c| c.len() == group.len()),
        }
    }

    /// Whether the triples of `predicate` with subjects among `subjects` are a set as each map
    /// reads them, with no `DISTINCT` ([`Self::is_set`]).
    pub(crate) fn is_set_among(&self, predicate: &str, subjects: Option<&std::collections::BTreeSet<usize>>) -> bool {
        let mut groups: std::collections::BTreeMap<usize, Vec<&PropertyMap>> = Default::default();
        for m in &self.maps {
            if predicate == m.predicate && subjects.is_none_or(|s| s.contains(&m.subject.vertex)) {
                groups.entry(m.subject.vertex).or_default().push(m);
            }
        }
        groups.values().all(|g| self.is_set(g))
    }

    /// [`Self::triples`] of the maps whose subjects are of the vertex types `subjects`, or of
    /// every map when `None`; read only between the least and greatest of the ids `among`
    /// holds, for a reader that joins the triples to those nodes after ([`Among`]).
    pub(crate) fn triples_among(
        &self,
        predicate: Option<&str>,
        subjects: Option<&std::collections::BTreeSet<usize>>,
        dictionary: &TableFactor,
        bag: bool,
        among: Option<&Query>,
    ) -> Result<Query, SqlCompileError> {
        // A set, with `DISTINCT` only where a triple can come twice ([`Self::is_set`]), and
        // only over that group of maps: a `DISTINCT` over every pair of a predicate was one
        // hash table of all of them before any join could narrow it (Swiss-Prot's
        // `up:modified`, the `rdf:type` of every vertex for a Shape Fragment's class walks).
        // `bag` leaves the duplicates for the reader to remove after its own join.
        let mut groups: std::collections::BTreeMap<(usize, &str), Vec<&PropertyMap>> = Default::default();
        for m in &self.maps {
            if predicate.is_none_or(|p| p == m.predicate) && subjects.is_none_or(|s| s.contains(&m.subject.vertex)) {
                groups.entry((m.subject.vertex, m.predicate.as_str())).or_default().push(m);
            }
        }
        let mut bodies = Vec::new();
        for group in groups.values() {
            let mut parts = Vec::new();
            for m in group {
                parts.push(self.map_among(m, dictionary, predicate.is_none(), among, false)?.body.as_ref().clone());
            }
            let union = union_all_of(parts, true).expect("a group has a map");
            bodies.push(match bag || self.is_set(group) {
                true => union,
                false => SelectBuilder::new(vec![SelectItem::Wildcard(Default::default())])
                    .distinct()
                    .from(derived(query(union), "g"))
                    .into_set_expr(),
            });
        }
        Ok(match union_all_of(bodies, true) {
            Some(body) => query(body),
            None => {
                let none = TermExpr {
                    kind: string(""),
                    id: number(0),
                    lex: string(""),
                    datatype: string(""),
                    lang: string(""),
                };
                let mut items = none.items("s");
                if predicate.is_none() {
                    items.push(item(string(""), PREDICATE_COLUMN));
                }
                items.extend(none.items("o"));
                SelectBuilder::new(items)
                    .filter(boolean(false))
                    .into_query()
            },
        })
    }
}

fn yes() -> bool {
    true
}

/// An IRI that is no vertex's, spelled out.
fn spelled_iri(value: Expr) -> TermExpr {
    TermExpr {
        kind: string(IRI),
        id: number(0),
        lex: value,
        datatype: string(""),
        lang: string(""),
    }
}

/// Whether the item projects the column `name` of its `FROM` as itself.
fn projects(item: &SelectItem, name: &str) -> bool {
    match item {
        SelectItem::UnnamedExpr(Expr::Identifier(i)) => i.value == name,
        SelectItem::ExprWithAlias { expr: Expr::Identifier(i), alias } => i.value == name && alias.value == name,
        _ => false,
    }
}

/// A map's logical source as `q`: a table, or a query.
fn source(text: &str) -> Result<TableFactor, SqlCompileError> {
    if text.trim_start().to_ascii_uppercase().starts_with("SELECT") {
        let dialect = GenericDialect {};
        let mut statements = Parser::parse_sql(&dialect, text)
            .map_err(|e| SqlCompileError::Relation(format!("the logical source {text}: {e}")))?;
        match (statements.pop(), statements.is_empty()) {
            (Some(Statement::Query(q)), true) => Ok(derived(*q, "q")),
            _ => Err(SqlCompileError::Relation(format!("the logical source {text}: not one query"))),
        }
    } else {
        Ok(table(&relation_name(text)?, "q"))
    }
}

/// A SQL expression of the mapping.
fn expr(text: &str) -> Result<Expr, SqlCompileError> {
    let dialect = GenericDialect {};
    Parser::new(&dialect)
        .try_with_sql(text)
        .and_then(|mut p| p.parse_expr())
        .map_err(|e| SqlCompileError::Relation(format!("the expression {text}: {e}")))
}

fn spec(s: &Spec) -> Result<Expr, SqlCompileError> {
    Ok(match s {
        Spec::Constant(c) => string(c),
        Spec::Column(c) => function("COALESCE", vec![cast_text(col("q", c)), string("")]),
        Spec::Expr(e) => function("COALESCE", vec![cast_text(expr(e)?), string("")]),
    })
}

fn cast_text(e: Expr) -> Expr {
    cast(e, DataType::Varchar(None), CastKind::Cast)
}

fn cast_big(e: Expr) -> Expr {
    cast(e, DataType::BigInt(None), CastKind::Cast)
}
