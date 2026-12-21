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
    SelectBuilder, and_all, case, col, cte, cte_ref, derived, eq, exists, function, item, join, number, one_of,
    parse_object_name, is_null, query, scalar, string, table, union, with,
};
use crate::validator::sql::term::{BLANK, EncodedTerm, IRI, TermExpr, encode_object};
use rudof_rdf::rdf_core::term::Object;
use rudof_iri::IriS;
use rudof_rdf::rdf_core::vocabs::{RdfVocab, RdfsVocab};
use sqlparser::ast::{ObjectName, Query, SelectItem, TableFactor};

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
    table: ObjectName,
    focus: Option<ObjectName>,
    dictionary: Option<ObjectName>,
}

impl Triples {
    /// The relation named `table`, a SQL object name (`triples`,
    /// `"job".triples`, `"My Triples"`), and `focus`, the name of a relation
    /// whose `s_type, s_id, s_value` are nodes, spelled as the triples' subjects.
    pub(crate) fn new(table: &str, focus: Option<&str>) -> Result<Self, SqlCompileError> {
        Ok(Self {
            table: relation(table)?,
            focus: focus.map(relation).transpose()?,
            dictionary: None,
        })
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
        if let Some(dictionary) = &self.dictionary
            && (encoded[0] == IRI || encoded[0] == BLANK)
        {
            let lookup = SelectBuilder::new(vec![SelectItem::UnnamedExpr(col("d", "id"))])
                .from(table(dictionary, "d"))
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
        let Some(dictionary) = &self.dictionary else {
            return t.clone();
        };
        let lookup = SelectBuilder::new(vec![SelectItem::UnnamedExpr(col("d", "value"))])
            .from(table(dictionary, "d"))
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

    /// The subject and object of every triple with `predicate`.
    pub(crate) fn predicate(&self, predicate: &IriS) -> Query {
        let mut items = Self::subject("t").items("s");
        items.extend(TermExpr::columns("t", "o").items("o"));
        SelectBuilder::new(items)
            .from(table(&self.table, "t"))
            .filter(eq(col("t", PREDICATE_COLUMN), string(predicate.as_str())))
            .into_query()
    }

    /// Every triple: the pair columns plus `p`.
    pub(crate) fn all(&self) -> Query {
        let mut items = Self::subject("t").items("s");
        items.push(item(col("t", PREDICATE_COLUMN), PREDICATE_COLUMN));
        items.extend(TermExpr::columns("t", "o").items("o"));
        SelectBuilder::new(items).from(table(&self.table, "t")).into_query()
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
            .from(table(&self.table, "t"))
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
        let class_term = self.constant(&[IRI.to_owned(), class.as_str().to_owned(), String::new(), String::new()]);
        // WITH RECURSIVE sub AS (class UNION the subclasses of a sub)
        let seed = SelectBuilder::new(class_term.items("c"));
        let step = SelectBuilder::new(TermExpr::columns("e", "s").items("c"))
            .from(derived(self.predicate(&RdfsVocab::rdfs_subclass_of_str()), "e"))
            .join(join(
                cte_ref("sub", "sub"),
                TermExpr::columns("e", "o").same(&TermExpr::columns("sub", "c")),
            ));
        let sub = query(union(seed.into_set_expr(), step.into_set_expr(), false));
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
