//! What this crate reads of rudof's compiled shapes graph that rudof does not
//! say in one call. Every reading of upstream's IR that is not a plain accessor
//! is here, so a rudof release that changes it changes this file.

use rudof_iri::IriS;
use rudof_rdf::rdf_core::term::Object;
use rudof_rdf::rdf_core::term::literal::ConcreteLiteral;
use shacl::ir::{IRComponent, IRNodeExpr, IRSchema, IRShape, ShapeLabelIdx};
use std::collections::HashSet;

/// The constant a node expression is, when it is one: an IRI or a literal.
pub fn constant(expr: &IRNodeExpr) -> Option<Object> {
    match expr {
        IRNodeExpr::Iri(iri) => Some(Object::Iri(iri.iri().clone())),
        IRNodeExpr::Literal(lit) => Some(Object::Literal(lit.literal().clone())),
        _ => None,
    }
}

/// Whether `sh:deactivated` switches the shape off: `None` when its value is
/// an expression this crate does not evaluate.
pub fn deactivated(shape: &IRShape) -> Option<bool> {
    match shape.deactivated() {
        None => Some(false),
        Some(expr) => match constant(expr)? {
            Object::Literal(ConcreteLiteral::BooleanLiteral(b)) => Some(b),
            Object::Literal(lit) => Some(lit.lexical_form() == "true"),
            _ => Some(false),
        },
    }
}

/// The shapes the component refers to, with the polarity a conforming value
/// node has against each: `sh:not` flips it.
pub fn shapes(component: &IRComponent) -> Vec<(ShapeLabelIdx, bool)> {
    let pos = |s: &ShapeLabelIdx| (*s, true);
    match component {
        IRComponent::Or(c) => c.shapes().iter().map(pos).collect(),
        IRComponent::And(c) => c.shapes().iter().map(pos).collect(),
        IRComponent::Xone(c) => c.shapes().iter().map(pos).collect(),
        IRComponent::Not(c) => vec![(*c.shape(), false)],
        IRComponent::Node(c) => vec![pos(c.shape())],
        // The sibling shapes are compared, not depended on.
        IRComponent::QualifiedValueShape(qvs) => vec![pos(qvs.shape())],
        _ => Vec::new(),
    }
}

/// The shapes that take part in a cycle of references.
pub fn recursive(schema: &IRSchema) -> HashSet<ShapeLabelIdx> {
    schema
        .recursion_kinds()
        .into_iter()
        .filter(|(_, kind)| !matches!(kind, shacl::ir::dg::ShapeRecursionKind::NonRecursive))
        .filter_map(|(label, _)| schema.get_idx(label).copied())
        .collect()
}

/// `rdfs:member`, which rudof's vocabulary does not name.
pub fn rdfs_member() -> IriS {
    IriS::new_unchecked("http://www.w3.org/2000/01/rdf-schema#member")
}

/// SPARQL 1.1 §17.3's ordering of two terms, `None` where it has none: numerics
/// by value across XSD numeric types, date-times in time, strings and same-typed
/// literals by lexical form; IRIs < blank nodes < literals otherwise.
pub fn sparql_compare(a: &Object, b: &Object) -> Option<std::cmp::Ordering> {
    use std::cmp::Ordering;
    match (a, b) {
        (Object::Iri(a), Object::Iri(b)) => Some(a.cmp(b)),
        (Object::BlankNode(a), Object::BlankNode(b)) => Some(a.cmp(b)),
        (Object::Literal(a), Object::Literal(b)) => literal_compare(a, b),
        (Object::Iri(_), _) => Some(Ordering::Less),
        (Object::BlankNode(_), Object::Iri(_)) => Some(Ordering::Greater),
        (Object::BlankNode(_), Object::Literal(_)) => Some(Ordering::Less),
        (Object::Literal(_), Object::Iri(_) | Object::BlankNode(_)) => Some(Ordering::Greater),
        _ => None,
    }
}

fn literal_compare(a: &ConcreteLiteral, b: &ConcreteLiteral) -> Option<std::cmp::Ordering> {
    if let (Some(a), Some(b)) = (numeric(a), numeric(b)) {
        return a.partial_cmp(&b);
    }
    match (a, b) {
        (ConcreteLiteral::DatetimeLiteral(x), ConcreteLiteral::DatetimeLiteral(y)) => x.partial_cmp(y),
        (
            ConcreteLiteral::StringLiteral { lexical_form: x, .. },
            ConcreteLiteral::StringLiteral { lexical_form: y, .. },
        ) => Some(x.cmp(y)),
        (ConcreteLiteral::BooleanLiteral(x), ConcreteLiteral::BooleanLiteral(y)) => Some(x.cmp(y)),
        (
            ConcreteLiteral::DatatypeLiteral { lexical_form: x, datatype: dx },
            ConcreteLiteral::DatatypeLiteral { lexical_form: y, datatype: dy },
        ) if dx == dy => Some(x.cmp(y)),
        _ => None,
    }
}

/// The value of a well-formed literal of an XSD numeric type. rudof's own
/// reading leaves `xsd:int` out.
fn numeric(lit: &ConcreteLiteral) -> Option<rudof_rdf::rdf_core::term::literal::NumericLiteral> {
    lit.numeric_value().or_else(|| match lit {
        ConcreteLiteral::DatatypeLiteral { lexical_form, datatype }
            if datatype.to_string().trim_matches(|c| c == '<' || c == '>') == "http://www.w3.org/2001/XMLSchema#int" =>
        {
            lexical_form
                .parse::<i32>()
                .ok()
                .map(|n| rudof_rdf::rdf_core::term::literal::NumericLiteral::Integer(i128::from(n)))
        },
        _ => None,
    })
}
