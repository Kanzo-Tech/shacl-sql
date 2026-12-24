//! A GraphAr graph read through its mapping, where each vertex type's `rdf:type` is a constant of
//! the map: a class that no map types has no instances, and a value of an `sh:or` of two
//! `sh:class` that is of neither class is a result, read whole or a window of focus nodes at a
//! time. (A class extent that no map could make was every `rdf:type` pair of the graph, so the
//! `sh:or` conformed; and a restriction read its inline nodes twice.)
#![cfg(not(target_family = "wasm"))]

use rudof_rdf::rdf_core::RDFFormat;
use rudof_rdf::rdf_impl::ReaderMode;
use shacl::ir::IRSchema;
use shacl_sql::validator::sql::{DuckDbEngine, Mapping, validate_mapped};

/// p1 has the sequences s1, a Simple_Sequence, and s2, a Modified_Sequence; p2 has s3, a
/// Simple_Sequence. Vertex ids: s2 1, p1 2, p2 3, s1 4, s3 5.
const TABLES: &str = r#"
ATTACH ':memory:' AS g;
CREATE TABLE g."Modified_Sequence" AS SELECT 0::BIGINT AS _graphArVertexIndex, 'http://ex/s2' AS subject;
CREATE TABLE g."Protein" AS SELECT * FROM (VALUES (0::BIGINT, 'http://ex/p1'), (1::BIGINT, 'http://ex/p2')) t(_graphArVertexIndex, subject);
CREATE TABLE g."Simple_Sequence" AS SELECT * FROM (VALUES (0::BIGINT, 'http://ex/s1'), (1::BIGINT, 'http://ex/s3')) t(_graphArVertexIndex, subject);
CREATE TABLE g."Protein_sequence_Modified_Sequence" AS SELECT 0::BIGINT AS _graphArSrcIndex, 0::BIGINT AS _graphArDstIndex;
CREATE TABLE g."Protein_sequence_Simple_Sequence" AS SELECT * FROM (VALUES (0::BIGINT, 0::BIGINT), (1::BIGINT, 1::BIGINT)) t(_graphArSrcIndex, _graphArDstIndex);
CREATE TABLE proteins AS SELECT 'I' AS s_type, range AS s_id, '' AS s_value FROM range(2, 4);
"#;

const MAPPING: &str = r#"{"vertices": [{"table": "g.\"Modified_Sequence\"", "index": "_graphArVertexIndex", "subject": "subject", "offset": 0}, {"table": "g.\"Protein\"", "index": "_graphArVertexIndex", "subject": "subject", "offset": 1}, {"table": "g.\"Simple_Sequence\"", "index": "_graphArVertexIndex", "subject": "subject", "offset": 3}], "maps": [{"table": "g.\"Modified_Sequence\"", "subject": {"vertex": 0, "index": "_graphArVertexIndex"}, "predicate": "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", "object": {"kind": "constant", "iri": "http://purl.uniprot.org/core/Modified_Sequence"}}, {"table": "g.\"Protein\"", "subject": {"vertex": 1, "index": "_graphArVertexIndex"}, "predicate": "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", "object": {"kind": "constant", "iri": "http://purl.uniprot.org/core/Protein"}}, {"table": "g.\"Simple_Sequence\"", "subject": {"vertex": 2, "index": "_graphArVertexIndex"}, "predicate": "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", "object": {"kind": "constant", "iri": "http://purl.uniprot.org/core/Simple_Sequence"}}, {"table": "g.\"Protein_sequence_Modified_Sequence\"", "subject": {"vertex": 1, "index": "_graphArSrcIndex"}, "predicate": "http://purl.uniprot.org/core/sequence", "object": {"kind": "node", "vertex": 0, "index": "_graphArDstIndex"}}, {"table": "g.\"Protein_sequence_Simple_Sequence\"", "subject": {"vertex": 1, "index": "_graphArSrcIndex"}, "predicate": "http://purl.uniprot.org/core/sequence", "object": {"kind": "node", "vertex": 2, "index": "_graphArDstIndex"}}]}"#;

const OR: &str = "[ sh:path up:sequence ; sh:or ( [ sh:class up:Simple_Sequence ] [ sh:class up:External_Sequence ] ) ]";
const CLASS: &str = "[ sh:path up:sequence ; sh:class up:Simple_Sequence ]";

/// The results of the shape of `properties` targeting up:Protein, as `(focus, value, component)`.
fn results(properties: &[&str], focus: Option<&str>) -> Vec<(String, String, String)> {
    let shapes = format!(
        "@prefix sh: <http://www.w3.org/ns/shacl#> .\n@prefix up: <http://purl.uniprot.org/core/> .\n\
         <http://ex/shapes#S> a sh:NodeShape ; sh:targetClass up:Protein ; sh:property {} .",
        properties.join(" , ")
    );
    let schema =
        IRSchema::from_str(&shapes, &RDFFormat::Turtle, None, &ReaderMode::Strict).expect("shapes");
    let engine = DuckDbEngine::in_memory().expect("duckdb");
    engine.connection().execute_batch(TABLES).expect("tables");
    let mapping = Mapping::from_json(MAPPING).expect("mapping");
    let report = futures::executor::block_on(validate_mapped(&schema, mapping, focus, &engine))
        .expect("validates");
    let mut out: Vec<_> = report
        .results()
        .iter()
        .map(|r| {
            let component = r.constraint_component().to_string();
            (
                r.focus_node().to_string(),
                r.value().map(ToString::to_string).unwrap_or_default(),
                component
                    .rsplit('#')
                    .next()
                    .unwrap_or_default()
                    .trim_end_matches('>')
                    .to_owned(),
            )
        })
        .collect();
    out.sort();
    out
}

fn s2(component: &str) -> (String, String, String) {
    (
        "http://ex/p1".to_owned(),
        "http://ex/s2".to_owned(),
        component.to_owned(),
    )
}

#[test]
fn a_value_of_neither_class_of_an_or_is_a_result_though_the_data_never_names_one() {
    assert_eq!(results(&[OR], None), vec![s2("OrConstraintComponent")]);
}

#[test]
fn a_value_of_another_class_is_a_result() {
    assert_eq!(
        results(&[CLASS], None),
        vec![s2("ClassConstraintComponent")]
    );
}

#[test]
fn a_window_of_focus_nodes_gives_the_results_of_its_nodes() {
    assert_eq!(
        results(&[OR, CLASS], Some("proteins")),
        vec![s2("ClassConstraintComponent"), s2("OrConstraintComponent")]
    );
}
