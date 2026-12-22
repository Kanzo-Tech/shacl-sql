//! The compiler in the browser: a shapes graph and a GraphAr mapping in, the SQL script out, run
//! by DuckDB-wasm through a function the page passes; the report is built here, by the same code
//! as on native DuckDB.
use js_sys::{Array, Function, Promise};
use rudof_rdf::rdf_core::RDFFormat;
use rudof_rdf::rdf_impl::ReaderMode;
use shacl::ir::IRSchema;
use shacl_sql::validator::sql::{Mapping, Row, SqlEngine, script_fragment_mapped, script_mapped, validate_mapped};
use wasm_bindgen::prelude::*;
use wasm_bindgen_futures::JsFuture;

fn schema(shapes: &str) -> Result<IRSchema, JsError> {
    IRSchema::from_str(shapes, &RDFFormat::Turtle, None, &ReaderMode::Strict).map_err(|e| JsError::new(&format!("shapes: {e}")))
}

fn mapping(json: &str) -> Result<Mapping, JsError> {
    Mapping::from_json(json).map_err(|e| JsError::new(&format!("mapping: {e}")))
}

/// The statements of the validation of the GraphAr graph `mapping` (JSON) describes under the
/// shapes graph `shapes` (Turtle): the setup, the report query, then the teardown.
#[wasm_bindgen]
pub fn compile(shapes: &str, mapping_json: &str) -> Result<Vec<String>, JsError> {
    script_mapped(&schema(shapes)?, mapping(mapping_json)?).map_err(|e| JsError::new(&format!("compile: {e}")))
}

/// The statements that write the Shape Fragment of the GraphAr graph `mapping` describes under
/// `shapes` to the table `into`: its triples, each node spelled beside its vertex id.
#[wasm_bindgen]
pub fn compile_fragment(shapes: &str, mapping_json: &str, into: &str) -> Result<Vec<String>, JsError> {
    script_fragment_mapped(&schema(shapes)?, mapping(mapping_json)?, into)
        .map_err(|e| JsError::new(&format!("compile: {e}")))
}

/// DuckDB-wasm, reached through `query(sql, rows)`: a promise of nothing for a statement, or,
/// when `rows`, of the rows, arrays of strings or `null`.
struct Js(Function);

impl Js {
    async fn call(&self, sql: &str, rows: bool) -> Result<JsValue, String> {
        let promise: Promise = self
            .0
            .call2(&JsValue::NULL, &JsValue::from_str(sql), &JsValue::from_bool(rows))
            .map_err(|e| format!("{e:?}"))?
            .dyn_into()
            .map_err(|_| "query did not return a promise".to_owned())?;
        JsFuture::from(promise)
            .await
            .map_err(|e| e.as_string().unwrap_or_else(|| format!("{e:?}")))
    }
}

impl SqlEngine for Js {
    type Error = String;

    async fn execute(&self, sql: &str) -> Result<(), String> {
        self.call(sql, false).await.map(|_| ())
    }

    async fn rows(&self, sql: &str) -> Result<Vec<Row>, String> {
        let rows: Array = self.call(sql, true).await?.dyn_into().map_err(|_| "rows are not an array".to_owned())?;
        Ok(rows
            .iter()
            .map(|r| Array::from(&r).iter().map(|c| c.as_string()).collect())
            .collect())
    }
}

/// Validates the graph `mapping_json` describes under `shapes`, running every statement through
/// `query`; resolves to the results as JSON: `focus, path, value, component, severity, shape`.
#[wasm_bindgen]
pub async fn validate(shapes: String, mapping_json: String, query: Function) -> Result<String, JsError> {
    let report = validate_mapped(&schema(&shapes)?, mapping(&mapping_json)?, None, &Js(query))
        .await
        .map_err(|e| JsError::new(&e.to_string()))?;
    let text = |o: Option<String>| o.map(serde_json::Value::String).unwrap_or(serde_json::Value::Null);
    let results: Vec<serde_json::Value> = report
        .results()
        .iter()
        .map(|r| {
            serde_json::json!({
                "focus": r.focus_node().to_string(),
                "path": text(r.path().map(|p| p.to_string())),
                "value": text(r.value().map(|v| v.to_string())),
                "component": r.constraint_component().to_string(),
                "severity": format!("{:?}", r.severity()),
                "shape": text(r.source().map(|s| s.to_string())),
            })
        })
        .collect();
    let unchecked: Vec<String> = report.unchecked().iter().map(|u| format!("{u:?}")).collect();
    Ok(serde_json::json!({ "results": results, "unchecked": unchecked }).to_string())
}
