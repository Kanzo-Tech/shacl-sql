//! shacl-sql in the browser. `Shapes` parses a SHACL shapes graph and validates, or writes the
//! Shape Fragment of, a triples relation on the page's engine; `compile`, `compile_fragment` and
//! `validate` do the same over a GraphAr graph through its mapping. Every statement runs on the
//! page's DuckDB; the report is built here, by the same code as on native DuckDB.
use js_sys::{Array, Function, Promise, Reflect};
use rudof_rdf::rdf_core::RDFFormat;
use rudof_rdf::rdf_core::term::Object;
use rudof_rdf::rdf_impl::ReaderMode;
use serde::{Deserialize, Serialize};
use shacl::ir::{IRSchema, IRShape};
use shacl::types::Target;
use shacl_sql::validator::sql::{
    Mapping, Row, SqlEngine, fragment, script_fragment_mapped, script_mapped, validate as validate_table, validate_mapped,
};
use tsify::{Ts, Tsify};
use wasm_bindgen::prelude::*;
use wasm_bindgen_futures::JsFuture;

mod engine;
mod findings;

use engine::JsEngine;
use findings::{FindingOptions, UncheckedShape};

#[wasm_bindgen(typescript_custom_section)]
const TS_TYPES: &'static str = r#"
/** The page's SQL engine, which `@kanzo-tech/mosaic`'s `engine()` is. */
export interface Engine {
  query(sql: string, options: { readonly signal: AbortSignal }): Promise<Table>;
}

/** An answer, in columns: the part of an Arrow table shacl-sql reads, each column by name. */
export interface Table {
  readonly numRows: number;
  /** One column by name, or `null` when the answer has none of that name. */
  getChild(name: string): { get(index: number): unknown } | null;
}

/**
 * What `Shapes.parse` throws. When the Turtle parser places the syntax error, `line` and `column`
 * are where it starts, from 1; an error it does not place (a SHACL error in a graph that parsed)
 * has neither.
 */
export interface ShapesError extends Error {
  line?: number;
  column?: number;
}

/** A triples relation, on an engine. */
export interface TableValidation {
  /** A relation of columns `s_type, s_value, p, o_type, o_value, o_datatype, o_lang`. */
  table: string;
  /**
   * A relation of nodes in columns `s_type, s_value`, spelled as the table's subjects: each
   * shape's focus nodes are its targets among them, checked against the whole table.
   */
  focus?: string;
  engine: Engine;
  /** Stops the running statement. Every statement carries it. */
  signal: AbortSignal;
}

/** What `Shapes.validateGroups` reads. */
export interface TableFindings extends TableValidation, FindingOptions {
  /**
   * A shape's id as `model()` gives it, to validate that shape alone, over every target it
   * declares: every other shape's targets are set aside. Absent, every shape is validated.
   */
  shape?: string;
}

/** What `Shapes.fragment` reads. */
export interface TableFragment extends TableValidation {
  /** The table the fragment is written to, replaced when it exists. */
  into: string;
  /**
   * A table to write the focus nodes that conform to every shape that targets them to, in
   * `s_type, s_value`, replaced when it exists. Absent, none is written.
   */
  conforming?: string;
}
"#;

/// A value as the JavaScript its TypeScript declaration describes.
fn to_js<T: Tsify + Serialize>(v: &T) -> Result<Ts<T>, JsError> {
    Ts::from_rust(v).map_err(|e| JsError::new(&e.to_string()))
}

fn schema(shapes: &str) -> Result<IRSchema, JsError> {
    IRSchema::from_str(shapes, &RDFFormat::Turtle, None, &ReaderMode::Strict).map_err(|e| JsError::new(&format!("shapes: {e}")))
}

/// The shapes, as far as a reader names them: each node shape, its classes, and its property
/// shapes, by the ids a finding's `sourceShape` has.
#[derive(Tsify, Serialize, Deserialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
pub struct ShapeModelJson {
    pub node_shapes: Vec<NodeShapeJson>,
}

#[derive(Tsify, Serialize, Deserialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
pub struct NodeShapeJson {
    /// Its IRI, or `_:` and a blank node's label.
    pub id: String,
    /// The classes it targets, `sh:targetClass` or implicitly.
    pub target_classes: Vec<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub deactivated: bool,
    pub properties: Vec<PropertyShapeJson>,
}

#[derive(Tsify, Serialize, Deserialize, Clone, Debug)]
pub struct PropertyShapeJson {
    pub id: String,
}

/// What `Shapes.fragment` resolves to: the shapes it wrote no fragment for.
#[derive(Tsify, Serialize, Deserialize, Clone, Debug)]
pub struct ShapesFragment {
    pub unchecked: Vec<UncheckedShape>,
}

/// How `Shapes.parse` reads its text: the base relative IRIs resolve against.
#[derive(Tsify, Serialize, Deserialize, Clone, Default, Debug)]
pub struct ParseOptions {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base: Option<String>,
}

fn id(o: &Object) -> String {
    findings::shape_id(&findings::term(o))
}

/// A parsed SHACL shapes graph (Turtle).
#[wasm_bindgen]
pub struct Shapes {
    schema: IRSchema,
}

#[wasm_bindgen]
impl Shapes {
    /// Parses a SHACL shapes graph in Turtle. Throws a `ShapesError`.
    pub fn parse(text: String, options: Option<Ts<ParseOptions>>) -> Result<Shapes, JsValue> {
        let ParseOptions { base } = match options {
            Some(o) => o.to_rust().map_err(|e| JsError::new(&e.to_string()))?,
            None => ParseOptions::default(),
        };
        let refused = |message: String, at: Option<(u64, u64)>| -> JsValue {
            let thrown = js_sys::Error::new(&message);
            for (name, n) in at.into_iter().flat_map(|(l, c)| [("line", l), ("column", c)]) {
                Reflect::set(&thrown, &name.into(), &JsValue::from_f64((n + 1) as f64)).expect("an Error takes properties");
            }
            thrown.into()
        };
        let schema = IRSchema::from_str(&text, &RDFFormat::Turtle, base.as_deref(), &ReaderMode::Strict).map_err(|e| {
            // rudof decides; its error carries no position, so the Turtle is read once more,
            // leniently (a relative IRI is rudof's to judge), only to place a syntax error.
            match oxttl::TurtleParser::new().lenient().for_slice(text.as_bytes()).find(Result::is_err) {
                Some(Err(syntax)) => {
                    let at = syntax.location().start;
                    refused(syntax.to_string(), Some((at.line, at.column)))
                }
                _ => refused(e.to_string(), None),
            }
        })?;
        Ok(Shapes { schema })
    }

    /// The node shapes, in the order the shapes graph declared them.
    pub fn model(&self) -> Result<Ts<ShapeModelJson>, JsError> {
        let mut shapes: Vec<_> = self
            .schema
            .iter()
            .filter_map(|(node, shape)| Some((*self.schema.get_idx(node)?, shape)))
            .collect();
        shapes.sort_unstable_by_key(|(idx, _)| *idx);
        let node_shapes = shapes
            .into_iter()
            .filter_map(|(_, shape)| match shape {
                IRShape::NodeShape(ns) => Some(NodeShapeJson {
                    id: id(ns.id()),
                    target_classes: ns
                        .targets()
                        .iter()
                        .filter_map(|t| match t {
                            Target::Class(Object::Iri(c)) | Target::ImplicitClass(Object::Iri(c)) => Some(c.as_str().to_owned()),
                            _ => None,
                        })
                        .collect(),
                    deactivated: shacl_sql::upstream::deactivated(shape).unwrap_or(false),
                    properties: ns
                        .property_shapes()
                        .iter()
                        .filter_map(|idx| self.schema.get_shape_from_idx(idx))
                        .map(|p| PropertyShapeJson { id: id(p.id()) })
                        .collect(),
                }),
                IRShape::PropertyShape(_) => None,
            })
            .collect();
        to_js(&ShapeModelJson { node_shapes })
    }

    /// Validates, through SQL on the page's engine, the triples relation `options.table`, and
    /// resolves to its findings grouped by source shape, constraint component, path and
    /// severity, worded for `options.languages`. A shape the engine does not check is listed in
    /// `unchecked`.
    #[wasm_bindgen(js_name = validateGroups, unchecked_return_type = "Promise<RdfFindingGroups>")]
    pub fn validate_groups(
        &self,
        #[wasm_bindgen(unchecked_param_type = "TableFindings")] options: JsValue,
    ) -> Result<Promise, JsError> {
        let (table, focus, engine) = table_options(&options)?;
        let shape = match string_option(&options, "shape", "a shape's id, an IRI or `_:label`")? {
            None => None,
            Some(wanted) => Some(
                self.schema
                    .iter()
                    .find(|(node, _)| id(node) == wanted)
                    .and_then(|(node, _)| self.schema.get_idx(node).copied())
                    .ok_or_else(|| JsError::new(&format!("shape: no shape {wanted}")))?,
            ),
        };
        let wording: FindingOptions =
            serde_wasm_bindgen::from_value(options.clone()).map_err(|e| JsError::new(&e.to_string()))?;
        let schema = self.schema.clone();
        Ok(wasm_bindgen_futures::future_to_promise(async move {
            let report = validate_table(&schema, &table, focus.as_deref(), shape, &engine)
                .await
                .map_err(|e| JsError::new(&e.to_string()))?;
            Ok(to_js(&findings::groups(&report, &wording))?.into())
        }))
    }

    /// Writes the Shape Fragment of the triples relation `options.table` to `options.into`: its
    /// rows that make a conforming focus node conform. Resolves to `{ unchecked }`, the shapes
    /// outside the fragments profile, which it does not cover.
    #[wasm_bindgen(unchecked_return_type = "Promise<ShapesFragment>")]
    pub fn fragment(
        &self,
        #[wasm_bindgen(unchecked_param_type = "TableFragment")] options: JsValue,
    ) -> Result<Promise, JsError> {
        let (table, focus, engine) = table_options(&options)?;
        let into = string_option(&options, "into", "the name of the table to write")?
            .ok_or_else(|| JsError::new("into: expected the name of the table to write"))?;
        let conforming = string_option(&options, "conforming", "the name of a table to write")?;
        let schema = self.schema.clone();
        Ok(wasm_bindgen_futures::future_to_promise(async move {
            let unchecked = fragment(&schema, &table, focus.as_deref(), &into, conforming.as_deref(), &engine)
                .await
                .map_err(|e| JsError::new(&e.to_string()))?;
            Ok(to_js(&ShapesFragment {
                unchecked: findings::unchecked(&unchecked),
            })?
            .into())
        }))
    }
}

/// The triples relation, the focus relation and the engine of a `TableValidation`.
fn table_options(options: &JsValue) -> Result<(String, Option<String>, JsEngine), JsError> {
    let field = |name: &str| Reflect::get(options, &name.into()).unwrap_or(JsValue::UNDEFINED);
    let table = string_option(options, "table", "the name of a triples relation")?
        .ok_or_else(|| JsError::new("table: expected the name of a triples relation"))?;
    let focus = string_option(options, "focus", "the name of a relation of nodes")?;
    let engine = JsEngine::new(field("engine"), field("signal")).map_err(|e| JsError::new(&e))?;
    Ok((table, focus, engine))
}

/// The string field `name` of an options object; absent, `undefined` or `null` is `None`.
fn string_option(options: &JsValue, name: &str, expected: &str) -> Result<Option<String>, JsError> {
    let value = Reflect::get(options, &name.into()).unwrap_or(JsValue::UNDEFINED);
    if value.is_undefined() || value.is_null() {
        return Ok(None);
    }
    value
        .as_string()
        .map(Some)
        .ok_or_else(|| JsError::new(&format!("{name}: expected {expected}")))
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
/// With `focus`, the name of a relation of nodes (`s_type, s_id, s_value`), only those nodes are
/// focus nodes: a host validates a graph larger than the page's memory a window of them at a time.
#[wasm_bindgen]
pub async fn validate(shapes: String, mapping_json: String, query: Function, focus: Option<String>) -> Result<String, JsError> {
    let report = validate_mapped(&schema(&shapes)?, mapping(&mapping_json)?, focus.as_deref(), &Js(query))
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
