//! The page's SQL engine, driven from Rust: `{ query(sql, { signal }) => Promise<Table> }`, where
//! `Table` is an answer in columns (`numRows`, `getChild(name).get(i)`), which an Arrow table is.

use js_sys::{BigInt, Error, Function, Object, Promise, Reflect};
use shacl_sql::validator::sql::{RESULT_COLUMNS, Row, SqlEngine};
use wasm_bindgen::{JsCast, JsValue};
use wasm_bindgen_futures::JsFuture;

/// The page's engine, and the signal every statement of one run carries.
pub struct JsEngine {
    engine: JsValue,
    query: Function,
    signal: JsValue,
}

/// A thrown value as text.
pub fn message(e: JsValue) -> String {
    match e.dyn_ref::<Error>() {
        Some(error) => String::from(error.message()),
        None => e.as_string().unwrap_or_else(|| format!("{e:?}")),
    }
}

/// A cell as text: SQL `NULL` is `None`, a number or a `BigInt` is written in decimal.
fn text(cell: JsValue) -> Option<String> {
    if cell.is_null() || cell.is_undefined() {
        None
    } else if let Some(s) = cell.as_string() {
        Some(s)
    } else if let Some(n) = cell.dyn_ref::<BigInt>() {
        n.to_string(10).ok().map(String::from)
    } else {
        cell.as_f64().map(|n| n.to_string())
    }
}

impl JsEngine {
    /// `engine` must have a `query` method; `signal` is the `AbortSignal` every statement carries.
    pub fn new(engine: JsValue, signal: JsValue) -> Result<Self, String> {
        let query = Reflect::get(&engine, &"query".into())
            .ok()
            .and_then(|q| q.dyn_into::<Function>().ok())
            .ok_or("engine: expected an object with a query(sql, { signal }) method")?;
        if signal.is_undefined() || signal.is_null() {
            return Err("signal: expected the AbortSignal every statement carries".into());
        }
        Ok(Self { engine, query, signal })
    }

    async fn answer(&self, sql: &str) -> Result<JsValue, String> {
        let options = Object::new();
        Reflect::set(&options, &"signal".into(), &self.signal).map_err(message)?;
        let pending = self.query.call2(&self.engine, &sql.into(), &options).map_err(message)?;
        JsFuture::from(Promise::resolve(&pending)).await.map_err(message)
    }
}

impl SqlEngine for JsEngine {
    type Error = String;

    async fn execute(&self, sql: &str) -> Result<(), String> {
        self.answer(sql).await.map(drop)
    }

    /// The rows of the answer, read column by column: each of [`RESULT_COLUMNS`] through
    /// `getChild`, a column the answer lacks reading as `NULL`.
    async fn rows(&self, sql: &str) -> Result<Vec<Row>, String> {
        let table = self.answer(sql).await?;
        let not_a_table = || "the engine's answer is not a table: it has no numRows and getChild(name)";
        let rows = Reflect::get(&table, &"numRows".into())
            .ok()
            .and_then(|n| n.as_f64())
            .ok_or_else(not_a_table)?;
        let get_child = Reflect::get(&table, &"getChild".into())
            .ok()
            .and_then(|f| f.dyn_into::<Function>().ok())
            .ok_or_else(not_a_table)?;
        let columns = RESULT_COLUMNS
            .iter()
            .map(|name| {
                let column = get_child.call1(&table, &(*name).into()).map_err(message)?;
                if column.is_null() || column.is_undefined() {
                    return Ok(None);
                }
                let get = Reflect::get(&column, &"get".into())
                    .ok()
                    .and_then(|f| f.dyn_into::<Function>().ok())
                    .ok_or_else(|| format!("the answer's column {name} has no get(index)"))?;
                Ok(Some((column, get)))
            })
            .collect::<Result<Vec<_>, String>>()?;
        (0..rows as u32)
            .map(|at| {
                columns
                    .iter()
                    .map(|column| match column {
                        None => Ok(None),
                        Some((column, get)) => get.call1(column, &at.into()).map(text).map_err(message),
                    })
                    .collect()
            })
            .collect()
    }
}
