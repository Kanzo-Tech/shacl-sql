//! Validation through the SQL engine on an in-memory DuckDB, the graph loaded
//! into a triples table: how the tests run a fixture through SQL.

use rudof_rdf::rdf_impl::OxigraphInMemory;
use shacl::ir::IRSchema;
use shacl_sql::validator::report::ValidationReport;
use shacl_sql::validator::sql::{DuckDbEngine, validate, validate_encoded, validate_mapped};

/// With `SHACL_SQL_ENCODED` set, the nodes are spelled by their ids in a dictionary.
pub fn validate_with_duckdb(data: &OxigraphInMemory, schema: &IRSchema) -> Result<ValidationReport, String> {
    let engine = DuckDbEngine::in_memory().map_err(|e| e.to_string())?;
    if std::env::var_os("SHACL_SQL_MAPPED").is_some() {
        let mapping = engine.load_mapped("pg", data).map_err(|e| e.to_string())?;
        return futures::executor::block_on(validate_mapped(schema, mapping, None, &engine)).map_err(|e| e.to_string());
    }
    if std::env::var_os("SHACL_SQL_ENCODED").is_some() {
        engine
            .load_triples_encoded("triples", "dictionary", data)
            .map_err(|e| e.to_string())?;
        return futures::executor::block_on(validate_encoded(schema, "triples", "dictionary", None, &engine))
            .map_err(|e| e.to_string());
    }
    engine.load_triples("triples", data).map_err(|e| e.to_string())?;
    futures::executor::block_on(validate(schema, "triples", None, None, &engine)).map_err(|e| e.to_string())
}
