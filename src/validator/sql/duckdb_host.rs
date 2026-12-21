//! An in-process DuckDB engine for the SQL interpretation (feature `duckdb`, native only).
//!
//! rudof's library links no engine: this module exists so that the W3C suite
//! and the differential tests can run every fixture through the SQL engine. A
//! browser host implements [`SqlEngine`] over its own DuckDB.

use crate::validator::sql::term::encode;
use crate::validator::sql::triples::COLUMNS;
use crate::validator::sql::{RESULT_COLUMNS, Row, SqlCompileError, SqlEngine};
use duckdb::Connection;
use rudof_iri::IriS;
use rudof_rdf::rdf_core::NeighsRDF;
use rudof_rdf::rdf_core::term::Triple;

/// A DuckDB connection as a [`SqlEngine`].
pub struct DuckDbEngine {
    connection: Connection,
}

/// The rows of `store` in [`COLUMNS`] order, the ids left out (every one 0).
fn rows<S>(store: &S) -> Result<Vec<[String; 7]>, SqlCompileError>
where
    S: NeighsRDF<Term = oxrdf::Term>,
{
    let triples = store
        .triples()
        .map_err(|e| SqlCompileError::Data(format!("reading the data graph: {e}")))?;
    let mut rows = Vec::new();
    for triple in triples {
        let (subject, predicate, object) = triple.into_components();
        let [s_type, s_value, _, _] = encode(&S::subject_as_term(&subject))?;
        let predicate: IriS = predicate.into();
        let [o_type, o_value, o_datatype, o_lang] = encode(&object)?;
        rows.push([
            s_type,
            s_value,
            predicate.as_str().to_owned(),
            o_type,
            o_value,
            o_datatype,
            o_lang,
        ]);
    }
    Ok(rows)
}

/// Why a graph does not load into a triple table.
#[derive(Debug, thiserror::Error)]
pub enum DuckDbLoadError {
    #[error(transparent)]
    Engine(#[from] duckdb::Error),
    #[error(transparent)]
    Data(#[from] SqlCompileError),
}

impl DuckDbEngine {
    pub fn new(connection: Connection) -> Self {
        Self { connection }
    }

    /// An in-memory database.
    pub fn in_memory() -> Result<Self, duckdb::Error> {
        Ok(Self::new(Connection::open_in_memory()?))
    }

    pub fn connection(&self) -> &Connection {
        &self.connection
    }

    /// Creates the triples table `table` (unquoted, in the default schema)
    /// and loads `store` into it, every node spelled out.
    pub fn load_triples<S>(&self, table: &str, store: &S) -> Result<(), DuckDbLoadError>
    where
        S: NeighsRDF<Term = oxrdf::Term>,
    {
        let rows = rows(store)?;
        let columns = COLUMNS
            .iter()
            .map(|c| format!("\"{c}\" {} NOT NULL", if c.ends_with("_id") { "BIGINT" } else { "VARCHAR" }))
            .collect::<Vec<_>>()
            .join(", ");
        self.connection
            .execute_batch(&format!("CREATE TABLE \"{table}\" ({columns})"))?;
        let mut appender = self.connection.appender(table)?;
        for [s_type, s_value, p, o_type, o_value, o_datatype, o_lang] in &rows {
            appender.append_row(duckdb::params![s_type, 0i64, s_value, p, o_type, 0i64, o_value, o_datatype, o_lang])?;
        }
        appender.flush()?;
        Ok(())
    }

    /// Loads `store` as [`Self::load_triples`] does, then encodes its nodes HDT's way: the
    /// dictionary `dictionary` (`id, value`, from 1, in the order of the nodes' text) and
    /// `table` spelling each node by its id.
    pub fn load_triples_encoded<S>(&self, table: &str, dictionary: &str, store: &S) -> Result<(), DuckDbLoadError>
    where
        S: NeighsRDF<Term = oxrdf::Term>,
    {
        let plain = format!("{table}_text");
        self.load_triples(&plain, store)?;
        self.connection.execute_batch(&format!(
            "CREATE TABLE \"{dictionary}\" AS SELECT CAST(row_number() OVER (ORDER BY value) AS BIGINT) AS id, value FROM \
             (SELECT s_value AS value FROM \"{plain}\" UNION SELECT o_value FROM \"{plain}\" WHERE o_type IN ('I', 'B'));
             CREATE TABLE \"{table}\" AS SELECT t.s_type, ds.id AS s_id, '' AS s_value, t.p, t.o_type, \
             coalesce(dob.id, 0) AS o_id, CASE WHEN t.o_type IN ('I', 'B') THEN '' ELSE t.o_value END AS o_value, t.o_datatype, t.o_lang \
             FROM \"{plain}\" t JOIN \"{dictionary}\" ds ON ds.value = t.s_value \
             LEFT JOIN \"{dictionary}\" dob ON dob.value = t.o_value AND t.o_type IN ('I', 'B');
             DROP TABLE \"{plain}\";"
        ))?;
        Ok(())
    }
}

impl SqlEngine for DuckDbEngine {
    type Error = duckdb::Error;

    async fn execute(&self, sql: &str) -> Result<(), Self::Error> {
        self.connection.execute_batch(sql)
    }

    async fn rows(&self, sql: &str) -> Result<Vec<Row>, Self::Error> {
        let mut statement = self.connection.prepare(sql)?;
        let rows = statement.query_map([], |row| {
            (0..RESULT_COLUMNS.len())
                .map(|i| row.get::<_, Option<String>>(i))
                .collect::<Result<Row, _>>()
        })?;
        rows.collect()
    }
}
