//! The SQL interpretation of the [algebra](crate::algebra): the plan of a
//! shapes graph rendered as a script, a temporary table per relation the
//! checks share and then one query, a `UNION ALL` of a `SELECT` per shape,
//! constraint component and context, run on the host's engine over one
//! `(s, p, o)` relation. The in-memory evaluator ([`crate::validator::eval`])
//! reads the same plan, and the W3C suite holds the two reports equal.
//!
//! ```text
//! validate(&IRSchema, triples: &str, focus: Option<&str>, shape: Option<ShapeLabelIdx>, &impl SqlEngine).await -> ValidationReport
//! fragment(&IRSchema, triples: &str, focus: Option<&str>, into: &str, conforming: Option<&str>, &impl SqlEngine).await -> Vec<Unchecked>
//! ```
//!
//! - `triples` names the relation the data is read from, columns
//!   `s_type, s_value, p, o_type, o_value, o_datatype, o_lang` ([`triples`](self) has them). A table
//!   or a view: what tables lie under it is the host's, so the engine knows no
//!   mapping language and no product vocabulary.
//! - `focus`, when given, names a relation of nodes in `s_type, s_value`, spelled as
//!   the triples' subjects: each shape's focus nodes are then its targets
//!   among them, and the paths still read all of `triples`. A selection
//!   scopes validation without hiding the data it depends on.
//! - `into` and `conforming` name the tables a fragment is written to: its
//!   rows of `triples`, in the seven columns, and, when asked, the focus
//!   nodes that conform to every shape that targets them, in `s_type,
//!   s_value`, a focus relation of their own.
//! - [`SqlEngine`] is implemented by the host: rudof links no engine. A
//!   DuckDB one, [`DuckDbEngine`], exists behind the native-only `duckdb`
//!   feature, for the tests.
//!
//! What compiles is what the algebra denotes: the engine's profile
//! ([`crate::algebra::profile`]). A shape outside it is not checked, and the
//! report lists it; every other shape is.
//!
//! The module builds for wasm: it depends on no engine, thread or I/O.

mod ast;
mod dialect;
mod mapping;
#[cfg(all(feature = "duckdb", not(target_family = "wasm")))]
mod duckdb_host;
mod plan;
mod reach;
mod render;
mod term;
mod triples;

#[cfg(all(feature = "duckdb", not(target_family = "wasm")))]
pub use duckdb_host::{DuckDbEngine, DuckDbLoadError};
pub use plan::{Row, SqlEngine, SqlError};
pub use mapping::{Mapping, NodeRef, Object, PropertyMap, Spec, Vertex};
pub use render::RESULT_COLUMNS;

use crate::algebra::{self, DenoteError, Plan, Unchecked, denote};
use shacl::ir::{IRSchema, ShapeLabelIdx};
use crate::validator::report::ValidationReport;
use dialect::{Dialect, DuckDb};
use plan::SqlPlan;
use render::Renderer;
use sqlparser::ast::helpers::stmt_create_table::CreateTableBuilder;
use sqlparser::ast::{Ident, ObjectName, ObjectType, Query, Statement};
use triples::{Triples, relation};

/// Why a shapes graph does not compile to SQL.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SqlCompileError {
    /// What the SQL dialect cannot spell.
    #[error("the SQL engine does not compile {0}")]
    Unsupported(String),
    #[error("malformed target: {0}")]
    MalformedTarget(String),
    /// A relation's name is not a SQL object name.
    #[error("the relation {0}")]
    Relation(String),
    #[error("invalid data: {0}")]
    Data(String),
    #[error("internal error of the SQL compiler: {0}")]
    Internal(String),
}

impl From<DenoteError> for SqlCompileError {
    fn from(e: DenoteError) -> Self {
        match e {
            DenoteError::MalformedTarget(m) => SqlCompileError::MalformedTarget(m),
            DenoteError::Internal(m) => SqlCompileError::Internal(m),
        }
    }
}

/// Validates the data in the relation `triples` against `schema` on
/// `engine`: the script of the plan, run on one connection, and the report of
/// its rows, worded as the in-memory evaluator words its own.
///
/// A shape with targets yields the checks of its components and of its
/// property shapes; a shape without targets is reached only through another
/// (as a property shape, or by `sh:node`, `sh:and`, …). Deactivated shapes
/// yield nothing and conform everywhere. `shape` validates that shape alone, over every target
/// it declares ([`denote`]'s `only`).
pub async fn validate<E: SqlEngine>(
    schema: &IRSchema,
    triples: &str,
    focus: Option<&str>,
    shape: Option<ShapeLabelIdx>,
    engine: &E,
) -> Result<ValidationReport, SqlError<E::Error>> {
    compile(schema, shape, &Triples::new(triples, focus)?, &DuckDb)?
        .run(engine)
        .await
}

/// [`validate`] over triples that spell their nodes by id in the dictionary relation
/// `dictionary` (see [`triples`]): the same report, the nodes' text read only where needed.
pub async fn validate_encoded<E: SqlEngine>(
    schema: &IRSchema,
    triples: &str,
    dictionary: &str,
    focus: Option<&str>,
    engine: &E,
) -> Result<ValidationReport, SqlError<E::Error>> {
    compile(schema, None, &Triples::new(triples, focus)?.with_dictionary(dictionary)?, &DuckDb)?
        .run(engine)
        .await
}

/// [`validate`] over a property graph read through its RDF mapping: no triples relation, a
/// node is its vertex id, and its IRI is read only where needed (see [`Mapping`]).
pub async fn validate_mapped<E: SqlEngine>(
    schema: &IRSchema,
    mapping: Mapping,
    focus: Option<&str>,
    engine: &E,
) -> Result<ValidationReport, SqlError<E::Error>> {
    compile(schema, None, &Triples::mapped(mapping, focus)?, &DuckDb)?.run(engine).await
}

/// The script [`validate_mapped`] runs, rendered: the setup, the statements and the teardown.
pub fn script_mapped(schema: &IRSchema, mapping: Mapping) -> Result<Vec<String>, SqlCompileError> {
    let plan = compile(schema, None, &Triples::mapped(mapping, None)?, &DuckDb)?;
    Ok(plan.setup.into_iter().chain(plan.statements).chain(plan.teardown).collect())
}

fn compile<D: Dialect>(
    schema: &IRSchema,
    only: Option<ShapeLabelIdx>,
    triples: &Triples,
    dialect: &D,
) -> Result<SqlPlan, SqlCompileError> {
    let plan = denote(schema, triples.scope().is_some(), only)?;
    let roots: Vec<_> = plan.checks.iter().map(|c| c.rows).collect();
    let mut renderer = Renderer::new(&plan, triples, dialect);
    let mut tables = renderer.tables(&roots)?;
    let (reports, query) = renderer.checks(&plan.checks)?;
    tables.extend(reports);
    let query = Statement::Query(Box::new(query));
    // Rendering has named every constant: their lookup goes first.
    for (k, closure) in triples.closures().into_iter().enumerate() {
        tables.insert(k, closure);
    }
    if let Some(constants) = triples.constants() {
        tables.insert(0, constants);
    }
    Ok(script(schema, plan, triples.view(), &tables, &[query], dialect))
}

/// Writes the Shape Fragment of the data in the relation `triples` under
/// `schema` ([`crate::algebra::fragment`]) to the table `into`, replacing it:
/// the rows of `triples`, in its seven columns, whose triple makes a
/// conforming focus node conform. `focus` restricts the focus nodes as
/// [`validate`] does. Resolves to the shapes that have no fragment, because
/// they are outside the fragments profile.
///
/// When `conforming` is given, the focus nodes that conform to every shape
/// that targets them ([`crate::algebra::Plan::conforming`]: validation
/// reports nothing for them, of any severity) are written to that table too,
/// replacing it, in `s_type, s_value` as a focus relation spells them; a
/// literal focus node, which a subject cannot be, has no row. They are not
/// the fragment's subjects, which hold the neighbours its walks reach.
pub async fn fragment<E: SqlEngine>(
    schema: &IRSchema,
    triples: &str,
    focus: Option<&str>,
    into: &str,
    conforming: Option<&str>,
    engine: &E,
) -> Result<Vec<Unchecked>, SqlError<E::Error>> {
    compile_fragment(schema, &Triples::new(triples, focus)?, into, conforming, &DuckDb)?
        .create(engine)
        .await
}

/// [`fragment`] over a property graph read through its RDF mapping: the triples of the
/// fragment are written to `into`, their nodes spelled (`s_value`, `o_value`) beside their
/// vertex ids. Through the graph's own schema they are a subgraph of it.
pub async fn fragment_mapped<E: SqlEngine>(
    schema: &IRSchema,
    mapping: Mapping,
    into: &str,
    conforming: Option<&str>,
    engine: &E,
) -> Result<Vec<Unchecked>, SqlError<E::Error>> {
    compile_fragment(schema, &Triples::mapped(mapping, None)?, into, conforming, &DuckDb)?
        .create(engine)
        .await
}

/// The script [`fragment_mapped`] runs, rendered: the setup, the statements and the teardown.
pub fn script_fragment_mapped(schema: &IRSchema, mapping: Mapping, into: &str) -> Result<Vec<String>, SqlCompileError> {
    let plan = compile_fragment(schema, &Triples::mapped(mapping, None)?, into, None, &DuckDb)?;
    Ok(plan.setup.into_iter().chain(plan.statements).chain(plan.teardown).collect())
}

fn compile_fragment<D: Dialect>(
    schema: &IRSchema,
    triples: &Triples,
    into: &str,
    conforming: Option<&str>,
    dialect: &D,
) -> Result<SqlPlan, SqlCompileError> {
    let plan = algebra::fragment(schema, triples.scope().is_some())?;
    let (Some(root), Some(nodes)) = (plan.fragment, plan.conforming) else {
        return Err(SqlCompileError::Internal("a plan without a fragment".to_owned()));
    };
    let mut renderer = Renderer::new(&plan, triples, dialect);
    let roots = match conforming {
        Some(_) => vec![root, nodes],
        None => vec![root],
    };
    let mut tables = renderer.tables(&roots)?;
    let create = |name: &str, body: Query| -> Result<Statement, SqlCompileError> {
        Ok(Statement::CreateTable(
            CreateTableBuilder::new(ast::delimited(&relation(name)?))
                .or_replace(true)
                .query(Some(Box::new(body)))
                .build(),
        ))
    };
    let mut statements = vec![create(into, renderer.fragment(root)?)?];
    if let Some(conforming) = conforming {
        statements.push(create(conforming, renderer.subjects(nodes)?)?);
    }
    for (k, closure) in triples.closures().into_iter().enumerate() {
        tables.insert(k, closure);
    }
    if let Some(constants) = triples.constants() {
        tables.insert(0, constants);
    }
    Ok(script(schema, plan, triples.view(), &tables, &statements, dialect))
}

/// The script of `plan`: the view, its tables, then `statements`, then their teardown.
fn script<D: Dialect>(
    schema: &IRSchema,
    mut plan: Plan,
    view: Option<(String, Query)>,
    tables: &[(String, Query)],
    statements: &[Statement],
    dialect: &D,
) -> SqlPlan {
    let table = |name: &str| ObjectName::from(vec![Ident::with_quote('"', name)]);
    let views = view.iter().map(|(name, body)| {
        format!(
            "CREATE TEMPORARY VIEW \"{name}\" AS {}",
            dialect.render(&Statement::Query(Box::new(body.clone())))
        )
    });
    let drop_views = view.iter().map(|(name, _)| format!("DROP VIEW IF EXISTS \"{name}\""));
    let drop = |name: &str| {
        dialect.render(&Statement::Drop {
            object_type: ObjectType::Table,
            if_exists: true,
            names: vec![table(name)],
            cascade: false,
            restrict: false,
            purge: false,
            temporary: false,
            table: None,
        })
    };
    // The report's tables (a check's rows, the text of its nodes) and every table only they
    // read are made as soon as the tables they read are, not after every table: what they read
    // can then be dropped early (below). A table is the report's when each table that reads
    // it is; read by none, the statements read it.
    //
    // *What would reverse it:* a report table that is large, held from early on where it was
    // held only at the end.
    let rendered: Vec<String> = tables
        .iter()
        .map(|(_, body)| dialect.render(&Statement::Query(Box::new(body.clone()))))
        .collect();
    let mut report = vec![false; tables.len()];
    for at in (0..tables.len()).rev() {
        report[at] = (at + 1..tables.len())
            .filter(|&j| mentions(&rendered[j], &tables[at].0))
            .all(|j| report[j]);
    }
    let mut order: Vec<usize> = Vec::new();
    for at in 0..tables.len() {
        let after = match report[at] {
            true => order
                .iter()
                .rposition(|&j| mentions(&rendered[at], &tables[j].0))
                .map_or(0, |p| p + 1),
            false => order.len(),
        };
        order.insert(after, at);
    }
    let tables: Vec<&(String, Query)> = order.iter().map(|&at| &tables[at]).collect();
    let creates: Vec<String> = tables
        .iter()
        .map(|(name, body)| {
            let create = CreateTableBuilder::new(table(name))
                .temporary(true)
                .query(Some(Box::new(body.clone())))
                .build();
            dialect.render(&Statement::CreateTable(create))
        })
        .collect();
    let statements: Vec<String> = statements.iter().map(|s| dialect.render(s)).collect();
    // A table is dropped right after the last statement that reads it, not at the end: the
    // tables held together are then those still to be read, not every one made. Holding them
    // all made the human proteome's peak 47 tables, ~144 of DuckDB's ~150 MB, and DuckDB-Wasm,
    // which cannot spill, ran out under 384 MB; dropped as here, with the report's tables
    // made early (above), DuckDB holds 51 MB between statements. The teardown still drops every table, for a
    // script that stops part way.
    //
    // *What would reverse it:* an engine that frees a temporary table only at the session's
    // end, where a drop gains nothing and costs a statement each.
    let mut after: Vec<Vec<String>> = vec![Vec::new(); creates.len()];
    for (at, (name, _)) in tables.iter().enumerate() {
        if statements.iter().any(|s| mentions(s, name)) {
            continue;
        }
        let last = (at + 1..creates.len())
            .rev()
            .find(|&j| mentions(&creates[j], name))
            .unwrap_or(at);
        after[last].push(drop(name));
    }
    SqlPlan {
        setup: views
            .chain(
                creates
                    .into_iter()
                    .zip(after)
                    .flat_map(|(create, drops)| std::iter::once(create).chain(drops)),
            )
            .collect(),
        statements,
        teardown: tables
            .iter()
            .rev()
            .map(|(name, _)| drop(name))
            .chain(drop_views)
            .collect(),
        checks: std::mem::take(&mut plan.checks),
        unchecked: std::mem::take(&mut plan.unchecked),
        schema: schema.clone(),
    }
}

/// Whether the SQL `sql` names the relation `name`: as a whole identifier, not a prefix of a
/// longer one.
fn mentions(sql: &str, name: &str) -> bool {
    let word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
    sql.match_indices(name).any(|(at, _)| {
        !word(sql[..at].chars().next_back()) && !word(sql[at + name.len()..].chars().next())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rudof_rdf::rdf_core::RDFFormat;
    use rudof_rdf::rdf_impl::ReaderMode;

    /// A shapes graph of many shapes, named and blank, most parameters given
    /// more than one value, as the order of a set would scramble them.
    fn shapes() -> String {
        let mut ttl = String::from(
            "@prefix sh: <http://www.w3.org/ns/shacl#> .\n\
             @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n\
             @prefix ex: <http://example.org/> .\n",
        );
        for i in 0..24 {
            let j = (i + 7) % 24;
            ttl.push_str(&format!(
                r#"
ex:S{i} a sh:NodeShape ;
  sh:targetClass ex:C{i}, ex:D{i} ;
  sh:targetSubjectsOf ex:p{i}, ex:q{i} ;
  sh:class ex:K{i}, ex:L{i} ;
  sh:node ex:T{i}, ex:T{j} ;
  sh:property [
    sh:path ex:p{i} ;
    sh:minCount 1 ; sh:maxCount 1 ;
    sh:datatype xsd:string ;
    sh:pattern "^[a-z]+$" ;
    sh:in ( "a" "b" "c" ) ;
  ] ;
  sh:property [ sh:path ex:p{i} ; sh:minLength 2 ; sh:class ex:K{j}, ex:L{j} ] ;
  sh:property [ sh:path ( ex:q{i} [ sh:inversePath ex:r{i} ] ) ; sh:node ex:T{j}, [ sh:class ex:M{i} ] ] ;
  sh:property [
    sh:path ex:r{i} ;
    sh:qualifiedValueShape [ sh:class ex:K{i} ] ; sh:qualifiedMinCount 1 ;
    sh:qualifiedValueShapesDisjoint true ;
  ] ;
  sh:property [
    sh:path ex:r{i} ;
    sh:qualifiedValueShape [ sh:class ex:L{i} ] ; sh:qualifiedMaxCount 2 ;
    sh:qualifiedValueShapesDisjoint true ;
  ] ;
  sh:or ( [ sh:datatype xsd:integer ] [ sh:nodeKind sh:IRI ] ) ;
  sh:closed true ; sh:ignoredProperties ( ex:x{i} ex:y{i} ex:z{i} ) .

ex:T{i} a sh:NodeShape ; sh:class ex:K{i} ; sh:property [ sh:path ex:t{i} ; sh:maxCount 3 ] .
"#
            ));
        }
        ttl
    }

    /// The setup, the query and the teardown `shapes` compile to, its own
    /// parse and its own maps; the script's number, which names its tables
    /// apart from another's, left out.
    fn script(shapes: &str) -> Vec<String> {
        let schema = IRSchema::from_str(shapes, &RDFFormat::Turtle, None, &ReaderMode::Strict).expect("shapes compile");
        let plan = compile(&schema, None, &Triples::new("triples", None).unwrap(), &DuckDb).expect("a plan");
        assert!(plan.unchecked.is_empty(), "{:?}", plan.unchecked);
        let run = plan
            .setup
            .first()
            .and_then(|s| s.split("\"shacl_").nth(1))
            .map(|s| s.split('_').next().unwrap_or_default().to_owned())
            .expect("a table");
        let tables = format!("\"shacl_{run}_");
        plan.setup
            .iter()
            .chain(&plan.statements)
            .chain(&plan.teardown)
            .map(|s| s.replace(&tables, "\"shacl_"))
            .collect()
    }

    #[test]
    fn one_shapes_graph_compiles_to_one_set_of_statements() {
        let shapes = shapes();
        let canon = |s: Vec<String>| {
            let mut s: Vec<String> = s.join("\n").split(|c: char| c.is_whitespace()).map(|w| {
                // blank-node labels and shape numbers differ between parses
                if w.contains("_:") || w.contains("shacl_") { "X".to_owned() } else { w.to_owned() }
            }).collect();
            s.sort();
            s
        };
        let first = canon(script(&shapes));
        for _ in 0..8 {
            assert!(canon(script(&shapes)) == first, "different statements, beyond their order");
        }
    }

    #[test]
    fn one_shapes_graph_compiles_to_one_script() {
        let shapes = shapes();
        let first = script(&shapes);
        assert!(first.len() > 3, "{} statements", first.len());
        for _ in 0..8 {
            assert!(script(&shapes) == first, "another script for the same shapes graph");
        }
    }
}
