//! Validates a GraphAr graph through its mapping one window of focus nodes at a time, on native
//! DuckDB: the vertex ids `[lo, lo + WINDOW)`, each window a scope ([`validate_mapped`]'s
//! `focus`), and reports per window the peak resident memory and the bytes read. Usage:
//!   cargo run --release --features duckdb --example windowed -- <shapes.ttl> <mapping.json> <attach.sql> <out.tsv>
//! with `WINDOW` (ids per window, default 65536), `MEM` (default 8GB), `THREADS` (default 4),
//! `TYPE` (window only the vertex table of that name), `WINDOWS` (run only that many windows,
//! spread over the ids), `SETTINGS` (more statements for DuckDB) and `LOG` (a file each statement
//! is appended to, with its time, resident memory and the bytes read so far).
//!
//! The peak is the process's (`VmHWM`, reset before each window), and the bytes read its
//! `rchar`: what DuckDB read from the files, which over HTTP would be the range requests.
use rudof_rdf::rdf_core::RDFFormat;
use rudof_rdf::rdf_impl::ReaderMode;
use shacl::ir::IRSchema;
use shacl_sql::validator::sql::{DuckDbEngine, Mapping, Row, SqlEngine, validate_mapped};
use std::time::Instant;

/// The engine, each statement written to `LOG` when set, with its time and resident memory.
struct Logged(DuckDbEngine);

impl Logged {
    fn log(&self, sql: &str, t: Instant, failed: bool) {
        if let Ok(path) = std::env::var("LOG") {
            use std::io::Write;
            let mut f = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
            writeln!(f, "-- {}{:.2}s rss {:.0} MB read {:.0} MB\n{sql};\n", if failed { "FAILED " } else { "" }, t.elapsed().as_secs_f64(), status("VmRSS:"), read_mb()).unwrap();
        }
    }
}

impl SqlEngine for Logged {
    type Error = duckdb::Error;
    async fn execute(&self, sql: &str) -> Result<(), Self::Error> {
        let t = Instant::now();
        let r = self.0.execute(sql).await;
        self.log(sql, t, r.is_err());
        r
    }
    async fn rows(&self, sql: &str) -> Result<Vec<Row>, Self::Error> {
        let t = Instant::now();
        let r = self.0.rows(sql).await;
        self.log(sql, t, r.is_err());
        r
    }
}

fn status(key: &str) -> f64 {
    std::fs::read_to_string("/proc/self/status")
        .unwrap_or_default()
        .lines()
        .find(|l| l.starts_with(key))
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|k| k.parse::<f64>().ok())
        .map(|kb| kb / 1024.0)
        .unwrap_or(f64::NAN)
}

/// Bytes the process has read from files so far (`rchar`), in MB.
fn read_mb() -> f64 {
    std::fs::read_to_string("/proc/self/io")
        .unwrap_or_default()
        .lines()
        .find(|l| l.starts_with("rchar:"))
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|b| b.parse::<f64>().ok())
        .map(|b| b / 1e6)
        .unwrap_or(f64::NAN)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [shapes, mapping, attach, out] = &args[..] else {
        panic!("usage: windowed <shapes.ttl> <mapping.json> <attach.sql> <out.tsv>")
    };
    let schema = IRSchema::from_str(&std::fs::read_to_string(shapes).unwrap(), &RDFFormat::Turtle, None, &ReaderMode::Strict)
        .expect("shapes");
    let mapping = Mapping::from_json(&std::fs::read_to_string(mapping).unwrap()).expect("mapping");
    let window: i64 = std::env::var("WINDOW").ok().and_then(|w| w.parse().ok()).unwrap_or(65536);
    let engine = Logged(DuckDbEngine::in_memory().unwrap());
    let c = engine.0.connection();
    c.execute_batch(&format!(
        "SET threads={}; SET memory_limit='{}'; SET temp_directory=''; {}",
        std::env::var("THREADS").unwrap_or("4".into()),
        std::env::var("MEM").unwrap_or("8GB".into()),
        // `SETTINGS`, more statements for the engine (`SET enable_external_file_cache=false`).
        std::env::var("SETTINGS").unwrap_or_default(),
    ))
    .unwrap();
    c.execute_batch(&std::fs::read_to_string(attach).unwrap()).unwrap();
    // The ids to window: every vertex's, or with `TYPE` those of the vertex types whose table
    // names it.
    let mut spans = Vec::new();
    for v in &mapping.vertices {
        if std::env::var("TYPE").is_ok_and(|t| !v.table.contains(&format!("\"{t}\""))) {
            continue;
        }
        let n: i64 = c.query_row(&format!("SELECT count(*) FROM {}", v.table), [], |r| r.get(0)).unwrap();
        spans.push((v.offset + 1, v.offset + n + 1, if v.blank { 'B' } else { 'I' }));
    }
    let ids: i64 = spans.iter().map(|(a, b, _)| b - a).sum();
    let t0 = Instant::now();
    let mut lines = Vec::new();
    let mut peak = 0f64;
    let windows: Vec<(i64, i64, char)> = spans
        .iter()
        .flat_map(|&(a, b, k)| (a..b).step_by(window as usize).map(move |lo| (lo, (lo + window).min(b), k)))
        .collect();
    // `WINDOWS`, when set, the number of windows to run, spread evenly over the ids: a probe of
    // the peak that does not validate the whole graph.
    let windows: Vec<_> = match std::env::var("WINDOWS").ok().and_then(|n| n.parse::<usize>().ok()) {
        Some(n) if n < windows.len() => (0..n).map(|k| windows[k * windows.len() / n]).collect(),
        _ => windows,
    };
    for (lo, hi, kind) in windows {
        c.execute_batch(&format!(
            "CREATE OR REPLACE TEMPORARY TABLE shacl_window AS \
             SELECT '{kind}' AS s_type, range AS s_id, '' AS s_value FROM range({lo}, {hi})"
        ))
        .unwrap();
        let _ = std::fs::write("/proc/self/clear_refs", "5");
        let (t, r) = (Instant::now(), read_mb());
        let report = futures::executor::block_on(validate_mapped(&schema, mapping.clone(), Some("shacl_window"), &engine))
            .expect("validates");
        let hwm = status("VmHWM:");
        peak = peak.max(hwm);
        eprintln!(
            "window [{lo}, {hi}): {:.2}s, peak {:.0} MB, read {:.0} MB, results {}",
            t.elapsed().as_secs_f64(),
            hwm,
            read_mb() - r,
            report.results().len()
        );
        for r in report.results() {
            lines.push(format!(
                "{}\t{}\t{}\t{}",
                r.focus_node(),
                r.path().map(|p| p.to_string()).unwrap_or_default(),
                r.value().map(|v| v.to_string()).unwrap_or_default(),
                r.constraint_component()
            ));
        }
    }
    lines.sort();
    std::fs::write(out, lines.join("\n") + "\n").unwrap();
    println!(
        "{} ids in windows of {window}: {:.2}s, peak {:.0} MB, read {:.0} MB, results {}",
        ids,
        t0.elapsed().as_secs_f64(),
        peak,
        read_mb(),
        lines.len()
    );
}
