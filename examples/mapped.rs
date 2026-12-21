//! Validates a GraphAr graph read through its mapping, on native DuckDB, and reports time,
//! peak memory and every result. Usage:
//!   cargo run --release --features duckdb --example mapped -- <shapes.ttl> <mapping.json> <attach.sql> <out.tsv>
//! with `MEM` (memory limit, default 8GB) and `THREADS` (default 4); `NOSPILL=1` forbids spilling.
use rudof_rdf::rdf_core::RDFFormat;
use rudof_rdf::rdf_impl::ReaderMode;
use shacl::ir::IRSchema;
use shacl_sql::validator::sql::{DuckDbEngine, Mapping, validate_mapped};
use std::time::Instant;

fn rss_gb() -> f64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    status
        .lines()
        .find(|l| l.starts_with("VmHWM:"))
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|k| k.parse::<f64>().ok())
        .map(|kb| kb / 1024.0 / 1024.0)
        .unwrap_or(f64::NAN)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [shapes, mapping, attach, out] = &args[..] else {
        panic!("usage: mapped <shapes.ttl> <mapping.json> <attach.sql> <out.tsv>")
    };
    let schema = IRSchema::from_str(&std::fs::read_to_string(shapes).unwrap(), &RDFFormat::Turtle, None, &ReaderMode::Strict)
        .expect("shapes");
    let mapping = Mapping::from_json(&std::fs::read_to_string(mapping).unwrap()).expect("mapping");
    let engine = DuckDbEngine::in_memory().unwrap();
    let c = engine.connection();
    c.execute_batch(&format!(
        "SET threads={}; SET memory_limit='{}';{}",
        std::env::var("THREADS").unwrap_or("4".into()),
        std::env::var("MEM").unwrap_or("8GB".into()),
        if std::env::var_os("NOSPILL").is_some() { " SET temp_directory='';" } else { "" }
    ))
    .unwrap();
    let t0 = Instant::now();
    c.execute_batch(&std::fs::read_to_string(attach).unwrap()).unwrap();
    let attached = t0.elapsed().as_secs_f64();
    if let Ok(dump) = std::env::var("DUMP") {
        // Each statement on its own, timed: where a script spends its time and memory.
        let script = shacl_sql::validator::sql::script_mapped(&schema, mapping.clone()).expect("a script");
        let mut log = String::new();
        std::fs::write(format!("{dump}.script"), script.join(";\n\n")).unwrap();
        for s in &script {
            let t = Instant::now();
            let r = if s.trim_start().starts_with("SELECT") {
                c.prepare(s).and_then(|mut st| st.query_map([], |_| Ok(())).map(|rows| rows.count()))
            } else {
                c.execute_batch(s).map(|_| 0)
            };
            let line = format!("-- {:.2}s rss {:.2}GB {:?}\n{s}\n\n", t.elapsed().as_secs_f64(), rss_gb(), r.as_ref().err());
            eprint!("{}", &line[..line.find('\n').unwrap() + 1]);
            log.push_str(&line);
            std::fs::write(&dump, &log).unwrap();
            if r.is_err() {
                std::process::exit(1);
            }
        }
        return;
    }
    let t1 = Instant::now();
    let report = futures::executor::block_on(validate_mapped(&schema, mapping, None, &engine)).expect("validates");
    let secs = t1.elapsed().as_secs_f64();
    let mut lines: Vec<String> = report
        .results()
        .iter()
        .map(|r| {
            format!(
                "{}\t{}\t{}\t{}",
                r.focus_node(),
                r.path().map(|p| p.to_string()).unwrap_or_default(),
                r.value().map(|v| v.to_string()).unwrap_or_default(),
                r.constraint_component()
            )
        })
        .collect();
    lines.sort();
    std::fs::write(out, lines.join("\n") + "\n").unwrap();
    let mut groups = std::collections::BTreeMap::<String, usize>::new();
    for r in report.results() {
        *groups
            .entry(format!("{} {}", r.path().map(|p| p.to_string()).unwrap_or_default(), r.constraint_component()))
            .or_default() += 1;
    }
    println!("attach {attached:.2}s, validated in {secs:.2}s, maxRSS {:.2}GB, results {}", rss_gb(), lines.len());
    for (k, n) in groups {
        println!("{n}\t{k}");
    }
    println!("unchecked {:?}", report.unchecked());
}
