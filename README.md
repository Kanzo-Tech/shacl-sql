# shacl-sql

SHACL validation compiled to SQL. A SHACL shapes graph becomes relational algebra and then one
DuckDB SQL script, which validates an RDF graph where it is stored: as triples, or as an
[Apache GraphAr](https://graphar.apache.org) property graph read through its RML mapping, without
materialising the triples. The compiler also builds for `wasm32-unknown-unknown` (`wasm/`), so the
same script runs on DuckDB-Wasm in the browser.

Shapes are read with [rudof](https://github.com/rudof-project/rudof)'s crates from crates.io.

    git submodule update --init      # the W3C SHACL test suites
    cargo test --features duckdb

This is research code for evaluating the approach, not a release. Apache-2.0, as graphar.

## Subsetting

`compile_fragment` (wasm) compiles a shapes graph to the script of its Shape Fragment over a GraphAr
mapping: the triples that make the conforming nodes conform, by id. `js/` is the host side:
`subset` writes that fragment as a GraphAr graph with the source's own shapes, through
`@kanzo-tech/graphar`'s writer, so it reads as RDF through the same mapping. `js/examples/subset.mjs`
runs both on native DuckDB.
