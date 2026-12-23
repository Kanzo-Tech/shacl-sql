// The Shape Fragment of a GraphAr graph, written as a GraphAr graph with the same shapes, on native
// DuckDB. The mapping is shacl-sql's, of the same graph; the wasm package is `wasm/`'s, built with
// wasm-bindgen `--target web`.
//
//   npm run build && node examples/subset.mjs <pkg dir> <shapes.ttl> <graph dir> <entry> <mapping.json> <out dir> [memory]
import { mkdirSync, readFileSync, rmSync, unlinkSync, writeFileSync } from 'node:fs';
import { dirname } from 'node:path';
import { DuckDBInstance } from '@duckdb/node-api';
import { attach } from '@kanzo-tech/graphar';
import { rdf } from '@kanzo-tech/graphar/rdf';
import { initWriter } from '@kanzo-tech/graphar/write';
import { subset } from '../dist/subset.js';

const [pkg, shapes, dir, entry, mappingFile, out, memory = '2GB'] = process.argv.slice(2);
const { initSync, compile_fragment } = await import(`${pkg}/shacl_sql_wasm.js`);
initSync({ module: readFileSync(`${pkg}/shacl_sql_wasm_bg.wasm`) });
await initWriter(readFileSync(new URL(import.meta.resolve('@kanzo-tech/graphar/write')).pathname.replace(/dist\/write\.js$/, 'pkg/graphar_rdf_wasm_bg.wasm')));

const db = await DuckDBInstance.create(':memory:');
const con = await db.connect();
await con.run(`SET memory_limit = '${memory}'`);
const engine = {
  async query(sql) {
    const r = await con.runAndReadAll(sql);
    const cols = r.getColumnsObjectJS();
    return {
      numRows: r.currentRowCount,
      schema: { fields: r.columnNames().map((name) => ({ name })) },
      getChild: (n) => (cols[n] ? { length: cols[n].length, get: (i) => cols[n][i] ?? null, toArray: () => cols[n] } : null),
    };
  },
  async copyFileToBuffer(name) { return readFileSync(name); },
  async dropFiles(names) { for (const n of names) try { unlinkSync(n); } catch {} },
};
// `year`: the GraphAr user-defined type graphar-rdf writes a `xsd:gYear` as, for a type with no rows.
const graph = await attach(engine, 'g', (paths) => paths.map((p) => `${dir}/${p}`), { entry, userTypes: { year: 'INTEGER' } });
const view = await rdf(graph);
const mapping = readFileSync(mappingFile, 'utf8');
const t0 = performance.now();
for (const statement of compile_fragment(readFileSync(shapes, 'utf8'), mapping, 'fragment')) await con.run(statement);
const t1 = performance.now();
rmSync(out, { recursive: true, force: true });
const put = async (path, bytes) => {
  mkdirSync(dirname(`${out}/${path}`), { recursive: true });
  writeFileSync(`${out}/${path}`, bytes);
};
const written = await subset(engine, put, view, JSON.parse(mapping), 'fragment');
const t2 = performance.now();
const total = (xs) => xs.reduce((a, [, n]) => a + n, 0);
const triples = Number((await con.runAndReadAll('SELECT count(*) FROM fragment')).getRows()[0][0]);
console.log(JSON.stringify({ fragment: triples, fragment_s: +((t1 - t0) / 1000).toFixed(1), write_s: +((t2 - t1) / 1000).toFixed(1), vertices: total(written.vertices), edges: total(written.edges) }));
