/**
 * A Shape Fragment of a GraphAr graph, written as a GraphAr graph with the same shapes.
 *
 * shacl-sql's `compile_fragment` leaves the fragment in a table by id: a vertex is its id under the
 * mapping (`offset + index + 1`), and only a term that is no vertex is spelled. {@link subset} reads
 * the source graph's own rows restricted to it and hands them to `@kanzo-tech/graphar`'s writer,
 * with the shapes the source was written with, so the subset is read as RDF through the same
 * mapping:
 *
 * - every vertex the fragment names, as a subject or an object, is a row;
 * - a column keeps its values where the fragment has a triple of the column's predicate, of its kind
 *   of term (its datatype, or a language tag), from that row; else it is empty;
 * - an edge is kept where the fragment has it.
 *
 * Read back, the subset is the fragment and the `rdf:type` of each row its shape fixes: GraphAr
 * states a class by the vertex type, not per triple, and the shapes require it. On the human
 * UniProt proteome that is 1,393,857 triples of the fragment and 223,836 classes, exactly.
 *
 * A column of a set keeps all its values or none: the fragment of a shape whose path is the
 * predicate has every value of it. *What would reverse it:* a shape that keeps only some values of
 * a set (`sh:qualifiedValueShape`, a path through a value's own shape), which needs the values
 * filtered one by one against the fragment's lexical forms.
 */

import type { Rdf } from '@kanzo-tech/graphar/rdf';
import { type Engine, type Put, type WriteOptions, type Written, write } from '@kanzo-tech/graphar/write';

/** The vertices of shacl-sql's mapping, as `compile` and `compile_fragment` read them. */
export interface Mapping {
  readonly vertices: readonly { readonly table: string; readonly offset: number }[];
}

const RDF_TYPE = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#type';
const LANG_STRING = 'http://www.w3.org/1999/02/22-rdf-syntax-ns#langString';
/** A column the class goes in: no property of a GraphAr type is named so. */
const CLASS = '_shacl_sql_class';

const lit = (value: string): string => `'${value.replaceAll("'", "''")}'`;
const ident = (name: string): string => `"${name.replaceAll('"', '""')}"`;
/** A table's name as the mapping or the graph quotes it, without the quotes. */
const bare = (table: string): string => table.replaceAll('"', '');

/** What tells a column's triples apart within its predicate: a datatype, `@` for a tagged text. */
const kindOf = (termType: string, datatype: string | undefined): string =>
  termType !== 'Literal' ? '' : datatype === LANG_STRING ? '@' : (datatype ?? '');

/** The subject of a row of `t` under `alias`, as the writer takes it: a blank node with `_:`. */
function spell(t: Rdf['vertexTypes'][number], alias: string): string {
  const subject = t.properties.find((p) => p.iri === undefined);
  if (subject === undefined) throw new Error(`${t.type} has no subject column`);
  const column = `${alias}.${ident(subject.name)}`;
  return `CAST(${subject.termType === 'BlankNode' ? `'_:' || ${column}` : column} AS VARCHAR)`;
}

let runs = 0;

/**
 * Writes the fragment in `fragment` (a table `compile_fragment` wrote, over `mapping`) of the graph
 * `view` reads as a GraphAr graph, through `put`. `view` must have its shape document: the subset is
 * written with it.
 *
 * @throws {Error} for a graph with no shape document, or a type the mapping does not number.
 */
export async function subset(
  engine: Engine,
  put: Put,
  view: Rdf,
  mapping: Mapping,
  fragment: string,
  options: WriteOptions = {},
): Promise<Written> {
  const shapes = view.shapes;
  if (shapes === undefined) throw new Error('the graph has no shape document to write the subset with');
  const signal = options.signal ?? new AbortController().signal;
  const q = (sql: string) => engine.query(sql, { signal });
  const offsets = new Map(mapping.vertices.map((v) => [bare(v.table), v.offset]));
  const offsetOf = (table: string): number => {
    const o = offsets.get(bare(table));
    if (o === undefined) throw new Error(`${table} is no vertex type of the mapping`);
    return o;
  };
  const run = ++runs;
  const named = `shacl_sql_subset_${run}_named`;
  const has = `shacl_sql_subset_${run}_has`;
  const f = ident(fragment);
  try {
    await q(`CREATE OR REPLACE TEMP TABLE ${ident(named)} AS SELECT s_id AS id FROM ${f} WHERE s_id <> 0 UNION SELECT o_id FROM ${f} WHERE o_id <> 0`);
    await q(
      `CREATE OR REPLACE TEMP TABLE ${ident(has)} AS SELECT s_id, list(DISTINCT p || '|' || ` +
        `CASE WHEN o_type <> 'L' THEN '' WHEN o_lang <> '' THEN '@' ELSE o_datatype END) AS ks FROM ${f} WHERE s_id <> 0 GROUP BY s_id`,
    );
    const types = new Map(view.vertexTypes.map((t) => [t.type, t]));
    const nodes = [];
    const vertices = [];
    for (const t of view.vertexTypes) {
      const id = `(${offsetOf(t.table)} + v.${ident(t.index)} + 1)`;
      const columns = t.properties
        .filter((p) => p.iri !== undefined)
        .map((p) => `CASE WHEN list_contains(h.ks, ${lit(`${p.iri}|${kindOf(p.termType, p.datatype)}`)}) THEN v.${ident(p.name)} END AS ${ident(p.name)}`);
      if (t.iri !== undefined) columns.push(`[${lit(t.iri)}] AS ${ident(CLASS)}`);
      nodes.push({
        label: t.type,
        properties: [
          ...t.properties.filter((p) => p.iri !== undefined).map((p) => ({ name: p.name, iri: p.iri, object: p.termType === 'IRI' ? 'iri' : p.termType === 'BlankNode' ? 'blank' : p.datatype })),
          ...(t.iri !== undefined ? [{ name: CLASS, iri: RDF_TYPE }] : []),
        ],
      });
      vertices.push({
        label: t.type,
        sql:
          `SELECT ${spell(t, 'v')} AS subject${columns.length ? `, ${columns.join(', ')}` : ''} FROM ${t.table} AS v ` +
          `LEFT JOIN ${ident(has)} AS h ON h.s_id = ${id} WHERE ${id} IN (SELECT id FROM ${ident(named)})`,
      });
    }
    const edges = [];
    const pairs = [];
    for (const e of view.edgeTypes) {
      const [s, d] = [types.get(e.srcType), types.get(e.dstType)];
      if (s === undefined || d === undefined) throw new Error(`${e.name}: an end is no vertex type of the graph`);
      edges.push({ source: e.srcType, destination: e.dstType, iri: e.iri });
      pairs.push({
        label: e.name,
        sql:
          `SELECT ${spell(s, 's')} AS source, ${spell(d, 'd')} AS destination FROM ${e.table} AS e ` +
          `JOIN ${f} AS f ON f.p = ${lit(e.iri)} AND f.s_id = ${offsetOf(s.table)} + e.${ident(e.src)} + 1 AND f.o_id = ${offsetOf(d.table)} + e.${ident(e.dst)} + 1 ` +
          `JOIN ${s.table} AS s ON s.${ident(s.index)} = e.${ident(e.src)} JOIN ${d.table} AS d ON d.${ident(d.index)} = e.${ident(e.dst)}`,
      });
    }
    return await write(engine, put, { shapes, tables: { schema: { nodes, edges }, vertices, edges: pairs } }, options);
  } finally {
    for (const t of [named, has]) await engine.query(`DROP TABLE IF EXISTS ${ident(t)}`, { signal: new AbortController().signal }).catch(() => undefined);
  }
}
