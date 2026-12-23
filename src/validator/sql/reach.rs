//! Which vertex types a relation's nodes can come from, read off the mapping at compile time.
//!
//! Over a mapped graph a node is a vertex id, and the text of an IRI is in its vertex type's
//! subject column. A constraint that reads that text (`sh:pattern` on IRIs, the ordering of
//! `sh:lessThan`) joined the whole dictionary — every subject of the graph — to the relation's
//! ids, though each map says where its subjects and objects can come from: a property column
//! makes literals, an edge table the vertices of its destination type. The UniProt mnemonic's
//! `sh:pattern` read the 64.5 M subjects of Swiss-Prot for values that are all literals.
//!
//! A [`Reach`] is the set of vertex types, by position in the mapping, or `None` when the
//! relation can hold any node (a constant, a closure, the whole graph). It only ever narrows a
//! lookup; `None` keeps the whole dictionary, so a relation this does not follow stays exact.
//!
//! *What would reverse it:* a mapping whose node ids do not name their vertex type (an id
//! shared by two types), where the set no longer bounds the lookup.

use crate::algebra::{Col, Expr, Op, Plan, Pred, RelId};
use crate::validator::sql::mapping::{Mapping, Object};
use rudof_rdf::rdf_core::vocabs::RdfVocab;
use std::cell::RefCell;
use std::collections::BTreeSet;

pub(crate) type Reach = Option<BTreeSet<usize>>;

/// The types both allow: `None` allows every type.
fn meet(a: &Reach, b: &Reach) -> Reach {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.intersection(b).copied().collect()),
        (Some(x), None) | (None, Some(x)) => Some(x.clone()),
        (None, None) => None,
    }
}

fn join(a: &Reach, b: &Reach) -> Reach {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.union(b).copied().collect()),
        _ => None,
    }
}

fn none() -> Reach {
    Some(BTreeSet::new())
}

/// The reach of each relation's focus (`f`) and value (`v`) columns, computed once each.
pub(crate) struct Reaches<'a> {
    plan: &'a Plan,
    mapping: &'a Mapping,
    known: RefCell<Vec<Option<(Reach, Reach)>>>,
    /// Per relation, the vertex types its readers can join its subjects to; see [`Self::demand`].
    demand: RefCell<Option<Vec<Reach>>>,
}

impl<'a> Reaches<'a> {
    pub(crate) fn new(plan: &'a Plan, mapping: &'a Mapping) -> Self {
        Reaches {
            plan,
            mapping,
            known: RefCell::new(vec![None; plan.len()]),
            demand: RefCell::new(None),
        }
    }

    /// The vertex types of the nodes in the `f` column of `id` (`f == true`), or its `v` column.
    pub(crate) fn of(&self, id: RelId, f: bool) -> Reach {
        let (focus, value) = self.both(id);
        if f { focus } else { value }
    }

    /// The vertex types the subjects of `id`'s pairs can matter for: every reader keeps only
    /// the pairs whose subject joins a node of its other input (a [`Op::Restrict`] by its
    /// nodes, a [`Op::Compose`] by its first relation's values), so the maps of a predicate
    /// whose subjects are none of those types make nothing that is kept. `None` when a reader
    /// keeps every pair, or the relation is a result.
    ///
    /// Swiss-Prot's `up:sequence` is the edges of 92 tables, of which a property shape on
    /// `up:Protein` reads two.
    pub(crate) fn demand(&self, id: RelId) -> Reach {
        if self.demand.borrow().is_none() {
            let mut demand: Vec<Reach> = vec![none(); self.plan.len()];
            let roots = self
                .plan
                .checks
                .iter()
                .map(|c| c.rows)
                .chain(self.plan.fragment)
                .chain(self.plan.conforming);
            for root in roots {
                demand[root.index()] = None;
            }
            for reader in self.plan.ids() {
                let op = self.plan.op(reader);
                for input in op.inputs() {
                    let wanted = match op {
                        Op::Restrict { pairs, nodes } if *pairs == input && *nodes != input => self.of(*nodes, true),
                        Op::Compose(a, b) if *b == input && *a != input => self.of(*a, false),
                        _ => None,
                    };
                    demand[input.index()] = join(&demand[input.index()], &wanted);
                }
            }
            *self.demand.borrow_mut() = Some(demand);
        }
        self.demand.borrow().as_ref().expect("computed")[id.index()].clone()
    }

    fn both(&self, id: RelId) -> (Reach, Reach) {
        if let Some(known) = &self.known.borrow()[id.index()] {
            return known.clone();
        }
        let out = self.compute(id);
        self.known.borrow_mut()[id.index()] = Some(out.clone());
        out
    }

    /// The subjects and objects of the maps of `predicate`.
    fn predicate(&self, predicate: &str) -> (Reach, Reach) {
        let mut subjects = none();
        let mut objects = none();
        for m in self.mapping.maps.iter().filter(|m| m.predicate == predicate) {
            subjects = join(&subjects, &Some([m.subject.vertex].into()));
            let object = match &m.object {
                Object::Node(node) => Some([node.vertex].into()),
                Object::Literal { .. } | Object::Triple { .. } | Object::Constant { id: None, .. } => none(),
                Object::Iri { vertices: false, .. } => none(),
                Object::Iri { vertices: true, .. } => None,
                Object::Constant { id: Some(id), .. } => self.mapping.vertex_of(*id).map(|v| [v].into()),
            };
            objects = join(&objects, &object);
        }
        (subjects, objects)
    }

    /// The types `pred` holds the column `c` of a row it keeps to: those of the relations it
    /// is a member of. `None` where it holds it to none.
    fn forced(&self, pred: &Pred, c: Col) -> Reach {
        match pred {
            Pred::Member(Expr::Col(col), r) if *col == c => self.both(*r).0,
            Pred::Or(ps) => ps.iter().fold(none(), |acc, p| join(&acc, &self.forced(p, c))),
            Pred::And(ps) => ps.iter().fold(None, |acc, p| meet(&acc, &self.forced(p, c))),
            _ => None,
        }
    }

    fn compute(&self, id: RelId) -> (Reach, Reach) {
        let both = |r: Reach| (r.clone(), r);
        match self.plan.op(id) {
            Op::Empty(_) => (none(), none()),
            Op::Predicate(iri) => self.predicate(iri.as_str()),
            Op::Class(class) => both(Some(
                self.mapping
                    .maps
                    .iter()
                    .filter(|m| m.predicate == RdfVocab::rdf_type().as_str())
                    .filter(|m| match &m.object {
                        Object::Constant { iri, id } => self.mapping.may_be_subclass(iri, *id, class.as_str()),
                        _ => true,
                    })
                    .map(|m| m.subject.vertex)
                    .collect(),
            )),
            Op::Union(rels) => rels.iter().fold((none(), none()), |(f, v), r| {
                let (rf, rv) = self.both(*r);
                (join(&f, &rf), join(&v, &rv))
            }),
            // A filter keeps the nodes its predicate says are members of a relation: of that
            // relation's types too. Within a scope, a shape's focus nodes are the scope's nodes
            // that are targets, of the target classes' types, where the scope's could be any.
            Op::Filter(r, pred) => {
                let (f, v) = self.both(*r);
                (meet(&f, &self.forced(pred, Col::F)), meet(&v, &self.forced(pred, Col::V)))
            },
            Op::Distinct(r) | Op::RowPairs(r) => self.both(*r),
            Op::Restrict { pairs, .. } => self.both(*pairs),
            Op::Repeat { rel, .. } => self.both(*rel),
            Op::PairRows { pairs, .. } => self.both(*pairs),
            Op::PairJoin { left, .. } => self.both(*left),
            Op::Focus(r) | Op::Identity(r) => both(self.both(*r).0),
            Op::Values(r) => both(self.both(*r).1),
            Op::Inverse(r) => {
                let (f, v) = self.both(*r);
                (v, f)
            },
            Op::Compose(a, b) => (self.both(*a).0, self.both(*b).1),
            Op::Closure { base, step } => {
                let (f, v) = self.both(*base);
                (f, join(&v, &self.both(*step).1))
            },
            Op::NodeRows(r) => (self.both(*r).0, none()),
            Op::Count { focus, .. } => (self.both(*focus).0, none()),
            Op::Duplicates { pairs, .. } => (self.both(*pairs).0, none()),
            Op::Outgoing { pairs, .. } => (self.both(*pairs).0, None),
            Op::Constants(_) | Op::Triples | Op::AllNodes | Op::Scope | Op::RowTriples(_) | Op::Arcs { .. } => {
                (None, None)
            },
        }
    }
}
