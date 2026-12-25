//! One spelling for each recursive type. The checker's types are equal when their infinite
//! unrollings are; the calculus compares them as written. So equal types get one spelling here,
//! and a spelling unrolls to exactly its head over the spellings of its parts. A fold or an unfold
//! at the root of a type is then the only conversion between two readings of it.

use super::types::{BOOL, EMPTY, FLOAT, INT, STRING, Types, UNIT};
use goat_cert::MixMap;
use goat_cert::syntax::{self as cx, Atom, Label};
use goat_cert::table::{Id, Node as Listed};
use std::collections::{BTreeMap, BTreeSet};

/// The most nodes a spelling may have. Types that recur through each other can need a spelling
/// that grows with every order of them.
const LARGEST_SPELLING: usize = 50_000;

/// The same for spellings that give the entries of a spread a `mu`, which are one more attempt at
/// a program that has already failed, so they are held to less.
const LARGEST_EXTENDED_SPELLING: usize = 2_000;

/// What a type is made of, apart from its parts.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Head {
    Int,
    Float,
    Bool,
    Unit,
    Text,
    Var(Atom),
    Arrow,
    Group {
        name: u32,
        tags: Vec<Vec<u32>>,
    },
    Record {
        entries: Vec<(Label, Presence)>,
        tail: Option<Atom>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Presence {
    Field,
    /// The entry's presence is a part of the record, just before the entry's type.
    Maybe,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Node {
    head: Head,
    parts: Vec<usize>,
    group: Option<cx::Group>,
}

/// A type as `read` finds it: its nodes, and which of them is the whole.
type Graph = (Vec<Node>, usize);

/// The spellings one program's types have had. A program writes a type at many nodes, and again
/// at each export of it.
#[derive(Default)]
pub(super) struct Spellings {
    /// Whether each entry a spread adds to an object gets a `mu`.
    binds_extensions: bool,
    known: MixMap<Graph, Option<Id>>,
    /// `known` again, by the type's number, so that one seen before is not read into a graph.
    numbered: MixMap<Id, Option<Id>>,
}

impl Spellings {
    pub(super) fn binding_extensions() -> Spellings {
        Spellings {
            binds_extensions: true,
            ..Spellings::default()
        }
    }

    /// The spelling of the closed type `t`, or `None` when it would pass `LARGEST_SPELLING`.
    /// `objects` holds the labels of each literal with methods, and is the same at every call.
    /// Such a record gets a `mu` before any other type does: every method's parameter is that
    /// record, so one `mu` there keeps the spelling small, and `V_Obj` unfolds it.
    pub(super) fn of(&mut self, types: &mut Types, t: Id, objects: &[Vec<Label>]) -> Option<Id> {
        if let Some(known) = self.numbered.get(&t) {
            return *known;
        }
        let spelled = self.of_graph(types, t, objects);
        self.numbered.insert(t, spelled);
        spelled
    }

    fn of_graph(&mut self, types: &mut Types, t: Id, objects: &[Vec<Label>]) -> Option<Id> {
        let mut reading = Reading::default();
        let root = reading.read(types, t, None)?;
        let graph = (reading.nodes.into_iter().collect::<Option<Vec<_>>>()?, root);
        if let Some(known) = self.known.get(&graph) {
            return *known;
        }
        let (merged, root) = merge_equal(graph.0.clone(), root);
        let spelled = Speller::new(merged, objects, self.binds_extensions)
            .spell(types, root, &[])
            .map(|(id, _)| id);
        self.known.insert(graph, spelled);
        spelled
    }

    /// How many types have been spelled rather than recalled.
    pub(super) fn count(&self) -> usize {
        self.known.len()
    }
}

/// A type being read into a graph.
#[derive(Default)]
struct Reading {
    nodes: Vec<Option<Node>>,
    /// The slot of each enclosing `mu`.
    binders: Vec<usize>,
    /// The nodes no `mu` claimed a slot for, so that a part written again is not a node again.
    /// A type can write one part thousands of times.
    known: MixMap<Node, usize>,
    /// The slot of each closed type already read, which is read the same wherever it is.
    read: MixMap<Id, usize>,
}

impl Reading {
    /// The node of `t`, at the slot `at` when a `mu` has already claimed one for it.
    fn read(&mut self, types: &Types, t: Id, at: Option<usize>) -> Option<usize> {
        if at.is_none()
            && let Some(&slot) = self.read.get(&t)
        {
            return Some(slot);
        }
        let slot = self.read_new(types, t, at)?;
        if types.closed(t) {
            self.read.insert(t, slot);
        }
        Some(slot)
    }

    fn read_new(&mut self, types: &Types, t: Id, at: Option<usize>) -> Option<usize> {
        let mut group = None;
        let (head, parts) = match types.node(t) {
            Listed::Bvar(i) => {
                let outer = self.binders.len().checked_sub(1 + *i as usize)?;
                return self.binders.get(outer).copied();
            }
            Listed::Mu(body) => {
                let id = at.unwrap_or_else(|| self.claim());
                self.binders.push(id);
                let read = self.read(types, *body, Some(id));
                self.binders.pop();
                return read;
            }
            Listed::Int => (Head::Int, vec![]),
            Listed::Float => (Head::Float, vec![]),
            Listed::Bool => (Head::Bool, vec![]),
            Listed::Unit => (Head::Unit, vec![]),
            Listed::String => (Head::Text, vec![]),
            Listed::Var(a) => (Head::Var(*a), vec![]),
            Listed::Arrow(a, b) => {
                let parts = vec![self.read(types, *a, None)?, self.read(types, *b, None)?];
                (Head::Arrow, parts)
            }
            Listed::Grp(w, spine) => {
                group = Some(w.clone());
                let mut parts = Vec::new();
                for param in types.unspine(*spine) {
                    parts.push(self.read(types, param, None)?);
                }
                let head = Head::Group {
                    name: w.name,
                    tags: w.tags.clone(),
                };
                (head, parts)
            }
            Listed::Record(row) => self.read_record(types, *row)?,
            Listed::Empty | Listed::RowVar(_) | Listed::Ext(..) | Listed::Maybe(..) => return None,
        };
        let node = Node { head, parts, group };
        if let Some(id) = at {
            self.nodes[id] = Some(node);
            return Some(id);
        }
        if let Some(id) = self.known.get(&node) {
            return Some(*id);
        }
        let id = self.claim();
        self.known.insert(node.clone(), id);
        self.nodes[id] = Some(node);
        Some(id)
    }

    fn claim(&mut self) -> usize {
        self.nodes.push(None);
        self.nodes.len() - 1
    }

    /// The entries of `row` in label order, without those that are absent.
    fn read_record(&mut self, types: &Types, row: Id) -> Option<(Head, Vec<usize>)> {
        let read = types.entries(row);
        let tail = match types.node(read.tail) {
            Listed::RowVar(v) => Some(*v),
            _ => None,
        };
        let mut entries = read.entries;
        for (_, presence, _) in &mut entries {
            *presence = presence.filter(|p| *p != UNIT);
        }
        entries.sort_by_key(|(l, ..)| *l);
        let labels: Vec<Label> = entries.iter().map(|(l, ..)| *l).collect();
        let once = |l: Label| labels.iter().filter(|other| **other == l).count() == 1;
        entries.retain(|(l, p, _)| tail.is_some() || *p != Some(BOOL) || !once(*l));
        let mut parts = Vec::new();
        let mut shape = Vec::new();
        for (label, presence, t) in entries {
            shape.push(match presence {
                Some(p) => {
                    parts.push(self.read(types, p, None)?);
                    (label, Presence::Maybe)
                }
                None => (label, Presence::Field),
            });
            parts.push(self.read(types, t, None)?);
        }
        let head = Head::Record {
            entries: shape,
            tail,
        };
        Some((head, parts))
    }
}

/// The graph with one node for all nodes of equal unrolling, and where `root` went in it.
fn merge_equal(nodes: Vec<Node>, root: usize) -> (Vec<Node>, usize) {
    let mut class = vec![0; nodes.len()];
    let mut count = 0;
    loop {
        let mut numbers: MixMap<(usize, &Head, Vec<usize>), usize> = MixMap::default();
        let mut finer = Vec::with_capacity(nodes.len());
        for (at, node) in nodes.iter().enumerate() {
            let parts = node.parts.iter().map(|p| class[*p]).collect();
            let next = numbers.len();
            finer.push(
                *numbers
                    .entry((class[at], &node.head, parts))
                    .or_insert(next),
            );
        }
        let stable = numbers.len() == count;
        count = numbers.len();
        class = finer;
        if stable {
            break;
        }
    }
    let mut merged: BTreeMap<usize, Node> = BTreeMap::new();
    for (at, node) in nodes.iter().enumerate() {
        merged.entry(class[at]).or_insert_with(|| Node {
            parts: node.parts.iter().map(|p| class[*p]).collect(),
            ..node.clone()
        });
    }
    (merged.into_values().collect(), class[root])
}

/// A description of the type at `node` that does not depend on the graph's numbering.
fn description(graph: &[Node], node: usize) -> Vec<(Head, Vec<usize>)> {
    let mut found = vec![node];
    let mut numbers = MixMap::default();
    numbers.insert(node, 0);
    let mut out = Vec::new();
    while let Some(at) = found.get(out.len()).copied() {
        let mut parts = Vec::new();
        for part in &graph[at].parts {
            let next = numbers.len();
            parts.push(*numbers.entry(*part).or_insert_with(|| {
                found.push(*part);
                next
            }));
        }
        out.push((graph[at].head.clone(), parts));
    }
    out
}

fn reached_from(graph: &[Node], node: usize) -> BTreeSet<usize> {
    let mut seen = BTreeSet::new();
    let mut left = graph[node].parts.clone();
    while let Some(at) = left.pop() {
        if seen.insert(at) {
            left.extend(&graph[at].parts);
        }
    }
    seen
}

/// Whether a cycle of `knot` passes through no type of `bound`.
fn recurs(graph: &[Node], knot: &BTreeSet<usize>, bound: &BTreeSet<usize>) -> bool {
    let mut left: BTreeSet<usize> = knot.difference(bound).copied().collect();
    loop {
        let before = left.len();
        let ends: Vec<usize> = left
            .iter()
            .filter(|n| graph[**n].parts.iter().all(|p| !left.contains(p)))
            .copied()
            .collect();
        for end in ends {
            left.remove(&end);
        }
        if left.is_empty() || left.len() == before {
            return !left.is_empty();
        }
    }
}

/// Where a `mu` goes in a knot of types that recur through each other, the most wanted first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Place {
    /// An entry a spread added to an object. It gets a `mu` whether or not a cycle needs one, so
    /// the object's record is spelled as the instance of its row that holds the entry.
    Extension,
    Object,
    Record,
    Group,
    Function,
}

const PLACES: [Place; 5] = [
    Place::Extension,
    Place::Object,
    Place::Record,
    Place::Group,
    Place::Function,
];

/// The literals with methods whose labels are all among `entries`.
fn literals_within<'a>(
    entries: &'a [(Label, Presence)],
    objects: &'a [Vec<Label>],
) -> impl Iterator<Item = &'a Vec<Label>> {
    objects
        .iter()
        .filter(|o| o.iter().all(|l| entries.iter().any(|(e, _)| e == l)))
}

/// The types of the entries that a record holds beyond the object literal it extends.
fn extensions(graph: &[Node], objects: &[Vec<Label>]) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    for node in graph {
        let Head::Record { entries, .. } = &node.head else {
            continue;
        };
        let literals: Vec<_> = literals_within(entries, objects).collect();
        let mut parts = node.parts.iter();
        for (label, presence) in entries {
            if *presence == Presence::Maybe {
                parts.next();
            }
            let part = parts.next();
            if !literals.is_empty() && literals.iter().all(|o| !o.contains(label)) {
                found.extend(part);
            }
        }
    }
    found
}

fn place(node: &Node, objects: &[Vec<Label>]) -> Place {
    match &node.head {
        Head::Record { entries, .. } if literals_within(entries, objects).next().is_some() => {
            Place::Object
        }
        Head::Record { .. } => Place::Record,
        Head::Group { .. } => Place::Group,
        _ => Place::Function,
    }
}

/// The types of `knot` that get a `mu`, in the order they are solved.
fn binders_of(
    graph: &[Node],
    knot: &BTreeSet<usize>,
    objects: &[Vec<Label>],
    extensions: &BTreeSet<usize>,
) -> Vec<usize> {
    let place = |n: usize| {
        if extensions.contains(&n) {
            Place::Extension
        } else {
            place(&graph[n], objects)
        }
    };
    let mut ranked: Vec<usize> = knot.iter().copied().collect();
    ranked.sort_by_cached_key(|n| (place(*n), description(graph, *n)));
    let mut bound = BTreeSet::new();
    for wanted in PLACES {
        bound.extend(ranked.iter().filter(|n| place(**n) == wanted));
        if !recurs(graph, knot, &bound) {
            break;
        }
    }
    for n in ranked.iter().rev() {
        if !extensions.contains(n) && bound.remove(n) && recurs(graph, knot, &bound) {
            bound.insert(*n);
        }
    }
    ranked.retain(|n| bound.contains(n));
    ranked
}

#[derive(Clone, Copy)]
struct Binder {
    knot: usize,
    rank: usize,
}

/// The `mu`s around a spelling, outermost first, `None` for one it may not name.
type Scope = Vec<Option<usize>>;

struct Speller {
    graph: Vec<Node>,
    binders: BTreeMap<usize, Binder>,
    size: usize,
    largest: usize,
    /// Each node's spelling under each scope it was spelled in, with its size written out.
    spelled: MixMap<(usize, Scope), (Id, usize)>,
}

impl Speller {
    fn new(graph: Vec<Node>, objects: &[Vec<Label>], binds_extensions: bool) -> Speller {
        let reached: Vec<BTreeSet<usize>> =
            (0..graph.len()).map(|n| reached_from(&graph, n)).collect();
        let extensions = if binds_extensions {
            extensions(&graph, objects)
        } else {
            BTreeSet::new()
        };
        let mut binders = BTreeMap::new();
        let mut placed = BTreeSet::new();
        for n in 0..graph.len() {
            if placed.contains(&n) || !reached[n].contains(&n) {
                continue;
            }
            let mut knot = reached[n].clone();
            knot.retain(|m| reached[*m].contains(&n));
            for (rank, m) in binders_of(&graph, &knot, objects, &extensions)
                .into_iter()
                .enumerate()
            {
                binders.insert(m, Binder { knot: n, rank });
            }
            placed.extend(knot);
        }
        Speller {
            graph,
            binders,
            size: 0,
            spelled: MixMap::default(),
            largest: if binds_extensions {
                LARGEST_EXTENDED_SPELLING
            } else {
                LARGEST_SPELLING
            },
        }
    }

    /// The spelling of `node` under the `mu`s of `scope`, `None` for one it may not name, and
    /// how many types it has written out. A type names only the binders before it in its knot
    /// (Bekić's solution), which is what makes each spelling unroll to the spellings of its parts
    /// exactly.
    fn spell(
        &mut self,
        types: &mut Types,
        node: usize,
        scope: &[Option<usize>],
    ) -> Option<(Id, usize)> {
        let key = (node, scope.to_vec());
        let before = self.size;
        if let Some(&(id, size)) = self.spelled.get(&key) {
            self.size += size;
            return (self.size <= self.largest).then_some((id, size));
        }
        self.size += 1;
        if self.size > self.largest {
            return None;
        }
        let id = self.spell_new(types, node, scope)?;
        let size = self.size - before;
        self.spelled.insert(key, (id, size));
        Some((id, size))
    }

    fn spell_new(&mut self, types: &mut Types, node: usize, scope: &[Option<usize>]) -> Option<Id> {
        let Some(own) = self.binders.get(&node).copied() else {
            return self.spell_head(types, node, scope);
        };
        if let Some(depth) = scope.iter().rev().position(|m| *m == Some(node)) {
            return Some(types.bvar(depth as u32));
        }
        let before = |m: &usize| {
            let other = self.binders[m];
            other.knot == own.knot && other.rank < own.rank
        };
        let mut inner: Scope = scope.iter().map(|m| m.filter(before)).collect();
        inner.push(Some(node));
        let body = self.spell_head(types, node, &inner)?;
        Some(types.mu(body))
    }

    fn spell_head(
        &mut self,
        types: &mut Types,
        node: usize,
        scope: &[Option<usize>],
    ) -> Option<Id> {
        let Node { head, parts, group } = self.graph[node].clone();
        let parts: Vec<Id> = parts
            .iter()
            .map(|p| self.spell(types, *p, scope).map(|(id, _)| id))
            .collect::<Option<_>>()?;
        Some(match head {
            Head::Int => INT,
            Head::Float => FLOAT,
            Head::Bool => BOOL,
            Head::Unit => UNIT,
            Head::Text => STRING,
            Head::Var(a) => types.var(a),
            Head::Arrow => {
                let [param, result] = <[Id; 2]>::try_from(parts).ok()?;
                types.arrow(param, result)
            }
            Head::Group { .. } => {
                let spine = types.spine(&parts);
                types.grp(group.as_ref()?, spine)
            }
            Head::Record { entries, tail } => {
                let mut parts = parts.into_iter().rev();
                let mut row = tail.map_or(EMPTY, |a| types.row_var(a));
                for (label, presence) in entries.iter().rev() {
                    let field = parts.next()?;
                    let presence = match presence {
                        Presence::Field => None,
                        Presence::Maybe => Some(parts.next()?),
                    };
                    row = types.entry(*label, presence, field, row);
                }
                types.record(row)
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spelling(types: &mut Types, t: Id, objects: &[Vec<Label>]) -> Option<Id> {
        Spellings::default().of(types, t, objects)
    }

    fn record(types: &mut Types, fields: &[(Label, Id)]) -> Id {
        let row = types.row_of(fields.to_vec(), EMPTY);
        types.record(row)
    }

    /// `mu x. {1: x -> Int, 2: x -> x}`
    fn counter(types: &mut Types) -> Id {
        let receiver = types.bvar(0);
        let fields = [
            (1, types.arrow(receiver, INT)),
            (2, types.arrow(receiver, receiver)),
        ];
        let body = record(types, &fields);
        types.mu(body)
    }

    fn first_field(types: &mut Types, t: Id) -> Id {
        let whole = types.unrolled(t);
        let row = types
            .as_record(whole)
            .expect("a record unrolls to a record");
        types.entries(row).entries[0].2
    }

    #[test]
    fn a_part_written_many_times_is_read_into_one_node() {
        let mut types = Types::new();
        let mut t = INT;
        for _ in 0..16 {
            t = types.arrow(t, t);
        }
        let mut reading = Reading::default();
        reading.read(&types, t, None).expect("a closed type");
        assert_eq!(reading.nodes.len(), 17);
    }

    #[test]
    fn a_type_and_its_unrolling_have_one_spelling() {
        for objects in [vec![], vec![vec![1, 2]]] {
            let mut types = Types::new();
            let counter = counter(&mut types);
            let unrolled = types.unrolled(counter);
            let once = spelling(&mut types, counter, &objects);
            assert!(once.is_some());
            assert_eq!(once, spelling(&mut types, unrolled, &objects));
        }
    }

    #[test]
    fn a_spelling_unrolls_to_the_spellings_of_its_parts() {
        for objects in [vec![], vec![vec![1, 2]]] {
            let mut types = Types::new();
            let counter = counter(&mut types);
            let spelled = spelling(&mut types, counter, &objects).expect("a small type");
            let first = first_field(&mut types, spelled);
            let part = first_field(&mut types, counter);
            assert_eq!(Some(first), spelling(&mut types, part, &objects));
        }
    }

    #[test]
    fn an_object_gets_the_mu() {
        let mut types = Types::new();
        let receiver = types.bvar(0);
        let labels: Vec<Label> = (101..110).collect();
        let methods: Vec<(Label, Id)> = labels
            .iter()
            .map(|l| {
                let result = record(&mut types, &[(*l - 100, INT), (50, receiver)]);
                (*l, types.arrow(INT, result))
            })
            .collect();
        let body = record(&mut types, &methods);
        let object = types.mu(body);
        let spelled = spelling(&mut types, object, &[labels]).expect("a small type");
        assert!(matches!(types.node(spelled), Listed::Mu(_)));
        assert_eq!(spelling(&mut types, object, &[]), None);
    }
}
