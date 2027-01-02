//! Canonical forms of ground types, for use as mono keys.
//!
//! Mono keys specializations and variant layouts on types, but `Ty`'s derived
//! `Eq` and `Hash` are structural. Two recursive types that denote the same
//! infinite tree can differ in binder ids, in how often they are unrolled, or
//! in a redundant nested `μ`. [`canonical`] maps all of them to one
//! representative: the minimal automaton of the type's tree, written back as a
//! `μ`-term with binders numbered by nesting depth. Two ground types are
//! equal as recursive types exactly when their canonical forms are `==`.
//!
//! Termination: the graph is read off the term, a binder's occurrence being an
//! edge back to the node the binder stands for, so it is finite, and partition
//! refinement and the cycle-cutting emit walk it finitely.
//!
//! [`Types`] keeps one such graph for many types, so that a part of a type can be
//! compared and looked up by its node without being written out again.

mod intern;
mod partition;

pub(crate) use intern::{TypeId, Types};

use goat_checker::ty::{PLAIN, Row, Ty, TypeVar};
use std::collections::HashMap;
use std::hash::{DefaultHasher, Hasher};
use std::sync::Arc;

/// Canonical binders count up from here. A ground type has no free variables,
/// so these ids cannot collide with a variable.
const BINDER_BASE: TypeVar = 1 << 30;

/// The `(label, type)` pairs of a closed row, in order.
pub fn ground_fields(row: &Row) -> impl Iterator<Item = (&String, &Ty)> {
    let mut next = Some(row);
    std::iter::from_fn(move || match next? {
        Row::Extend {
            label, field, rest, ..
        } => {
            next = Some(rest);
            Some((label, &**field))
        }
        Row::Empty | Row::Var(_) | Row::Maybe { .. } => None,
    })
}

pub(crate) fn row_from(fields: Vec<(String, Ty)>) -> Row {
    fields
        .into_iter()
        .rev()
        .fold(Row::Empty, |rest, (label, field)| Row::Extend {
            at: Default::default(),
            label,
            field: Arc::new(field),
            method: Arc::new(PLAIN),
            rest: Arc::new(rest),
        })
}

/// Whether `binder` is reachable in `ty` without crossing a variant.
fn loops_without_variant(binder: TypeVar, ty: &Ty) -> bool {
    match ty {
        Ty::Var(v) => *v == binder,
        Ty::Func(args, ret) => {
            args.iter().any(|a| loops_without_variant(binder, a))
                || loops_without_variant(binder, ret)
        }
        Ty::Record(row) => ground_fields(row).any(|(_, t)| loops_without_variant(binder, t)),
        Ty::Rec(_, body) => loops_without_variant(binder, body),
        _ => false,
    }
}

/// Whether `ty` holds a `μ` over a function or record, a cycle no variant cuts.
pub fn has_structural_rec(ty: &Ty) -> bool {
    match ty {
        Ty::Rec(binder, body) => loops_without_variant(*binder, body) || has_structural_rec(body),
        Ty::Func(args, ret) => args.iter().any(has_structural_rec) || has_structural_rec(ret),
        Ty::Record(row) | Ty::Variant(row) => {
            ground_fields(row).any(|(_, t)| has_structural_rec(t))
        }
        _ => false,
    }
}

fn has_rec(ty: &Ty) -> bool {
    match ty {
        Ty::Rec(..) => true,
        Ty::Func(args, ret) => args.iter().any(has_rec) || has_rec(ret),
        Ty::Record(row) | Ty::Variant(row) => ground_fields(row).any(|(_, t)| has_rec(t)),
        Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => false,
    }
}

/// `ty` with every `μ` binder renamed to `BINDER_BASE` plus its nesting depth,
/// so α-equivalent types become equal.
fn rename_binders(ty: &Ty, scope: &mut Vec<(TypeVar, TypeVar)>) -> Ty {
    match ty {
        Ty::Var(v) => scope
            .iter()
            .rev()
            .find(|(old, _)| old == v)
            .map_or_else(|| ty.clone(), |(_, new)| Ty::Var(*new)),
        Ty::Rec(binder, body) => {
            let renamed = BINDER_BASE + scope.len() as TypeVar;
            scope.push((*binder, renamed));
            let body = rename_binders(body, scope);
            scope.pop();
            Ty::Rec(renamed, Arc::new(body))
        }
        Ty::Func(args, ret) => Ty::Func(
            args.iter().map(|a| rename_binders(a, scope)).collect(),
            Arc::new(rename_binders(ret, scope)),
        ),
        Ty::Record(row) => Ty::Record(rename_row(row, scope)),
        Ty::Variant(row) => Ty::Variant(rename_row(row, scope)),
        Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => ty.clone(),
    }
}

fn rename_row(row: &Row, scope: &mut Vec<(TypeVar, TypeVar)>) -> Row {
    match row {
        Row::Extend {
            label, field, rest, ..
        } => Row::Extend {
            at: Default::default(),
            label: label.clone(),
            field: Arc::new(rename_binders(field, scope)),
            method: Arc::new(PLAIN),
            rest: Arc::new(rename_row(rest, scope)),
        },
        other => other.clone(),
    }
}

#[cfg(test)]
thread_local! {
    static WORK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts the steps taken over types on this thread, for tests that bound how they grow.
#[cfg(test)]
pub(crate) fn count_work(steps: usize) {
    WORK.set(WORK.get() + steps);
}

#[cfg(test)]
pub(crate) fn work() -> usize {
    WORK.get()
}

/// A node of a type's graph: what it is, and the nodes of its children.
type Node = (Shape, Vec<usize>);

/// What a node of the type's tree is, apart from its children.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Shape {
    Int,
    Float,
    Str,
    Bool,
    Unit,
    Foreign(String),
    Func(usize),
    Record(Vec<String>),
    Variant(Vec<String>),
}

fn build(shape: &Shape, kids: Vec<Ty>) -> Ty {
    match shape {
        Shape::Int => Ty::Int,
        Shape::Float => Ty::Float,
        Shape::Str => Ty::Str,
        Shape::Bool => Ty::Bool,
        Shape::Unit => Ty::Unit,
        Shape::Foreign(name) => Ty::Foreign(name.clone()),
        Shape::Func(n) => {
            let mut args = kids;
            let ret = args.split_off(*n);
            Ty::Func(args, Arc::new(ret.into_iter().next().unwrap_or(Ty::Unit)))
        }
        Shape::Record(labels) => Ty::Record(row_from(labels.iter().cloned().zip(kids).collect())),
        Shape::Variant(labels) => Ty::Variant(row_from(labels.iter().cloned().zip(kids).collect())),
    }
}

/// The type's tree as a finite graph: children are node indices, so a recursive type is a graph
/// with a cycle. Reading a type walks it once, and each closed `μ` in it once however often it
/// occurs, so a receiver written out at every method of its record is read once.
#[derive(Default)]
struct Graph<'a> {
    nodes: Vec<(Shape, Vec<usize>)>,
    /// The node of each shape and children that no `μ` binds.
    shared: HashMap<(Shape, Vec<usize>), usize>,
    /// The node of each `μ` with no free binder, filed under a hash of its top levels: hashing the
    /// whole of a receiver at each method would cost the square of the record.
    closed: HashMap<u64, Vec<(&'a Ty, usize)>>,
    /// The binders around the type being read, each with the node it stands for.
    scope: Vec<(TypeVar, usize)>,
    #[cfg(test)]
    visits: usize,
}

/// How many levels of a type its hash reads.
const HASHED_LEVELS: usize = 8;

fn top_hash(ty: &Ty) -> u64 {
    let mut hasher = DefaultHasher::new();
    ty.fingerprint(&mut hasher, HASHED_LEVELS);
    hasher.finish()
}

/// [`Graph::read`]'s `outer` for a type that mentions no binder.
const CLOSED: usize = usize::MAX;

impl<'a> Graph<'a> {
    /// The node of `ty`, and the outermost place in `scope` it mentions.
    fn read(&mut self, ty: &'a Ty) -> (usize, usize) {
        #[cfg(test)]
        {
            self.visits += 1;
            count_work(1);
        }
        match ty {
            Ty::Var(v) => match self.scope.iter().rposition(|(binder, _)| binder == v) {
                Some(at) => (self.scope[at].1, at),
                None => (self.share(Shape::Unit, Vec::new()), CLOSED),
            },
            Ty::Rec(..) => self.read_rec(ty),
            _ => {
                let (shape, kids, outer) = self.read_head(ty);
                (self.share(shape, kids), outer)
            }
        }
    }

    /// [`Self::read`] for a `μ`: every binder stacked at its head stands for the node of the
    /// type under them.
    fn read_rec(&mut self, ty: &'a Ty) -> (usize, usize) {
        let key = top_hash(ty);
        let known = self.closed.get(&key).into_iter().flatten();
        if let Some(&(_, node)) = known.clone().find(|(known, _)| *known == ty) {
            return (node, CLOSED);
        }
        let depth = self.scope.len();
        let node = self.nodes.len();
        let mut body = ty;
        while let Ty::Rec(binder, inner) = body {
            self.scope.push((*binder, node));
            body = inner;
        }
        if let Ty::Var(v) = body {
            // A `μ` over one of its own binders carries no structure; over an outer one, it is
            // that binder's type.
            let at = self.scope.iter().rposition(|(binder, _)| binder == v);
            self.scope.truncate(depth);
            return match at.filter(|&at| at < depth) {
                Some(at) => (self.scope[at].1, at),
                None => (self.share(Shape::Unit, Vec::new()), CLOSED),
            };
        }
        self.nodes.push((Shape::Unit, Vec::new()));
        let (shape, kids, outer) = self.read_head(body);
        self.nodes[node] = (shape, kids);
        self.scope.truncate(depth);
        if outer < depth {
            return (node, outer);
        }
        self.closed.entry(key).or_default().push((ty, node));
        (node, CLOSED)
    }

    /// The shape and child nodes of a type that is neither a variable nor a `μ`.
    fn read_head(&mut self, ty: &'a Ty) -> (Shape, Vec<usize>, usize) {
        let labelled = |row: &'a Row| {
            let mut fields: Vec<(&'a String, &'a Ty)> = ground_fields(row).collect();
            fields.sort_by(|a, b| a.0.cmp(b.0));
            fields
                .into_iter()
                .map(|(label, ty)| (label.clone(), ty))
                .unzip::<_, _, Vec<_>, Vec<_>>()
        };
        let (shape, parts) = match ty {
            Ty::Foreign(name) => (Shape::Foreign(name.clone()), Vec::new()),
            Ty::Int => (Shape::Int, Vec::new()),
            Ty::Float => (Shape::Float, Vec::new()),
            Ty::Str => (Shape::Str, Vec::new()),
            Ty::Bool => (Shape::Bool, Vec::new()),
            Ty::Func(args, ret) => (
                Shape::Func(args.len()),
                args.iter().chain(std::iter::once(&**ret)).collect(),
            ),
            Ty::Record(row) => {
                let (labels, kids) = labelled(row);
                (Shape::Record(labels), kids)
            }
            Ty::Variant(row) => {
                let (labels, kids) = labelled(row);
                (Shape::Variant(labels), kids)
            }
            Ty::Unit | Ty::Var(_) | Ty::Rec(..) => (Shape::Unit, Vec::new()),
        };
        let mut outer = CLOSED;
        let kids = parts
            .into_iter()
            .map(|part| {
                let (node, at) = self.read(part);
                outer = outer.min(at);
                node
            })
            .collect();
        (shape, kids, outer)
    }

    fn share(&mut self, shape: Shape, kids: Vec<usize>) -> usize {
        let next = self.nodes.len();
        *self.shared.entry((shape, kids)).or_insert_with_key(|key| {
            self.nodes.push(key.clone());
            next
        })
    }

    /// The graph with one node for each tree its nodes denote, and `root`'s node in it.
    fn minimized(&self, root: usize) -> (Vec<Node>, usize) {
        let mut shapes: HashMap<&Shape, usize> = HashMap::new();
        let mut labels = Vec::with_capacity(self.nodes.len());
        let mut kids = Vec::with_capacity(self.nodes.len());
        for (shape, children) in &self.nodes {
            let next = shapes.len();
            labels.push(*shapes.entry(shape).or_insert(next));
            kids.push(children.as_slice());
        }
        let classes = partition::coarsest(&labels, &kids);
        let count = classes.iter().max().map_or(0, |class| class + 1);
        let mut nodes = vec![(Shape::Unit, Vec::new()); count];
        for (node, &class) in classes.iter().enumerate() {
            let (shape, kids) = &self.nodes[node];
            nodes[class] = (shape.clone(), kids.iter().map(|&k| classes[k]).collect());
        }
        (nodes, classes[root])
    }
}

/// Write node `node` of a graph without two equal nodes back as a type. A node met again on the
/// current path is a back edge, written as a variable bound by a `μ` around the node it names.
fn emit(nodes: &[Node], node: usize, path: &mut Vec<(usize, bool)>) -> Ty {
    #[cfg(test)]
    count_work(1);
    if let Some(depth) = path.iter().position(|(met, _)| *met == node) {
        path[depth].1 = true;
        return Ty::Var(BINDER_BASE + depth as TypeVar);
    }
    let (shape, kids) = &nodes[node];
    path.push((node, false));
    let kids = kids.iter().map(|&k| emit(nodes, k, path)).collect();
    let ty = build(shape, kids);
    let (_, looped) = path.pop().expect("pushed above");
    if looped {
        Ty::Rec(BINDER_BASE + path.len() as TypeVar, Arc::new(ty))
    } else {
        ty
    }
}

/// The canonical form of the type at `node` of a graph without two equal nodes.
fn canonical_of(nodes: &[Node], node: usize) -> Ty {
    rename_binders(&emit(nodes, node, &mut Vec::new()), &mut Vec::new())
}

/// The canonical representative of the ground type `ty`.
pub fn canonical(ty: &Ty) -> Ty {
    if !has_rec(ty) {
        return ty.clone();
    }
    let mut graph = Graph::default();
    let (root, _) = graph.read(ty);
    let (nodes, root) = graph.minimized(root);
    canonical_of(&nodes, root)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn variant(tags: Vec<(&str, Ty)>) -> Ty {
        Ty::Variant(row_from(
            tags.into_iter().map(|(l, t)| (l.to_string(), t)).collect(),
        ))
    }

    fn link(head: Ty, rest: Ty) -> Ty {
        Ty::Record(row_from(vec![("0".into(), head), ("1".into(), rest)]))
    }

    /// `μb. [Empty, Link: {0: head, 1: b}]`
    fn list(binder: TypeVar, head: Ty) -> Ty {
        let body = variant(vec![
            ("Empty", Ty::Unit),
            ("Link", link(head, Ty::Var(binder))),
        ]);
        Ty::Rec(binder, Arc::new(body))
    }

    #[test]
    fn types_without_recursion_are_left_alone() {
        let plain = Ty::func(vec![variant(vec![("A", Ty::Int)])], Ty::Bool);
        assert_eq!(canonical(&plain), plain);
    }

    #[test]
    fn alpha_equivalent_types_get_one_form() {
        assert_ne!(list(7, Ty::Int), list(8, Ty::Int));
        assert_eq!(canonical(&list(7, Ty::Int)), canonical(&list(8, Ty::Int)));
    }

    #[test]
    fn a_type_and_its_unfolding_get_one_form() {
        let folded = list(3, Ty::Int);
        assert_eq!(canonical(&folded.unfold()), canonical(&folded));
        assert_eq!(canonical(&folded.unfold().unfold()), canonical(&folded));
    }

    #[test]
    fn a_two_period_unrolling_is_the_same_type_as_the_one_period_form() {
        let one = list(1, Ty::Int);
        let inner = variant(vec![
            ("Empty", Ty::Unit),
            ("Link", link(Ty::Int, Ty::Var(2))),
        ]);
        let two = Ty::Rec(
            2,
            Arc::new(variant(vec![
                ("Empty", Ty::Unit),
                ("Link", link(Ty::Int, inner)),
            ])),
        );
        assert_ne!(one, two);
        assert_eq!(canonical(&one), canonical(&two));
    }

    #[test]
    fn different_element_types_stay_different() {
        assert_ne!(canonical(&list(1, Ty::Int)), canonical(&list(1, Ty::Bool)));
    }

    #[test]
    fn nested_binders_are_numbered_by_depth() {
        let inner = list(5, Ty::Int);
        let outer = Ty::Rec(
            9,
            Arc::new(variant(vec![
                ("Nil", Ty::Unit),
                ("Cons", link(inner, Ty::Var(9))),
            ])),
        );
        let again = Ty::Rec(
            4,
            Arc::new(variant(vec![
                ("Nil", Ty::Unit),
                ("Cons", link(list(6, Ty::Int), Ty::Var(4))),
            ])),
        );
        assert_eq!(canonical(&outer), canonical(&again));
    }

    #[test]
    fn canonicalizing_is_idempotent() {
        let once = canonical(&list(11, Ty::Int));
        assert_eq!(canonical(&once), once);
    }

    #[test]
    fn a_vacuous_binder_is_dropped() {
        let vacuous = Ty::Rec(1, Arc::new(variant(vec![("A", Ty::Int)])));
        assert_eq!(canonical(&vacuous), variant(vec![("A", Ty::Int)]));
    }

    /// `μs. {x: Number, m0: s -> s, …}` written beside its methods, `{x, m0: μ -> μ, …}`: the
    /// type of a record literal whose methods return `self`.
    fn literal_of_methods(methods: usize) -> (Ty, Ty) {
        let record = |method: &Ty| {
            let mut fields = vec![("x".to_string(), Ty::Int)];
            fields.extend((0..methods).map(|i| (format!("m{i:03}"), method.clone())));
            Ty::Record(row_from(fields))
        };
        let returns_self = |of: &Ty| Ty::func(vec![of.clone()], of.clone());
        let receiver = Ty::Rec(1, Arc::new(record(&returns_self(&Ty::Var(1)))));
        (record(&returns_self(&receiver)), receiver)
    }

    #[test]
    fn a_receiver_written_at_every_method_is_read_once() {
        for methods in [50, 100] {
            let (literal, receiver) = literal_of_methods(methods);
            let mut graph = Graph::default();
            graph.read(&literal);
            assert_eq!(graph.visits, 6 * methods + 3, "{methods} methods");
            assert_eq!(graph.nodes.len(), 4, "{methods} methods");
            assert_eq!(canonical(&literal), canonical(&receiver));
        }
    }

    #[test]
    fn a_binder_stacked_on_another_or_aliasing_one_reads_as_the_type_under_it() {
        let tagged = |of: TypeVar| variant(vec![("Nil", Ty::Unit), ("Next", Ty::Var(of))]);
        let plain = Ty::Rec(1, Arc::new(tagged(1)));
        let stacked = Ty::Rec(1, Arc::new(Ty::Rec(2, Arc::new(tagged(2)))));
        let aliased = Ty::Rec(
            1,
            Arc::new(variant(vec![
                ("Nil", Ty::Unit),
                ("Next", Ty::Rec(2, Arc::new(Ty::Var(1)))),
            ])),
        );
        for ty in [&stacked, &aliased] {
            assert_eq!(canonical(ty), canonical(&plain));
        }
        let vacuous = variant(vec![("A", Ty::Rec(3, Arc::new(Ty::Var(3))))]);
        assert_eq!(canonical(&vacuous), variant(vec![("A", Ty::Unit)]));
        assert_eq!(canonical(&Ty::Rec(3, Arc::new(Ty::Var(3)))), Ty::Unit);
    }
}
