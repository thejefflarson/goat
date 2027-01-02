use super::{Graph, Node, Shape, canonical_of};
use goat_checker::ty::Ty;
use std::collections::{BTreeMap, HashMap};

/// A ground type in [`Types`]: two types have one id exactly when they are equal as recursive
/// types.
pub(crate) type TypeId = usize;

/// Every type interned so far, as one graph in which no two nodes denote the same tree.
#[derive(Default)]
pub(crate) struct Types {
    nodes: Vec<Node>,
    by_node: HashMap<Node, TypeId>,
    /// Each strongly connected component with a cycle, as read from each of its [`starts`],
    /// with the id of the node it was read from.
    cycles: HashMap<Vec<(Shape, Vec<Edge>)>, TypeId>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Edge {
    /// To the node of the component read in this place.
    Inside(usize),
    Outside(TypeId),
}

impl Types {
    pub(crate) fn intern(&mut self, ty: &Ty) -> TypeId {
        let mut graph = Graph::default();
        let (root, _) = graph.read(ty);
        let (nodes, root) = graph.minimized(root);
        let mut ids = vec![None; nodes.len()];
        for component in components(&nodes) {
            let first = component[0];
            if component.len() == 1 && !nodes[first].1.contains(&first) {
                ids[first] = Some(self.node(&nodes[first], &ids));
            } else {
                self.cycle(&nodes, &component, &mut ids);
            }
        }
        ids[root].expect("every node is in a component")
    }

    fn node(&mut self, (shape, kids): &Node, ids: &[Option<TypeId>]) -> TypeId {
        let kids = kids.iter().map(|&k| ids[k].expect("interned first"));
        let node = (shape.clone(), kids.collect());
        let next = self.nodes.len();
        *self.by_node.entry(node).or_insert_with_key(|node| {
            self.nodes.push(node.clone());
            next
        })
    }

    /// Ids for a component whose nodes reach each other. The graph it comes from is minimal and
    /// holds everything it reaches, so either all of it is here already or none of it is.
    fn cycle(&mut self, nodes: &[Node], component: &[usize], ids: &mut [Option<TypeId>]) {
        let written = |from: usize| written_from(nodes, component, ids, from);
        let starts = starts(nodes, component, ids);
        if let Some(&id) = self.cycles.get(&written(starts[0])) {
            let mut pairs = vec![(starts[0], id)];
            while let Some((local, id)) = pairs.pop() {
                if ids[local].is_none() {
                    ids[local] = Some(id);
                    let known = &self.nodes[id].1;
                    pairs.extend(nodes[local].1.iter().copied().zip(known.iter().copied()));
                }
            }
            return;
        }
        let keys: Vec<_> = starts.iter().map(|&node| (node, written(node))).collect();
        for (at, &node) in component.iter().enumerate() {
            ids[node] = Some(self.nodes.len() + at);
        }
        for &node in component {
            let (shape, kids) = &nodes[node];
            let kids = kids.iter().map(|&k| ids[k].expect("interned first"));
            let node: Node = (shape.clone(), kids.collect());
            self.by_node.insert(node.clone(), self.nodes.len());
            self.nodes.push(node);
        }
        for (node, key) in keys {
            self.cycles.insert(key, ids[node].expect("just given one"));
        }
    }

    pub(crate) fn shape(&self, id: TypeId) -> &Shape {
        &self.nodes[id].0
    }

    pub(crate) fn kids(&self, id: TypeId) -> &[TypeId] {
        &self.nodes[id].1
    }

    /// The canonical form of the type `id` (see [`super::canonical`]).
    pub(crate) fn ty(&self, id: TypeId) -> Ty {
        canonical_of(&self.nodes, id)
    }
}

/// The nodes of a component to read it from: those that look alike on their own, choosing the
/// look the fewest have. Equal components choose the same ones, so reading one of them finds a
/// component filed under all of them, without filing it once per node.
fn starts(nodes: &[Node], component: &[usize], ids: &[Option<TypeId>]) -> Vec<usize> {
    let mut alike: BTreeMap<(&Shape, Vec<Edge>), Vec<usize>> = BTreeMap::new();
    for &node in component {
        let (shape, kids) = &nodes[node];
        let edges = kids
            .iter()
            .map(|&kid| ids[kid].map_or(Edge::Inside(0), Edge::Outside));
        alike
            .entry((shape, edges.collect()))
            .or_default()
            .push(node);
    }
    alike
        .into_values()
        .min_by_key(Vec::len)
        .expect("a component has a node")
}

/// The component as a walk from `from` meets it, naming its own nodes by when they are met.
fn written_from(
    nodes: &[Node],
    component: &[usize],
    ids: &[Option<TypeId>],
    from: usize,
) -> Vec<(Shape, Vec<Edge>)> {
    #[cfg(test)]
    super::count_work(component.len());
    let mut met = HashMap::from([(from, 0)]);
    let mut order = vec![from];
    let mut written = Vec::with_capacity(component.len());
    while let Some(&node) = order.get(written.len()) {
        let (shape, kids) = &nodes[node];
        let edges = kids.iter().map(|&kid| match ids[kid] {
            Some(id) => Edge::Outside(id),
            None => Edge::Inside(*met.entry(kid).or_insert_with(|| {
                order.push(kid);
                order.len() - 1
            })),
        });
        written.push((shape.clone(), edges.collect()));
    }
    written
}

/// The strongly connected components, each after every component it has an edge into (Tarjan).
fn components(nodes: &[Node]) -> Vec<Vec<usize>> {
    struct Walk<'a> {
        nodes: &'a [Node],
        met: Vec<Option<usize>>,
        next: usize,
        open: Vec<usize>,
        is_open: Vec<bool>,
        done: Vec<Vec<usize>>,
    }

    impl Walk<'_> {
        /// The earliest-met open node that `node` reaches.
        fn visit(&mut self, node: usize) -> usize {
            let at = self.next;
            self.next += 1;
            self.met[node] = Some(at);
            let depth = self.open.len();
            self.open.push(node);
            self.is_open[node] = true;
            let mut low = at;
            for &kid in &self.nodes[node].1 {
                match self.met[kid] {
                    None => low = low.min(self.visit(kid)),
                    Some(met) if self.is_open[kid] => low = low.min(met),
                    Some(_) => {}
                }
            }
            if low == at {
                let component = self.open.split_off(depth);
                for &member in &component {
                    self.is_open[member] = false;
                }
                self.done.push(component);
            }
            low
        }
    }

    let mut walk = Walk {
        nodes,
        met: vec![None; nodes.len()],
        next: 0,
        open: Vec::new(),
        is_open: vec![false; nodes.len()],
        done: Vec::new(),
    };
    for node in 0..nodes.len() {
        if walk.met[node].is_none() {
            walk.visit(node);
        }
    }
    walk.done
}

#[cfg(test)]
mod tests {
    use super::super::{canonical, row_from};
    use super::*;
    use std::sync::Arc;

    fn record(fields: Vec<(&str, Ty)>) -> Ty {
        Ty::Record(row_from(
            fields
                .into_iter()
                .map(|(l, t)| (l.to_string(), t))
                .collect(),
        ))
    }

    fn variant(tags: Vec<(&str, Ty)>) -> Ty {
        let tags = tags.into_iter().map(|(l, t)| (l.to_string(), t));
        Ty::Variant(row_from(tags.collect()))
    }

    /// `μb. [Empty, Link: {0: head, 1: b}]`
    fn list(binder: u32, head: Ty) -> Ty {
        let link = record(vec![("0", head), ("1", Ty::Var(binder))]);
        let body = variant(vec![("Empty", Ty::Unit), ("Link", link)]);
        Ty::Rec(binder, Arc::new(body))
    }

    #[test]
    fn equal_types_get_one_id_however_they_are_written() {
        let mut types = Types::default();
        let folded = types.intern(&list(1, Ty::Int));
        assert_eq!(types.intern(&list(2, Ty::Int)), folded);
        assert_eq!(types.intern(&list(1, Ty::Int).unfold().unfold()), folded);
        assert_ne!(types.intern(&list(1, Ty::Bool)), folded);
        assert_eq!(types.ty(folded), canonical(&list(1, Ty::Int)));
    }

    #[test]
    fn every_node_of_a_known_cycle_is_found_again() {
        let mut types = Types::default();
        let folded = types.intern(&list(1, Ty::Int));
        let link = types.kids(folded)[1];
        let before = types.nodes.len();
        let unfolded = list(3, Ty::Int).unfold();
        let Ty::Variant(row) = &unfolded else {
            panic!("a list unfolds to a variant")
        };
        let (_, payload) = super::super::ground_fields(row).nth(1).expect("Link");
        assert_eq!(types.intern(payload), link);
        assert_eq!(types.nodes.len(), before);
    }

    #[test]
    fn a_cycle_is_filed_once_when_one_of_its_nodes_looks_like_no_other() {
        let mut types = Types::default();
        let ring = |binder: u32| {
            let inner = (0..50).fold(Ty::Var(binder), |rest, i| {
                record(vec![("next", rest), ("at", marked(i))])
            });
            Ty::Rec(binder, Arc::new(variant(vec![("Ring", inner)])))
        };
        let id = types.intern(&ring(1));
        assert_eq!(types.cycles.len(), 1);
        assert_eq!(types.intern(&ring(2)), id);
    }

    /// A record unlike that of any other `i`.
    fn marked(i: usize) -> Ty {
        record(vec![(&format!("f{i}"), Ty::Int)])
    }

    #[test]
    fn a_type_holding_a_known_cycle_shares_it() {
        let mut types = Types::default();
        let inner = types.intern(&list(1, Ty::Int));
        let outer = types.intern(&list(2, list(3, Ty::Int)));
        assert_ne!(outer, inner);
        let link = types.kids(outer)[1];
        assert_eq!(types.kids(link), [inner, outer]);
        assert_eq!(types.ty(outer), canonical(&list(2, list(3, Ty::Int))));
    }
}
