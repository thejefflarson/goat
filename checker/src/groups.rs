//! Which function bindings of a block are generalized together, and the order a
//! block's bindings are inferred in (ADR 0003).
//!
//! Every use of a binding is a `Var` naming its symbol, so both are known before
//! inference starts.

use crate::hir::walk::for_each_node;
use crate::hir::{Expr, ExprKind, Symbol};
use crate::invariant::required;
use std::collections::{BTreeSet, HashMap, VecDeque};

/// The strongly connected components of the graph in which `edges[n]` holds the
/// nodes `n` mentions: each component in ascending order, and each after every
/// component it mentions. Tarjan's algorithm, without recursion.
pub(crate) fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNSEEN: usize = usize::MAX;
    let mut index = vec![UNSEEN; edges.len()];
    let mut low = vec![0; edges.len()];
    let mut open = vec![false; edges.len()];
    let mut stack = Vec::new();
    let mut found = Vec::new();
    let mut next = 0;
    let mut path: Vec<(usize, usize)> = Vec::new();
    for start in 0..edges.len() {
        if index[start] != UNSEEN {
            continue;
        }
        path.push((start, 0));
        while let Some(&(node, edge)) = path.last() {
            if edge == 0 && index[node] == UNSEEN {
                index[node] = next;
                low[node] = next;
                next += 1;
                stack.push(node);
                open[node] = true;
            }
            if let Some(&used) = edges[node].get(edge) {
                required(path.last_mut(), "the node just read").1 += 1;
                if index[used] == UNSEEN {
                    path.push((used, 0));
                } else if open[used] {
                    low[node] = low[node].min(index[used]);
                }
                continue;
            }
            path.pop();
            if let Some(&(parent, _)) = path.last() {
                low[parent] = low[parent].min(low[node]);
            }
            if low[node] == index[node] {
                let mut component = Vec::new();
                loop {
                    let member = required(stack.pop(), "the component's root is below it");
                    open[member] = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                component.sort_unstable();
                found.push(component);
            }
        }
    }
    found
}

/// How to infer one block: every binding once, by its position in the block.
pub(crate) struct Plan {
    pub order: Vec<usize>,
    /// The function bindings generalized together: those that use each other.
    pub groups: Vec<Vec<usize>>,
    /// Each function binding's group; `None` for a value.
    pub group_of: Vec<Option<usize>>,
}

/// Source order, with two exceptions. A function that uses a function of
/// another group waits until that group is generalized, so no use ties down a
/// type that is about to be generalized. A value first pulls up the functions it
/// uses, with what those read; a pull that would need the value itself is a real
/// cycle, left in source order for the binding-order check to report.
pub(crate) fn plan(bindings: &[(Symbol, &Expr)]) -> Plan {
    let index: HashMap<Symbol, usize> = bindings
        .iter()
        .enumerate()
        .map(|(at, (symbol, _))| (*symbol, at))
        .collect();
    let uses: Vec<Vec<usize>> = bindings
        .iter()
        .map(|(_, value)| {
            let mut found = BTreeSet::new();
            for_each_node(value, &mut |e| {
                if let ExprKind::Var { symbol, .. } = &e.kind
                    && let Some(&at) = index.get(symbol)
                {
                    found.insert(at);
                }
            });
            found.into_iter().collect()
        })
        .collect();
    let is_function: Vec<bool> = bindings
        .iter()
        .map(|(_, value)| matches!(value.kind, ExprKind::Func { .. }))
        .collect();
    let calls: Vec<Vec<usize>> = uses
        .iter()
        .enumerate()
        .map(|(at, used)| {
            let functions = used.iter().filter(|&&u| is_function[at] && is_function[u]);
            functions.copied().collect()
        })
        .collect();
    let groups: Vec<Vec<usize>> = components(&calls)
        .into_iter()
        .filter(|group| is_function[group[0]])
        .collect();
    let mut group_of = vec![None; bindings.len()];
    for (g, group) in groups.iter().enumerate() {
        for &member in group {
            group_of[member] = Some(g);
        }
    }

    let mut waiting = vec![0; bindings.len()];
    let mut users = vec![Vec::new(); groups.len()];
    for at in 0..bindings.len() {
        let needed: BTreeSet<usize> = calls[at]
            .iter()
            .filter_map(|&used| group_of[used])
            .filter(|&g| Some(g) != group_of[at])
            .collect();
        waiting[at] = needed.len();
        for g in needed {
            users[g].push(at);
        }
    }

    let mut schedule = Schedule {
        uses: &uses,
        groups: &groups,
        group_of: &group_of,
        users,
        waiting,
        left: groups.iter().map(Vec::len).collect(),
        done: vec![false; bindings.len()],
        order: Vec::with_capacity(bindings.len()),
    };
    for (at, &function) in is_function.iter().enumerate() {
        if function {
            if schedule.waiting[at] == 0 {
                schedule.emit(at, at);
            }
        } else if !schedule.done[at] {
            for needed in schedule.pulled_by(at).unwrap_or_default() {
                schedule.emit(needed, at);
            }
            schedule.emit(at, at);
        }
    }
    let order = schedule.order;
    debug_assert_eq!(order.len(), bindings.len());
    Plan {
        order,
        groups,
        group_of,
    }
}

/// What has to be inferred as one step of a pull.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Unit {
    Group(usize),
    Value(usize),
}

struct Schedule<'a> {
    uses: &'a [Vec<usize>],
    groups: &'a [Vec<usize>],
    group_of: &'a [Option<usize>],
    /// Per group: the functions outside it that use it.
    users: Vec<Vec<usize>>,
    /// Per function: the groups it uses, its own aside, not yet complete.
    waiting: Vec<usize>,
    /// Per group: the members not yet emitted.
    left: Vec<usize>,
    done: Vec<bool>,
    order: Vec<usize>,
}

impl Schedule<'_> {
    /// Append `at`, then each function it leaves with nothing to wait for
    /// among those whose position, up to `reached`, has passed.
    fn emit(&mut self, at: usize, reached: usize) {
        let mut ready = VecDeque::from([at]);
        while let Some(at) = ready.pop_front() {
            if std::mem::replace(&mut self.done[at], true) {
                continue;
            }
            self.order.push(at);
            let Some(g) = self.group_of[at] else {
                continue;
            };
            self.left[g] -= 1;
            if self.left[g] > 0 {
                continue;
            }
            for &user in &self.users[g] {
                self.waiting[user] -= 1;
                if self.waiting[user] == 0 && user <= reached {
                    ready.push_back(user);
                }
            }
        }
    }

    /// The unit still to be inferred before a use of binding `used`.
    fn unit(&self, used: usize) -> Option<Unit> {
        match self.group_of[used] {
            Some(g) => (self.left[g] > 0).then_some(Unit::Group(g)),
            None => (!self.done[used]).then_some(Unit::Value(used)),
        }
    }

    fn needs(&self, unit: Unit) -> Vec<Unit> {
        let members = match &unit {
            Unit::Group(g) => self.groups[*g].as_slice(),
            Unit::Value(at) => std::slice::from_ref(at),
        };
        members
            .iter()
            .filter(|&&member| !self.done[member])
            .flat_map(|&member| &self.uses[member])
            .filter_map(|&used| self.unit(used))
            .filter(|&needed| needed != unit)
            .collect()
    }

    /// The bindings to emit, in order, before the value at `at`; `None` when
    /// one of them needs itself or the value.
    fn pulled_by(&self, at: usize) -> Option<Vec<usize>> {
        let root = Unit::Value(at);
        let mut pulled = Vec::new();
        // `false` while a unit is on the path.
        let mut finished = HashMap::from([(root, false)]);
        let mut path = vec![(root, self.needs(root))];
        while let Some((unit, needed)) = path.last_mut() {
            let unit = *unit;
            match needed.pop() {
                Some(next) => match finished.get(&next) {
                    Some(true) => {}
                    Some(false) => return None,
                    None => {
                        finished.insert(next, false);
                        path.push((next, self.needs(next)));
                    }
                },
                None => {
                    path.pop();
                    finished.insert(unit, true);
                    match unit {
                        Unit::Group(g) => pulled.extend(&self.groups[g]),
                        Unit::Value(value) if value != at => pulled.push(value),
                        Unit::Value(_) => {}
                    }
                }
            }
        }
        Some(pulled)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_component_holds_only_what_reaches_back_and_follows_what_it_mentions() {
        let edges = vec![vec![1], vec![2], vec![1, 3], vec![3], vec![0, 4]];
        assert_eq!(
            components(&edges),
            vec![vec![3], vec![1, 2], vec![0], vec![4]]
        );
    }

    #[test]
    fn a_long_chain_costs_no_stack() {
        let edges: Vec<Vec<usize>> = (1..=200_000)
            .map(|n| if n < 200_000 { vec![n] } else { Vec::new() })
            .collect();
        assert_eq!(components(&edges).len(), edges.len());
    }
}
