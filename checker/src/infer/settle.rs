//! What inference has recorded and not decided, and when it decides it (ADR 0012, ADR 0040).
//!
//! A binding decides only what no later statement can add to. Flows and divisions that share a
//! variable form a set, and a set that touches a variable still in scope passes outward to the
//! enclosing function, whole. So the order of statements does not change what is decided.

use super::quotient::Quotient;
use super::tries::Try;
use super::{Flow, RESOLVE_DEPTHS, Scope, Solver};
use crate::hir::Symbol;
use crate::invariant::required;
use crate::partition::Partition;
use crate::ty::{Ty, TypeVar};
use goat_unify::env::track;
use goat_unify::unifier::Unifier;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Scalar joins (ADR 0040) and divisions waiting for more to be known.
#[derive(Default)]
pub(super) struct Unsolved {
    pub(super) flows: Vec<Flow>,
    /// Divisions not yet known to be of numbers or of records.
    pub(super) divisions: Vec<Quotient>,
    /// `?`s not yet known to take an option or a result.
    pub(super) tries: Vec<Try>,
}

/// How much had been recorded at some point.
#[derive(Clone, Copy, Default)]
pub(super) struct Mark {
    flows: usize,
    divisions: usize,
    tries: usize,
}

impl Unsolved {
    pub(super) fn mark(&self) -> Mark {
        Mark {
            flows: self.flows.len(),
            divisions: self.divisions.len(),
            tries: self.tries.len(),
        }
    }

    /// Take what was recorded after `mark`.
    pub(super) fn split_off(&mut self, mark: Mark) -> Unsolved {
        Unsolved {
            flows: self.flows.split_off(mark.flows),
            divisions: self.divisions.split_off(mark.divisions),
            tries: self.tries.split_off(mark.tries),
        }
    }

    pub(super) fn append(&mut self, mut other: Unsolved) {
        self.flows.append(&mut other.flows);
        self.divisions.append(&mut other.divisions);
        self.tries.append(&mut other.tries);
    }

    fn is_empty(&self) -> bool {
        self.flows.is_empty() && self.divisions.is_empty() && self.tries.is_empty()
    }
}

#[derive(Default)]
pub(super) struct Flows {
    pub(super) pending: Unsolved,
    /// What each recursive-group member inferred but not generalized recorded, solved with the
    /// group.
    pub(super) members: HashMap<Symbol, Unsolved>,
    /// The variables of what the last binding passed outward, which no binding may generalize.
    pub(super) withheld: BTreeSet<TypeVar>,
}

fn free_vars<'t>(u: &Unifier, tys: impl IntoIterator<Item = &'t Ty>) -> BTreeSet<TypeVar> {
    let mut vars = BTreeSet::new();
    for ty in tys {
        u.resolve(ty).free_vars(&mut vars);
    }
    vars
}

impl Solver {
    /// Decide what `inherited` and everything recorded since `from` hold, except what `scope`
    /// can still add to, which goes back on `flows`. Without a scope, at the end of the program,
    /// decide all of it.
    pub(super) fn settle(
        &mut self,
        flows: &mut Flows,
        from: Mark,
        inherited: Unsolved,
        mut scope: Option<&mut Scope>,
    ) {
        let mut unsolved = inherited;
        loop {
            unsolved.append(flows.pending.split_off(from));
            if unsolved.is_empty() {
                break;
            }
            self.unify_flows_without_numbers(&mut unsolved.flows);
            if self.decide_tries(&mut unsolved.tries) {
                continue;
            }
            if self.divide_known_numbers(flows, &mut unsolved.divisions) {
                continue;
            }
            let held = match scope.as_deref_mut() {
                Some(scope) => self.held_vars(scope, &unsolved),
                None => BTreeSet::new(),
            };
            let (waiting, due): (Vec<Quotient>, Vec<Quotient>) =
                std::mem::take(&mut unsolved.divisions)
                    .into_iter()
                    .partition(|q| !free_vars(&self.u, q.types()).is_disjoint(&held));
            unsolved.divisions = waiting;
            if !due.is_empty() {
                for quotient in due {
                    self.join_quotient(flows, quotient);
                }
                continue;
            }
            let (kept, now): (Vec<Flow>, Vec<Flow>) = std::mem::take(&mut unsolved.flows)
                .into_iter()
                .partition(|f| !free_vars(&self.u, f.types()).is_disjoint(&held));
            unsolved.flows = kept;
            if now.is_empty() {
                let (kept, due): (Vec<Try>, Vec<Try>) = std::mem::take(&mut unsolved.tries)
                    .into_iter()
                    .partition(|t| !free_vars(&self.u, t.types()).is_disjoint(&held));
                unsolved.tries = kept;
                for t in &due {
                    self.refuse_try(t);
                }
                break;
            }
            self.solve_flows(now);
        }
        let mut withheld = free_vars(&self.u, unsolved.flows.iter().flat_map(Flow::types));
        let divided = unsolved.divisions.iter().flat_map(Quotient::types);
        withheld.extend(free_vars(&self.u, divided));
        let tried = unsolved.tries.iter().flat_map(Try::types);
        withheld.extend(free_vars(&self.u, tried));
        flows.withheld = withheld;
        flows.pending.append(unsolved);
    }

    /// The variables of every set of flows, divisions and `?`s that a later statement can add
    /// to: one with a variable `scope` mentions, or one in the record a receiver stands for.
    fn held_vars(&mut self, scope: &mut Scope, unsolved: &Unsolved) -> BTreeSet<TypeVar> {
        scope.sync(&mut self.u);
        let selves = required(
            track::receiver_vars(&self.u.store, &RESOLVE_DEPTHS),
            "a type is bound more than a million levels deep, or a presence is not a presence",
        );
        let mut at: BTreeMap<TypeVar, usize> = BTreeMap::new();
        let mut sets = Partition::new(0);
        let mut link = |tys: &[&Ty]| {
            self.u.stats.step();
            let mut first = None;
            for var in free_vars(&self.u, tys.iter().copied()) {
                let item = *at.entry(var).or_insert_with(|| sets.push());
                sets.join(item, *first.get_or_insert(item));
            }
        };
        for flow in &unsolved.flows {
            link(&flow.types());
        }
        for quotient in &unsolved.divisions {
            link(&quotient.types());
        }
        for t in &unsolved.tries {
            link(&t.types());
        }
        let held: BTreeSet<usize> = at
            .iter()
            .filter(|(var, _)| scope.mentions(&self.u, **var) || selves.contains(var))
            .map(|(_, item)| sets.find(*item))
            .collect();
        at.into_iter()
            .filter(|(_, item)| held.contains(&sets.find(*item)))
            .map(|(var, _)| var)
            .collect()
    }
}
