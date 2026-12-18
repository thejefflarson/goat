//! The limits that keep one unification from running away, and the counters that spend them.
//!
//! Like [`crate::subst::table`], this sits outside `verus!` and follows the verified store's style:
//! plain structs, `Copy` values, no `Rc`, `RefCell` or `HashMap`.

use crate::subst::store::Store;
use crate::types::ty::{ABSENT, Row, Ty, TypeVar};
use crate::unifier::{Caches, IdMap, resolve};
use std::sync::Arc;

/// Most type terms (constructors, fields, variables) one expression's type may
/// hold. Composing generic functions with themselves doubles a type at every
/// level, and inference over a type that large is slower than quadratic, so a
/// crafted program would hang the checker; no hand-written type comes close.
/// A record literal's methods each hold the whole receiver type, so a literal
/// of n methods has a type of about n² terms, and the limit leaves room for
/// about thirty of them.
pub const MAX_TYPE_TERMS: usize = 8192;

/// How deep a type may nest, rows included: a row nests one level per field.
/// The checker recurses as deep as the type does, so this, not the number of
/// terms, keeps a type from overflowing the stack.
pub const MAX_TYPE_DEPTH: usize = 384;

/// Terms a type may have while unification unfolds it or binds a variable to
/// it. Unfolding copies the whole `μ` into its body, so mismatched recursive
/// types can double at every step.
pub const MAX_UNFOLDED_TERMS: usize = 4 * MAX_TYPE_TERMS;

/// The same for how deep the type nests.
pub const MAX_UNFOLDED_DEPTH: usize = 4 * MAX_TYPE_DEPTH;

/// Knots one top-level unify may tie. Each knot mints fresh binders, so the
/// assumed-equal set cannot bound a unify that keeps tying new ones; this does.
pub const MAX_KNOTS_PER_UNIFY: usize = 16;

/// Distinct pairs of recursive types one top-level unify may compare. Growing
/// an open row while unfolding can mint a new pair at every step.
pub const MAX_UNFOLDINGS_PER_UNIFY: usize = 256;

/// How large a type may be: terms to count, and levels to descend.
pub struct Budget {
    pub terms: usize,
    pub levels: usize,
}

impl Budget {
    pub fn for_type() -> Budget {
        Budget {
            terms: MAX_TYPE_TERMS,
            levels: MAX_TYPE_DEPTH,
        }
    }

    pub fn for_unfolding() -> Budget {
        Budget {
            terms: MAX_UNFOLDED_TERMS,
            levels: MAX_UNFOLDED_DEPTH,
        }
    }
}

/// The knots the current top-level unify has tied.
#[derive(Clone, Copy, Default)]
pub struct Knots {
    tied: usize,
}

impl Knots {
    /// Count one more knot, or `None` once [`MAX_KNOTS_PER_UNIFY`] are spent.
    pub fn spend(&mut self) -> Option<()> {
        self.tied += 1;
        (self.tied <= MAX_KNOTS_PER_UNIFY).then_some(())
    }

    pub fn reset(&mut self) {
        self.tied = 0;
    }
}

/// The pairs of values a unify is already unifying or has unified, within one top-level unify.
/// The caller hashes a pair (the hash only spreads pairs out; a pair is found again by
/// equality). Entries stay sorted by hash, so a lookup is a binary search, and the count is
/// bounded by [`MAX_UNFOLDINGS_PER_UNIFY`] plus one, so an insert is a short shift.
pub struct Assumed<T> {
    pairs: Vec<(u64, T, T)>,
}

impl<T> Default for Assumed<T> {
    fn default() -> Self {
        Assumed { pairs: Vec::new() }
    }
}

impl<T: Clone + PartialEq> Assumed<T> {
    pub fn len(&self) -> usize {
        self.pairs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.pairs.is_empty()
    }

    /// Record the pair, and whether it was new.
    pub fn insert(&mut self, hash: u64, a: &T, b: &T) -> bool {
        let first = self.pairs.partition_point(|(at, _, _)| *at < hash);
        let mut at = first;
        while at < self.pairs.len() && self.pairs[at].0 == hash {
            if self.pairs[at].1 == *a && self.pairs[at].2 == *b {
                return false;
            }
            at += 1;
        }
        self.pairs.insert(at, (hash, a.clone(), b.clone()));
        true
    }

    pub fn clear(&mut self) {
        self.pairs.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn knots_run_out_after_the_limit() {
        let mut knots = Knots::default();
        for _ in 0..MAX_KNOTS_PER_UNIFY {
            assert!(knots.spend().is_some());
        }
        assert!(knots.spend().is_none());
        knots.reset();
        assert!(knots.spend().is_some());
    }

    #[test]
    fn assumed_finds_a_pair_by_equality_not_by_hash() {
        let mut assumed = Assumed::default();
        assert!(assumed.insert(7, &1, &2));
        assert!(!assumed.insert(7, &1, &2));
        assert!(assumed.insert(7, &2, &1), "same hash, different pair");
        assert!(assumed.insert(3, &1, &2), "same pair, different hash");
        assert_eq!(assumed.len(), 3);
        assumed.clear();
        assert!(assumed.is_empty());
        assert!(assumed.insert(7, &1, &2));
    }

    #[test]
    fn the_unfolding_budget_is_wider_than_the_type_budget() {
        let (ty, unfolding) = (Budget::for_type(), Budget::for_unfolding());
        assert!(ty.terms < unfolding.terms && ty.levels < unfolding.levels);
    }
}

/// Measures a type with its variables followed through the substitution, as
/// the terms it has and the levels it nests, giving up past a [`Budget`]. A
/// large type a variable stands for is measured once however often it is
/// mentioned, since the substitution does not change during the walk, so a
/// record whose receiver appears at every method costs its size as a graph,
/// not as the tree it unfolds to.
pub struct Extent<'a> {
    store: &'a Store,
    caches: &'a Caches,
    budget: &'a Budget,
    pub(crate) sizes: Sizes,
}

/// What an [`Extent`] has measured: the large types variables and `Rec` bodies
/// stand for. It is valid only while the substitution does not change.
#[derive(Default)]
pub struct Sizes {
    vars: IdMap<TypeVar, Size>,
    row_vars: IdMap<TypeVar, Size>,
    bodies: IdMap<*const Ty, Size>,
}

/// A measured type: its terms and the levels below its head.
#[derive(Clone, Copy)]
pub struct Size {
    terms: usize,
    height: usize,
}

/// Types smaller than this are measured again at each mention: remembering
/// one costs more than walking it.
pub const WORTH_REMEMBERING: usize = 24;

impl Size {
    const LEAF: Size = Size {
        terms: 1,
        height: 0,
    };

    /// This type with `child` below it.
    fn over(&mut self, child: Size) {
        self.terms += child.terms;
        self.height = self.height.max(child.height + 1);
    }
}

impl<'a> Extent<'a> {
    pub(crate) fn new(
        store: &'a Store,
        caches: &'a Caches,
        budget: &'a Budget,
        sizes: Sizes,
    ) -> Self {
        Extent {
            store,
            caches,
            budget,
            sizes,
        }
    }

    pub(crate) fn within(&self, size: Size, depth: usize) -> Option<Size> {
        (size.terms <= self.budget.terms && depth + size.height <= self.budget.levels)
            .then_some(size)
    }

    pub(crate) fn ty(&mut self, ty: &Ty, depth: usize) -> Option<Size> {
        (depth <= self.budget.levels).then_some(())?;
        let mut size = Size::LEAF;
        match ty {
            Ty::Var(v) => {
                if let Some(bound) = self.store.subst.get(v) {
                    let below = match self.sizes.vars.get(v) {
                        Some(&known) => known,
                        None => {
                            let below = self.ty(bound, depth + 1)?;
                            if below.terms >= WORTH_REMEMBERING {
                                self.sizes.vars.insert(*v, below);
                            }
                            below
                        }
                    };
                    size.over(below);
                }
            }
            Ty::Func(args, ret) => {
                for part in args.iter().chain(std::iter::once(&**ret)) {
                    size.over(self.ty(part, depth + 1)?);
                }
            }
            Ty::Record(row) | Ty::Variant(row) => size.over(self.row(row, depth + 1)?),
            Ty::Rec(_, body) => {
                let key = Arc::as_ptr(body);
                let below = match self.sizes.bodies.get(&key) {
                    Some(&known) => known,
                    None => {
                        let below = self.ty(body, depth + 1)?;
                        if below.terms >= WORTH_REMEMBERING {
                            self.sizes.bodies.insert(key, below);
                        }
                        below
                    }
                };
                size.over(below);
            }
            Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {}
        }
        self.within(size, depth)
    }

    pub(crate) fn row(&mut self, row: &Row, depth: usize) -> Option<Size> {
        (depth <= self.budget.levels).then_some(())?;
        let mut size = Size::LEAF;
        match row {
            Row::Var(v) => {
                if let Some(bound) = self.store.row_subst.get(v) {
                    let below = match self.sizes.row_vars.get(v) {
                        Some(&known) => known,
                        None => {
                            let below = self.row(bound, depth + 1)?;
                            if below.terms >= WORTH_REMEMBERING {
                                self.sizes.row_vars.insert(*v, below);
                            }
                            below
                        }
                    };
                    size.over(below);
                }
            }
            Row::Extend { field, rest, .. } => {
                size.over(self.ty(field, depth + 1)?);
                size.over(self.row(rest, depth + 1)?);
            }
            Row::Maybe {
                pres, field, rest, ..
            } => {
                // An absent entry is no part of the type, and the loop cut leaves its
                // field pointing back at the row it was cut from.
                if resolve(self.store, self.caches, &Ty::Var(*pres)) != ABSENT {
                    size.over(self.ty(field, depth + 1)?);
                }
                size.over(self.row(rest, depth + 1)?);
            }
            Row::Empty => {}
        }
        self.within(size, depth)
    }
}
