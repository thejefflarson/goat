//! A generalized type over [`MAX_UNFOLDED_TERMS`] is a graph whose parts are shared, and copying
//! it for a use writes it out as a tree, which costs time and memory that double with each level
//! of sharing. No use can tell such a type from another with the same variables and binders that
//! is over the limit too: [`Inferer::infer`] replaces each instance of it with a fresh variable.
//! An entry of uncertain presence is the exception, because each mention of it holds an equation.

use super::Inferer;
use crate::ty::{Row, Ty, TypeVar};
use goat_unify::budget::MAX_UNFOLDED_TERMS;
use std::collections::{BTreeSet, HashSet};
use std::sync::Arc;

/// What a stand-in keeps of a type, each shared part read once.
#[derive(Default)]
struct Parts {
    types: BTreeSet<TypeVar>,
    binders: Vec<TypeVar>,
    rows: BTreeSet<TypeVar>,
    uncertain: bool,
    read: HashSet<*const Ty>,
}

impl Parts {
    fn of(ty: &Ty) -> Parts {
        let mut parts = Parts::default();
        parts.ty(ty);
        parts
    }

    fn ty(&mut self, ty: &Ty) {
        match ty {
            Ty::Func(args, ret) => {
                args.iter().for_each(|arg| self.ty(arg));
                self.shared(ret);
            }
            Ty::Record(row) | Ty::Variant(row) => self.row(row),
            Ty::Rec(binder, body) => {
                if self.read.insert(Arc::as_ptr(body)) {
                    self.binders.push(*binder);
                    self.ty(body);
                }
            }
            Ty::Var(v) => {
                self.types.insert(*v);
            }
            Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {}
        }
    }

    fn shared(&mut self, ty: &Arc<Ty>) {
        if self.read.insert(Arc::as_ptr(ty)) {
            self.ty(ty);
        }
    }

    /// Each free variable and each binder once.
    fn mentions(mut self) -> Vec<Ty> {
        for binder in &self.binders {
            self.types.remove(binder);
            self.rows.remove(binder);
        }
        let types = self.types.into_iter().map(Ty::Var);
        let rows = self.rows.into_iter().map(|v| Ty::Record(Row::Var(v)));
        let recursive = self
            .binders
            .into_iter()
            .map(|binder| Ty::Rec(binder, Arc::new(Ty::Int)));
        types.chain(rows).chain(recursive).collect()
    }

    fn row(&mut self, mut row: &Row) {
        loop {
            match row {
                Row::Empty => return,
                Row::Var(v) => {
                    self.rows.insert(*v);
                    return;
                }
                Row::Extend {
                    field,
                    method,
                    rest,
                    ..
                } => {
                    self.shared(field);
                    self.shared(method);
                    row = rest;
                }
                Row::Maybe {
                    field,
                    method,
                    rest,
                    ..
                } => {
                    self.uncertain = true;
                    self.shared(field);
                    self.shared(method);
                    row = rest;
                }
            }
        }
    }
}

/// A type over [`MAX_UNFOLDED_TERMS`] with no variables, one for every stand-in to share.
fn filler() -> Arc<Ty> {
    Arc::new(Ty::func(vec![Ty::Int; MAX_UNFOLDED_TERMS], Ty::Int))
}

impl Inferer {
    /// The type a scheme holds for `ty`: its finished type, or a stand-in when that is over
    /// [`MAX_UNFOLDED_TERMS`].
    pub(super) fn finish_for_scheme(&self, ty: &Ty) -> Ty {
        let finished = self.solver.u.finish(ty);
        if self.solver.u.within_unfold_budget(&finished) {
            return finished;
        }
        let parts = Parts::of(&finished);
        if parts.uncertain {
            return finished;
        }
        let filler = Arc::clone(self.filler.get_or_init(filler));
        Ty::Func(parts.mentions(), filler)
    }
}
