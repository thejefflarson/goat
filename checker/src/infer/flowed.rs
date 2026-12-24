//! What a failure says when a recorded flow (ADR 0040) is part of it. A flow joins two types
//! later than unification would, so the clash can show before what causes it, or show once for
//! each side. These change what is said and no verdict.

use super::diagnose::cycle_message;
use super::numbers::{is_certainly_number, require_number};
use super::{Solver, TagType};
use crate::error::ErrorKind;
use crate::hir::Span;
use crate::ty::{self, Row, Ty, TypeVar, Wrapper, field_of};
use std::collections::{BTreeSet, HashSet};

impl Solver {
    /// Give the tag value `item`, at `at`, the type an earlier inference found it has to have.
    pub(super) fn apply_tag_type(&mut self, item: &Ty, at: Span) {
        let Some(known) = self.diag.tag_types.iter().find(|known| known.at == at) else {
            return;
        };
        let ty = known.ty.clone();
        let item = self.u.resolve(item);
        match ty {
            _ if !matches!(item, Ty::Var(_)) => {}
            Some(ty) => self.unify(&item, &ty, at),
            None => require_number(&mut self.u, &item),
        }
    }

    pub(super) fn note_flow(&mut self, producer: &Ty, slot: &Ty) {
        if matches!(self.u.resolve(producer), Ty::Var(_)) {
            self.diag.flowed.push((producer.clone(), slot.clone()));
        }
    }

    /// Say that a value would have to contain itself where the errors since `before` only say
    /// that `a` and `b` clash: a number that flows into a part of the type it is asked to be
    /// is that part, once it is not a number.
    #[cold]
    pub(super) fn explain_flowed_cycle(&mut self, before: usize, a: &Ty, b: &Ty) {
        let Some(at) = self.diag.errors[before..]
            .iter()
            .position(|error| error.kind == ErrorKind::Mismatch)
        else {
            return;
        };
        let mut clashes = Vec::new();
        clashing_vars(&self.u.resolve(a), &self.u.resolve(b), &mut clashes);
        let Some(message) = clashes.into_iter().find_map(|(var, ty)| {
            let through = self.flows_into(var, &ty)?;
            Some(cycle_message(through, &ty))
        }) else {
            return;
        };
        let error = &mut self.diag.errors[before + at];
        error.message = message;
        error.kind = ErrorKind::Cycle;
    }

    /// The variable of `ty` that `var` flows into, directly or through others.
    fn flows_into(&self, var: TypeVar, ty: &Ty) -> Option<TypeVar> {
        let mut inside = BTreeSet::new();
        ty.free_vars(&mut inside);
        let edges: Vec<(TypeVar, TypeVar)> = self
            .diag
            .flowed
            .iter()
            .filter_map(
                |(producer, slot)| match (self.u.resolve(producer), self.u.resolve(slot)) {
                    (Ty::Var(p), Ty::Var(s)) => Some((p, s)),
                    _ => None,
                },
            )
            .collect();
        let mut seen = BTreeSet::from([var]);
        let mut queue = vec![var];
        while let Some(from) = queue.pop() {
            for &(producer, slot) in &edges {
                if producer == from && seen.insert(slot) {
                    if inside.contains(&slot) {
                        return Some(slot);
                    }
                    queue.push(slot);
                }
            }
        }
        None
    }

    /// Unify the ends of a flow that is not between numbers. A cycle reaches every flow on the
    /// way round it, so its message is reported only if it is not in `said` yet. A mismatch
    /// stays at each place: two that read alike may be two mistakes.
    pub(super) fn unify_flow(
        &mut self,
        producer: &Ty,
        slot: &Ty,
        span: Span,
        cycles: &mut HashSet<String>,
    ) {
        let before = self.diag.errors.len();
        self.unify(producer, slot, span);
        if self.diag.errors.len() == before {
            return;
        }
        self.note_late_tag_type(producer, slot, span);
        for error in self.diag.errors.split_off(before) {
            let mut message = error.message.clone();
            ty::name_variables([&mut message]);
            if error.kind != ErrorKind::Cycle || cycles.insert(message) {
                self.diag.errors.push(error);
            }
        }
    }

    /// The one value of a tag that turns out to be an option or result, though its slot is a
    /// number, a text or a truth value.
    fn note_late_tag_type(&mut self, producer: &Ty, slot: &Ty, at: Span) {
        let wrapper = matches!(
            self.resolve_head(producer),
            Ty::Variant(row) if Wrapper::of(&row).is_some()
        );
        if !wrapper || !self.diag.tag_values.contains(&at) {
            return;
        }
        let ty = match self.u.resolve(slot) {
            ty @ (Ty::Int | Ty::Str | Ty::Bool) => Some(ty),
            _ if is_certainly_number(&self.u, slot) => None,
            _ => return,
        };
        self.diag.late_tag_types.push(TagType { at, ty });
    }
}

/// Each variable of one type that stands where the other has a function, record or variant.
fn clashing_vars(a: &Ty, b: &Ty, out: &mut Vec<(TypeVar, Ty)>) {
    match (a, b) {
        (Ty::Var(var), ty @ (Ty::Func(..) | Ty::Record(_) | Ty::Variant(_)))
        | (ty @ (Ty::Func(..) | Ty::Record(_) | Ty::Variant(_)), Ty::Var(var)) => {
            out.push((*var, ty.clone()));
        }
        (Ty::Func(a_args, a_ret), Ty::Func(b_args, b_ret)) => {
            for (a, b) in a_args.iter().zip(b_args) {
                clashing_vars(a, b, out);
            }
            clashing_vars(a_ret, b_ret, out);
        }
        (Ty::Record(a), Ty::Record(b)) | (Ty::Variant(a), Ty::Variant(b)) => {
            let mut row = a;
            while let Row::Extend {
                label, field, rest, ..
            } = row
            {
                if let Some(other) = field_of(b, label) {
                    clashing_vars(field, other, out);
                }
                row = rest;
            }
        }
        _ => {}
    }
}
