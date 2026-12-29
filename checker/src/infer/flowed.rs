//! What a failure says when a recorded flow (ADR 0040) is part of it. A flow joins two types
//! later than unification would, so the clash can show before what causes it, or show once for
//! each side. These change what is said and no verdict.

use super::diagnose::cycle_message;
use super::numbers::{is_certainly_number, require_number};
use super::{LateTagTypes, Solver, TagType, TagValue, place};
use crate::error::ErrorKind;
use crate::hir::Span;
use crate::ty::{self, Row, Ty, TypeVar, Wrapper, field_of};
use goat_unify::unifier::{Unifier, row_shape};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// The flows of unknowns, found by producer without reading every flow.
#[derive(Default)]
pub(super) struct Flowed {
    slots: Vec<Ty>,
    /// Indices into `slots`, by the variable that now stands for the producer.
    by_producer: HashMap<TypeVar, Vec<usize>>,
    /// The variables that stand for a slot, so no search is made for one nothing flows into.
    fed: HashSet<TypeVar>,
}

impl Flowed {
    fn note(&mut self, u: &Unifier, producer: TypeVar, slot: Ty) {
        if let Ty::Var(var) = u.resolve(&slot) {
            self.fed.insert(var);
        }
        self.by_producer
            .entry(producer)
            .or_default()
            .push(self.slots.len());
        self.slots.push(slot);
    }

    /// Move the flows of each variable `u` has bound since it was last cleared to the variable
    /// that stands for it now. One bound to a type never stands for a variable again.
    pub(super) fn follow(&mut self, u: &Unifier) {
        for &var in &u.bound {
            let flows = self.by_producer.remove(&var);
            let fed = self.fed.remove(&var);
            let Some(now) = unknown_behind(u, var) else {
                continue;
            };
            if let Some(flows) = flows {
                self.by_producer.entry(now).or_default().extend(flows);
            }
            if fed {
                self.fed.insert(now);
            }
        }
    }

    /// The variables `producer` flows straight into, in the order the flows were recorded.
    fn slots_of(&self, u: &Unifier, producer: TypeVar) -> Vec<TypeVar> {
        let mut flows = self.by_producer.get(&producer).cloned().unwrap_or_default();
        flows.sort_unstable();
        flows
            .into_iter()
            .filter_map(|flow| {
                u.stats.step();
                match u.resolve(&self.slots[flow]) {
                    Ty::Var(slot) => Some(slot),
                    _ => None,
                }
            })
            .collect()
    }
}

/// The last variable of the chain `var` starts: two values with the same one are one value.
fn last_var(u: &Unifier, mut var: TypeVar) -> TypeVar {
    while let Some(Ty::Var(next)) = u.store.subst.get(&var).map(|ty| &**ty) {
        var = *next;
    }
    var
}

fn unknown_behind(u: &Unifier, var: TypeVar) -> Option<TypeVar> {
    let last = last_var(u, var);
    (!u.store.subst.contains_key(&last)).then_some(last)
}

impl Solver {
    /// Give the tag value `item`, at `at`, the type an earlier inference found it has to have.
    pub(super) fn apply_tag_type(&mut self, item: &Ty, at: Span) {
        let Some(value) = self.diag.tag_types.get(&place(at)).cloned() else {
            return;
        };
        let item = self.u.resolve(item);
        if !matches!(item, Ty::Var(_)) {
            return;
        }
        match value {
            TagValue::Scalar(ty) => self.unify(&item, &ty, at),
            TagValue::Number => require_number(&mut self.u, &item),
            TagValue::Record(labels) => {
                let record = self.record_with(&labels);
                self.unify(&item, &record, at);
            }
        }
    }

    /// An open record of `labels`, whose types nothing says yet.
    fn record_with(&mut self, labels: &[String]) -> Ty {
        let rest = self.u.fresh_row();
        let row = labels.iter().rev().fold(rest, |rest, label| Row::Extend {
            at: Default::default(),
            label: label.clone(),
            field: Arc::new(self.u.fresh()),
            method: Arc::new(self.u.fresh()),
            rest: Arc::new(rest),
        });
        Ty::Record(row)
    }

    pub(super) fn note_flow(&mut self, producer: &Ty, slot: &Ty) {
        if let Ty::Var(var) = self.u.resolve(producer) {
            self.diag.flowed.note(&self.u, var, slot.clone());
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
    fn flows_into(&mut self, var: TypeVar, ty: &Ty) -> Option<TypeVar> {
        let mut inside = BTreeSet::new();
        ty.free_vars(&mut inside);
        self.diag.flowed.follow(&self.u);
        if !inside.iter().any(|var| self.diag.flowed.fed.contains(var)) {
            return None;
        }
        let from = unknown_behind(&self.u, var)?;
        let mut seen = BTreeSet::from([from]);
        let mut queue = vec![from];
        while let Some(from) = queue.pop() {
            for slot in self.diag.flowed.slots_of(&self.u, from) {
                if seen.insert(slot) {
                    if inside.contains(&slot) {
                        return Some(slot);
                    }
                    queue.push(slot);
                }
            }
        }
        None
    }

    /// Unify the ends of a flow that is not between numbers. A failure is reported only if it
    /// is not in `said` yet. A cycle reaches every flow on the way round it, so its words name
    /// it. A mismatch also names the value that flows: the same words about another value are
    /// another mistake.
    pub(super) fn unify_flow(
        &mut self,
        producer: &Ty,
        slot: &Ty,
        span: Span,
        said: &mut HashSet<(Option<TypeVar>, String)>,
    ) {
        let before = self.diag.errors.len();
        let value = match producer {
            Ty::Var(var) => Some(last_var(&self.u, *var)),
            _ => None,
        };
        self.unify(producer, slot, span);
        if self.diag.errors.len() == before {
            return;
        }
        self.note_late_tag_type(producer, slot, span);
        for error in self.diag.errors.split_off(before) {
            let mut message = error.message.clone();
            ty::name_variables([&mut message]);
            let repeated = match error.kind {
                ErrorKind::Cycle => !said.insert((None, message)),
                ErrorKind::Mismatch => value.is_some() && !said.insert((value, message)),
                _ => false,
            };
            if !repeated {
                self.diag.errors.push(error);
            }
        }
    }

    /// Note what a second inference should know from the start, where a flow that failed
    /// joins an option or result to another type.
    fn note_late_tag_type(&mut self, producer: &Ty, slot: &Ty, at: Span) {
        let ends = [self.resolve_head(producer), self.resolve_head(slot)];
        let wrapper = |ty: &Ty| matches!(ty, Ty::Variant(row) if Wrapper::of(row).is_some());
        let other = match &ends {
            [first, other] if wrapper(first) => other,
            [other, second] if wrapper(second) => other,
            _ => return,
        };
        self.diag.late_shapes.extend(shape_of(other));
        if !wrapper(&ends[0]) || !self.diag.tag_values.iter().any(|(value, _)| *value == at) {
            return;
        }
        let slot = self.u.resolve(slot);
        let value = shape_of(&slot)
            .or_else(|| is_certainly_number(&self.u, &slot).then_some(TagValue::Number));
        if let Some(value) = value {
            self.diag.late_tag_types.push(TagType { at, value });
        }
    }

    /// What to type from the start: the tag values found late, then each tag value that
    /// became a type some flow failed on.
    pub(super) fn late_tag_types(&mut self) -> LateTagTypes {
        let found = std::mem::take(&mut self.diag.late_tag_types);
        let (mut guessed, sure): (Vec<TagType>, Vec<TagType>) = found
            .into_iter()
            .partition(|known| matches!(known.value, TagValue::Record(_)));
        if !self.diag.late_shapes.is_empty() {
            for (at, item) in &self.diag.tag_values {
                let shape = shape_of(&self.u.resolve(item));
                if let Some(value) = shape.filter(|value| self.diag.late_shapes.contains(value)) {
                    guessed.push(TagType { at: *at, value });
                }
            }
        }
        LateTagTypes {
            sure,
            guessed,
            divided_unknown_field: self.diag.divided_unknown_field,
        }
    }
}

/// `ty` as a second inference can be told it.
fn shape_of(ty: &Ty) -> Option<TagValue> {
    match ty {
        Ty::Int | Ty::Str | Ty::Bool => Some(TagValue::Scalar(ty.clone())),
        Ty::Record(row) => {
            let mut labels = row_shape(row).0;
            labels.sort();
            Some(TagValue::Record(labels))
        }
        _ => None,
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
