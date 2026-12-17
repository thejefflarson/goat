//! Unifying two types: the bridge to the plain unifier, the steps it leaves to this one, and
//! the knots that tie a recursive type.

use super::{
    Forced, ForcedAbsent, Hole, READING_NODES, Reading, RowKind, Unifier, UnifyFailure, pair_hash,
};
use crate::budget::{Budget, MAX_UNFOLDINGS_PER_UNIFY};
use crate::plain::{self, Assume, Outside};
use crate::span::Span;
use crate::stats;
use crate::subst::store::Store;
use crate::types::kinds::Offender;
use crate::types::ty::{Origin, Row, Ty, TypeVar};
use std::rc::Rc;
use std::sync::Arc;

/// How deep [`plain::unify_plain`] recurses before it hands the pair to the rest of the
/// unifier, which then starts it afresh.
const PLAIN_FUEL: u32 = 256;

/// The unifier as [`plain::Outside`] sees it: the store lives in the plain unifier's hands, so
/// each call puts it back in the unifier for as long as the call runs.
struct Rest<'u> {
    unifier: &'u mut Unifier,
    span: Span,
}

fn row_kind(variant: bool) -> RowKind {
    if variant {
        RowKind::Variant
    } else {
        RowKind::Record
    }
}

impl Rest<'_> {
    fn with<T>(&mut self, store: &mut Store, f: impl FnOnce(&mut Unifier) -> T) -> T {
        std::mem::swap(&mut self.unifier.store, store);
        let result = f(self.unifier);
        std::mem::swap(&mut self.unifier.store, store);
        result
    }
}

impl Outside for Rest<'_> {
    fn within_budget(&mut self, store: &mut Store, ty: &Ty) -> bool {
        self.with(store, |u| u.within_unfold_budget(ty))
    }

    fn binding(&mut self, store: &Store, var: TypeVar, ty: &Ty) {
        self.unifier.check_binding(store, var, ty);
    }

    fn row_binding(&mut self, var: TypeVar) {
        self.unifier.check_row_binding(var);
    }

    fn note_bound(&mut self, var: TypeVar) {
        self.unifier.bound.push(var);
    }

    fn too_complex(&mut self, store: &mut Store) {
        let span = self.span;
        self.with(store, |u| u.report_too_complex(span));
    }

    fn clash(&mut self, store: &mut Store, a: &Ty, b: &Ty) {
        let (span, failure) = (
            self.span,
            UnifyFailure::Mismatch {
                a: a.clone(),
                b: b.clone(),
            },
        );
        self.with(store, |u| u.raise(span, failure));
    }

    fn not_number(&mut self, store: &mut Store, t: &Ty, found_is_number: bool) {
        let (span, failure) = (
            self.span,
            UnifyFailure::NotNumber {
                ty: t.clone(),
                found_is_number,
            },
        );
        self.with(store, |u| u.raise(span, failure));
    }

    fn method_flag(&mut self, store: &mut Store, label: &str) {
        let (span, failure) = (
            self.span,
            UnifyFailure::MethodFlag {
                label: label.to_string(),
            },
        );
        self.with(store, |u| u.raise(span, failure));
    }

    fn arity(&mut self, store: &mut Store, a: &Ty, b: &Ty) {
        let (span, failure) = (
            self.span,
            UnifyFailure::Arity {
                a: a.clone(),
                b: b.clone(),
            },
        );
        self.with(store, |u| u.raise(span, failure));
    }

    fn unexpected_label(
        &mut self,
        store: &mut Store,
        label: &str,
        a: &Row,
        b: &Row,
        variant: bool,
    ) {
        let failure = UnifyFailure::Unexpected {
            kind: row_kind(variant),
            label: label.to_string(),
            rows: [a.clone(), b.clone()],
        };
        let span = self.span;
        self.with(store, |u| u.raise(span, failure));
    }

    fn missing_label(&mut self, store: &mut Store, label: &str, a: &Row, b: &Row, variant: bool) {
        let failure = UnifyFailure::Missing {
            kind: row_kind(variant),
            label: label.to_string(),
            rows: [a.clone(), b.clone()],
        };
        let span = self.span;
        self.with(store, |u| u.raise(span, failure));
    }

    fn within_row_budget(&mut self, store: &mut Store, row: &Row) -> bool {
        self.with(store, |u| {
            u.spend_on_row(row, &Budget::for_unfolding()).is_some()
        })
    }

    fn fields_clash(&mut self, store: &mut Store, a: &Ty, b: &Ty) -> bool {
        self.with(store, |u| u.fields_clash(a, b))
    }

    fn forced_absent(&mut self, store: &mut Store, label: &str, a: &Ty, b: &Ty) {
        let span = self.span;
        self.with(store, |u| {
            let why = Forced::Clash {
                a: u.shown(a),
                b: u.shown(b),
            };
            u.forced_absent.push(ForcedAbsent {
                label: label.to_string(),
                span,
                why,
            });
        });
    }

    fn entry_start(&mut self) -> usize {
        self.unifier.settled
    }

    fn entry_done(&mut self, start: usize, a: &Origin, b: &Origin) {
        let (span, unifier) = (self.span, &mut *self.unifier);
        unifier.settled = unifier.raised.len();
        let Some(element) = a.0.or(b.0).filter(|o| *o != span && !o.in_prelude()) else {
            return;
        };
        for raised in &mut unifier.raised[start..] {
            raised.element.get_or_insert((span, element));
        }
    }

    fn escape_row(&mut self, store: &mut Store, a: &Row, b: &Row, variant: bool) {
        let span = self.span;
        let kind = row_kind(variant);
        self.with(store, |u| {
            if cfg!(debug_assertions) {
                let why = u.escape_reason(a, b);
                u.stats.row_escaped(why);
            }
            u.unify_row(a, b, span, kind);
        });
    }

    fn surfaced(&mut self, grown: TypeVar, first: TypeVar) {
        self.unifier.note_surfaced(grown, first);
    }

    fn note_rows(&mut self, plain: bool) {
        self.unifier.stats.rows_finished(plain);
    }

    fn assume(&mut self, a: &Ty, b: &Ty) -> Assume {
        let unifier = &mut *self.unifier;
        if a == b {
            Assume::Same
        } else if unifier.assumed.len() > MAX_UNFOLDINGS_PER_UNIFY {
            Assume::TooMany
        } else if unifier.assumed.insert(pair_hash(a, b), a, b) {
            Assume::New
        } else {
            Assume::Hit
        }
    }

    fn escape(&mut self, store: &mut Store, a: &Ty, b: &Ty) {
        let span = self.span;
        self.with(store, |u| {
            if cfg!(debug_assertions) {
                let why = u.escape_reason_ty(a, b);
                u.stats.row_escaped(why);
            }
            u.unify_node(a, b, span);
        });
    }
}

/// Where a mention sits, as the cycle through it would see it. A cycle is
/// guarded when it passes through a variant payload, or through both a record
/// field and a function type (parameter or result).
#[derive(Clone, Copy, Default)]
pub struct Guard {
    tag: bool,
    field: bool,
    func: bool,
}

impl Guard {
    fn tag(self) -> Self {
        Self { tag: true, ..self }
    }
    fn field(self) -> Self {
        Self {
            field: true,
            ..self
        }
    }
    fn func(self) -> Self {
        Self { func: true, ..self }
    }
    fn guarded(self) -> bool {
        self.tag || (self.field && self.func)
    }
}

/// `row`, which sits under the recursive types `bound` (outermost first), with
/// each of their binders replaced by the type it names. A mention under a
/// binder carries that binder in its prefix; unfolding makes it comparable to
/// the same mention outside.
pub fn unfolded(row: &Row, kind: RowKind, bound: &[&Ty]) -> Row {
    if bound.is_empty() {
        return row.clone();
    }
    let closed = bound.iter().rev().fold(kind.wrap(row.clone()), |ty, rec| {
        let Ty::Rec(binder, _) = rec else { return ty };
        ty.substitute(*binder, rec)
    });
    match closed {
        Ty::Record(row) | Ty::Variant(row) => row,
        _ => unreachable!("substitution keeps the constructor"),
    }
}

/// Whether `ty` is the mention `hole` names, up to unfolding the enclosing
/// recursive types `bound`.
pub fn is_mention(ty: &Ty, hole: &Hole, bound: &[&Ty]) -> bool {
    match (hole, ty) {
        (Hole::Mention(kind @ RowKind::Record, m), Ty::Record(row))
        | (Hole::Mention(kind @ RowKind::Variant, m), Ty::Variant(row)) => {
            row_shape(row) == row_shape(m) && unfolded(row, *kind, bound) == *m
        }
        _ => false,
    }
}

/// Replace the mentions of `hole` in `ty` with `with`, but only the guarded
/// ones (see [`Guard`]); `at` says where `ty` already sits and `bound` which
/// recursive types enclose it. A mention left behind is a cycle that is not
/// guarded.
pub fn plug<'a>(ty: &'a Ty, hole: &Hole, with: &Ty, at: Guard, bound: &mut Vec<&'a Ty>) -> Ty {
    if at.guarded()
        && (matches!(ty, Ty::Var(v) if *hole == Hole::Ty(*v)) || is_mention(ty, hole, bound))
    {
        return with.clone();
    }
    match ty {
        Ty::Func(args, ret) => Ty::Func(
            args.iter()
                .map(|a| plug(a, hole, with, at.func(), bound))
                .collect(),
            Arc::new(plug(ret, hole, with, at.func(), bound)),
        ),
        Ty::Record(row) => Ty::Record(plug_row(row, hole, with, at.field(), bound)),
        Ty::Variant(row) => Ty::Variant(plug_row(row, hole, with, at.tag(), bound)),
        Ty::Rec(binder, body) => {
            bound.push(ty);
            let body = plug(body, hole, with, at, bound);
            bound.pop();
            Ty::Rec(*binder, Arc::new(body))
        }
        other => other.clone(),
    }
}

/// [`plug`] over the fields of a row, which already sit at `at`.
pub fn plug_row<'a>(
    row: &'a Row,
    hole: &Hole,
    with: &Ty,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
) -> Row {
    match row {
        Row::Extend {
            label,
            field,
            method,
            at: origin,
            rest,
        } => Row::Extend {
            label: label.clone(),
            field: Arc::new(plug(field, hole, with, at, bound)),
            method: method.clone(),
            at: *origin,
            rest: Arc::new(plug_row(rest, hole, with, at, bound)),
        },
        Row::Maybe {
            label,
            pres,
            field,
            method,
            rest,
        } => Row::Maybe {
            label: label.clone(),
            pres: *pres,
            field: Arc::new(plug(field, hole, with, at, bound)),
            method: method.clone(),
            rest: Arc::new(plug_row(rest, hole, with, at, bound)),
        },
        other => other.clone(),
    }
}

/// The row, unfolded (see [`unfolded`]), of the first `kind` type at a guarded
/// position whose row ends in the row variable `x`.
pub fn find_mention<'a>(
    row: &'a Row,
    x: TypeVar,
    kind: RowKind,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
) -> Option<Row> {
    let (Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. }) = row else {
        return None;
    };
    find_mention_in(field, x, kind, at, bound).or_else(|| find_mention(rest, x, kind, at, bound))
}

pub fn find_mention_in<'a>(
    ty: &'a Ty,
    x: TypeVar,
    kind: RowKind,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
) -> Option<Row> {
    match ty {
        Ty::Func(args, ret) => args
            .iter()
            .find_map(|t| find_mention_in(t, x, kind, at.func(), bound))
            .or_else(|| find_mention_in(ret, x, kind, at.func(), bound)),
        Ty::Record(row) | Ty::Variant(row) => {
            let is_variant = matches!(ty, Ty::Variant(_));
            if at.guarded()
                && is_variant == (kind == RowKind::Variant)
                && row_shape(row).1 == Some(x)
            {
                return Some(unfolded(row, kind, bound));
            }
            let inner = if is_variant { at.tag() } else { at.field() };
            find_mention(row, x, kind, inner, bound)
        }
        Ty::Rec(_, body) => {
            bound.push(ty);
            let found = find_mention_in(body, x, kind, at, bound);
            bound.pop();
            found
        }
        _ => None,
    }
}

/// `row` with its tail replaced by `tail`.
pub fn replace_tail(row: &Row, tail: Row) -> Row {
    match row {
        Row::Extend {
            label,
            field,
            method,
            at,
            rest,
        } => Row::Extend {
            label: label.clone(),
            field: field.clone(),
            method: method.clone(),
            at: *at,
            rest: Arc::new(replace_tail(rest, tail)),
        },
        Row::Maybe {
            label,
            pres,
            field,
            method,
            rest,
        } => Row::Maybe {
            label: label.clone(),
            pres: *pres,
            field: field.clone(),
            method: method.clone(),
            rest: Arc::new(replace_tail(rest, tail)),
        },
        _ => tail,
    }
}

pub fn occurs(var: TypeVar, ty: &Ty) -> bool {
    match ty {
        Ty::Var(v) => *v == var,
        Ty::Func(args, ret) => args.iter().any(|a| occurs(var, a)) || occurs(var, ret),
        Ty::Record(row) | Ty::Variant(row) => occurs_row(var, row),
        Ty::Rec(_, body) => occurs(var, body),
        _ => false,
    }
}

pub fn occurs_row(var: TypeVar, row: &Row) -> bool {
    match row {
        Row::Empty => false,
        Row::Var(v) => *v == var,
        Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } => {
            occurs(var, field) || occurs_row(var, rest)
        }
    }
}

/// The labels of a resolved row, and its tail variable if the row is open.
pub fn row_shape(row: &Row) -> (Vec<String>, Option<TypeVar>) {
    let mut labels = Vec::new();
    let mut cursor = row;
    loop {
        match cursor {
            Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } => {
                labels.push(label.clone());
                cursor = rest;
            }
            Row::Var(v) => return (labels, Some(*v)),
            Row::Empty => return (labels, None),
        }
    }
}

impl Unifier {
    /// Unify `a` with `b`. The plain fragment (variables, constructors and functions) is
    /// unified by [`plain::unify_plain`], which Verus proves sound; the rest of this
    /// function is called for any pair that leaves it.
    pub(super) fn unify_ty(&mut self, a: &Ty, b: &Ty, span: Span) {
        let mut store = std::mem::take(&mut self.store);
        let mut rest = Rest {
            unifier: self,
            span,
        };
        plain::unify_plain(&mut store, &mut rest, a, b, PLAIN_FUEL);
        self.store = store;
    }

    /// Where a call stands against `plain::mg_arm`, the class `unify_plain`'s most-general claim
    /// covers: a variable against a type that is neither it nor a record, or two inputs whose
    /// readings hold no entry of uncertain presence and no recursive type.
    pub(super) fn call_class(&self, a: &Ty, b: &Ty) -> stats::CallClass {
        let (ha, hb) = (self.head(a), self.head(b));
        let binds =
            |x: &Ty, t: &Ty| matches!(x, Ty::Var(_)) && x != t && !matches!(t, Ty::Record(_));
        if binds(&ha, &hb) || binds(&hb, &ha) {
            return stats::CallClass::Covered;
        }
        let mut seen = Reading::default();
        self.read_ty(a, &mut seen);
        self.read_ty(b, &mut seen);
        if seen.maybe {
            stats::CallClass::Maybe
        } else if seen.nodes > READING_NODES {
            stats::CallClass::Large
        } else if seen.rec {
            stats::CallClass::Rec
        } else {
            stats::CallClass::Covered
        }
    }

    pub(super) fn read_ty(&self, ty: &Ty, seen: &mut Reading) {
        seen.nodes += 1;
        if seen.maybe || seen.nodes > READING_NODES {
            return;
        }
        match ty {
            Ty::Var(v) => {
                if seen.vars.insert(*v)
                    && let Some(bound) = self.subst.get(v).cloned()
                {
                    self.read_ty(&bound, seen);
                }
            }
            Ty::Func(args, ret) => {
                args.iter().for_each(|arg| self.read_ty(arg, seen));
                self.read_ty(ret, seen);
            }
            Ty::Record(row) | Ty::Variant(row) => self.read_row(row, seen),
            Ty::Rec(..) => seen.rec = true,
            _ => {}
        }
    }

    pub(super) fn read_row(&self, row: &Row, seen: &mut Reading) {
        seen.nodes += 1;
        match row {
            Row::Var(v) => {
                if seen.rows.insert(*v)
                    && let Some(bound) = self.row_subst.get(v).cloned()
                {
                    self.read_row(&bound, seen);
                }
            }
            Row::Extend {
                field,
                method,
                rest,
                ..
            } => {
                self.read_ty(field, seen);
                self.read_ty(method, seen);
                self.read_row(rest, seen);
            }
            Row::Maybe { .. } => seen.maybe = true,
            Row::Empty => {}
        }
    }

    /// Why [`plain::unify_plain`] gave the pair up, for [`stats`].
    pub(super) fn escape_reason_ty(&self, a: &Ty, b: &Ty) -> stats::Escape {
        let (ha, hb) = (self.head(a), self.head(b));
        let heads = [&*ha, &*hb];
        if heads.iter().any(|t| self.self_def(t).is_some()) {
            stats::Escape::Receivers
        } else if heads.iter().any(|t| matches!(t, Ty::Rec(..))) {
            stats::Escape::Rec
        } else if heads.iter().any(|t| matches!(t, Ty::Variant(..))) {
            stats::Escape::Variant
        } else if heads
            .iter()
            .any(|t| matches!(t, Ty::Var(v) if !self.is_unkinded(v)))
        {
            stats::Escape::TyVarKinds
        } else if heads.iter().any(|t| matches!(t, Ty::Var(_))) {
            stats::Escape::TyVarOccurs
        } else {
            stats::Escape::FuelOrLost
        }
    }

    /// Why [`plain::unify_plain`] gave the row pair up, for [`stats`].
    pub(super) fn escape_reason(&self, a: &Row, b: &Row) -> stats::Escape {
        let (a, b) = (self.resolve_spine(a), self.resolve_spine(b));
        match (&a, &b) {
            (Row::Var(v), other) | (other, Row::Var(v)) => {
                if self.row_kinds.contains_key(v) || self.lacks.contains_key(v) {
                    stats::Escape::VarConstrained
                } else if !matches!(other, Row::Var(_) | Row::Empty) {
                    stats::Escape::Presence
                } else {
                    stats::Escape::VarOccurs
                }
            }
            (Row::Maybe { .. }, _) | (_, Row::Maybe { .. }) => stats::Escape::Presence,
            (Row::Extend { label: l1, .. }, Row::Extend { label: l2, .. }) if l1 != l2 => {
                stats::Escape::LabelsDiffer
            }
            (Row::Extend { .. }, Row::Extend { .. }) => stats::Escape::MethodFlags,
            (Row::Empty, Row::Extend { .. }) | (Row::Extend { .. }, Row::Empty) => {
                stats::Escape::ClosedAgainstEntry
            }
            _ => stats::Escape::Other,
        }
    }

    pub(super) fn meet_at_float(&self, x: TypeVar, y: TypeVar) -> bool {
        let receiver = |v: TypeVar| self.self_def(&Ty::Var(v)).is_some();
        !receiver(x)
            && !receiver(y)
            && self
                .store
                .kinds_of(&x)
                .is_some_and(|k| k.meet_at_float(self.store.kinds_of(&y)))
    }

    pub(crate) fn unify_node(&mut self, a: &Ty, b: &Ty, span: Span) {
        let (a_held, b_held) = (self.head(a), self.head(b));
        let (mut a, mut b): (&Ty, &Ty) = (&a_held, &b_held);
        if self.unify_selves(a, b, span) {
            return;
        }
        // Between two variables the newer is bound to the older, so a variable
        // unified once per statement stays one link from its root.
        if self.self_def(a).is_some()
            || matches!((a, b), (Ty::Var(x), Ty::Var(y)) if x < y && self.self_def(b).is_none())
        {
            std::mem::swap(&mut a, &mut b);
        }
        match (a, b) {
            (Ty::Var(x), Ty::Var(y)) if x == y => {}
            (Ty::Var(x), Ty::Var(y)) if self.meet_at_float(*x, *y) => {
                let quot_first = self.store.kinds_of(x).is_some_and(|k| k.is_quot());
                let (q, l) = if quot_first { (*x, *y) } else { (*y, *x) };
                self.unify_node(&Ty::Var(q), &Ty::Float, span);
                self.unify_node(&Ty::Var(l), &Ty::Float, span);
            }
            (Ty::Var(x), t) | (t, Ty::Var(x)) => {
                if !self.within_unfold_budget(t) {
                    self.report_too_complex(span);
                    return;
                }
                let bound = if !self.occurs_deep(*x, t) {
                    t.clone()
                } else if let Some(rec) = self.tie_ty_knot(*x, &self.resolve(t)) {
                    if !self.within_unfold_budget(&rec) {
                        self.report_too_complex(span);
                        return;
                    }
                    rec
                } else {
                    let failure = UnifyFailure::Cycle {
                        var: *x,
                        ty: t.clone(),
                    };
                    self.raise(span, failure);
                    return;
                };
                let bound = Rc::new(bound);
                let kinds = self.store.take_kinds(x);
                let verdict = kinds.map_or(Ok(()), |kinds| self.constrain(&bound, kinds));
                match (verdict, kinds) {
                    (Err(violation), Some(kinds))
                        if kinds.is_scalar() && violation.offender != Offender::Both =>
                    {
                        // The number stays a number, so one mismatch is not
                        // followed by others about the type it would have taken.
                        self.store.set_kinds(*x, kinds);
                        let failure = UnifyFailure::NotNumber {
                            ty: (*bound).clone(),
                            found_is_number: matches!(a, Ty::Var(v) if v == x),
                        };
                        self.raise(span, failure);
                    }
                    (verdict, _) => {
                        self.bind_var(*x, (*bound).clone());
                        self.bound.push(*x);
                        if let Err(violation) = verdict {
                            let failure = UnifyFailure::Violation {
                                violation,
                                whole: (*bound).clone(),
                            };
                            self.raise(span, failure);
                        }
                    }
                }
            }
            (Ty::Rec(..), _) | (_, Ty::Rec(..)) => {
                // Termination: unfolding a `Rec` re-exposes the same `Rec` at
                // every back-edge, so unifying two recursive types would
                // otherwise recurse forever. A pair already in `assumed` is
                // being unified further up (or already was), so it is taken as
                // equal and returns at once. The set only grows within one
                // top-level `unify`, and its pairs are drawn from the finitely
                // many distinct sub-terms of the two types and their
                // unfoldings (a regular tree has finitely many), so the
                // recursion depth is bounded.
                if a == b {
                    return;
                }
                if self.assumed.len() > MAX_UNFOLDINGS_PER_UNIFY {
                    self.report_too_complex(span);
                    return;
                }
                if self.assumed.insert(pair_hash(a, b), a, b) {
                    if !self.within_unfold_budget(a) || !self.within_unfold_budget(b) {
                        self.report_too_complex(span);
                        return;
                    }
                    let unfold = |ty: &Ty| matches!(ty, Ty::Rec(..)).then(|| ty.unfold_head());
                    let (a_open, b_open) = (unfold(a), unfold(b));
                    self.unify_ty(
                        a_open.as_ref().unwrap_or(a),
                        b_open.as_ref().unwrap_or(b),
                        span,
                    );
                }
            }
            (Ty::Int, Ty::Int)
            | (Ty::Float, Ty::Float)
            | (Ty::Str, Ty::Str)
            | (Ty::Bool, Ty::Bool)
            | (Ty::Unit, Ty::Unit) => {}
            (Ty::Foreign(x), Ty::Foreign(y)) if x == y => {}
            (Ty::Func(a_args, a_ret), Ty::Func(b_args, b_ret)) => {
                if a_args.len() != b_args.len() {
                    let failure = UnifyFailure::Arity {
                        a: a.clone(),
                        b: b.clone(),
                    };
                    self.raise(span, failure);
                    return;
                }
                for (x, y) in a_args.iter().zip(b_args) {
                    self.unify_ty(y, x, span);
                }
                self.unify_ty(a_ret, b_ret, span);
            }
            (Ty::Record(a_row), Ty::Record(b_row)) => {
                self.unify_row(a_row, b_row, span, RowKind::Record);
            }
            (Ty::Variant(a_row), Ty::Variant(b_row)) => {
                self.unify_row(a_row, b_row, span, RowKind::Variant);
            }
            _ => {
                let failure = UnifyFailure::Mismatch {
                    a: a.clone(),
                    b: b.clone(),
                };
                self.raise(span, failure);
            }
        }
    }

    pub(super) fn report_too_complex(&mut self, span: Span) {
        if !self.too_complex {
            self.too_complex = true;
            self.raise(span, UnifyFailure::TooComplex);
        }
    }

    /// Unify where a side is a receiver variable. It is never bound: against a
    /// plain variable the plain one is bound to it (left to the caller), and
    /// against any other type its record is unified instead. Whether the pair
    /// is settled here.
    pub(super) fn unify_selves(&mut self, a: &Ty, b: &Ty, span: Span) -> bool {
        if self.self_defs.is_empty() {
            return false;
        }
        let shared_def = |ty: &Ty| match ty {
            Ty::Var(v) => self.self_defs.get(v).cloned(),
            _ => None,
        };
        let (a_def, b_def) = (shared_def(a), shared_def(b));
        match (a_def, b_def) {
            (None, None) => false,
            (Some(_), Some(_)) if a == b => true,
            (Some(def), None) if !matches!(b, Ty::Var(_)) => {
                self.unify_through(a, b, &def, b, span);
                true
            }
            (None, Some(def)) if !matches!(a, Ty::Var(_)) => {
                self.unify_through(a, b, a, &def, span);
                true
            }
            (Some(a_def), Some(b_def)) => {
                self.unify_through(a, b, &a_def, &b_def, span);
                true
            }
            _ => false,
        }
    }

    pub(super) fn unify_through(&mut self, a: &Ty, b: &Ty, left: &Ty, right: &Ty, span: Span) {
        if self.assumed.len() > MAX_UNFOLDINGS_PER_UNIFY {
            self.report_too_complex(span);
        } else if self.assumed.insert(pair_hash(a, b), a, b) {
            self.unify_ty(left, right, span);
        }
    }

    /// Unify a field's types. A list element carries where it was written, so
    /// a clash inside it is reported there, with a note at the use.
    pub(super) fn unify_element(&mut self, a: &Ty, b: &Ty, origin: Option<Span>, span: Span) {
        let first = self.settled;
        self.unify_ty(a, b, span);
        self.settled = self.raised.len();
        let Some(element) = origin.filter(|o| *o != span && !o.in_prelude()) else {
            return;
        };
        for raised in &mut self.raised[first..] {
            raised.element.get_or_insert((span, element));
        }
    }

    pub(super) fn spend_knot(&mut self) -> Option<()> {
        self.knots.spend()
    }

    /// `x = t` where `t` mentions `x`: the recursive type `μv. t[x := v]`, if
    /// every mention is guarded (see [`Guard`]).
    pub(super) fn tie_ty_knot(&mut self, x: TypeVar, t: &Ty) -> Option<Ty> {
        self.spend_knot()?;
        let binder = self.fresh_id();
        let body = plug(
            t,
            &Hole::Ty(x),
            &Ty::Var(binder),
            Guard::default(),
            &mut Vec::new(),
        );
        (!occurs(x, &body)).then(|| Ty::Rec(binder, Arc::new(body)))
    }

    /// `x = row` where `row` mentions `x`. Allowed only when every mention is
    /// the same `kind` type, `[x]` or `[l: t | x]` (and likewise for records),
    /// guarded (see [`Guard`]): that type is then `row` behind the prefix, so
    /// it is the recursive type `μv. [prefix | row[mention := v]]`. `x` becomes
    /// `row` with that type in place of the mentions.
    pub(super) fn tie_row_knot(&mut self, x: TypeVar, kind: RowKind, row: &Row) -> Option<Row> {
        self.spend_knot()?;
        let under_tag = match kind {
            RowKind::Variant => Guard::default().tag(),
            RowKind::Record => Guard::default().field(),
        };
        let mention = find_mention(row, x, kind, under_tag, &mut Vec::new())?;
        let hole = Hole::Mention(kind, mention.clone());
        let binder = self.fresh_id();
        let inner = plug_row(row, &hole, &Ty::Var(binder), under_tag, &mut Vec::new());
        if occurs_row(x, &inner) {
            return None;
        }
        let rec = Ty::Rec(binder, Arc::new(kind.wrap(replace_tail(&mention, inner))));
        if occurs(x, &rec) {
            return None;
        }
        Some(plug_row(row, &hole, &rec, under_tag, &mut Vec::new()))
    }
}
