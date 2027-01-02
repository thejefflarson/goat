//! Unifying two types: the bridge to the plain unifier, the steps it leaves to this one, and
//! the knots that tie a recursive type.

use super::FoldHasher;
use super::classify::{escape_reason, escape_reason_ty};
use super::resolve::{head, occurs_deep, resolve, self_def, shown};
use super::rows::fields_clash;
use super::{
    Forced, ForcedAbsent, Hole, RowKind, Unifier, UnifyFailure, check_binding, check_row_binding,
    pair_hash, raise, report_too_complex, spend_on_row, spend_on_ty,
};
use crate::budget::{Budget, MAX_TYPE_TERMS, MAX_UNFOLDINGS_PER_UNIFY};
use crate::plain::{self, Assume, Outside};
use crate::span::Span;
use crate::subst::store::Store;
use crate::types::kinds::Offender;
use crate::types::ty::{Origin, Row, Ty, TypeVar};
use std::collections::HashMap;
use std::hash::BuildHasherDefault;
use std::rc::Rc;
use std::sync::Arc;

/// How deep [`plain::unify_plain`] recurses before it hands the pair to the rest of the
/// unifier, which then starts it afresh.
const PLAIN_FUEL: u32 = 256;

/// The unifier as [`plain::Outside`] sees it: the store lives in the plain unifier's hands, so a
/// step reads the other parts beside it, and one that unifies afresh puts it back for the call.
struct Rest<'u> {
    unifier: &'u mut Unifier,
    span: Span,
}

impl Rest<'_> {
    fn raise(&mut self, store: &Store, failure: UnifyFailure) {
        raise(&mut self.unifier.report, store.mark(), self.span, failure);
    }

    /// Runs `f` on the unifier with `store` put back in it, for a step that unifies afresh.
    fn with<T>(&mut self, store: &mut Store, f: impl FnOnce(&mut Unifier) -> T) -> T {
        std::mem::swap(&mut self.unifier.store, store);
        let result = f(self.unifier);
        std::mem::swap(&mut self.unifier.store, store);
        result
    }
}

// The plain unifier recurses once per level of a type, so a method inlined into it adds that
// method's locals to every level. The ones that do real work stay out of line.
impl Outside for Rest<'_> {
    #[inline(never)]
    fn within_budget(&mut self, store: &mut Store, ty: &Ty) -> bool {
        spend_on_ty(store, &self.unifier.caches, ty, &Budget::for_unfolding()).is_some()
    }

    #[inline(never)]
    fn binding(&mut self, store: &Store, var: TypeVar, ty: &Ty) {
        check_binding(&self.unifier.quantified, store, var, ty);
    }

    fn row_binding(&mut self, var: TypeVar) {
        check_row_binding(&self.unifier.quantified, var);
    }

    fn note_bound(&mut self, var: TypeVar) {
        self.unifier.bound.push(var);
    }

    #[inline(never)]
    fn too_complex(&mut self, store: &mut Store) {
        report_too_complex(&mut self.unifier.report, store.mark(), self.span);
    }

    #[inline(never)]
    fn clash(&mut self, store: &mut Store, a: &Ty, b: &Ty) {
        let failure = UnifyFailure::Mismatch {
            a: a.clone(),
            b: b.clone(),
        };
        self.raise(store, failure);
    }

    #[inline(never)]
    fn not_number(&mut self, store: &mut Store, t: &Ty, found_is_number: bool) {
        let failure = UnifyFailure::NotNumber {
            ty: t.clone(),
            found_is_number,
        };
        self.raise(store, failure);
    }

    #[inline(never)]
    fn method_flag(&mut self, store: &mut Store, label: &str) {
        let failure = UnifyFailure::MethodFlag {
            label: label.to_string(),
        };
        self.raise(store, failure);
    }

    #[inline(never)]
    fn arity(&mut self, store: &mut Store, a: &Ty, b: &Ty) {
        let failure = UnifyFailure::Arity {
            a: a.clone(),
            b: b.clone(),
        };
        self.raise(store, failure);
    }

    #[inline(never)]
    fn unexpected_label(
        &mut self,
        store: &mut Store,
        label: &str,
        a: &Row,
        b: &Row,
        kind: RowKind,
    ) {
        let failure = UnifyFailure::Unexpected {
            kind,
            label: label.to_string(),
            rows: [a.clone(), b.clone()],
        };
        self.raise(store, failure);
    }

    #[inline(never)]
    fn missing_label(&mut self, store: &mut Store, label: &str, a: &Row, b: &Row, kind: RowKind) {
        let failure = UnifyFailure::Missing {
            kind,
            label: label.to_string(),
            rows: [a.clone(), b.clone()],
        };
        self.raise(store, failure);
    }

    #[inline(never)]
    fn within_row_budget(&mut self, store: &mut Store, row: &Row) -> bool {
        spend_on_row(store, &self.unifier.caches, row, &Budget::for_unfolding()).is_some()
    }

    #[inline(never)]
    fn fields_clash(&mut self, store: &mut Store, a: &Ty, b: &Ty) -> bool {
        fields_clash(store, &self.unifier.caches, a, b)
    }

    #[inline(never)]
    fn forced_absent(&mut self, store: &mut Store, label: &str, a: &Ty, b: &Ty) {
        let caches = &self.unifier.caches;
        let why = Forced::Clash {
            a: shown(store, caches, a),
            b: shown(store, caches, b),
        };
        self.unifier.report.forced_absent.push(ForcedAbsent {
            label: label.to_string(),
            span: self.span,
            why,
        });
    }

    fn entry_start(&mut self) -> usize {
        self.unifier.report.settled
    }

    #[inline(never)]
    fn entry_done(&mut self, start: usize, a: &Origin, b: &Origin) {
        let (span, report) = (self.span, &mut self.unifier.report);
        report.settled = report.raised.len();
        let Some(element) = a.0.or(b.0).filter(|o| *o != span && !o.in_prelude()) else {
            return;
        };
        for raised in &mut report.raised[start..] {
            raised.element.get_or_insert((span, element));
        }
    }

    #[inline(never)]
    fn escape_row(&mut self, store: &mut Store, a: &Row, b: &Row, kind: RowKind) {
        if cfg!(debug_assertions) {
            let why = escape_reason(store, &self.unifier.caches, a, b);
            self.unifier.stats.row_escaped(why);
        }
        let span = self.span;
        self.with(store, |u| u.unify_row(a, b, span, kind));
    }

    fn surfaced(&mut self, grown: TypeVar, first: TypeVar) {
        self.unifier.note_surfaced(grown, first);
    }

    fn note_rows(&mut self, plain: bool) {
        self.unifier.stats.rows_finished(plain);
    }

    #[inline(never)]
    fn assume(&mut self, a: &Ty, b: &Ty) -> Assume {
        let assumed = &mut self.unifier.run.assumed;
        if a == b {
            Assume::Same
        } else if assumed.len() > MAX_UNFOLDINGS_PER_UNIFY {
            Assume::TooMany
        } else if assumed.insert(pair_hash(a, b), a, b) {
            Assume::New
        } else {
            Assume::Hit
        }
    }

    #[inline(never)]
    fn escape(&mut self, store: &mut Store, a: &Ty, b: &Ty) {
        if cfg!(debug_assertions) {
            let why = escape_reason_ty(store, a, b);
            self.unifier.stats.row_escaped(why);
        }
        let span = self.span;
        self.with(store, |u| u.unify_node(a, b, span));
    }
}

/// Where a mention sits, as the cycle through it would see it. A cycle is
/// guarded when it passes through a variant payload, or through both a record
/// field and a function type (parameter or result).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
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

/// The parts plugged so far. A type can be written out to millions of times its parts, so past
/// [`MAX_TYPE_TERMS`] a part shared in the input is plugged once and stays shared. Before
/// that each mention is rebuilt: instantiating takes a variable for each distinct body, so
/// sharing changes the numbers of the variables that follow.
#[derive(Default)]
pub struct Plugged {
    count: usize,
    shared: HashMap<(*const Ty, Guard), Arc<Ty>, BuildHasherDefault<FoldHasher>>,
}

/// Replace the mentions of `hole` in `ty` with `with`, but only the guarded
/// ones (see [`Guard`]); `at` says where `ty` already sits and `bound` which
/// recursive types enclose it. A mention left behind is a cycle that is not
/// guarded.
pub fn plug<'a>(
    ty: &'a Ty,
    hole: &Hole,
    with: &Ty,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
    done: &mut Plugged,
) -> Ty {
    if at.guarded()
        && (matches!(ty, Ty::Var(v) if *hole == Hole::Ty(*v)) || is_mention(ty, hole, bound))
    {
        return with.clone();
    }
    match ty {
        Ty::Func(args, ret) => Ty::Func(
            args.iter()
                .map(|a| plug(a, hole, with, at.func(), bound, done))
                .collect(),
            plug_part(ret, hole, with, at.func(), bound, done),
        ),
        Ty::Record(row) => Ty::Record(plug_row(row, hole, with, at.field(), bound, done)),
        Ty::Variant(row) => Ty::Variant(plug_row(row, hole, with, at.tag(), bound, done)),
        Ty::Rec(binder, body) => {
            bound.push(ty);
            let body = plug_part(body, hole, with, at, bound, done);
            bound.pop();
            Ty::Rec(*binder, body)
        }
        other => other.clone(),
    }
}

/// [`plug`] on a shared part, by its address: the type being plugged holds it. Only the mention
/// of a row depends on the binders around it, so under binders such a part is plugged each time.
fn plug_part<'a>(
    part: &'a Arc<Ty>,
    hole: &Hole,
    with: &Ty,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
    done: &mut Plugged,
) -> Arc<Ty> {
    let sharable = bound.is_empty() || matches!(hole, Hole::Ty(_));
    let key = (Arc::as_ptr(part), at);
    if sharable && let Some(plugged) = done.shared.get(&key) {
        return Arc::clone(plugged);
    }
    done.count += 1;
    let plugged = Arc::new(plug(part, hole, with, at, bound, done));
    if sharable && done.count > MAX_TYPE_TERMS {
        done.shared.insert(key, Arc::clone(&plugged));
    }
    plugged
}

/// [`plug`] over the fields of a row, which already sit at `at`.
pub fn plug_row<'a>(
    row: &'a Row,
    hole: &Hole,
    with: &Ty,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
    done: &mut Plugged,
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
            field: plug_part(field, hole, with, at, bound, done),
            method: method.clone(),
            at: *origin,
            rest: Arc::new(plug_row(rest, hole, with, at, bound, done)),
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
            field: plug_part(field, hole, with, at, bound, done),
            method: method.clone(),
            rest: Arc::new(plug_row(rest, hole, with, at, bound, done)),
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
        self.stats.step();
        let mut store = std::mem::take(&mut self.store);
        let mut rest = Rest {
            unifier: self,
            span,
        };
        plain::unify_plain(&mut store, &mut rest, a, b, PLAIN_FUEL);
        self.store = store;
    }

    pub(crate) fn unify_node(&mut self, a: &Ty, b: &Ty, span: Span) {
        self.stats.step();
        let (a_held, b_held) = (head(&self.store, a), head(&self.store, b));
        let (mut a, mut b): (&Ty, &Ty) = (&a_held, &b_held);
        if self.unify_selves(a, b, span) {
            return;
        }
        // Between two variables the newer is bound to the older, so a variable
        // unified once per statement stays one link from its root.
        if self_def(&self.store, a).is_some()
            || matches!((a, b), (Ty::Var(x), Ty::Var(y)) if x < y && self_def(&self.store, b).is_none())
        {
            std::mem::swap(&mut a, &mut b);
        }
        match (a, b) {
            (Ty::Var(x), Ty::Var(y)) if x == y => {}
            (Ty::Var(x), Ty::Var(y)) if meet_at_float(&self.store, *x, *y) => {
                let quot_first = self.store.kinds_of(x).is_some_and(|k| k.is_quot());
                let (q, l) = if quot_first { (*x, *y) } else { (*y, *x) };
                self.unify_node(&Ty::Var(q), &Ty::Float, span);
                self.unify_node(&Ty::Var(l), &Ty::Float, span);
            }
            (Ty::Var(x), t) | (t, Ty::Var(x)) => {
                if !self.within_unfold_budget(t) {
                    report_too_complex(&mut self.report, self.store.mark(), span);
                    return;
                }
                let bound = if !occurs_deep(&self.store, &self.caches, *x, t) {
                    t.clone()
                } else if let Some(rec) =
                    self.tie_ty_knot(*x, &resolve(&self.store, &self.caches, t))
                {
                    if !self.within_unfold_budget(&rec) {
                        report_too_complex(&mut self.report, self.store.mark(), span);
                        return;
                    }
                    rec
                } else {
                    let failure = UnifyFailure::Cycle {
                        var: *x,
                        ty: t.clone(),
                    };
                    raise(&mut self.report, self.store.mark(), span, failure);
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
                        raise(&mut self.report, self.store.mark(), span, failure);
                    }
                    (verdict, _) => {
                        self.bind_var(*x, (*bound).clone());
                        self.bound.push(*x);
                        if let Err(violation) = verdict {
                            let failure = UnifyFailure::Violation {
                                violation,
                                whole: (*bound).clone(),
                            };
                            raise(&mut self.report, self.store.mark(), span, failure);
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
                if self.run.assumed.len() > MAX_UNFOLDINGS_PER_UNIFY {
                    report_too_complex(&mut self.report, self.store.mark(), span);
                    return;
                }
                if self.run.assumed.insert(pair_hash(a, b), a, b) {
                    if !self.within_unfold_budget(a) || !self.within_unfold_budget(b) {
                        report_too_complex(&mut self.report, self.store.mark(), span);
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
                    raise(&mut self.report, self.store.mark(), span, failure);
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
                raise(&mut self.report, self.store.mark(), span, failure);
            }
        }
    }

    /// Unify where a side is a receiver variable. It is never bound: against a
    /// plain variable the plain one is bound to it (left to the caller), and
    /// against any other type its record is unified instead. Whether the pair
    /// is settled here.
    pub(super) fn unify_selves(&mut self, a: &Ty, b: &Ty, span: Span) -> bool {
        if self.store.self_defs.is_empty() {
            return false;
        }
        let shared_def = |ty: &Ty| match ty {
            Ty::Var(v) => self.store.self_defs.get(v).cloned(),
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
        if self.run.assumed.len() > MAX_UNFOLDINGS_PER_UNIFY {
            report_too_complex(&mut self.report, self.store.mark(), span);
        } else if self.run.assumed.insert(pair_hash(a, b), a, b) {
            self.unify_ty(left, right, span);
        }
    }

    /// Unify a field's types. A list element carries where it was written, so
    /// a clash inside it is reported there, with a note at the use.
    pub(super) fn unify_element(&mut self, a: &Ty, b: &Ty, origin: Option<Span>, span: Span) {
        let first = self.report.settled;
        self.unify_ty(a, b, span);
        self.report.settled = self.report.raised.len();
        let Some(element) = origin.filter(|o| *o != span && !o.in_prelude()) else {
            return;
        };
        for raised in &mut self.report.raised[first..] {
            raised.element.get_or_insert((span, element));
        }
    }

    pub(super) fn spend_knot(&mut self) -> Option<()> {
        self.run.knots.spend()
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
            &mut Plugged::default(),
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
        let inner = plug_row(
            row,
            &hole,
            &Ty::Var(binder),
            under_tag,
            &mut Vec::new(),
            &mut Plugged::default(),
        );
        if occurs_row(x, &inner) {
            return None;
        }
        let rec = Ty::Rec(binder, Arc::new(kind.wrap(replace_tail(&mention, inner))));
        if occurs(x, &rec) {
            return None;
        }
        Some(plug_row(
            row,
            &hole,
            &rec,
            under_tag,
            &mut Vec::new(),
            &mut Plugged::default(),
        ))
    }
}

pub(super) fn meet_at_float(store: &Store, x: TypeVar, y: TypeVar) -> bool {
    let receiver = |v: TypeVar| self_def(store, &Ty::Var(v)).is_some();
    !receiver(x)
        && !receiver(y)
        && store
            .kinds_of(&x)
            .is_some_and(|k| k.meet_at_float(store.kinds_of(&y)))
}
