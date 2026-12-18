//! Unifying two rows: entries of uncertain presence, the labels a row lacks, and the cuts that
//! break a row's cycle.

use super::constrain::never_meets;
use super::resolve::{head, occurs_deep, resolve, resolve_row, resolve_spine};
use super::{
    Caches, Forced, ForcedAbsent, Peel, RowKind, Spent, Unifier, UnifyFailure, check_row_binding,
    front, heads_clash, origin_at, raise, report_too_complex,
};
use crate::budget::Budget;
use crate::span::Span;
use crate::subst::store::Store;
use crate::types::kinds::is_list_tag;
use crate::types::ty::{ABSENT, PRESENT, Row, Ty, TypeVar};
use std::collections::BTreeSet;
use std::ops::Deref;
use std::rc::Rc;
use std::sync::Arc;

impl Unifier {
    /// `x` would sit inside the row it is bound to. Decide absent every entry
    /// on a path from the row to `x` whose presence is undecided and whose rest
    /// lacks its label; returns whether any was.
    pub(super) fn cut_row_cycle(&mut self, x: TypeVar, row: &Row, span: Span) -> bool {
        let mut cuts = Vec::new();
        row_cuts(
            &self.store,
            &self.caches,
            x,
            &resolve_row(&self.store, &self.caches, row),
            &mut cuts,
        );
        let cut = !cuts.is_empty();
        for (pres, label) in cuts {
            self.report.forced_absent.push(ForcedAbsent {
                label,
                span,
                why: Forced::Cycle,
            });
            self.bind_var(pres, ABSENT);
        }
        cut
    }

    pub fn unify_row(&mut self, a: &Row, b: &Row, span: Span, kind: RowKind) {
        match peel(&self.store, &self.caches, a) {
            Peel::Done => {}
            Peel::Bound(row) => return self.unify_row(&row, b, span, kind),
            Peel::Rest(row) => return self.unify_row(row, b, span, kind),
            Peel::Present(row) => return self.unify_row(&row, b, span, kind),
        }
        match peel(&self.store, &self.caches, b) {
            Peel::Done => {}
            Peel::Bound(row) => return self.unify_row(a, &row, span, kind),
            Peel::Rest(row) => return self.unify_row(a, row, span, kind),
            Peel::Present(row) => return self.unify_row(a, &row, span, kind),
        }
        match (a, b) {
            (Row::Empty, Row::Empty) => {}
            (Row::Var(x), Row::Var(y)) if x == y => {}
            (Row::Var(x), other) | (other, Row::Var(x)) => {
                let mut settled = None;
                if let Some(banned) = self.store.lacks.get(x).cloned() {
                    if let Some(label) = self.lack(other, &banned) {
                        let failure = UnifyFailure::HiddenLabel {
                            forced: self
                                .report
                                .forced_absent
                                .iter()
                                .position(|f| f.label == label),
                            label,
                        };
                        raise(&mut self.report, self.store.mark(), span, failure);
                    }
                    // `lack` made entries absent, so they are no part of the row bound.
                    if !matches!(other, Row::Var(_) | Row::Empty) {
                        settled = Some(resolve_spine(&self.store, &self.caches, other));
                    }
                }
                if matches!(&settled, Some(Row::Var(y)) if y == x) {
                    return;
                }
                let other = settled.as_ref().unwrap_or(other);
                if self.spend_on_row(other, &Budget::for_unfolding()).is_none() {
                    report_too_complex(&mut self.report, self.store.mark(), span);
                    return;
                }
                let bound = if !self.occurs_row_deep(*x, other) {
                    other.clone()
                } else if let Some(rec) =
                    self.tie_row_knot(*x, kind, &resolve_row(&self.store, &self.caches, other))
                {
                    if self.spend_on_row(&rec, &Budget::for_unfolding()).is_none() {
                        report_too_complex(&mut self.report, self.store.mark(), span);
                        return;
                    }
                    rec
                } else if self.cut_row_cycle(*x, other, span) && !self.occurs_row_deep(*x, other) {
                    other.clone()
                } else {
                    raise(
                        &mut self.report,
                        self.store.mark(),
                        span,
                        UnifyFailure::RowCycle(kind),
                    );
                    return;
                };
                let bound = Rc::new(bound);
                check_row_binding(&self.quantified, *x);
                self.store.bind_row(*x, bound.clone());
                if let Some(kinds) = self.store.take_row_kinds(x) {
                    for kind_to_check in kinds.iter() {
                        let mut seen = Vec::new();
                        self.report.sort_site = Some((span, None));
                        let verdict = self.constrain_row(
                            &bound,
                            kind_to_check,
                            &mut seen,
                            matches!(kind, RowKind::Record).then_some(&*bound),
                        );
                        self.report.sort_site = None;
                        if let Err(violation) = verdict {
                            let whole = kind.wrap(Row::clone(&bound));
                            let failure = UnifyFailure::Violation {
                                violation,
                                whole: whole.clone(),
                            };
                            raise(&mut self.report, self.store.mark(), span, failure);
                            break;
                        }
                    }
                }
            }
            (
                Row::Maybe {
                    label,
                    pres,
                    field,
                    method,
                    rest,
                },
                _,
            ) => match front(b, label) {
                Some((b_pres, b_field, b_method, b_rest)) => {
                    let pres_ty = Ty::Var(*pres);
                    if self.must_be_absent(label, &pres_ty, field, rest, &b_pres, b_field, b_rest) {
                        self.settle_absent(label, (&pres_ty, field), (&b_pres, b_field), span);
                    } else {
                        self.unify_presence(&pres_ty, &b_pres, span);
                        self.unify_method(label, method, b_method, span);
                        self.unify_ty(field, b_field, span);
                    }
                    self.unify_row(rest, b_rest, span, kind);
                }
                None => match self.surface_bounded(label, b, true, span) {
                    Err(Spent) => {}
                    Ok(Some((b_pres, b_field, b_method, b_rest))) => {
                        let pres_ty = Ty::Var(*pres);
                        if self.must_be_absent(
                            label, &pres_ty, field, rest, &b_pres, &b_field, &b_rest,
                        ) {
                            self.settle_absent(label, (&pres_ty, field), (&b_pres, &b_field), span);
                        } else {
                            self.unify_presence(&pres_ty, &b_pres, span);
                            self.unify_method(label, method, &b_method, span);
                            self.unify_ty(field, &b_field, span);
                        }
                        self.unify_row(rest, &b_rest, span, kind);
                    }
                    Ok(None) => {
                        self.unify_presence(&Ty::Var(*pres), &ABSENT, span);
                        self.unify_row(rest, b, span, kind);
                    }
                },
            },
            (
                Row::Extend {
                    label,
                    field,
                    method,
                    at,
                    rest,
                },
                _,
            ) => match front(b, label) {
                Some((b_pres, b_field, b_method, b_rest)) => {
                    self.unify_presence(&PRESENT, &b_pres, span);
                    self.unify_method(label, method, b_method, span);
                    let origin = at.0.or_else(|| origin_at(b, label));
                    self.unify_element(field, b_field, origin, span);
                    self.unify_row(rest, b_rest, span, kind);
                }
                None => match self.surface_bounded(label, b, false, span) {
                    Err(Spent) => {}
                    Ok(Some((b_pres, b_field, b_method, b_rest))) => {
                        self.unify_presence(&PRESENT, &b_pres, span);
                        self.unify_method(label, method, &b_method, span);
                        self.unify_element(field, &b_field, at.0, span);
                        self.unify_row(rest, &b_rest, span, kind);
                    }
                    Ok(None) => {
                        let failure = UnifyFailure::Unexpected {
                            kind,
                            label: label.clone(),
                            rows: [a.clone(), b.clone()],
                        };
                        raise(&mut self.report, self.store.mark(), span, failure);
                    }
                },
            },
            (Row::Empty, Row::Maybe { pres, rest, .. }) => {
                self.unify_presence(&Ty::Var(*pres), &ABSENT, span);
                self.unify_row(&Row::Empty, rest, span, kind);
            }
            (Row::Empty, Row::Extend { label, .. }) => {
                let failure = UnifyFailure::Missing {
                    kind,
                    label: label.clone(),
                    rows: [a.clone(), b.clone()],
                };
                raise(&mut self.report, self.store.mark(), span, failure);
            }
        }
    }

    /// [`Self::surface`] on a row that is within [`crate::budget::MAX_UNFOLDED_TERMS`], for
    /// surfacing resolves the whole row.
    pub(super) fn surface_bounded(
        &mut self,
        label: &str,
        row: &Row,
        optional: bool,
        span: Span,
    ) -> Result<Option<(Ty, Ty, Ty, Row)>, Spent> {
        if self.spend_on_row(row, &Budget::for_unfolding()).is_none() {
            report_too_complex(&mut self.report, self.store.mark(), span);
            return Err(Spent);
        }
        Ok(self.surface(label, row, optional))
    }

    /// Surface `label` in `row`, returning whether it is present, its field
    /// type, and the row without it. An open row (ending in a row variable) is
    /// grown with a fresh field, present unless `optional`; a closed row
    /// missing the label yields `None`. Fields ahead of `label` keep their
    /// position and their presence. The recursion is as deep as the row is
    /// long, which [`crate::budget::MAX_TYPE_TERMS`] caps: every row grows by one inferred
    /// expression at a time and each is checked.
    pub(super) fn surface(
        &mut self,
        label: &str,
        row: &Row,
        optional: bool,
    ) -> Option<(Ty, Ty, Ty, Row)> {
        let resolved = resolve_spine(&self.store, &self.caches, row);
        self.surface_resolved(label, resolved, optional)
    }

    /// [`Self::surface`] on a row already resolved, which its tail is too, so
    /// the walk down it resolves nothing again.
    pub(super) fn surface_resolved(
        &mut self,
        label: &str,
        row: Row,
        optional: bool,
    ) -> Option<(Ty, Ty, Ty, Row)> {
        match row {
            Row::Empty => None,
            Row::Extend {
                label: l2,
                field,
                method,
                at,
                rest,
            } => {
                if l2 == label {
                    Some((
                        PRESENT,
                        Arc::unwrap_or_clone(field),
                        Arc::unwrap_or_clone(method),
                        Arc::unwrap_or_clone(rest),
                    ))
                } else {
                    let (p, f, m, r) =
                        self.surface_resolved(label, Arc::unwrap_or_clone(rest), optional)?;
                    Some((
                        p,
                        f,
                        m,
                        Row::Extend {
                            label: l2,
                            field,
                            method,
                            at,
                            rest: Arc::new(r),
                        },
                    ))
                }
            }
            Row::Maybe {
                label: l2,
                pres,
                field,
                method,
                rest,
            } => {
                if l2 == label {
                    Some((
                        Ty::Var(pres),
                        Arc::unwrap_or_clone(field),
                        Arc::unwrap_or_clone(method),
                        Arc::unwrap_or_clone(rest),
                    ))
                } else {
                    let (p, f, m, r) =
                        self.surface_resolved(label, Arc::unwrap_or_clone(rest), optional)?;
                    Some((
                        p,
                        f,
                        m,
                        Row::Maybe {
                            label: l2,
                            pres,
                            field,
                            method,
                            rest: Arc::new(r),
                        },
                    ))
                }
            }
            Row::Var(v) => {
                let mut banned = self.store.lacks.get(&v).cloned().unwrap_or_default();
                if banned.contains(label) {
                    return None;
                }
                let kinds = self.store.row_kinds.get(&v).copied().unwrap_or_default();
                if kinds.appendable() && !is_list_tag(label) {
                    return None;
                }
                let field = self.fresh();
                let rest = self.fresh_row();
                if let Some(origin) = self.origins.get(&v).copied()
                    && let Row::Var(r) = &rest
                {
                    self.origins.insert(*r, origin);
                }
                let method = self.fresh();
                banned.insert(label.to_string());
                self.lack(&rest, &banned);
                if let (Ty::Var(f), Row::Var(r)) = (&field, &rest) {
                    self.store.set_kinds(*f, kinds.for_fields());
                    self.store.set_row_kinds(*r, kinds);
                }
                let (pres, grown) = if optional {
                    let pres = self.fresh_id();
                    (
                        Ty::Var(pres),
                        Row::Maybe {
                            label: label.to_string(),
                            pres,
                            field: Arc::new(field.clone()),
                            method: Arc::new(method.clone()),
                            rest: Arc::new(rest.clone()),
                        },
                    )
                } else {
                    (
                        PRESENT,
                        Row::Extend {
                            at: Default::default(),
                            label: label.to_string(),
                            field: Arc::new(field.clone()),
                            method: Arc::new(method.clone()),
                            rest: Arc::new(rest.clone()),
                        },
                    )
                };
                check_row_binding(&self.quantified, v);
                self.store.bind_row(v, Rc::new(grown));
                Some((pres, field, method, rest))
            }
        }
    }

    /// Make two method flags agree: a variable takes the other side, and a
    /// field cannot be a method in one record and a plain value in the other.
    pub fn unify_method(&mut self, label: &str, a: &Ty, b: &Ty, span: Span) {
        let (a, b) = (
            resolve(&self.store, &self.caches, a),
            resolve(&self.store, &self.caches, b),
        );
        match (&a, &b) {
            _ if a == b => {}
            (Ty::Var(v), other) | (other, Ty::Var(v)) => {
                self.bind_var(*v, other.clone());
            }
            _ => {
                let failure = UnifyFailure::MethodFlag {
                    label: label.to_string(),
                };
                raise(&mut self.report, self.store.mark(), span, failure);
            }
        }
    }

    /// Whether two entries of `label` whose presences are both still open can
    /// only be absent: their field types have different heads, so a present
    /// entry would need two types that never unify, and an absent entry is no
    /// field because each rest lacks the label. Field types that could still
    /// become the same are unified as before.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn must_be_absent(
        &self,
        label: &str,
        a_pres: &Ty,
        a_field: &Ty,
        a_rest: &Row,
        b_pres: &Ty,
        b_field: &Ty,
        b_rest: &Row,
    ) -> bool {
        matches!(head(&self.store, a_pres).deref(), Ty::Var(_))
            && matches!(head(&self.store, b_pres).deref(), Ty::Var(_))
            && fields_clash(&self.store, &self.caches, a_field, b_field)
            && row_lacks(&self.store, &self.caches, a_rest, label)
            && row_lacks(&self.store, &self.caches, b_rest, label)
    }

    /// Join two open presences and decide them absent, remembering why for a
    /// later use of the field.
    pub(super) fn settle_absent(
        &mut self,
        label: &str,
        (a_pres, a_field): (&Ty, &Ty),
        (b_pres, b_field): (&Ty, &Ty),
        span: Span,
    ) {
        let (a, b) = (self.shown(a_field), self.shown(b_field));
        self.report.forced_absent.push(ForcedAbsent {
            label: label.to_string(),
            span,
            why: Forced::Clash { a, b },
        });
        self.unify_presence(a_pres, b_pres, span);
        if let Ty::Var(pres) = resolve(&self.store, &self.caches, a_pres) {
            self.bind_var(pres, ABSENT);
        }
    }

    /// Make two presences agree: a variable takes the other side, and a field
    /// cannot be both there and not.
    pub(super) fn unify_presence(&mut self, a: &Ty, b: &Ty, span: Span) {
        let (a, b) = (
            resolve(&self.store, &self.caches, a),
            resolve(&self.store, &self.caches, b),
        );
        match (&a, &b) {
            _ if a == b => {}
            (Ty::Var(v), other) | (other, Ty::Var(v)) => {
                self.bind_var(*v, other.clone());
            }
            _ => raise(
                &mut self.report,
                self.store.mark(),
                span,
                UnifyFailure::Presence,
            ),
        }
    }

    /// Record that `row` may never gain `labels`: pin them on its tail
    /// variable. A label `row` already has makes this impossible, and is
    /// returned.
    pub fn lack(&mut self, row: &Row, labels: &BTreeSet<String>) -> Option<String> {
        let resolved = resolve_spine(&self.store, &self.caches, row);
        self.lack_resolved(resolved, labels)
    }

    /// [`Self::lack`] on a row already resolved, which its tail is too.
    pub(super) fn lack_resolved(&mut self, row: Row, labels: &BTreeSet<String>) -> Option<String> {
        match row {
            Row::Empty => None,
            Row::Var(v) => {
                if !labels.is_empty() {
                    let mut banned = self.store.lacks.get(&v).cloned().unwrap_or_default();
                    banned.extend(labels.iter().cloned());
                    self.store.ban_labels(v, banned);
                }
                None
            }
            Row::Extend { label, rest, .. } => {
                if labels.contains(&label) {
                    Some(label)
                } else {
                    self.lack_resolved(Arc::unwrap_or_clone(rest), labels)
                }
            }
            Row::Maybe {
                label, pres, rest, ..
            } => {
                if labels.contains(&label) {
                    self.bind_var(pres, ABSENT);
                }
                self.lack_resolved(Arc::unwrap_or_clone(rest), labels)
            }
        }
    }
}

pub(super) fn row_cuts(
    store: &Store,
    caches: &Caches,
    x: TypeVar,
    row: &Row,
    out: &mut Vec<(TypeVar, String)>,
) {
    let mut row = row;
    loop {
        match row {
            Row::Empty | Row::Var(_) => return,
            Row::Extend { field, rest, .. } => {
                ty_cuts(store, caches, x, field, out);
                row = rest;
            }
            Row::Maybe {
                pres,
                label,
                field,
                rest,
                ..
            } => {
                match resolve(store, caches, &Ty::Var(*pres)) {
                    Ty::Var(root) => {
                        if occurs_deep(store, caches, x, field)
                            && row_lacks(store, caches, rest, label)
                        {
                            out.push((root, label.clone()));
                        }
                        ty_cuts(store, caches, x, field, out);
                    }
                    settled if settled != ABSENT => ty_cuts(store, caches, x, field, out),
                    _ => {}
                }
                row = rest;
            }
        }
    }
}

pub(super) fn ty_cuts(
    store: &Store,
    caches: &Caches,
    x: TypeVar,
    ty: &Ty,
    out: &mut Vec<(TypeVar, String)>,
) {
    match ty {
        Ty::Func(args, ret) => {
            for t in args.iter().chain([&**ret]) {
                ty_cuts(store, caches, x, t, out);
            }
        }
        Ty::Record(row) | Ty::Variant(row) => row_cuts(store, caches, x, row, out),
        Ty::Rec(_, body) => ty_cuts(store, caches, x, body, out),
        _ => {}
    }
}

/// What stands between `row` and its first field: a row variable bound to
/// a row, a field known to be absent, or a field known to be present.
pub(super) fn peel<'r>(store: &Store, caches: &Caches, row: &'r Row) -> Peel<'r> {
    match row {
        Row::Var(v) => store
            .row_subst
            .get(v)
            .cloned()
            .map_or(Peel::Done, Peel::Bound),
        Row::Maybe {
            label,
            pres,
            field,
            method,
            rest,
        } => match resolve(store, caches, &Ty::Var(*pres)) {
            absent if absent == ABSENT => Peel::Rest(rest),
            present if present == PRESENT => Peel::Present(Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: field.clone(),
                method: method.clone(),
                rest: rest.clone(),
            }),
            _ => Peel::Done,
        },
        _ => Peel::Done,
    }
}

/// Whether no substitution makes two field types equal, by their heads or
/// by a variable's constraints a scalar cannot meet (a numeral's type is not
/// a `String`).
pub(super) fn fields_clash(store: &Store, caches: &Caches, a: &Ty, b: &Ty) -> bool {
    let (a, b) = (head(store, a), head(store, b));
    match (&*a, &*b) {
        (Ty::Var(v), Ty::Var(w)) => match (store.kinds.get(v), store.kinds.get(w)) {
            (Some(x), Some(y)) if v != w => {
                let mut joined = *x;
                for kind in y.iter() {
                    joined = joined.with(kind);
                }
                joined.conflicts()
            }
            _ => false,
        },
        (Ty::Var(v), t) | (t, Ty::Var(v)) => store
            .kinds
            .get(v)
            .is_some_and(|kinds| kinds.iter().any(|kind| never_meets(store, caches, t, kind))),
        (x, y) => heads_clash(x, y),
    }
}

/// Whether `row` has no field `label`, by a closed end or by a row
/// variable that never gains it.
pub(super) fn row_lacks(store: &Store, caches: &Caches, row: &Row, label: &str) -> bool {
    match resolve_spine(store, caches, row) {
        Row::Empty => true,
        Row::Var(v) => store
            .lacks
            .get(&v)
            .is_some_and(|banned| banned.contains(label)),
        Row::Extend { label: l, rest, .. } | Row::Maybe { label: l, rest, .. } => {
            l != label && row_lacks(store, caches, &rest, label)
        }
    }
}
