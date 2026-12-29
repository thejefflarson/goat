use super::bindings::{inference_order, is_method};
use super::diagnose::told_apart;
use super::{Inferer, Solver};
use crate::error::{ErrorKind, GoatError};
use crate::hir::{Expr, ExprKind, Span};
use crate::invariant::required;
use crate::lower::payload;
use crate::ty::{Group, METHOD, PLAIN, Row, Ty, TypeVar, field_of};
use goat_unify::rec;
use goat_unify::unifier::{Copied, Held};
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::Arc;

/// What [`unify_fields`] needs to know about a construction: the group and
/// tag built, the payload written and the payload wanted, the whole group
/// type, where each field was written, and how many errors preceded the
/// construction.
#[derive(Clone, Copy)]
pub(super) struct GroupedFields<'a> {
    pub group: &'a Group,
    pub tag: &'a str,
    pub given: &'a Row,
    pub wanted: &'a Row,
    pub whole: &'a Ty,
    pub spans: &'a [Span],
    pub since: usize,
    pub span: Span,
}

/// A record literal with methods, as [`tie_methods`] sees it: each field's
/// written value, its slot variable, its method flag and its inferred type,
/// and the receiver variable the methods call through.
#[derive(Clone, Copy)]
pub(super) struct MethodLiteral<'a> {
    pub fields: &'a [(String, Expr)],
    pub slots: &'a [Ty],
    pub flags: &'a [Ty],
    pub tys: &'a [Ty],
    pub receiver: TypeVar,
    pub span: Span,
}

impl Inferer {
    /// A record literal. Its methods share one receiver type, `self`: the
    /// record's fields and a row `ρ` for whatever a later extension adds. The
    /// literal is typed like a `letrec` over its fields, so a method that
    /// returns `{...self, …}` returns that same type, and the one recursive
    /// type has one shape however many methods there are (ADR 0034).
    pub(super) fn infer_record(&mut self, fields: &[(String, Expr)], span: Span) -> Ty {
        for (label, value) in fields {
            if let ExprKind::Func { params, .. } = &value.kind
                && !is_method(value)
            {
                let names = params.iter().map(|p| p.name.clone()).collect();
                self.solver.diag.plain_fns.insert(label.clone(), names);
            }
        }
        if !fields.iter().any(|(_, value)| is_method(value)) {
            let tys: Vec<Ty> = fields.iter().map(|(_, value)| self.infer(value)).collect();
            let row = fields
                .iter()
                .zip(tys)
                .rev()
                .fold(Row::Empty, |rest, ((label, _), field)| Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: Arc::new(field),
                    method: Arc::new(PLAIN),
                    rest: Arc::new(rest),
                });
            return Ty::Record(row);
        }
        let flags: Vec<Ty> = fields
            .iter()
            .map(|(_, value)| if is_method(value) { METHOD } else { PLAIN })
            .collect();
        let slots: Vec<Ty> = fields.iter().map(|_| self.solver.u.fresh()).collect();
        let tail = self.solver.u.fresh_row();
        let self_row = fields.iter().zip(&slots).zip(&flags).rev().fold(
            tail,
            |rest, (((label, _), slot), flag)| Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: Arc::new(slot.clone()),
                method: Arc::new(flag.clone()),
                rest: Arc::new(rest),
            },
        );
        let receiver = self.solver.u.fresh_id();
        self.solver
            .u
            .store
            .define_self(receiver, Rc::new(Ty::Record(self_row)));
        let mut tys = vec![Ty::Unit; fields.len()];
        for at in inference_order(fields) {
            let (value, slot) = (&fields[at].1, &slots[at]);
            if is_method(value) {
                self.methods.self_ty = Some(Ty::Var(receiver));
                tys[at] = self.infer(value);
                self.solver
                    .settle_updater(slot, &tys[at], receiver, value.span);
            } else {
                tys[at] = self.infer(value);
                self.solver.unify(slot, &tys[at], value.span);
            }
        }
        let literal = MethodLiteral {
            fields,
            slots: &slots,
            flags: &flags,
            tys: &tys,
            receiver,
            span,
        };
        let tied = self.solver.tie_methods(&literal);
        let row = fields.iter().zip(&flags).zip(tied).rev().fold(
            Row::Empty,
            |rest, (((label, _), flag), field)| Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: Arc::new(field),
                method: Arc::new(flag.clone()),
                rest: Arc::new(rest),
            },
        );
        Ty::Record(row)
    }

    /// `{...base, l: e}` updates a field `base` has, at that field's type, and
    /// adds one it lacks. When `base`'s row is not yet known, `l` is a
    /// presence-variable field in it (there or not, at `e`'s type) and a
    /// present one in the result, so the type is the same either way (ADR 0033).
    pub(super) fn infer_spread(&mut self, base: &Expr, fields: &[(String, Expr)]) -> Ty {
        let base_ty = self.infer(base);
        let receiver = match &*self.solver.u.head(&base_ty) {
            Ty::Var(var) if self.solver.u.store.self_defs.contains_key(var) => Some(*var),
            _ => None,
        };
        let tail = match self.solver.resolve_head(&base_ty) {
            Ty::Record(_) | Ty::Var(_) => {
                let tail = self.solver.u.fresh_row();
                self.solver
                    .unify(&base_ty, &Ty::Record(tail.clone()), base.span);
                tail
            }
            other => {
                let other = self.solver.diag.text(&other);
                self.solver.diag.errors.push(GoatError::new(
                    base.span,
                    format!("`...` copies a record, but this is `{other}`"),
                ));
                // A fresh row here would be tied to nothing, so a binding of the copy would
                // quantify it, and a held equation could later bind it.
                Row::Empty
            }
        };
        let field_tys: Vec<(&str, (Ty, Ty), Span)> = fields
            .iter()
            .map(|(label, value)| {
                let flag = if is_method(value) { METHOD } else { PLAIN };
                (label.as_str(), (self.infer(value), flag), value.span)
            })
            .collect();
        // Resolved after the fields are inferred: reading `base.l` in a field
        // grows `base`'s row with `l`, which the override then updates.
        let copied = match &base.kind {
            ExprKind::Var { name, .. } => Copied::Named(name.clone()),
            _ => Copied::Anonymous,
        };
        let mut row = self.solver.u.resolve_row(&tail);
        for (label, ty, span) in field_tys {
            row = self.solver.override_field(row, label, ty, span, &copied);
        }
        let copy = Ty::Record(row);
        match receiver {
            Some(var)
                if self.solver.u.store.self_defs.get(&var).is_some_and(|def| {
                    self.solver.u.resolve(def) == self.solver.u.resolve(&copy)
                }) =>
            {
                Ty::Var(var)
            }
            _ => copy,
        }
    }
}

/// `ty` with every part equal to the record type `receiver` replaced by the
/// variable `binder`.
pub(super) fn abstract_receiver(ty: &Ty, receiver: &Ty, binder: TypeVar) -> Ty {
    ty.replacing(&|part| (part == receiver).then_some(Ty::Var(binder)))
}

/// `row` without its first `n` fields.
pub(super) fn row_after(row: &Row, n: usize) -> Row {
    match row {
        Row::Extend { rest, .. } | Row::Maybe { rest, .. } if n > 0 => row_after(rest, n - 1),
        other => other.clone(),
    }
}

impl Solver {
    /// The `index`th field of `tag`'s payload in `ty`, if `ty` is already known
    /// to be built with that tag.
    pub(super) fn field_of_tag(&self, ty: &Ty, tag: &str, index: usize) -> Option<Ty> {
        let Ty::Variant(row) = self.resolve_head(ty).unfold_head() else {
            return None;
        };
        let Ty::Record(payload) = self.u.resolve(field_of(&row, tag)?) else {
            return None;
        };
        field_of(&payload, &payload::label(index)).cloned()
    }

    /// A tag of a declared group builds the group's whole closed type, so a
    /// `match` over it needs every tag and no annotation. For a group with
    /// parameters, `parts` holds the spans of the payload's two fields and the
    /// error count before the payload was inferred: a list's `Link(item, rest)`
    /// unifies each field where it was written.
    pub(super) fn construct_grouped(
        &mut self,
        group: &Group,
        tag: &str,
        payload: &Ty,
        parts: Option<(Vec<Span>, usize)>,
        span: Span,
    ) -> Ty {
        let binder = self.u.fresh_id();
        let args: Vec<TypeVar> = (0..group.params).map(|_| self.u.fresh_id()).collect();
        let whole = group.instantiate_with(binder, &args);
        if let Ty::Variant(row) = whole.unfold_head()
            && let Some(expected) = field_of(&row, tag)
        {
            match (payload, expected, parts) {
                (Ty::Record(given), Ty::Record(wanted), Some((spans, since))) => {
                    let fields = GroupedFields {
                        group,
                        tag,
                        given,
                        wanted,
                        whole: &whole,
                        spans: &spans,
                        since,
                        span,
                    };
                    self.unify_fields(&fields);
                }
                _ => self.unify(payload, expected, span),
            }
        }
        whole
    }

    /// A positional construction `Cons(item, rest)` of a group with parameters:
    /// each field is unified where it was written, and a field that holds the
    /// group itself must be the same group instance, so one value never mixes
    /// the types of its slots. The first item that differs from those before
    /// it is blamed, and a clash further along, which the same item caused, is
    /// dropped. Any other shape of payload is unified whole.
    pub(super) fn unify_fields(&mut self, fields: &GroupedFields) {
        let GroupedFields {
            group,
            tag,
            given,
            wanted,
            whole,
            spans,
            since,
            span,
        } = *fields;
        let pairs: Option<Vec<(&Ty, &Ty)>> = (0..spans.len())
            .map(|i| {
                let label = payload::label(i);
                Some((field_of(given, &label)?, field_of(wanted, &label)?))
            })
            .collect();
        let Some(pairs) = pairs.filter(|_| {
            given.fields().count() == spans.len() && wanted.fields().count() == spans.len()
        }) else {
            self.unify(
                &Ty::Record(given.clone()),
                &Ty::Record(wanted.clone()),
                spans.first().copied().unwrap_or(span),
            );
            return;
        };
        let slots = group.slots_of(tag);
        for (i, (have, want)) in pairs.into_iter().enumerate() {
            if want != whole {
                self.unify(have, want, spans[i]);
                continue;
            }
            let slot_pairs: Vec<(Ty, Ty)> = slots
                .iter()
                .filter_map(|j| {
                    let earlier = field_of(given, &payload::label(*j))?.clone();
                    Some((earlier, self.field_of_tag(have, tag, *j)?))
                })
                .collect();
            let before = self.diag.errors.len();
            self.unify(have, whole, spans[i]);
            let Some(clash) = self.diag.errors[before..]
                .iter()
                .position(|error| error.span == spans[i] && error.kind == ErrorKind::Mismatch)
            else {
                continue;
            };
            let prefix = group.clash();
            if let Some(message) = slot_pairs
                .iter()
                .find_map(|(earlier, later)| self.clash_message(&prefix, earlier, later))
            {
                let clashed = &mut self.diag.errors[before + clash];
                clashed.message = message;
                clashed.kind = ErrorKind::ItemClash;
                clashed.subject = Some(group.name.as_str().into());
            }
            let mut index = 0;
            self.diag.errors.retain(|error| {
                index += 1;
                !(since < index
                    && index <= before
                    && error.kind == ErrorKind::ItemClash
                    && error.subject.as_deref() == Some(group.name.as_str()))
            });
        }
    }

    /// A method that returns its own receiver (`{...self, …}`) has the type
    /// `s -> s`, which no later body can change. Unifying it with its field
    /// right away lets a sibling that calls it, even in a chain, see that the
    /// result is `s` instead of an unknown that each further call wraps in
    /// another layer of record type.
    pub(super) fn settle_updater(&mut self, slot: &Ty, ty: &Ty, receiver: TypeVar, span: Span) {
        if let Ty::Func(params, ret) = self.u.resolve(ty)
            && params
                .first()
                .is_some_and(|p| self.u.resolve(p) == Ty::Var(receiver))
            && self.u.resolve(&ret) == Ty::Var(receiver)
        {
            self.unify(slot, ty, span);
        }
    }

    /// [`Self::keep_field_type`] for an open entry of a spread.
    pub(super) fn keep_held(&mut self, held: &Held) {
        let Held {
            label,
            field,
            value,
            span,
            copied,
            ..
        } = held;
        self.keep_field_type(label, field, value, *span, copied);
    }

    /// A `...` override gives `label` a value of type `new` where the record
    /// already has it at `old`. A mismatch says so in the kid's terms when both
    /// types are known.
    pub(super) fn keep_field_type(
        &mut self,
        label: &str,
        old: &Ty,
        new: &Ty,
        span: Span,
        copied: &Copied,
    ) {
        if matches!(copied, Copied::Instance) {
            return self.unify(old, new, span);
        }
        let mark = self.u.mark();
        let before = self.diag.errors.len();
        self.unify(old, new, span);
        if self.diag.errors.len() == before {
            return;
        }
        // Writing the types out costs their whole size, so only a mismatch that can be put in
        // the kid's terms does it, reading them as they stood before the failure.
        self.u.view(mark);
        let shown = (!self.has_unknown(old) && !self.has_unknown(new))
            .then(|| (self.u.shown(old), self.u.shown(new)));
        self.u.view_now();
        let known = |ty: &Ty| {
            let mut vars = BTreeSet::new();
            ty.free_vars(&mut vars);
            vars.is_empty()
        };
        if let Some((shown_old, shown_new)) = shown
            && known(&shown_old)
            && known(&shown_new)
        {
            self.diag.errors.truncate(before);
            let remedy = match (&shown_old, &shown_new) {
                (Ty::Int, Ty::Float) => "Make the new value whole with `round`, `floor` or `truncate`, or give it its own field.".to_string(),
                (Ty::Float, Ty::Int) => "Multiply the new value by `1.0`, or give it its own field.".to_string(),
                _ => format!("To keep the text too, give it its own field, like `{label}_text`."),
            };
            let (is, becomes) = told_apart(&shown_old, &shown_new, &self.diag.names)
                .unwrap_or_else(|| {
                    (
                        format!("a `{}`", self.diag.text(&shown_old)),
                        format!("a `{}`", self.diag.text(&shown_new)),
                    )
                });
            let (in_record, spread_of) = match copied {
                Copied::Named(name) => (format!("`{name}`"), name.as_str()),
                Copied::Anonymous | Copied::Instance => {
                    ("the record being copied".to_string(), "record")
                }
            };
            self.diag.errors.push(GoatError::new(
                span,
                format!(
                    "`{label}` is {is} in {in_record}, and `{{...{spread_of}, {label}: …}}` keeps each field's type, so `{label}` can't become {becomes}. {remedy}"
                ),
            ));
        }
    }

    /// Whether part of `ty` is certainly still unknown, found without writing the type out. A
    /// number's variable is shown as a number, and a receiver stands for a record that may hold
    /// no unknown, so neither counts.
    fn has_unknown(&self, ty: &Ty) -> bool {
        let mut vars = BTreeSet::new();
        self.u.resolve(ty).free_vars(&mut vars);
        vars.iter()
            .any(|var| !self.u.is_scalar(*var) && !self.u.store.self_defs.contains_key(var))
    }

    /// `row` with `label` set to a value of type `ty`, a method when `flag` is
    /// [`METHOD`]. An update keeps the field it replaces, flag included.
    pub(super) fn override_field(
        &mut self,
        row: Row,
        label: &str,
        (ty, flag): (Ty, Ty),
        span: Span,
        copied: &Copied,
    ) -> Row {
        match self.u.resolve_row(&row) {
            Row::Extend {
                label: l,
                field,
                method,
                at,
                rest,
            } => {
                if l == label {
                    self.keep_field_type(label, &field, &ty, span, copied);
                    self.unify_method(label, &method, &flag, span);
                    Row::Extend {
                        label: l,
                        field,
                        method,
                        at,
                        rest,
                    }
                } else {
                    let rest = self.override_field(
                        Arc::unwrap_or_clone(rest),
                        label,
                        (ty, flag),
                        span,
                        copied,
                    );
                    Row::Extend {
                        label: l,
                        field,
                        method,
                        at,
                        rest: Arc::new(rest),
                    }
                }
            }
            Row::Maybe {
                label: l,
                pres,
                field,
                method,
                rest,
            } => {
                if l == label {
                    self.u.held.push(Held {
                        label: label.to_string(),
                        pres,
                        field: (*field).clone(),
                        value: ty.clone(),
                        rest: (*rest).clone(),
                        span,
                        copied: copied.clone(),
                    });
                    self.unify_method(label, &method, &flag, span);
                    Row::Extend {
                        at: Default::default(),
                        label: l,
                        field: Arc::new(ty),
                        method,
                        rest,
                    }
                } else {
                    let rest = self.override_field(
                        Arc::unwrap_or_clone(rest),
                        label,
                        (ty, flag),
                        span,
                        copied,
                    );
                    Row::Maybe {
                        label: l,
                        pres,
                        field,
                        method,
                        rest: Arc::new(rest),
                    }
                }
            }
            Row::Empty => Row::Extend {
                at: Default::default(),
                label: label.to_string(),
                field: Arc::new(ty),
                method: Arc::new(flag),
                rest: Arc::new(Row::Empty),
            },
            Row::Var(v) => {
                let mut banned = self.u.store.lacks.get(&v).cloned().unwrap_or_default();
                if !banned.contains(label) {
                    let pres = self.u.fresh_id();
                    let rest = self.u.fresh_row();
                    let kinds = self.u.store.row_kinds.get(&v).copied().unwrap_or_default();
                    banned.insert(label.to_string());
                    self.u.lack(&rest, &banned);
                    if let Row::Var(r) = &rest {
                        self.u.store.set_row_kinds(*r, kinds);
                    }
                    let field = self.u.fresh();
                    self.u.held.push(Held {
                        label: label.to_string(),
                        pres,
                        field: field.clone(),
                        value: ty.clone(),
                        rest: rest.clone(),
                        span,
                        copied: copied.clone(),
                    });
                    let maybe = Row::Maybe {
                        label: label.to_string(),
                        pres,
                        field: Arc::new(field),
                        method: Arc::new(flag.clone()),
                        rest: Arc::new(rest.clone()),
                    };
                    self.unify(&Ty::Record(Row::Var(v)), &Ty::Record(maybe), span);
                    return Row::Extend {
                        at: Default::default(),
                        label: label.to_string(),
                        field: Arc::new(ty),
                        method: Arc::new(flag),
                        rest: Arc::new(rest),
                    };
                }
                Row::Extend {
                    at: Default::default(),
                    label: label.to_string(),
                    field: Arc::new(ty),
                    method: Arc::new(flag),
                    rest: Arc::new(Row::Var(v)),
                }
            }
        }
    }

    /// Settle the receiver of a literal with methods once its bodies are
    /// inferred. Each method's type is unified with its field's variable, with
    /// the receiver kept as the variable `receiver` and any result equal to
    /// the receiver's record written as that variable. The variable is then
    /// bound to `μs. {fields | ρ}`, the record with every `receiver` in it
    /// turned into the binder, so the one recursive type has one shape however
    /// many methods call each other through `self`. Returns the type of each
    /// field of the literal, which mentions the receiver by its variable.
    pub(super) fn tie_methods(&mut self, literal: &MethodLiteral) -> Vec<Ty> {
        let MethodLiteral {
            fields,
            slots,
            flags,
            tys,
            receiver,
            span,
        } = *literal;
        let def = required(
            self.u.store.self_defs.get(&receiver).cloned(),
            "a receiver under inference",
        );
        if !self.u.within_unfold_budget(&def)
            || tys.iter().any(|ty| !self.u.within_unfold_budget(ty))
        {
            return self.abandon_receiver(receiver, slots, span);
        }
        let record = self.u.resolve(&def);
        let owns: Vec<Ty> = fields
            .iter()
            .zip(tys)
            .filter(|((_, value), _)| is_method(value))
            .map(|(_, ty)| abstract_receiver(&self.u.resolve(ty), &record, receiver))
            .collect();
        let methods = fields
            .iter()
            .zip(slots)
            .filter(|((_, value), _)| is_method(value));
        for (((_, value), slot), own) in methods.zip(&owns) {
            self.unify(slot, own, value.span);
        }
        if !self.u.within_unfold_budget(&def)
            || slots.iter().any(|ty| !self.u.within_unfold_budget(ty))
        {
            return self.abandon_receiver(receiver, slots, span);
        }
        let binder = self.u.fresh_id();
        let Ty::Record(receiver_row) = self.u.resolve(&def) else {
            unreachable!("a record's receiver is a record")
        };
        let body = fields.iter().zip(flags).zip(slots).rev().fold(
            self.u.resolve_row(&row_after(&receiver_row, fields.len())),
            |rest, (((label, _), flag), slot)| Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: Arc::new(self.u.resolve(slot)),
                method: Arc::new(flag.clone()),
                rest: Arc::new(rest),
            },
        );
        let recursive = rec::close_rec(binder, receiver, &Ty::Record(body));
        self.u.store.remove_self(&receiver);
        self.u.bind_var(receiver, recursive);
        slots.to_vec()
    }

    /// The message for two scalar types, `None` when either is anything more
    /// involved.
    pub(super) fn clash_message(&self, prefix: &str, earlier: &Ty, later: &Ty) -> Option<String> {
        let shown = |ty: &Ty| self.diag.text(&self.u.shown(ty));
        let (earlier, later) = (shown(earlier), shown(later));
        let simple = |name: &str| name.chars().all(char::is_alphabetic);
        if earlier == later || !simple(&earlier) || !simple(&later) {
            return None;
        }
        let article = if later.starts_with(['A', 'E', 'I', 'O', 'U']) {
            "an"
        } else {
            "a"
        };
        Some(format!(
            "{prefix}; this is {article} {later} but the earlier items are {earlier}s"
        ))
    }

    /// Give up on the receiver of a literal whose methods' types have grown
    /// past [`MAX_UNFOLDED_TERMS`] before they could be folded: resolving them
    /// would take longer than the program is worth.
    pub(super) fn abandon_receiver(
        &mut self,
        receiver: TypeVar,
        slots: &[Ty],
        span: Span,
    ) -> Vec<Ty> {
        self.u.store.remove_self(&receiver);
        self.diag.errors.push(GoatError::too_complex(
        span,
        "program too complex: the methods of this record have types larger than the checker handles",
    ));
        slots.to_vec()
    }
}
