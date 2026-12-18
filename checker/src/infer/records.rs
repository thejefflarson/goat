use super::*;
use crate::invariant::required;
use crate::lower::payload;

/// A tag of a declared group builds the group's whole closed type, so a
/// `match` over it needs every tag and no annotation. For a group with
/// parameters, `parts` holds the spans of the payload's two fields and the
/// error count before the payload was inferred: a list's `Link(item, rest)`
/// unifies each field where it was written.
pub(super) fn construct_grouped(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    group: &Group,
    tag: &str,
    payload: &Ty,
    parts: Option<(Vec<Span>, usize)>,
    span: Span,
) -> Ty {
    let binder = u.fresh_id();
    let args: Vec<TypeVar> = (0..group.params).map(|_| u.fresh_id()).collect();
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
                unify_fields(u, diag, &fields);
            }
            _ => unify(u, diag, payload, expected, span),
        }
    }
    whole
}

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

/// A positional construction `Cons(item, rest)` of a group with parameters:
/// each field is unified where it was written, and a field that holds the
/// group itself must be the same group instance, so one value never mixes
/// the types of its slots. The first item that differs from those before
/// it is blamed, and a clash further along, which the same item caused, is
/// dropped. Any other shape of payload is unified whole.
pub(super) fn unify_fields(u: &mut Unifier, diag: &mut Diagnostics, fields: &GroupedFields) {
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
        unify(
            u,
            diag,
            &Ty::Record(given.clone()),
            &Ty::Record(wanted.clone()),
            spans.first().copied().unwrap_or(span),
        );
        return;
    };
    let slots = group.slots_of(tag);
    for (i, (have, want)) in pairs.into_iter().enumerate() {
        if want != whole {
            unify(u, diag, have, want, spans[i]);
            continue;
        }
        let slot_pairs: Vec<(Ty, Ty)> = slots
            .iter()
            .filter_map(|j| {
                let earlier = field_of(given, &payload::label(*j))?.clone();
                Some((earlier, field_of_tag(u, have, tag, *j)?))
            })
            .collect();
        let before = diag.errors.len();
        unify(u, diag, have, whole, spans[i]);
        let Some(clash) = diag.errors[before..]
            .iter()
            .position(|error| error.span == spans[i] && error.message.starts_with("type mismatch"))
        else {
            continue;
        };
        let prefix = group.clash();
        if let Some(message) = slot_pairs
            .iter()
            .find_map(|(earlier, later)| clash_message(u, diag, &prefix, earlier, later))
        {
            diag.errors[before + clash].message = message;
        }
        let mut index = 0;
        diag.errors.retain(|error| {
            index += 1;
            !(since < index && index <= before && error.message.starts_with(&prefix))
        });
    }
}

/// A method that returns its own receiver (`{...self, …}`) has the type
/// `s -> s`, which no later body can change. Unifying it with its field
/// right away lets a sibling that calls it, even in a chain, see that the
/// result is `s` instead of an unknown that each further call wraps in
/// another layer of record type.
pub(super) fn settle_updater(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    slot: &Ty,
    ty: &Ty,
    receiver: TypeVar,
    span: Span,
) {
    if let Ty::Func(params, ret) = u.resolve(ty)
        && params
            .first()
            .is_some_and(|p| u.resolve(p) == Ty::Var(receiver))
        && u.resolve(&ret) == Ty::Var(receiver)
    {
        unify(u, diag, slot, ty, span);
    }
}

/// A `...` override gives `label` a value of type `new` where the record
/// already has it at `old`. A mismatch says so in the kid's terms when both
/// types are known.
pub(super) fn keep_field_type(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    label: &str,
    old: &Ty,
    new: &Ty,
    span: Span,
    copied: &Copied,
) {
    if matches!(copied, Copied::Instance) {
        return unify(u, diag, old, new, span);
    }
    let (shown_old, shown_new) = (u.shown(old), u.shown(new));
    let before = diag.errors.len();
    unify(u, diag, old, new, span);
    let known = |ty: &Ty| {
        let mut vars = BTreeSet::new();
        ty.free_vars(&mut vars);
        vars.is_empty()
    };
    if diag.errors.len() > before && known(&shown_old) && known(&shown_new) {
        diag.errors.truncate(before);
        let (shown_old, shown_new) = (text(diag, &shown_old), text(diag, &shown_new));
        let (in_record, spread_of) = match copied {
            Copied::Named(name) => (format!("`{name}`"), name.as_str()),
            Copied::Anonymous | Copied::Instance => {
                ("the record being copied".to_string(), "record")
            }
        };
        diag.errors.push(GoatError::new(
            span,
            format!(
                "`{label}` is a `{shown_old}` in {in_record}, and `{{...{spread_of}, {label}: …}}` keeps each field's type, so `{label}` can't become a `{shown_new}`. To keep the text too, give it its own field, like `{label}_text`."
            ),
        ));
    }
}

/// `row` with `label` set to a value of type `ty`, a method when `flag` is
/// [`METHOD`]. An update keeps the field it replaces, flag included.
pub(super) fn override_field(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    row: Row,
    label: &str,
    (ty, flag): (Ty, Ty),
    span: Span,
    copied: &Copied,
) -> Row {
    match u.resolve_row(&row) {
        Row::Extend {
            label: l,
            field,
            method,
            at,
            rest,
        } => {
            if l == label {
                keep_field_type(u, diag, label, &field, &ty, span, copied);
                unify_method(u, diag, label, &method, &flag, span);
                Row::Extend {
                    label: l,
                    field,
                    method,
                    at,
                    rest,
                }
            } else {
                let rest = override_field(
                    u,
                    diag,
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
                u.held.push(Held {
                    label: label.to_string(),
                    pres,
                    field: (*field).clone(),
                    value: ty.clone(),
                    rest: (*rest).clone(),
                    span,
                    copied: copied.clone(),
                });
                unify_method(u, diag, label, &method, &flag, span);
                Row::Extend {
                    at: Default::default(),
                    label: l,
                    field: Arc::new(ty),
                    method,
                    rest,
                }
            } else {
                let rest = override_field(
                    u,
                    diag,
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
            let mut banned = u.store.lacks.get(&v).cloned().unwrap_or_default();
            if !banned.contains(label) {
                let pres = u.fresh_id();
                let rest = u.fresh_row();
                let kinds = u.store.row_kinds.get(&v).copied().unwrap_or_default();
                banned.insert(label.to_string());
                u.lack(&rest, &banned);
                if let Row::Var(r) = &rest {
                    u.store.set_row_kinds(*r, kinds);
                }
                let field = u.fresh();
                u.held.push(Held {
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
                unify(u, diag, &Ty::Record(Row::Var(v)), &Ty::Record(maybe), span);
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

/// Settle the receiver of a literal with methods once its bodies are
/// inferred. Each method's type is unified with its field's variable, with
/// the receiver kept as the variable `receiver` and any result equal to
/// the receiver's record written as that variable. The variable is then
/// bound to `μs. {fields | ρ}`, the record with every `receiver` in it
/// turned into the binder, so the one recursive type has one shape however
/// many methods call each other through `self`. Returns the type of each
/// field of the literal, which mentions the receiver by its variable.
pub(super) fn tie_methods(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    literal: &MethodLiteral,
) -> Vec<Ty> {
    let MethodLiteral {
        fields,
        slots,
        flags,
        tys,
        receiver,
        span,
    } = *literal;
    let def = required(
        u.store.self_defs.get(&receiver).cloned(),
        "a receiver under inference",
    );
    if !u.within_unfold_budget(&def) || tys.iter().any(|ty| !u.within_unfold_budget(ty)) {
        return abandon_receiver(u, diag, receiver, slots, span);
    }
    let record = u.resolve(&def);
    let owns: Vec<Ty> = fields
        .iter()
        .zip(tys)
        .filter(|((_, value), _)| is_method(value))
        .map(|(_, ty)| abstract_receiver(&u.resolve(ty), &record, receiver))
        .collect();
    let methods = fields
        .iter()
        .zip(slots)
        .filter(|((_, value), _)| is_method(value));
    for (((_, value), slot), own) in methods.zip(&owns) {
        unify(u, diag, slot, own, value.span);
    }
    if !u.within_unfold_budget(&def) || slots.iter().any(|ty| !u.within_unfold_budget(ty)) {
        return abandon_receiver(u, diag, receiver, slots, span);
    }
    let binder = u.fresh_id();
    let Ty::Record(receiver_row) = u.resolve(&def) else {
        unreachable!("a record's receiver is a record")
    };
    let body = fields.iter().zip(flags).zip(slots).rev().fold(
        u.resolve_row(&row_after(&receiver_row, fields.len())),
        |rest, (((label, _), flag), slot)| Row::Extend {
            at: Default::default(),
            label: label.clone(),
            field: Arc::new(u.resolve(slot)),
            method: Arc::new(flag.clone()),
            rest: Arc::new(rest),
        },
    );
    let recursive = rec::close_rec(binder, receiver, &Ty::Record(body));
    u.store.remove_self(&receiver);
    u.bind_var(receiver, recursive);
    slots.to_vec()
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
                self.diag.plain_fns.insert(label.clone(), names);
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
        let slots: Vec<Ty> = fields.iter().map(|_| self.u.fresh()).collect();
        let tail = self.u.fresh_row();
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
        let receiver = self.u.fresh_id();
        self.u
            .store
            .define_self(receiver, Rc::new(Ty::Record(self_row)));
        let mut tys = vec![Ty::Unit; fields.len()];
        for at in inference_order(fields) {
            let (value, slot) = (&fields[at].1, &slots[at]);
            if is_method(value) {
                self.methods.self_ty = Some(Ty::Var(receiver));
                tys[at] = self.infer(value);
                settle_updater(
                    &mut self.u,
                    &mut self.diag,
                    slot,
                    &tys[at],
                    receiver,
                    value.span,
                );
            } else {
                tys[at] = self.infer(value);
                unify(&mut self.u, &mut self.diag, slot, &tys[at], value.span);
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
        let tied = tie_methods(&mut self.u, &mut self.diag, &literal);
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
        let receiver = match &*self.u.head(&base_ty) {
            Ty::Var(var) if self.u.store.self_defs.contains_key(var) => Some(*var),
            _ => None,
        };
        let tail = match self.resolve_head(&base_ty) {
            Ty::Record(_) | Ty::Var(_) => {
                let tail = self.u.fresh_row();
                unify(
                    &mut self.u,
                    &mut self.diag,
                    &base_ty,
                    &Ty::Record(tail.clone()),
                    base.span,
                );
                tail
            }
            other => {
                let other = text(&self.diag, &other);
                self.diag.errors.push(GoatError::new(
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
        let mut row = self.u.resolve_row(&tail);
        for (label, ty, span) in field_tys {
            row = override_field(&mut self.u, &mut self.diag, row, label, ty, span, &copied);
        }
        let copy = Ty::Record(row);
        match receiver {
            Some(var)
                if self
                    .u
                    .store
                    .self_defs
                    .get(&var)
                    .is_some_and(|def| self.u.resolve(def) == self.u.resolve(&copy)) =>
            {
                Ty::Var(var)
            }
            _ => copy,
        }
    }
}

/// The `index`th field of `tag`'s payload in `ty`, if `ty` is already known
/// to be built with that tag.
pub(super) fn field_of_tag(u: &Unifier, ty: &Ty, tag: &str, index: usize) -> Option<Ty> {
    let Ty::Variant(row) = resolve_head(u, ty).unfold_head() else {
        return None;
    };
    let Ty::Record(payload) = u.resolve(field_of(&row, tag)?) else {
        return None;
    };
    field_of(&payload, &payload::label(index)).cloned()
}

/// The message for two scalar types, `None` when either is anything more
/// involved.
fn clash_message(
    u: &Unifier,
    diag: &Diagnostics,
    prefix: &str,
    earlier: &Ty,
    later: &Ty,
) -> Option<String> {
    let shown = |ty: &Ty| text(diag, &u.shown(ty));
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
fn abandon_receiver(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    receiver: TypeVar,
    slots: &[Ty],
    span: Span,
) -> Vec<Ty> {
    u.store.remove_self(&receiver);
    diag.errors.push(GoatError::too_complex(
        span,
        "program too complex: the methods of this record have types larger than the checker handles",
    ));
    slots.to_vec()
}

/// `ty` with every part equal to the record type `receiver` replaced by the
/// variable `binder`.
pub(super) fn abstract_receiver(ty: &Ty, receiver: &Ty, binder: TypeVar) -> Ty {
    if ty == receiver {
        Ty::Var(binder)
    } else {
        ty.map_children(&|part| abstract_receiver(part, receiver, binder))
    }
}

/// `row` without its first `n` fields.
pub(super) fn row_after(row: &Row, n: usize) -> Row {
    match row {
        Row::Extend { rest, .. } | Row::Maybe { rest, .. } if n > 0 => row_after(rest, n - 1),
        other => other.clone(),
    }
}
