//! The type language lives in `goat_unify`; this module keeps the checker's paths to it.

use crate::hir::Boundary;
pub use goat_unify::types::ops::*;
pub use goat_unify::types::show::{Names, foreign_short, name_variables};
pub use goat_unify::types::ty::*;
use goat_unify::unifier::row_shape;
use std::sync::Arc;

/// The goat type of a value crossing the host boundary as `boundary`.
pub fn ty_of(boundary: Boundary) -> Ty {
    match boundary {
        Boundary::Number => Ty::Float,
        Boundary::Int => Ty::Int,
        Boundary::Bool => Ty::Bool,
        Boundary::Unit => Ty::Unit,
        Boundary::Str => Ty::Str,
        Boundary::Foreign(name) => Ty::Foreign(name),
    }
}

/// Ends the label of a program tag that replaces a prelude tag of the same
/// name, so the two stay different constructors (ADR 0016). No source name can
/// spell it, and it sorts just after the name it ends. No text a reader sees may
/// carry it.
pub const SHADOW_MARK: char = '\u{1}';

/// The name a program writes for the tag `label`.
pub fn surface_name(label: &str) -> &str {
    label.strip_suffix(SHADOW_MARK).unwrap_or(label)
}

/// `text` with every tag label in it written as the program writes it.
pub fn surface_text(mut text: String) -> String {
    text.retain(|c| c != SHADOW_MARK);
    text
}

/// `ty` as a reader sees it under `names`; both numeric types read `Number`.
pub fn show(ty: &Ty, names: &Names) -> String {
    surface_text(goat_unify::types::show::show(&compact_handles(ty), names))
}

/// [`show`] with `Int` and `Float` kept apart.
pub fn show_exact(ty: &Ty, names: &Names) -> String {
    surface_text(goat_unify::types::show::show_exact(
        &compact_handles(ty),
        names,
    ))
}

/// The labels of the records a channel or a task makes (ADR 0048).
const HANDLE_LABELS: [&[&str]; 2] = [
    &["receive", "send", "try_receive"],
    &["receive", "try_receive"],
];

/// The prelude's two types that wrap a value (ADR 0050).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Wrapper {
    Option,
    Result,
}

impl Wrapper {
    /// Which of goat's own `Option` and `Result` `row` is. A program's tags of the same names
    /// carry [`SHADOW_MARK`], so they are never taken for them.
    pub(crate) fn of(row: &Row) -> Option<Wrapper> {
        let (tags, _) = row_shape(row);
        let only = |names: [&str; 2]| {
            !tags.is_empty() && tags.iter().all(|tag| names.contains(&tag.as_str()))
        };
        if only(["None", "Some"]) {
            Some(Wrapper::Option)
        } else {
            only(["Ok", "Err"]).then_some(Wrapper::Result)
        }
    }
}

/// `ty` for display, with each handle written without the knot that ties it: a record whose every
/// field is a function taking the record itself first, `{receive: (h) -> a, send: (h, a) -> Unit,
/// try_receive: (h) -> Option(a)}`, becomes `{receive: () -> a, send: (a) -> Unit, ...}`, which is
/// how a call on it reads, since the dot passes the record. Display only: inference never sees it.
fn compact_handles(ty: &Ty) -> Ty {
    match ty {
        Ty::Rec(binder, body) => {
            match handle_methods(body, |t| matches!(t, Ty::Var(v) if v == binder), *binder) {
                Some(shown) => compact_handles(&shown),
                None => Ty::Rec(*binder, Arc::new(compact_handles(body))),
            }
        }
        Ty::Func(params, ret) => Ty::Func(
            params.iter().map(compact_handles).collect(),
            Arc::new(compact_handles(ret)),
        ),
        Ty::Record(row) => match handle_methods(
            ty,
            |t| matches!(t, Ty::Rec(_, body) if matches!(&**body, Ty::Record(_))),
            0,
        ) {
            Some(shown) => compact_handles(&shown),
            None => Ty::Record(compact_row(row)),
        },
        Ty::Variant(row) => Ty::Variant(compact_row(row)),
        _ => ty.clone(),
    }
}

fn compact_row(row: &Row) -> Row {
    match row {
        Row::Extend {
            label,
            field,
            method,
            at,
            rest,
        } => Row::Extend {
            label: label.clone(),
            field: Arc::new(compact_handles(field)),
            method: method.clone(),
            at: *at,
            rest: Arc::new(compact_row(rest)),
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
            field: Arc::new(compact_handles(field)),
            method: method.clone(),
            rest: Arc::new(compact_row(rest)),
        },
        other => other.clone(),
    }
}

/// The handle `record` as the record of its methods without their first parameter, when every
/// field is a function whose first parameter `is_self` accepts, and `knot`, when it is a bound
/// variable, is mentioned nowhere else.
fn handle_methods(record: &Ty, is_self: impl Fn(&Ty) -> bool, knot: TypeVar) -> Option<Ty> {
    let Ty::Record(row) = record else {
        return None;
    };
    let mut entries = row.closed_fields()?;
    entries.sort_by_key(|(label, _)| *label);
    let labels: Vec<&str> = entries.iter().map(|(label, _)| *label).collect();
    if !HANDLE_LABELS.contains(&labels.as_slice()) {
        return None;
    }
    let mut fields = Vec::new();
    for (label, field) in entries {
        let Ty::Func(params, ret) = field else {
            return None;
        };
        let [own, rest @ ..] = params.as_slice() else {
            return None;
        };
        let elsewhere = knot != 0 && rest.iter().chain([&**ret]).any(|t| mentions(t, knot));
        if !is_self(own) || elsewhere {
            return None;
        }
        fields.push((label.to_string(), Ty::Func(rest.to_vec(), ret.clone())));
    }
    Some(Ty::Record(Row::of(fields)))
}

fn mentions(ty: &Ty, var: TypeVar) -> bool {
    let mut free = std::collections::BTreeSet::new();
    ty.free_vars(&mut free);
    free.contains(&var)
}
