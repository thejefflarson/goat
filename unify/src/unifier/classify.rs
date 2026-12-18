//! Telling [`stats`] where a unification stands against the class the plain unifier proves
//! most general, and why it gave a pair up.

use super::resolve::{head, resolve_spine, self_def};
use super::{Caches, READING_NODES, Reading};
use crate::stats;
use crate::subst::store::Store;
use crate::types::ty::{Row, Ty};

/// Where a call stands against `plain::mg_arm`, the class `unify_plain`'s most-general claim
/// covers: a variable against a type that is neither it nor a record, or two inputs whose
/// readings hold no entry of uncertain presence and no recursive type.
pub(super) fn call_class(store: &Store, a: &Ty, b: &Ty) -> stats::CallClass {
    let (ha, hb) = (head(store, a), head(store, b));
    let binds = |x: &Ty, t: &Ty| matches!(x, Ty::Var(_)) && x != t && !matches!(t, Ty::Record(_));
    if binds(&ha, &hb) || binds(&hb, &ha) {
        return stats::CallClass::Covered;
    }
    let mut seen = Reading::default();
    read_ty(store, a, &mut seen);
    read_ty(store, b, &mut seen);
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

pub(super) fn read_ty(store: &Store, ty: &Ty, seen: &mut Reading) {
    seen.nodes += 1;
    if seen.maybe || seen.nodes > READING_NODES {
        return;
    }
    match ty {
        Ty::Var(v) => {
            if seen.vars.insert(*v)
                && let Some(bound) = store.subst.get(v).cloned()
            {
                read_ty(store, &bound, seen);
            }
        }
        Ty::Func(args, ret) => {
            args.iter().for_each(|arg| read_ty(store, arg, seen));
            read_ty(store, ret, seen);
        }
        Ty::Record(row) | Ty::Variant(row) => read_row(store, row, seen),
        Ty::Rec(..) => seen.rec = true,
        _ => {}
    }
}

pub(super) fn read_row(store: &Store, row: &Row, seen: &mut Reading) {
    seen.nodes += 1;
    match row {
        Row::Var(v) => {
            if seen.rows.insert(*v)
                && let Some(bound) = store.row_subst.get(v).cloned()
            {
                read_row(store, &bound, seen);
            }
        }
        Row::Extend {
            field,
            method,
            rest,
            ..
        } => {
            read_ty(store, field, seen);
            read_ty(store, method, seen);
            read_row(store, rest, seen);
        }
        Row::Maybe { .. } => seen.maybe = true,
        Row::Empty => {}
    }
}

/// Why [`plain::unify_plain`] gave the pair up, for [`stats`].
pub(super) fn escape_reason_ty(store: &Store, a: &Ty, b: &Ty) -> stats::Escape {
    let (ha, hb) = (head(store, a), head(store, b));
    let heads = [&*ha, &*hb];
    if heads.iter().any(|t| self_def(store, t).is_some()) {
        stats::Escape::Receivers
    } else if heads.iter().any(|t| matches!(t, Ty::Rec(..))) {
        stats::Escape::Rec
    } else if heads.iter().any(|t| matches!(t, Ty::Variant(..))) {
        stats::Escape::Variant
    } else if heads
        .iter()
        .any(|t| matches!(t, Ty::Var(v) if !store.is_unkinded(v)))
    {
        stats::Escape::TyVarKinds
    } else if heads.iter().any(|t| matches!(t, Ty::Var(_))) {
        stats::Escape::TyVarOccurs
    } else {
        stats::Escape::FuelOrLost
    }
}

/// Why [`plain::unify_plain`] gave the row pair up, for [`stats`].
pub(super) fn escape_reason(store: &Store, caches: &Caches, a: &Row, b: &Row) -> stats::Escape {
    let (a, b) = (
        resolve_spine(store, caches, a),
        resolve_spine(store, caches, b),
    );
    match (&a, &b) {
        (Row::Var(v), other) | (other, Row::Var(v)) => {
            if store.row_kinds.contains_key(v) || store.lacks.contains_key(v) {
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
