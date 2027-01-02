//! Reading a type through the substitution: resolving it, following its head, and asking
//! whether a variable occurs in it.

use super::{Caches, Head, ResolvedBody, Seen};
use crate::subst::store::Store;
use crate::types::ty::{ABSENT, PRESENT, Row, Ty, TypeVar};
use std::collections::BTreeSet;
use std::sync::Arc;

/// `bound`, the type `var` is bound to, resolved. A variable's resolution
/// is kept until the next binding, and its parts are shared by every type
/// that mentions the variable, so a receiver mentioned at each method is
/// built once.
pub(super) fn resolve_bound(store: &Store, caches: &Caches, var: TypeVar, bound: &Ty) -> Ty {
    refresh_resolved(store, caches);
    if let Some(hit) = caches.resolved.borrow().vars.get(&var) {
        return hit.clone();
    }
    let resolved = unshadowed(caches, || resolve(store, caches, bound));
    caches
        .resolved
        .borrow_mut()
        .vars
        .insert(var, resolved.clone());
    resolved
}

/// Run `f` with no `Rec` binder shadowing: a binding's own type is
/// resolved the same wherever the variable is mentioned.
pub(super) fn unshadowed<T>(caches: &Caches, f: impl FnOnce() -> T) -> T {
    let outer = std::mem::take(&mut *caches.shadowed.borrow_mut());
    let out = f();
    *caches.shadowed.borrow_mut() = outer;
    out
}

pub(super) fn resolve_row_bound(store: &Store, caches: &Caches, var: TypeVar, bound: &Row) -> Row {
    refresh_resolved(store, caches);
    if let Some(hit) = caches.resolved.borrow().rows.get(&var) {
        return hit.clone();
    }
    let resolved = unshadowed(caches, || resolve_row(store, caches, bound));
    caches
        .resolved
        .borrow_mut()
        .rows
        .insert(var, resolved.clone());
    resolved
}

/// Forget resolutions the substitution has since changed.
pub(super) fn refresh_resolved(store: &Store, caches: &Caches) {
    let epoch = store.subst.epoch() + store.row_subst.epoch();
    let mut resolved = caches.resolved.borrow_mut();
    if resolved.epoch != epoch {
        resolved.epoch = epoch;
        resolved.vars.clear();
        resolved.rows.clear();
        resolved.bodies.clear();
    }
}

/// [`resolve`], keeping `ty` itself when nothing in it changes.
pub(super) fn shared(store: &Store, caches: &Caches, ty: &Arc<Ty>) -> Arc<Ty> {
    match resolved_ty(store, caches, ty) {
        Some(resolved) => Arc::new(resolved),
        None => Arc::clone(ty),
    }
}

pub(super) fn shared_row(store: &Store, caches: &Caches, row: &Arc<Row>) -> Arc<Row> {
    match resolved_row(store, caches, row) {
        Some(resolved) => Arc::new(resolved),
        None => Arc::clone(row),
    }
}

pub(super) fn shared_spine(store: &Store, caches: &Caches, row: &Arc<Row>) -> Arc<Row> {
    let resolved = resolve_spine(store, caches, row);
    if resolved == **row {
        Arc::clone(row)
    } else {
        Arc::new(resolved)
    }
}

/// Follow the substitution to the type's current best-known form.
pub(crate) fn resolve(store: &Store, caches: &Caches, ty: &Ty) -> Ty {
    resolved_ty(store, caches, ty).unwrap_or_else(|| ty.clone())
}

/// `ty` followed through the substitution, or `None` when nothing in it
/// changes, so an unchanged part is shared instead of rebuilt and compared.
pub(super) fn resolved_ty(store: &Store, caches: &Caches, ty: &Ty) -> Option<Ty> {
    match ty {
        Ty::Var(v) if caches.shadowed.borrow().contains(v) => None,
        Ty::Var(v) => store
            .subst
            .get(v)
            .map(|bound| resolve_bound(store, caches, *v, bound)),
        Ty::Func(args, ret) => {
            let new_args: Vec<Option<Ty>> =
                args.iter().map(|a| resolved_ty(store, caches, a)).collect();
            let new_ret = resolved_ty(store, caches, ret);
            if new_ret.is_none() && new_args.iter().all(Option::is_none) {
                return None;
            }
            let args = args
                .iter()
                .zip(new_args)
                .map(|(old, new)| new.unwrap_or_else(|| old.clone()))
                .collect();
            let ret = new_ret.map_or_else(|| Arc::clone(ret), Arc::new);
            Some(Ty::Func(args, ret))
        }
        Ty::Record(row) => resolved_row(store, caches, row).map(Ty::Record),
        Ty::Variant(row) => resolved_row(store, caches, row).map(Ty::Variant),
        Ty::Rec(binder, body) => {
            refresh_resolved(store, caches);
            let key = {
                let mut shadowed = caches.shadowed.borrow_mut();
                shadowed.push(*binder);
                let shielding = shadowed.iter().filter(|b| store.subst.get(b).is_some());
                (Arc::as_ptr(body), shielding.copied().collect())
            };
            let known = caches.resolved.borrow().bodies.get(&key).cloned();
            let done = known.unwrap_or_else(|| {
                let done = ResolvedBody {
                    _original: Arc::clone(body),
                    resolved: resolved_ty(store, caches, body).map(Arc::new),
                };
                caches
                    .resolved
                    .borrow_mut()
                    .bodies
                    .insert(key, done.clone());
                done
            });
            caches.shadowed.borrow_mut().pop();
            done.resolved.map(|body| Ty::Rec(*binder, body))
        }
        _ => None,
    }
}

/// The record a receiver variable stands for while its literal is being
/// inferred.
pub(super) fn self_def<'s>(store: &'s Store, ty: &Ty) -> Option<&'s Ty> {
    match ty {
        Ty::Var(v) => store.self_defs.get(v).map(|def| &**def),
        _ => None,
    }
}

/// `ty` with each receiver variable in it replaced by the recursive type
/// it stands for, for output a person reads.
pub(super) fn open_selves(store: &Store, caches: &Caches, ty: Ty) -> Ty {
    if store.self_defs.is_empty() {
        return ty;
    }
    open_selves_except(store, caches, ty, &mut Vec::new())
}

pub(super) fn open_selves_except(
    store: &Store,
    caches: &Caches,
    ty: Ty,
    opened: &mut Vec<TypeVar>,
) -> Ty {
    let mut vars = BTreeSet::new();
    ty.free_vars(&mut vars);
    vars.into_iter().fold(ty, |ty, var| {
        let Some(def) = store.self_defs.get(&var).filter(|_| !opened.contains(&var)) else {
            return ty;
        };
        opened.push(var);
        let body = open_selves_except(store, caches, resolve(store, caches, def), opened);
        opened.pop();
        ty.substitute(var, &Ty::Rec(var, Arc::new(body)))
    })
}

pub(super) fn is_scalar(store: &Store, var: TypeVar) -> bool {
    store.kinds.get(&var).is_some_and(|kinds| kinds.is_scalar())
}

/// The resolved type in its final shape: every variable substituted, and
/// recursive types folded back to their `μ` form.
pub(super) fn finish(store: &Store, caches: &Caches, ty: &Ty) -> Ty {
    open_selves(store, caches, resolve(store, caches, ty)).into_folded()
}

/// [`finish`] for a message: a literal whose type is still open
/// reads as `Number`, not as a bare variable.
pub(super) fn shown(store: &Store, caches: &Caches, ty: &Ty) -> Ty {
    shown_where(store, caches, ty, |var| is_scalar(store, var))
}

pub(super) fn shown_where(
    store: &Store,
    caches: &Caches,
    ty: &Ty,
    is_number: impl Fn(TypeVar) -> bool,
) -> Ty {
    let resolved = finish(store, caches, ty);
    let mut vars = BTreeSet::new();
    resolved.free_vars(&mut vars);
    vars.into_iter()
        .filter(|var| is_number(*var))
        .fold(resolved, |ty, var| ty.substitute(var, &Ty::Int))
}

/// [`resolve_row`] down the row's own links only: the labels, the
/// presence of each and the tail are settled, and field types are left as
/// they are, for code that finds a label or unifies one field at a time and
/// resolves a field when it reaches it.
pub(super) fn resolve_spine(store: &Store, caches: &Caches, row: &Row) -> Row {
    match row {
        Row::Var(v) => match store.row_subst.get(v) {
            Some(r) => resolve_spine(store, caches, r),
            None => Row::Var(*v),
        },
        Row::Extend {
            label,
            field,
            method,
            at,
            rest,
        } => Row::Extend {
            label: label.clone(),
            field: field.clone(),
            method: shared(store, caches, method),
            at: *at,
            rest: shared_spine(store, caches, rest),
        },
        Row::Maybe {
            label,
            pres,
            field,
            method,
            rest,
        } => match resolve(store, caches, &Ty::Var(*pres)) {
            present if present == PRESENT => Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: field.clone(),
                method: shared(store, caches, method),
                rest: shared_spine(store, caches, rest),
            },
            absent if absent == ABSENT => resolve_spine(store, caches, rest),
            Ty::Var(pres) => Row::Maybe {
                label: label.clone(),
                pres,
                field: field.clone(),
                method: shared(store, caches, method),
                rest: shared_spine(store, caches, rest),
            },
            _ => unreachable!("a presence variable is bound to a presence or a variable"),
        },
        Row::Empty => Row::Empty,
    }
}

pub(super) fn resolve_row(store: &Store, caches: &Caches, row: &Row) -> Row {
    resolved_row(store, caches, row).unwrap_or_else(|| row.clone())
}

/// [`resolved_ty`] for a row.
pub(super) fn resolved_row(store: &Store, caches: &Caches, row: &Row) -> Option<Row> {
    match row {
        Row::Var(v) => store
            .row_subst
            .get(v)
            .map(|bound| resolve_row_bound(store, caches, *v, bound)),
        Row::Extend {
            label,
            field,
            method,
            at,
            rest,
        } => {
            let (new_field, new_method, new_rest) = (
                resolved_ty(store, caches, field),
                resolved_ty(store, caches, method),
                resolved_row(store, caches, rest),
            );
            if new_field.is_none() && new_method.is_none() && new_rest.is_none() {
                return None;
            }
            Some(Row::Extend {
                label: label.clone(),
                field: new_field.map_or_else(|| Arc::clone(field), Arc::new),
                method: new_method.map_or_else(|| Arc::clone(method), Arc::new),
                at: *at,
                rest: new_rest.map_or_else(|| Arc::clone(rest), Arc::new),
            })
        }
        Row::Maybe {
            label,
            pres,
            field,
            method,
            rest,
        } => match resolve(store, caches, &Ty::Var(*pres)) {
            present if present == PRESENT => Some(Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: shared(store, caches, field),
                method: shared(store, caches, method),
                rest: shared_row(store, caches, rest),
            }),
            absent if absent == ABSENT => Some(resolve_row(store, caches, rest)),
            Ty::Var(resolved) => {
                let (new_field, new_method, new_rest) = (
                    resolved_ty(store, caches, field),
                    resolved_ty(store, caches, method),
                    resolved_row(store, caches, rest),
                );
                if resolved == *pres
                    && new_field.is_none()
                    && new_method.is_none()
                    && new_rest.is_none()
                {
                    return None;
                }
                Some(Row::Maybe {
                    label: label.clone(),
                    pres: resolved,
                    field: new_field.map_or_else(|| Arc::clone(field), Arc::new),
                    method: new_method.map_or_else(|| Arc::clone(method), Arc::new),
                    rest: new_rest.map_or_else(|| Arc::clone(rest), Arc::new),
                })
            }
            _ => unreachable!("a presence variable is bound to a presence or a variable"),
        },
        Row::Empty => None,
    }
}

/// `ty`, followed through the substitution until its outermost
/// constructor or an unbound variable shows, without copying anything.
pub(super) fn head<'a>(store: &Store, ty: &'a Ty) -> Head<'a> {
    let Ty::Var(v) = ty else {
        return Head::Borrowed(ty);
    };
    let Some(mut bound) = store.subst.get(v).cloned() else {
        return Head::Borrowed(ty);
    };
    while let Ty::Var(next) = &*bound {
        let Some(deeper) = store.subst.get(next).cloned() else {
            break;
        };
        bound = deeper;
    }
    Head::Shared(bound)
}

pub(super) fn occurs_deep(store: &Store, caches: &Caches, var: TypeVar, ty: &Ty) -> bool {
    occurs_in(store, caches, var, ty, &mut Seen::default())
}

pub(super) fn occurs_row_deep(store: &Store, caches: &Caches, var: TypeVar, row: &Row) -> bool {
    occurs_in_row(store, caches, var, row, &mut Seen::default())
}

pub(super) fn occurs_in(
    store: &Store,
    caches: &Caches,
    var: TypeVar,
    ty: &Ty,
    seen: &mut Seen,
) -> bool {
    match ty {
        Ty::Var(v) => {
            *v == var
                || store.subst.get(v).is_some_and(|bound| {
                    seen.vars.insert(*v) && occurs_in(store, caches, var, bound, seen)
                })
        }
        Ty::Func(args, ret) => {
            args.iter().any(|a| occurs_in(store, caches, var, a, seen))
                || occurs_in(store, caches, var, ret, seen)
        }
        Ty::Record(row) | Ty::Variant(row) => occurs_in_row(store, caches, var, row, seen),
        Ty::Rec(_, body) => {
            seen.bodies.insert(Arc::as_ptr(body)) && occurs_in(store, caches, var, body, seen)
        }
        _ => false,
    }
}

pub(super) fn occurs_in_row(
    store: &Store,
    caches: &Caches,
    var: TypeVar,
    row: &Row,
    seen: &mut Seen,
) -> bool {
    match row {
        Row::Empty => false,
        Row::Var(v) => {
            *v == var
                || store.row_subst.get(v).is_some_and(|bound| {
                    seen.row_vars.insert(*v) && occurs_in_row(store, caches, var, bound, seen)
                })
        }
        Row::Extend { field, rest, .. } => {
            occurs_in(store, caches, var, field, seen)
                || occurs_in_row(store, caches, var, rest, seen)
        }
        Row::Maybe {
            pres, field, rest, ..
        } => {
            (resolve(store, caches, &Ty::Var(*pres)) != ABSENT
                && occurs_in(store, caches, var, field, seen))
                || occurs_in_row(store, caches, var, rest, seen)
        }
    }
}
