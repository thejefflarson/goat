//! Reading a type through the substitution: resolving it, following its head, and asking
//! whether a variable occurs in it.

use super::{Head, Seen, Unifier};
use crate::types::ty::{ABSENT, PRESENT, Row, Ty, TypeVar};
use std::collections::BTreeSet;
use std::sync::Arc;

impl Unifier {
    /// `bound`, the type `var` is bound to, resolved. A variable's resolution
    /// is kept until the next binding, and its parts are shared by every type
    /// that mentions the variable, so a receiver mentioned at each method is
    /// built once.
    pub(super) fn resolve_bound(&self, var: TypeVar, bound: &Ty) -> Ty {
        self.refresh_resolved();
        if let Some(hit) = self.resolved.borrow().vars.get(&var) {
            return hit.clone();
        }
        let resolved = self.unshadowed(|| self.resolve(bound));
        self.resolved
            .borrow_mut()
            .vars
            .insert(var, resolved.clone());
        resolved
    }

    /// Run `f` with no `Rec` binder shadowing: a binding's own type is
    /// resolved the same wherever the variable is mentioned.
    pub(super) fn unshadowed<T>(&self, f: impl FnOnce() -> T) -> T {
        let outer = std::mem::take(&mut *self.shadowed.borrow_mut());
        let out = f();
        *self.shadowed.borrow_mut() = outer;
        out
    }

    pub(super) fn resolve_row_bound(&self, var: TypeVar, bound: &Row) -> Row {
        self.refresh_resolved();
        if let Some(hit) = self.resolved.borrow().rows.get(&var) {
            return hit.clone();
        }
        let resolved = self.unshadowed(|| self.resolve_row(bound));
        self.resolved
            .borrow_mut()
            .rows
            .insert(var, resolved.clone());
        resolved
    }

    /// Forget resolutions the substitution has since changed.
    pub(super) fn refresh_resolved(&self) {
        let epoch = self.subst.epoch() + self.row_subst.epoch();
        let mut resolved = self.resolved.borrow_mut();
        if resolved.epoch != epoch {
            resolved.epoch = epoch;
            resolved.vars.clear();
            resolved.rows.clear();
        }
    }

    /// [`Self::resolve`], keeping `ty` itself when nothing in it changes.
    pub(super) fn shared(&self, ty: &Arc<Ty>) -> Arc<Ty> {
        match self.resolved_ty(ty) {
            Some(resolved) => Arc::new(resolved),
            None => Arc::clone(ty),
        }
    }

    pub(super) fn shared_row(&self, row: &Arc<Row>) -> Arc<Row> {
        match self.resolved_row(row) {
            Some(resolved) => Arc::new(resolved),
            None => Arc::clone(row),
        }
    }

    pub(super) fn shared_spine(&self, row: &Arc<Row>) -> Arc<Row> {
        let resolved = self.resolve_spine(row);
        if resolved == **row {
            Arc::clone(row)
        } else {
            Arc::new(resolved)
        }
    }

    /// Follow the substitution to the type's current best-known form.
    pub fn resolve(&self, ty: &Ty) -> Ty {
        self.resolved_ty(ty).unwrap_or_else(|| ty.clone())
    }

    /// `ty` followed through the substitution, or `None` when nothing in it
    /// changes, so an unchanged part is shared instead of rebuilt and compared.
    pub(super) fn resolved_ty(&self, ty: &Ty) -> Option<Ty> {
        match ty {
            Ty::Var(v) if self.shadowed.borrow().contains(v) => None,
            Ty::Var(v) => self.subst.get(v).map(|bound| self.resolve_bound(*v, bound)),
            Ty::Func(args, ret) => {
                let new_args: Vec<Option<Ty>> = args.iter().map(|a| self.resolved_ty(a)).collect();
                let new_ret = self.resolved_ty(ret);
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
            Ty::Record(row) => self.resolved_row(row).map(Ty::Record),
            Ty::Variant(row) => self.resolved_row(row).map(Ty::Variant),
            Ty::Rec(binder, body) => {
                self.shadowed.borrow_mut().push(*binder);
                let body = self.resolved_ty(body);
                self.shadowed.borrow_mut().pop();
                body.map(|body| Ty::Rec(*binder, Arc::new(body)))
            }
            _ => None,
        }
    }

    /// The record a receiver variable stands for while its literal is being
    /// inferred.
    pub fn self_def(&self, ty: &Ty) -> Option<&Ty> {
        match ty {
            Ty::Var(v) => self.self_defs.get(v).map(|def| &**def),
            _ => None,
        }
    }

    /// `ty` with each receiver variable in it replaced by the recursive type
    /// it stands for, for output a person reads.
    pub fn open_selves(&self, ty: Ty) -> Ty {
        if self.self_defs.is_empty() {
            return ty;
        }
        self.open_selves_except(ty, &mut Vec::new())
    }

    pub(super) fn open_selves_except(&self, ty: Ty, opened: &mut Vec<TypeVar>) -> Ty {
        let mut vars = BTreeSet::new();
        ty.free_vars(&mut vars);
        vars.into_iter().fold(ty, |ty, var| {
            let Some(def) = self.self_defs.get(&var).filter(|_| !opened.contains(&var)) else {
                return ty;
            };
            opened.push(var);
            let body = self.open_selves_except(self.resolve(def), opened);
            opened.pop();
            ty.substitute(var, &Ty::Rec(var, Arc::new(body)))
        })
    }

    pub fn is_scalar(&self, var: TypeVar) -> bool {
        self.kinds.get(&var).is_some_and(|kinds| kinds.is_scalar())
    }

    /// The resolved type in its final shape: every variable substituted, and
    /// recursive types folded back to their `μ` form.
    pub fn finish(&self, ty: &Ty) -> Ty {
        self.open_selves(self.resolve(ty)).into_folded()
    }

    /// [`Self::finish`] for a message: a literal whose type is still open
    /// reads as `Number`, not as a bare variable.
    pub fn shown(&self, ty: &Ty) -> Ty {
        self.shown_where(ty, |var| self.is_scalar(var))
    }

    pub fn shown_where(&self, ty: &Ty, is_number: impl Fn(TypeVar) -> bool) -> Ty {
        let resolved = self.finish(ty);
        let mut vars = BTreeSet::new();
        resolved.free_vars(&mut vars);
        vars.into_iter()
            .filter(|var| is_number(*var))
            .fold(resolved, |ty, var| ty.substitute(var, &Ty::Int))
    }

    /// [`Self::resolve_row`] down the row's own links only: the labels, the
    /// presence of each and the tail are settled, and field types are left as
    /// they are, for code that finds a label or unifies one field at a time and
    /// resolves a field when it reaches it.
    pub fn resolve_spine(&self, row: &Row) -> Row {
        match row {
            Row::Var(v) => match self.row_subst.get(v) {
                Some(r) => self.resolve_spine(r),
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
                method: self.shared(method),
                at: *at,
                rest: self.shared_spine(rest),
            },
            Row::Maybe {
                label,
                pres,
                field,
                method,
                rest,
            } => match self.resolve(&Ty::Var(*pres)) {
                present if present == PRESENT => Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: field.clone(),
                    method: self.shared(method),
                    rest: self.shared_spine(rest),
                },
                absent if absent == ABSENT => self.resolve_spine(rest),
                Ty::Var(pres) => Row::Maybe {
                    label: label.clone(),
                    pres,
                    field: field.clone(),
                    method: self.shared(method),
                    rest: self.shared_spine(rest),
                },
                _ => unreachable!("a presence variable is bound to a presence or a variable"),
            },
            Row::Empty => Row::Empty,
        }
    }

    pub fn resolve_row(&self, row: &Row) -> Row {
        self.resolved_row(row).unwrap_or_else(|| row.clone())
    }

    /// [`Self::resolved_ty`] for a row.
    pub(super) fn resolved_row(&self, row: &Row) -> Option<Row> {
        match row {
            Row::Var(v) => self
                .row_subst
                .get(v)
                .map(|bound| self.resolve_row_bound(*v, bound)),
            Row::Extend {
                label,
                field,
                method,
                at,
                rest,
            } => {
                let (new_field, new_method, new_rest) = (
                    self.resolved_ty(field),
                    self.resolved_ty(method),
                    self.resolved_row(rest),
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
            } => match self.resolve(&Ty::Var(*pres)) {
                present if present == PRESENT => Some(Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: self.shared(field),
                    method: self.shared(method),
                    rest: self.shared_row(rest),
                }),
                absent if absent == ABSENT => Some(self.resolve_row(rest)),
                Ty::Var(resolved) => {
                    let (new_field, new_method, new_rest) = (
                        self.resolved_ty(field),
                        self.resolved_ty(method),
                        self.resolved_row(rest),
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
    pub fn head<'a>(&self, ty: &'a Ty) -> Head<'a> {
        let Ty::Var(v) = ty else {
            return Head::Borrowed(ty);
        };
        let Some(mut bound) = self.subst.get(v).cloned() else {
            return Head::Borrowed(ty);
        };
        while let Ty::Var(next) = &*bound {
            let Some(deeper) = self.subst.get(next).cloned() else {
                break;
            };
            bound = deeper;
        }
        Head::Shared(bound)
    }

    pub fn occurs_deep(&self, var: TypeVar, ty: &Ty) -> bool {
        self.occurs_in(var, ty, &mut Seen::default())
    }

    pub fn occurs_row_deep(&self, var: TypeVar, row: &Row) -> bool {
        self.occurs_in_row(var, row, &mut Seen::default())
    }

    pub(super) fn occurs_in(&self, var: TypeVar, ty: &Ty, seen: &mut Seen) -> bool {
        match ty {
            Ty::Var(v) => {
                *v == var
                    || self.subst.get(v).is_some_and(|bound| {
                        seen.vars.insert(*v) && self.occurs_in(var, bound, seen)
                    })
            }
            Ty::Func(args, ret) => {
                args.iter().any(|a| self.occurs_in(var, a, seen)) || self.occurs_in(var, ret, seen)
            }
            Ty::Record(row) | Ty::Variant(row) => self.occurs_in_row(var, row, seen),
            Ty::Rec(_, body) => {
                seen.bodies.insert(Arc::as_ptr(body)) && self.occurs_in(var, body, seen)
            }
            _ => false,
        }
    }

    pub(super) fn occurs_in_row(&self, var: TypeVar, row: &Row, seen: &mut Seen) -> bool {
        match row {
            Row::Empty => false,
            Row::Var(v) => {
                *v == var
                    || self.row_subst.get(v).is_some_and(|bound| {
                        seen.row_vars.insert(*v) && self.occurs_in_row(var, bound, seen)
                    })
            }
            Row::Extend { field, rest, .. } => {
                self.occurs_in(var, field, seen) || self.occurs_in_row(var, rest, seen)
            }
            Row::Maybe {
                pres, field, rest, ..
            } => {
                (self.resolve(&Ty::Var(*pres)) != ABSENT && self.occurs_in(var, field, seen))
                    || self.occurs_in_row(var, rest, seen)
            }
        }
    }
}
