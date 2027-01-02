//! What a failed unification is told afterwards, from the types it left: the
//! field that may have been meant, which argument is wrong, and `=` where `==`
//! was meant. Nothing here unifies, so no verdict moves.

use super::diagnose::kind_of;
use super::{Inferer, Solver};
use crate::error::{ErrorKind, GoatError};
use crate::hir::{Expr, ExprKind, Span};
use crate::suggest::Nearest;
use crate::ty::{Row, Ty, surface_name};
use std::collections::{BTreeMap, HashSet};

/// How far into two types a difference is looked for, which also bounds the
/// walk around a recursive type.
const DEPTH: usize = 8;

/// The pairs of types a walk has been to, so that a recursive type's many
/// mentions of itself are followed once and not once per route to them.
type Visited = HashSet<(Ty, Ty)>;

/// The entries of a row, and whether they are all of them.
struct Entries {
    fields: BTreeMap<String, Ty>,
    closed: bool,
}

impl Entries {
    fn of(mut row: Row) -> Entries {
        let mut fields = BTreeMap::new();
        let mut certain = true;
        loop {
            match row {
                Row::Extend {
                    label, field, rest, ..
                } => {
                    fields.entry(label).or_insert_with(|| (*field).clone());
                    row = (*rest).clone();
                }
                Row::Maybe { rest, .. } => {
                    certain = false;
                    row = (*rest).clone();
                }
                Row::Empty | Row::Var(_) => {
                    let closed = certain && row == Row::Empty;
                    return Entries { fields, closed };
                }
            }
        }
    }

    fn lacks(&self, label: &str) -> bool {
        self.closed && !self.fields.contains_key(label)
    }

    fn shared<'a>(&'a self, other: &'a Entries) -> impl Iterator<Item = (&'a Ty, &'a Ty)> {
        self.fields
            .iter()
            .filter_map(|(label, ty)| Some((ty, other.fields.get(label)?)))
    }
}

impl Solver {
    /// Adds the field that may have been meant to each missing field raised
    /// from `before` on, by unifying `a` with `b`.
    pub(super) fn suggest_fields(&mut self, before: usize, a: &Ty, b: &Ty) {
        for at in before..self.diag.errors.len() {
            let error = &self.diag.errors[at];
            if error.kind != ErrorKind::MissingField {
                continue;
            }
            let Some(label) = error.subject.as_deref() else {
                continue;
            };
            let mut visited = Visited::new();
            let Some(near) = self.near_field(label, (a, b), DEPTH, &mut visited) else {
                continue;
            };
            let near = format!(", but it has `{near}`. Check the spelling.");
            self.diag.errors[at].message.push_str(&near);
        }
    }

    /// The field of whichever record lacks `label` that is spelled like it,
    /// looking for that record where `a` and `b` meet.
    fn near_field(
        &self,
        label: &str,
        (a, b): (&Ty, &Ty),
        depth: usize,
        visited: &mut Visited,
    ) -> Option<String> {
        let depth = depth.checked_sub(1)?;
        if !visited.insert((a.clone(), b.clone())) {
            return None;
        }
        let mut within = |pair: (&Ty, &Ty)| self.near_field(label, pair, depth, visited);
        match (self.resolve_head(a), self.resolve_head(b)) {
            (Ty::Record(a), Ty::Record(b)) => {
                let (a, b) = (Entries::of(a), Entries::of(b));
                let lacking = [(&a, &b), (&b, &a)]
                    .into_iter()
                    .find(|(one, other)| one.lacks(label) && other.fields.contains_key(label));
                match lacking {
                    Some((one, _)) => {
                        let has = one.fields.keys().map(String::as_str);
                        Nearest::among(label, has).map(str::to_string)
                    }
                    None => a.shared(&b).find_map(&mut within),
                }
            }
            (Ty::Variant(a), Ty::Variant(b)) => {
                Entries::of(a).shared(&Entries::of(b)).find_map(&mut within)
            }
            (Ty::Func(a, a_ret), Ty::Func(b, b_ret)) => a
                .iter()
                .zip(&b)
                .chain([(&*a_ret, &*b_ret)])
                .find_map(within),
            _ => None,
        }
    }

    /// Whether `a` and `b` are visibly not one type. An open end or an unknown
    /// clashes with nothing, and neither do the two kinds of number, which an
    /// argument widens between.
    fn clashes(&self, (a, b): (&Ty, &Ty), depth: usize, visited: &mut Visited) -> bool {
        let Some(depth) = depth.checked_sub(1) else {
            return false;
        };
        if !visited.insert((a.clone(), b.clone())) {
            return false;
        }
        let mut within = |pair: (&Ty, &Ty)| self.clashes(pair, depth, visited);
        let mut rows = |a: Row, b: Row| {
            let (a, b) = (Entries::of(a), Entries::of(b));
            a.fields.keys().any(|label| b.lacks(label))
                || b.fields.keys().any(|label| a.lacks(label))
                || a.shared(&b).any(&mut within)
        };
        match (self.resolve_head(a), self.resolve_head(b)) {
            (Ty::Var(_), _) | (_, Ty::Var(_)) => false,
            (Ty::Int | Ty::Float, Ty::Int | Ty::Float) => false,
            (Ty::Record(a), Ty::Record(b)) | (Ty::Variant(a), Ty::Variant(b)) => rows(a, b),
            (Ty::Func(a, a_ret), Ty::Func(b, b_ret)) => {
                a.len() != b.len() || a.iter().zip(&b).chain([(&*a_ret, &*b_ret)]).any(within)
            }
            (a, b) => a != b,
        }
    }
}

impl Inferer {
    /// Moves a clash between a call and its function from the whole call onto
    /// the argument that causes it. The first `skip` arguments are not written
    /// as arguments.
    pub(super) fn point_at_argument(
        &mut self,
        before: usize,
        call: Span,
        (params, args): (&[Ty], &[Expr]),
        skip: usize,
    ) {
        let wrong = params.iter().zip(args).skip(skip).find(|(param, arg)| {
            self.node_ty(arg.id).is_some_and(|given| {
                let mut visited = Visited::new();
                self.solver.clashes((param, &given), DEPTH, &mut visited)
            })
        });
        let Some((_, wrong)) = wrong else {
            return;
        };
        for error in &mut self.solver.diag.errors[before..] {
            if error.span == call
                && matches!(error.kind, ErrorKind::Mismatch | ErrorKind::MissingField)
            {
                error.span = wrong.span;
            }
        }
    }

    /// Says that `=` does not compare, when a yes-or-no question turned out to
    /// be a binding.
    pub(super) fn explain_binding_condition(&mut self, before: usize, condition: &Expr, ty: &Ty) {
        let ExprKind::Let {
            name,
            value,
            rest: None,
            ..
        } = &condition.kind
        else {
            return;
        };
        let name = surface_name(name);
        if name == "_"
            || !self.solver.diag.errors[before..]
                .first()
                .is_some_and(|e| e.kind == ErrorKind::Mismatch)
        {
            return;
        }
        let found = self.solver.u.shown(&self.solver.resolve_head(ty));
        let found = kind_of(&found, &self.solver.diag.names);
        let binding = Span {
            end: value.span.end,
            ..condition.span
        };
        let value = self.quoted(value.span);
        self.solver.diag.errors.truncate(before);
        self.solver.diag.errors.push(
            GoatError::new(
                binding,
                format!(
                    "`=` gives `{name}` a value, so this is {found}, not true or false. \
                     To compare, write `{name} == {value}`."
                ),
            )
            .of_kind(ErrorKind::Mismatch),
        );
    }
}
