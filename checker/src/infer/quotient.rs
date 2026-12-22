//! When `/` makes an operand a `Float` (ADR 0012).
//!
//! A program is first inferred with the demand made at the `/` itself. A later
//! statement that needs that operand to be an `Int` then fails, though the same
//! statements the other way round are accepted. A program rejected after such a
//! demand is inferred again with every demand waiting until a binding
//! generalizes over the operand, or the program ends. Keeping the first answer
//! when there is one leaves the type of every program it accepts as it is.
//! When both runs fail, the second's errors are reported if they are some of the
//! first's, which leaves out a clash only the early demand made.

use super::bindings::is_bare_numeral;
use super::numbers::is_certainly_number;
use super::{Flows, RESOLVE_DEPTHS, Scope, Solver};
use crate::hir::{BinOp, Expr, Span};
use crate::invariant::required;
use crate::kinds::{Kind, Kinds};
use crate::ty::{Ty, TypeVar};
use goat_unify::env::track;
use goat_unify::unifier::Unifier;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Division {
    #[default]
    Now,
    Later,
}

/// How this pass decides `/`, and the divisions it has not decided.
#[derive(Default)]
pub(super) struct Quotients {
    pub(super) division: Division,
    /// Whether this pass made a variable a `Float` at a `/`, so that deciding later could
    /// answer differently.
    pub(super) forced: bool,
    /// Operands of a division of numbers, each a `Float` unless it proves to be an `Int`.
    floats: BTreeMap<TypeVar, Span>,
    /// Divisions not yet known to be of numbers or of records.
    open: Vec<Quotient>,
}

struct Quotient {
    lhs: (Ty, Span),
    rhs: (Ty, Span),
    out: Ty,
}

impl Quotients {
    pub(super) fn deciding(division: Division) -> Self {
        Quotients {
            division,
            ..Quotients::default()
        }
    }

    /// Those of `vars` a flow may only make a `Float`, as the division has or will.
    pub(super) fn float_only(&self, u: &Unifier, vars: Vec<TypeVar>) -> BTreeSet<TypeVar> {
        if vars.is_empty() {
            return BTreeSet::new();
        }
        let waiting = self.floats.keys().map(|&v| Ty::Var(v));
        let waiting: BTreeSet<TypeVar> = waiting
            .chain(self.open.iter().map(|q| q.lhs.0.clone()))
            .filter_map(|ty| match u.resolve(&ty) {
                Ty::Var(v) => Some(v),
                _ => None,
            })
            .collect();
        vars.into_iter()
            .filter(|var| waiting.contains(var) || is_quot(u, *var))
            .collect()
    }

    /// The variables of the open divisions, which no binding may generalize before the
    /// division is decided.
    pub(super) fn open_vars(&self, u: &Unifier) -> BTreeSet<TypeVar> {
        free_vars(
            u,
            self.open.iter().flat_map(|q| [&q.lhs.0, &q.rhs.0, &q.out]),
        )
    }
}

impl Quotient {
    fn is_due(&self, u: &Unifier, binding: Option<&Binding>) -> bool {
        let operands = [&self.lhs.0, &self.rhs.0];
        binding.is_none_or(|b| {
            b.generalizes(u, [&self.lhs.0, &self.rhs.0, &self.out]) && !b.holds(u, operands)
        })
    }
}

/// A binding about to generalize: the scope its type is read against, and that type's variables.
struct Binding<'a> {
    scope: &'a Scope,
    selves: BTreeSet<TypeVar>,
    vars: BTreeSet<TypeVar>,
}

impl<'a> Binding<'a> {
    fn new(u: &mut Unifier, scope: &'a mut Scope, tys: &[Ty]) -> Self {
        scope.sync(u);
        let selves = required(
            track::receiver_vars(&u.store, &RESOLVE_DEPTHS),
            "a type is bound more than a million levels deep, or a presence is not a presence",
        );
        Binding {
            scope,
            selves,
            vars: free_vars(u, tys),
        }
    }

    /// Whether a later use in scope can still say more about a variable of `tys`.
    fn holds<'t>(&self, u: &Unifier, tys: impl IntoIterator<Item = &'t Ty>) -> bool {
        free_vars(u, tys)
            .into_iter()
            .any(|v| self.scope.mentions(u, v) || self.selves.contains(&v))
    }

    fn generalizes<'t>(&self, u: &Unifier, tys: impl IntoIterator<Item = &'t Ty>) -> bool {
        !free_vars(u, tys).is_disjoint(&self.vars)
    }
}

fn free_vars<'t>(u: &Unifier, tys: impl IntoIterator<Item = &'t Ty>) -> BTreeSet<TypeVar> {
    let mut vars = BTreeSet::new();
    for ty in tys {
        u.resolve(ty).free_vars(&mut vars);
    }
    vars
}

fn is_quot(u: &Unifier, var: TypeVar) -> bool {
    u.store.kinds.get(&var).is_some_and(|kinds| kinds.is_quot())
}

fn is_open(u: &Unifier, ty: &Ty) -> bool {
    matches!(u.resolve(ty), Ty::Var(v) if !u.store.self_defs.contains_key(&v))
}

impl Solver {
    /// `/` always yields a `Float`; a record of numbers divides field by field,
    /// so each field has to be a `Float`. Operands not yet known to be numbers
    /// or a record give a result of kind `Quot` and are decided later.
    pub(super) fn type_division(
        &mut self,
        flows: &mut Flows,
        op: BinOp,
        ((lhs, lhs_ty), (rhs, rhs_ty)): ((&Expr, Ty), (&Expr, Ty)),
    ) -> Ty {
        let is_record = |ty: &Ty| matches!(self.resolve_head(ty), Ty::Record(_));
        if is_record(&lhs_ty) || is_record(&rhs_ty) {
            if self.require(&lhs_ty, Kind::Numeric, op, lhs.span) {
                self.unify_use(rhs, &rhs_ty, &lhs_ty, rhs.span);
                self.require_float_fields(&lhs_ty, lhs.span);
            }
            lhs_ty
        } else if is_certainly_number(&self.u, &lhs_ty) || is_certainly_number(&self.u, &rhs_ty) {
            for (operand, ty) in [(lhs, &lhs_ty), (rhs, &rhs_ty)] {
                if is_bare_numeral(operand) {
                    self.require(ty, Kind::Quot, op, operand.span);
                }
            }
            self.divide_numbers([(&lhs_ty, lhs.span), (&rhs_ty, rhs.span)])
        } else if self.quotients.division == Division::Later
            && is_open(&self.u, &lhs_ty)
            && is_open(&self.u, &rhs_ty)
        {
            self.diag.note_first_use(rhs, rhs.span);
            if !(self.require(&lhs_ty, Kind::Numeric, op, lhs.span)
                && self.require(&rhs_ty, Kind::Numeric, op, rhs.span))
            {
                return lhs_ty;
            }
            let out = self.u.fresh();
            let _ = self.u.constrain(&out, Kinds::of(Kind::Quot));
            self.quotients.open.push(Quotient {
                lhs: (lhs_ty, lhs.span),
                rhs: (rhs_ty, rhs.span),
                out: out.clone(),
            });
            out
        } else if self.require(&lhs_ty, Kind::Quot, op, lhs.span) {
            self.quotients.forced |= is_open(&self.u, &lhs_ty);
            self.join_operands(
                flows,
                ((lhs, lhs_ty), (rhs, rhs_ty)),
                Some(Kinds::of(Kind::Quot)),
            )
        } else {
            lhs_ty
        }
    }

    /// A scalar operand only has to be a number; one still a variable is also made a
    /// `Float`, now or later.
    fn divide_numbers(&mut self, operands: [(&Ty, Span); 2]) -> Ty {
        for (ty, span) in operands {
            if self.require(ty, Kind::Ordered, BinOp::Div, span)
                && let Ty::Var(var) = self.u.resolve(ty)
                && !is_quot(&self.u, var)
            {
                match self.quotients.division {
                    Division::Now => {
                        self.quotients.forced = true;
                        self.require(ty, Kind::Quot, BinOp::Div, span);
                    }
                    Division::Later => {
                        self.quotients.floats.entry(var).or_insert(span);
                    }
                }
            }
        }
        Ty::Float
    }

    /// Decide the divisions a binding is about to generalize over: those in `bound`'s types
    /// whose operands nothing in scope mentions. With no binding, at the end of the program,
    /// decide every one. Divisions of numbers go first, so what they learn about a shared
    /// operand does not depend on which was written first. The caller then solves its flows and
    /// calls [`Self::settle_floats`].
    pub(super) fn settle_quotients(
        &mut self,
        flows: &mut Flows,
        bound: Option<(&mut Scope, &[Ty])>,
    ) {
        if self.quotients.open.is_empty() {
            return;
        }
        let binding = bound.map(|(scope, tys)| Binding::new(&mut self.u, scope, tys));
        let binding = binding.as_ref();
        loop {
            let (ready, waiting): (Vec<Quotient>, Vec<Quotient>) =
                std::mem::take(&mut self.quotients.open)
                    .into_iter()
                    .partition(|q| {
                        (is_certainly_number(&self.u, &q.lhs.0)
                            || is_certainly_number(&self.u, &q.rhs.0))
                            && q.is_due(&self.u, binding)
                    });
            self.quotients.open = waiting;
            if ready.is_empty() {
                break;
            }
            for q in ready {
                let float = self.divide_numbers([(&q.lhs.0, q.lhs.1), (&q.rhs.0, q.rhs.1)]);
                self.unify(&q.out, &float, q.rhs.1);
            }
        }
        let (due, waiting): (Vec<Quotient>, Vec<Quotient>) =
            std::mem::take(&mut self.quotients.open)
                .into_iter()
                .partition(|q| q.is_due(&self.u, binding));
        self.quotients.open = waiting;
        for q in due {
            self.join_quotient(flows, q);
        }
    }

    /// Make a `Float` of each waiting operand a binding is about to generalize over, or with no
    /// binding of every one. An operand its flows proved an `Int` is done.
    pub(super) fn settle_floats(&mut self, bound: Option<(&mut Scope, &[Ty])>) {
        if self.quotients.floats.is_empty() {
            return;
        }
        let binding = bound.map(|(scope, tys)| Binding::new(&mut self.u, scope, tys));
        let binding = binding.as_ref();
        for (var, span) in std::mem::take(&mut self.quotients.floats) {
            self.u.stats.step();
            let ty = Ty::Var(var);
            let Ty::Var(root) = self.u.resolve(&ty) else {
                continue;
            };
            if binding.is_none_or(|b| b.generalizes(&self.u, [&ty]) && !b.holds(&self.u, [&ty])) {
                self.require(&ty, Kind::Quot, BinOp::Div, span);
            } else {
                self.quotients.floats.insert(root, span);
            }
        }
    }

    /// Operands nothing made numbers share their type with the result, a scalar of which is
    /// a `Float`.
    fn join_quotient(&mut self, flows: &mut Flows, q: Quotient) {
        let Quotient {
            lhs: (lhs, lhs_span),
            rhs: (rhs, rhs_span),
            out,
        } = q;
        if !self.require(&lhs, Kind::Quot, BinOp::Div, lhs_span) {
            return;
        }
        let joined = self.join(
            flows,
            [(&lhs, lhs_span), (&rhs, rhs_span)],
            Some(Kinds::of(Kind::Quot)),
            |solver| solver.unify(&rhs, &lhs, rhs_span),
        );
        self.unify(&out, &joined.unwrap_or(lhs), rhs_span);
    }
}
