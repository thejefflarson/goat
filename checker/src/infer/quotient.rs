//! How `/` is typed (ADR 0012). A scalar quotient is a `Float`. An operand still a variable
//! flows into a `Float` as an argument would, so what a later statement says about it still
//! counts; a division of operands not yet known to be numbers or records waits.

use super::bindings::is_bare_numeral;
use super::numbers::is_certainly_number;
use super::settle::Flows;
use super::{Flow, Solver};
use crate::hir::{BinOp, Expr, Span};
use crate::kinds::{Kind, Kinds};
use crate::ty::{Ty, TypeVar};
use goat_unify::unifier::Unifier;

pub(super) struct Quotient {
    lhs: (Ty, Span),
    rhs: (Ty, Span),
    out: Ty,
}

impl Quotient {
    pub(super) fn types(&self) -> [&Ty; 3] {
        [&self.lhs.0, &self.rhs.0, &self.out]
    }
}

pub(super) fn is_quot(u: &Unifier, var: TypeVar) -> bool {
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
            self.divide_numbers(flows, [(&lhs_ty, lhs.span), (&rhs_ty, rhs.span)])
        } else if is_open(&self.u, &lhs_ty) && is_open(&self.u, &rhs_ty) {
            self.diag.note_first_use(rhs, rhs.span);
            if !(self.require(&lhs_ty, Kind::Numeric, op, lhs.span)
                && self.require(&rhs_ty, Kind::Numeric, op, rhs.span))
            {
                return lhs_ty;
            }
            let out = self.u.fresh();
            let _ = self.u.constrain(&out, Kinds::of(Kind::Quot));
            flows.pending.divisions.push(Quotient {
                lhs: (lhs_ty, lhs.span),
                rhs: (rhs_ty, rhs.span),
                out: out.clone(),
            });
            out
        } else if self.require(&lhs_ty, Kind::Quot, op, lhs.span) {
            self.join_operands(
                flows,
                ((lhs, lhs_ty), (rhs, rhs_ty)),
                Some(Kinds::of(Kind::Quot)),
            )
        } else {
            lhs_ty
        }
    }

    /// A scalar operand only has to be a number; one still a variable also flows into a `Float`.
    fn divide_numbers(&mut self, flows: &mut Flows, operands: [(&Ty, Span); 2]) -> Ty {
        for (ty, span) in operands {
            if self.require(ty, Kind::Ordered, BinOp::Div, span)
                && let Ty::Var(var) = self.u.resolve(ty)
                && !is_quot(&self.u, var)
            {
                flows.pending.flows.push(Flow {
                    producer: ty.clone(),
                    slot: Ty::Float,
                    span,
                    divided: true,
                });
            }
        }
        Ty::Float
    }

    /// Decide each division one of whose operands or whose result is now known to be a number.
    pub(super) fn divide_known_numbers(
        &mut self,
        flows: &mut Flows,
        divisions: &mut Vec<Quotient>,
    ) -> bool {
        let (known, open): (Vec<Quotient>, Vec<Quotient>) = std::mem::take(divisions)
            .into_iter()
            .partition(|q| q.types().iter().any(|t| is_certainly_number(&self.u, t)));
        *divisions = open;
        let found = !known.is_empty();
        for q in known {
            let float = self.divide_numbers(flows, [(&q.lhs.0, q.lhs.1), (&q.rhs.0, q.rhs.1)]);
            self.unify(&q.out, &float, q.rhs.1);
        }
        found
    }

    /// Operands nothing made numbers share their type with the result, a scalar of which is
    /// a `Float`.
    pub(super) fn join_quotient(&mut self, flows: &mut Flows, q: Quotient) {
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
