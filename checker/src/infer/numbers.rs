use super::bindings::swap_element;
use super::{FLOAT_FOR_INT, Flow, Flows, Outputs, Solver};
use crate::error::GoatError;
use crate::flow;
use crate::flow::{Edge, End, Scalar};
use crate::hir::{BinOp, Expr, Span};
use crate::invariant::required;
use crate::kinds::{Kind, Kinds};
use crate::ty::{Group, Row, Ty, TypeVar, field_of};
use goat_unify::unifier::Unifier;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

const JOIN_WITH_JOIN_TEXT: &str = "`+` adds numbers. To join two texts, write `join_text(a, b)`.";

/// The end of a flow `ty`, or `None` when it is neither a number nor a
/// variable, so the flow is plain unification.
pub(super) fn flow_end(u: &Unifier, ty: &Ty) -> Option<End> {
    match u.resolve(ty) {
        Ty::Int => Some(End::Fixed(Scalar::Int)),
        Ty::Float => Some(End::Fixed(Scalar::Float)),
        Ty::Var(v) if !u.store.self_defs.contains_key(&v) => Some(End::Var(v)),
        _ => None,
    }
}

/// Whether `ty` is, or may turn out to be, an `Int` or a `Float`.
pub(super) fn may_be_number(u: &Unifier, ty: &Ty) -> bool {
    match u.resolve(ty) {
        Ty::Int | Ty::Float => true,
        Ty::Var(v) => {
            !u.store.self_defs.contains_key(&v)
                && u.store
                    .kinds
                    .get(&v)
                    .is_some_and(|kinds| kinds.can_be_number())
        }
        _ => false,
    }
}

/// Whether `ty` is an `Int`, a `Float` or a variable that must be one, so
/// whatever it flows into is a number and not a record of numbers.
pub(super) fn is_certainly_number(u: &Unifier, ty: &Ty) -> bool {
    match u.resolve(ty) {
        Ty::Int | Ty::Float => true,
        Ty::Var(v) => u.is_scalar(v),
        _ => false,
    }
}

/// Narrow a variable that flows beside a number from `Numeric`, which a
/// record also satisfies, to a number. A clash is reported when the flow
/// is solved.
pub(super) fn require_number(u: &mut Unifier, ty: &Ty) {
    if matches!(ty, Ty::Var(_)) {
        let _ = u.constrain(ty, Kinds::of(Kind::Ordered));
    }
}

/// The type of a whole-number literal: an unknown `Int` or `Float`. If
/// nothing decides, [`default_numbers`] makes it `Int`.
pub(super) fn literal(u: &mut Unifier) -> Ty {
    let var = u.fresh_id();
    u.store.set_kinds(var, Kinds::of(Kind::Literal));
    Ty::Var(var)
}

/// Settle every number whose type nothing decided as `Int`, except one in
/// a function's type, which stays free for each call to decide.
pub(super) fn default_numbers(u: &mut Unifier, out: &Outputs) {
    let generalized: HashSet<TypeVar> = out
        .schemes
        .values()
        .flat_map(|scheme| scheme.vars.iter().copied())
        .collect();
    let undecided: Vec<TypeVar> = u
        .store
        .kinds
        .iter()
        .filter(|(var, kinds)| kinds.is_scalar() && !generalized.contains(var))
        .map(|(var, _)| var)
        .collect();
    for var in undecided {
        let floor = u.store.kinds.get(&var).is_some_and(|kinds| kinds.is_quot());
        u.bind_var(var, if floor { Ty::Float } else { Ty::Int });
    }
}

impl Solver {
    /// A number in a `_` slot of a payload flows into the slot the rest of the
    /// group value already uses, so one `Float` among `Int`s makes the whole
    /// value hold `Float`s and no item's type is left apart. A slot written
    /// with a type does not widen.
    pub(super) fn share_slot(
        &mut self,
        flows: &mut Flows,
        payload: &mut Ty,
        (group, tag, slot): (&Group, &str, usize),
        span: Span,
    ) {
        let Some(item) = swap_element(payload, slot, Ty::Unit) else {
            return;
        };
        if !may_be_number(&self.u, &item) {
            swap_element(payload, slot, item);
            return;
        }
        let rests: Vec<Ty> = match payload {
            Ty::Record(row) => group
                .tails_of(tag)
                .into_iter()
                .filter_map(|tail| field_of(row, &tail.to_string()).cloned())
                .collect(),
            _ => Vec::new(),
        };
        let known = rests
            .iter()
            .find_map(|rest| self.field_of_tag(rest, tag, slot));
        let slot_ty = match known {
            Some(element) if flow_end(&self.u, &element).is_none() => {
                swap_element(payload, slot, item);
                return;
            }
            Some(element) => element,
            None => self.u.fresh(),
        };
        if is_certainly_number(&self.u, &item) {
            let resolved = self.u.resolve(&slot_ty);
            require_number(&mut self.u, &resolved);
        }
        flows.pending.push(Flow {
            producer: item,
            slot: slot_ty.clone(),
            span,
        });
        swap_element(payload, slot, slot_ty);
    }

    /// Solve every flow still waiting, once the whole program is inferred.
    pub(super) fn solve_all_flows(&mut self, flows: &mut Flows) {
        let mut all: Vec<Flow> = flows.members.drain().flat_map(|(_, f)| f).collect();
        all.append(&mut flows.pending);
        self.solve_flows(all);
    }

    /// Unify and drop every flow with an end that is neither a number nor a
    /// variable. Unifying can turn another flow's variable into such a type,
    /// so the flows on a variable are looked at again when it is bound; this
    /// visits each flow once per variable it waits on, not once per pass.
    pub(super) fn unify_flows_without_numbers(&mut self, flows: &mut Vec<Flow>) {
        let mut removed = vec![false; flows.len()];
        let mut waiting: HashMap<TypeVar, Vec<usize>> = HashMap::new();
        let mut queue: Vec<usize> = (0..flows.len()).rev().collect();
        while let Some(i) = queue.pop() {
            if removed[i] {
                continue;
            }
            let (producer, slot) = (&flows[i].producer, &flows[i].slot);
            let ends = [flow_end(&self.u, producer), flow_end(&self.u, slot)];
            if let [Some(p), Some(s)] = ends {
                for end in [p, s] {
                    if let End::Var(v) = end {
                        waiting.entry(v).or_default().push(i);
                    }
                }
                continue;
            }
            removed[i] = true;
            let vars: Vec<TypeVar> = [producer, slot]
                .iter()
                .filter_map(|ty| match self.u.resolve(ty) {
                    Ty::Var(v) => Some(v),
                    _ => None,
                })
                .collect();
            let span = flows[i].span;
            let (producer, slot) = (flows[i].producer.clone(), flows[i].slot.clone());
            self.unify(&producer, &slot, span);
            for v in vars {
                queue.extend(waiting.remove(&v).into_iter().flatten());
            }
        }
        let mut index = 0;
        flows.retain(|_| {
            index += 1;
            !removed[index - 1]
        });
        // Binding a variable inside a type can reach flows not waiting on it.
        loop {
            let before = flows.len();
            let kept = std::mem::take(flows);
            *flows = kept
                .into_iter()
                .filter_map(|f| {
                    if flow_end(&self.u, &f.producer).is_some()
                        && flow_end(&self.u, &f.slot).is_some()
                    {
                        return Some(f);
                    }
                    self.unify(&f.producer, &f.slot, f.span);
                    None
                })
                .collect();
            if flows.len() == before {
                break;
            }
        }
    }

    /// Decide the flows of a binding about to be generalized (ADR 0040): each
    /// variable takes the join of what flows into it, variables nothing
    /// decides become one, and a `Float` that would become an `Int` is an
    /// error. An `Int` that widens needs nothing here: its node keeps its type
    /// and mono converts it where its slot is a `Float`.
    pub(super) fn solve_flows(&mut self, flows: Vec<Flow>) {
        let mut flows = flows;
        self.unify_flows_without_numbers(&mut flows);
        let end = |ty: &Ty| {
            required(
                flow_end(&self.u, ty),
                "a kept flow ends in a number or a variable",
            )
        };
        let edges: Vec<Edge> = flows
            .iter()
            .map(|f| Edge {
                producer: end(&f.producer),
                slot: end(&f.slot),
            })
            .collect();
        let solution = flow::solve(&edges);
        let mut spans: HashMap<TypeVar, Span> = HashMap::new();
        for (flow, edge) in flows.iter().zip(&edges) {
            for end in [edge.producer, edge.slot] {
                if let End::Var(v) = end {
                    spans.entry(v).or_insert(flow.span);
                }
            }
        }
        for (var, scalar) in solution.bound {
            let floor = self
                .u
                .store
                .kinds
                .get(&var)
                .is_some_and(|kinds| kinds.is_quot());
            let ty = match scalar {
                Scalar::Int if floor => Ty::Float,
                Scalar::Int => Ty::Int,
                Scalar::Float => Ty::Float,
            };
            self.unify(&Ty::Var(var), &ty, spans[&var]);
        }
        for group in solution.joined {
            for pair in group.windows(2) {
                self.unify(&Ty::Var(pair[0]), &Ty::Var(pair[1]), spans[&pair[0]]);
            }
        }
        for at in solution.narrowed {
            self.diag
                .errors
                .push(GoatError::new(flows[at].span, FLOAT_FOR_INT));
        }
    }

    /// The type of `lhs op rhs` given its operands' types. Called after the
    /// operands are inferred, not around them, so it adds nothing to the stack
    /// depth of a long chain of operators.
    #[inline(never)]
    pub(super) fn type_bin(
        &mut self,
        flows: &mut Flows,
        expr: &Expr,
        op: BinOp,
        (lhs, lhs_ty): (&Expr, Ty),
        (rhs, rhs_ty): (&Expr, Ty),
    ) -> Ty {
        self.diag.note_first_use(lhs, lhs.span);
        let operands = ((lhs, lhs_ty), (rhs, rhs_ty));
        if op == BinOp::Div {
            self.type_division(flows, op, operands)
        } else if op.is_arithmetic() {
            let (lhs, lhs_ty) = &operands.0;
            if op == BinOp::Add
                && [lhs_ty, &operands.1.1]
                    .into_iter()
                    .any(|ty| self.u.resolve(ty) == Ty::Str)
            {
                self.diag
                    .errors
                    .push(GoatError::new(expr.span, JOIN_WITH_JOIN_TEXT));
                return lhs_ty.clone();
            }
            if self.require(lhs_ty, Kind::Numeric, op, lhs.span) {
                return self.join_operands(flows, operands, Some(Kinds::of(Kind::Numeric)));
            }
            lhs_ty.clone()
        } else {
            let ty = self.join_operands(flows, operands, None);
            if self.require(&ty, Kind::Eq, op, expr.span)
                && matches!(op, BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte)
                && matches!(self.u.resolve(&ty), Ty::Foreign(_))
            {
                self.diag.errors.push(GoatError::new(
                    expr.span,
                    format!(
                        "`{}` can't order {}s, only compare them with `==` and `!=`",
                        op.symbol(),
                        self.diag.text(&self.u.resolve(&ty))
                    ),
                ));
            }
            Ty::Bool
        }
    }

    /// The type both operands share (ADR 0040).
    pub(super) fn join_operands(
        &mut self,
        flows: &mut Flows,
        ((lhs, lhs_ty), (rhs, rhs_ty)): ((&Expr, Ty), (&Expr, Ty)),
        kinds: Option<Kinds>,
    ) -> Ty {
        self.diag.note_first_use(rhs, rhs.span);
        let joined = self.join(
            flows,
            [(&lhs_ty, lhs.span), (&rhs_ty, rhs.span)],
            kinds,
            |solver| solver.unify_use(rhs, &rhs_ty, &lhs_ty, rhs.span),
        );
        joined.unwrap_or(lhs_ty)
    }

    /// `/` always yields a `Float`; a record of numbers divides field by field,
    /// so each field has to be a `Float`. Operands that are not yet known to be
    /// numbers or a record are joined as `+` joins them, at the kind `Quot`: the
    /// result is their shared type, and a scalar it settles to is a `Float`.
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
            self.require_quotient_operand(&lhs_ty, op, lhs.span);
            self.require_quotient_operand(&rhs_ty, op, rhs.span);
            Ty::Float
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

    /// The type two scalar operands, branches or elements share. `Int` beside
    /// `Float` is a `Float` and mono converts the `Int` side; a pair that is
    /// not decided yet becomes two flows into a fresh slot, solved when the
    /// binding is generalized; anything else is `unify_eagerly`, so the errors
    /// about it read as ever. `None` means the caller keeps the first type.
    pub(super) fn join(
        &mut self,
        flows: &mut Flows,
        [(a, a_span), (b, b_span)]: [(&Ty, Span); 2],
        kinds: Option<Kinds>,
        unify_eagerly: impl FnOnce(&mut Solver),
    ) -> Option<Ty> {
        let (ra, rb) = (self.u.resolve(a), self.u.resolve(b));
        match (&ra, &rb) {
            (Ty::Int, Ty::Int) | (Ty::Float, Ty::Float) => return None,
            (Ty::Int, Ty::Float) | (Ty::Float, Ty::Int) => return Some(Ty::Float),
            _ => {}
        }
        let is_var = |ty: &Ty| matches!(ty, Ty::Var(v) if !self.u.store.self_defs.contains_key(v));
        let decided = |ty: &Ty| matches!(ty, Ty::Int | Ty::Float);
        let numeric = may_be_number(&self.u, &ra) || may_be_number(&self.u, &rb);
        let open = (is_var(&ra) || decided(&ra)) && (is_var(&rb) || decided(&rb));
        if !(numeric && open) {
            unify_eagerly(self);
            return None;
        }
        let slot = self.u.fresh();
        if let Some(kinds) = kinds {
            let _ = self.u.constrain(&slot, kinds);
        }
        if is_certainly_number(&self.u, &ra) || is_certainly_number(&self.u, &rb) {
            for ty in [&slot, &ra, &rb] {
                require_number(&mut self.u, ty);
            }
        }
        for (producer, span) in [(a, a_span), (b, b_span)] {
            flows.pending.push(Flow {
                producer: producer.clone(),
                slot: slot.clone(),
                span,
            });
        }
        Some(slot)
    }

    /// A scalar operand of `/` that is still a variable is a `Quot`, as it is
    /// when joined beside another variable, so a function that divides its
    /// parameter by a numeral takes a `Float`; a settled `Int` or `Float` only
    /// has to be a number.
    pub(super) fn require_quotient_operand(&mut self, ty: &Ty, op: BinOp, span: Span) {
        if self.require(ty, Kind::Ordered, op, span) && matches!(self.u.resolve(ty), Ty::Var(_)) {
            self.require(ty, Kind::Quot, op, span);
        }
    }

    pub(super) fn require_float_fields(&mut self, ty: &Ty, span: Span) {
        match self.resolve_head(ty) {
            Ty::Record(row) => {
                let mut cursor = row;
                while let Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } = cursor
                {
                    self.require_float_fields(&field, span);
                    cursor = Arc::unwrap_or_clone(rest);
                }
            }
            _ => self.unify(ty, &Ty::Float, span),
        }
    }
}
