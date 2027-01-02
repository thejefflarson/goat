use super::bindings::swap_element;
use super::quotient::is_quot;
use super::settle::Flows;
use super::{DividedFields, FLOAT_FOR_INT, Flow, Outputs, Solver};
use crate::error::GoatError;
use crate::flow;
use crate::flow::{Edge, End, Scalar};
use crate::hir::{BinOp, Expr, Span};
use crate::invariant::required;
use crate::kinds::{Kind, Kinds, Leaf};
use crate::ty::{Group, Row, Ty, TypeVar, field_of};
use goat_unify::unifier::Unifier;
use std::collections::{BTreeSet, HashMap, HashSet};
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

/// Whether `ty` is a number, or a variable nothing yet says is not one.
pub(super) fn could_be_number(u: &Unifier, ty: &Ty) -> bool {
    match u.resolve(ty) {
        Ty::Int | Ty::Float => true,
        Ty::Var(v) => {
            !u.store.self_defs.contains_key(&v)
                && u.store
                    .kinds
                    .get(&v)
                    .is_none_or(|kinds| kinds.allows(Leaf::Float) || kinds.allows(Leaf::Int))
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
        if !could_be_number(&self.u, &item) {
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
        self.apply_tag_type(&item, span);
        self.note_flow(&item, &slot_ty);
        flows.pending.flows.push(Flow {
            producer: item,
            slot: slot_ty.clone(),
            span,
            divided: false,
        });
        swap_element(payload, slot, slot_ty);
    }

    /// Unify and drop every flow with an end that is neither a number nor a
    /// variable. Unifying can turn another flow's variable into such a type,
    /// so the flows on a variable are looked at again when it is bound; this
    /// visits each flow once per variable it waits on, not once per pass.
    pub(super) fn unify_flows_without_numbers(&mut self, flows: &mut Vec<Flow>) {
        let mut said = HashSet::new();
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
            self.unify_flow(&producer, &slot, span, &mut said);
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
                    self.unify_flow(&f.producer, &f.slot, f.span, &mut said);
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
        let mut edges: Vec<Edge> = flows
            .iter()
            .map(|f| Edge {
                producer: end(&f.producer),
                slot: end(&f.slot),
            })
            .collect();
        let divided = divided_parameters(&flows, &edges);
        edges.extend(divided.iter().map(|&var| float_into(var)));
        let only_divided = &divided - &used_beside_division(&flows, &edges);
        edges.extend(int_parameters(&edges).into_iter().map(|var| Edge {
            producer: End::Fixed(Scalar::Int),
            slot: End::Var(var),
        }));
        let mut solution = flow::solve(&edges);
        let mut spans: HashMap<TypeVar, Span> = HashMap::new();
        for (flow, edge) in flows.iter().zip(&edges) {
            for end in [edge.producer, edge.slot] {
                if let End::Var(v) = end {
                    spans.entry(v).or_insert(flow.span);
                }
            }
        }
        let ints = solution.bound.iter().filter(|(_, s)| *s == Scalar::Int);
        // A quotient's variable is never an `Int`, so nor is a slot it flows into.
        let floors: BTreeSet<TypeVar> = ints
            .map(|(var, _)| *var)
            .filter(|var| is_quot(&self.u, *var))
            .collect();
        if !floors.is_empty() {
            edges.extend(floors.iter().map(|&var| float_into(var)));
            solution = flow::solve(&edges);
        }
        for (var, scalar) in solution.bound {
            // Left a variable of kind `Quot`, which is a `Float`, so that a whole number given
            // for it later is refused by a message about `/`.
            if only_divided.contains(&var) {
                self.require(&Ty::Var(var), Kind::Quot, BinOp::Div, spans[&var]);
                continue;
            }
            let floor = floors.contains(&var);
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
        let unknown = [&ra, &rb].iter().all(|ty| could_be_number(&self.u, ty));
        if !((numeric || unknown) && open) {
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
            self.note_flow(producer, &slot);
            flows.pending.flows.push(Flow {
                producer: producer.clone(),
                slot: slot.clone(),
                span,
                divided: false,
            });
        }
        Some(slot)
    }

    /// Make each field of the divided type `ty` a `Float`, looking once at each part: a
    /// record can contain itself (ADR 0032), and records can share parts.
    pub(super) fn require_float_fields(&mut self, ty: &Ty, span: Span) {
        self.float_parts(ty, span, &mut Seen::new());
    }

    fn float_parts(&mut self, ty: &Ty, span: Span, seen: &mut Seen) {
        match self.one_level(ty, seen) {
            Some(Ty::Record(row)) => {
                let mut cursor = self.u.resolve_spine(&row);
                while let Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } = cursor
                {
                    if seen
                        .insert(Arc::as_ptr(&field), Arc::clone(&field))
                        .is_none()
                    {
                        self.float_parts(&field, span, seen);
                    }
                    cursor = Arc::unwrap_or_clone(rest);
                }
                // The fields the row does not name yet are divided too (ADR 0012).
                self.require(&Ty::Record(cursor), Kind::Quot, BinOp::Div, span);
            }
            Some(Ty::Var(var)) if !self.u.is_scalar(var) => {
                self.diag.divided_unknown_field = true;
                match self.diag.divided_fields {
                    DividedFields::Float => self.unify(ty, &Ty::Float, span),
                    DividedFields::Numeric => {
                        self.require(ty, Kind::Quot, BinOp::Div, span);
                    }
                }
            }
            Some(_) => self.unify(ty, &Ty::Float, span),
            None => {}
        }
    }

    /// The outermost constructor of `ty` with its parts left unresolved, so a part met twice
    /// is the same allocation. `None` for a recursive type already in `seen`, whose every
    /// unfolding builds its parts anew.
    fn one_level(&self, ty: &Ty, seen: &mut Seen) -> Option<Ty> {
        let mut head = ty.clone();
        while let Ty::Var(var) = head {
            let store = &self.u.store;
            match store.subst.get(&var).or_else(|| store.self_defs.get(&var)) {
                Some(next) => head = (**next).clone(),
                None => break,
            }
        }
        match &head {
            Ty::Rec(_, body) => seen
                .insert(Arc::as_ptr(body), Arc::clone(body))
                .is_none()
                .then(|| self.u.resolve(&head).unfold_head()),
            _ => Some(head),
        }
    }
}

/// The types [`Solver::require_float_fields`] has looked at, by address, each kept alive so
/// that no other type can take its address.
type Seen = HashMap<*const Ty, Arc<Ty>>;

fn float_into(var: TypeVar) -> Edge {
    Edge {
        producer: End::Fixed(Scalar::Float),
        slot: End::Var(var),
    }
}

/// The variables that flow into an `Int` and that nothing flows into: each an `Int`, which
/// widens wherever else it goes.
fn int_parameters(edges: &[Edge]) -> BTreeSet<TypeVar> {
    let fed: BTreeSet<TypeVar> = edges
        .iter()
        .filter_map(|edge| match edge.slot {
            End::Var(var) => Some(var),
            End::Fixed(_) => None,
        })
        .collect();
    edges
        .iter()
        .filter_map(|edge| match (edge.producer, edge.slot) {
            (End::Var(var), End::Fixed(Scalar::Int)) if !fed.contains(&var) => Some(var),
            _ => None,
        })
        .collect()
}

/// The variables of the flows other than the ones `/` asked for.
fn used_beside_division(flows: &[Flow], edges: &[Edge]) -> BTreeSet<TypeVar> {
    let others = flows.iter().zip(edges).filter(|(flow, _)| !flow.divided);
    others
        .flat_map(|(_, edge)| [edge.producer, edge.slot])
        .filter_map(|end| match end {
            End::Var(var) => Some(var),
            End::Fixed(_) => None,
        })
        .collect()
}

/// The variables that reach an operand of `/` and that no number flows into: each a `Float`.
fn divided_parameters(flows: &[Flow], edges: &[Edge]) -> BTreeSet<TypeVar> {
    let mut into: HashMap<TypeVar, Vec<TypeVar>> = HashMap::new();
    let mut out_of: HashMap<TypeVar, Vec<TypeVar>> = HashMap::new();
    let (mut divided, mut fed) = (Vec::new(), Vec::new());
    for (flow, edge) in flows.iter().zip(edges) {
        match (edge.producer, edge.slot) {
            (End::Var(p), End::Var(s)) => {
                into.entry(s).or_default().push(p);
                out_of.entry(p).or_default().push(s);
            }
            (End::Fixed(_), End::Var(s)) => fed.push(s),
            (End::Var(p), End::Fixed(_)) if flow.divided => divided.push(p),
            _ => {}
        }
    }
    let reach = |mut queue: Vec<TypeVar>, next: &HashMap<TypeVar, Vec<TypeVar>>| {
        let mut seen = BTreeSet::new();
        while let Some(var) = queue.pop() {
            if seen.insert(var) {
                queue.extend(next.get(&var).into_iter().flatten());
            }
        }
        seen
    };
    let fed = reach(fed, &out_of);
    &reach(divided, &into) - &fed
}
