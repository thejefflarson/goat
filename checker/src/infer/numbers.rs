use super::*;
use crate::invariant::required;

/// Solve every flow still waiting, once the whole program is inferred.
pub(super) fn solve_all_flows(u: &mut Unifier, diag: &mut Diagnostics, flows: &mut Flows) {
    let mut all: Vec<Flow> = flows.members.drain().flat_map(|(_, f)| f).collect();
    all.append(&mut flows.pending);
    solve_flows(u, diag, all);
}

/// Unify and drop every flow with an end that is neither a number nor a
/// variable. Unifying can turn another flow's variable into such a type,
/// so the flows on a variable are looked at again when it is bound; this
/// visits each flow once per variable it waits on, not once per pass.
pub(super) fn unify_flows_without_numbers(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    flows: &mut Vec<Flow>,
) {
    let mut removed = vec![false; flows.len()];
    let mut waiting: HashMap<TypeVar, Vec<usize>> = HashMap::new();
    let mut queue: Vec<usize> = (0..flows.len()).rev().collect();
    while let Some(i) = queue.pop() {
        if removed[i] {
            continue;
        }
        let (producer, slot) = (&flows[i].producer, &flows[i].slot);
        let ends = [flow_end(u, producer), flow_end(u, slot)];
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
            .filter_map(|ty| match u.resolve(ty) {
                Ty::Var(v) => Some(v),
                _ => None,
            })
            .collect();
        let span = flows[i].span;
        let (producer, slot) = (flows[i].producer.clone(), flows[i].slot.clone());
        unify(u, diag, &producer, &slot, span);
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
                if flow_end(u, &f.producer).is_some() && flow_end(u, &f.slot).is_some() {
                    return Some(f);
                }
                unify(u, diag, &f.producer, &f.slot, f.span);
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
pub(super) fn solve_flows(u: &mut Unifier, diag: &mut Diagnostics, flows: Vec<Flow>) {
    let mut flows = flows;
    unify_flows_without_numbers(u, diag, &mut flows);
    let end = |u: &Unifier, ty: &Ty| {
        required(
            flow_end(u, ty),
            "a kept flow ends in a number or a variable",
        )
    };
    let edges: Vec<Edge> = flows
        .iter()
        .map(|f| Edge {
            producer: end(u, &f.producer),
            slot: end(u, &f.slot),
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
        let floor = u.store.kinds.get(&var).is_some_and(|kinds| kinds.is_quot());
        let ty = match scalar {
            Scalar::Int if floor => Ty::Float,
            Scalar::Int => Ty::Int,
            Scalar::Float => Ty::Float,
        };
        unify(u, diag, &Ty::Var(var), &ty, spans[&var]);
    }
    for group in solution.joined {
        for pair in group.windows(2) {
            unify(
                u,
                diag,
                &Ty::Var(pair[0]),
                &Ty::Var(pair[1]),
                spans[&pair[0]],
            );
        }
    }
    for at in solution.narrowed {
        diag.errors
            .push(GoatError::new(flows[at].span, FLOAT_FOR_INT));
    }
}

/// The type of `lhs op rhs` given its operands' types. Called after the
/// operands are inferred, not around them, so it adds nothing to the stack
/// depth of a long chain of operators.
#[inline(never)]
pub(super) fn type_bin(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    flows: &mut Flows,
    expr: &Expr,
    op: BinOp,
    (lhs, lhs_ty): (&Expr, Ty),
    (rhs, rhs_ty): (&Expr, Ty),
) -> Ty {
    note_first_use(diag, lhs, lhs.span);
    let operands = ((lhs, lhs_ty), (rhs, rhs_ty));
    if op == BinOp::Div {
        type_division(u, diag, flows, op, operands)
    } else if op.is_arithmetic() {
        let (lhs, lhs_ty) = &operands.0;
        if require(u, diag, lhs_ty, Kind::Numeric, op, lhs.span) {
            return join_operands(u, diag, flows, operands, Some(Kinds::of(Kind::Numeric)));
        }
        lhs_ty.clone()
    } else {
        let ty = join_operands(u, diag, flows, operands, None);
        if require(u, diag, &ty, Kind::Eq, op, expr.span)
            && matches!(op, BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte)
            && matches!(u.resolve(&ty), Ty::Foreign(_))
        {
            diag.errors.push(GoatError::new(
                expr.span,
                format!(
                    "`{}` can't order {}s, only compare them with `==` and `!=`",
                    op.symbol(),
                    text(diag, &u.resolve(&ty))
                ),
            ));
        }
        Ty::Bool
    }
}

/// The type both operands share (ADR 0040).
pub(super) fn join_operands(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    flows: &mut Flows,
    ((lhs, lhs_ty), (rhs, rhs_ty)): ((&Expr, Ty), (&Expr, Ty)),
    kinds: Option<Kinds>,
) -> Ty {
    note_first_use(diag, rhs, rhs.span);
    let joined = join(
        u,
        diag,
        flows,
        [(&lhs_ty, lhs.span), (&rhs_ty, rhs.span)],
        kinds,
        |u, diag| unify_use(u, diag, rhs, &rhs_ty, &lhs_ty, rhs.span),
    );
    joined.unwrap_or(lhs_ty)
}

/// `/` always yields a `Float`; a record of numbers divides field by field,
/// so each field has to be a `Float`. Operands that are not yet known to be
/// numbers or a record are joined as `+` joins them, at the kind `Quot`: the
/// result is their shared type, and a scalar it settles to is a `Float`.
pub(super) fn type_division(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    flows: &mut Flows,
    op: BinOp,
    ((lhs, lhs_ty), (rhs, rhs_ty)): ((&Expr, Ty), (&Expr, Ty)),
) -> Ty {
    let is_record = |ty: &Ty| matches!(resolve_head(u, ty), Ty::Record(_));
    if is_record(&lhs_ty) || is_record(&rhs_ty) {
        if require(u, diag, &lhs_ty, Kind::Numeric, op, lhs.span) {
            unify_use(u, diag, rhs, &rhs_ty, &lhs_ty, rhs.span);
            require_float_fields(u, diag, &lhs_ty, lhs.span);
        }
        lhs_ty
    } else if is_certainly_number(u, &lhs_ty) || is_certainly_number(u, &rhs_ty) {
        require_quotient_operand(u, diag, &lhs_ty, op, lhs.span);
        require_quotient_operand(u, diag, &rhs_ty, op, rhs.span);
        Ty::Float
    } else if require(u, diag, &lhs_ty, Kind::Quot, op, lhs.span) {
        join_operands(
            u,
            diag,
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
    u: &mut Unifier,
    diag: &mut Diagnostics,
    flows: &mut Flows,
    [(a, a_span), (b, b_span)]: [(&Ty, Span); 2],
    kinds: Option<Kinds>,
    unify_eagerly: impl FnOnce(&mut Unifier, &mut Diagnostics),
) -> Option<Ty> {
    let (ra, rb) = (u.resolve(a), u.resolve(b));
    match (&ra, &rb) {
        (Ty::Int, Ty::Int) | (Ty::Float, Ty::Float) => return None,
        (Ty::Int, Ty::Float) | (Ty::Float, Ty::Int) => return Some(Ty::Float),
        _ => {}
    }
    let is_var = |ty: &Ty| matches!(ty, Ty::Var(v) if !u.store.self_defs.contains_key(v));
    let decided = |ty: &Ty| matches!(ty, Ty::Int | Ty::Float);
    let numeric = may_be_number(u, &ra) || may_be_number(u, &rb);
    let open = (is_var(&ra) || decided(&ra)) && (is_var(&rb) || decided(&rb));
    if !(numeric && open) {
        unify_eagerly(u, diag);
        return None;
    }
    let slot = u.fresh();
    if let Some(kinds) = kinds {
        let _ = u.constrain(&slot, kinds);
    }
    if is_certainly_number(u, &ra) || is_certainly_number(u, &rb) {
        for ty in [&slot, &ra, &rb] {
            require_number(u, ty);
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

/// A number in a `_` slot of a payload flows into the slot the rest of the
/// group value already uses, so one `Float` among `Int`s makes the whole
/// value hold `Float`s and no item's type is left apart. A slot written
/// with a type does not widen.
pub(super) fn share_slot(
    u: &mut Unifier,
    flows: &mut Flows,
    payload: &mut Ty,
    (group, tag, slot): (&Group, &str, usize),
    span: Span,
) {
    let Some(item) = swap_element(payload, slot, Ty::Unit) else {
        return;
    };
    if !may_be_number(u, &item) {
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
        .find_map(|rest| field_of_tag(u, rest, tag, slot));
    let slot_ty = match known {
        Some(element) if flow_end(u, &element).is_none() => {
            swap_element(payload, slot, item);
            return;
        }
        Some(element) => element,
        None => u.fresh(),
    };
    if is_certainly_number(u, &item) {
        let resolved = u.resolve(&slot_ty);
        require_number(u, &resolved);
    }
    flows.pending.push(Flow {
        producer: item,
        slot: slot_ty.clone(),
        span,
    });
    swap_element(payload, slot, slot_ty);
}

/// A scalar operand of `/` that is still a variable is a `Quot`, as it is
/// when joined beside another variable, so a function that divides its
/// parameter by a numeral takes a `Float`; a settled `Int` or `Float` only
/// has to be a number.
pub(super) fn require_quotient_operand(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    ty: &Ty,
    op: BinOp,
    span: Span,
) {
    if require(u, diag, ty, Kind::Ordered, op, span) && matches!(u.resolve(ty), Ty::Var(_)) {
        require(u, diag, ty, Kind::Quot, op, span);
    }
}

pub(super) fn require_float_fields(u: &mut Unifier, diag: &mut Diagnostics, ty: &Ty, span: Span) {
    match resolve_head(u, ty) {
        Ty::Record(row) => {
            let mut cursor = row;
            while let Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } = cursor {
                require_float_fields(u, diag, &field, span);
                cursor = Arc::unwrap_or_clone(rest);
            }
        }
        _ => unify(u, diag, ty, &Ty::Float, span),
    }
}

impl Inferer {}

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
