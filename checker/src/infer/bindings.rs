use super::{Blocks, Deferred, Inferer, MemberFrame};
use crate::error::GoatError;
use crate::hir::walk::for_each_node;
use crate::hir::{Expr, ExprKind, Span, Symbol};
use crate::invariant::required;
use crate::lower::SELF_NAME;
use crate::lower::payload;
use crate::partition::Partition;
use crate::ty;
use crate::ty::{Row, Scheme, Ty};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// Record `span` as where the item in field `index` of a payload was written.
pub(super) fn mark_element(payload: &mut Ty, index: usize, span: Span) {
    let Ty::Record(row) = payload else {
        return;
    };
    let mut row = row;
    while let Row::Extend {
        label, at, rest, ..
    } = row
    {
        if *label == payload::label(index) {
            *at = ty::Origin(Some(span));
            return;
        }
        row = Arc::make_mut(rest);
    }
}

/// Put `element` in place of field `index` of a payload, giving back the type
/// that was there.
pub(super) fn swap_element(payload: &mut Ty, index: usize, element: Ty) -> Option<Ty> {
    let Ty::Record(row) = payload else {
        return None;
    };
    let mut row = row;
    while let Row::Extend {
        label, field, rest, ..
    } = row
    {
        if *label == payload::label(index) {
            return Some(std::mem::replace(Arc::make_mut(field), element));
        }
        row = Arc::make_mut(rest);
    }
    None
}

/// Whether `text` names a record the way a receiver does: `ball`, `a.b`.
pub(super) fn is_path(text: &str) -> bool {
    text.split('.').all(|part| {
        part.chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_')
            && part.chars().all(|c| c.is_alphanumeric() || c == '_')
    })
}

/// Whether `expr` is a function whose first parameter is `self`.
pub(super) fn is_method(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::Func { params, .. } if params.first().is_some_and(|p| p.name == SELF_NAME))
}

/// The order a record literal's fields are inferred in: source order, except
/// that the methods take each other's places so a method comes after the
/// siblings it calls through `self`. A caller that reaches a sibling's result
/// before the sibling is typed cannot tell it is the receiver (see
/// [`Inferer::settle_updater`]). A method that hands `self` on whole (to a
/// helper, say) may reach any sibling, so it goes after all of them when it
/// can. Methods that call each other in a cycle keep source order.
pub(super) fn inference_order(fields: &[(String, Expr)]) -> Vec<usize> {
    let methods: Vec<usize> = (0..fields.len())
        .filter(|&i| is_method(&fields[i].1))
        .collect();
    let is_self = |e: &Expr| matches!(&e.kind, ExprKind::Var { name, .. } if name == SELF_NAME);
    let mut hands_on_self = vec![false; methods.len()];
    let calls: Vec<Vec<usize>> = methods
        .iter()
        .enumerate()
        .map(|(m, &i)| {
            let mut called = Vec::new();
            let (mut uses, mut named) = (0, 0);
            for_each_node(&fields[i].1, &mut |e| match &e.kind {
                ExprKind::Var { .. } if is_self(e) => uses += 1,
                ExprKind::Spread { base, .. } if is_self(base) => named += 1,
                ExprKind::App { callee, args }
                    if matches!(&callee.kind, ExprKind::Field { record, .. } if is_self(record))
                        && args.first().is_some_and(is_self) =>
                {
                    named += 1
                }
                ExprKind::Field { record, label } if is_self(record) => {
                    named += 1;
                    if let Some(&j) = methods.iter().find(|&&j| fields[j].0 == *label)
                        && j != i
                        && !called.contains(&j)
                    {
                        called.push(j);
                    }
                }
                _ => {}
            });
            hands_on_self[m] = uses > named;
            called
        })
        .collect();
    let mut done = vec![false; fields.len()];
    let mut ordered = Vec::with_capacity(methods.len());
    while ordered.len() < methods.len() {
        let pending = || (0..methods.len()).filter(|&m| !done[methods[m]]);
        let after_calls = |m: &usize| calls[*m].iter().all(|&j| done[j]);
        let after_all = |m: &usize| !hands_on_self[*m] || ordered.len() + 1 == methods.len();
        let next = required(
            pending()
                .find(|m| after_calls(m) && after_all(m))
                .or_else(|| pending().find(after_calls))
                .or_else(|| pending().next()),
            "a method is left",
        );
        done[methods[next]] = true;
        ordered.push(methods[next]);
    }
    let mut ordered = ordered.into_iter();
    (0..fields.len())
        .map(|i| {
            if is_method(&fields[i].1) {
                required(ordered.next(), "one per method")
            } else {
                i
            }
        })
        .collect()
}

/// A whole-number literal, `-3` included: a negative literal is one number
/// (ADR 0039).
pub(super) fn is_bare_numeral(expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::Int(_))
}

pub(super) fn let_parts(binding: &Expr) -> (Symbol, &str, &Expr) {
    match &binding.kind {
        ExprKind::Let {
            symbol,
            name,
            value,
            ..
        } => (*symbol, name, value),
        _ => unreachable!("a chain holds only `Let`s"),
    }
}

/// The order a block's bindings are inferred in: source order, except that a
/// value binding that uses a function whose recursive group has members further
/// down first pulls those members up, with the values they read, so the group
/// is generalized before the value types its use. A pull that would need the
/// value itself (a member reading the value that calls the group) is a real
/// cycle; it is left in source order, and the order check reports it.
pub(super) fn group_first_order(chain: &[&Expr]) -> Vec<usize> {
    let parts: Vec<(Symbol, &Expr)> = chain
        .iter()
        .map(|binding| {
            let (symbol, _, value) = let_parts(binding);
            (symbol, value)
        })
        .collect();
    let in_order = || (0..parts.len()).collect();
    let is_member = |at: usize| matches!(parts[at].1.kind, ExprKind::Func { .. });
    let Some(last_member) = (0..parts.len()).rev().find(|&at| is_member(at)) else {
        return in_order();
    };
    if (0..last_member).all(is_member) {
        return in_order();
    }
    let index: HashMap<Symbol, usize> = parts
        .iter()
        .enumerate()
        .map(|(at, (symbol, _))| (*symbol, at))
        .collect();
    let uses: Vec<Vec<usize>> = parts
        .iter()
        .map(|(_, value)| {
            let mut found = BTreeSet::new();
            for_each_node(value, &mut |e| {
                if let ExprKind::Var { symbol, .. } = &e.kind
                    && let Some(&at) = index.get(symbol)
                {
                    found.insert(at);
                }
            });
            found.into_iter().collect()
        })
        .collect();
    let mut group = Partition::new(parts.len());
    for at in (0..parts.len()).filter(|&at| is_member(at)) {
        for &used in uses[at].iter().filter(|&&used| is_member(used)) {
            group.join(at, used);
        }
    }

    let mut order = Vec::with_capacity(parts.len());
    let mut done = vec![false; parts.len()];
    for at in 0..parts.len() {
        if !done[at] && !is_member(at) {
            let mut wanted = BTreeSet::new();
            for &used in uses[at].iter().filter(|&&used| is_member(used)) {
                let root = group.find(used);
                wanted.extend(
                    (0..parts.len()).filter(|&m| is_member(m) && !done[m] && group.find(m) == root),
                );
            }
            let mut pulled = Vec::new();
            let mut visited = done.clone();
            if wanted
                .iter()
                .all(|&member| pull(member, at, &uses, &is_member, &mut visited, &mut pulled))
            {
                for at in pulled {
                    done[at] = true;
                    order.push(at);
                }
            }
        }
        if !done[at] {
            done[at] = true;
            order.push(at);
        }
    }
    order
}

/// Add `at`, after the values it reads that are still unfinished, to `pulled`.
/// `false` when one of those is `blocked` (the value that started the pull) or
/// a value that itself waits on an unfinished function.
pub(super) fn pull(
    at: usize,
    blocked: usize,
    uses: &[Vec<usize>],
    is_member: &impl Fn(usize) -> bool,
    visited: &mut [bool],
    pulled: &mut Vec<usize>,
) -> bool {
    if visited[at] {
        return true;
    }
    visited[at] = true;
    for &used in &uses[at] {
        if used == at || (is_member(at) && is_member(used)) {
            continue;
        }
        if used == blocked || (is_member(used) && !visited[used]) {
            return false;
        }
        if !pull(used, blocked, uses, is_member, visited, pulled) {
            return false;
        }
    }
    pulled.push(at);
    true
}

/// Whether evaluating `expr` can do no work, so its binding may be generalized:
/// a function, a literal, a name, or a record or variant of such values.
/// Anything else is computed and keeps one type.
pub(super) fn is_syntactic_value(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Var { .. }
        | ExprKind::Builtin(_)
        | ExprKind::Foreign { .. }
        | ExprKind::Func { .. } => true,
        ExprKind::Record { fields } => fields.iter().all(|(_, field)| is_syntactic_value(field)),
        ExprKind::Spread { base, fields } => {
            is_syntactic_value(base) && fields.iter().all(|(_, field)| is_syntactic_value(field))
        }
        ExprKind::Tag { payload, .. } => payload.as_deref().is_none_or(is_syntactic_value),
        _ => false,
    }
}

/// Record that the function binding `symbol`'s body mentions the pending
/// member `used`, which its type then shares variables with.
pub(super) fn note_member_use(blocks: &mut Blocks, used: Symbol) {
    let Some(&block) = blocks.pending.get(&used) else {
        return;
    };
    if let Some(frame) = blocks.frames.iter_mut().rev().find(|f| f.block == block)
        && frame.member != used
        && frame.seen.insert(used)
    {
        frame.uses.push(used);
    }
}

impl Inferer {
    pub(super) fn infer(&mut self, expr: &Expr) -> Ty {
        self.solver.u.cursor = Some(expr.span);
        let mut ty = self.infer_kind(expr);
        self.report_spent_ids(expr.span);
        if !self.solver.u.within_term_budget(&ty) {
            self.solver.diag.errors.push(GoatError::too_complex(
                expr.span,
                "program too complex: the type of this expression is larger than the checker handles",
            ));
            ty = self.solver.u.fresh();
        }
        self.out.node_types.insert(expr.id, ty.clone());
        self.out.node_spans.insert(expr.id, expr.span);
        ty
    }

    /// Report the first expression whose type, with every variable
    /// substituted, has outgrown [`MAX_UNFOLDED_TERMS`], unless an error
    /// already stops the program. Each type was within
    /// [`MAX_TYPE_TERMS`] when inferred, but later bindings of the variables
    /// inside it can multiply it, and [`Self::finish`] walks the whole thing.
    pub(super) fn report_outgrown_types(&mut self) {
        if !self.solver.diag.errors.is_empty() {
            return;
        }
        let outgrown = self
            .out
            .node_types
            .iter()
            .filter(|(_, ty)| !self.solver.u.within_unfold_budget(ty))
            .filter_map(|(id, _)| self.out.node_spans.get(id).copied())
            .min_by_key(|span| (span.start, span.end));
        if let Some(span) = outgrown {
            self.solver.diag.errors.push(GoatError::too_complex(
                span,
                "program too complex: the type of this expression is larger than the checker handles",
            ));
        }
    }

    /// [`Self::finish`], or `None` for a type over [`MAX_UNFOLDED_TERMS`],
    /// which [`Self::report_outgrown_types`] has reported.
    pub(super) fn finish_within_budget(&self, ty: &Ty) -> Option<Ty> {
        let finish = || {
            self.solver
                .u
                .within_finished_budget(ty)
                .then(|| self.solver.u.finish(ty))
        };
        let Ty::Var(var) = ty else {
            return finish();
        };
        if let Some(done) = self.finished.borrow().get(var) {
            return done.clone();
        }
        let done = finish();
        self.finished.borrow_mut().insert(*var, done.clone());
        done
    }

    /// The chain of `Let`s from `first`, walked in a loop so a long block costs
    /// no stack. Every `Let` in it has the type of the chain's last expression.
    pub(super) fn infer_spine(&mut self, first: &Expr) -> Ty {
        let mut chain = Vec::new();
        let mut cursor = first;
        while let ExprKind::Let { rest, .. } = &cursor.kind {
            chain.push(cursor);
            match rest {
                Some(rest) => cursor = rest,
                None => break,
            }
        }
        let tail = (!matches!(cursor.kind, ExprKind::Let { .. })).then_some(cursor);
        self.seed_function_group(first);
        let mut deferred = Deferred::default();
        for at in group_first_order(&chain) {
            self.infer_binding(chain[at], &mut deferred);
        }
        let ty = match tail {
            Some(tail) => self.infer(tail),
            None => {
                let rest: Vec<Symbol> = deferred.node.keys().copied().collect();
                self.generalize_members(rest);
                let (symbol, _, _) = let_parts(chain[chain.len() - 1]);
                let scheme = self.scope.env[&symbol].clone();
                self.instantiate(&scheme, Some(symbol))
            }
        };
        let mut released = Vec::new();
        for binding in chain.into_iter().rev() {
            let symbol = let_parts(binding).0;
            self.scope.unbind(&mut self.solver.u, &symbol);
            released.extend(
                self.scope
                    .carried
                    .remove(&symbol)
                    .into_iter()
                    .flat_map(|c| c.held),
            );
            self.out.node_types.insert(binding.id, ty.clone());
        }
        self.hold_again(released);
        ty
    }

    pub(super) fn infer_binding(&mut self, binding: &Expr, deferred: &mut Deferred) {
        let (symbol, name, value) = let_parts(binding);
        let symbol = &symbol;
        let is_function = matches!(value.kind, ExprKind::Func { .. });
        match self.blocks.pending.get(symbol).copied() {
            Some(block) if is_function => {
                let flows_from = self.flows.pending.len();
                self.blocks.frames.push(MemberFrame {
                    block,
                    member: *symbol,
                    uses: Vec::new(),
                    seen: HashSet::new(),
                });
                let value_ty = self.infer(value);
                let frame = required(self.blocks.frames.pop(), "the frame pushed above");
                let seed = self.scope.env[symbol].ty.clone();
                self.solver.unify(&value_ty, &seed, value.span);
                let flows = self.flows.pending.split_off(flows_from);
                self.flows.members.insert(*symbol, flows);
                self.settle(deferred, *symbol, &frame.uses);
            }
            _ => {
                let flows_from = self.flows.pending.len();
                let value_ty = self.infer(value);
                let rec = match self.scope.unbind(&mut self.solver.u, symbol) {
                    Some(seed) => {
                        self.solver.unify(&value_ty, &seed.ty, value.span);
                        seed.ty
                    }
                    None => value_ty,
                };
                if is_function || is_syntactic_value(value) {
                    let bound = (&mut self.scope, std::slice::from_ref(&rec));
                    self.solver.settle_quotients(&mut self.flows, Some(bound));
                    let flows = self.flows.pending.split_off(flows_from);
                    self.solver.solve_flows(flows);
                    let bound = (&mut self.scope, std::slice::from_ref(&rec));
                    self.solver.settle_floats(Some(bound));
                }
                let bare_numeral = is_bare_numeral(value);
                if is_function || bare_numeral || is_syntactic_value(value) {
                    self.solver.decide_held(&mut self.scope);
                } else {
                    self.solver.sweep_held();
                }
                let mut scheme = self.generalize(&rec, is_function || bare_numeral);
                if !scheme.vars.is_empty() && !bare_numeral && !is_syntactic_value(value) {
                    self.scope.restricted.insert(*symbol, name.to_string());
                    scheme = Scheme::mono(scheme.ty);
                }
                self.carry(&[(*symbol, scheme.clone())]);
                self.scope.bind(&mut self.solver.u, *symbol, scheme.clone());
                self.out.schemes.insert(*symbol, scheme);
            }
        }
        self.solver.sweep_held();
    }

    /// Record that the member `start`, whose body mentions `uses`, is inferred,
    /// and generalize its group if every member of it has been. A group is the
    /// members that mention each other, directly or through a third, among
    /// those not yet generalized: generalizing one of them before the rest
    /// would leave its type tied to the others' monotypes, so
    /// `f = program(x) do g(x) done` and `g = program(y) do y done` are
    /// generalized together, after both.
    pub(super) fn settle(&mut self, deferred: &mut Deferred, start: Symbol, uses: &[Symbol]) {
        let at = match deferred.node.get(&start).copied() {
            Some(at) => {
                let root = deferred.groups.find(at);
                deferred.uninferred[root] -= 1;
                at
            }
            None => deferred.add(start, 0),
        };
        for used in uses {
            if !self.blocks.pending.contains_key(used) {
                continue;
            }
            let other = match deferred.node.get(used).copied() {
                Some(other) => other,
                None => deferred.add(*used, 1),
            };
            deferred.union(at, other);
        }
        let root = deferred.groups.find(at);
        if deferred.uninferred[root] == 0 {
            let group = std::mem::take(&mut deferred.members[root]);
            for member in &group {
                deferred.node.remove(member);
            }
            self.generalize_members(group);
        }
    }

    /// Generalize `members` together: take them all out of the environment
    /// first, so none holds back another's variables.
    pub(super) fn generalize_members(&mut self, members: Vec<Symbol>) {
        let mut flows: Vec<_> = members
            .iter()
            .filter_map(|m| self.flows.members.remove(m))
            .flatten()
            .collect();
        let seeds: Vec<(Symbol, Ty)> = members
            .iter()
            .filter_map(|m| Some((*m, self.scope.unbind(&mut self.solver.u, m)?.ty)))
            .collect();
        let (symbols, tys): (Vec<Symbol>, Vec<Ty>) = seeds.into_iter().unzip();
        let settled_from = self.flows.pending.len();
        let bound = (&mut self.scope, tys.as_slice());
        self.solver.settle_quotients(&mut self.flows, Some(bound));
        flows.extend(self.flows.pending.split_off(settled_from));
        self.solver.solve_flows(flows);
        let bound = (&mut self.scope, tys.as_slice());
        self.solver.settle_floats(Some(bound));
        self.solver.decide_held(&mut self.scope);
        assert!(
            tys.iter().all(|ty| !matches!(
                self.solver.u.resolve(ty),
                Ty::Var(var) if self.solver.u.store.self_defs.contains_key(&var)
            )),
            "a recursive group's member is a literal's receiver"
        );
        let schemes = self.generalize_group(&tys, true);
        let schemes: Vec<(Symbol, Scheme)> = symbols.into_iter().zip(schemes).collect();
        self.carry(&schemes);
        for (symbol, scheme) in schemes {
            self.scope.bind(&mut self.solver.u, symbol, scheme.clone());
            self.out.schemes.insert(symbol, scheme);
            self.blocks.pending.remove(&symbol);
        }
    }
}
