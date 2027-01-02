use super::bindings::{mark_element, swap_element};
use super::diagnose::tag_list;
use super::numbers::literal;
use super::{Diagnostics, Flows, Inferer, Outputs, Solver, VALUE_TAG};
use crate::error::{ErrorKind, GoatError};
use crate::hir::{Builtin, Expr, ExprKind, MatchArm, PatternPayload, Span, Symbol};
use crate::invariant::required;
use crate::lower::payload;
use crate::ty::{Group, PLAIN, Row, Scheme, Ty, TypeVar};
use goat_unify::unifier::row_shape;
use std::collections::HashSet;
use std::rc::Rc;
use std::sync::Arc;

/// One warning per tag that is constructed but that neither a `match` arm
/// nor the host reads: the usual sign of a misspelled tag.
pub(super) fn unused_tag_warnings(out: &Outputs) -> Vec<GoatError> {
    let mut seen = HashSet::new();
    out.constructed
        .iter()
        .filter(|(name, span)| {
            !span.in_prelude() && !out.matched.contains(name) && seen.insert(name)
        })
        .map(|(name, span)| {
            GoatError::new(
                *span,
                format!("tag `{name}` is constructed but never matched anywhere"),
            )
        })
        .collect()
}

impl Inferer {
    /// `and`, `or` and `not` need Bool operands; a wrong one is blamed on the
    /// operand itself, naming the operator.
    pub(super) fn infer_logic(&mut self, op: &str, first: &Expr, second: Option<&Expr>) -> Ty {
        let operands = std::iter::once((first, "left")).chain(second.map(|e| (e, "right")));
        for (operand, side) in operands {
            let ty = self.infer(operand);
            let before = self.solver.diag.errors.len();
            let found = self
                .solver
                .diag
                .text(&self.solver.undecided_as_int(self.solver.u.resolve(&ty)));
            self.solver.unify_use(operand, &ty, &Ty::Bool, operand.span);
            let wrapped = self.explain_wrapped(before, operand, &ty, &Ty::Bool);
            if !wrapped
                && let Some(err) = self.solver.diag.errors[before..].first_mut()
                && err.kind == ErrorKind::Mismatch
            {
                let which = if second.is_some() {
                    format!("the {side} side of `{op}`")
                } else {
                    format!("the operand of `{op}`")
                };
                err.message = format!("{which} must be a Bool, found `{found}`");
            }
            if !wrapped {
                self.explain_binding_condition(before, operand, &ty);
            }
        }
        Ty::Bool
    }

    fn infer_trap_text(&mut self, message: &Expr) -> Ty {
        let ty = self.infer(message);
        let before = self.solver.diag.errors.len();
        self.solver.unify_use(message, &ty, &Ty::Str, message.span);
        if let Some(err) = self.solver.diag.errors[before..].first_mut()
            && err.kind == ErrorKind::Mismatch
        {
            err.message = "`trap` stops the program with a message, so give it text: \
                           `trap(\"what went wrong\")`"
                .into();
        }
        self.solver.u.fresh()
    }

    pub(super) fn infer_kind(&mut self, expr: &Expr) -> Ty {
        match &expr.kind {
            ExprKind::Unit => Ty::Unit,
            ExprKind::Int(_) => literal(&mut self.solver.u),
            ExprKind::Float(_) => Ty::Float,
            ExprKind::Str(_) => Ty::Str,
            ExprKind::Bool(_) => Ty::Bool,
            ExprKind::Var { symbol, .. } => match self.scope.env.get(symbol).cloned() {
                Some(scheme) => self.instantiate(&scheme, Some(*symbol)),
                None => {
                    self.out.untyped_use = Some(expr.span);
                    self.solver.u.fresh()
                }
            },
            ExprKind::Foreign { params, ret, .. } => Ty::func(
                params.iter().cloned().map(crate::ty::ty_of).collect(),
                crate::ty::ty_of(ret.clone()),
            ),
            ExprKind::Func { params, body } => {
                // A parameter is not a requirement, so it has no origin.
                self.solver.u.cursor = None;
                let mut arg_tys: Vec<Ty> = params.iter().map(|_| self.solver.u.fresh()).collect();
                if let Some(receiver) = self.methods.self_ty.take() {
                    arg_tys[0] = receiver;
                }
                for (param, ty) in params.iter().zip(&arg_tys) {
                    self.scope
                        .bind(&mut self.solver.u, param.symbol, Scheme::mono(ty.clone()));
                    self.solver
                        .diag
                        .params
                        .insert(param.symbol, param.name.clone());
                }
                self.answers.push(Vec::new());
                let ret = self.infer(body);
                let tries = self.answers.pop().unwrap_or_default();
                self.answer_tries(tries, &ret);
                for param in params {
                    self.scope.unbind(&mut self.solver.u, &param.symbol);
                    self.solver.diag.params.remove(&param.symbol);
                }
                Ty::func(arg_tys, ret)
            }
            ExprKind::App { callee, args } => self.infer_app(expr.id, expr.span, callee, args),
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_ty = self.infer(cond);
                let before = self.solver.diag.errors.len();
                self.solver.unify_use(cond, &cond_ty, &Ty::Bool, cond.span);
                if !self.explain_wrapped(before, cond, &cond_ty, &Ty::Bool) {
                    self.explain_binding_condition(before, cond, &cond_ty);
                }
                let then_ty = self.infer(then_branch);
                match else_branch {
                    Some(else_expr) => {
                        let else_ty = self.infer(else_expr);
                        let mut result = Some((then_ty, then_branch.span));
                        let mut first = Some(&**then_branch);
                        self.join_branch(&mut result, &mut first, else_ty, else_expr);
                        result.map_or_else(|| self.solver.u.fresh(), |(ty, _)| ty)
                    }
                    None => {
                        let before = self.solver.diag.errors.len();
                        self.solver.unify(&then_ty, &Ty::Unit, then_branch.span);
                        self.explain_lone_branch(before, then_branch, &then_ty);
                        Ty::Unit
                    }
                }
            }
            ExprKind::And { lhs, rhs } => self.infer_logic("and", lhs, Some(rhs)),
            ExprKind::Or { lhs, rhs } => self.infer_logic("or", lhs, Some(rhs)),
            ExprKind::Not(operand) => self.infer_logic("not", operand, None),
            ExprKind::Try(operand) => self.infer_try(expr.span, operand),
            ExprKind::Let { .. } => self.infer_spine(expr),
            ExprKind::Bin { op, lhs, rhs } => {
                let lhs_ty = self.infer(lhs);
                let rhs_ty = self.infer(rhs);
                let before = self.solver.diag.errors.len();
                let ty = self.solver.type_bin(
                    &mut self.flows,
                    expr,
                    *op,
                    (lhs, lhs_ty.clone()),
                    (rhs, rhs_ty.clone()),
                );
                self.explain_operands(before, *op, [(lhs, lhs_ty), (rhs, rhs_ty)])
                    .unwrap_or(ty)
            }
            ExprKind::Builtin(Builtin::Describe) => self.describe_ty(expr),
            ExprKind::Builtin(Builtin::WriteText) => Ty::func(vec![Ty::Str], Ty::Unit),
            ExprKind::Builtin(Builtin::WriteNumber) => Ty::func(vec![Ty::Float], Ty::Unit),
            ExprKind::Builtin(Builtin::WriteWhole) => Ty::func(vec![Ty::Int], Ty::Unit),
            ExprKind::Builtin(Builtin::EndLine) => Ty::func(Vec::new(), Ty::Unit),
            ExprKind::Builtin(
                task @ (Builtin::Channel | Builtin::BoundedChannel | Builtin::Spawn),
            ) => self.task_builtin_ty(expr, *task),
            ExprKind::Builtin(Builtin::Trap) => {
                self.solver.diag.errors.push(GoatError::new(
                    expr.span,
                    "`trap` stops the program, so call it with a message: `trap(\"...\")`",
                ));
                self.solver.u.fresh()
            }
            ExprKind::Trap(_) => self.solver.u.fresh(),
            ExprKind::TrapText(message) => self.infer_trap_text(message),
            ExprKind::Record { fields } => self.infer_record(fields, expr.span),
            ExprKind::Spread { base, fields } => self.infer_spread(base, fields),
            ExprKind::Restrict { record, labels } => self.infer_restrict(expr.span, record, labels),
            ExprKind::Field { record, label } => {
                let record_ty = self.infer(record);
                self.solver.u.cursor = Some(expr.span);
                let field_ty = self.solver.u.fresh();
                let method = self.solver.u.fresh();
                if self.dots.callees.contains(&expr.id) || self.dots.takes.contains_key(&expr.id) {
                    self.methods.field_flags.insert(expr.id, method.clone());
                }
                let rest = self.solver.u.fresh_row();
                let expected = Ty::Record(Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: Arc::new(field_ty.clone()),
                    method: Arc::new(method.clone()),
                    rest: Arc::new(rest),
                });
                let before = self.solver.diag.errors.len();
                self.solver.unify(&record_ty, &expected, expr.span);
                self.explain_wrapped(before, record, &record_ty, &expected);
                if let Some(take) = self.dots.takes.get(&expr.id).cloned() {
                    self.check_take(expr.id, &take, &method, &record_ty);
                }
                field_ty
            }
            ExprKind::Tag {
                name,
                payload,
                group,
            } => {
                let errors_before = self.solver.diag.errors.len();
                let mut payload_ty = match payload {
                    Some(p) => self.infer(p),
                    None => Ty::Unit,
                };
                self.out.constructed.push((name.clone(), expr.span));
                if let Some(group) = group {
                    let parts = match payload.as_deref() {
                        Some(Expr {
                            kind: ExprKind::Record { fields },
                            ..
                        }) if group.params > 0
                            && !fields.is_empty()
                            && fields
                                .iter()
                                .enumerate()
                                .all(|(i, (label, _))| *label == payload::label(i)) =>
                        {
                            Some((
                                fields.iter().map(|(_, e)| e.span).collect::<Vec<Span>>(),
                                errors_before,
                            ))
                        }
                        _ => None,
                    };
                    if let Some(value) = payload.as_deref()
                        && is_one_slot(group, name)
                    {
                        payload_ty = self.solver.share_value(
                            &mut self.flows,
                            payload_ty,
                            (group, name),
                            value.span,
                        );
                    }
                    if let Some((spans, _)) = &parts {
                        for slot in group.slots_of(name) {
                            if let Some(&span) = spans.get(slot) {
                                mark_element(&mut payload_ty, slot, span);
                                self.solver.share_slot(
                                    &mut self.flows,
                                    &mut payload_ty,
                                    (group, name, slot),
                                    span,
                                );
                            }
                        }
                    }
                    return self.solver.construct_grouped(
                        group,
                        name,
                        &payload_ty,
                        parts,
                        expr.span,
                    );
                }
                Ty::Variant(Row::Extend {
                    at: Default::default(),
                    label: name.clone(),
                    field: Arc::new(payload_ty),
                    method: Arc::new(PLAIN),
                    rest: Arc::new(self.solver.u.fresh_row()),
                })
            }
            ExprKind::Match {
                scrutinee,
                arms,
                else_branch,
            } => self.infer_match(scrutinee, arms, else_branch.as_deref()),
        }
    }

    /// `(a) -> Value`, where `Value` is the prelude group a described value
    /// is built from, found by its `ValWhole` tag.
    pub(super) fn describe_ty(&mut self, expr: &Expr) -> Ty {
        let Some(group) = self
            .dots
            .groups
            .iter()
            .find(|group| group.tags.iter().any(|(tag, _)| tag == VALUE_TAG))
            .cloned()
        else {
            self.solver.diag.errors.push(GoatError::new(
                expr.span,
                "`describe` needs the prelude's `Value` group, which this program doesn't have",
            ));
            return self.solver.u.fresh();
        };
        let binder = self.solver.u.fresh_id();
        Ty::func(
            vec![self.solver.u.fresh()],
            group.instantiate_with(binder, &[]),
        )
    }

    /// `record` minus `labels`: the record must have each, and the result is
    /// the rest of its row.
    pub(super) fn infer_restrict(&mut self, span: Span, record: &Expr, labels: &[String]) -> Ty {
        let record_ty = self.infer(record);
        let tail = self.solver.u.fresh_row();
        let mut expected = tail.clone();
        for label in labels.iter().rev() {
            expected = Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: Arc::new(self.solver.u.fresh()),
                method: Arc::new(self.solver.u.fresh()),
                rest: Arc::new(expected),
            };
        }
        self.solver.unify(&record_ty, &Ty::Record(expected), span);
        let banned = labels.iter().cloned().collect();
        if let Some(label) = self.solver.u.lack(&tail, &banned) {
            self.solver.report_hidden_label(span, &label);
        }
        Ty::Record(tail)
    }

    pub(super) fn infer_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        else_branch: Option<&Expr>,
    ) -> Ty {
        let scrut_ty = self.infer(scrutinee);
        let reread = self.dots.known.rereads.contains(&scrutinee.id);
        let before = self.solver.diag.errors.len();
        let listed = self.explain_list_match(scrutinee, &scrut_ty, arms);
        let is_variant = match self.solver.resolve_head(&scrut_ty) {
            Ty::Variant(_) => true,
            Ty::Var(_) => {
                let open = Ty::Variant(self.solver.u.fresh_row());
                self.solver.unify(&scrut_ty, &open, scrutinee.span);
                true
            }
            other => {
                let other = self.solver.diag.text(&other);
                self.solver.diag.errors.push(GoatError::new(
                    scrutinee.span,
                    format!(
                        "`match` needs a value built from tags (like `Circle(5)`), but this is `{other}`"
                    ),
                ));
                false
            }
        };

        let clash = match is_variant {
            true => self.shadow_clash(scrutinee, &scrut_ty, arms),
            false => None,
        };
        // A clash is reported once, in place of what each arm would say of it.
        let constrain = is_variant && clash.is_none() && !listed;
        self.solver.diag.errors.extend(clash);

        if constrain
            && let Some(group) = arms.first().and_then(|arm| arm.pattern.group.as_ref())
            && !matches!(self.solver.resolve_head(&scrut_ty), Ty::Variant(row) if row_shape(&row).1.is_none())
        {
            let binder = self.solver.u.fresh_id();
            let args: Vec<TypeVar> = (0..group.params)
                .map(|_| self.solver.u.fresh_id())
                .collect();
            let whole = group.instantiate_with(binder, &args);
            self.solver.unify(&scrut_ty, &whole, scrutinee.span);
        }

        // A second read of a list says nothing of it: the first one has. What
        // its arms say stands.
        if reread {
            self.solver.diag.errors.truncate(before);
        }

        let mut result: Option<(Ty, Span)> = None;
        let mut handled: Vec<&str> = Vec::new();
        let mut first_branch = None;
        for arm in arms {
            let pattern = &arm.pattern;
            self.out.matched.insert(pattern.tag.clone());
            let payload_ty = self.bind_payload(&pattern.payload);
            let said = self.solver.diag.errors.len();
            if constrain {
                self.solver.constrain_arm(
                    &scrut_ty,
                    pattern.span,
                    &pattern.tag,
                    payload_ty,
                    &mut handled,
                );
            }
            if reread {
                self.solver.diag.errors.truncate(said);
            }
            let body_ty = self.infer(&arm.body);
            for binder in pattern.payload.binders() {
                self.scope.unbind(&mut self.solver.u, &binder.symbol);
            }
            self.join_branch(&mut result, &mut first_branch, body_ty, &arm.body);
        }
        match else_branch {
            Some(else_expr) => {
                let else_ty = self.infer(else_expr);
                self.join_branch(&mut result, &mut first_branch, else_ty, else_expr);
            }
            None if constrain => {
                let said = self.solver.diag.errors.len();
                self.solver.close_match(&scrut_ty, &handled, scrutinee.span);
                if reread {
                    self.solver.diag.errors.truncate(said);
                }
            }
            None => {}
        }
        result.map_or_else(|| self.solver.u.fresh(), |(ty, _)| ty)
    }

    fn bind_binder(&mut self, symbol: Symbol, ty: &Ty) {
        self.scope
            .bind(&mut self.solver.u, symbol, Scheme::mono(ty.clone()));
        self.out.binders.insert(symbol, ty.clone());
    }

    /// Type the binders of an arm's pattern, returning the payload type the
    /// arm expects.
    fn bind_payload(&mut self, payload: &PatternPayload) -> Ty {
        match payload {
            PatternPayload::None => Ty::Unit,
            PatternPayload::Whole(binder) => {
                let ty = self.solver.u.fresh();
                self.bind_binder(binder.symbol, &ty);
                ty
            }
            PatternPayload::Fields(fields) => {
                let mut row = Row::Empty;
                for (label, binder) in fields.iter().rev() {
                    let ty = self.solver.u.fresh();
                    self.bind_binder(binder.symbol, &ty);
                    row = Row::Extend {
                        at: Default::default(),
                        label: label.clone(),
                        field: Arc::new(ty),
                        method: Arc::new(self.solver.u.fresh()),
                        rest: Arc::new(row),
                    };
                }
                Ty::Record(row)
            }
        }
    }
}

/// Whether the whole payload of `tag` is one `_` slot.
fn is_one_slot(group: &Group, tag: &str) -> bool {
    group.tags.iter().any(|(name, payload)| {
        name == tag && (0..group.params).any(|i| *payload == Ty::Var(Group::param(i)))
    })
}

impl Solver {
    /// [`Self::share_slot`] for a tag whose one value is the slot.
    fn share_value(
        &mut self,
        flows: &mut Flows,
        value: Ty,
        (group, tag): (&Group, &str),
        span: Span,
    ) -> Ty {
        self.diag.tag_values.push((span, value.clone()));
        let mut positional = Ty::Record(Row::of([(payload::label(0), value)]));
        self.share_slot(flows, &mut positional, (group, tag, 0), span);
        required(
            swap_element(&mut positional, 0, Ty::Unit),
            "the value was put there",
        )
    }

    /// Require the scrutinee to be able to carry `tag` with `payload_ty`.
    pub(super) fn constrain_arm<'a>(
        &mut self,
        scrut_ty: &Ty,
        span: Span,
        tag: &'a str,
        payload_ty: Ty,
        handled: &mut Vec<&'a str>,
    ) {
        if handled.contains(&tag) {
            self.diag.errors.push(GoatError::new(
                span,
                format!("this arm repeats `{tag}`; an earlier arm already handles it"),
            ));
            return;
        }
        handled.push(tag);
        let Ty::Variant(row) = self.resolve_head(scrut_ty) else {
            return;
        };
        let (tags, tail) = row_shape(&row);
        if tail.is_none() && !tags.iter().any(|t| t == tag) {
            self.diag.errors.push(GoatError::new(
                span,
                format!(
                    "this arm matches `{tag}`, but the value is only ever {}",
                    tag_list(&tags, "or")
                ),
            ));
            return;
        }
        let expected = Ty::Variant(Row::Extend {
            at: Default::default(),
            label: tag.to_string(),
            field: Arc::new(payload_ty),
            method: Arc::new(PLAIN),
            rest: Arc::new(self.u.fresh_row()),
        });
        self.unify(scrut_ty, &expected, span);
    }

    /// A `match` with no `else` must cover every tag the scrutinee can be, and
    /// then the scrutinee can be no other.
    pub(super) fn close_match(&mut self, scrut_ty: &Ty, handled: &[&str], span: Span) {
        let Ty::Variant(row) = self.resolve_head(scrut_ty) else {
            return;
        };
        let (tags, tail) = row_shape(&row);
        let missing: Vec<String> = tags
            .into_iter()
            .filter(|t| !handled.contains(&t.as_str()))
            .collect();
        if !missing.is_empty() {
            let add = match self.diag.missing_arm(&missing, &row) {
                Some(arm) => format!("add an arm for it, like `{arm} then …`, or an `else`"),
                None => "add an arm for it or an `else`".to_string(),
            };
            self.diag.errors.push(GoatError::new(
                span,
                format!(
                    "`match` doesn't handle {}; {add}",
                    tag_list(&missing, "and")
                ),
            ));
        } else if let Some(var) = tail {
            self.u.store.bind_row(var, Rc::new(Row::Empty));
        }
    }

    /// Join a branch's type with the type of the branches before it.
    pub(super) fn join_branch(
        &mut self,
        flows: &mut Flows,
        result: &mut Option<(Ty, Span)>,
        ty: Ty,
        span: Span,
    ) {
        match result {
            Some((first, first_span)) => {
                let joined =
                    self.join(flows, [(first, *first_span), (&ty, span)], None, |solver| {
                        solver.unify(&ty, first, span)
                    });
                if let Some(joined) = joined {
                    *first = joined;
                }
            }
            None => *result = Some((ty, span)),
        }
    }
}

impl Diagnostics {
    #[cold]
    pub(super) fn report_not_callable(&mut self, span: Span, ty: &Ty) {
        let ty = self.text(ty);
        self.errors.push(GoatError::new(
        span,
        format!(
            "`{ty}` is not a function and can't be called; a `(…)` right after an expression is read as a call"
        ),
    ));
    }
}
