use super::bindings::is_path;
use super::diagnose::count;
use super::numbers::{could_be_number, is_certainly_number, may_be_number, require_number};
use super::{FLOAT_FOR_INT, Flow, Inferer, ProgramFacts};
use crate::error::{ErrorKind, GoatError};
use crate::hir::{Builtin, Expr, ExprId, ExprKind, Span};
use crate::lower::Take;
use crate::ty::{METHOD, PLAIN, Row, Ty};
use std::sync::Arc;
/// The source text of `args`, after the first `skip`, joined by commas.
pub(super) fn args_text(dots: &ProgramFacts, args: &[Expr], skip: usize) -> Option<String> {
    let parts: Option<Vec<&str>> = args
        .iter()
        .skip(skip)
        .map(|a| dots.source.get(a.span.start..a.span.end))
        .collect();
    Some(parts?.join(", "))
}

impl Inferer {
    /// Kept out of line so its locals stay out of the deeply recursed
    /// [`Inferer::infer_kind`] frame.
    #[inline(never)]
    pub(super) fn infer_app(&mut self, id: ExprId, span: Span, callee: &Expr, args: &[Expr]) -> Ty {
        self.note_literal_args(callee, args);
        let before_callee = self.solver.diag.errors.len();
        if self.dots.takes.contains_key(&callee.id) {
            self.methods.take_args = Some((callee.id, args.iter().map(|a| a.span).collect()));
        }
        let callee_ty = self.infer(callee);
        let mut arg_tys: Vec<Ty> = args.iter().map(|a| self.infer(a)).collect();
        self.solver.u.cursor = Some(span);
        let ret = self.solver.u.fresh();
        if self.methods.reported_takes.contains(&callee.id) {
            return ret;
        }
        if matches!(callee.kind, ExprKind::Builtin(Builtin::Spawn))
            && let [arg] = args
            && let Some(message) = self.spawn_message(arg, &arg_tys[0])
        {
            self.solver
                .diag
                .errors
                .push(GoatError::new(arg.span, message));
            return ret;
        }
        if self.solver.diag.errors.len() > before_callee
            && let Some(message) = self.dropped_method_message(id, before_callee)
        {
            self.solver.diag.errors.truncate(before_callee);
            self.solver.diag.errors.push(GoatError::new(span, message));
            return ret;
        }
        if let Some(message) = self.misused_field_message(id, span, callee, args) {
            self.solver
                .diag
                .errors
                .push(GoatError::new(span, message).of_kind(ErrorKind::MethodFlag));
            return ret;
        }
        let head = self.solver.resolve_head(&callee_ty);
        if let Ty::Func(params, _) = &head {
            self.widen_arguments(params, &mut arg_tys, args);
        }
        match head {
            Ty::Func(..) | Ty::Var(_) => {
                let receiver = (self.dots.calls.contains_key(&id) && !arg_tys.is_empty())
                    .then(|| std::mem::replace(&mut arg_tys[0], self.solver.u.fresh()));
                let hole = receiver.as_ref().map(|_| arg_tys[0].clone());
                let expected = Ty::func(arg_tys, ret.clone());
                let before = self.solver.diag.errors.len();
                self.solver.diag.call = Some(span);
                self.solver.unify_use(callee, &callee_ty, &expected, span);
                self.solver.diag.call = None;
                if let (Some(receiver), Some(hole)) = (receiver, hole)
                    && self.solver.diag.errors.len() == before
                {
                    self.solver.unify(&hole, &receiver, args[0].span);
                }
                if self.explain_arguments(before, id, span, (callee, args), &head) {
                } else if self.solver.diag.errors.len() > before
                    && let Some(message) = self.dot_call_message(id, &head, args, before)
                {
                    self.solver.diag.errors.truncate(before);
                    self.solver.diag.errors.push(GoatError::new(span, message));
                } else if self.solver.diag.errors.len() > before
                    && let ExprKind::Var { symbol, name } = &callee.kind
                    && self.scope.restricted.contains_key(symbol)
                {
                    self.solver.diag.errors.truncate(before);
                    self.solver.diag.errors.push(GoatError::new(
                        span,
                        format!(
                            "`{name}` is a computed value, so it has one type, and this call needs a different one than an earlier use; \
                             write it as a function so it re-specializes per use, like `{name} = program(…) do … done`"
                        ),
                    ));
                } else if let Ty::Func(params, _) = &head {
                    let receivers = usize::from(self.dots.calls.contains_key(&id));
                    self.point_at_argument(before, span, (params, args), receivers);
                }
            }
            // A `(…)` immediately after an expression is read as a call, so
            // calling a non-function is often a sequencing mistake. Reporting
            // lives in a cold helper to keep this frame small.
            other => self.solver.diag.report_not_callable(callee.span, &other),
        }
        ret
    }

    /// The error for a dot call on a plain function (ADR 0034). A dot call on
    /// a field whose flag is not yet known makes it a method.
    pub(super) fn misused_field_message(
        &mut self,
        id: ExprId,
        span: Span,
        callee: &Expr,
        args: &[Expr],
    ) -> Option<String> {
        let flag = self.methods.field_flags.get(&callee.id).cloned()?;
        let flag = self.solver.u.resolve(&flag);
        if let Some(dot) = self.dots.calls.get(&id).cloned() {
            if flag == METHOD {
                return None;
            }
            if flag != PLAIN {
                self.solver.unify_method(&dot.label, &flag, &METHOD, span);
                return None;
            }
            let source = &self.dots.source;
            let receiver = source.get(dot.receiver.start..dot.receiver.end)?;
            let call = source.get(dot.span.start..dot.span.end)?;
            let method = &dot.label;
            let rest = args_text(&self.dots, args, 1)?;
            let hint = match self.solver.diag.plain_fns.get(method) {
                Some(names) => names.iter().fold("program(self".to_string(), |text, name| {
                    format!("{text}, {name}")
                }),
                None => "program(self, …".to_string(),
            };
            return Some(format!(
                "`{method}` has no `self`, so `{call}` can't hand it `{receiver}`. \
                 Call it with `{receiver}::{method}({rest})`. \
                 If `{method}` is meant to work on `{receiver}`, make it a method by writing `self` first: `{hint})`."
            ));
        }
        None
    }

    /// `r.f(…)` where `r`'s record has no `f` because the method that made `r`
    /// built a new record instead of starting from `...self`.
    pub(super) fn dropped_method_message(&self, id: ExprId, before: usize) -> Option<String> {
        let dot = self.dots.calls.get(&id)?;
        self.solver.diag.errors[before..]
            .iter()
            .any(|e| {
                e.kind == ErrorKind::MissingField
                    && e.subject.as_deref() == Some(dot.label.as_str())
            })
            .then_some(())?;
        let inner = self.dots.calls.values().find(|c| c.span == dot.receiver)?;
        let call = self.dots.source.get(dot.receiver.start..dot.receiver.end)?;
        Some(format!(
            "`{call}` gave back a record with no `{}`. If `{}` builds a new record, start it with `...self` so the methods come along.",
            dot.label, inner.label
        ))
    }

    /// The message for a dot call `r.f(…)` whose unification failed, naming
    /// the receiver the dot passed first. `None` leaves the errors from
    /// `before` as they are: a call that is not a dot call, or a type mismatch
    /// that is not about the receiver.
    pub(super) fn dot_call_message(
        &self,
        id: ExprId,
        head: &Ty,
        args: &[Expr],
        before: usize,
    ) -> Option<String> {
        let dot = self.dots.calls.get(&id)?;
        let source = &self.dots.source;
        let receiver = source.get(dot.receiver.start..dot.receiver.end)?;
        let method = &dot.label;
        let passed = args.len();
        if let Ty::Func(params, _) = head
            && params.len() != passed
        {
            let takes = params.len();
            let again = args
                .get(1)
                .is_some_and(|a| source.get(a.span.start..a.span.end) == Some(receiver));
            return Some(if again && takes + 1 == passed {
                format!(
                    "`{receiver}.{method}({receiver})` already hands `{receiver}` over: the dot does it. \
                     Write `{receiver}.{method}()`."
                )
            } else {
                format!(
                    "`{receiver}.{method}(…)` hands `{receiver}` to `{method}` first, so it passes {}, but `{method}` takes {takes}.",
                    count(passed, "argument"),
                )
            });
        }
        if let Some(message) = self.mixed_messages(dot, head, receiver, before) {
            return Some(message);
        }
        self.solver.diag.errors[before..]
            .iter()
            .any(|e| e.kind == ErrorKind::Cycle)
            .then(|| {
                format!(
                    "`{receiver}.{method}(…)` hands `{receiver}` to `{method}`, but then the type of `{method}` would have to contain itself."
                )
            })
    }

    /// An argument to a parameter that is a `Float` or may be any number
    /// flows into the parameter, so an `Int` there is taken as the `Float` it
    /// widens to; mono converts it at the call. An argument that is not
    /// decided yet is solved with the binding (ADR 0040).
    pub(super) fn widen_arguments(&mut self, params: &[Ty], arg_tys: &mut [Ty], args: &[Expr]) {
        for ((param, arg), expr) in params.iter().zip(arg_tys).zip(args) {
            let (resolved_param, resolved_arg) =
                (self.solver.u.resolve(param), self.solver.u.resolve(arg));
            if resolved_param == Ty::Int && resolved_arg == Ty::Float {
                self.solver
                    .diag
                    .errors
                    .push(GoatError::new(expr.span, FLOAT_FOR_INT));
                *arg = param.clone();
                continue;
            }
            let takes_any_number =
                matches!(resolved_param, Ty::Var(_)) && may_be_number(&self.solver.u, param);
            if !(resolved_param == Ty::Float || takes_any_number)
                || !could_be_number(&self.solver.u, arg)
            {
                continue;
            }
            if resolved_param == Ty::Float || is_certainly_number(&self.solver.u, arg) {
                require_number(&mut self.solver.u, &resolved_arg);
                require_number(&mut self.solver.u, &resolved_param);
            }
            if resolved_arg != Ty::Int && resolved_arg != Ty::Float || takes_any_number {
                self.flows.pending.flows.push(Flow {
                    producer: arg.clone(),
                    slot: param.clone(),
                    span: expr.span,
                    divided: false,
                });
            }
            if resolved_arg != Ty::Float || takes_any_number {
                *arg = param.clone();
            }
        }
    }

    /// `r::f` takes a function out of a record; a data field is read with
    /// `r.f`, so there is one way to read it. These errors come first: a call
    /// on the data field fails too, and that is the consequence.
    pub(super) fn check_takes(&mut self) {
        let mut offenders: Vec<(Span, String)> = Vec::new();
        for (id, take) in &self.dots.takes {
            let Some(ty) = self.out.node_types.get(id) else {
                continue;
            };
            match self
                .solver
                .undecided_as_int(self.solver.u.resolve(ty).unfold_head())
            {
                Ty::Func(..) | Ty::Var(_) => continue,
                _ => {}
            }
            let Some(receiver) = self.dots.source.get(take.receiver.start..take.receiver.end)
            else {
                continue;
            };
            let label = &take.label;
            let message =
                format!("`{label}` isn't a function, so read it with `{receiver}.{label}`");
            offenders.push((take.span, message));
        }
        offenders.sort_by_key(|(span, _)| (span.start, span.end));
        self.solver.diag.errors.splice(
            0..0,
            offenders.into_iter().map(|(span, message)| {
                GoatError::new(span, message).of_kind(ErrorKind::MethodFlag)
            }),
        );
    }

    /// `r::f` is for a function without `self`, so it settles an open flag as
    /// plain and reports a method, steering to the dot: to `r.f(…)`, or to
    /// `other.f(…)` when the first argument looks meant as the receiver.
    pub(super) fn check_take(&mut self, id: ExprId, take: &Take, flag: &Ty, record: &Ty) {
        let args = match self.methods.take_args.take() {
            Some((callee, spans)) if callee == id => spans,
            _ => Vec::new(),
        };
        match self.solver.u.resolve(flag) {
            Ty::Var(v) => {
                self.solver.u.bind_var(v, PLAIN);
                return;
            }
            flag if flag != METHOD => return,
            _ => {}
        }
        self.methods.reported_takes.insert(id);
        let example = self.plain_function_of(record).map_or_else(
            || "math::double(5)".to_string(),
            |(label, arity)| {
                let receiver = self.dots.source.get(take.receiver.start..take.receiver.end);
                let dots = if arity == 0 { "" } else { "…" };
                format!("{}::{label}({dots})", receiver.unwrap_or("r"))
            },
        );
        let source = &self.dots.source;
        let text = |span: &Span| source.get(span.start..span.end);
        let Some(receiver) = text(&take.receiver) else {
            return;
        };
        let Some(args) = args.iter().map(text).collect::<Option<Vec<&str>>>() else {
            return;
        };
        let label = &take.label;
        let call = match args.split_first() {
            Some((first, rest)) if is_path(first) => {
                format!("{first}.{label}({})", rest.join(", "))
            }
            _ => format!("{receiver}.{label}({})", args.join(", ")),
        };
        self.solver.diag.errors.push(
            GoatError::new(
                take.span,
                format!(
                    "`{label}` has `self`, so call it with a dot: `{call}`. \
                     `::` is for functions without `self`, like `{example}`."
                ),
            )
            .of_kind(ErrorKind::MethodFlag),
        );
    }

    /// A field of `record` that is a function without `self`, by label and
    /// arity, for an example of what `::` is for.
    pub(super) fn plain_function_of(&self, record: &Ty) -> Option<(String, usize)> {
        let Ty::Record(row) = self.solver.resolve_head(record) else {
            return None;
        };
        let mut next = row;
        loop {
            match next {
                Row::Extend {
                    label,
                    field,
                    method,
                    rest,
                    ..
                } => {
                    if self.solver.u.resolve(&method) == PLAIN
                        && let Ty::Func(params, _) = self.solver.resolve_head(&field)
                    {
                        return Some((label, params.len()));
                    }
                    next = Arc::unwrap_or_clone(rest);
                }
                Row::Maybe { rest, .. } => next = Arc::unwrap_or_clone(rest),
                Row::Empty | Row::Var(_) => return None,
            }
        }
    }
}
