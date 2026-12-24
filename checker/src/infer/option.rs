//! The messages for goat's `Option` met where something else is needed (ADR 0050). Each runs
//! where a unification has just failed and replaces what it raised, so it changes no verdict.
//! The option is known by its labels: a program's own `Some` and `None` carry a mark.

use super::{Diagnostics, Inferer};
use crate::error::GoatError;
use crate::hir::{BinOp, Expr, ExprId, ExprKind, MatchArm, Span};
use crate::kinds::is_list_tag;
use crate::lower::PreludeFn;
use crate::ty::{Row, Ty, field_of};
use goat_unify::unifier::row_shape;

const LONGEST_QUOTE: usize = 40;

/// What a position needs, as a message says it.
#[derive(Clone, Copy, PartialEq)]
enum Plain {
    Number,
    Text,
    Bool,
    List,
    Record,
    Program,
    Other,
}

impl Plain {
    fn words(self) -> &'static str {
        match self {
            Plain::Number => "a number",
            Plain::Text => "a text",
            Plain::Bool => "a Bool",
            Plain::List => "a list",
            Plain::Record => "a record",
            Plain::Program => "a program",
            Plain::Other => "a plain value",
        }
    }

    fn fallback(self) -> Option<&'static str> {
        match self {
            Plain::Number => Some("0"),
            Plain::Text => Some("\"\""),
            Plain::Bool => Some("false"),
            Plain::List => Some("[]"),
            Plain::Record | Plain::Program | Plain::Other => None,
        }
    }
}

/// An expression whose type is goat's `Option`.
struct Optional {
    span: Span,
    written: String,
    /// What `Some` carries, when anything says.
    inside: Option<Ty>,
}

impl Diagnostics {
    fn owns_option(&self) -> bool {
        !self.replaced.contains("Some") && !self.replaced.contains("None")
    }

    /// The arm to add when a `match` on goat's `Option` names only one of its tags.
    pub(super) fn missing_option_arm(&self, missing: &[String], row: &Row) -> Option<&'static str> {
        let (tags, _) = row_shape(row);
        let option = self.owns_option() && tags.iter().all(|tag| is_option_tag(tag));
        match missing {
            [tag] if option && tag == "None" => Some("None"),
            [tag] if option && tag == "Some" => Some("Some(x)"),
            _ => None,
        }
    }
}

fn is_option_tag(tag: &str) -> bool {
    tag == "None" || tag == "Some"
}

impl Inferer {
    /// What `Some` carries when `ty` is goat's `Option`.
    fn option_payload(&self, ty: &Ty) -> Option<Option<Ty>> {
        if !self.solver.diag.owns_option() {
            return None;
        }
        let Ty::Variant(row) = self.solver.resolve_head(ty) else {
            return None;
        };
        let (tags, _) = row_shape(&row);
        let is_option = !tags.is_empty() && tags.iter().all(|tag| is_option_tag(tag));
        is_option.then(|| field_of(&row, "Some").cloned())
    }

    /// The kind of plain value `ty` is, or `None` when it is an option, someone's own tags, or
    /// not yet known.
    fn plain(&self, ty: &Ty) -> Option<Plain> {
        Some(match self.solver.resolve_head(ty) {
            Ty::Int | Ty::Float => Plain::Number,
            Ty::Str => Plain::Text,
            Ty::Bool => Plain::Bool,
            Ty::Record(_) => Plain::Record,
            Ty::Func(..) => Plain::Program,
            Ty::Variant(row) => {
                let (tags, _) = row_shape(&row);
                let list = !tags.is_empty() && tags.iter().all(|tag| is_list_tag(tag));
                list.then_some(Plain::List)?
            }
            Ty::Var(v) => {
                let numeric = self
                    .solver
                    .u
                    .store
                    .kinds_of(&v)
                    .is_some_and(|k| k.is_scalar());
                numeric.then_some(Plain::Number)?
            }
            Ty::Rec(..) => return None,
            _ => Plain::Other,
        })
    }

    /// The source at `span`, or `…` for what is too long to quote.
    fn written(&self, span: Span) -> Option<String> {
        if span.in_prelude() {
            return None;
        }
        let text = self.dots.source.get(span.start..span.end)?.trim();
        Some(if text.len() <= LONGEST_QUOTE && !text.contains('\n') {
            text.to_string()
        } else {
            "…".to_string()
        })
    }

    /// `expr` as an option, unless its type only comes from how a parameter is used.
    fn optional(&self, expr: &Expr, ty: &Ty) -> Option<Optional> {
        let source = match &expr.kind {
            ExprKind::App { callee, .. } => callee,
            _ => expr,
        };
        if self.solver.diag.param_path(source).is_some() {
            return None;
        }
        let inside = self.option_payload(ty)?;
        let span = self
            .dots
            .known
            .stands_for
            .get(&expr.id)
            .copied()
            .unwrap_or(expr.span);
        Some(Optional {
            span,
            written: self.written(span)?,
            inside,
        })
    }

    fn node_ty(&self, id: ExprId) -> Option<Ty> {
        self.out.node_types.get(&id).cloned()
    }

    fn prelude_fn(&self, callee: &Expr) -> Option<PreludeFn> {
        match &callee.kind {
            ExprKind::Var { symbol, .. } => self.dots.known.prelude.get(symbol).copied(),
            _ => None,
        }
    }

    fn is_lookup(&self, callee: &Expr, call: &Expr) -> bool {
        matches!(
            self.prelude_fn(callee),
            Some(PreludeFn::Item | PreludeFn::End | PreludeFn::CharAt)
        ) || self.reason(call).is_some()
    }

    /// Why the call at `expr` may find nothing, for the lookups goat itself has.
    fn reason(&self, expr: &Expr) -> Option<&'static str> {
        let ExprKind::App { callee, args } = &expr.kind else {
            return None;
        };
        match self.prelude_fn(callee) {
            Some(PreludeFn::Item) => return Some("The list may have no item there"),
            Some(PreludeFn::End) => return Some("The list may be empty"),
            Some(PreludeFn::CharAt) => return Some("The text may have no letter there"),
            _ => {}
        }
        let dot = self.dots.calls.get(&expr.id)?;
        let receiver = self.node_ty(args.first()?.id)?;
        let Ty::Record(row) = self.solver.resolve_head(&receiver) else {
            return None;
        };
        let has = |label: &str| field_of(&row, label).is_some();
        match dot.label.as_str() {
            "get" if ["tree", "less", "has"].into_iter().all(has) => {
                Some("The dictionary may not have that key")
            }
            "try_receive" if has("receive") && !has("tree") => Some("There may be no message yet"),
            _ => None,
        }
    }

    /// "`first(xs)` answers", but "`x` is".
    fn verb(&self, expr: &Expr, option: &Optional) -> &'static str {
        let generated = self.dots.known.stands_for.contains_key(&expr.id);
        match expr.kind {
            ExprKind::App { .. } => "answers",
            _ if generated && option.written.ends_with(')') => "answers",
            _ => "is",
        }
    }

    /// The message for an option at `expr` where `needed` is.
    fn used_as_plain(&self, expr: &Expr, option: &Optional, needed: Plain) -> GoatError {
        let call = &option.written;
        let not = needed.words();
        let subject = match self.reason(expr) {
            Some(reason) => format!("{reason}, so `{call}` answers"),
            None => format!("`{call}` {}", self.verb(expr, option)),
        };
        let fallback = match option.inside.as_ref().and_then(|ty| self.plain(ty)) {
            Some(inside) => inside.fallback(),
            None => needed.fallback(),
        };
        let stop = format!("`expect({call}, \"why it's there\")` to stop the program.");
        let advice = match fallback {
            Some(value) => format!(
                "Write `unwrap_or({call}, {value})` to use {value} when it's `None`, or {stop}"
            ),
            None => format!("`match` it, or write {stop}"),
        };
        GoatError::new(
            option.span,
            format!("{subject} `Some(…)` or `None`, not {not}. {advice}"),
        )
    }

    /// Put `error` in place of everything raised since `before`.
    fn replace_errors(&mut self, before: usize, error: GoatError) {
        self.solver.diag.errors.truncate(before);
        self.solver.diag.errors.push(error);
    }

    /// Explain a failure to use `expr`, of type `ty`, as `needed`. False leaves the errors as
    /// they are.
    pub(super) fn explain_option(
        &mut self,
        before: usize,
        expr: &Expr,
        ty: &Ty,
        needed: &Ty,
    ) -> bool {
        if self.solver.diag.errors.len() <= before {
            return false;
        }
        let Some(option) = self.optional(expr, ty) else {
            return false;
        };
        let needed = self.plain(needed).unwrap_or(Plain::Other);
        let error = self.used_as_plain(expr, &option, needed);
        self.replace_errors(before, error);
        true
    }

    /// Explain an operator that failed on an option, giving the type the expression then has.
    pub(super) fn explain_operands(
        &mut self,
        before: usize,
        op: BinOp,
        operands: [(&Expr, Ty); 2],
    ) -> Option<Ty> {
        if self.solver.diag.errors.len() <= before {
            return None;
        }
        let [(lhs, lhs_ty), (rhs, rhs_ty)] = &operands;
        let sides = [
            (self.optional(lhs, lhs_ty), *lhs, *rhs, rhs_ty),
            (self.optional(rhs, rhs_ty), *rhs, *lhs, lhs_ty),
        ];
        let (option, expr, other, other_ty) = sides
            .into_iter()
            .find_map(|(option, expr, other, ty)| Some((option?, expr, other, ty)))?;
        let error = if op.is_arithmetic() {
            let needed = match self.plain(other_ty) {
                Some(Plain::Text) => Plain::Text,
                _ => Plain::Number,
            };
            self.used_as_plain(expr, &option, needed)
        } else {
            let needed = self.plain(other_ty)?;
            match op {
                BinOp::Eq | BinOp::Ne => self.compared(expr, &option, op, other)?,
                _ => self.used_as_plain(expr, &option, needed),
            }
        };
        self.replace_errors(before, error);
        Some(if op.is_arithmetic() {
            self.solver.u.fresh()
        } else {
            Ty::Bool
        })
    }

    fn compared(
        &self,
        expr: &Expr,
        option: &Optional,
        op: BinOp,
        other: &Expr,
    ) -> Option<GoatError> {
        let call = &option.written;
        let other = self.written(other.span)?;
        let is = self.verb(expr, option);
        let op = op.symbol();
        Some(GoatError::new(
            option.span,
            format!(
                "`{call}` {is} `Some(…)` or `None`. To compare it with {other}, \
                 write `{call} {op} Some({other})`."
            ),
        ))
    }

    /// Explain a call that failed because of an option, or because a helper for options got
    /// something else.
    pub(super) fn explain_arguments(
        &mut self,
        before: usize,
        id: ExprId,
        span: Span,
        (callee, args): (&Expr, &[Expr]),
        head: &Ty,
    ) -> bool {
        if self.solver.diag.errors.len() <= before {
            return false;
        }
        let Ty::Func(params, _) = head else {
            return false;
        };
        let function = self.prelude_fn(callee);
        let error = if params.len() != args.len() {
            self.missing_why(span, function, args)
        } else {
            self.helper_error(function, args)
                .or_else(|| self.lookup_in_lookup(callee, args))
                .or_else(|| self.option_argument(id, params, args))
        };
        let Some(error) = error else {
            return false;
        };
        self.replace_errors(before, error);
        true
    }

    fn missing_why(
        &self,
        span: Span,
        function: Option<PreludeFn>,
        args: &[Expr],
    ) -> Option<GoatError> {
        let [option] = args else {
            return None;
        };
        if function != Some(PreludeFn::Expect) {
            return None;
        }
        let option = self.written(option.span)?;
        Some(GoatError::new(
            span,
            format!(
                "`expect` also needs the words to stop with: \
                 `expect({option}, \"why it's there\")`."
            ),
        ))
    }

    /// The errors particular to `unwrap_or`, `expect` and `and_then`.
    fn helper_error(&self, function: Option<PreludeFn>, args: &[Expr]) -> Option<GoatError> {
        let function = function.filter(|f| {
            matches!(
                f,
                PreludeFn::UnwrapOr | PreludeFn::Expect | PreludeFn::AndThen
            )
        })?;
        let [option, second] = args else {
            return None;
        };
        if self.solver.diag.param_path(option).is_some() {
            return None;
        }
        let option_ty = self.node_ty(option.id)?;
        if self.plain(&option_ty).is_some() {
            let written = self.written(option.span)?;
            return Some(GoatError::new(
                option.span,
                format!(
                    "`{written}` is already a plain value, so there is nothing to take out. \
                     Use it as it is."
                ),
            ));
        }
        let second_ty = self.node_ty(second.id)?;
        match function {
            PreludeFn::Expect => {
                let not_text = self.plain(&second_ty).is_some_and(|p| p != Plain::Text)
                    || self.option_payload(&second_ty).is_some();
                not_text.then(|| {
                    GoatError::new(
                        second.span,
                        "The second part of `expect` is the message to stop with, \
                         so it must be text.",
                    )
                })
            }
            PreludeFn::AndThen => {
                let Ty::Func(_, answer) = self.solver.resolve_head(&second_ty) else {
                    return None;
                };
                self.plain(&answer)?;
                Some(GoatError::new(
                    answer_span(second),
                    "The program you give `and_then` must answer `Some(…)` or `None`. \
                     Put `Some(…)` around its answer.",
                ))
            }
            _ => None,
        }
    }

    /// `item(item(grid, y), x)`: a lookup handed what another lookup answered.
    fn lookup_in_lookup(&self, callee: &Expr, args: &[Expr]) -> Option<GoatError> {
        let needed = match self.prelude_fn(callee)? {
            PreludeFn::Item | PreludeFn::End => Plain::List,
            PreludeFn::CharAt => Plain::Text,
            _ => return None,
        };
        let ExprKind::Var { name, .. } = &callee.kind else {
            return None;
        };
        let (outer, rest) = args.split_first()?;
        if !matches!(&outer.kind, ExprKind::App { callee, .. } if self.is_lookup(callee, outer)) {
            return None;
        }
        let option = self.optional(outer, &self.node_ty(outer.id)?)?;
        if option
            .inside
            .as_ref()
            .and_then(|ty| self.plain(ty))
            .unwrap_or(needed)
            != needed
        {
            return None;
        }
        let param = if needed == Plain::Text { "word" } else { "row" };
        let rest: Option<Vec<String>> = rest.iter().map(|a| self.written(a.span)).collect();
        Some(self.look_inside(&option, outer, needed, (param, name, &rest?)))
    }

    fn look_inside(
        &self,
        option: &Optional,
        expr: &Expr,
        needed: Plain,
        (param, name, rest): (&str, &str, &[String]),
    ) -> GoatError {
        let call = &option.written;
        let is = self.verb(expr, option);
        let inner: String = rest.iter().map(|a| format!(", {a}")).collect();
        GoatError::new(
            option.span,
            format!(
                "`{call}` {is} `Some(…)` or `None`, not {}. To look inside it, write \
                 `and_then({call}, program({param}) do {name}({param}{inner}) done)`.",
                needed.words()
            ),
        )
    }

    /// The first argument that is an option where its parameter is something else.
    fn option_argument(&self, id: ExprId, params: &[Ty], args: &[Expr]) -> Option<GoatError> {
        let receiver = usize::from(self.dots.calls.contains_key(&id));
        args.iter()
            .zip(params)
            .skip(receiver)
            .find_map(|(arg, param)| {
                let option = self.optional(arg, &self.node_ty(arg.id)?)?;
                let needed = self.plain(param)?;
                Some(self.used_as_plain(arg, &option, needed))
            })
    }

    /// List patterns on an option, which the arms' own errors would only name tags for.
    pub(super) fn explain_list_match(
        &mut self,
        scrutinee: &Expr,
        scrutinee_ty: &Ty,
        arms: &[MatchArm],
    ) -> bool {
        if !arms.iter().any(|arm| is_list_tag(&arm.pattern.tag)) {
            return false;
        }
        let Some(option) = self.optional(scrutinee, scrutinee_ty) else {
            return false;
        };
        let error = self.used_as_plain(scrutinee, &option, Plain::List);
        self.solver.diag.errors.push(error);
        true
    }

    /// Report an option as the start or end of a counted loop.
    pub(super) fn explain_loop_bound(&mut self, bound: &Expr, ty: &Ty) -> bool {
        if !self.dots.known.loop_bounds.contains(&bound.id) {
            return false;
        }
        let Some(option) = self.optional(bound, ty) else {
            return false;
        };
        let error = self.used_as_plain(bound, &option, Plain::Number);
        self.solver.diag.errors.push(error);
        true
    }

    /// Join a branch's type with the type of the branches before it, saying which one is
    /// missing its `Some` when only one of the two is an option.
    pub(super) fn join_branch<'a>(
        &mut self,
        result: &mut Option<(Ty, Span)>,
        first_branch: &mut Option<&'a Expr>,
        ty: Ty,
        branch: &'a Expr,
    ) {
        let span = branch.span;
        let earlier = *first_branch.get_or_insert(branch);
        let first = result.clone();
        let before = self.solver.diag.errors.len();
        self.solver
            .join_branch(&mut self.flows, result, ty.clone(), span);
        let Some((first_ty, first_span)) = first else {
            return;
        };
        let from_a_parameter = [earlier, branch]
            .into_iter()
            .any(|b| self.solver.diag.param_path(b).is_some());
        if self.solver.diag.errors.len() <= before || from_a_parameter {
            return;
        }
        let plain = match (
            self.option_payload(&first_ty).is_some(),
            self.option_payload(&ty).is_some(),
        ) {
            (true, false) if self.plain(&ty).is_some() => span,
            (false, true) if self.plain(&first_ty).is_some() => first_span,
            _ => return,
        };
        let Some(written) = self.written(plain) else {
            return;
        };
        let error = GoatError::new(
            plain,
            format!(
                "The other branch answers `Some(…)` or `None`. Write `Some({written})` here, \
                 or `None` for nothing."
            ),
        );
        self.replace_errors(before, error);
    }
}

/// Where a function literal writes its answer, or the whole argument for a named one.
fn answer_span(function: &Expr) -> Span {
    let ExprKind::Func { body, .. } = &function.kind else {
        return function.span;
    };
    let mut last: &Expr = body;
    while let ExprKind::Let {
        rest: Some(rest), ..
    } = &last.kind
    {
        last = rest;
    }
    last.span
}
