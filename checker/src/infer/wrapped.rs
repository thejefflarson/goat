//! The messages for goat's `Option` and `Result` met where something else is needed (ADR 0050).
//! Each runs where a unification has just failed and replaces what it raised, so it changes no
//! verdict. Which of goat's two a type is comes from [`Wrapper::of`].

use super::{Diagnostics, Inferer};
use crate::error::GoatError;
use crate::hir::{BinOp, Expr, ExprId, ExprKind, MatchArm, Span};
use crate::kinds::is_list_tag;
use crate::lower::PreludeFn;
use crate::must_handle::{lone_branch, quoted};
use crate::ty::{Row, Ty, Wrapper, field_of};
use goat_unify::unifier::row_shape;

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

/// What a task's handle is asked for (ADR 0050).
#[derive(Clone, Copy)]
enum Asked {
    Receive,
    TryReceive,
}

impl Asked {
    fn reason(self) -> &'static str {
        match self {
            Asked::Receive => "The task may have failed",
            Asked::TryReceive => "The task may not be done, or may have failed",
        }
    }
}

/// An expression whose type is goat's `Option` or `Result`.
struct Wrapped {
    kind: Wrapper,
    span: Span,
    written: String,
    /// What `Some` or `Ok` carries, when anything says.
    inside: Option<Ty>,
    /// What `Err` carries, when anything says.
    failure: Option<Ty>,
}

/// The two tags of `kind` as a message writes them.
fn tags_of(kind: Wrapper) -> &'static str {
    match kind {
        Wrapper::Option => "`Some(…)` or `None`",
        Wrapper::Result => "`Ok(…)` or `Err(why)`",
    }
}

impl Diagnostics {
    /// Whether the names a message about `kind` writes still mean goat's own tags.
    fn owns(&self, kind: Wrapper) -> bool {
        let names = match kind {
            Wrapper::Option => ["Some", "None"],
            Wrapper::Result => ["Ok", "Err"],
        };
        names.iter().all(|name| !self.replaced.contains(*name))
    }

    /// The arm to add when a `match` on goat's `Option` or `Result` names only one of its tags.
    pub(super) fn missing_arm(&self, missing: &[String], row: &Row) -> Option<&'static str> {
        let kind = Wrapper::of(row).filter(|kind| self.owns(*kind))?;
        let [tag] = missing else {
            return None;
        };
        match (kind, tag.as_str()) {
            (Wrapper::Option, "None") => Some("None"),
            (Wrapper::Option, "Some") => Some("Some(x)"),
            (Wrapper::Result, "Ok") => Some("Ok(x)"),
            (Wrapper::Result, "Err") => Some("Err(why)"),
            _ => None,
        }
    }
}

impl Inferer {
    /// Which of goat's wrappers `ty` is, with what it carries and why it may fail.
    fn wrapper(&self, ty: &Ty) -> Option<(Wrapper, Option<Ty>, Option<Ty>)> {
        let Ty::Variant(row) = self.solver.resolve_head(ty) else {
            return None;
        };
        let kind = Wrapper::of(&row).filter(|kind| self.solver.diag.owns(*kind))?;
        let carried = match kind {
            Wrapper::Option => "Some",
            Wrapper::Result => "Ok",
        };
        Some((
            kind,
            field_of(&row, carried).cloned(),
            field_of(&row, "Err").cloned(),
        ))
    }

    /// What `ty` is, in words, when it can't be the text a program stops with.
    fn not_text(&self, ty: &Ty) -> Option<&'static str> {
        match self.plain(ty) {
            Some(Plain::Text) => None,
            Some(Plain::Other) => Some("something else"),
            Some(plain) => Some(plain.words()),
            None => matches!(self.solver.resolve_head(ty), Ty::Variant(_) | Ty::Rec(..))
                .then_some("something else"),
        }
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

    fn written(&self, span: Span) -> Option<String> {
        quoted(&self.dots.source, span)
    }

    /// `expr` as an option or result, unless its type only comes from how a parameter is used.
    fn wrapped(&self, expr: &Expr, ty: &Ty) -> Option<Wrapped> {
        let source = match &expr.kind {
            ExprKind::App { callee, .. } => callee,
            _ => expr,
        };
        if self.solver.diag.param_path(source).is_some() {
            return None;
        }
        let (kind, inside, failure) = self.wrapper(ty)?;
        let span = self
            .dots
            .known
            .stands_for
            .get(&expr.id)
            .copied()
            .unwrap_or(expr.span);
        Some(Wrapped {
            kind,
            span,
            written: self.written(span)?,
            inside,
            failure,
        })
    }

    pub(super) fn node_ty(&self, id: ExprId) -> Option<Ty> {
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
        let ExprKind::App { callee, .. } = &expr.kind else {
            return None;
        };
        match self.prelude_fn(callee) {
            Some(PreludeFn::Item) => return Some("The list may have no item there"),
            Some(PreludeFn::End) => return Some("The list may be empty"),
            Some(PreludeFn::CharAt) => return Some("The text may have no letter there"),
            _ => {}
        }
        if let Some(asked) = self.asked_of_a_task(expr) {
            return Some(asked.reason());
        }
        let (label, row) = self.dot_receiver(expr)?;
        let has = |label: &str| field_of(&row, label).is_some();
        match label {
            "get" if ["tree", "less", "has"].into_iter().all(has) => {
                Some("The dictionary may not have that key")
            }
            "try_receive" if has("receive") && !has("tree") => Some("There may be no message yet"),
            _ => None,
        }
    }

    /// The label of the dot call at `expr`, and the record it is called on.
    fn dot_receiver(&self, expr: &Expr) -> Option<(&str, Row)> {
        let ExprKind::App { args, .. } = &expr.kind else {
            return None;
        };
        let dot = self.dots.calls.get(&expr.id)?;
        let receiver = self.node_ty(args.first()?.id)?;
        match self.solver.resolve_head(&receiver) {
            Ty::Record(row) => Some((dot.label.as_str(), row)),
            _ => None,
        }
    }

    /// Whether `expr` waits or looks for a task: a call on a handle that can receive but not send.
    fn asked_of_a_task(&self, expr: &Expr) -> Option<Asked> {
        let (label, row) = self.dot_receiver(expr)?;
        let fields = row.closed_fields()?;
        let task = fields.len() == 2
            && ["receive", "try_receive"]
                .iter()
                .all(|method| fields.iter().any(|(label, _)| label == method));
        match label {
            "receive" if task => Some(Asked::Receive),
            "try_receive" if task => Some(Asked::TryReceive),
            _ => None,
        }
    }

    /// "`first(xs)` answers", but "`x` is".
    fn verb(&self, expr: &Expr, wrapped: &Wrapped) -> &'static str {
        let generated = self.dots.known.stands_for.contains_key(&expr.id);
        match expr.kind {
            ExprKind::App { .. } => "answers",
            _ if generated && wrapped.written.ends_with(')') => "answers",
            _ => "is",
        }
    }

    /// The message for an option or result at `expr` where `needed` is.
    fn used_as_plain(&self, expr: &Expr, wrapped: &Wrapped, needed: Plain) -> GoatError {
        let message = match wrapped.kind {
            Wrapper::Option => self.option_as_plain(expr, wrapped, needed),
            Wrapper::Result => self.result_as_plain(expr, wrapped, needed),
        };
        GoatError::new(wrapped.span, message)
    }

    fn option_as_plain(&self, expr: &Expr, option: &Wrapped, needed: Plain) -> String {
        let call = &option.written;
        let not = needed.words();
        if let Some(asked @ Asked::TryReceive) = self.asked_of_a_task(expr) {
            return format!(
                "{}, so `{call}` answers `None`, `Some(Ok(…))` or `Some(Err(why))`. `match` it \
                 to find out which.",
                asked.reason()
            );
        }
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
        format!("{subject} `Some(…)` or `None`, not {not}. {advice}")
    }

    fn result_as_plain(&self, expr: &Expr, result: &Wrapped, needed: Plain) -> String {
        let call = &result.written;
        let is = self.verb(expr, result);
        let not = needed.words();
        let takes = result.failure.as_ref().and_then(|why| self.not_text(why));
        let advice = match takes {
            None => {
                format!("Write `unwrap({call})` to stop the program if it failed, or `match` it.")
            }
            Some(_) => "`match` it.".to_string(),
        };
        let subject = match self.asked_of_a_task(expr) {
            Some(asked) => format!("{}, so `{call}` answers", asked.reason()),
            None => format!("`{call}` {is}"),
        };
        format!("{subject} `Ok(…)` or `Err(why)`, not {not}. {advice}")
    }

    /// Put `error` in place of everything raised since `before`.
    fn replace_errors(&mut self, before: usize, error: GoatError) {
        self.solver.diag.errors.truncate(before);
        self.solver.diag.errors.push(error);
    }

    /// An `if` with no `else` drops what its branch answers, so dropping a result there says
    /// what dropping one anywhere else does.
    pub(super) fn explain_lone_branch(&mut self, before: usize, branch: &Expr, ty: &Ty) {
        if self.solver.diag.errors.len() <= before {
            return;
        }
        if let Some(error) = lone_branch(branch, &self.solver.u.resolve(ty), &self.dots.source) {
            self.replace_errors(before, error);
        }
    }

    /// Explain a failure to use `expr`, of type `ty`, as `needed`. False leaves the errors as
    /// they are.
    pub(super) fn explain_wrapped(
        &mut self,
        before: usize,
        expr: &Expr,
        ty: &Ty,
        needed: &Ty,
    ) -> bool {
        if self.solver.diag.errors.len() <= before {
            return false;
        }
        let Some(wrapped) = self.wrapped(expr, ty) else {
            return false;
        };
        let needed = self.plain(needed).unwrap_or(Plain::Other);
        let error = self.used_as_plain(expr, &wrapped, needed);
        self.replace_errors(before, error);
        true
    }

    /// Explain an operator that failed on an option or result, giving the type the expression then has.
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
            (self.wrapped(lhs, lhs_ty), *lhs, *rhs, rhs_ty),
            (self.wrapped(rhs, rhs_ty), *rhs, *lhs, lhs_ty),
        ];
        let (wrapped, expr, other, other_ty) = sides
            .into_iter()
            .find_map(|(wrapped, expr, other, ty)| Some((wrapped?, expr, other, ty)))?;
        let error = if op.is_arithmetic() {
            let needed = match self.plain(other_ty) {
                Some(Plain::Text) => Plain::Text,
                _ => Plain::Number,
            };
            self.used_as_plain(expr, &wrapped, needed)
        } else {
            let needed = self.plain(other_ty)?;
            match op {
                BinOp::Eq | BinOp::Ne => self.compared(expr, &wrapped, op, other)?,
                _ => self.used_as_plain(expr, &wrapped, needed),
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
        wrapped: &Wrapped,
        op: BinOp,
        other: &Expr,
    ) -> Option<GoatError> {
        let call = &wrapped.written;
        let other = self.written(other.span)?;
        let is = self.verb(expr, wrapped);
        let op = op.symbol();
        let tags = tags_of(wrapped.kind);
        let tag = match wrapped.kind {
            Wrapper::Option => "Some",
            Wrapper::Result => "Ok",
        };
        Some(GoatError::new(
            wrapped.span,
            format!(
                "`{call}` {is} {tags}. To compare it with {other}, \
                 write `{call} {op} {tag}({other})`."
            ),
        ))
    }

    /// Explain a call that failed because of an option or result, or because a helper for one
    /// of them got something else.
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
                .or_else(|| self.wrapped_argument(id, params, args))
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
        if let Some(wrong) = self.wrong_wrapper(PreludeFn::Expect, args) {
            return Some(wrong);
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

    /// A helper for options handed a result, or one for results handed an option.
    fn wrong_wrapper(&self, function: PreludeFn, args: &[Expr]) -> Option<GoatError> {
        let first = args.first()?;
        let given = self.wrapped(first, &self.node_ty(first.id)?)?;
        let call = &given.written;
        let is = self.verb(first, &given);
        let second = || args.get(1).and_then(|second| self.written(second.span));
        let message = match (function, given.kind) {
            (PreludeFn::Unwrap, Wrapper::Option) => format!(
                "`unwrap` is for results. `{call}` {is} `Some(…)` or `None`, and `None` has no \
                 reason to stop with, so say one yourself: `expect({call}, \"why it's there\")`."
            ),
            (PreludeFn::ToOption, Wrapper::Option) => format!(
                "`to_option` is for results. `{call}` {is} `Some(…)` or `None` already, so use \
                 it as it is."
            ),
            (PreludeFn::Expect, Wrapper::Result) => {
                let advice = match given.failure.as_ref().and_then(|why| self.not_text(why)) {
                    None => format!("write `unwrap({call})`"),
                    Some(_) => "`match` it".to_string(),
                };
                format!(
                    "`expect` is for options. `{call}` {is} `Ok(…)` or `Err(why)`, which has its \
                     own reason, so {advice}."
                )
            }
            (PreludeFn::UnwrapOr | PreludeFn::AndThen, Wrapper::Result) => {
                let name = match function {
                    PreludeFn::UnwrapOr => "unwrap_or",
                    _ => "and_then",
                };
                format!(
                    "`{name}` is for options, and `{call}` {is} a result. Write \
                     `{name}(to_option({call}), {})`.",
                    second()?
                )
            }
            (PreludeFn::OkOr, Wrapper::Result) => format!(
                "`ok_or` turns an option into a result, and `{call}` {is} a result already. Use \
                 it as it is."
            ),
            _ => return None,
        };
        Some(GoatError::new(given.span, message))
    }

    /// The errors particular to the helpers for options and results.
    fn helper_error(&self, function: Option<PreludeFn>, args: &[Expr]) -> Option<GoatError> {
        let function = function?;
        if let Some(wrong) = self.wrong_wrapper(function, args) {
            return Some(wrong);
        }
        let first = args.first()?;
        if self.solver.diag.param_path(first).is_some() {
            return None;
        }
        let first_ty = self.node_ty(first.id)?;
        let takes_one_out = matches!(
            function,
            PreludeFn::UnwrapOr
                | PreludeFn::Expect
                | PreludeFn::AndThen
                | PreludeFn::Unwrap
                | PreludeFn::ToOption
        );
        if takes_one_out && self.plain(&first_ty).is_some() {
            let written = self.written(first.span)?;
            return Some(GoatError::new(
                first.span,
                format!(
                    "`{written}` is already a plain value, so there is nothing to take out. \
                     Use it as it is."
                ),
            ));
        }
        if function == PreludeFn::Unwrap {
            return self.reason_not_text(first, &first_ty);
        }
        let second = args.get(1)?;
        let second_ty = self.node_ty(second.id)?;
        match function {
            PreludeFn::Expect => {
                let not_text = self.plain(&second_ty).is_some_and(|p| p != Plain::Text)
                    || self.wrapper(&second_ty).is_some();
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

    /// `unwrap` on a result whose `Err` carries something that isn't words.
    fn reason_not_text(&self, result: &Expr, ty: &Ty) -> Option<GoatError> {
        let (Wrapper::Result, _, Some(why)) = self.wrapper(ty)? else {
            return None;
        };
        let carried = self.not_text(&why)?;
        Some(GoatError::new(
            result.span,
            format!(
                "`unwrap` stops with the reason in words, but this `Err` carries {carried}. Use \
                 `match` instead."
            ),
        ))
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
        let option = self.wrapped(outer, &self.node_ty(outer.id)?)?;
        if option.kind != Wrapper::Option {
            return None;
        }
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
        option: &Wrapped,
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

    /// The first argument that is an option or result where its parameter is something else.
    fn wrapped_argument(&self, id: ExprId, params: &[Ty], args: &[Expr]) -> Option<GoatError> {
        let receiver = usize::from(self.dots.calls.contains_key(&id));
        args.iter()
            .zip(params)
            .skip(receiver)
            .find_map(|(arg, param)| {
                let wrapped = self.wrapped(arg, &self.node_ty(arg.id)?)?;
                let needed = self.plain(param)?;
                Some(self.used_as_plain(arg, &wrapped, needed))
            })
    }

    /// List patterns on an option or result, which the arms' own errors would only name tags for.
    pub(super) fn explain_list_match(
        &mut self,
        scrutinee: &Expr,
        scrutinee_ty: &Ty,
        arms: &[MatchArm],
    ) -> bool {
        if !arms.iter().any(|arm| is_list_tag(&arm.pattern.tag)) {
            return false;
        }
        let behind = self.dots.known.behind.get(&scrutinee.id).cloned();
        let scrutinee = behind.as_ref().unwrap_or(scrutinee);
        let Some(wrapped) = self.wrapped(scrutinee, scrutinee_ty) else {
            return false;
        };
        let error = self.used_as_plain(scrutinee, &wrapped, Plain::List);
        self.solver.diag.errors.push(error);
        true
    }

    /// Report an option or result as the start or end of a counted loop.
    pub(super) fn explain_loop_bound(&mut self, bound: &Expr, ty: &Ty) -> bool {
        if !self.dots.known.loop_bounds.contains(&bound.id) {
            return false;
        }
        let Some(wrapped) = self.wrapped(bound, ty) else {
            return false;
        };
        let error = self.used_as_plain(bound, &wrapped, Plain::Number);
        self.solver.diag.errors.push(error);
        true
    }

    /// Join a branch's type with the type of the branches before it, saying which one is
    /// missing its tag when only one of the two is an option or a result.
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
        let (kind, plain) = match (self.wrapper(&first_ty), self.wrapper(&ty)) {
            (Some((kind, ..)), None) if self.plain(&ty).is_some() => (kind, span),
            (None, Some((kind, ..))) if self.plain(&first_ty).is_some() => (kind, first_span),
            _ => return,
        };
        let Some(written) = self.written(plain) else {
            return;
        };
        let advice = match kind {
            Wrapper::Option => format!("Write `Some({written})` here, or `None` for nothing."),
            Wrapper::Result => format!("Write `Ok({written})` here, or `Err(why)` for a failure."),
        };
        let tags = tags_of(kind);
        let error = GoatError::new(plain, format!("The other branch answers {tags}. {advice}"));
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
