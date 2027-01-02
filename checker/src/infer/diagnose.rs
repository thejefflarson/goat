use super::{Diagnostics, Inferer, Solver};
use crate::error::{ErrorKind, GoatError, Label, mismatch_message};
use crate::hir::{BinOp, Expr, ExprKind, Span, Symbol};
use crate::kinds::{
    Kind, Kinds, Violation, WHOLE_FOR_FRACTION, describe_violation, violation_error,
};
use crate::ty::{Names, show, show_exact, surface_name};
use crate::ty::{Row, Ty, TypeVar};
use goat_unify::budget::MAX_UNFOLDED_DEPTH;
use goat_unify::unifier::{Forced, Raised, RowKind, Unifier, UnifyFailure, row_shape};

/// The first place two function types disagree, so a message can name the
/// kinds that clash rather than the whole function.
pub(super) fn first_difference(a: &Ty, b: &Ty) -> (Ty, Ty) {
    if let (Ty::Func(a_args, a_ret), Ty::Func(b_args, b_ret)) = (a, b)
        && a_args.len() == b_args.len()
    {
        let pairs = a_args.iter().zip(b_args).chain([(&**a_ret, &**b_ret)]);
        if let Some((x, y)) = pairs.into_iter().find(|(x, y)| x != y) {
            return first_difference(x, y);
        }
    }
    (a.clone(), b.clone())
}

/// A type as a kid reads it in a sentence: `a Number`, or the written type.
pub(super) fn kind_of(ty: &Ty, names: &Names) -> String {
    let text = show(ty, names);
    match ty {
        Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit => format!("a {text}"),
        _ => format!("`{text}`"),
    }
}

/// `ty` named closely enough to set it beside a type that [`show`] writes the same way.
fn exact_name(ty: &Ty, names: &Names) -> String {
    match ty {
        Ty::Foreign(qualified) => (**qualified).to_owned(),
        _ => show_exact(ty, names),
    }
}

/// Words for two clashing types that [`show`] writes the same way, `None` when it tells them apart.
pub(super) fn told_apart(a: &Ty, b: &Ty, names: &Names) -> Option<(String, String)> {
    let text = show(a, names);
    if text != show(b, names) {
        return None;
    }
    let words = |ty: &Ty| match ty {
        Ty::Int => "a whole number".to_string(),
        Ty::Float => "a number with a fraction".to_string(),
        _ => format!("`{}`", exact_name(ty, names)),
    };
    let (a, b) = (words(a), words(b));
    Some(if a == b {
        (a, format!("a different `{text}`"))
    } else {
        (a, b)
    })
}

/// How `var` sits inside `ty`, outermost step first: `its argument`,
/// `its `g` field`. Empty when `var` is `ty` itself, the route is unclear, or
/// it runs deeper than unification lets a type nest.
pub(super) fn cycle_route(var: TypeVar, ty: &Ty) -> Vec<String> {
    fn in_row(var: TypeVar, row: &Row, route: &mut Vec<String>, noun: &str, depth: usize) -> bool {
        match row {
            _ if depth > MAX_UNFOLDED_DEPTH => false,
            Row::Extend {
                label, field, rest, ..
            }
            | Row::Maybe {
                label, field, rest, ..
            } => {
                route.push(format!("its `{label}` {noun}"));
                if in_ty(var, field, route, depth + 1) {
                    return true;
                }
                route.pop();
                in_row(var, rest, route, noun, depth + 1)
            }
            Row::Empty | Row::Var(_) => false,
        }
    }
    fn in_ty(var: TypeVar, ty: &Ty, route: &mut Vec<String>, depth: usize) -> bool {
        match ty {
            _ if depth > MAX_UNFOLDED_DEPTH => false,
            Ty::Var(v) => *v == var,
            Ty::Func(args, ret) => {
                for arg in args {
                    route.push("its argument".to_string());
                    if in_ty(var, arg, route, depth + 1) {
                        return true;
                    }
                    route.pop();
                }
                route.push("its result".to_string());
                if in_ty(var, ret, route, depth + 1) {
                    return true;
                }
                route.pop();
                false
            }
            Ty::Record(row) => in_row(var, row, route, "field", depth + 1),
            Ty::Variant(row) => in_row(var, row, route, "tag", depth + 1),
            Ty::Rec(_, body) => in_ty(var, body, route, depth + 1),
            _ => false,
        }
    }
    let mut route = Vec::new();
    if in_ty(var, ty, &mut route, 0) {
        route
    } else {
        Vec::new()
    }
}

pub(super) fn cycle_message(var: TypeVar, ty: &Ty) -> String {
    let route = cycle_route(var, ty).join(", then ");
    let through = if route.is_empty() {
        String::new()
    } else {
        format!(" (through {route})")
    };
    format!("this value would have to contain itself{through}, which can't be built")
}

/// Where the open end of `ty` was created: a record or variant's row
/// variable, or a function's result variable.
pub(super) fn origin_of(u: &Unifier, ty: &Ty) -> Option<Span> {
    let var = match ty {
        Ty::Record(row) | Ty::Variant(row) => row_shape(row).1?,
        Ty::Func(_, ret) => match u.resolve(ret) {
            Ty::Var(v) => v,
            _ => return None,
        },
        _ => return None,
    };
    u.origins.get(&var).copied()
}

impl Inferer {
    pub(super) fn report_spent_ids(&mut self, span: Span) {
        if self.solver.u.store.report_spent() {
            self.solver.diag.errors.push(GoatError::too_complex(
                span,
                "program too complex: it needs more type variables than the checker can number",
            ));
        }
    }

    pub(super) fn is_literal(&self, var: TypeVar) -> bool {
        self.solver.u.store.is_literal(&var)
    }

    /// Remember the function literals passed straight to a function literal
    /// that is called on the spot, so a message can quote them.
    pub(super) fn note_literal_args(&mut self, callee: &Expr, args: &[Expr]) {
        let ExprKind::Func { params, body } = &callee.kind else {
            return;
        };
        for (param, arg) in params.iter().zip(args) {
            if matches!(arg.kind, ExprKind::Func { .. }) {
                let body = self.quoted(body.span);
                let literal = self.quoted(arg.span);
                self.solver
                    .diag
                    .literal_args
                    .insert(param.symbol, (literal, body));
            }
        }
    }

    /// The source text at `span`, kept to a short single line: a longer
    /// function literal reads `program(x) do … done`, anything else `…`.
    pub(super) fn quoted(&self, span: Span) -> String {
        const SHORT: usize = 40;
        let text = self
            .dots
            .source
            .get(span.start..span.end)
            .unwrap_or("")
            .trim();
        if text.len() <= SHORT && !text.contains('\n') {
            return text.to_string();
        }
        match text.find(" do") {
            Some(at) if text.ends_with("done") => format!("{} do … done", &text[..at]),
            _ => "…".to_string(),
        }
    }
}

pub(super) fn tag_list(tags: &[String], conjunction: &str) -> String {
    let quoted: Vec<String> = tags.iter().map(|t| format!("`{t}`")).collect();
    match quoted.as_slice() {
        [] => "nothing".to_string(),
        [only] => only.clone(),
        [init @ .., last] => format!("{} {conjunction} {last}", init.join(", ")),
    }
}

pub(super) fn count(n: usize, noun: &str) -> String {
    format!("{n} {noun}{}", if n == 1 { "" } else { "s" })
}

impl Solver {
    /// `ty`, as a message writes it, once the numbers among its variables read as numbers.
    pub(super) fn shown_ty(&self, ty: &Ty) -> String {
        self.diag.text(&self.u.shown(ty))
    }

    /// [`Unifier::resolve`] with a recursive type unfolded until its head is a
    /// constructor, for code that inspects the head (`match`, calls).
    pub(super) fn resolve_head(&self, ty: &Ty) -> Ty {
        let head = self.u.resolve(ty).unfold_head();
        match self.u.self_def(&head) {
            Some(def) => self.u.resolve(def),
            None => self.undecided_as_int(head),
        }
    }

    /// A literal whose type is still open reads as `Int` to code that only
    /// inspects what kind of type it has.
    pub(super) fn undecided_as_int(&self, ty: Ty) -> Ty {
        match ty {
            Ty::Var(v) if self.u.store.is_literal(&v) => Ty::Int,
            ty => ty,
        }
    }

    /// Unify the type of `used`, which the surrounding expression needs to be
    /// `expected`. When `used` is a parameter (or a field of one) that an
    /// earlier use already fixed, a failure is the monomorphic-parameter
    /// limitation, so say that instead of a bare mismatch.
    pub(super) fn unify_use(&mut self, used: &Expr, actual: &Ty, expected: &Ty, span: Span) {
        let reused = match self.u.resolve(actual) {
            Ty::Var(v) => self.u.is_scalar(v),
            _ => true,
        };
        let param = self.diag.param_path(used);
        let first = param
            .as_ref()
            .and_then(|(symbol, _, path)| self.diag.first_uses.get(&(*symbol, path.clone())))
            .copied();
        self.diag.note_first_use(used, span);
        let before = self.diag.errors.len();
        self.unify(actual, expected, span);
        if reused
            && self.diag.errors.len() > before
            && let Some((symbol, root, path)) = param
        {
            self.diag.errors.truncate(before);
            let error =
                self.two_ways_error(symbol, (&root, &path), first, actual, (span, expected));
            self.diag.errors.push(error);
        }
    }

    /// The error for a parameter used at two types: the two kinds found, a
    /// note on each use, and how to name the value so each use gets its own.
    /// `found` is the type the earlier use fixed, `second` what this use needs.
    pub(super) fn two_ways_error(
        &self,
        symbol: Symbol,
        (root, path): (&str, &str),
        first: Option<Span>,
        found: &Ty,
        (span, needed): (Span, &Ty),
    ) -> GoatError {
        let (here, there) = first_difference(&self.u.shown(found), &self.u.shown(needed));
        let is_function = matches!(self.u.resolve(found), Ty::Func(..));
        let names = &self.diag.names;
        let (here, there) = told_apart(&here, &there, names)
            .unwrap_or_else(|| (kind_of(&here, names), kind_of(&there, names)));
        let (thing, one_kind) = if is_function {
            ("a function", "take")
        } else {
            ("a value", "be")
        };
        let mut message = format!(
            "`{path}` gets {here} here and {there} there, but {thing} you pass in can only {one_kind} one kind of thing."
        );
        match self.diag.literal_args.get(&symbol).filter(|_| path == root) {
        Some((literal, body)) => message.push_str(&format!(
            "\nGive the function a name first, then use it both ways:\n```\n{root} = {literal}\n{body}\n```"
        )),
        None if is_function => message.push_str(
            "\nPass a separate function for each kind, or give the function a name with `=` where you use it.",
        ),
        None => message.push_str(
            "\nPass a separate value for each kind, or give it a name with `=` where you use it.",
        ),
    }
        let mut error = GoatError::new(span, message);
        if let Some(first) = first {
            error = error.with_label(first, format!("`{path}` gets {here} here"));
        }
        error.with_label(span, format!("`{path}` gets {there} here"))
    }

    pub(super) fn unify(&mut self, a: &Ty, b: &Ty, span: Span) {
        let before = self.diag.errors.len();
        self.u.unify(a, b, span);
        self.settle_unified();
        if self.diag.errors.len() > before {
            self.explain_flowed_cycle(before, a, b);
            self.suggest_fields(before, a, b);
        }
    }

    /// Write the failures the unifier raised. The variables it bound reach the environment index
    /// through the substitution's own list of writes.
    pub(super) fn settle_unified(&mut self) {
        self.diag.flowed.follow(&self.u);
        self.u.bound.clear();
        self.flush();
    }

    pub(super) fn unify_method(&mut self, label: &str, a: &Ty, b: &Ty, span: Span) {
        self.u.unify_method(label, a, b, span);
        self.settle_unified();
    }

    /// Turn the failures raised so far into diagnostics, in the order raised.
    pub(super) fn flush(&mut self) {
        for raised in self.u.take_raised() {
            self.u.view(raised.mark);
            let mut error = self.render(&raised);
            self.u.view_now();
            if let Some((at, element)) = raised.element
                && error.span == at
            {
                error.span = element;
                error.labels.push(Label {
                    span: at,
                    message: "…and the list meets here".to_string(),
                });
            }
            self.diag.errors.push(error);
        }
    }

    pub(super) fn render(&self, raised: &Raised) -> GoatError {
        let span = raised.span;
        let shown = |ty: &Ty| self.u.shown_where(ty, |var| self.u.is_scalar(var));
        match &raised.failure {
        UnifyFailure::TooComplex => GoatError::too_complex(
            span,
            "program too complex: these types grow too large to unify",
        ),
        UnifyFailure::Cycle { var, ty } => {
            GoatError::new(span, cycle_message(*var, &self.u.resolve(ty))).of_kind(ErrorKind::Cycle)
        }
        UnifyFailure::RowCycle(kind) => GoatError::new(
            span,
            format!(
                "this {} would have to contain itself, which can't be built",
                kind.noun()
            ),
        )
        .of_kind(ErrorKind::Cycle),
        UnifyFailure::NotNumber {
            ty,
            found_is_number,
        } => {
            let message = if self.u.resolve(ty) == Ty::Int {
                WHOLE_FOR_FRACTION.to_string()
            } else {
                let shown = self.diag.text(&shown(ty));
                if *found_is_number {
                    mismatch_message(&shown, "Number")
                } else {
                    mismatch_message("Number", &shown)
                }
            };
            self.error_with_origin(span, message, [ty])
                .of_kind(ErrorKind::Mismatch)
        }
        UnifyFailure::Violation { violation, whole } => {
            violation_error(span, violation, &shown(whole), &self.diag.names, None)
        }
        UnifyFailure::Arity { a, b } => {
            let (Ty::Func(a_args, _), Ty::Func(b_args, _)) = (a, b) else {
                unreachable!("an arity clash is between two functions")
            };
            let message = format!(
                "function expects {} argument(s) but got {}",
                a_args.len(),
                b_args.len()
            );
            self.error_with_origin(span, message, [a, b])
        }
        UnifyFailure::Mismatch { a, b } => {
            // Both numeric types read `Number`, and two modules' foreign types can share a
            // short name, so such a clash has to name them exactly.
            let (a, b) = (shown(a), shown(b));
            let (found, expected) = match (self.diag.text(&a), self.diag.text(&b)) {
                (found, expected) if found == expected => {
                    (exact_name(&a, &self.diag.names), exact_name(&b, &self.diag.names))
                }
                shown => shown,
            };
            self.error_with_origin(span, mismatch_message(&expected, &found), [&a, &b])
                .of_kind(ErrorKind::Mismatch)
        }
        UnifyFailure::HiddenLabel { label, forced } => {
            self.hidden_label_error(span, label, *forced)
        }
        UnifyFailure::Unexpected { kind, label, rows } => {
            let message = match kind {
                RowKind::Record => format!("record has an unexpected field `{label}`"),
                RowKind::Variant => format!(
                    "the tag `{label}` is not allowed here; the other side never has it{}",
                    self.diag.own_tag_note(label)
                ),
            };
            self.error_with_row_origin(span, message, rows)
        }
        UnifyFailure::Missing { kind, label, rows } => {
            let (message, field) = match kind {
                RowKind::Record => (format!("record is missing field `{label}`"), Some(label)),
                RowKind::Variant => (
                    format!(
                        "the tag `{label}` is expected here, but this value is never `{label}`{}",
                        self.diag.own_tag_note(label)
                    ),
                    None,
                ),
            };
            let error = self.error_with_row_origin(span, message, rows);
            match field {
                Some(label) => error.about(ErrorKind::MissingField, label),
                None => error,
            }
        }
        UnifyFailure::Presence => {
            GoatError::new(span, "a field is here on one side and missing on the other")
        }
        UnifyFailure::MethodFlag { label } => GoatError::new(
            span,
            format!(
                "`{label}` is a method in one record and a plain function in the other, so they don't have the same shape. \
                 Start both with `self`, or neither."
            ),
        )
        .of_kind(ErrorKind::MethodFlag),
    }
    }

    /// An error for a clash between two shapes. In a call, it also points at
    /// where the helper's side of the clash was required, unless that is
    /// inside the call itself or in the prelude.
    pub(super) fn error_with_origin<const N: usize>(
        &self,
        span: Span,
        message: String,
        shapes: [&Ty; N],
    ) -> GoatError {
        let origin = shapes
            .into_iter()
            .find_map(|ty| origin_of(&self.u, ty).filter(|o| !self.diag.inside_call(*o)));
        self.diag.error_at_origin(span, message, origin)
    }

    pub(super) fn error_with_row_origin(
        &self,
        span: Span,
        message: String,
        rows: &[Row; 2],
    ) -> GoatError {
        let origin = rows.iter().find_map(|row| {
            let origin = self.u.origins.get(&row_shape(row).1?).copied()?;
            Some(origin).filter(|o| !self.diag.inside_call(*o))
        });
        self.diag.error_at_origin(span, message, origin)
    }

    #[cold]
    pub(super) fn report_hidden_label(&mut self, span: Span, label: &str) {
        let forced = self
            .u
            .report
            .forced_absent
            .iter()
            .position(|f| f.label == label);
        let error = self.hidden_label_error(span, label, forced);
        self.diag.errors.push(error);
    }

    pub(super) fn hidden_label_error(
        &self,
        span: Span,
        label: &str,
        forced: Option<usize>,
    ) -> GoatError {
        match forced.map(|at| &self.u.report.forced_absent[at]) {
            Some(forced) => {
                let (kind, message) = self.diag.forced_message(&forced.why, label);
                GoatError::new(forced.span, message)
                    .of_kind(kind)
                    .with_label(span, format!("`{label}` is needed here"))
            }
            None => GoatError::new(
                span,
                format!(
                    "`{label}` was taken out of this record with `...`, so a record that has `{label}` can't be put back in its place"
                ),
            ),
        }
    }

    #[cold]
    pub(super) fn report_violation(
        &mut self,
        span: Span,
        violation: &Violation,
        whole: &Ty,
        op: Option<&str>,
    ) {
        let whole = self.u.shown(whole);
        self.diag.errors.push(violation_error(
            span,
            violation,
            &whole,
            &self.diag.names,
            op,
        ));
    }

    /// Require `ty` to satisfy `kind` for the operator `op` at `span`. Returns
    /// whether it does.
    pub(super) fn require(&mut self, ty: &Ty, kind: Kind, op: BinOp, span: Span) -> bool {
        self.u.report.sort_site = Some((span, Some(op.symbol())));
        let verdict = self.u.constrain(ty, Kinds::of(kind));
        self.u.report.sort_site = None;
        match verdict {
            Ok(()) => true,
            Err(violation) => {
                self.report_violation(span, &violation, ty, Some(op.symbol()));
                false
            }
        }
    }
}

impl Diagnostics {
    /// What tells a program's own tag apart from the goat tag of its name,
    /// when `label` is either.
    fn own_tag_note(&self, label: &str) -> String {
        let name = surface_name(label);
        match name != label || self.replaced.contains(name) {
            true => format!(". Your `{name}` and goat's `{name}` are different tags."),
            false => String::new(),
        }
    }

    /// `ty` as a message writes it.
    pub(super) fn text(&self, ty: &Ty) -> String {
        show(ty, &self.names)
    }

    pub(super) fn inside_call(&self, span: Span) -> bool {
        self.call
            .is_some_and(|call| call.start <= span.start && span.end <= call.end)
    }

    pub(super) fn error_at_origin(
        &self,
        span: Span,
        message: String,
        origin: Option<Span>,
    ) -> GoatError {
        let error = GoatError::new(span, message);
        match origin {
            Some(origin) if self.call.is_some() => {
                error.with_label(origin, "this is the use the call has to satisfy")
            }
            _ => error,
        }
    }

    pub(super) fn forced_message(&self, why: &Forced, label: &str) -> (ErrorKind, String) {
        match why {
            Forced::Clash { a, b } => {
                let (a, b) = told_apart(a, b, &self.names).unwrap_or_else(|| {
                    (
                        format!("a `{}`", self.text(a)),
                        format!("a `{}`", self.text(b)),
                    )
                });
                (
                    ErrorKind::Other,
                    format!(
                        "`{label}` is {a} in one record and {b} in the other, so neither can have it"
                    ),
                )
            }
            Forced::Cycle => (
                ErrorKind::Cycle,
                "this record would have to contain itself, which can't be built".to_string(),
            ),
            Forced::Violation {
                violation,
                whole,
                op,
            } => describe_violation(violation, whole, &self.names, *op),
        }
    }

    /// For a parameter or a field chain off one, the parameter and the written
    /// path (`m`, `m.id`).
    pub(super) fn param_path(&self, expr: &Expr) -> Option<(Symbol, String, String)> {
        match &expr.kind {
            ExprKind::Var { symbol, name } => self
                .params
                .contains_key(symbol)
                .then(|| (*symbol, name.clone(), name.clone())),
            ExprKind::Field { record, label } => {
                let (symbol, root, path) = self.param_path(record)?;
                Some((symbol, root, format!("{path}.{label}")))
            }
            _ => None,
        }
    }

    /// Remember where a parameter, or a field path off one, is first used.
    pub(super) fn note_first_use(&mut self, used: &Expr, span: Span) {
        if let Some((symbol, _, path)) = self.param_path(used) {
            self.first_uses.entry((symbol, path)).or_insert(span);
        }
    }
}
