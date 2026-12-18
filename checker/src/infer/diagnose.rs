use super::*;
use crate::ty::{Names, show, show_exact};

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

/// `ty` as a message writes it.
pub(super) fn text(diag: &Diagnostics, ty: &Ty) -> String {
    show(ty, &diag.names)
}

pub(super) fn resolve_head(u: &Unifier, ty: &Ty) -> Ty {
    let head = u.resolve(ty).unfold_head();
    match u.self_def(&head) {
        Some(def) => u.resolve(def),
        None => undecided_as_int(u, head),
    }
}

pub(super) fn undecided_as_int(u: &Unifier, ty: Ty) -> Ty {
    match ty {
        Ty::Var(v) if u.store.is_literal(&v) => Ty::Int,
        ty => ty,
    }
}

pub(super) fn inside_call(diag: &Diagnostics, span: Span) -> bool {
    diag.call
        .is_some_and(|call| call.start <= span.start && span.end <= call.end)
}

pub(super) fn error_at_origin(
    diag: &Diagnostics,
    span: Span,
    message: String,
    origin: Option<Span>,
) -> GoatError {
    let error = GoatError::new(span, message);
    match origin {
        Some(origin) if diag.call.is_some() => {
            error.with_label(origin, "this is the use the call has to satisfy")
        }
        _ => error,
    }
}

pub(super) fn forced_message(diag: &Diagnostics, why: &Forced, label: &str) -> String {
    match why {
        Forced::Clash { a, b } => {
            let (a, b) = (text(diag, a), text(diag, b));
            format!(
                "`{label}` is a `{a}` in one record and a `{b}` in the other, so neither can have it"
            )
        }
        Forced::Cycle => {
            "this record would have to contain itself, which can't be built".to_string()
        }
        Forced::Violation {
            violation,
            whole,
            op,
        } => violation_message(violation, whole, &diag.names, *op),
    }
}

/// For a parameter or a field chain off one, the parameter and the written
/// path (`m`, `m.id`).
pub(super) fn param_path(diag: &Diagnostics, expr: &Expr) -> Option<(Symbol, String, String)> {
    match &expr.kind {
        ExprKind::Var { symbol, name } => diag
            .params
            .contains_key(symbol)
            .then(|| (*symbol, name.clone(), name.clone())),
        ExprKind::Field { record, label } => {
            let (symbol, root, path) = param_path(diag, record)?;
            Some((symbol, root, format!("{path}.{label}")))
        }
        _ => None,
    }
}

/// Unify the type of `used`, which the surrounding expression needs to be
/// `expected`. When `used` is a parameter (or a field of one) that an
/// earlier use already fixed, a failure is the monomorphic-parameter
/// limitation, so say that instead of a bare mismatch.
pub(super) fn unify_use(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    used: &Expr,
    actual: &Ty,
    expected: &Ty,
    span: Span,
) {
    let reused = match u.resolve(actual) {
        Ty::Var(v) => u.is_scalar(v),
        _ => true,
    };
    let param = param_path(diag, used);
    let first = param
        .as_ref()
        .and_then(|(symbol, _, path)| diag.first_uses.get(&(*symbol, path.clone())))
        .copied();
    note_first_use(diag, used, span);
    let before = diag.errors.len();
    unify(u, diag, actual, expected, span);
    if reused
        && diag.errors.len() > before
        && let Some((symbol, root, path)) = param
    {
        diag.errors.truncate(before);
        let error = two_ways_error(
            u,
            diag,
            symbol,
            (&root, &path),
            first,
            actual,
            (span, expected),
        );
        diag.errors.push(error);
    }
}

/// Remember where a parameter, or a field path off one, is first used.
pub(super) fn note_first_use(diag: &mut Diagnostics, used: &Expr, span: Span) {
    if let Some((symbol, _, path)) = param_path(diag, used) {
        diag.first_uses.entry((symbol, path)).or_insert(span);
    }
}

/// The error for a parameter used at two types: the two kinds found, a
/// note on each use, and how to name the value so each use gets its own.
/// `found` is the type the earlier use fixed, `second` what this use needs.
pub(super) fn two_ways_error(
    u: &Unifier,
    diag: &Diagnostics,
    symbol: Symbol,
    (root, path): (&str, &str),
    first: Option<Span>,
    found: &Ty,
    (span, needed): (Span, &Ty),
) -> GoatError {
    let (here, there) = first_difference(&u.shown(found), &u.shown(needed));
    let is_function = matches!(u.resolve(found), Ty::Func(..));
    let (here, there) = (kind_of(&here, &diag.names), kind_of(&there, &diag.names));
    let (thing, one_kind) = if is_function {
        ("a function", "take")
    } else {
        ("a value", "be")
    };
    let mut message = format!(
        "`{path}` gets {here} here and {there} there, but {thing} you pass in can only {one_kind} one kind of thing."
    );
    match diag.literal_args.get(&symbol).filter(|_| path == root) {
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

pub(super) fn unify(u: &mut Unifier, diag: &mut Diagnostics, a: &Ty, b: &Ty, span: Span) {
    u.unify(a, b, span);
    settle_unified(u, diag);
}

/// Write the failures the unifier raised. The variables it bound reach the environment index
/// through the substitution's own list of writes.
pub(super) fn settle_unified(u: &mut Unifier, diag: &mut Diagnostics) {
    u.bound.clear();
    flush_unify_errors(u, diag);
}

pub(super) fn unify_method(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    label: &str,
    a: &Ty,
    b: &Ty,
    span: Span,
) {
    u.unify_method(label, a, b, span);
    settle_unified(u, diag);
}

/// Turn the failures raised so far into diagnostics, in the order raised.
pub(super) fn flush_unify_errors(u: &mut Unifier, diag: &mut Diagnostics) {
    for raised in u.take_raised() {
        u.view(raised.mark);
        let mut error = render(u, diag, &raised);
        u.view_now();
        if let Some((at, element)) = raised.element
            && error.span == at
        {
            error.span = element;
            error.labels.push(Label {
                span: at,
                message: "…and the list meets here".to_string(),
            });
        }
        diag.errors.push(error);
    }
}

pub(super) fn render(u: &Unifier, diag: &Diagnostics, raised: &Raised) -> GoatError {
    let span = raised.span;
    let shown = |ty: &Ty| u.shown_where(ty, |var| u.is_scalar(var));
    match &raised.failure {
        UnifyFailure::TooComplex => GoatError::too_complex(
            span,
            "program too complex: these types grow too large to unify",
        ),
        UnifyFailure::Cycle { var, ty } => {
            let route = cycle_route(*var, &u.resolve(ty)).join(", then ");
            let through = if route.is_empty() {
                String::new()
            } else {
                format!(" (through {route})")
            };
            GoatError::new(
                span,
                format!("this value would have to contain itself{through}, which can't be built"),
            )
        }
        UnifyFailure::RowCycle(kind) => GoatError::new(
            span,
            format!(
                "this {} would have to contain itself, which can't be built",
                kind.noun()
            ),
        ),
        UnifyFailure::NotNumber {
            ty,
            found_is_number,
        } => {
            let shown = text(diag, &shown(ty));
            let (found, expected) = if *found_is_number {
                ("Number".to_string(), shown)
            } else {
                (shown, "Number".to_string())
            };
            let message = format!("type mismatch: expected `{expected}`, found `{found}`");
            error_with_origin(u, diag, span, message, [ty])
        }
        UnifyFailure::Violation { violation, whole } => {
            GoatError::new(span, violation_message(violation, &shown(whole), &diag.names, None))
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
            error_with_origin(u, diag, span, message, [a, b])
        }
        UnifyFailure::Mismatch { a, b } => {
            // Both numeric types read `Number`, so a clash between `Int`
            // and `Float` has to name them.
            let (a, b) = (shown(a), shown(b));
            let (found, expected) = match (text(diag, &a), text(diag, &b)) {
                (found, expected) if found == expected => {
                    (show_exact(&a, &diag.names), show_exact(&b, &diag.names))
                }
                shown => shown,
            };
            let message = format!("type mismatch: expected `{expected}`, found `{found}`");
            error_with_origin(u, diag, span, message, [&a, &b])
        }
        UnifyFailure::HiddenLabel { label, forced } => {
            hidden_label_error(u, diag, span, label, *forced)
        }
        UnifyFailure::Unexpected { kind, label, rows } => {
            let message = match kind {
                RowKind::Record => format!("record has an unexpected field `{label}`"),
                RowKind::Variant => format!(
                    "the tag `{label}` is not allowed here; the other side never has it"
                ),
            };
            error_with_row_origin(u, diag, span, message, rows)
        }
        UnifyFailure::Missing { kind, label, rows } => {
            let message = match kind {
                RowKind::Record => format!("record is missing field `{label}`"),
                RowKind::Variant => format!(
                    "the tag `{label}` is expected here, but this value is never `{label}`"
                ),
            };
            error_with_row_origin(u, diag, span, message, rows)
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
    u: &Unifier,
    diag: &Diagnostics,
    span: Span,
    message: String,
    shapes: [&Ty; N],
) -> GoatError {
    let origin = shapes
        .into_iter()
        .find_map(|ty| origin_of(u, ty).filter(|o| !inside_call(diag, *o)));
    error_at_origin(diag, span, message, origin)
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

pub(super) fn error_with_row_origin(
    u: &Unifier,
    diag: &Diagnostics,
    span: Span,
    message: String,
    rows: &[Row; 2],
) -> GoatError {
    let origin = rows.iter().find_map(|row| {
        let origin = u.origins.get(&row_shape(row).1?).copied()?;
        Some(origin).filter(|o| !inside_call(diag, *o))
    });
    error_at_origin(diag, span, message, origin)
}

#[cold]
pub(super) fn report_hidden_label(u: &Unifier, diag: &mut Diagnostics, span: Span, label: &str) {
    let forced = u.report.forced_absent.iter().position(|f| f.label == label);
    let error = hidden_label_error(u, diag, span, label, forced);
    diag.errors.push(error);
}

pub(super) fn hidden_label_error(
    u: &Unifier,
    diag: &Diagnostics,
    span: Span,
    label: &str,
    forced: Option<usize>,
) -> GoatError {
    match forced.map(|at| &u.report.forced_absent[at]) {
        Some(forced) => GoatError::new(forced.span, forced_message(diag, &forced.why, label))
            .with_label(span, format!("`{label}` is needed here")),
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
    u: &Unifier,
    diag: &mut Diagnostics,
    span: Span,
    violation: &Violation,
    whole: &Ty,
    op: Option<&str>,
) {
    let whole = u.shown(whole);
    diag.errors.push(GoatError::new(
        span,
        violation_message(violation, &whole, &diag.names, op),
    ));
}

/// Require `ty` to satisfy `kind` for the operator `op` at `span`. Returns
/// whether it does.
pub(super) fn require(
    u: &mut Unifier,
    diag: &mut Diagnostics,
    ty: &Ty,
    kind: Kind,
    op: BinOp,
    span: Span,
) -> bool {
    u.report.sort_site = Some((span, Some(op.symbol())));
    let verdict = u.constrain(ty, Kinds::of(kind));
    u.report.sort_site = None;
    match verdict {
        Ok(()) => true,
        Err(violation) => {
            report_violation(u, diag, span, &violation, ty, Some(op.symbol()));
            false
        }
    }
}

impl Inferer {
    /// `ty`, as a message writes it, once the numbers among its variables read as numbers.
    pub(super) fn shown_ty(&self, ty: &Ty) -> String {
        text(&self.diag, &self.u.shown(ty))
    }

    pub(super) fn report_spent_ids(&mut self, span: Span) {
        if self.u.store.report_spent() {
            self.diag.errors.push(GoatError::too_complex(
                span,
                "program too complex: it needs more type variables than the checker can number",
            ));
        }
    }

    /// [`Self::resolve`] with a recursive type unfolded until its head is a
    /// constructor, for code that inspects the head (`match`, calls).
    pub(super) fn resolve_head(&self, ty: &Ty) -> Ty {
        resolve_head(&self.u, ty)
    }

    /// A literal whose type is still open reads as `Int` to code that only
    /// inspects what kind of type it has.
    pub(super) fn undecided_as_int(&self, ty: Ty) -> Ty {
        undecided_as_int(&self.u, ty)
    }

    pub(super) fn is_literal(&self, var: TypeVar) -> bool {
        self.u.store.is_literal(&var)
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
                self.diag.literal_args.insert(param.symbol, (literal, body));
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
