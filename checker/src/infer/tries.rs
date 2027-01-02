//! Whether each `e?` takes an option or a result (ADR 0050).
//!
//! `e?` takes the payload out of `e`, or makes the `program` it stands in answer the failure, so
//! `e` and the program's answer are the same one of the two, with the same `Err`. Either of them
//! settles it. While neither is known the pair waits with the other undecided constraints
//! ([`super::settle`]), so the order of statements does not change which it is.

use super::{Inferer, Solver};
use crate::error::GoatError;
use crate::hir::{Expr, Span};
use crate::invariant::required;
use crate::must_handle::quoted;
use crate::ty::{Group, Row, Ty, TypeVar, Wrapper, field_of};
use goat_unify::unifier::row_shape;
use std::sync::Arc;

/// The prelude's two groups.
#[derive(Clone)]
struct Groups {
    option: Arc<Group>,
    result: Arc<Group>,
}

/// One `e?` not yet known to take an option or a result.
pub(super) struct Try {
    operand: Ty,
    /// What `e?` gives when it doesn't hand a failure back.
    value: Ty,
    err: Ty,
    /// What the `program` it stands in answers.
    answer: Ty,
    span: Span,
    /// The source of `e`.
    written: String,
    groups: Groups,
}

impl Try {
    pub(super) fn types(&self) -> [&Ty; 4] {
        [&self.operand, &self.value, &self.err, &self.answer]
    }
}

/// What is known of a type a `?` hands over or back.
#[derive(Clone, Copy)]
enum Shape {
    Unknown,
    Wrapped(Wrapper),
    /// Neither, in the words a message uses for it.
    Other(&'static str),
}

fn words(kind: Wrapper) -> &'static str {
    match kind {
        Wrapper::Option => "an option",
        Wrapper::Result => "a result",
    }
}

impl Solver {
    fn shape(&self, ty: &Ty) -> Shape {
        Shape::Other(match self.resolve_head(ty) {
            Ty::Var(v) => match self.u.store.kinds_of(&v) {
                Some(kinds) if kinds.is_scalar() => "a number",
                _ => return Shape::Unknown,
            },
            Ty::Variant(row) => match Wrapper::of(&row) {
                Some(kind) => return Shape::Wrapped(kind),
                None if row_shape(&row).0.is_empty() => return Shape::Unknown,
                None => other_variant(&row),
            },
            Ty::Int | Ty::Float => "a number",
            Ty::Str => "a text",
            Ty::Bool => "a Bool",
            Ty::Record(_) => "a record",
            Ty::Func(..) => "a program",
            Ty::Unit => "nothing",
            _ => "something else",
        })
    }

    /// A fresh `Option` or `Result` with what it carries: the type, what `Some` or `Ok` holds,
    /// and what `Err` holds.
    fn wrapper_of(&mut self, kind: Wrapper, groups: &Groups) -> (Ty, Ty, Option<Ty>) {
        let (group, carried) = match kind {
            Wrapper::Option => (&groups.option, "Some"),
            Wrapper::Result => (&groups.result, "Ok"),
        };
        let binder = self.u.fresh_id();
        let args: Vec<TypeVar> = (0..group.params).map(|_| self.u.fresh_id()).collect();
        let whole = group.instantiate_with(binder, &args);
        let Ty::Variant(row) = whole.unfold_head() else {
            unreachable!("a group is a variant");
        };
        let value = required(field_of(&row, carried), "the prelude's tag carries a value");
        (whole, value.clone(), field_of(&row, "Err").cloned())
    }

    /// Unify what `e` is with `kind`, taking its value and its `Err` out.
    fn take_apart(&mut self, kind: Wrapper, t: &Try) {
        let (whole, value, err) = self.wrapper_of(kind, &t.groups);
        self.unify(&t.operand, &whole, t.span);
        self.unify(&t.value, &value, t.span);
        if let Some(err) = err {
            self.unify(&t.err, &err, t.span);
        }
    }

    /// Make the program answer `kind`, carrying the same `Err` as `e`. The two `Err`s are met
    /// first, so a difference between them is named as one.
    fn hand_back(&mut self, kind: Wrapper, t: &Try) {
        let (whole, _, err) = self.wrapper_of(kind, &t.groups);
        let ours = match self.resolve_head(&t.answer) {
            Ty::Variant(row) => field_of(&row, "Err").cloned(),
            _ => err,
        };
        if let Some(ours) = ours {
            let words = (self.err_words(&t.err), self.err_words(&ours));
            let before = self.diag.errors.len();
            self.unify(&ours, &t.err, t.span);
            if self.diag.errors.len() > before {
                let (theirs, ours) = words;
                let written = &t.written;
                self.diag.errors.truncate(before);
                self.diag.errors.push(GoatError::new(
                    t.span,
                    format!(
                        "`{written}?` hands back an `Err` that holds {theirs}, but this \
                         `program`'s `Err` holds {ours}. Both have to hold the same kind of thing."
                    ),
                ));
                return;
            }
        }
        self.unify(&t.answer, &whole, t.span);
    }

    fn err_words(&self, ty: &Ty) -> &'static str {
        match self.shape(ty) {
            Shape::Other(words) => words,
            Shape::Wrapped(kind) => words(kind),
            Shape::Unknown => "something else",
        }
    }

    /// Decide `t` if its operand or its program's answer says which it is.
    fn decide_try(&mut self, t: &Try) -> bool {
        let written = &t.written;
        let message = match (self.shape(&t.operand), self.shape(&t.answer)) {
            (Shape::Other(is), _) => format!(
                "`?` takes the value out of an option or a result, but `{written}` is {is}. \
                 Take the `?` off."
            ),
            (Shape::Unknown, Shape::Unknown) => return false,
            (operand, Shape::Other(is)) => {
                let (wanted, example) = match operand {
                    Shape::Wrapped(Wrapper::Result) => ("a result", "Ok(…)"),
                    _ => ("an option", "Some(…)"),
                };
                format!(
                    "`{written}?` hands a failure back from this `program`, so the `program` has \
                     to answer {wanted}, but it answers {is}. Answer `{example}` there."
                )
            }
            (Shape::Wrapped(Wrapper::Option), Shape::Wrapped(Wrapper::Result)) => format!(
                "This `program` answers a result, and `{written}` is an option. Give it a reason \
                 first: `ok_or({written}, \"why\")?`."
            ),
            (Shape::Wrapped(Wrapper::Result), Shape::Wrapped(Wrapper::Option)) => format!(
                "This `program` answers an option, and `{written}` is a result. Drop the reason \
                 first: `to_option({written})?`."
            ),
            (Shape::Wrapped(kind), _) | (_, Shape::Wrapped(kind)) => {
                self.take_apart(kind, t);
                self.hand_back(kind, t);
                return true;
            }
        };
        self.diag.errors.push(GoatError::new(t.span, message));
        true
    }

    /// Decide every `?` of `tries` that can be; whether any was.
    pub(super) fn decide_tries(&mut self, tries: &mut Vec<Try>) -> bool {
        let before = tries.len();
        tries.retain(|t| !self.decide_try(t));
        tries.len() < before
    }

    /// Nothing still to come can say which `t` is.
    pub(super) fn refuse_try(&mut self, t: &Try) {
        self.diag.errors.push(GoatError::new(
            t.span,
            "goat can't tell whether this is an option or a result. Use `match` here.",
        ));
    }
}

fn other_variant(row: &Row) -> &'static str {
    let (tags, _) = row_shape(row);
    let list = tags.iter().all(|tag| crate::kinds::is_list_tag(tag));
    if list { "a list" } else { "something else" }
}

impl Inferer {
    /// `e?`: `e`'s payload. An operand already known to be one of the two is taken apart at
    /// once; the program's answer is met when the program is complete.
    #[inline(never)]
    pub(super) fn infer_try(&mut self, span: Span, operand: &Expr) -> Ty {
        let operand_ty = self.infer(operand);
        self.solver.u.cursor = Some(span);
        let value = self.solver.u.fresh();
        let (Some(option), Some(result)) = (
            self.dots.known.option.clone(),
            self.dots.known.result.clone(),
        ) else {
            return value;
        };
        for tag in ["None", "Some", "Ok", "Err"] {
            self.out.matched.insert(tag.to_string());
        }
        let written = quoted(&self.dots.source, operand.span).unwrap_or_else(|| "…".to_string());
        let t = Try {
            operand: operand_ty,
            value: value.clone(),
            err: self.solver.u.fresh(),
            answer: Ty::Unit,
            span,
            written,
            groups: Groups { option, result },
        };
        match self.solver.shape(&t.operand) {
            Shape::Wrapped(kind) => self.solver.take_apart(kind, &t),
            Shape::Other(_) => {
                self.solver.decide_try(&t);
                return value;
            }
            Shape::Unknown => {}
        }
        if let Some(program) = self.answers.last_mut() {
            program.push(t);
        }
        value
    }

    /// The `?`s of a program now that `answer`, the type of its body, is inferred.
    pub(super) fn answer_tries(&mut self, mut tries: Vec<Try>, answer: &Ty) {
        if tries.is_empty() {
            return;
        }
        for t in &mut tries {
            t.answer = answer.clone();
        }
        self.solver.decide_tries(&mut tries);
        self.flows.pending.tries.append(&mut tries);
    }
}
