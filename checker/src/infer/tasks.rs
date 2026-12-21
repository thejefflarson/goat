//! The types of `channel`, `bounded_channel` and `spawn` (ADR 0048): let-polymorphic schemes the
//! checker is given because these built-ins have no goat body.
//!
//! A handle is a record of methods that each take the handle first, so `talk.send(3)` is the dot
//! call of ADR 0031, and so its type is recursive (ADR 0032): the handle `h` is `{send: (h, a) ->
//! Unit, receive: (h) -> a, try_receive: (h) -> Lookup(a)}`. The calculus types the same names
//! with `h` a second quantified variable, which the checker instantiates to this type.

use super::Inferer;
use crate::error::{ErrorKind, GoatError};
use crate::hir::{Builtin, Expr, ExprKind};
use crate::lower::DotCall;
use crate::ty::{Group, METHOD, Row, Ty, TypeVar};
use std::sync::Arc;

/// The group of the prelude's `tag Lookup = Missing | Found(_)`.
fn lookup_group(groups: &[Arc<Group>]) -> Option<&Arc<Group>> {
    groups.iter().find(|g| {
        g.params == 1
            && ["Missing", "Found"]
                .iter()
                .all(|tag| g.tags.iter().any(|(name, _)| name == tag))
    })
}

/// The recursive record of methods `μhandle. {…}`, in the given order, which is the order of
/// the calculus's schemes.
fn handle(binder: TypeVar, fields: Vec<(&str, Ty)>) -> Ty {
    let record = Ty::Record(
        fields
            .into_iter()
            .rev()
            .fold(Row::Empty, |rest, (label, field)| Row::Extend {
                at: Default::default(),
                label: label.to_string(),
                field: Arc::new(field),
                method: Arc::new(METHOD),
                rest: Arc::new(rest),
            }),
    );
    Ty::Rec(binder, Arc::new(record))
}

impl Inferer {
    /// The type of the built-in `builtin` used as a value: `() -> handle`, `(Int) -> handle` or
    /// `(() -> a) -> handle`, for a fresh message type `a` and handle variable `h`.
    pub(super) fn task_builtin_ty(&mut self, expr: &Expr, builtin: Builtin) -> Ty {
        let Some(lookup) = lookup_group(&self.dots.groups).cloned() else {
            self.solver.diag.errors.push(GoatError::new(
                expr.span,
                "`channel` needs the prelude's `Lookup` group, which this program doesn't have",
            ));
            return self.solver.u.fresh();
        };
        let (message, knot, binder) = (
            self.solver.u.fresh_id(),
            self.solver.u.fresh_id(),
            self.solver.u.fresh_id(),
        );
        let (a, h) = (Ty::Var(message), Ty::Var(knot));
        let receive = Ty::func(vec![h.clone()], a.clone());
        let try_receive = Ty::func(vec![h.clone()], lookup.instantiate_with(binder, &[message]));
        match builtin {
            Builtin::Spawn => Ty::func(
                vec![Ty::func(Vec::new(), a)],
                handle(
                    knot,
                    vec![("receive", receive), ("try_receive", try_receive)],
                ),
            ),
            _ => {
                let send = Ty::func(vec![h, a], Ty::Unit);
                let capacity = if builtin == Builtin::Channel {
                    Vec::new()
                } else {
                    vec![Ty::Int]
                };
                Ty::func(
                    capacity,
                    handle(
                        knot,
                        vec![
                            ("send", send),
                            ("receive", receive),
                            ("try_receive", try_receive),
                        ],
                    ),
                )
            }
        }
    }

    /// The message for `talk.send(x)` where `x` is not the type `talk` already carries.
    pub(super) fn mixed_messages(
        &self,
        dot: &DotCall,
        head: &Ty,
        receiver: &str,
        before: usize,
    ) -> Option<String> {
        let Ty::Func(params, _) = head else {
            return None;
        };
        let [handle, message] = params.as_slice() else {
            return None;
        };
        let mismatch = self.solver.diag.errors[before..]
            .iter()
            .any(|e| e.kind == ErrorKind::Mismatch);
        let Ty::Record(row) = self.solver.resolve_head(handle) else {
            return None;
        };
        let is_channel = row.closed_fields().is_some_and(|fields| {
            ["receive", "send", "try_receive"]
                .iter()
                .all(|label| fields.iter().any(|(l, _)| l == label))
        });
        (mismatch && dot.label == "send" && is_channel).then(|| {
            let carried = self.solver.diag.text(&self.solver.resolve_head(message));
            format!(
                "`{receiver}` is one channel, so all its messages have one type, and it carries {carried}. \
                 This message is a different type."
            )
        })
    }

    /// The message for `spawn(value)`, when the argument is known not to be a function.
    pub(super) fn spawn_message(&mut self, arg: &Expr, arg_ty: &Ty) -> Option<String> {
        if matches!(self.solver.resolve_head(arg_ty), Ty::Func(..) | Ty::Var(_)) {
            return None;
        }
        let text = self.dots.source.get(arg.span.start..arg.span.end)?;
        Some(match &arg.kind {
            ExprKind::App { .. } => format!(
                "`spawn` takes a program to run, but `{text}` has already run and gave a value. \
                 Write `spawn(program() do {text} done)` to run it on the task."
            ),
            _ => format!(
                "`spawn` takes a program to run, like `spawn(program() do … done)`, \
                 but `{text}` is a value."
            ),
        })
    }
}
