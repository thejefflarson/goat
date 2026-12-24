//! A result may not be dropped (ADR 0050). This runs once inference is over and reads each
//! dropped value's final type, so the order of statements can't change what it says.

use crate::error::GoatError;
use crate::hir::walk::for_each_node;
use crate::hir::{Expr, ExprKind, Span};
use crate::infer::Typed;
use crate::lower::Known;
use crate::ty::{Row, Ty, TypeVar, Wrapper, field_of};
use std::collections::{HashMap, HashSet};

const LONGEST_QUOTE: usize = 40;

/// How many options and loop variables to look through, which stops one that holds itself.
const DEEPEST: usize = 32;

/// The source at `span`, or `…` for what is too long to quote.
pub(crate) fn quoted(source: &str, span: Span) -> Option<String> {
    if span.in_prelude() {
        return None;
    }
    let text = source.get(span.start..span.end)?.trim();
    Some(if text.len() <= LONGEST_QUOTE && !text.contains('\n') {
        text.to_string()
    } else {
        "…".to_string()
    })
}

/// What dropping a value would lose.
enum Lost {
    /// A result, and whether `unwrap` takes it: its `Err` is text, or not yet known.
    Result { unwraps: bool },
    /// A result inside an option.
    Held,
}

/// Where a value is dropped, which decides how the advice has to be written.
#[derive(Clone, Copy)]
enum Place {
    Dropped,
    /// The branch of an `if` with no `else`, which has to answer nothing.
    LoneBranch,
}

/// What a loop's type variables stand for where it is entered. A loop lowers to a function
/// that is generalized like any other, so its body's types are read through this.
#[derive(Default)]
struct Instances(HashMap<TypeVar, Ty>);

impl Instances {
    fn of_loops(known: &Known, typed: &Typed) -> Instances {
        let mut instances = Instances::default();
        for (function, entry) in &known.loops {
            if let (Some(scheme), Some(used)) =
                (typed.schemes.get(function), typed.node_types.get(entry))
            {
                instances.record(&scheme.ty, used, &scheme.vars, &mut HashSet::new());
            }
        }
        instances
    }

    /// Note what each of `vars` in `general` is in `used`, an instance of it.
    fn record(&mut self, general: &Ty, used: &Ty, vars: &[TypeVar], seen: &mut HashSet<(Ty, Ty)>) {
        match (general, used) {
            (Ty::Var(v), _) if vars.contains(v) => {
                self.0.insert(*v, used.clone());
            }
            (Ty::Rec(..), _) | (_, Ty::Rec(..)) => {
                if seen.insert((general.clone(), used.clone())) {
                    let (general, used) = (general.unfold_head(), used.unfold_head());
                    self.record(&general, &used, vars, seen);
                }
            }
            (Ty::Func(params, answer), Ty::Func(given, got)) => {
                for (param, arg) in params.iter().zip(given.iter()) {
                    self.record(param, arg, vars, seen);
                }
                self.record(answer, got, vars, seen);
            }
            (Ty::Record(row), Ty::Record(used)) | (Ty::Variant(row), Ty::Variant(used)) => {
                let mut next = row;
                while let Row::Extend {
                    label, field, rest, ..
                } = next
                {
                    if let Some(used) = field_of(used, label) {
                        self.record(field, used, vars, seen);
                    }
                    next = rest;
                }
            }
            _ => {}
        }
    }

    /// `ty` with its head read through the loops it came from.
    fn head(&self, ty: &Ty) -> Ty {
        let mut ty = ty;
        for _ in 0..DEEPEST {
            match ty {
                Ty::Var(v) => match self.0.get(v) {
                    Some(used) => ty = used,
                    None => break,
                },
                _ => break,
            }
        }
        ty.unfold_head()
    }

    fn lost(&self, ty: &Ty, depth: usize) -> Option<Lost> {
        let Ty::Variant(row) = self.head(ty) else {
            return None;
        };
        match Wrapper::of(&row)? {
            Wrapper::Result => Some(Lost::Result {
                unwraps: field_of(&row, "Err")
                    .is_none_or(|why| matches!(self.head(why), Ty::Str | Ty::Var(_))),
            }),
            Wrapper::Option => self
                .lost(field_of(&row, "Some")?, depth.checked_sub(1)?)
                .map(|_| Lost::Held),
        }
    }

    /// The error for dropping the value of the block `dropped`, when that loses a result.
    fn refusal(&self, dropped: &Expr, ty: &Ty, source: &str, place: Place) -> Option<GoatError> {
        if named(dropped) {
            return None;
        }
        let value = answer(dropped)?;
        let lost = self.lost(ty, DEEPEST)?;
        let written = quoted(source, value.span)?;
        Some(GoatError::new(value.span, message(lost, &written, place)))
    }
}

/// The expression whose value the block `expr` has, or `None` when it ends by naming it.
fn answer(mut expr: &Expr) -> Option<&Expr> {
    while let ExprKind::Let { rest, .. } = &expr.kind {
        expr = rest.as_deref()?;
    }
    Some(expr)
}

/// Whether every way through `expr` ends by naming its value, which drops it on purpose.
fn named(expr: &Expr) -> bool {
    let mut pending = vec![expr];
    while let Some(block) = pending.pop() {
        let Some(value) = answer(block) else {
            continue;
        };
        match &value.kind {
            ExprKind::If {
                then_branch,
                else_branch: Some(else_branch),
                ..
            } => pending.extend([&**then_branch, &**else_branch]),
            ExprKind::Match {
                arms, else_branch, ..
            } => {
                pending.extend(arms.iter().map(|arm| &arm.body));
                pending.extend(else_branch.as_deref());
            }
            _ => return false,
        }
    }
    true
}

/// The refusal of an `if` with no `else` whose branch answers a result, which inference
/// meets as a type that isn't `Unit`.
pub(crate) fn lone_branch(branch: &Expr, ty: &Ty, source: &str) -> Option<GoatError> {
    Instances::default().refusal(branch, ty, source, Place::LoneBranch)
}

fn message(lost: Lost, written: &str, place: Place) -> String {
    let (subject, value) = match written {
        "…" => ("This".to_string(), "…"),
        _ => (format!("`{written}`"), written),
    };
    let (end, after_name) = match place {
        Place::Dropped => ("", ""),
        Place::LoneBranch => (";", "; nothing()"),
    };
    let name = format!("`ignored = {value}{after_name}`");
    match lost {
        Lost::Result { unwraps } => {
            let stop = match (unwraps, written) {
                (false, _) => String::new(),
                (true, "…") => {
                    ", or put `unwrap(…)` around it to stop the program if it failed".to_string()
                }
                (true, _) => {
                    format!(", or write `unwrap({value}){end}` to stop the program if it failed")
                }
            };
            format!(
                "{subject} can fail, and nothing checks whether it did. `match` it{stop}. \
                 To ignore it on purpose, give it a name: {name}."
            )
        }
        Lost::Held => format!(
            "{subject} may hold a failure, and nothing checks it. `match` it, or give it a \
             name to ignore it: {name}."
        ),
    }
}

/// One error for each statement, loop body or last value that drops a result.
pub(crate) fn check(root: &Expr, known: &Known, typed: &Typed, source: &str) -> Vec<GoatError> {
    let mut dropped = vec![root];
    for_each_node(root, &mut |expr| {
        if known.dropped.contains(&expr.id) {
            dropped.push(expr);
        }
    });
    let instances = Instances::of_loops(known, typed);
    let mut errors: Vec<GoatError> = dropped
        .into_iter()
        .filter_map(|block| {
            let ty = typed.node_types.get(&answer(block)?.id)?;
            instances.refusal(block, ty, source, Place::Dropped)
        })
        .collect();
    errors.sort_by_key(|error| (error.span.start, error.span.end));
    errors.dedup_by_key(|error| (error.span.start, error.span.end));
    errors
}
