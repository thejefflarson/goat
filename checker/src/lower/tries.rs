//! `e?`: where it may be written (ADR 0050).

use super::*;
use crate::hir::walk::for_each_child_mut;
use crate::invariant::required;

/// How much of [`MAX_DEPTH`] one `?` uses: it becomes a `match` around the rest of its
/// `program`, with the bindings that hold what it took.
const DEPTH_PER_TRY: usize = 4;

/// What a `?` hands its failure back to.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Returns {
    /// The top level, which nothing calls.
    #[default]
    Nothing,
    Program,
    /// A loop's body, which lowers to a hidden function.
    Loop,
}

impl Lower {
    pub(super) fn lower_try(&mut self, span: Span, operand: Expr) -> Expr {
        let refusal = match self.returns {
            Returns::Program => {
                self.budget.depth += DEPTH_PER_TRY;
                if self.budget.depth <= MAX_DEPTH {
                    return self.node(span, ExprKind::Try(Box::new(operand)));
                }
                self.budget.exceeded = true;
                "expression nested too deeply"
            }
            Returns::Nothing => {
                "`?` hands a failure back to whoever called, and nobody called this. Use `match`, \
                 or `unwrap(…)` to stop the program."
            }
            Returns::Loop => "`?` doesn't work inside a loop yet. Use `match` here.",
        };
        self.diag.errors.push(GoatError::new(span, refusal));
        self.abandon(span, operand)
    }

    /// `operand`, then a value of any type, so a refused `?` raises nothing more.
    fn abandon(&mut self, span: Span, operand: Expr) -> Expr {
        let symbol = self.fresh_symbol();
        let stop = self.node(span, ExprKind::Trap(String::new()));
        self.let_node(span, (symbol, DISCARD_NAME), operand, stop)
    }

    /// The host calls `update` and `draw`, which have to answer a model and a picture, so a
    /// `?` in either is refused.
    pub(super) fn refuse_contract_tries(&mut self, root: &mut Expr) {
        let bindings = required(
            interactive::contract_bindings(root),
            "an interactive program binds the contract",
        );
        for ((name, answers), (symbol, _)) in [("update", "a model"), ("draw", "a picture")]
            .into_iter()
            .zip(bindings.into_iter().skip(1))
        {
            let Some(function) = binding_mut(root, symbol) else {
                continue;
            };
            let message = format!(
                "`?` can't be used in `{name}`, which has to answer {answers}. Use `match`."
            );
            self.refuse_own_tries(function, &message);
        }
    }

    /// Refuse each `?` that `function` itself answers for, not one in a `program` inside it.
    fn refuse_own_tries(&mut self, function: &mut Expr, message: &str) {
        let ExprKind::Func { body, .. } = &mut function.kind else {
            return;
        };
        let mut pending: Vec<&mut Expr> = vec![body];
        while let Some(expr) = pending.pop() {
            if let ExprKind::Try(operand) = &mut expr.kind {
                self.diag.errors.push(GoatError::new(expr.span, message));
                let unit = self.node(expr.span, ExprKind::Unit);
                let operand = std::mem::replace(&mut **operand, unit);
                *expr = self.abandon(expr.span, operand);
            }
            if !matches!(expr.kind, ExprKind::Func { .. }) {
                for_each_child_mut(expr, &mut |child| pending.push(child));
            }
        }
    }
}

/// The value the root chain binds to `symbol`.
fn binding_mut(root: &mut Expr, symbol: Symbol) -> Option<&mut Expr> {
    let mut next = Some(root);
    while let Some(expr) = next {
        let ExprKind::Let {
            symbol: bound,
            value,
            rest,
            ..
        } = &mut expr.kind
        else {
            return None;
        };
        if *bound == symbol {
            return Some(value);
        }
        next = rest.as_deref_mut();
    }
    None
}
