//! What the window contract says that a function's own body cannot (ADR 0015): the first
//! parameter of `update` and of `draw` is the model, and the model's type is `init`'s. A
//! parameter's type is the generalized function's, which the contract never reaches, so the
//! model's is read from the use of `init` that the contract unifies with it.

use super::row_fields;
use crate::hir::walk::for_each_node;
use crate::hir::{Expr, ExprId, ExprKind, Interactive, Symbol};
use crate::infer::Typed;
use crate::ty::Ty;

/// An expression that is the model, or a field somewhere inside it.
pub(super) struct ModelRead {
    pub(super) init: ExprId,
    /// The fields taken from the model, the last one first.
    fields: Vec<String>,
}

impl ModelRead {
    pub(super) fn of(root: &Expr, contract: &Interactive, receiver: &Expr) -> Option<ModelRead> {
        let mut base = receiver;
        let mut fields = Vec::new();
        while let ExprKind::Field { record, label } = &base.kind {
            fields.push(label.clone());
            base = record;
        }
        let ExprKind::Var { symbol, .. } = base.kind else {
            return None;
        };
        holds_model(root, contract, symbol).then_some(ModelRead {
            init: contract.init.use_id,
            fields,
        })
    }

    /// The type of the record read, when `init`'s type says it is one.
    pub(super) fn record(&self, typed: &Typed) -> Option<Ty> {
        let mut ty = typed.node_types.get(&self.init)?.unfold_head();
        for label in self.fields.iter().rev() {
            let Ty::Record(row) = ty else { return None };
            let (_, field) = row_fields(&row).into_iter().find(|(l, _)| l == label)?;
            ty = field.unfold_head();
        }
        matches!(ty, Ty::Record(_)).then_some(ty)
    }
}

fn holds_model(root: &Expr, contract: &Interactive, symbol: Symbol) -> bool {
    let functions = [contract.update.span, contract.draw.span];
    let mut found = false;
    for_each_node(root, &mut |e| {
        if let ExprKind::Func { params, .. } = &e.kind {
            found |= functions.contains(&e.span)
                && params.first().is_some_and(|model| model.symbol == symbol);
        }
    });
    found
}
