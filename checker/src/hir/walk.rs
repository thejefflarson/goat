//! Traversal of the HIR: children in source order, and a walk that needs no stack proportional to depth.

use super::{Expr, ExprKind};

/// Push `e`'s children so they pop in source order.
pub fn push_children<'a>(e: &'a Expr, pending: &mut Vec<&'a Expr>) {
    let at = pending.len();
    for_each_child(e, &mut |c| pending.push(c));
    pending[at..].reverse();
}

/// Visit `e` and everything under it, each node before its children, using no
/// stack proportional to the tree's depth: a long chain of `Let`s is a deep tree.
pub fn for_each_node<'a>(root: &'a Expr, f: &mut impl FnMut(&'a Expr)) {
    let mut pending = vec![root];
    while let Some(e) = pending.pop() {
        f(e);
        push_children(e, &mut pending);
    }
}

pub fn for_each_child<'a>(e: &'a Expr, f: &mut impl FnMut(&'a Expr)) {
    match &e.kind {
        ExprKind::Let { value, rest, .. } => {
            f(value);
            rest.iter().for_each(|r| f(r));
        }
        ExprKind::Func { body, .. } => f(body),
        ExprKind::App { callee, args } => {
            f(callee);
            args.iter().for_each(f);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            f(cond);
            f(then_branch);
            else_branch.iter().for_each(|e| f(e));
        }
        ExprKind::Bin { lhs, rhs, .. } | ExprKind::And { lhs, rhs } | ExprKind::Or { lhs, rhs } => {
            f(lhs);
            f(rhs);
        }
        ExprKind::Not(operand) | ExprKind::Try(operand) => f(operand),
        ExprKind::Record { fields } => fields.iter().for_each(|(_, v)| f(v)),
        ExprKind::Spread { base, fields } => {
            f(base);
            fields.iter().for_each(|(_, v)| f(v));
        }
        ExprKind::Restrict { record, .. } | ExprKind::Field { record, .. } => f(record),
        ExprKind::TrapText(message) => f(message),
        ExprKind::Tag { payload, .. } => payload.iter().for_each(|p| f(p)),
        ExprKind::Match {
            scrutinee,
            arms,
            else_branch,
        } => {
            f(scrutinee);
            arms.iter().for_each(|a| f(&a.body));
            else_branch.iter().for_each(|e| f(e));
        }
        ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Str(_)
        | ExprKind::Trap(_)
        | ExprKind::Foreign { .. }
        | ExprKind::Bool(_)
        | ExprKind::Builtin(_)
        | ExprKind::Var { .. } => {}
    }
}

/// [`for_each_child`], to change them.
pub fn for_each_child_mut<'a>(e: &'a mut Expr, f: &mut impl FnMut(&'a mut Expr)) {
    match &mut e.kind {
        ExprKind::Let { value, rest, .. } => {
            f(value);
            rest.iter_mut().for_each(|r| f(r));
        }
        ExprKind::Func { body, .. } => f(body),
        ExprKind::App { callee, args } => {
            f(callee);
            args.iter_mut().for_each(f);
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            f(cond);
            f(then_branch);
            else_branch.iter_mut().for_each(|e| f(e));
        }
        ExprKind::Bin { lhs, rhs, .. } | ExprKind::And { lhs, rhs } | ExprKind::Or { lhs, rhs } => {
            f(lhs);
            f(rhs);
        }
        ExprKind::Not(operand) | ExprKind::Try(operand) => f(operand),
        ExprKind::Record { fields } => fields.iter_mut().for_each(|(_, v)| f(v)),
        ExprKind::Spread { base, fields } => {
            f(base);
            fields.iter_mut().for_each(|(_, v)| f(v));
        }
        ExprKind::Restrict { record, .. } | ExprKind::Field { record, .. } => f(record),
        ExprKind::TrapText(message) => f(message),
        ExprKind::Tag { payload, .. } => payload.iter_mut().for_each(|p| f(p)),
        ExprKind::Match {
            scrutinee,
            arms,
            else_branch,
        } => {
            f(scrutinee);
            arms.iter_mut().for_each(|a| f(&mut a.body));
            else_branch.iter_mut().for_each(|e| f(e));
        }
        ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Str(_)
        | ExprKind::Trap(_)
        | ExprKind::Foreign { .. }
        | ExprKind::Bool(_)
        | ExprKind::Builtin(_)
        | ExprKind::Var { .. } => {}
    }
}
