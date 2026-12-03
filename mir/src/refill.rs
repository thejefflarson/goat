//! A record that dies once its fields are loaded lends its cell to the record
//! of the same layout built afterwards. The hoisting pass has already moved
//! the loads of a pointer-holding record up to its binding; here the record is
//! hollowed right after them, so the fields it held have one reference each by
//! the time the code that consumes them runs, and the cell is written again
//! where the new record is built. `Hollow` and `RefillRecord` fall back to
//! releasing and allocating when the record is shared, so the choice costs a
//! count check.
//!
//! The new record must be built on the straight line below the loads: a
//! branch that skipped it would leave the token unconsumed.

use crate::hoist::{mentioned, record_fields};
use crate::mir::*;
use crate::rc::max_local;

pub(crate) fn refill_dead_records(program: &mut Program) {
    let layouts = &program.layouts;
    for func in &mut program.funcs {
        let record = |func: &Func, x: Local| -> Option<LayoutId> {
            let fields = record_fields(layouts, func.local_ty(x))?;
            match func.local_ty(x)? {
                MTy::Ptr(HeapKind::Record(l)) if fields.iter().any(|t| t.is_ptr()) => Some(l),
                _ => None,
            }
        };
        let mut next = max_local(func) + 1;
        let mut tokens = Vec::new();
        let params: Vec<Local> = func.params.iter().map(|p| p.0).collect();
        let mut body = std::mem::replace(&mut func.body, Expr::Const(Const::Unit));
        for x in params {
            if let Some(layout) = record(func, x) {
                lend(x, layout, &mut body, &mut next, &mut tokens);
            }
        }
        body.for_each_node_mut(&mut |e| {
            if let Expr::Let(x, _, rest) = e
                && let Some(layout) = record(func, *x)
            {
                lend(*x, layout, rest, &mut next, &mut tokens);
            }
        });
        func.body = body;
        for (token, layout) in tokens {
            func.locals
                .insert(token, MTy::Ptr(HeapKind::Record(layout)));
        }
    }
}

/// Hollows `x` below its loads in `body` when a record of its layout is built
/// further down and `x` is not named after the loads.
fn lend(
    x: Local,
    layout: LayoutId,
    body: &mut Expr,
    next: &mut u32,
    tokens: &mut Vec<(Local, LayoutId)>,
) {
    let mut rest = body;
    while matches!(rest, Expr::Let(_, value, _) if matches!(**value, Expr::Field(r, _) if r == x)) {
        let Expr::Let(_, _, below) = rest else {
            unreachable!("checked above")
        };
        rest = below;
    }
    let mut named = false;
    rest.for_each_node(&mut |e| mentioned(e, &mut |y| named |= y == x));
    let token = Local(*next);
    let refill = &mut |e: &mut Expr| match e {
        Expr::AllocRecord(l, fields) if *l == layout => {
            let fields = std::mem::take(fields);
            *e = Expr::RefillRecord(token, layout, fields);
            true
        }
        _ => false,
    };
    if named || !rewrite_first(rest, refill) {
        return;
    }
    *next += 1;
    tokens.push((token, layout));
    let inner = std::mem::replace(rest, Expr::Const(Const::Unit));
    *rest = Expr::Let(token, Box::new(Expr::Hollow(x)), Box::new(inner));
}

/// Rewrites the first node `rewrite` accepts among those that always run: a
/// `Let` value and body, an `If` condition, an operand. A branch or an arm may
/// be skipped, so none is entered. A chain of `Let`s is followed in a loop so a
/// long block costs no stack.
pub(crate) fn rewrite_first(e: &mut Expr, rewrite: &mut impl FnMut(&mut Expr) -> bool) -> bool {
    let mut e = e;
    loop {
        if rewrite(e) {
            return true;
        }
        match e {
            Expr::Let(_, value, body) => {
                if rewrite_first(value, rewrite) {
                    return true;
                }
                e = body;
            }
            Expr::If(cond, ..) => return rewrite_first(cond, rewrite),
            Expr::Switch(..) | Expr::Unpack(..) => return false,
            _ => {
                let mut done = false;
                e.for_each_child_mut(&mut |child| done = done || rewrite_first(child, rewrite));
                return done;
            }
        }
    }
}
