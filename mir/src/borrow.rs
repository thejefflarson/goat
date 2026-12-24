//! Borrowed parameters (ADR 0004): a direct call to a leaf function that only reads a pointer
//! argument does not hand it a reference, so a value the caller goes on using costs no retain and
//! release.
//!
//! A parameter is lent only when every call passes it a local the caller still holds afterwards,
//! so the caller never keeps a value alive, or releases one, on a borrower's account: stack
//! frames and lifetimes are those of the owned convention. A function that calls something, or
//! that anything tail-calls, lends nothing.

use std::collections::BTreeSet;

use crate::hoist::mentioned;
use crate::mir::*;

/// Marks the parameters that may be borrowed. The reference-count pass then withdraws each one
/// that some call would have to release.
pub(crate) fn borrow_params(program: &mut Program) {
    let mut excluded = program.host_called();
    for func in &program.funcs {
        func.body.for_each_node(&mut |e| {
            if let Expr::TailCall(Callee::Direct(f), _) = e {
                excluded.insert(*f);
            }
        });
    }
    for (i, func) in program.funcs.iter_mut().enumerate() {
        if func.env.is_none() && !excluded.contains(&FuncId(i as u32)) && is_leaf(&func.body) {
            func.borrowed = read_only_params(func);
        }
    }
}

fn is_leaf(body: &Expr) -> bool {
    let mut leaf = true;
    body.for_each_node(&mut |e| {
        leaf &= !matches!(
            e,
            Expr::CallDirect(..) | Expr::CallClosure(..) | Expr::TailCall(..)
        );
    });
    leaf
}

/// The pointer parameters whose every mention reads through them.
fn read_only_params(func: &Func) -> BTreeSet<Local> {
    let mut found: BTreeSet<Local> = func
        .params
        .iter()
        .filter(|p| p.1.is_ptr())
        .map(|p| p.0)
        .collect();
    func.body.for_each_node(&mut |e| {
        let reads = matches!(
            e,
            Expr::Field(..)
                | Expr::Payload(..)
                | Expr::Switch(..)
                | Expr::StrLen(_)
                | Expr::StrChars(_)
                | Expr::StrEq(..)
                | Expr::HandleEq(..)
                | Expr::StrByte(..)
                | Expr::StrChar(..)
                | Expr::StrJoin(..)
                | Expr::StrSlice(..)
                | Expr::Write(Write::Str(_))
                | Expr::Frame(FrameOp::Put(_))
                | Expr::CallForeign(..)
        );
        if !reads {
            mentioned(e, &mut |x| {
                found.remove(&x);
            });
        }
    });
    found
}
