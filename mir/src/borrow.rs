//! Borrowed parameters (ADR 0004): a function that only reads a pointer parameter, or passes it on
//! to another that does, is compiled a second time without owning it. A call that goes on using the
//! value calls that version, and neither side touches the count.
//!
//! A value is lent only when the caller holds it past the call anyway, so a borrowing version never
//! keeps one alive, or leaves one to be released, on a borrower's account.

use std::collections::{BTreeMap, BTreeSet};

use crate::hoist::mentioned;
use crate::mir::*;

/// How a function uses each local it names.
#[derive(Default)]
struct Uses {
    /// Named by something other than a read or a direct call's argument.
    kept: BTreeSet<Local>,
    /// Given to a parameter of a direct call.
    passed: Vec<(Local, FuncId, usize)>,
}

impl Uses {
    fn of(body: &Expr) -> Uses {
        let mut named: BTreeMap<Local, usize> = BTreeMap::new();
        let mut passed = Vec::new();
        body.for_each_node(&mut |e| match e {
            Expr::CallDirect(f, args) | Expr::TailCall(Callee::Direct(f), args) => {
                passed.extend(args.iter().enumerate().filter_map(|(i, arg)| match arg {
                    Expr::Local(x) => Some((*x, *f, i)),
                    _ => None,
                }));
            }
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
            | Expr::CallForeign(..) => {}
            other => mentioned(other, &mut |x| *named.entry(x).or_default() += 1),
        });
        for (x, ..) in &passed {
            if let Some(n) = named.get_mut(x) {
                *n -= 1;
            }
        }
        named.retain(|_, n| *n > 0);
        Uses {
            kept: named.into_keys().collect(),
            passed,
        }
    }
}

/// Which parameters of which functions can be borrowed.
pub(crate) struct Borrowable {
    params: Vec<Vec<bool>>,
    /// The records some `SetField` overwrites: a value loaded out of one can be released by the
    /// write while it is still being read, so it takes its own reference.
    mutable: BTreeSet<LayoutId>,
}

fn record_of(func: &Func, x: Local) -> Option<LayoutId> {
    match func.local_ty(x)? {
        MTy::Ptr(HeapKind::Record(l)) => Some(l),
        _ => None,
    }
}

impl Borrowable {
    pub(crate) fn of(funcs: &[Func]) -> Borrowable {
        let uses: Vec<Uses> = funcs.iter().map(|f| Uses::of(&f.body)).collect();
        let mut can: Vec<Vec<bool>> = funcs
            .iter()
            .zip(&uses)
            .map(|(func, uses)| {
                let param = |&(x, ty): &(Local, MTy)| {
                    func.env.is_none() && ty.is_ptr() && !uses.kept.contains(&x)
                };
                func.params.iter().map(param).collect()
            })
            .collect();

        // A parameter passed on to one that cannot be borrowed cannot be either.
        let mut passers: BTreeMap<(usize, usize), Vec<(usize, usize)>> = BTreeMap::new();
        let mut refused = Vec::new();
        for (f, (func, uses)) in funcs.iter().zip(&uses).enumerate() {
            for &(x, g, j) in &uses.passed {
                let Some(i) = func.params.iter().position(|p| p.0 == x) else {
                    continue;
                };
                let to = (g.0 as usize, j);
                passers.entry(to).or_default().push((f, i));
                if !can[to.0][to.1] {
                    refused.push((f, i));
                }
            }
        }
        while let Some((f, i)) = refused.pop() {
            if std::mem::replace(&mut can[f][i], false) {
                refused.extend(passers.get(&(f, i)).into_iter().flatten());
            }
        }
        let mut mutable = BTreeSet::new();
        for func in funcs {
            func.body.for_each_node(&mut |e| {
                if let Expr::SetField(x, ..) = e {
                    mutable.extend(record_of(func, *x));
                }
            });
        }
        Borrowable {
            params: can,
            mutable,
        }
    }

    pub(crate) fn any(&self, f: FuncId) -> bool {
        self.params[f.0 as usize].contains(&true)
    }

    pub(crate) fn param(&self, f: FuncId, i: usize) -> bool {
        self.params.get(f.0 as usize).and_then(|p| p.get(i)) == Some(&true)
    }

    /// Makes `func` borrow the parameters `mask` marks, and every value loaded out of a borrowed
    /// one that it in turn only reads or passes on.
    pub(crate) fn lend(&self, func: &mut Func, mask: &[bool]) {
        let uses = Uses::of(&func.body);
        let refused: BTreeSet<Local> = uses
            .passed
            .iter()
            .filter(|&&(_, g, j)| !self.param(g, j))
            .map(|&(x, ..)| x)
            .chain(uses.kept)
            .collect();
        func.borrowed = func
            .params
            .iter()
            .zip(mask)
            .filter(|&(_, &lent)| lent)
            .map(|(p, _)| p.0)
            .collect();
        let written: BTreeSet<Local> = func
            .params
            .iter()
            .map(|p| p.0)
            .chain(func.locals.keys().copied())
            .filter(|&x| record_of(func, x).is_some_and(|l| self.mutable.contains(&l)))
            .collect();
        let (borrowed, locals) = (&mut func.borrowed, &func.locals);
        func.body.for_each_node_mut(&mut |e| {
            let Expr::Let(x, value, _) = e else { return };
            let (Expr::Field(from, _) | Expr::Payload(from, ..)) = **value else {
                return;
            };
            if borrowed.contains(&from)
                && !written.contains(&from)
                && locals.get(x).is_some_and(|ty| ty.is_ptr())
                && !refused.contains(x)
            {
                borrowed.insert(*x);
                let load = std::mem::replace(&mut **value, Expr::Const(Const::Unit));
                **value = Expr::Peek(Box::new(load));
            }
        });
    }
}
