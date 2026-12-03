//! A variant cell that dies once its payload is loaded lends itself to the
//! variant of the same tag built afterwards. In `[head, ...tail] then
//! Link(f(head), acc)` the matched `Link` cell is the one the new `Link`
//! takes: the payload loads of the arm become an `Unpack`, which moves the
//! fields out of a cell held once and leaves it as a reuse token, and the
//! allocation becomes a `ReuseVariant` on that token. A shared cell has its
//! fields retained and the token is empty, so the allocation is fresh.
//!
//! Only a `Switch` in tail position qualifies, so the scrutinee is dead below
//! the arm, and only an allocation that always runs below the loads, so no path
//! leaves the token unconsumed. The new variant has the same layout and tag,
//! so the cell is the right size.

use std::collections::BTreeMap;

use crate::hoist::mentioned;
use crate::mir::*;
use crate::rc::max_local;
use crate::refill::rewrite_first;

pub(crate) fn unpack_dead_variants(program: &mut Program) {
    let layouts = &program.layouts;
    for func in &mut program.funcs {
        let mut body = std::mem::replace(&mut func.body, Expr::Const(Const::Unit));
        let mut cx = Cx {
            func,
            layouts,
            next: max_local(func) + 1,
            fresh: Vec::new(),
        };
        cx.tails(&mut body);
        let fresh = cx.fresh;
        func.body = body;
        func.locals.extend(fresh);
    }
}

struct Cx<'a> {
    func: &'a Func,
    layouts: &'a [Layout],
    next: u32,
    fresh: Vec<(Local, MTy)>,
}

impl<'a> Cx<'a> {
    fn tails(&mut self, e: &mut Expr) {
        let mut e = e;
        loop {
            match e {
                Expr::Let(_, _, body) | Expr::Unpack(.., body) => e = body,
                Expr::If(_, then, otherwise) => {
                    self.tails(then);
                    self.tails(otherwise);
                    return;
                }
                Expr::Switch(x, arms, default) => {
                    let x = *x;
                    let tags = self.tags(x);
                    for (tag, arm) in arms.iter_mut() {
                        self.arm(x, *tag, arm);
                        self.tails(arm);
                    }
                    let unmatched = tags.and_then(|(_, tags)| {
                        let mut left = tags.keys().filter(|t| arms.iter().all(|(a, _)| a != *t));
                        left.next().copied().filter(|_| left.next().is_none())
                    });
                    if let Some(tag) = unmatched {
                        self.arm(x, tag, default);
                    }
                    self.tails(default);
                    return;
                }
                _ => return,
            }
        }
    }

    fn tags(&self, x: Local) -> Option<(LayoutId, &'a BTreeMap<u32, Vec<MTy>>)> {
        match self.func.local_ty(x)? {
            MTy::Ptr(HeapKind::Variant(l) | HeapKind::List(l)) => {
                match self.layouts.get(l.0 as usize)? {
                    Layout::Variant(tags) => Some((l, tags)),
                    Layout::Record(_) => None,
                }
            }
            _ => None,
        }
    }

    /// Turns the payload loads at the head of `arm`, which runs when `x` holds
    /// `tag`, into an `Unpack` when `x` is named nowhere below them and a
    /// variant of the same layout and tag is built on the straight line below.
    fn arm(&mut self, x: Local, tag: u32, arm: &mut Expr) {
        let Some((layout, tags)) = self.tags(x) else {
            return;
        };
        let Some(payload) = tags.get(&tag).filter(|p| !p.is_empty()) else {
            return;
        };
        let mut binds: Vec<Option<Local>> = vec![None; payload.len()];
        let mut loads = 0;
        let mut rest = &mut *arm;
        while let Some(i) =
            payload_load(rest, x, tag).filter(|&i| binds.get(i).is_some_and(Option::is_none))
        {
            let Expr::Let(bound, _, below) = rest else {
                unreachable!("checked above")
            };
            binds[i] = Some(*bound);
            loads += 1;
            rest = below;
        }
        let mut named = false;
        rest.for_each_node(&mut |e| mentioned(e, &mut |y| named |= y == x));
        let reuse = &mut |e: &mut Expr| match e {
            Expr::AllocVariant(l, t, fields) if *l == layout && *t == tag && !fields.is_empty() => {
                let fields = std::mem::take(fields);
                *e = Expr::ReuseVariant(x, layout, tag, fields);
                true
            }
            _ => false,
        };
        if loads == 0 || named || !rewrite_first(rest, reuse) {
            return;
        }
        let mut inner = std::mem::replace(arm, Expr::Const(Const::Unit));
        for _ in 0..loads {
            let Expr::Let(_, _, below) = inner else {
                unreachable!("counted above")
            };
            inner = *below;
        }
        let binds = binds
            .into_iter()
            .zip(payload)
            .map(|(bound, ty)| {
                bound.unwrap_or_else(|| {
                    let unused = Local(self.next);
                    self.next += 1;
                    self.fresh.push((unused, *ty));
                    unused
                })
            })
            .collect();
        *arm = Expr::Unpack(x, tag, binds, Box::new(inner));
    }
}

fn payload_load(e: &Expr, x: Local, tag: u32) -> Option<usize> {
    match e {
        Expr::Let(_, value, _) => match **value {
            Expr::Payload(from, t, i) if from == x && t == tag => Some(i),
            _ => None,
        },
        _ => None,
    }
}
