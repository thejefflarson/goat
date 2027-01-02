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
//!
//! The loads of an arm may have a payload record taken apart between them (`refill.rs`), which
//! `Unpack` goes ahead of.
//!
//! When no such allocation exists, the arm still unpacks and frees the token at
//! once. A cell held once then hands its fields over and is freed without the
//! retain of each pointer field and the matching release the cell's death would
//! have made. A shared cell costs what the loads and the drop did, plus a retain
//! and a release for any pointer field the arm never loads.

use std::collections::BTreeMap;

use crate::hoist::mentioned;
use crate::mir::*;
use crate::rc::max_local;
use crate::refill::{free_first, rewrite_first};

pub(crate) fn unpack_dead_variants(func: &mut Func, layouts: &[Layout]) {
    let next = max_local(func) + 1;
    let mut body = std::mem::replace(&mut func.body, Expr::Const(Const::Unit));
    let mut cx = Cx {
        func,
        layouts,
        next,
        fresh: Vec::new(),
    };
    cx.tails(&mut body);
    let fresh = cx.fresh;
    func.body = body;
    func.locals.extend(fresh);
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
                Expr::Let(_, _, body) | Expr::Unpack(.., body) | Expr::TakeFields(.., body) => {
                    e = body
                }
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
        if self.func.borrowed.contains(&x) {
            return;
        }
        let Some(payload) = tags.get(&tag).filter(|p| !p.is_empty()) else {
            return;
        };
        let mut binds: Vec<Option<Local>> = vec![None; payload.len()];
        let mut loads = 0;
        let mut rest = &mut *arm;
        loop {
            if let Some(i) =
                payload_load(rest, x, tag).filter(|&i| binds.get(i).is_some_and(Option::is_none))
            {
                let Expr::Let(bound, ..) = rest else {
                    unreachable!("checked above")
                };
                binds[i] = Some(*bound);
                loads += 1;
            } else if !hands_over_another(rest, x) {
                break;
            }
            rest = below(rest);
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
        if loads == 0 || named {
            return;
        }
        let reused = rewrite_first(rest, reuse);
        remove_loads(arm, loads, x, tag);
        let mut inner = std::mem::replace(arm, Expr::Const(Const::Unit));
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
        if !reused {
            free_first(x, Local(self.next), &mut inner);
            self.fresh.push((Local(self.next), MTy::Unit));
            self.next += 1;
        }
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

/// Whether `e` takes apart, or frees, a record other than `x` among the loads of `x`, as the
/// refill pass leaves a payload that is a record.
fn hands_over_another(e: &Expr, x: Local) -> bool {
    match e {
        Expr::TakeFields(y, ..) => *y != x,
        Expr::Let(_, value, _) => matches!(**value, Expr::Free(y) if y != x),
        _ => false,
    }
}

fn below(e: &mut Expr) -> &mut Expr {
    let (Expr::Let(_, _, body) | Expr::TakeFields(_, _, body)) = e else {
        unreachable!("a link of the loads")
    };
    body
}

/// Removes the first `loads` payload loads of `x` from the chain at the head of `e`.
fn remove_loads(mut e: &mut Expr, mut loads: usize, x: Local, tag: u32) {
    while loads > 0 {
        if payload_load(e, x, tag).is_some() {
            let rest = std::mem::replace(below(e), Expr::Const(Const::Unit));
            *e = rest;
            loads -= 1;
        } else {
            e = below(e);
        }
    }
}
