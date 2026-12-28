//! A record that dies once its fields are loaded hands them over, and lends its
//! cell to the record of the same layout built afterwards. The hoisting pass has
//! already moved the loads of a pointer-holding record up to its binding; here
//! they become a `TakeFields`, which moves the fields out of a cell held once
//! and leaves it as a reuse token, and the allocation becomes a `RefillRecord`
//! on that token. A shared cell has the taken fields retained and the token is
//! empty, so the allocation is fresh.
//!
//! The new record must be built on the straight line below the loads: a
//! branch that skipped it would leave the token unconsumed. With no such
//! record the token is freed at once, so a cell held once costs no retain of
//! a taken pointer, no release of it when the cell dies, and an acquire load in
//! place of the cell's own release. A shared cell costs what the loads and the
//! drop did.

use std::collections::BTreeMap;

use crate::hoist::{mentioned, record_fields};
use crate::mir::*;
use crate::rc::max_local;

pub(crate) fn refill_dead_records(program: &mut Program) {
    let layouts = &program.layouts;
    for func in &mut program.funcs {
        let next = max_local(func) + 1;
        let mut body = std::mem::replace(&mut func.body, Expr::Const(Const::Unit));
        let mut mentions = BTreeMap::new();
        body.for_each_node(&mut |e| mentioned(e, &mut |y| *mentions.entry(y).or_default() += 1));
        let mut cx = Cx {
            mentions,
            next,
            units: Vec::new(),
            func,
            layouts,
        };
        for &(x, _) in &func.params {
            cx.hand_over(x, &mut body);
        }
        body.for_each_node_mut(&mut |e| match e {
            Expr::Let(x, _, rest) => cx.hand_over(*x, rest),
            Expr::TakeFields(_, taken, rest) => {
                for &(_, x) in taken.iter() {
                    cx.hand_over(x, rest);
                }
            }
            _ => {}
        });
        let units = cx.units;
        func.body = body;
        func.locals
            .extend(units.into_iter().map(|x| (x, MTy::Unit)));
    }
}

struct Cx<'a> {
    /// How often the whole function names each local, as it stood before this pass.
    mentions: BTreeMap<Local, usize>,
    func: &'a Func,
    layouts: &'a [Layout],
    next: u32,
    units: Vec<Local>,
}

impl Cx<'_> {
    /// Whether `body` names `x` exactly `loads` times, which its leading loads of `x` do.
    /// The function's own count settles that without walking `body`, when it is no higher.
    fn named_only_by(&self, body: &Expr, x: Local, loads: usize) -> bool {
        if self.mentions.get(&x).copied().unwrap_or(0) == loads {
            return true;
        }
        let mut found = 0;
        body.for_each_node(&mut |e| mentioned(e, &mut |y| found += usize::from(y == x)));
        found == loads
    }

    /// Takes the fields of `x`, bound just above `body`, when `body` names `x`
    /// only to load them in its leading loads, and either a record of its
    /// layout is built further down or one of those fields is a pointer.
    fn hand_over(&mut self, x: Local, body: &mut Expr) {
        let ty = self.func.local_ty(x);
        let Some(MTy::Ptr(HeapKind::Record(layout))) = ty else {
            return;
        };
        let Some(fields) = record_fields(self.layouts, ty) else {
            return;
        };
        if !fields.iter().any(|t| t.is_ptr()) {
            return;
        }
        let taken = leading_loads(body, x);
        if !self.named_only_by(body, x, taken.len()) {
            return;
        }
        let refill = &mut |e: &mut Expr| match e {
            Expr::AllocRecord(l, fields) if *l == layout => {
                let fields = std::mem::take(fields);
                *e = Expr::RefillRecord(x, layout, fields);
                true
            }
            _ => false,
        };
        let refilled = rewrite_first(below_loads(body), refill);
        if !refilled && !taken.iter().any(|&(i, _)| fields[i].is_ptr()) {
            return;
        }
        remove_loads(body, x);
        if !refilled {
            let unit = Local(self.next);
            self.next += 1;
            self.units.push(unit);
            free_first(x, unit, below_loads(body));
        }
        let inner = std::mem::replace(body, Expr::Const(Const::Unit));
        *body = Expr::TakeFields(x, taken, Box::new(inner));
    }
}

/// Puts a `Free` of the reuse token ahead of `e`, bound to `unit`.
pub(crate) fn free_first(token: Local, unit: Local, e: &mut Expr) {
    let rest = std::mem::replace(e, Expr::Const(Const::Unit));
    *e = Expr::Let(unit, Box::new(Expr::Free(token)), Box::new(rest));
}

/// Whether `e` is a link of a chain of loads: a `Let` of a field, or a record
/// already taken apart.
fn is_load_link(e: &Expr) -> bool {
    match e {
        Expr::Let(_, value, _) => matches!(**value, Expr::Field(..)),
        Expr::TakeFields(..) => true,
        _ => false,
    }
}

/// The fields of `x` that the chain of loads at the head of `e` reads, each
/// with the local it is loaded into. A second load of one field is not among
/// them.
fn leading_loads(mut e: &Expr, x: Local) -> Vec<(usize, Local)> {
    let mut taken: Vec<(usize, Local)> = Vec::new();
    while is_load_link(e) {
        if let Expr::Let(bound, value, _) = e
            && let Expr::Field(from, i) = **value
            && from == x
            && taken.iter().all(|&(j, _)| j != i)
        {
            taken.push((i, *bound));
        }
        let (Expr::Let(_, _, below) | Expr::TakeFields(_, _, below)) = e else {
            unreachable!("a load link")
        };
        e = below;
    }
    taken
}

fn next_link(e: &mut Expr) -> &mut Expr {
    let (Expr::Let(_, _, below) | Expr::TakeFields(_, _, below)) = e else {
        unreachable!("a load link")
    };
    below
}

/// The expression under the chain of loads at the head of `e`.
fn below_loads(mut e: &mut Expr) -> &mut Expr {
    while is_load_link(e) {
        e = next_link(e);
    }
    e
}

/// Removes the loads of `x` from the chain of loads at the head of `e`.
fn remove_loads(mut e: &mut Expr, x: Local) {
    while is_load_link(e) {
        if matches!(e, Expr::Let(_, value, _) if matches!(**value, Expr::Field(from, _) if from == x))
        {
            let below = std::mem::replace(next_link(e), Expr::Const(Const::Unit));
            *e = below;
        } else {
            e = next_link(e);
        }
    }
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
            Expr::TakeFields(_, _, body) => e = body,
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
