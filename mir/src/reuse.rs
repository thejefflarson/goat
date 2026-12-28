//! A record built where a scalar record of the same layout has just died is
//! written into that record's cell. `v = a * b` followed by `{x: v.x, y: v.y}`
//! builds a second `{x, y}` while `v` is still held; `ReuseRecord` overwrites
//! `v` when nothing else holds it and allocates otherwise, so the choice is
//! free of risk and costs a count check.
//!
//! Only a record that is read through `Field` and nowhere else qualifies, so
//! no by-value use moves it earlier, and only one whose fields are all scalars,
//! because the hoisting pass hands a pointer-holding record's fields over by
//! releasing it early and a reuse would hold it back.

use std::collections::{BTreeMap, BTreeSet};

use crate::hoist::{mentioned, record_fields};
use crate::mir::*;

type Set = BTreeSet<Local>;

pub(crate) fn reuse_dead_records(program: &mut Program) {
    let layouts = &program.layouts;
    for func in &mut program.funcs {
        let candidates = candidates(func, layouts);
        if candidates.is_empty() {
            continue;
        }
        let mut body = std::mem::replace(&mut func.body, Expr::Const(Const::Unit));
        let mut cx = Cx {
            candidates,
            claimed: Set::new(),
        };
        cx.visit(&mut body, &Set::new(), &mut Vec::new());
        func.body = body;
    }
}

/// The scalar records `func` binds that are only ever read through `Field`.
fn candidates(func: &Func, layouts: &[Layout]) -> BTreeMap<Local, LayoutId> {
    let scalar_record = |x: Local| match func.local_ty(x)? {
        MTy::Ptr(HeapKind::Record(l))
            if record_fields(layouts, func.local_ty(x))?
                .iter()
                .all(|t| !t.is_ptr()) =>
        {
            Some(l)
        }
        _ => None,
    };
    let mut found: BTreeMap<Local, LayoutId> = func
        .params
        .iter()
        .map(|p| p.0)
        .chain(func.locals.keys().copied())
        .filter_map(|x| scalar_record(x).map(|l| (x, l)))
        .collect();
    func.body.for_each_node(&mut |e| {
        if !matches!(e, Expr::Field(..)) {
            mentioned(e, &mut |x| {
                found.remove(&x);
            });
        }
    });
    found
}

struct Cx {
    candidates: BTreeMap<Local, LayoutId>,
    claimed: Set,
}

impl Cx {
    /// Rewrites the record allocations in `e`, where `after` holds the locals
    /// used once `e` has finished and `scope` the candidates bound at this point.
    fn visit(&mut self, e: &mut Expr, after: &Set, scope: &mut Vec<Local>) {
        match e {
            Expr::Let(..) => self.chain(e, after, scope),
            Expr::If(_, then, otherwise) => {
                self.visit(then, after, scope);
                self.visit(otherwise, after, scope);
            }
            Expr::Switch(_, arms, default) => {
                for (_, arm) in arms {
                    self.visit(arm, after, scope);
                }
                self.visit(default, after, scope);
            }
            Expr::Unpack(.., body) => self.visit(body, after, scope),
            Expr::AllocVariant(_, _, fields) => self.fields(fields, after, scope),
            Expr::AllocRecord(layout, fields) => {
                self.fields(fields, after, scope);
                let layout = *layout;
                let dead = scope.iter().rev().copied().find(|x| {
                    self.candidates[x] == layout && !after.contains(x) && !self.claimed.contains(x)
                });
                if let Some(x) = dead {
                    self.claimed.insert(x);
                    let fields = std::mem::take(fields);
                    *e = Expr::ReuseRecord(x, layout, fields);
                }
            }
            _ => {}
        }
    }

    /// A run of `Let`s, in one pass: the locals used after each value are those used
    /// after the run, and those the values further down and the tail still count.
    fn chain(&mut self, mut e: &mut Expr, after: &Set, scope: &mut Vec<Local>) {
        let mut uses_left: BTreeMap<Local, usize> = BTreeMap::new();
        let mut rest = &*e;
        while let Expr::Let(_, _, body) = rest {
            if let Expr::Let(_, value, _) = body.as_ref() {
                for x in self.uses(value) {
                    *uses_left.entry(x).or_default() += 1;
                }
            } else {
                for x in self.uses(body) {
                    *uses_left.entry(x).or_default() += 1;
                }
            }
            rest = body;
        }
        let mut live = after.clone();
        live.extend(uses_left.keys().copied());
        let depth = scope.len();
        let mut first = true;
        while let Expr::Let(x, value, body) = e {
            if !first {
                for used in self.uses(value) {
                    let left = uses_left.entry(used).or_default();
                    *left -= 1;
                    if *left == 0 && !after.contains(&used) {
                        live.remove(&used);
                    }
                }
            }
            first = false;
            self.visit(value, &live, scope);
            if self.candidates.contains_key(x) {
                scope.push(*x);
            }
            e = body;
        }
        self.visit(e, after, scope);
        scope.truncate(depth);
    }

    /// The candidates `e` mentions.
    fn uses(&self, e: &Expr) -> Set {
        let mut set = Set::new();
        e.for_each_node(&mut |e| {
            mentioned(e, &mut |x| {
                if self.candidates.contains_key(&x) {
                    set.insert(x);
                }
            });
        });
        set
    }

    fn fields(&mut self, fields: &mut [Expr], after: &Set, scope: &mut Vec<Local>) {
        let mut later = after.clone();
        for field in fields.iter_mut().rev() {
            self.visit(field, &later, scope);
            later.extend(self.uses(field));
        }
    }
}
