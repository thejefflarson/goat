//! A method that returns its receiver, called through a function of the object. The checker
//! gives the function's parameter a method result of its own, `mu s. {me: s -> r}`, and each
//! use makes `r` the object's type. No conversion reaches under the method's arrow, so this
//! writing types the function at `r = s`, an instance of the checker's type.

use crate::infer::Typed;
use crate::ty::{Row, Ty, TypeVar};
use std::collections::{BTreeSet, HashMap};

/// The recursive type a result variable is written as.
pub(super) struct Knot {
    pub(super) binder: TypeVar,
    pub(super) ty: Ty,
}

pub(super) type Ties = HashMap<TypeVar, Knot>;

/// Calls `found` with each receiver `mu binder. row` the checker typed a node with, in the
/// order of the nodes.
pub(super) fn each_receiver<'t>(
    typed: &'t Typed,
    found: &mut impl FnMut(&'t Ty, TypeVar, &'t Row),
) {
    let mut nodes: Vec<_> = typed.node_types.iter().collect();
    nodes.sort_by_key(|(id, _)| **id);
    for (_, t) in nodes {
        in_type(t, found);
    }
}

fn in_type<'t>(t: &'t Ty, found: &mut impl FnMut(&'t Ty, TypeVar, &'t Row)) {
    match t {
        Ty::Func(params, ret) => {
            params.iter().for_each(|p| in_type(p, found));
            in_type(ret, found);
        }
        Ty::Record(row) | Ty::Variant(row) => in_row(row, found),
        Ty::Rec(binder, body) => {
            if let Ty::Record(row) = &**body {
                found(t, *binder, row);
            }
            in_type(body, found);
        }
        _ => {}
    }
}

fn in_row<'t>(row: &'t Row, found: &mut impl FnMut(&'t Ty, TypeVar, &'t Row)) {
    match row {
        Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } => {
            in_type(field, found);
            in_row(rest, found);
        }
        Row::Empty | Row::Var(_) => {}
    }
}

#[derive(Default)]
struct Methods<'t> {
    /// The labels of the methods that return their receiver.
    returning_self: BTreeSet<&'t str>,
    /// The methods that return a variable: the label, the variable and the receiver's type.
    open: Vec<(&'t str, TypeVar, TypeVar, &'t Ty)>,
}

impl<'t> Methods<'t> {
    /// The methods of `receiver`, `mu binder. row`.
    fn of_receiver(&mut self, receiver: &'t Ty, binder: TypeVar, mut row: &'t Row) {
        while let Row::Extend {
            label, field, rest, ..
        } = row
        {
            if let Ty::Func(params, ret) = &**field
                && params.first() == Some(&Ty::Var(binder))
            {
                match &**ret {
                    Ty::Var(result) if *result == binder => {
                        self.returning_self.insert(label);
                    }
                    Ty::Var(result) => self.open.push((label, *result, binder, receiver)),
                    _ => {}
                }
            }
            row = rest;
        }
    }
}

/// Each result variable of a method, on a receiver that is a parameter, whose label some object
/// of the program returns itself from.
pub(super) fn ties(typed: &Typed) -> Ties {
    let mut methods = Methods::default();
    each_receiver(typed, &mut |receiver, binder, row| {
        methods.of_receiver(receiver, binder, row)
    });
    let mut ties = Ties::new();
    for (label, result, binder, receiver) in methods.open {
        if methods.returning_self.contains(label) {
            ties.entry(result).or_insert_with(|| Knot {
                binder,
                ty: receiver.clone(),
            });
        }
    }
    ties
}
