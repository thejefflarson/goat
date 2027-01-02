//! Types numbered by content, so that equal types have one number, a part shared by many types is
//! read once, and whether a type is the unfolding of a recursive type is a lookup.

use super::ty::{Row, Ty, TypeVar};
use crate::budget::WORTH_REMEMBERING;
use crate::stats::walked_one;
use crate::unifier::{FoldHasher, IdMap, IdSet};
use std::collections::HashMap;
use std::hash::BuildHasherDefault;
use std::sync::Arc;

type Number = u32;

/// One constructor over the numbers of its parts. Two parts are equal when their shapes are.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Shape {
    /// A type with no parts.
    Leaf(Ty),
    /// The arguments, then the result.
    Func(Box<[Number]>),
    Record(Number),
    Variant(Number),
    Rec(TypeVar, Number),
    Empty,
    Tail(TypeVar),
    Entry {
        label: Number,
        presence: Option<TypeVar>,
        field: Number,
        method: Number,
        rest: Number,
    },
}

#[derive(Default)]
pub(super) struct Shapes {
    shapes: Vec<Shape>,
    numbers: HashMap<Shape, Number, BuildHasherDefault<FoldHasher>>,
    labels: HashMap<Box<str>, Number, BuildHasherDefault<FoldHasher>>,
    /// The number of each large shared part, by address. The part is held so that no other can
    /// take its address. A small part is read again, which costs less than remembering it: a
    /// type can be millions of parts that are each mentioned once.
    shared: IdMap<*const Ty, (Number, Arc<Ty>)>,
    /// The `Rec`s given to [`Self::number`], and what each unfolds to where its binder occurs.
    recs: IdSet<Number>,
    unfoldings: IdSet<Number>,
    /// Whether a part given to [`Self::number`], other than a `Rec`, is the unfolding of a
    /// `Rec` given to it. Such a `Rec` is inside the part, which holds it wherever it holds its
    /// binder.
    pub found: bool,
    /// The constructors read so far.
    read: usize,
}

impl Shapes {
    pub fn number(&mut self, ty: &Ty) -> Number {
        let shape = match ty {
            Ty::Func(args, ret) => {
                let mut parts: Vec<Number> = args.iter().map(|arg| self.number(arg)).collect();
                parts.push(self.number_shared(ret));
                Shape::Func(parts.into())
            }
            Ty::Record(row) => Shape::Record(self.row(row)),
            Ty::Variant(row) => Shape::Variant(self.row(row)),
            Ty::Rec(binder, body) => {
                let body = self.number_shared(body);
                let rec = self.intern(Shape::Rec(*binder, body));
                if self.recs.insert(rec) {
                    let unfolded = self.replaced(body, *binder, rec, &mut IdMap::default());
                    if unfolded != body {
                        self.unfoldings.insert(unfolded);
                    }
                }
                return rec;
            }
            leaf => Shape::Leaf(leaf.clone()),
        };
        let number = self.intern(shape);
        self.found |= self.unfoldings.contains(&number);
        number
    }

    /// Whether `ty`, which is no `Rec`, is the unfolding of a `Rec` inside it.
    pub fn is_unfolding(&mut self, ty: &Ty) -> bool {
        let number = self.number(ty);
        self.unfoldings.contains(&number)
    }

    fn number_shared(&mut self, part: &Arc<Ty>) -> Number {
        if let Some((number, _)) = self.shared.get(&Arc::as_ptr(part)) {
            return *number;
        }
        let before = self.read;
        let number = self.number(part);
        if self.read - before >= WORTH_REMEMBERING {
            self.shared
                .insert(Arc::as_ptr(part), (number, Arc::clone(part)));
        }
        number
    }

    fn row(&mut self, row: &Row) -> Number {
        let shape = match row {
            Row::Empty => Shape::Empty,
            Row::Var(v) => Shape::Tail(*v),
            Row::Extend {
                label,
                field,
                method,
                rest,
                ..
            } => Shape::Entry {
                label: self.label(label),
                presence: None,
                field: self.number_shared(field),
                method: self.number_shared(method),
                rest: self.row(rest),
            },
            Row::Maybe {
                label,
                pres,
                field,
                method,
                rest,
            } => Shape::Entry {
                label: self.label(label),
                presence: Some(*pres),
                field: self.number_shared(field),
                method: self.number_shared(method),
                rest: self.row(rest),
            },
        };
        self.intern(shape)
    }

    fn label(&mut self, label: &str) -> Number {
        if let Some(number) = self.labels.get(label) {
            return *number;
        }
        let number = self.labels.len() as Number;
        self.labels.insert(label.into(), number);
        number
    }

    fn intern(&mut self, shape: Shape) -> Number {
        walked_one();
        self.read += 1;
        if let Some(number) = self.numbers.get(&shape) {
            return *number;
        }
        let number = self.shapes.len() as Number;
        self.shapes.push(shape.clone());
        self.numbers.insert(shape, number);
        number
    }

    /// The number of `of` with `with` for each free `Var(var)`, as [`Ty::substitute`].
    fn replaced(
        &mut self,
        of: Number,
        var: TypeVar,
        with: Number,
        done: &mut IdMap<Number, Number>,
    ) -> Number {
        if let Some(number) = done.get(&of) {
            return *number;
        }
        let mut part = |shapes: &mut Self, of| shapes.replaced(of, var, with, done);
        let shape = match self.shapes[of as usize].clone() {
            Shape::Leaf(Ty::Var(v)) if v == var => return with,
            leaf @ (Shape::Leaf(_) | Shape::Empty | Shape::Tail(_)) => leaf,
            Shape::Rec(binder, _) if binder == var => return of,
            Shape::Func(parts) => Shape::Func(parts.iter().map(|&p| part(self, p)).collect()),
            Shape::Record(row) => Shape::Record(part(self, row)),
            Shape::Variant(row) => Shape::Variant(part(self, row)),
            Shape::Rec(binder, body) => Shape::Rec(binder, part(self, body)),
            Shape::Entry {
                label,
                presence,
                field,
                method,
                rest,
            } => Shape::Entry {
                label,
                presence,
                field: part(self, field),
                method: part(self, method),
                rest: part(self, rest),
            },
        };
        let number = self.intern(shape);
        done.insert(of, number);
        number
    }
}
