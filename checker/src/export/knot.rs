//! A method's receiver is the record that holds it, so their type recurs. `V_Obj` wants each
//! method's parameter to be the receiver's record itself (`meths_shared`), so the `mu` goes
//! around each method's arrow and the record stays a record.

use goat_cert::syntax::{self as cx, Atom, Label, open_typ};

type CTyp = cx::Typ;
type CRow = cx::Row;

/// Each further shape of method multiplies the size of the types; past this the record keeps
/// its `mu` and does not certify.
const MAX_SHAPES: usize = 3;

/// The record `mu X. {body}` stands for, where `X` is the parameter of every field in
/// `methods` and no other field mentions it. `None` for any other shape.
pub(super) fn method_record(body: &CRow, methods: &[Label]) -> Option<CTyp> {
    let mut shapes: Vec<CTyp> = Vec::new();
    let mut classes: Vec<(Label, usize)> = Vec::new();
    let mut at = body;
    loop {
        let (label, field, rest) = match at {
            CRow::Ext(l, t, rest) => (*l, t, rest),
            CRow::Empty | CRow::Var(_) => break,
            CRow::Maybe(..) => return None,
        };
        if methods.contains(&label) {
            let CTyp::Arrow(param, _) = &**field else {
                return None;
            };
            if **param != CTyp::Bvar(0) {
                return None;
            }
            let class = shapes.iter().position(|s| *s == **field);
            classes.push((label, class.unwrap_or(shapes.len())));
            if class.is_none() {
                shapes.push((**field).clone());
            }
        } else if !cx::lct(0, field) {
            return None;
        }
        at = rest;
    }
    if shapes.is_empty() || shapes.len() > MAX_SHAPES {
        return None;
    }
    let knot = Knot {
        body,
        shapes,
        classes,
    };
    let solved = knot.solve(&[])?;
    Some(knot.receiver(&solved))
}

struct Knot<'a> {
    body: &'a CRow,
    /// The distinct method types, each a function of `Bvar(0)`, the receiver.
    shapes: Vec<CTyp>,
    /// Which shape each method has.
    classes: Vec<(Label, usize)>,
}

impl Knot<'_> {
    /// Bekić's solution for the shapes after the `known` ones, so that each solution unrolls
    /// to its shape at the receiver exactly, not only up to equivalence.
    fn solve(&self, known: &[CTyp]) -> Option<Vec<CTyp>> {
        let at = known.len();
        let Some(shape) = self.shapes.get(at) else {
            return Some(Vec::new());
        };
        // Past every variable of the checker's and of the exporter's.
        let hole = Atom::MAX - at as Atom;
        let mut all = known.to_vec();
        all.push(CTyp::Var(hole));
        let rest = self.solve(&all)?;
        all.extend(rest.iter().cloned());
        let unrolled = open_typ(0, &self.receiver(&all), shape)?;
        let own = CTyp::mu(close(hole, 0, &unrolled));
        let mut solved = vec![own.clone()];
        solved.extend(rest.iter().map(|t| fill(hole, &own, t)));
        Some(solved)
    }

    fn receiver(&self, solutions: &[CTyp]) -> CTyp {
        CTyp::record(map_fields(self.body, &|label, field| match self
            .classes
            .iter()
            .find(|(l, _)| *l == label)
        {
            Some((_, class)) => solutions[*class].clone(),
            None => field.clone(),
        }))
    }
}

/// `row` with each method that reads as a function of the record it unrolls to, written as the
/// `mu` that record holds for it: the one spelling of a receiver unrolled once.
pub(super) fn fold_methods(row: CRow) -> CRow {
    map_fields(&row, &|label, field| {
        let CTyp::Arrow(param, _) = field else {
            return field.clone();
        };
        let CTyp::Record(receiver) = &**param else {
            return field.clone();
        };
        match field_of(receiver, label) {
            Some(mu @ CTyp::Mu(body)) if open_typ(0, mu, body).as_ref() == Some(field) => {
                mu.clone()
            }
            _ => field.clone(),
        }
    })
}

/// The entries of a method's receiver past the labels of its literal, `fields`: the row that
/// lets a method run on a record with more fields than the literal wrote.
pub(super) fn receiver_tail<V>(method: &CTyp, fields: &[(usize, V)]) -> Option<CRow> {
    let unrolled = match method {
        CTyp::Mu(body) => open_typ(0, method, body)?,
        other => other.clone(),
    };
    let CTyp::Arrow(param, _) = &unrolled else {
        return None;
    };
    let CTyp::Record(row) = &**param else {
        return None;
    };
    Some(without(row, &|label| {
        fields.iter().any(|(l, _)| *l as Label == label)
    }))
}

fn without(row: &CRow, written: &impl Fn(Label) -> bool) -> CRow {
    match row {
        CRow::Ext(l, _, rest) | CRow::Maybe(l, _, _, rest) if written(*l) => without(rest, written),
        CRow::Ext(l, t, rest) => CRow::ext(*l, (**t).clone(), without(rest, written)),
        CRow::Maybe(l, p, t, rest) => {
            CRow::maybe(*l, (**p).clone(), (**t).clone(), without(rest, written))
        }
        CRow::Empty | CRow::Var(_) => row.clone(),
    }
}

pub(super) fn field_of(row: &CRow, label: Label) -> Option<&CTyp> {
    match row {
        CRow::Ext(l, t, _) if *l == label => Some(t),
        CRow::Ext(_, _, rest) | CRow::Maybe(_, _, _, rest) => field_of(rest, label),
        CRow::Empty | CRow::Var(_) => None,
    }
}

fn map_fields(row: &CRow, field: &impl Fn(Label, &CTyp) -> CTyp) -> CRow {
    match row {
        CRow::Ext(l, t, rest) => CRow::ext(*l, field(*l, t), map_fields(rest, field)),
        CRow::Maybe(l, p, t, rest) => {
            CRow::maybe(*l, (**p).clone(), (**t).clone(), map_fields(rest, field))
        }
        CRow::Empty | CRow::Var(_) => row.clone(),
    }
}

/// `t` with the variable `hole` bound by the `mu` that is `depth` binders out.
fn close(hole: Atom, depth: u32, t: &CTyp) -> CTyp {
    rewrite(t, depth, &|a, depth| {
        (a == hole).then_some(CTyp::Bvar(depth))
    })
}

/// `t` with the closed type `u` for the variable `hole`.
fn fill(hole: Atom, u: &CTyp, t: &CTyp) -> CTyp {
    rewrite(t, 0, &|a, _| (a == hole).then(|| u.clone()))
}

fn rewrite(t: &CTyp, depth: u32, var: &impl Fn(Atom, u32) -> Option<CTyp>) -> CTyp {
    match t {
        CTyp::Var(a) => var(*a, depth).unwrap_or_else(|| t.clone()),
        CTyp::Arrow(a, b) => CTyp::arrow(rewrite(a, depth, var), rewrite(b, depth, var)),
        CTyp::Record(r) => CTyp::record(rewrite_row(r, depth, var)),
        CTyp::Mu(b) => CTyp::mu(rewrite(b, depth + 1, var)),
        CTyp::Grp(w, a) => CTyp::grp(w, rewrite(a, depth, var)),
        CTyp::Int | CTyp::Float | CTyp::Bool | CTyp::Unit | CTyp::String | CTyp::Bvar(_) => {
            t.clone()
        }
    }
}

fn rewrite_row(r: &CRow, depth: u32, var: &impl Fn(Atom, u32) -> Option<CTyp>) -> CRow {
    match r {
        CRow::Ext(l, t, rest) => {
            CRow::ext(*l, rewrite(t, depth, var), rewrite_row(rest, depth, var))
        }
        CRow::Maybe(l, p, t, rest) => CRow::maybe(
            *l,
            rewrite(p, depth, var),
            rewrite(t, depth, var),
            rewrite_row(rest, depth, var),
        ),
        CRow::Empty | CRow::Var(_) => r.clone(),
    }
}
