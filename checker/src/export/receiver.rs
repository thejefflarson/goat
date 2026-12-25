//! The receiver of an object literal's methods, read back off a method's type.

use super::subst::shared;
use goat_cert::syntax::{self as cx, Label};

type CTyp = cx::Typ;
type CRow = cx::Row;

/// `t`, unrolled once when it is recursive.
pub(super) fn unrolled(t: &CTyp) -> Option<CTyp> {
    Some(match t {
        CTyp::Mu(body) => open(0, t, body).unwrap_or_else(|| (**body).clone()),
        other => other.clone(),
    })
}

/// `open_typ`, sharing every part of `t` the opening leaves as it was: `None` when that is all
/// of them.
fn open(k: u32, u: &CTyp, t: &CTyp) -> Option<CTyp> {
    match t {
        CTyp::Bvar(n) if *n == k => Some(u.clone()),
        CTyp::Bvar(n) if *n > k => Some(CTyp::Bvar(*n - 1)),
        CTyp::Arrow(a, b) => {
            let (x, y) = (open(k, u, a), open(k, u, b));
            (x.is_some() || y.is_some()).then(|| CTyp::Arrow(shared(x, a), shared(y, b)))
        }
        CTyp::Record(r) => open_in_row(k, u, r).map(CTyp::record),
        CTyp::Mu(b) => open(k + 1, u, b).map(CTyp::mu),
        CTyp::Grp(w, a) => open(k, u, a).map(|a| CTyp::grp(w, a)),
        _ => None,
    }
}

fn open_in_row(k: u32, u: &CTyp, r: &CRow) -> Option<CRow> {
    match r {
        CRow::Empty | CRow::Var(_) => None,
        CRow::Ext(l, t, rest) => {
            let (x, y) = (open(k, u, t), open_in_row(k, u, rest));
            (x.is_some() || y.is_some()).then(|| CRow::Ext(*l, shared(x, t), shared(y, rest)))
        }
        CRow::Maybe(l, p, t, rest) => {
            let q = open(k, u, p);
            let (x, y) = (open(k, u, t), open_in_row(k, u, rest));
            (q.is_some() || x.is_some() || y.is_some())
                .then(|| CRow::Maybe(*l, shared(q, p), shared(x, t), shared(y, rest)))
        }
    }
}

/// The entries of a method's receiver past the labels of its literal, `fields`: the row that
/// lets a method run on a record with more fields than the literal wrote.
pub(super) fn receiver_tail<V>(method: &CTyp, fields: &[(usize, V)]) -> Option<CRow> {
    let CTyp::Arrow(param, _) = unrolled(method)? else {
        return None;
    };
    let CTyp::Record(row) = unrolled(&param)? else {
        return None;
    };
    Some(without(&row, &|label| {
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

#[cfg(test)]
mod tests {
    use super::*;
    use goat_cert::syntax::open_typ;
    use std::sync::Arc;

    fn parts(t: &CTyp) -> (&Arc<CTyp>, &Arc<CTyp>) {
        match t {
            CTyp::Arrow(a, b) => (a, b),
            _ => panic!("a function type"),
        }
    }

    #[test]
    fn unrolling_writes_what_the_verifier_writes_and_shares_what_it_leaves() {
        let row = CRow::maybe(
            2,
            CTyp::Bvar(0),
            CTyp::mu(CTyp::arrow(CTyp::Bvar(1), CTyp::Bvar(0))),
            CRow::ext(3, CTyp::Int, CRow::Var(4)),
        );
        let body = CTyp::arrow(
            CTyp::record(CRow::ext(1, CTyp::Int, CRow::Empty)),
            CTyp::record(row),
        );
        let got = unrolled(&CTyp::mu(body.clone())).expect("a recursive type");
        assert!(Some(got.clone()) == open_typ(0, &CTyp::mu(body.clone()), &body));
        assert!(Arc::ptr_eq(parts(&got).0, parts(&body).0));
    }
}
