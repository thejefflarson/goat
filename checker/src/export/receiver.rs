//! The receiver of an object literal's methods, read back off a method's type.

use goat_cert::syntax::{self as cx, Label, open_typ};

type CTyp = cx::Typ;
type CRow = cx::Row;

/// `t`, unrolled once when it is recursive.
pub(super) fn unrolled(t: &CTyp) -> Option<CTyp> {
    match t {
        CTyp::Mu(body) => open_typ(0, t, body),
        other => Some(other.clone()),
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
