//! Substitution for the type and row variables of a scheme.

use goat_cert::syntax::{self as cx, Atom};
use std::collections::BTreeMap;

type CTyp = cx::Typ;
type CRow = cx::Row;

pub(super) type TypeMap = BTreeMap<Atom, CTyp>;
pub(super) type RowMap = BTreeMap<Atom, CRow>;

pub(super) fn ap_typ(cs: &TypeMap, cr: &RowMap, t: &CTyp) -> CTyp {
    if cs.is_empty() && cr.is_empty() {
        return t.clone();
    }
    match t {
        CTyp::Var(a) => cs.get(a).cloned().unwrap_or_else(|| t.clone()),
        CTyp::Arrow(a, b) => CTyp::arrow(ap_typ(cs, cr, a), ap_typ(cs, cr, b)),
        CTyp::Record(r) => CTyp::record(ap_row(cs, cr, r)),
        CTyp::Mu(b) => CTyp::mu(ap_typ(cs, cr, b)),
        CTyp::Grp(w, a) => CTyp::grp(w, ap_typ(cs, cr, a)),
        _ => t.clone(),
    }
}

pub(super) fn ap_row(cs: &TypeMap, cr: &RowMap, r: &CRow) -> CRow {
    match r {
        CRow::Empty => CRow::Empty,
        CRow::Var(v) => cr.get(v).cloned().unwrap_or_else(|| r.clone()),
        CRow::Ext(l, t, rest) => CRow::ext(*l, ap_typ(cs, cr, t), ap_row(cs, cr, rest)),
        CRow::Maybe(l, p, t, rest) => CRow::maybe(
            *l,
            ap_typ(cs, cr, p),
            ap_typ(cs, cr, t),
            ap_row(cs, cr, rest),
        ),
    }
}
