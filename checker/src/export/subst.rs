//! Substitution for the type and row variables of a scheme.

use goat_cert::syntax::{self as cx, Atom};
use std::collections::BTreeMap;
use std::sync::Arc;

type CTyp = cx::Typ;
type CRow = cx::Row;

pub(super) type TypeMap = BTreeMap<Atom, CTyp>;
pub(super) type RowMap = BTreeMap<Atom, CRow>;

/// `t` with each variable of `cs` and `cr` replaced. A part that mentions none is shared with
/// `t`, not copied: types run to tens of thousands of parts.
pub(super) fn ap_typ(cs: &TypeMap, cr: &RowMap, t: &CTyp) -> CTyp {
    if cs.is_empty() && cr.is_empty() {
        return t.clone();
    }
    replace_vars(cs, cr, t).unwrap_or_else(|| t.clone())
}

pub(super) fn ap_row(cs: &TypeMap, cr: &RowMap, r: &CRow) -> CRow {
    replace_row_vars(cs, cr, r).unwrap_or_else(|| r.clone())
}

/// `None` when `t` mentions no variable of `cs` or `cr`.
fn replace_vars(cs: &TypeMap, cr: &RowMap, t: &CTyp) -> Option<CTyp> {
    match t {
        CTyp::Var(a) => cs.get(a).cloned(),
        CTyp::Arrow(a, b) => {
            let (x, y) = (replace_vars(cs, cr, a), replace_vars(cs, cr, b));
            (x.is_some() || y.is_some()).then(|| CTyp::Arrow(shared(x, a), shared(y, b)))
        }
        CTyp::Record(r) => replace_row_vars(cs, cr, r).map(CTyp::record),
        CTyp::Mu(b) => replace_vars(cs, cr, b).map(CTyp::mu),
        CTyp::Grp(w, a) => replace_vars(cs, cr, a).map(|a| CTyp::grp(w, a)),
        _ => None,
    }
}

fn replace_row_vars(cs: &TypeMap, cr: &RowMap, r: &CRow) -> Option<CRow> {
    match r {
        CRow::Empty => None,
        CRow::Var(v) => cr.get(v).cloned(),
        CRow::Ext(l, t, rest) => {
            let (x, y) = (replace_vars(cs, cr, t), replace_row_vars(cs, cr, rest));
            (x.is_some() || y.is_some()).then(|| CRow::Ext(*l, shared(x, t), shared(y, rest)))
        }
        CRow::Maybe(l, p, t, rest) => {
            let q = replace_vars(cs, cr, p);
            let (x, y) = (replace_vars(cs, cr, t), replace_row_vars(cs, cr, rest));
            (q.is_some() || x.is_some() || y.is_some())
                .then(|| CRow::Maybe(*l, shared(q, p), shared(x, t), shared(y, rest)))
        }
    }
}

/// The part `old`, or what it was changed to.
pub(super) fn shared<T>(changed: Option<T>, old: &Arc<T>) -> Arc<T> {
    changed.map_or_else(|| Arc::clone(old), Arc::new)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parts(t: &CTyp) -> (&Arc<CTyp>, &Arc<CTyp>) {
        match t {
            CTyp::Arrow(a, b) => (a, b),
            _ => panic!("a function type"),
        }
    }

    #[test]
    fn a_part_that_mentions_no_replaced_variable_is_shared_not_copied() {
        let kept = CTyp::record(CRow::ext(1, CTyp::Int, CRow::Empty));
        let t = CTyp::arrow(kept, CTyp::Var(7));
        let got = ap_typ(&TypeMap::from([(7, CTyp::Bool)]), &RowMap::new(), &t);
        assert!(got == CTyp::arrow((**parts(&t).0).clone(), CTyp::Bool));
        assert!(Arc::ptr_eq(parts(&got).0, parts(&t).0));
    }
}
