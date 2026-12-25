//! Substitution for the type and row variables of a scheme.

use goat_cert::MixMap;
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
    Replacing::new(cs, cr).typ(t).unwrap_or_else(|| t.clone())
}

pub(super) fn ap_row(cs: &TypeMap, cr: &RowMap, r: &CRow) -> CRow {
    Replacing::new(cs, cr).row(r).unwrap_or_else(|| r.clone())
}

/// One substitution under way. A shared part is rewritten once and stays shared, so the cost
/// follows the memory a type takes and not its size written out.
struct Replacing<'m> {
    cs: &'m TypeMap,
    cr: &'m RowMap,
    types: MixMap<*const CTyp, Option<Arc<CTyp>>>,
    rows: MixMap<*const CRow, Option<Arc<CRow>>>,
}

impl<'m> Replacing<'m> {
    fn new(cs: &'m TypeMap, cr: &'m RowMap) -> Self {
        Replacing {
            cs,
            cr,
            types: MixMap::default(),
            rows: MixMap::default(),
        }
    }

    fn shared_typ(&mut self, t: &Arc<CTyp>) -> Option<Arc<CTyp>> {
        if Arc::strong_count(t) == 1 {
            return self.typ(t).map(Arc::new);
        }
        if let Some(replaced) = self.types.get(&Arc::as_ptr(t)) {
            return replaced.clone();
        }
        let replaced = self.typ(t).map(Arc::new);
        self.types.insert(Arc::as_ptr(t), replaced.clone());
        replaced
    }

    fn shared_row(&mut self, r: &Arc<CRow>) -> Option<Arc<CRow>> {
        if Arc::strong_count(r) == 1 {
            return self.row(r).map(Arc::new);
        }
        if let Some(replaced) = self.rows.get(&Arc::as_ptr(r)) {
            return replaced.clone();
        }
        let replaced = self.row(r).map(Arc::new);
        self.rows.insert(Arc::as_ptr(r), replaced.clone());
        replaced
    }

    /// `None` when `t` mentions no variable of `cs` or `cr`.
    fn typ(&mut self, t: &CTyp) -> Option<CTyp> {
        match t {
            CTyp::Var(a) => self.cs.get(a).cloned(),
            CTyp::Arrow(a, b) => {
                let (x, y) = (self.shared_typ(a), self.shared_typ(b));
                (x.is_some() || y.is_some()).then(|| CTyp::Arrow(kept(x, a), kept(y, b)))
            }
            CTyp::Record(r) => self.shared_row(r).map(CTyp::Record),
            CTyp::Mu(b) => self.shared_typ(b).map(CTyp::Mu),
            CTyp::Grp(w, a) => self.shared_typ(a).map(|a| CTyp::Grp(Arc::clone(w), a)),
            _ => None,
        }
    }

    fn row(&mut self, r: &CRow) -> Option<CRow> {
        match r {
            CRow::Empty => None,
            CRow::Var(v) => self.cr.get(v).cloned(),
            CRow::Ext(l, t, rest) => {
                let (x, y) = (self.shared_typ(t), self.shared_row(rest));
                (x.is_some() || y.is_some()).then(|| CRow::Ext(*l, kept(x, t), kept(y, rest)))
            }
            CRow::Maybe(l, p, t, rest) => {
                let q = self.shared_typ(p);
                let (x, y) = (self.shared_typ(t), self.shared_row(rest));
                (q.is_some() || x.is_some() || y.is_some())
                    .then(|| CRow::Maybe(*l, kept(q, p), kept(x, t), kept(y, rest)))
            }
        }
    }
}

/// The part `old`, or what it was rewritten to.
pub(super) fn kept<T>(rewritten: Option<Arc<T>>, old: &Arc<T>) -> Arc<T> {
    rewritten.unwrap_or_else(|| Arc::clone(old))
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

    /// `T_n = T_{n-1} -> T_{n-1}`: written out it doubles with each step, so rewriting each copy
    /// would not finish.
    #[test]
    fn a_shared_part_is_rewritten_once_and_stays_shared() {
        let t = (0..60).fold(CTyp::Var(7), |part, _| {
            let part = Arc::new(part);
            CTyp::Arrow(Arc::clone(&part), part)
        });
        let got = ap_typ(&TypeMap::from([(7, CTyp::Bool)]), &RowMap::new(), &t);
        let (left, right) = parts(&got);
        assert!(Arc::ptr_eq(left, right));
    }
}
