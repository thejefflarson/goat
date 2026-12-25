//! The receiver of an object literal's methods, read back off a method's type.

use super::written::MixMap;
use goat_cert::syntax::{self as cx, Label};
use std::cell::RefCell;
use std::sync::Arc;

type CTyp = cx::Typ;
type CRow = cx::Row;

/// Each unrolling under the body it is of, which is held so that no other type takes its address.
type Unrollings = MixMap<*const CTyp, (Arc<CTyp>, CTyp)>;

thread_local! {
    static UNROLLED: RefCell<Unrollings> =
        RefCell::default();
}

/// Lets go of the unrollings kept while certifying a program.
pub(super) fn forget_unrollings() {
    UNROLLED.take();
}

/// `t`, unrolled once when it is recursive.
pub(super) fn unrolled(t: &CTyp) -> Option<CTyp> {
    let CTyp::Mu(body) = t else {
        return Some(t.clone());
    };
    let key = Arc::as_ptr(body);
    if let Some(known) = UNROLLED.with_borrow(|kept| kept.get(&key).map(|(_, u)| u.clone())) {
        return Some(known);
    }
    let opened = Opening::new(t)
        .typ(0, body)
        .unwrap_or_else(|| (**body).clone());
    UNROLLED.with_borrow_mut(|kept| kept.insert(key, (Arc::clone(body), opened.clone())));
    Some(opened)
}

/// `open_typ`, sharing every part the opening leaves as it was: `None` when that is all of them.
/// Each shared part is opened once at each depth, so the cost follows the memory a type takes
/// and not its size written out.
struct Opening<'u> {
    u: &'u CTyp,
    types: MixMap<(*const CTyp, u32), Option<Arc<CTyp>>>,
    rows: MixMap<(*const CRow, u32), Option<Arc<CRow>>>,
}

impl<'u> Opening<'u> {
    fn new(u: &'u CTyp) -> Self {
        Opening {
            u,
            types: MixMap::default(),
            rows: MixMap::default(),
        }
    }

    fn shared_typ(&mut self, k: u32, t: &Arc<CTyp>) -> Option<Arc<CTyp>> {
        if Arc::strong_count(t) == 1 {
            return self.typ(k, t).map(Arc::new);
        }
        let key = (Arc::as_ptr(t), k);
        if let Some(opened) = self.types.get(&key) {
            return opened.clone();
        }
        let opened = self.typ(k, t).map(Arc::new);
        self.types.insert(key, opened.clone());
        opened
    }

    fn shared_row(&mut self, k: u32, r: &Arc<CRow>) -> Option<Arc<CRow>> {
        if Arc::strong_count(r) == 1 {
            return self.row(k, r).map(Arc::new);
        }
        let key = (Arc::as_ptr(r), k);
        if let Some(opened) = self.rows.get(&key) {
            return opened.clone();
        }
        let opened = self.row(k, r).map(Arc::new);
        self.rows.insert(key, opened.clone());
        opened
    }

    fn typ(&mut self, k: u32, t: &CTyp) -> Option<CTyp> {
        match t {
            CTyp::Bvar(n) if *n == k => Some(self.u.clone()),
            CTyp::Bvar(n) if *n > k => Some(CTyp::Bvar(*n - 1)),
            CTyp::Arrow(a, b) => {
                let (x, y) = (self.shared_typ(k, a), self.shared_typ(k, b));
                (x.is_some() || y.is_some()).then(|| CTyp::Arrow(kept(x, a), kept(y, b)))
            }
            CTyp::Record(r) => self.shared_row(k, r).map(CTyp::Record),
            CTyp::Mu(b) => self.shared_typ(k + 1, b).map(CTyp::Mu),
            CTyp::Grp(w, a) => self.shared_typ(k, a).map(|a| CTyp::Grp(Arc::clone(w), a)),
            _ => None,
        }
    }

    fn row(&mut self, k: u32, r: &CRow) -> Option<CRow> {
        match r {
            CRow::Empty | CRow::Var(_) => None,
            CRow::Ext(l, t, rest) => {
                let (x, y) = (self.shared_typ(k, t), self.shared_row(k, rest));
                (x.is_some() || y.is_some()).then(|| CRow::Ext(*l, kept(x, t), kept(y, rest)))
            }
            CRow::Maybe(l, p, t, rest) => {
                let q = self.shared_typ(k, p);
                let (x, y) = (self.shared_typ(k, t), self.shared_row(k, rest));
                (q.is_some() || x.is_some() || y.is_some())
                    .then(|| CRow::Maybe(*l, kept(q, p), kept(x, t), kept(y, rest)))
            }
        }
    }
}

fn kept<T>(opened: Option<Arc<T>>, was: &Arc<T>) -> Arc<T> {
    opened.unwrap_or_else(|| Arc::clone(was))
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
    use super::super::free;
    use super::super::written::Written;
    use super::*;
    use goat_cert::syntax::open_typ;
    use std::collections::BTreeSet;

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

    /// `T_n = (T_{n-1}) -> T_{n-1}` over the `mu`'s own variable: written out, it doubles with
    /// each step, so walking it once for each copy would not finish.
    #[test]
    fn a_shared_part_is_unrolled_once_however_often_it_is_written() {
        let body = (0..60).fold(CTyp::arrow(CTyp::Bvar(0), CTyp::Var(7)), |part, _| {
            let part = Arc::new(part);
            CTyp::Arrow(Arc::clone(&part), part)
        });
        let got = unrolled(&CTyp::mu(body)).expect("a recursive type");
        let (left, right) = parts(&got);
        assert!(Arc::ptr_eq(left, right));

        let (mut types, mut rows) = (BTreeSet::new(), BTreeSet::new());
        free::of_type(&got, &mut types, &mut rows);
        assert!(types == BTreeSet::from([7]));
        assert!(Written::new(&got) == Written::new(&got.clone()));
    }
}
