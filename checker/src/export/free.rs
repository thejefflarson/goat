//! The free variables of the exporter's types. A type shares its parts, so each is walked once:
//! the cost follows the memory a type takes and not its size written out.

use super::written::Mix;
use goat_cert::syntax::{self as cx, Atom};
use std::collections::{BTreeSet, HashSet};
use std::hash::BuildHasherDefault;
use std::sync::Arc;

type CTyp = cx::Typ;
type CRow = cx::Row;

/// Adds the type variables of `t` to `types` and its row variables to `rows`.
pub(super) fn of_type(t: &CTyp, types: &mut BTreeSet<Atom>, rows: &mut BTreeSet<Atom>) {
    Walk::new(types, rows).typ(t);
}

pub(super) fn of_row(r: &CRow, types: &mut BTreeSet<Atom>, rows: &mut BTreeSet<Atom>) {
    Walk::new(types, rows).row(r);
}

struct Walk<'a> {
    types: &'a mut BTreeSet<Atom>,
    rows: &'a mut BTreeSet<Atom>,
    seen: HashSet<*const u8, BuildHasherDefault<Mix>>,
}

impl<'a> Walk<'a> {
    fn new(types: &'a mut BTreeSet<Atom>, rows: &'a mut BTreeSet<Atom>) -> Self {
        Walk {
            types,
            rows,
            seen: HashSet::default(),
        }
    }

    /// A part only one type holds is walked when that type is, so it needs no note.
    fn shared_typ(&mut self, t: &Arc<CTyp>) {
        if Arc::strong_count(t) == 1 || self.seen.insert(Arc::as_ptr(t).cast()) {
            self.typ(t);
        }
    }

    fn shared_row(&mut self, r: &Arc<CRow>) {
        if Arc::strong_count(r) == 1 || self.seen.insert(Arc::as_ptr(r).cast()) {
            self.row(r);
        }
    }

    fn typ(&mut self, t: &CTyp) {
        match t {
            CTyp::Var(a) => {
                self.types.insert(*a);
            }
            CTyp::Arrow(a, b) => {
                self.shared_typ(a);
                self.shared_typ(b);
            }
            CTyp::Record(r) => self.shared_row(r),
            CTyp::Mu(b) | CTyp::Grp(_, b) => self.shared_typ(b),
            CTyp::Int | CTyp::Float | CTyp::Bool | CTyp::Unit | CTyp::String | CTyp::Bvar(_) => {}
        }
    }

    fn row(&mut self, r: &CRow) {
        match r {
            CRow::Empty => {}
            CRow::Var(a) => {
                self.rows.insert(*a);
            }
            CRow::Ext(_, t, rest) => {
                self.shared_typ(t);
                self.shared_row(rest);
            }
            CRow::Maybe(_, p, t, rest) => {
                self.shared_typ(p);
                self.shared_typ(t);
                self.shared_row(rest);
            }
        }
    }
}
