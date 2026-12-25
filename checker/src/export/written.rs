//! Keys over the types this compiler wrote, under a hash cheaper than the default's.

use goat_cert::syntax as cx;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

type CTyp = cx::Typ;
type CRow = cx::Row;

use goat_cert::{Mix, MixMap};

/// A type as it is written: two spellings of one type are two keys.
#[derive(PartialEq, Eq)]
pub(super) struct Written {
    hash: u64,
    typ: CTyp,
}

impl Written {
    pub(super) fn new(t: &CTyp) -> Self {
        Written {
            hash: Hashes::default().typ(t),
            typ: t.clone(),
        }
    }
}

impl Hash for Written {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.hash.hash(state);
    }
}

/// The hash of each type from the hashes of its parts, a shared part's computed once.
#[derive(Default)]
struct Hashes {
    types: MixMap<*const CTyp, u64>,
    rows: MixMap<*const CRow, u64>,
}

impl Hashes {
    fn shared_typ(&mut self, t: &Arc<CTyp>) -> u64 {
        if Arc::strong_count(t) == 1 {
            return self.typ(t);
        }
        if let Some(&hash) = self.types.get(&Arc::as_ptr(t)) {
            return hash;
        }
        let hash = self.typ(t);
        self.types.insert(Arc::as_ptr(t), hash);
        hash
    }

    fn shared_row(&mut self, r: &Arc<CRow>) -> u64 {
        if Arc::strong_count(r) == 1 {
            return self.row(r);
        }
        if let Some(&hash) = self.rows.get(&Arc::as_ptr(r)) {
            return hash;
        }
        let hash = self.row(r);
        self.rows.insert(Arc::as_ptr(r), hash);
        hash
    }

    fn typ(&mut self, t: &CTyp) -> u64 {
        let mut state = Mix::default();
        std::mem::discriminant(t).hash(&mut state);
        match t {
            CTyp::Arrow(a, b) => {
                state.write_u64(self.shared_typ(a));
                state.write_u64(self.shared_typ(b));
            }
            CTyp::Record(row) => state.write_u64(self.shared_row(row)),
            CTyp::Mu(body) => state.write_u64(self.shared_typ(body)),
            CTyp::Grp(w, spine) => {
                w.name.hash(&mut state);
                state.write_u64(self.shared_typ(spine));
            }
            CTyp::Var(a) | CTyp::Bvar(a) => a.hash(&mut state),
            CTyp::Int | CTyp::Float | CTyp::Bool | CTyp::Unit | CTyp::String => {}
        }
        state.finish()
    }

    fn row(&mut self, row: &CRow) -> u64 {
        let mut state = Mix::default();
        std::mem::discriminant(row).hash(&mut state);
        match row {
            CRow::Ext(label, t, rest) => {
                label.hash(&mut state);
                state.write_u64(self.shared_typ(t));
                state.write_u64(self.shared_row(rest));
            }
            CRow::Maybe(label, presence, t, rest) => {
                label.hash(&mut state);
                state.write_u64(self.shared_typ(presence));
                state.write_u64(self.shared_typ(t));
                state.write_u64(self.shared_row(rest));
            }
            CRow::Var(v) => v.hash(&mut state),
            CRow::Empty => {}
        }
        state.finish()
    }
}
