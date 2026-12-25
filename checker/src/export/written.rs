//! Keys over the types this compiler wrote, under a hash cheaper than the default's.

use goat_cert::syntax as cx;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};

type CTyp = cx::Typ;
type CRow = cx::Row;

/// A type as it is written: two spellings of one type are two keys.
#[derive(PartialEq, Eq)]
pub(super) struct Written(pub(super) CTyp);

pub(super) type MixMap<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

impl Hash for Written {
    fn hash<H: Hasher>(&self, state: &mut H) {
        types(&self.0, state);
    }
}

fn types<H: Hasher>(t: &CTyp, state: &mut H) {
    std::mem::discriminant(t).hash(state);
    match t {
        CTyp::Arrow(a, b) => {
            types(a, state);
            types(b, state);
        }
        CTyp::Record(row) => rows(row, state),
        CTyp::Mu(body) => types(body, state),
        CTyp::Grp(w, spine) => {
            w.name.hash(state);
            types(spine, state);
        }
        CTyp::Var(a) | CTyp::Bvar(a) => a.hash(state),
        CTyp::Int | CTyp::Float | CTyp::Bool | CTyp::Unit | CTyp::String => {}
    }
}

fn rows<H: Hasher>(row: &CRow, state: &mut H) {
    std::mem::discriminant(row).hash(state);
    match row {
        CRow::Ext(label, t, rest) => {
            label.hash(state);
            types(t, state);
            rows(rest, state);
        }
        CRow::Maybe(label, presence, t, rest) => {
            label.hash(state);
            types(presence, state);
            types(t, state);
            rows(rest, state);
        }
        CRow::Var(v) => v.hash(state),
        CRow::Empty => {}
    }
}

/// Multiply and rotate, a word at a time: the keys are types this compiler wrote, so nothing
/// chooses them to collide.
#[derive(Default)]
pub(super) struct Mix(u64);

impl Hasher for Mix {
    /// The table picks a bucket by the low bits, which multiplying leaves the weakest.
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u32(&mut self, word: u32) {
        self.write_u64(u64::from(word));
    }

    fn write_usize(&mut self, word: usize) {
        self.write_u64(word as u64);
    }

    fn write_isize(&mut self, word: isize) {
        self.write_u64(word as u64);
    }

    fn write_u64(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}
