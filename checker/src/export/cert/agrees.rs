//! Whether a certified type is the one the checker gave. The two write recursive types
//! differently, so they are compared by their unrollings, and a variable made for a receiver
//! stands for one thing of the checker's throughout.

use super::extend::is_receiver_var;
use super::*;
use std::collections::HashSet;

/// The entries of a row, each with its presence when that is not written, and the variable it
/// ends in.
#[derive(Clone, Default)]
struct Fields {
    entries: Vec<(Label, Option<Id>, Id)>,
    tail: Option<Atom>,
}

fn fields(types: &Types, row: Id) -> Fields {
    let read = types.entries(row);
    let tail = match types.node(read.tail) {
        Node::RowVar(v) => Some(*v),
        _ => None,
    };
    Fields {
        entries: read.entries,
        tail,
    }
}

struct Agreement<'t> {
    all: &'t mut Types,
    types: HashMap<Atom, Id>,
    rows: HashMap<Atom, Fields>,
    /// The pairs compared or being compared. A recursive one recurs as equal, and one seen
    /// before agrees, as a pair that does not ends the comparison.
    seen: HashSet<(Id, Id)>,
}

impl Agreement<'_> {
    fn typ(&mut self, got: Id, want: Id) -> bool {
        if let Node::Var(a) = *self.all.node(got)
            && is_receiver_var(a)
        {
            return match self.types.get(&a).copied() {
                Some(bound) => self.typ(bound, want),
                None => {
                    self.types.insert(a, want);
                    true
                }
            };
        }
        if !self.all.has_head(got) || !self.all.has_head(want) {
            return got == want;
        }
        if !self.seen.insert((got, want)) {
            return true;
        }
        match (self.all.node(got).clone(), self.all.node(want).clone()) {
            (Node::Mu(_), _) | (_, Node::Mu(_)) => {
                let (got, want) = (self.all.unrolled(got), self.all.unrolled(want));
                self.typ(got, want)
            }
            (Node::Arrow(a, b), Node::Arrow(c, d)) => self.typ(a, c) && self.typ(b, d),
            (Node::Grp(w, a), Node::Grp(x, b)) => w == x && self.typ(a, b),
            (Node::Record(got), Node::Record(want)) => {
                let got = fields(self.all, got);
                let want = fields(self.all, want);
                self.row(got, want)
            }
            _ => got == want,
        }
    }

    /// Every entry of `got` is one of `want`'s. What `want` has beyond them is what the tail of
    /// `got` stands for when that is a receiver's, and there is none otherwise.
    fn row(&mut self, got: Fields, mut want: Fields) -> bool {
        for (label, presence, t) in &got.entries {
            let Some(at) = want.entries.iter().position(|(l, ..)| l == label) else {
                return false;
            };
            let (_, other_presence, other) = want.entries.remove(at);
            let presences = match (presence, &other_presence) {
                (None, None) => true,
                (p, q) => self.typ(p.unwrap_or(UNIT), q.unwrap_or(UNIT)),
            };
            if !presences || !self.typ(*t, other) {
                return false;
            }
        }
        match got.tail {
            Some(r) if is_receiver_var(r) => match self.rows.get(&r).cloned() {
                Some(bound) => bound.entries.len() == want.entries.len() && self.row(bound, want),
                None => {
                    self.rows.insert(r, want);
                    true
                }
            },
            tail => want.entries.is_empty() && tail == want.tail,
        }
    }
}

/// Whether `got`, a type of a certificate, is the checker's type `want`.
/// `want` holds no receiver variable.
pub(super) fn agrees(types: &mut Types, got: Id, want: Id) -> bool {
    Agreement {
        all: types,
        types: HashMap::new(),
        rows: HashMap::new(),
        seen: HashSet::new(),
    }
    .typ(got, want)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::export::types::{BOOL, EMPTY, INT, STRING};

    const A: Atom = super::super::extend::FIRST_RECEIVER_VAR;

    fn record(types: &mut Types, entries: &[(Label, Id)], tail: Option<Atom>) -> Id {
        let tail = tail.map_or(EMPTY, |a| types.row_var(a));
        let row = types.row_of(entries.to_vec(), tail);
        types.record(row)
    }

    /// `mu s. {1: s -> Int, 2: field}`
    fn object(types: &mut Types, field: Id) -> Id {
        let receiver = types.bvar(0);
        let method = types.arrow(receiver, INT);
        let body = record(types, &[(1, method), (2, field)], None);
        types.mu(body)
    }

    #[test]
    fn a_recursive_type_agrees_with_its_unrolling_and_with_nothing_else() {
        let types = &mut Types::new();
        let t = object(types, INT);
        let once = types.unrolled(t);
        assert!(agrees(types, t, once));
        assert!(agrees(types, once, t));
        let others = [
            INT,
            STRING,
            record(types, &[(2, INT)], None),
            object(types, BOOL),
        ];
        for other in others {
            assert!(!agrees(types, t, other));
            assert!(!agrees(types, other, t));
        }
    }

    #[test]
    fn a_type_with_no_head_agrees_only_with_itself() {
        let types = &mut Types::new();
        let index = types.bvar(0);
        let headless = types.mu(index);
        let of_headless = record(types, &[(1, headless)], None);
        let of_int = record(types, &[(1, INT)], None);
        for (a, b) in [(headless, INT), (of_headless, of_int)] {
            assert!(!agrees(types, a, b));
            assert!(!agrees(types, b, a));
        }
        assert!(agrees(types, headless, headless));
    }

    #[test]
    fn a_receiver_variable_stands_for_one_type() {
        let types = &mut Types::new();
        let (a, checker) = (types.var(A), types.var(1));
        let twice = record(types, &[(1, a), (2, a)], None);
        let ints = record(types, &[(1, INT), (2, INT)], None);
        let mixed = record(types, &[(1, INT), (2, BOOL)], None);
        assert!(agrees(types, twice, ints));
        assert!(!agrees(types, twice, mixed));
        assert!(!agrees(types, checker, INT));
    }

    #[test]
    fn a_receivers_tail_stands_for_one_set_of_fields() {
        let types = &mut Types::new();
        let open = record(types, &[(1, INT)], Some(A));
        let more = record(types, &[(1, INT), (2, INT)], None);
        let other = record(types, &[(1, INT), (2, BOOL)], None);
        let empty = record(types, &[], None);
        let both = record(types, &[(3, open), (4, open)], None);
        let same = record(types, &[(3, more), (4, more)], None);
        let differ = record(types, &[(3, more), (4, other)], None);
        assert!(agrees(types, both, same));
        assert!(!agrees(types, both, differ));
        assert!(!agrees(types, open, empty));
    }

    #[test]
    fn a_tail_that_is_not_a_receivers_matches_only_itself() {
        let types = &mut Types::new();
        let entries = [(1, INT)];
        let open = record(types, &entries, Some(7));
        let closed = record(types, &entries, None);
        let longer = record(types, &[(1, INT), (2, INT)], None);
        assert!(agrees(types, open, open));
        assert!(!agrees(types, open, closed));
        assert!(!agrees(types, closed, longer));
    }
}
