//! Whether a certified type is the one the checker gave. The two write recursive types
//! differently, so they are compared by their unrollings, and a variable made for a receiver
//! stands for one thing of the checker's throughout.

use super::extend::is_receiver_var;
use super::*;

/// The entries of a row, each with its presence when that is not written, and the variable it
/// ends in.
#[derive(Clone, Default)]
struct Fields {
    entries: Vec<(Label, Option<CTyp>, CTyp)>,
    tail: Option<Atom>,
}

fn fields(row: &CRow) -> Fields {
    let mut found = Fields::default();
    let mut at = row;
    loop {
        match at {
            CRow::Ext(l, t, rest) => {
                found.entries.push((*l, None, (**t).clone()));
                at = rest;
            }
            CRow::Maybe(l, p, t, rest) => {
                found.entries.push((*l, Some((**p).clone()), (**t).clone()));
                at = rest;
            }
            CRow::Var(v) => {
                found.tail = Some(*v);
                return found;
            }
            CRow::Empty => return found,
        }
    }
}

#[derive(Default)]
struct Agreement {
    types: HashMap<Atom, CTyp>,
    rows: HashMap<Atom, Fields>,
    /// The pairs with a recursive side that are being compared, which recur as equal.
    seen: Vec<(CTyp, CTyp)>,
}

impl Agreement {
    fn typ(&mut self, got: &CTyp, want: &CTyp) -> bool {
        match (got, want) {
            (CTyp::Var(a), _) if is_receiver_var(*a) => match self.types.get(a).cloned() {
                Some(bound) => self.typ(&bound, want),
                None => {
                    self.types.insert(*a, want.clone());
                    true
                }
            },
            (CTyp::Mu(_), _) | (_, CTyp::Mu(_)) => {
                let pair = (got.clone(), want.clone());
                if self.seen.contains(&pair) {
                    return true;
                }
                self.seen.push(pair);
                match (unrolled(got), unrolled(want)) {
                    (Some(got), Some(want)) => self.typ(&got, &want),
                    _ => false,
                }
            }
            (CTyp::Arrow(a, b), CTyp::Arrow(c, d)) => self.typ(a, c) && self.typ(b, d),
            (CTyp::Grp(w, a), CTyp::Grp(x, b)) => w == x && self.typ(a, b),
            (CTyp::Record(got), CTyp::Record(want)) => self.row(fields(got), fields(want)),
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
                (p, q) => self.typ(
                    p.as_ref().unwrap_or(&CTyp::Unit),
                    q.as_ref().unwrap_or(&CTyp::Unit),
                ),
            };
            if !presences || !self.typ(t, &other) {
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
pub(super) fn agrees(got: &CTyp, want: &CTyp) -> bool {
    Agreement::default().typ(got, want)
}

#[cfg(test)]
mod tests {
    use super::*;

    const A: Atom = super::super::extend::FIRST_RECEIVER_VAR;

    fn record(entries: &[(Label, CTyp)], tail: Option<Atom>) -> CTyp {
        let tail = tail.map_or(CRow::Empty, CRow::Var);
        CTyp::record(
            entries
                .iter()
                .rev()
                .fold(tail, |rest, (l, t)| CRow::ext(*l, t.clone(), rest)),
        )
    }

    /// `mu s. {1: s -> Int, 2: field}`
    fn object(field: CTyp) -> CTyp {
        let method = CTyp::arrow(CTyp::Bvar(0), CTyp::Int);
        CTyp::mu(record(&[(1, method), (2, field)], None))
    }

    #[test]
    fn a_recursive_type_agrees_with_its_unrolling_and_with_nothing_else() {
        let t = object(CTyp::Int);
        let once = unrolled(&t).expect("a shallow type");
        assert!(agrees(&t, &once));
        assert!(agrees(&once, &t));
        for other in [
            CTyp::Int,
            CTyp::String,
            record(&[(2, CTyp::Int)], None),
            object(CTyp::Bool),
        ] {
            assert!(!agrees(&t, &other));
            assert!(!agrees(&other, &t));
        }
    }

    #[test]
    fn a_receiver_variable_stands_for_one_type() {
        let twice = record(&[(1, CTyp::Var(A)), (2, CTyp::Var(A))], None);
        let ints = record(&[(1, CTyp::Int), (2, CTyp::Int)], None);
        let mixed = record(&[(1, CTyp::Int), (2, CTyp::Bool)], None);
        assert!(agrees(&twice, &ints));
        assert!(!agrees(&twice, &mixed));
        assert!(!agrees(&CTyp::Var(1), &CTyp::Int));
    }

    #[test]
    fn a_receivers_tail_stands_for_one_set_of_fields() {
        let open = record(&[(1, CTyp::Int)], Some(A));
        let pair = |a: &CTyp, b: &CTyp| record(&[(3, a.clone()), (4, b.clone())], None);
        let more = record(&[(1, CTyp::Int), (2, CTyp::Int)], None);
        let other = record(&[(1, CTyp::Int), (2, CTyp::Bool)], None);
        assert!(agrees(&pair(&open, &open), &pair(&more, &more)));
        assert!(!agrees(&pair(&open, &open), &pair(&more, &other)));
        assert!(!agrees(&open, &record(&[], None)));
    }

    #[test]
    fn a_tail_that_is_not_a_receivers_matches_only_itself() {
        let entries = [(1, CTyp::Int)];
        assert!(agrees(
            &record(&entries, Some(7)),
            &record(&entries, Some(7))
        ));
        assert!(!agrees(&record(&entries, Some(7)), &record(&entries, None)));
        assert!(!agrees(
            &record(&entries, None),
            &record(&[(1, CTyp::Int), (2, CTyp::Int)], None)
        ));
    }
}
