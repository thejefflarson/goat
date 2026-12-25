//! The verifier's conversion under no kinds, decided without writing the normal forms it
//! compares. The exporter asks it at most nodes, of types that can have tens of thousands of
//! parts, so `teq_d` is tried first and only then are recursive types unrolled.

use super::{BOOL, EMPTY, Id, Node, Types, UNIT};
use goat_cert::syntax::Label;
use std::collections::HashSet;

/// Whether one conversion relates `a` and `b`, whatever the kinds of their row variables.
pub(super) fn convertible(types: &mut Types, a: Id, b: Id) -> bool {
    related(types, a, b, true) || unrolled_equal(types, a, b, &mut HashSet::new())
}

/// The head of `t`, which has one.
fn head(types: &mut Types, mut t: Id) -> Id {
    while let Node::Mu(_) = types.node(t) {
        t = types.unrolled(t);
    }
    t
}

/// Whether `a` and `b` unroll to the same tree, given that every pair of `assumed` does.
fn unrolled_equal(types: &mut Types, a: Id, b: Id, assumed: &mut HashSet<(Id, Id)>) -> bool {
    if a == b || assumed.contains(&(a, b)) {
        return true;
    }
    if !types.has_head(a) || !types.has_head(b) {
        return false;
    }
    assumed.insert((a, b));
    let (x, y) = (head(types, a), head(types, b));
    match (types.node(x).clone(), types.node(y).clone()) {
        (Node::Arrow(a, b), Node::Arrow(c, d)) => {
            unrolled_equal(types, a, c, assumed) && unrolled_equal(types, b, d, assumed)
        }
        (Node::Grp(w, a), Node::Grp(v, b)) => w == v && unrolled_equal(types, a, b, assumed),
        (Node::Record(r), Node::Record(s)) => {
            let ((r, r_tail), (s, s_tail)) = (entries(types, r, true), entries(types, s, true));
            r_tail == s_tail
                && r.len() == s.len()
                && r.iter().zip(&s).all(|(a, b)| {
                    a.label == b.label
                        && match (a.presence, b.presence) {
                            (None, None) => true,
                            (Some(p), Some(q)) => unrolled_equal(types, p, q, assumed),
                            _ => false,
                        }
                        && unrolled_equal(types, a.ty, b.ty, assumed)
                })
        }
        _ => x == y,
    }
}

/// `normal`: outside every `mu`, where the normal form drops a closed row's absent entries.
fn related(types: &Types, a: Id, b: Id, normal: bool) -> bool {
    if a == b {
        return true;
    }
    let both = |a, b| related(types, a, b, normal);
    match (types.node(a), types.node(b)) {
        (Node::Arrow(a, b), Node::Arrow(c, d)) => both(*a, *c) && both(*b, *d),
        (Node::Record(r), Node::Record(s)) => rows(types, *r, *s, normal),
        (Node::Mu(a), Node::Mu(b)) => related(types, *a, *b, false),
        (Node::Grp(w, a), Node::Grp(v, b)) => w == v && both(*a, *b),
        _ => false,
    }
}

struct Entry {
    label: Label,
    /// `None` for a field, which a present entry is.
    presence: Option<Id>,
    ty: Id,
}

/// The entries of `row` in the order of the canonical form, and its tail.
fn entries(types: &Types, row: Id, normal: bool) -> (Vec<Entry>, Id) {
    let read = types.entries(row);
    let mut entries: Vec<Entry> = read
        .entries
        .into_iter()
        .map(|(label, presence, ty)| Entry {
            label,
            presence: presence.filter(|p| *p != UNIT),
            ty,
        })
        .collect();
    entries.sort_by_key(|e| e.label);
    if normal && read.tail == EMPTY {
        drop_absent(&mut entries);
    }
    (entries, read.tail)
}

/// Removes each absent entry that no present one of its label follows.
fn drop_absent(entries: &mut Vec<Entry>) {
    let mut lacking = None;
    let mut keep = vec![true; entries.len()];
    for (at, entry) in entries.iter().enumerate().rev() {
        let followed = entries.get(at + 1).is_some_and(|e| e.label == entry.label);
        if !followed {
            lacking = Some(entry.label);
        }
        if entry.presence != Some(BOOL) {
            lacking = None;
        } else if lacking == Some(entry.label) {
            keep[at] = false;
        }
    }
    let mut keep = keep.into_iter();
    entries.retain(|_| keep.next() == Some(true));
}

fn rows(types: &Types, r: Id, s: Id, normal: bool) -> bool {
    let (r, r_tail) = entries(types, r, normal);
    let (s, s_tail) = entries(types, s, normal);
    r_tail == s_tail
        && r.len() == s.len()
        && r.iter().zip(&s).all(|(a, b)| {
            a.label == b.label
                && match (a.presence, b.presence) {
                    (None, None) => true,
                    (Some(p), Some(q)) => related(types, p, q, normal),
                    _ => false,
                }
                && related(types, a.ty, b.ty, normal)
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use goat_cert::env::{Denv, converts};
    use goat_cert::syntax::{Row as CRow, Typ as CTyp};

    fn types_of_depth(depth: usize) -> Vec<CTyp> {
        let mut all = vec![CTyp::Int, CTyp::Unit, CTyp::Bool, CTyp::Var(1)];
        if depth == 0 {
            return all;
        }
        let parts = types_of_depth(depth - 1);
        let (first, second) = (&parts[0], parts.last().expect("some type"));
        for t in [first, second] {
            all.push(CTyp::arrow(t.clone(), first.clone()));
            all.push(CTyp::mu(t.clone()));
        }
        for tail in [CRow::Empty, CRow::Var(7)] {
            let entries = |label: Label| {
                [
                    (label, None),
                    (label, Some(CTyp::Unit)),
                    (label, Some(CTyp::Bool)),
                    (label, Some(CTyp::Var(2))),
                ]
            };
            let choices: Vec<_> = entries(1).into_iter().chain(entries(2)).collect();
            let add =
                |(label, presence): &(Label, Option<CTyp>), t: &CTyp, rest: CRow| match presence {
                    None => CRow::ext(*label, t.clone(), rest),
                    Some(p) => CRow::maybe(*label, p.clone(), t.clone(), rest),
                };
            all.push(CTyp::record(tail.clone()));
            for a in &choices {
                all.push(CTyp::record(add(a, second, tail.clone())));
                for b in &choices {
                    let row = add(a, first, add(b, second, tail.clone()));
                    all.push(CTyp::record(row.clone()));
                    all.push(CTyp::mu(CTyp::record(row)));
                }
            }
        }
        all
    }

    /// Recursive types of different periods and heads, some with none.
    fn recursive_types() -> Vec<CTyp> {
        let v = || CTyp::Bvar(0);
        let arrow = CTyp::arrow;
        let field = |t: CTyp| CTyp::record(CRow::ext(1, t, CRow::Empty));
        let self_arrow = CTyp::mu(arrow(v(), CTyp::Int));
        let stream = CTyp::mu(arrow(CTyp::Int, v()));
        let object = CTyp::mu(field(v()));
        vec![
            CTyp::Int,
            CTyp::mu(v()),
            CTyp::mu(CTyp::mu(CTyp::Bvar(1))),
            CTyp::mu(CTyp::mu(v())),
            CTyp::mu(CTyp::mu(CTyp::Int)),
            field(CTyp::mu(v())),
            field(CTyp::Int),
            self_arrow.clone(),
            arrow(self_arrow.clone(), CTyp::Int),
            stream.clone(),
            CTyp::mu(arrow(CTyp::Int, arrow(CTyp::Int, v()))),
            arrow(CTyp::Int, stream),
            object.clone(),
            field(object.clone()),
            field(field(object.clone())),
            CTyp::mu(field(field(field(v())))),
            CTyp::mu(CTyp::record(CRow::maybe(
                2,
                CTyp::Bool,
                v(),
                CRow::ext(1, v(), CRow::Empty),
            ))),
        ]
    }

    fn agree_on(all: Vec<CTyp>) -> usize {
        let mut types = Types::new();
        let numbers: Vec<Id> = all.iter().map(|t| types.of(t)).collect();
        let mut related = 0;
        for (a, x) in all.iter().zip(&numbers) {
            for (b, y) in all.iter().zip(&numbers) {
                let verifier = converts(&Denv::default(), a, b);
                related += usize::from(verifier);
                assert_eq!(convertible(&mut types, *x, *y), verifier, "{a:?} and {b:?}");
            }
        }
        related - all.len()
    }

    #[test]
    fn it_decides_what_the_verifiers_conversion_decides() {
        assert!(
            agree_on(types_of_depth(1)) > 0,
            "no two different types were related"
        );
        assert!(
            agree_on(recursive_types()) > 0,
            "no two different types were related"
        );
    }

    #[test]
    fn a_type_with_no_head_equals_only_itself() {
        let mut types = Types::new();
        let headless = types.of(&CTyp::mu(CTyp::Bvar(0)));
        let field = |types: &mut Types, t: Id| {
            let row = types.ext(1, t, EMPTY);
            types.record(row)
        };
        let int = types.of(&CTyp::Int);
        let (of_headless, of_int) = (field(&mut types, headless), field(&mut types, int));
        for (a, b) in [(headless, int), (of_headless, of_int)] {
            assert!(!convertible(&mut types, a, b));
            assert!(!convertible(&mut types, b, a));
        }
    }
}
