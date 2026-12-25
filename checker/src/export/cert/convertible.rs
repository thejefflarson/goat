//! `teq_d` under no kinds, decided without writing the normal forms it compares. The exporter
//! asks it at most nodes, of types that can have tens of thousands of parts.

use super::{CRow, CTyp};
use goat_cert::syntax::Label;
use std::sync::Arc;

/// Whether one conversion relates `a` and `b`, whatever the kinds of their row variables.
pub(super) fn convertible(a: &CTyp, b: &CTyp) -> bool {
    types(a, b, true)
}

fn shared(a: &Arc<CTyp>, b: &Arc<CTyp>, normal: bool) -> bool {
    Arc::ptr_eq(a, b) || types(a, b, normal)
}

/// `normal`: outside every `mu`, where the normal form drops a closed row's absent entries.
fn types(a: &CTyp, b: &CTyp, normal: bool) -> bool {
    match (a, b) {
        (CTyp::Arrow(a, b), CTyp::Arrow(c, d)) => shared(a, c, normal) && shared(b, d, normal),
        (CTyp::Record(r), CTyp::Record(s)) => Arc::ptr_eq(r, s) || rows(r, s, normal),
        (CTyp::Mu(a), CTyp::Mu(b)) => shared(a, b, false),
        (CTyp::Grp(w, a), CTyp::Grp(v, b)) => w == v && shared(a, b, normal),
        (CTyp::Var(a), CTyp::Var(b)) => a == b,
        (CTyp::Bvar(a), CTyp::Bvar(b)) => a == b,
        (CTyp::Int, CTyp::Int)
        | (CTyp::Float, CTyp::Float)
        | (CTyp::Bool, CTyp::Bool)
        | (CTyp::Unit, CTyp::Unit)
        | (CTyp::String, CTyp::String) => true,
        _ => false,
    }
}

struct Entry<'t> {
    label: Label,
    /// `None` for a field, which a present entry is.
    presence: Option<&'t CTyp>,
    ty: &'t Arc<CTyp>,
}

/// The entries of `row` in the order of the canonical form, and its tail.
fn entries(row: &CRow, normal: bool) -> (Vec<Entry<'_>>, &CRow) {
    let mut entries = Vec::new();
    let mut at = row;
    loop {
        match at {
            CRow::Ext(label, ty, rest) => {
                entries.push(Entry {
                    label: *label,
                    presence: None,
                    ty,
                });
                at = rest;
            }
            CRow::Maybe(label, presence, ty, rest) => {
                entries.push(Entry {
                    label: *label,
                    presence: Some(&**presence).filter(|p| **p != CTyp::Unit),
                    ty,
                });
                at = rest;
            }
            CRow::Empty | CRow::Var(_) => break,
        }
    }
    entries.sort_by_key(|e| e.label);
    if normal && *at == CRow::Empty {
        drop_absent(&mut entries);
    }
    (entries, at)
}

/// Removes each absent entry that no present one of its label follows.
fn drop_absent(entries: &mut Vec<Entry<'_>>) {
    let mut lacking = None;
    let mut keep = vec![true; entries.len()];
    for (at, entry) in entries.iter().enumerate().rev() {
        let followed = entries.get(at + 1).is_some_and(|e| e.label == entry.label);
        if !followed {
            lacking = Some(entry.label);
        }
        if entry.presence != Some(&CTyp::Bool) {
            lacking = None;
        } else if lacking == Some(entry.label) {
            keep[at] = false;
        }
    }
    let mut keep = keep.into_iter();
    entries.retain(|_| keep.next() == Some(true));
}

fn rows(r: &CRow, s: &CRow, normal: bool) -> bool {
    let (r, r_tail) = entries(r, normal);
    let (s, s_tail) = entries(s, normal);
    r_tail == s_tail
        && r.len() == s.len()
        && r.iter().zip(&s).all(|(a, b)| {
            a.label == b.label
                && match (a.presence, b.presence) {
                    (None, None) => true,
                    (Some(p), Some(q)) => types(p, q, normal),
                    _ => false,
                }
                && shared(a.ty, b.ty, normal)
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use goat_cert::env::{Denv, teq_d};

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

    #[test]
    fn it_decides_what_the_verifiers_conversion_decides() {
        let all = types_of_depth(1);
        let mut related = 0;
        for a in &all {
            for b in &all {
                let verifier = teq_d(&Denv::default(), a, b);
                related += usize::from(verifier);
                assert_eq!(convertible(a, b), verifier, "{a:?} and {b:?}");
            }
        }
        assert!(related > all.len(), "no two different types were related");
    }
}
