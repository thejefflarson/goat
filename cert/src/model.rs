//! The one standard collection the checker keeps sets in, `BTreeSet<u32>`, stated as the finite
//! set the specification speaks of. Each function here is an operation the checker uses, with the
//! postcondition the standard library guarantees; Verus does not look inside.
//! `docs/design/vtyping-audit.md` lists them as the trusted base of the proof.

use std::collections::BTreeSet;
use vstd::prelude::*;

verus! {

/// A set of atoms as the specification's `Set<nat>`.
pub open spec fn nat_set(s: Set<u32>) -> Set<nat> {
    s.map(|a: u32| a as nat)
}

pub proof fn lemma_nat_set_contains(s: Set<u32>, a: u32)
    ensures
        nat_set(s).contains(a as nat) <==> s.contains(a),
{
    broadcast use Set::lemma_map_contains;

    if s.contains(a) {
        assert(nat_set(s).contains((|x: u32| x as nat)(a)));
    }
}

pub proof fn lemma_nat_set_insert(s: Set<u32>, a: u32)
    ensures
        nat_set(s.insert(a)) == nat_set(s).insert(a as nat),
{
    s.lemma_set_map_insert_commute(a, |x: u32| x as nat);
}

pub proof fn lemma_nat_set_union(s: Set<u32>, t: Set<u32>)
    ensures
        nat_set(s.union(t)) == nat_set(s).union(nat_set(t)),
{
    s.lemma_map_union_commute(t, |x: u32| x as nat);
}

pub proof fn lemma_nat_set_empty()
    ensures
        nat_set(Set::<u32>::empty()) == Set::<nat>::empty(),
{
    broadcast use Set::lemma_map_contains;

    assert(nat_set(Set::<u32>::empty()) =~= Set::<nat>::empty());
}

#[verifier::external_body]
pub fn set_new() -> (s: BTreeSet<u32>)
    ensures
        s@ == Set::<u32>::empty(),
{
    BTreeSet::new()
}

#[verifier::external_body]
pub fn set_contains(s: &BTreeSet<u32>, a: u32) -> (r: bool)
    ensures
        r == s@.contains(a),
{
    s.contains(&a)
}

#[verifier::external_body]
pub fn set_insert(s: &mut BTreeSet<u32>, a: u32)
    ensures
        final(s)@ == old(s)@.insert(a),
{
    s.insert(a);
}

#[verifier::external_body]
pub fn set_clone(s: &BTreeSet<u32>) -> (r: BTreeSet<u32>)
    ensures
        r@ == s@,
{
    s.clone()
}

/// The members, in order.
#[verifier::external_body]
pub fn set_items(s: &BTreeSet<u32>) -> (v: Vec<u32>)
    ensures
        v@.no_duplicates(),
        forall|a: u32| #[trigger] v@.contains(a) <==> s@.contains(a),
{
    s.iter().copied().collect()
}

} // verus!
