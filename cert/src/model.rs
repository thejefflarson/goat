//! The one standard collection the checker keeps sets in, `BTreeSet<u32>`, stated as the finite
//! set the specification speaks of. Each function here is an operation the checker uses, with the
//! postcondition the standard library guarantees; Verus does not look inside.
//! `docs/design/vtyping-audit.md` lists them as the trusted base of the proof.

use std::collections::{BTreeMap, BTreeSet};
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

pub proof fn lemma_nat_set_difference(s: Set<u32>, t: Set<u32>)
    ensures
        nat_set(s.difference(t)) == nat_set(s).difference(nat_set(t)),
{
    broadcast use Set::lemma_map_contains;

    assert forall|a: nat| nat_set(s.difference(t)).contains(a) <==> nat_set(s).difference(
        nat_set(t),
    ).contains(a) by {
        if nat_set(s.difference(t)).contains(a) {
            let x = choose|x: u32| s.difference(t).contains(x) && x as nat == a;
            assert(nat_set(s).contains((|x: u32| x as nat)(x)));
            if nat_set(t).contains(a) {
                let y = choose|y: u32| t.contains(y) && y as nat == a;
                assert(x == y);
            }
        }
        if nat_set(s).difference(nat_set(t)).contains(a) {
            let x = choose|x: u32| s.contains(x) && x as nat == a;
            assert(s.difference(t).contains(x)) by {
                if t.contains(x) {
                    assert(nat_set(t).contains((|x: u32| x as nat)(x)));
                }
            }
            assert(nat_set(s.difference(t)).contains((|x: u32| x as nat)(x)));
        }
    }
    assert(nat_set(s.difference(t)) =~= nat_set(s).difference(nat_set(t)));
}

/// A map from atoms to positions, as the specification's `Map<u32, usize>`.
#[cfg_attr(not(verus_keep_ghost), derive(Default, Clone))]
#[verifier::external_body]
pub struct AtomMap {
    inner: BTreeMap<u32, usize>,
}

impl AtomMap {
    pub uninterp spec fn map(&self) -> Map<u32, usize>;

    #[verifier::external_body]
    pub fn new() -> (r: AtomMap)
        ensures
            r.map() == Map::<u32, usize>::empty(),
    {
        AtomMap { inner: BTreeMap::new() }
    }

    #[verifier::external_body]
    pub fn get(&self, a: u32) -> (r: Option<usize>)
        ensures
            match r {
                Some(i) => self.map().contains_key(a) && self.map()[a] == i,
                None => !self.map().contains_key(a),
            },
    {
        self.inner.get(&a).copied()
    }

    #[verifier::external_body]
    pub fn insert(&mut self, a: u32, i: usize)
        ensures
            final(self).map() == old(self).map().insert(a, i),
    {
        self.inner.insert(a, i);
    }

    #[verifier::external_body]
    pub fn remove(&mut self, a: u32)
        ensures
            final(self).map() == old(self).map().remove(a),
    {
        self.inner.remove(&a);
    }
}

#[verifier::external_body]
pub fn replace<T>(dest: &mut T, src: T) -> (r: T)
    ensures
        *final(dest) == src,
        r == *old(dest),
{
    std::mem::replace(dest, src)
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

/// Adds the members of `vars` that `minus` lacks.
pub fn set_add_minus(out: &mut BTreeSet<u32>, vars: &BTreeSet<u32>, minus: &BTreeSet<u32>)
    ensures
        final(out)@ == old(out)@.union(vars@.difference(minus@)),
{
    let items = set_items(vars);
    let ghost start = out@;
    let mut i = 0;
    while i < items.len()
        invariant
            i <= items.len(),
            start == old(out)@,
            forall|a: u32|
                #[trigger] out@.contains(a) <==> start.contains(a) || (items@.subrange(0, i as int).contains(a)
                    && !minus@.contains(a)),
        decreases items.len() - i,
    {
        let a = items[i];
        let ghost before = out@;
        if !set_contains(minus, a) {
            set_insert(out, a);
        }
        proof {
            let pre = items@.subrange(0, i as int);
            let post = items@.subrange(0, i as int + 1);
            assert(post =~= pre.push(a));
            assert forall|b: u32| #[trigger] out@.contains(b) <==> start.contains(b) || (post.contains(b)
                && !minus@.contains(b)) by {
                if b == a {
                    assert(post[i as int] == a);
                    assert(post.contains(a));
                }
                if post.contains(b) && b != a {
                    assert(pre.contains(b));
                }
                if pre.contains(b) {
                    assert(post.contains(b));
                }
            }
        }
        i += 1;
    }
    proof {
        assert(items@.subrange(0, items.len() as int) =~= items@);
        assert forall|a: u32| #[trigger] out@.contains(a) <==> start.contains(a) || (vars@.contains(a)
            && !minus@.contains(a)) by {
            assert(items@.contains(a) <==> vars@.contains(a));
        }
        assert(out@ =~= start.union(vars@.difference(minus@)));
    }
}

} // verus!
