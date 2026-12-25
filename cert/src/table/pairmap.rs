//! A map from pairs of numbers, for interning and for remembering answers. It promises only that
//! what it returns was put there, which is all an invariant over its entries needs.

use crate::trusted::AtomMap;
use vstd::prelude::*;

verus! {

const END: usize = usize::MAX;

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub struct PairMap {
    /// The newest entry of each hash.
    heads: AtomMap,
    /// A key, its value, and the next older entry of the same hash.
    entries: Vec<(u32, u32, u32, usize)>,
}

fn hash(a: u32, b: u32) -> (h: u32) {
    assert(a as u64 * 0x9E37_79B1 <= 0xFFFF_FFFF * 0x9E37_79B1) by (nonlinear_arith)
        requires
            a <= 0xFFFF_FFFFu32,
    ;
    ((a as u64 * 0x9E37_79B1 + b as u64) % 0x1_0000_0000) as u32
}

impl PairMap {
    pub closed spec fn has(&self, a: u32, b: u32, v: u32) -> bool {
        exists|i: int|
            0 <= i < self.entries@.len() && (#[trigger] self.entries@[i]).0 == a
                && self.entries@[i].1 == b && self.entries@[i].2 == v
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        &&& forall|h: u32| #[trigger]
            self.heads.map().contains_key(h) ==> self.heads.map()[h] < self.entries.len()
        &&& forall|i: int|
            0 <= i < self.entries.len() ==> (#[trigger] self.entries@[i]).3 == END
                || self.entries@[i].3 < i
    }

    pub fn new() -> (r: PairMap)
        ensures
            forall|a: u32, b: u32, v: u32| !r.has(a, b, v),
    {
        PairMap { heads: AtomMap::new(), entries: Vec::new() }
    }

    pub fn get(&self, a: u32, b: u32) -> (r: Option<u32>)
        ensures
            r is Some ==> self.has(a, b, r->Some_0),
    {
        proof {
            use_type_invariant(self);
        }
        let mut at = match self.heads.get(hash(a, b)) {
            Some(i) => i,
            None => return None,
        };
        loop
            invariant
                at < self.entries.len(),
                self.wf(),
            decreases at,
        {
            let e = self.entries[at];
            if e.0 == a && e.1 == b {
                return Some(e.2);
            }
            if e.3 == END {
                return None;
            }
            at = e.3;
        }
    }

    pub fn put(&mut self, a: u32, b: u32, v: u32)
        ensures
            forall|x: u32, y: u32, z: u32| #[trigger]
                final(self).has(x, y, z) <==> old(self).has(x, y, z) || (x == a && y == b && z
                    == v),
    {
        let prev = crate::trusted::replace(self, PairMap::new());
        proof {
            use_type_invariant(&prev);
        }
        let ghost before = prev.entries@;
        let PairMap { heads: mut index, entries: mut list } = prev;
        let h = hash(a, b);
        let next = match index.get(h) {
            Some(i) => i,
            None => END,
        };
        let n = list.len();
        list.push((a, b, v, next));
        index.insert(h, n);
        assert(list.len() == n + 1);
        *self = PairMap { heads: index, entries: list };
        proof {
            assert forall|x: u32, y: u32, z: u32| #[trigger]
                self.has(x, y, z) <==> old(self).has(x, y, z) || (x == a && y == b && z == v) by {
                assert(self.entries@ =~= before.push((a, b, v, next)));
                if self.has(x, y, z) {
                    let i = choose|i: int|
                        0 <= i < self.entries@.len() && (#[trigger] self.entries@[i]).0 == x
                            && self.entries@[i].1 == y && self.entries@[i].2 == z;
                    if i < n {
                        assert(before[i] == self.entries@[i]);
                    }
                }
                if old(self).has(x, y, z) {
                    let i = choose|i: int|
                        0 <= i < before.len() && (#[trigger] before[i]).0 == x && before[i].1 == y
                            && before[i].2 == z;
                    assert(self.entries@[i] == before[i]);
                }
                if x == a && y == b && z == v {
                    assert(self.entries@[n as int] == (a, b, v, next));
                }
            }
        }
    }
}

} // verus!
