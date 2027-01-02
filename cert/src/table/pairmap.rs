//! A map from pairs of numbers, for interning and for remembering answers. It promises only that
//! what it returns was put there, which is all an invariant over its entries needs.

use vstd::prelude::*;

verus! {

const END: usize = usize::MAX;

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub struct PairMap {
    /// The newest entry of each bucket.
    heads: Vec<usize>,
    /// A key, its value, and the next older entry of the same bucket.
    entries: Vec<(u32, u32, u32, usize)>,
}

fn bucket(a: u32, b: u32, buckets: usize) -> (h: usize)
    requires
        buckets > 0,
    ensures
        h < buckets,
{
    assert(a as u64 * 0x9E37_79B1 <= 0xFFFF_FFFF * 0x9E37_79B1) by (nonlinear_arith)
        requires
            a <= 0xFFFF_FFFFu32,
    ;
    ((((a as u64 * 0x9E37_79B1 + b as u64) % 0x1_0000_0000) * 0x9E37_79B1) % 0x1_0000_0000) as usize
        % buckets
}

spec fn linked(heads: Seq<usize>, entries: Seq<(u32, u32, u32, usize)>) -> bool {
    &&& forall|h: int|
        0 <= h < heads.len() ==> #[trigger] heads[h] == END || heads[h] < entries.len()
    &&& forall|i: int|
        0 <= i < entries.len() ==> (#[trigger] entries[i]).3 == END || entries[i].3 < i
}

impl PairMap {
    pub closed spec fn has(&self, a: u32, b: u32, v: u32) -> bool {
        exists|i: int|
            0 <= i < self.entries@.len() && (#[trigger] self.entries@[i]).0 == a
                && self.entries@[i].1 == b && self.entries@[i].2 == v
    }

    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        linked(self.heads@, self.entries@)
    }

    pub fn new() -> (r: PairMap)
        ensures
            forall|a: u32, b: u32, v: u32| !r.has(a, b, v),
    {
        PairMap { heads: Vec::new(), entries: Vec::new() }
    }

    pub fn get(&self, a: u32, b: u32) -> (r: Option<u32>)
        ensures
            r is Some ==> self.has(a, b, r->Some_0),
    {
        proof {
            use_type_invariant(self);
        }
        if self.heads.is_empty() {
            return None;
        }
        let mut at = self.heads[bucket(a, b, self.heads.len())];
        while at != END
            invariant
                at == END || at < self.entries.len(),
                self.wf(),
            decreases
                    if at == END {
                        0
                    } else {
                        at + 1
                    },
        {
            let e = self.entries[at];
            if e.0 == a && e.1 == b {
                return Some(e.2);
            }
            at = e.3;
        }
        None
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
        let n = list.len();
        list.push((a, b, v, END));
        let ghost pushed = list@;
        assert(linked(index@, pushed));
        if n >= index.len() {
            index = chain(&mut list);
        } else {
            let h = bucket(a, b, index.len());
            list.set(n, (a, b, v, index[h]));
            index.set(h, n);
        }
        proof {
            assert(list@.len() == pushed.len());
            assert forall|i: int| 0 <= i < pushed.len() implies (#[trigger] list@[i]).0 == pushed[i].0
                && list@[i].1 == pushed[i].1 && list@[i].2 == pushed[i].2 by {}
        }
        *self = PairMap { heads: index, entries: list };
        proof {
            assert forall|x: u32, y: u32, z: u32| #[trigger]
                self.has(x, y, z) <==> old(self).has(x, y, z) || (x == a && y == b && z == v) by {
                if self.has(x, y, z) {
                    let i = choose|i: int|
                        0 <= i < self.entries@.len() && (#[trigger] self.entries@[i]).0 == x
                            && self.entries@[i].1 == y && self.entries@[i].2 == z;
                    assert(self.entries@[i].0 == pushed[i].0);
                    if i < n {
                        assert(before[i] == pushed[i]);
                    }
                }
                if old(self).has(x, y, z) {
                    let i = choose|i: int|
                        0 <= i < before.len() && (#[trigger] before[i]).0 == x && before[i].1 == y
                            && before[i].2 == z;
                    assert(before[i] == pushed[i]);
                    assert(self.entries@[i].0 == pushed[i].0);
                }
                if x == a && y == b && z == v {
                    assert(pushed[n as int] == (a, b, v, END));
                    assert(self.entries@[n as int].0 == pushed[n as int].0);
                }
            }
        }
    }
}

/// Puts every entry in a table of buckets twice the size of what it holds.
fn chain(entries: &mut Vec<(u32, u32, u32, usize)>) -> (heads: Vec<usize>)
    ensures
        final(entries)@.len() == old(entries)@.len(),
        forall|i: int|
            0 <= i < old(entries)@.len() ==> (#[trigger] final(entries)@[i]).0 == old(entries)@[i].0
                && final(entries)@[i].1 == old(entries)@[i].1 && final(entries)@[i].2 == old(
                entries,
            )@[i].2,
        linked(heads@, final(entries)@),
{
    let size = if entries.len() < usize::MAX / 2 - 8 {
        entries.len() * 2 + 8
    } else {
        usize::MAX
    };
    let mut heads: Vec<usize> = Vec::new();
    while heads.len() < size
        invariant
            heads.len() <= size,
            forall|h: int| 0 <= h < heads.len() ==> #[trigger] heads@[h] == END,
        decreases size - heads.len(),
    {
        heads.push(END);
    }
    let ghost start = entries@;
    let mut i = 0;
    while i < entries.len()
        invariant
            i <= entries.len(),
            entries@.len() == start.len(),
            heads@.len() == size,
            size > 0,
            forall|j: int|
                0 <= j < start.len() ==> (#[trigger] entries@[j]).0 == start[j].0 && entries@[j].1
                    == start[j].1 && entries@[j].2 == start[j].2,
            forall|h: int| 0 <= h < heads.len() ==> #[trigger] heads@[h] == END || heads@[h] < i,
            forall|j: int| 0 <= j < i ==> (#[trigger] entries@[j]).3 == END || entries@[j].3 < j,
        decreases entries.len() - i,
    {
        let e = entries[i];
        let h = bucket(e.0, e.1, heads.len());
        entries.set(i, (e.0, e.1, e.2, heads[h]));
        heads.set(h, i);
        i += 1;
    }
    heads
}

} // verus!
