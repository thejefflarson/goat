//! A table from variables to values that keeps every earlier value, so it can be read as it
//! stood at a trail position. Each write takes the next position and nothing is deleted:
//! removing a variable writes an absence.
//!
//! The table is verified by Verus (see `proofs/verus/README.md`): `wf` holds after every
//! operation, a read returns what the model says, and a write never changes a read made at an
//! earlier position. Only the iterator sits outside `verus!`.

use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;

/// A position on a table's trail: the number of writes made so far.
pub type Trail = u32;

struct Slot<V> {
    at: Trail,
    value: Option<V>,
}

struct Cell<V> {
    latest: Option<Slot<V>>,
    /// The slots `latest` replaced, oldest first.
    older: Vec<Slot<V>>,
}

pub struct Table<V> {
    /// The cell of variable `v` is `cells[v - base]` when that is within reach. Variables are
    /// handed out in increasing order, so the vector stays dense; a variable far from it, or
    /// below `base`, goes to `far`, which keeps one huge id from allocating a huge vector.
    /// A variable lives in exactly one of the two: its dense cell is empty while it is in `far`.
    base: u32,
    cells: Vec<Cell<V>>,
    far: BTreeMap<u32, Cell<V>>,
    newly_bound: Vec<u32>,
    tracks_newly_bound: bool,
    /// What each variable held when the writes were last taken (all absent before the first
    /// take). Ghost: it states which variables `newly_bound` must list.
    taken: Ghost<spec_fn(u32) -> Option<V>>,
    /// Variables whose latest write is a value, not an absence.
    live: u64,
    epoch: u64,
    trail: Trail,
    /// Writes at this position or later read as absent.
    horizon: Trail,
}

/// How far past the dense cells a write may land and still extend them.
const DENSE_REACH: usize = 4096;

/// Panics unless `len` leaves room below `u32::MAX`, which the trail, the dense cells and the
/// far map all stay under.
#[verifier::external_body]
fn check_room(len: usize)
    ensures
        len < u32::MAX,
{
    assert!(len < u32::MAX as usize, "table is full");
}

spec fn is_live<V>(c: Cell<V>) -> bool {
    match c.latest {
        Some(s) => s.value is Some,
        None => false,
    }
}

spec fn live_keys<V>(m: Map<u32, Cell<V>>) -> Set<u32> {
    m.dom().filter(|k: u32| is_live(m[k]))
}

spec fn live_bit<V>(c: Cell<V>) -> int {
    if is_live(c) {
        1
    } else {
        0
    }
}

/// The number of live cells among the dense ones.
spec fn dense_live<V>(cells: Seq<Cell<V>>) -> int
    decreases cells.len(),
{
    if cells.len() == 0 {
        0
    } else {
        dense_live(cells.drop_last()) + live_bit(cells.last())
    }
}

/// What the slots say at position `h`: the newest slot written before it.
spec fn read_slots<V>(s: Seq<Slot<V>>, h: Trail) -> Option<V>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s.last().at < h {
        s.last().value
    } else {
        read_slots(s.drop_last(), h)
    }
}

impl<V> Cell<V> {
    spec fn slots(self) -> Seq<Slot<V>> {
        match self.latest {
            Some(l) => self.older@.push(l),
            None => self.older@,
        }
    }

    /// Slots are in write order, each before the trail, and a cell with no latest has none.
    spec fn ok(self, trail: Trail) -> bool {
        &&& self.latest is None ==> self.older@.len() == 0
        &&& forall|i: int| 0 <= i < self.slots().len() ==> (#[trigger] self.slots()[i]).at < trail
        &&& forall|i: int, j: int|
            0 <= i < j < self.slots().len() ==> (#[trigger] self.slots()[i]).at
                < (#[trigger] self.slots()[j]).at
    }

    fn empty() -> (c: Self)
        ensures
            c.slots() == Seq::<Slot<V>>::empty(),
            c.ok(0),
            c.latest is None,
            !is_live(c),
    {
        Cell { latest: None, older: Vec::new() }
    }

    /// Makes `slot` the latest, keeping the one it replaces.
    fn put(&mut self, slot: Slot<V>) -> (was_live: bool)
        ensures
            final(self).slots() == old(self).slots().push(slot),
            final(self).latest == Some(slot),
            was_live == is_live(*old(self)),
    {
        let was_live = match &self.latest {
            Some(s) => s.value.is_some(),
            None => false,
        };
        let replaced = self.latest.take();
        self.latest = Some(slot);
        if let Some(r) = replaced {
            self.older.push(r);
        }
        was_live
    }
}

proof fn lemma_ok_mono<V>(c: Cell<V>, a: Trail, b: Trail)
    requires
        c.ok(a),
        a <= b,
    ensures
        c.ok(b),
{
}

proof fn lemma_ok_push<V>(c: Cell<V>, slot: Slot<V>, trail: Trail)
    requires
        c.ok(trail),
        slot.at == trail,
    ensures
        c.slots().push(slot).len() == c.slots().len() + 1,
{
}

proof fn lemma_push_ok<V>(old: Cell<V>, new: Cell<V>, slot: Slot<V>, trail: Trail)
    requires
        old.ok(trail),
        new.slots() == old.slots().push(slot),
        new.latest is Some,
        slot.at == trail,
        trail < u32::MAX,
    ensures
        new.ok((trail + 1) as Trail),
{
    let s = old.slots();
    let t = new.slots();
    assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]).at < trail + 1 by {
        if i < s.len() {
            assert(t[i] == s[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < t.len() implies (#[trigger] t[i]).at
        < (#[trigger] t[j]).at by {
        assert(t[i] == s[i]);
        if j < s.len() {
            assert(t[j] == s[j]);
        } else {
            assert(t[j] == slot);
        }
    }
}

proof fn lemma_live_keys_insert<V>(old: Map<u32, Cell<V>>, var: u32, c: Cell<V>)
    ensures
        live_keys(old.insert(var, c)) == if is_live(c) {
            live_keys(old).insert(var)
        } else {
            live_keys(old).remove(var)
        },
        live_keys(old.insert(var, c)).len() == live_keys(old).len() + live_bit(c) - (if live_keys(
            old,
        ).contains(var) {
            1int
        } else {
            0int
        }),
{
    let new = old.insert(var, c);
    if is_live(c) {
        assert(live_keys(new) =~= live_keys(old).insert(var));
    } else {
        assert(live_keys(new) =~= live_keys(old).remove(var));
    }
    broadcast use vstd::set::lemma_set_insert_len, vstd::set::lemma_set_remove_len;
}

proof fn lemma_live_slots<V>(c: Cell<V>, trail: Trail)
    requires
        c.ok(trail),
    ensures
        is_live(c) == (c.slots().len() > 0 && c.slots().last().value is Some),
{
}

proof fn lemma_read_push<V>(s: Seq<Slot<V>>, slot: Slot<V>, h: Trail)
    ensures
        read_slots(s.push(slot), h) == if slot.at < h {
            slot.value
        } else {
            read_slots(s, h)
        },
{
    assert(s.push(slot).drop_last() =~= s);
}

proof fn lemma_dense_live_update<V>(s: Seq<Cell<V>>, i: int, c: Cell<V>)
    requires
        0 <= i < s.len(),
    ensures
        dense_live(s.update(i, c)) == dense_live(s) - live_bit(s[i]) + live_bit(c),
    decreases s.len(),
{
    let t = s.update(i, c);
    if i == s.len() - 1 {
        assert(t.drop_last() =~= s.drop_last());
    } else {
        lemma_dense_live_update(s.drop_last(), i, c);
        assert(t.drop_last() =~= s.drop_last().update(i, c));
    }
}

proof fn lemma_dense_live_push<V>(s: Seq<Cell<V>>, c: Cell<V>)
    ensures
        dense_live(s.push(c)) == dense_live(s) + live_bit(c),
{
    assert(s.push(c).drop_last() =~= s);
}

proof fn lemma_dense_live_bounds<V>(s: Seq<Cell<V>>)
    ensures
        0 <= dense_live(s) <= s.len(),
        dense_live(s) == 0 <==> forall|i: int| 0 <= i < s.len() ==> !is_live(#[trigger] s[i]),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_dense_live_bounds(s.drop_last());
        assert forall|i: int| 0 <= i < s.drop_last().len() implies s.drop_last()[i] == s[i] by {}
    }
}

proof fn lemma_dense_live_one<V>(s: Seq<Cell<V>>, i: int)
    requires
        0 <= i < s.len(),
        is_live(s[i]),
    ensures
        dense_live(s) >= 1,
{
    lemma_dense_live_bounds(s);
}

impl<V> Table<V> {
    spec fn far_live(&self) -> Set<u32> {
        live_keys(self.far@)
    }

    proof fn far_live_bound(&self)
        ensures
            self.far_live().len() <= self.far@.dom().len(),
    {
        self.far@.dom().lemma_len_filter(|k: u32| is_live(self.far@[k]));
    }

    /// The number of variables whose latest write is a value.
    spec fn count(&self) -> int {
        dense_live(self.cells@) + self.far_live().len()
    }

    /// The dense cell of `var`, if one exists and holds a write.
    spec fn dense_cell(&self, var: u32) -> Option<Cell<V>> {
        if var >= self.base && (var - self.base) < self.cells@.len() && self.cells@[(var
            - self.base) as int].latest is Some {
            Some(self.cells@[(var - self.base) as int])
        } else {
            None
        }
    }

    /// The writes made to `var`, oldest first.
    spec fn slots_of(&self, var: u32) -> Seq<Slot<V>> {
        match self.dense_cell(var) {
            Some(c) => c.slots(),
            None => if self.far@.contains_key(var) {
                self.far@[var].slots()
            } else {
                Seq::empty()
            },
        }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& btree_map_inv(&self.far)
        &&& self.trail < u32::MAX
        &&& self.base + self.cells@.len() <= 0x1_0000_0000
        &&& self.far@.dom().len() < u32::MAX
        &&& forall|i: int| 0 <= i < self.cells@.len() ==> (#[trigger] self.cells@[i]).ok(self.trail)
        &&& forall|k: u32|
            self.far@.contains_key(k) ==> {
                &&& (#[trigger] self.far@[k]).ok(self.trail)
                &&& self.far@[k].latest is Some
                &&& self.dense_cell(k) is None
            }
        &&& self.live as int == self.count()
        &&& self.tracks_newly_bound ==> forall|v: u32|
            #[trigger] self.reading_at(v, u32::MAX) != self.taken_val(v) ==> self.newly_bound@.contains(v)
    }

    /// What `var` held when the writes were last taken.
    pub closed spec fn taken_val(&self, var: u32) -> Option<V> {
        (self.taken@)(var)
    }

    /// The position the next write takes.
    pub closed spec fn trail_pos(&self) -> Trail {
        self.trail
    }

    /// The position reads are made at, [`Trail::MAX`] for the present.
    pub closed spec fn at_view(&self) -> Trail {
        self.horizon
    }

    /// `var`'s value as the table stood at position `h`.
    pub closed spec fn reading_at(&self, var: u32, h: Trail) -> Option<V> {
        read_slots(self.slots_of(var), h)
    }

    /// `var`'s value in the view the table is set to.
    pub closed spec fn reading(&self, var: u32) -> Option<V> {
        self.reading_at(var, self.horizon)
    }

    pub proof fn lemma_reading_is_at_view(&self, var: u32)
        ensures
            self.reading(var) == self.reading_at(var, self.at_view()),
    {
    }

    /// Whether `var`'s newest write is a value, whatever view is set.
    pub closed spec fn holds(&self, var: u32) -> bool {
        let s = self.slots_of(var);
        s.len() > 0 && s.last().value is Some
    }

    /// Whether writes are listed for `take_newly_bound`.
    pub closed spec fn tracking(&self) -> bool {
        self.tracks_newly_bound
    }

    /// The variables whose writes `take_newly_bound` will list, in order.
    pub closed spec fn pending(&self) -> Seq<u32> {
        self.newly_bound@
    }

    fn with_tracking(tracks_newly_bound: bool) -> (t: Self)
        ensures
            t.wf(),
            t.tracking() == tracks_newly_bound,
            forall|v: u32| #[trigger] t.taken_val(v) is None,
            t.trail_pos() == 0,
            t.at_view() == u32::MAX,
            t.pending() == Seq::<u32>::empty(),
            forall|v: u32, h: Trail| t.reading_at(v, h) is None,
            forall|v: u32| !t.holds(v),
    {
        let t = Table {
            base: 0,
            cells: Vec::new(),
            far: BTreeMap::new(),
            newly_bound: Vec::new(),
            tracks_newly_bound,
            taken: Ghost(|v: u32| None),
            live: 0,
            epoch: 0,
            trail: 0,
            horizon: u32::MAX,
        };
        proof {
            assert(t.far_live() =~= Set::<u32>::empty());
            assert forall|v: u32| t.slots_of(v) =~= Seq::<Slot<V>>::empty() by {}
        }
        t
    }

    /// A table that lists its writes for [`Table::take_newly_bound`].
    pub fn new() -> (t: Self)
        ensures
            t.wf(),
            t.tracking(),
            forall|v: u32| #[trigger] t.taken_val(v) is None,
            t.trail_pos() == 0,
            t.at_view() == u32::MAX,
            t.pending() == Seq::<u32>::empty(),
            forall|v: u32, h: Trail| t.reading_at(v, h) is None,
            forall|v: u32| !t.holds(v),
    {
        Self::with_tracking(true)
    }

    /// A table that does not list its writes for [`Table::take_newly_bound`], for a caller
    /// that never asks and would otherwise see the list grow without end.
    pub fn untracked() -> (t: Self)
        ensures
            t.wf(),
            forall|v: u32| #[trigger] t.taken_val(v) is None,
            t.trail_pos() == 0,
            t.at_view() == u32::MAX,
            t.pending() == Seq::<u32>::empty(),
            forall|v: u32, h: Trail| t.reading_at(v, h) is None,
            forall|v: u32| !t.holds(v),
    {
        Self::with_tracking(false)
    }

    /// Whether no variable holds a value now, whatever view is set.
    pub fn is_empty(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r <==> forall|v: u32| !self.holds(v),
    {
        let r = self.live == 0;
        proof {
            lemma_dense_live_bounds(self.cells@);
            if r {
                assert forall|v: u32| !self.holds(v) by {
                    if self.dense_cell(v) is Some {
                        let i = (v - self.base) as int;
                        assert(!is_live(self.cells@[i]));
                    } else if self.far@.contains_key(v) {
                        assert(self.far_live().len() == 0);
                        assert(!self.far_live().contains(v));
                        assert(!is_live(self.far@[v]));
                    }
                }
            } else {
                if dense_live(self.cells@) > 0 {
                    let i = choose|i: int| 0 <= i < self.cells@.len() && is_live(self.cells@[i]);
                    let v = (self.base + i) as u32;
                    assert(self.dense_cell(v) is Some);
                    assert(self.holds(v));
                } else {
                    assert(self.far_live().len() > 0);
                    let v = self.far_live().choose();
                    assert(self.far_live().contains(v));
                    assert(self.far@.dom().contains(v) && is_live(self.far@[v]));
                    assert(self.holds(v));
                }
            }
        }
        r
    }

    pub fn trail(&self) -> (r: Trail)
        requires
            self.wf(),
        ensures
            r == self.trail_pos(),
    {
        self.trail
    }

    /// A count that moves whenever a read could give a different answer.
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    fn cell(&self, var: &u32) -> (r: Option<&Cell<V>>)
        requires
            self.wf(),
        ensures
            match r {
                Some(c) => c.slots() == self.slots_of(*var),
                None => self.slots_of(*var).len() == 0,
            },
            r is Some ==> r.unwrap().ok(self.trail),
    {
        if *var >= self.base {
            let at = (*var - self.base) as usize;
            if at < self.cells.len() && self.cells[at].latest.is_some() {
                return Some(&self.cells[at]);
            }
        }
        self.far.get(var)
    }

    pub fn get(&self, var: &u32) -> (r: Option<&V>)
        requires
            self.wf(),
        ensures
            match r {
                Some(v) => self.reading(*var) == Some(*v),
                None => self.reading(*var) is None,
            },
    {
        let cell = self.cell(var)?;
        let latest = cell.latest.as_ref()?;
        if latest.at < self.horizon {
            return latest.value.as_ref();
        }
        let mut at = cell.older.len();
        proof {
            assert(cell.older@.take(at as int) =~= cell.older@);
            assert(cell.slots().drop_last() =~= cell.older@);
        }
        while at > 0
            invariant
                at <= cell.older@.len(),
                cell.ok(self.trail),
                cell.latest == Some(*latest),
                latest.at >= self.horizon,
                read_slots(self.slots_of(*var), self.horizon) == read_slots(
                    cell.older@.take(at as int),
                    self.horizon,
                ),
            decreases at,
        {
            at -= 1;
            proof {
                assert(cell.older@.take(at as int + 1).drop_last() =~= cell.older@.take(at as int));
            }
            if cell.older[at].at < self.horizon {
                return cell.older[at].value.as_ref();
            }
        }
        None
    }

    pub fn contains_key(&self, var: &u32) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.reading(*var) is Some),
    {
        self.get(var).is_some()
    }

    pub fn insert(&mut self, var: u32, value: V)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).write_ensures(*old(self), var, Some(value)),
            forall|v: u32| #[trigger] final(self).taken_val(v) == old(self).taken_val(v),
    {
        self.write(var, Some(value));
    }

    /// Read the table as it stood at trail position `at`, or as it is now for [`Trail::MAX`].
    /// The epoch moves so answers cached under another view are dropped.
    pub fn view(&mut self, at: Trail)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).at_view() == at,
            final(self).trail_pos() == old(self).trail_pos(),
            forall|v: u32, h: Trail| final(self).reading_at(v, h) == old(self).reading_at(v, h),
            final(self).pending() == old(self).pending(),
            final(self).tracking() == old(self).tracking(),
            forall|v: u32| #[trigger] final(self).taken_val(v) == old(self).taken_val(v),
    {
        let ghost before = *self;
        self.epoch = self.epoch.wrapping_add(1);
        self.horizon = at;
        proof {
            assert forall|v: u32| #[trigger] self.reading_at(v, u32::MAX) == before.reading_at(
                v,
                u32::MAX,
            ) by {}
        }
    }

    /// The variables written since the last call, in order. The list grows until it is taken.
    pub fn take_newly_bound(&mut self) -> (list: Vec<u32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            list@ == old(self).pending(),
            final(self).pending() == Seq::<u32>::empty(),
            final(self).tracking() == old(self).tracking(),
            forall|v: u32| #[trigger] final(self).taken_val(v) == old(self).reading_at(v, u32::MAX),
            final(self).trail_pos() == old(self).trail_pos(),
            final(self).at_view() == old(self).at_view(),
            forall|v: u32, h: Trail| final(self).reading_at(v, h) == old(self).reading_at(v, h),
    {
        let list = self.newly_bound.split_off(0);
        let ghost snapshot = *self;
        self.taken = Ghost(|v: u32| snapshot.reading_at(v, u32::MAX));
        proof {
            assert forall|v: u32| #[trigger] self.taken_val(v) == self.reading_at(
                v,
                u32::MAX,
            ) by {
            }
            assert forall|v: u32| #[trigger] self.reading_at(v, u32::MAX) == old(self).reading_at(
                v,
                u32::MAX,
            ) by {}
        }
        list
    }

    /// The trail has room for another write.
    pub proof fn lemma_trail_room(&self)
        requires
            self.wf(),
        ensures
            self.trail_pos() < u32::MAX,
    {
    }

    /// A variable that holds something other than what it held when the writes were last taken
    /// is listed among the pending writes.
    pub proof fn lemma_changed_is_pending(&self, var: u32)
        requires
            self.wf(),
            self.tracking(),
            self.reading_at(var, u32::MAX) != self.taken_val(var),
        ensures
            self.pending().contains(var),
    {
    }

    /// A write read in the present: `var` holds `value` and every other variable is as it was.
    pub proof fn lemma_write_reads(&self, old: Table<V>, var: u32, value: V)
        requires
            old.wf(),
            old.at_view() == u32::MAX,
            self.write_ensures(old, var, Some(value)),
        ensures
            self.reading(var) == Some(value),
            forall|v: u32| v != var ==> #[trigger] self.reading(v) == old.reading(v),
    {
    }

    /// A write of an optional value read in the present.
    pub proof fn lemma_write_reads_opt(&self, old: Table<V>, var: u32, value: Option<V>)
        requires
            old.wf(),
            old.at_view() == u32::MAX,
            self.write_ensures(old, var, value),
        ensures
            self.reading(var) == value,
            forall|v: u32| v != var ==> #[trigger] self.reading(v) == old.reading(v),
    {
    }

    /// A write read in the present: `var` holds `value` and every other variable is as it was.
    pub proof fn lemma_write_reads(&self, old: Table<V>, var: u32, value: V)
        requires
            old.wf(),
            old.at_view() == u32::MAX,
            self.write_ensures(old, var, Some(value)),
        ensures
            self.reading(var) == Some(value),
            forall|v: u32| v != var ==> #[trigger] self.reading(v) == old.reading(v),
    {
    }

    /// A write of an optional value read in the present.
    pub proof fn lemma_write_reads_opt(&self, old: Table<V>, var: u32, value: Option<V>)
        requires
            old.wf(),
            old.at_view() == u32::MAX,
            self.write_ensures(old, var, value),
        ensures
            self.reading(var) == value,
            forall|v: u32| v != var ==> #[trigger] self.reading(v) == old.reading(v),
    {
    }

    /// What a write of `value` to `var` did to the table `old`: it took the next position and
    /// left every read at an earlier position, and every other variable, as it was.
    pub open spec fn write_ensures(&self, old: Table<V>, var: u32, value: Option<V>) -> bool {
        &&& self.trail_pos() == old.trail_pos() + 1
        &&& self.at_view() == old.at_view()
        &&& self.tracking() == old.tracking()
        &&& forall|v: u32, h: Trail| #![trigger self.reading_at(v, h)]
            h <= old.trail_pos() ==> self.reading_at(v, h) == old.reading_at(v, h)
        &&& forall|v: u32, h: Trail| #![trigger self.reading_at(v, h)]
            v != var ==> self.reading_at(v, h) == old.reading_at(v, h)
        &&& forall|h: Trail| #![trigger self.reading_at(var, h)]
            h > old.trail_pos() ==> self.reading_at(var, h) == value
        &&& forall|v: u32| #![trigger self.holds(v)]
            self.holds(v) == if v == var {
                value is Some
            } else {
                old.holds(v)
            }
        &&& self.pending() == if old.tracking() {
            old.pending().push(var)
        } else {
            old.pending()
        }
    }

    /// Extends the dense cells with empty ones, up to and including index `at`.
    fn grow(&mut self, at: usize)
        requires
            old(self).wf(),
            old(self).base + at <= u32::MAX,
        ensures
            final(self).wf(),
            final(self).cells@.len() > at,
            final(self).cells@.len() >= old(self).cells@.len(),
            final(self).epoch == old(self).epoch,
            final(self).base == old(self).base,
            final(self).trail == old(self).trail,
            final(self).live == old(self).live,
            final(self).horizon == old(self).horizon,
            final(self).tracks_newly_bound == old(self).tracks_newly_bound,
            final(self).newly_bound@ == old(self).newly_bound@,
            final(self).taken == old(self).taken,
            final(self).far@ == old(self).far@,
            forall|i: int| 0 <= i < old(self).cells@.len() ==> final(self).cells@[i] == old(self).cells@[i],
            forall|i: int|
                old(self).cells@.len() <= i < final(self).cells@.len() ==> (
                #[trigger] final(self).cells@[i]).latest is None,
    {
        while self.cells.len() <= at
            invariant
                self.wf(),
                self.cells@.len() <= at + 1 || self.cells@.len() == old(self).cells@.len(),
                self.base + at <= u32::MAX,
                self.epoch == old(self).epoch,
                self.base == old(self).base,
                self.trail == old(self).trail,
                self.live == old(self).live,
                self.horizon == old(self).horizon,
                self.tracks_newly_bound == old(self).tracks_newly_bound,
                self.newly_bound@ == old(self).newly_bound@,
                self.taken == old(self).taken,
                self.far@ == old(self).far@,
                old(self).cells@.len() <= self.cells@.len(),
                forall|i: int|
                    0 <= i < old(self).cells@.len() ==> self.cells@[i] == old(self).cells@[i],
                forall|i: int|
                    old(self).cells@.len() <= i < self.cells@.len() ==> (
                    #[trigger] self.cells@[i]).latest is None,
            decreases (at + 1 - self.cells@.len()) as nat,
        {
            let ghost before = *self;
            let empty = Cell::empty();
            proof {
                lemma_dense_live_push(before.cells@, empty);
            }
            self.cells.push(empty);
            proof {
                assert(self.far@ == before.far@);
                assert(self.far_live() =~= before.far_live());
                assert forall|v: u32| self.slots_of(v) == before.slots_of(v) by {
                    if v >= self.base && (v - self.base) < self.cells@.len() {
                        let i = (v - self.base) as int;
                        if i < before.cells@.len() {
                            assert(self.cells@[i] == before.cells@[i]);
                        } else {
                            assert(self.cells@[i].latest is None);
                        }
                    }
                }
                assert forall|v: u32| #[trigger] self.reading_at(v, u32::MAX) == before.reading_at(
                    v,
                    u32::MAX,
                ) by {}
                assert forall|i: int| 0 <= i < self.cells@.len() implies (
                #[trigger] self.cells@[i]).ok(self.trail) by {
                    if i < before.cells@.len() {
                        assert(self.cells@[i] == before.cells@[i]);
                    }
                }
                assert forall|k: u32| self.far@.contains_key(k) implies self.dense_cell(k) is None by {
                    assert(before.wf());
                    assert(before.far@.contains_key(k));
                    assert(before.far@[k].latest is Some);
                    assert(before.dense_cell(k) is None);
                    if k >= self.base && (k - self.base) < self.cells@.len() {
                        let i = (k - self.base) as int;
                        if i < before.cells@.len() {
                            assert(self.cells@[i] == before.cells@[i]);
                        }
                    }
                }
            }
        }
    }

    /// The state of a write after the slot is in place and before the position moves on.
    spec fn written(mid: Table<V>, start: Table<V>, var: u32, slot: Slot<V>, was: bool) -> bool {
        &&& btree_map_inv(&mid.far)
        &&& mid.trail == start.trail
        &&& mid.live == start.live
        &&& mid.horizon == start.horizon
        &&& mid.base + mid.cells@.len() <= 0x1_0000_0000
        &&& mid.far@.dom().len() < u32::MAX
        &&& forall|i: int|
            0 <= i < mid.cells@.len() ==> (#[trigger] mid.cells@[i]).ok((start.trail + 1) as Trail)
        &&& forall|k: u32|
            mid.far@.contains_key(k) ==> {
                &&& (#[trigger] mid.far@[k]).ok((start.trail + 1) as Trail)
                &&& mid.far@[k].latest is Some
                &&& mid.dense_cell(k) is None
            }
        &&& forall|v: u32| #![trigger mid.slots_of(v)]
            mid.slots_of(v) == if v == var {
                start.slots_of(var).push(slot)
            } else {
                start.slots_of(v)
            }
        &&& was == start.holds(var)
        &&& mid.count() == start.count() + (if slot.value is Some {
            1int
        } else {
            0
        }) - (if was {
            1int
        } else {
            0
        })
        &&& was ==> start.count() >= 1
    }

    /// Writes `slot` for `var` into its dense cell, which `at` indexes.
    fn write_dense(&mut self, at: usize, slot: Slot<V>) -> (was_live: bool)
        requires
            old(self).wf(),
            old(self).base + at <= u32::MAX,
            !old(self).far@.contains_key((old(self).base + at) as u32),
            slot.at == old(self).trail,
            old(self).trail < u32::MAX - 1,
        ensures
            Self::written(*final(self), *old(self), (old(self).base + at) as u32, slot, was_live),
            final(self).base == old(self).base,
            final(self).tracks_newly_bound == old(self).tracks_newly_bound,
            final(self).newly_bound@ == old(self).newly_bound@,
            final(self).taken == old(self).taken,
            final(self).epoch == old(self).epoch,
    {
        let ghost start = *self;
        let ghost var = (start.base + at) as u32;
        let ghost written = Slot { at: slot.at, value: slot.value };
        self.grow(at);
        let ghost grown = *self;
        proof {
            assert forall|v: u32| grown.slots_of(v) == start.slots_of(v) by {
                if v >= start.base && (v - start.base) < grown.cells@.len() {
                    let i = (v - start.base) as int;
                    if i < start.cells@.len() {
                        assert(grown.cells@[i] == start.cells@[i]);
                    } else {
                        assert(grown.cells@[i].latest is None);
                    }
                }
            }
            assert(grown.far_live() =~= start.far_live());
        }
        let was_live = self.cells[at].put(slot);
        proof {
            let newcell = self.cells@[at as int];
            assert(self.cells@ == grown.cells@.update(at as int, newcell));
            lemma_dense_live_update(grown.cells@, at as int, newcell);
            assert(self.far@ == grown.far@);
            assert(self.far_live() =~= start.far_live());
            if was_live {
                lemma_dense_live_one(grown.cells@, at as int);
            }
            assert(grown.cells@[at as int].slots() == start.slots_of(var)) by {
                if grown.cells@[at as int].latest is None {
                    assert(grown.cells@[at as int].slots() == Seq::<Slot<V>>::empty());
                    assert(start.slots_of(var) == Seq::<Slot<V>>::empty());
                }
            }
            lemma_push_ok(grown.cells@[at as int], newcell, written, start.trail);
            assert forall|i: int| 0 <= i < self.cells@.len() implies (#[trigger] self.cells@[i]).ok(
                (start.trail + 1) as Trail,
            ) by {
                if i != at as int {
                    assert(self.cells@[i] == grown.cells@[i]);
                    lemma_ok_mono(self.cells@[i], start.trail, (start.trail + 1) as Trail);
                }
            }
            assert forall|k: u32| self.far@.contains_key(k) implies self.far@[k].ok(
                (start.trail + 1) as Trail,
            ) && self.far@[k].latest is Some && self.dense_cell(k) is None by {
                assert(start.far@[k].latest is Some);
                lemma_ok_mono(start.far@[k], start.trail, (start.trail + 1) as Trail);
                if k >= self.base && (k - self.base) < self.cells@.len() {
                    let i = (k - self.base) as int;
                    assert(i != at as int);
                    assert(self.cells@[i] == grown.cells@[i]);
                }
            }
            assert forall|v: u32| self.slots_of(v) == if v == var {
                start.slots_of(var).push(written)
            } else {
                start.slots_of(v)
            } by {
                if v != var && v >= self.base && (v - self.base) < self.cells@.len() {
                    let i = (v - self.base) as int;
                    assert(i != at as int);
                    assert(self.cells@[i] == grown.cells@[i]);
                }
            }
        }
        was_live
    }

    /// Writes `slot` for `var` into the far map.
    fn write_far(&mut self, var: u32, slot: Slot<V>) -> (was_live: bool)
        requires
            old(self).wf(),
            old(self).dense_cell(var) is None,
            slot.at == old(self).trail,
            old(self).trail < u32::MAX - 1,
        ensures
            Self::written(*final(self), *old(self), var, slot, was_live),
            final(self).base == old(self).base,
            final(self).tracks_newly_bound == old(self).tracks_newly_bound,
            final(self).newly_bound@ == old(self).newly_bound@,
            final(self).taken == old(self).taken,
            final(self).epoch == old(self).epoch,
    {
        let ghost start = *self;
        let ghost written = Slot { at: slot.at, value: slot.value };
        check_room(self.far.len() + 1);
        let mut cell = match self.far.remove(&var) {
            Some(c) => c,
            None => Cell::empty(),
        };
        let ghost oldcell = cell;
        let was_live = cell.put(slot);
        let ghost newcell = cell;
        self.far.insert(var, cell);
        proof {
            assert(self.far@ == start.far@.insert(var, newcell));
            lemma_live_keys_insert(start.far@, var, newcell);
            assert(self.cells@ == start.cells@);
            if start.far@.contains_key(var) {
                assert(start.far@[var].latest is Some);
            }
            assert(oldcell.slots() == start.slots_of(var));
            lemma_live_slots(oldcell, start.trail);
            assert(was_live == start.holds(var));
            assert(btree_map_inv(&self.far));
            assert(self.far@.dom().len() < u32::MAX);
            if start.far@.contains_key(var) {
                lemma_live_slots(start.far@[var], start.trail);
                assert(start.far_live().contains(var) == was_live);
            } else {
                assert(!start.far_live().contains(var));
                assert(!was_live);
            }
            lemma_dense_live_bounds(start.cells@);
            if was_live {
                broadcast use vstd::set::lemma_set_contains_len;
                assert(start.far_live().contains(var));
                assert(start.far_live().len() >= 1);
            }
            assert(self.count() == start.count() + (if slot.value is Some { 1int } else { 0 }) - (if was_live { 1int } else { 0 }));
            assert(newcell.slots() == start.slots_of(var).push(written));
            lemma_push_ok(oldcell, newcell, written, start.trail);
            assert forall|k: u32| self.far@.contains_key(k) implies self.far@[k].ok(
                (start.trail + 1) as Trail,
            ) && self.far@[k].latest is Some && self.dense_cell(k) is None by {
                if k != var {
                    assert(start.far@.contains_key(k));
                    assert(start.far@[k].latest is Some);
                    lemma_ok_mono(start.far@[k], start.trail, (start.trail + 1) as Trail);
                }
            }
            assert forall|i: int| 0 <= i < self.cells@.len() implies (#[trigger] self.cells@[i]).ok(
                (start.trail + 1) as Trail,
            ) by {
                lemma_ok_mono(self.cells@[i], start.trail, (start.trail + 1) as Trail);
            }
            assert forall|v: u32| self.slots_of(v) == if v == var {
                start.slots_of(var).push(written)
            } else {
                start.slots_of(v)
            } by {}
        }
        was_live
    }

    fn write(&mut self, var: u32, value: Option<V>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).write_ensures(*old(self), var, value),
            final(self).taken == old(self).taken,
    {
        check_room(self.trail as usize + 1);
        let ghost before = *self;
        self.epoch = self.epoch.wrapping_add(1);
        if self.tracks_newly_bound {
            self.newly_bound.push(var);
        }
        if self.cells.is_empty() && self.far.is_empty() {
            proof {
                self.far@.dom().lemma_len0_is_empty();
                assert(self.far_live() =~= Set::<u32>::empty());
            }
            self.base = var;
        }
        let ghost start = *self;
        proof {
            assert forall|v: u32| start.slots_of(v) == before.slots_of(v) by {
                if start.base != before.base {
                    assert(before.dense_cell(v) is None);
                    assert(start.dense_cell(v) is None);
                    assert(!before.far@.contains_key(v));
                }
            }
            assert forall|v: u32| #[trigger] start.reading_at(v, u32::MAX) == before.reading_at(
                v,
                u32::MAX,
            ) by {}
            assert(start.taken == before.taken);
            assert(before.wf());
            assert(start.newly_bound@ == if before.tracks_newly_bound {
                before.newly_bound@.push(var)
            } else {
                before.newly_bound@
            });
            assert forall|v: u32| start.tracks_newly_bound && #[trigger] start.reading_at(
                v,
                u32::MAX,
            ) != start.taken_val(v) implies start.newly_bound@.contains(v) by {
                assert(before.reading_at(v, u32::MAX) == start.reading_at(v, u32::MAX));
                assert(before.newly_bound@.contains(v));
                let k = choose|k: int| 0 <= k < before.newly_bound@.len() && before.newly_bound@[k] == v;
                assert(start.newly_bound@[k] == v);
            }
            assert(start.wf());
        }
        let slot = Slot { at: self.trail, value };
        let ghost written = Slot { at: self.trail, value };
        let now_live = slot.value.is_some();
        let in_far = self.far.contains_key(&var);
        let mut dense_at = None;
        if !in_far && var >= self.base {
            let at = (var - self.base) as usize;
            match self.cells.len().checked_add(DENSE_REACH) {
                Some(limit) => {
                    if at < limit {
                        dense_at = Some(at);
                    }
                },
                None => {
                    dense_at = Some(at);
                },
            }
        }
        proof {
            if start.far@.contains_key(var) {
                assert(start.far@[var].latest is Some);
            }
        }
        let was_live = match dense_at {
            Some(at) => self.write_dense(at, slot),
            None => self.write_far(var, slot),
        };
        let ghost mid_state = *self;
        proof {
            assert(Self::written(mid_state, start, var, written, was_live));
            lemma_count_bound(start);
        }
        self.live = self.live + (now_live as u64) - (was_live as u64);
        self.trail += 1;
        proof {
            lemma_write_post(before, start, mid_state, *self, var, written, was_live, value);
            assert(self.taken == before.taken);
            assert forall|v: u32| self.tracks_newly_bound && #[trigger] self.reading_at(
                v,
                u32::MAX,
            ) != self.taken_val(v) implies self.newly_bound@.contains(v) by {
                if v == var {
                    assert(self.newly_bound@[before.newly_bound@.len() as int] == var);
                } else {
                    assert(before.reading_at(v, u32::MAX) == self.reading_at(v, u32::MAX));
                    assert(before.newly_bound@.contains(v));
                    let k = choose|k: int| 0 <= k < before.newly_bound@.len() && before.newly_bound@[k] == v;
                    assert(self.newly_bound@[k] == v);
                }
            }
            assert(self.wf());
        }
    }
}

proof fn lemma_count_bound<V>(t: Table<V>)
    requires
        t.wf(),
    ensures
        0 <= t.count() <= 0x2_0000_0000,
{
    lemma_dense_live_bounds(t.cells@);
    t.far_live_bound();
}

proof fn lemma_write_post<V>(
    before: Table<V>,
    start: Table<V>,
    mid: Table<V>,
    fin: Table<V>,
    var: u32,
    slot: Slot<V>,
    was: bool,
    value: Option<V>,
)
    requires
        Table::written(mid, start, var, slot, was),
        forall|v: u32| start.slots_of(v) == before.slots_of(v),
        slot.at == before.trail,
        slot.value == value,
        start.trail == before.trail,
        start.horizon == before.horizon,
        before.trail < u32::MAX - 1,
        fin.cells@ == mid.cells@,
        fin.far@ == mid.far@,
        fin.base == mid.base,
        fin.trail == mid.trail + 1,
        fin.horizon == before.horizon,
        fin.tracks_newly_bound == before.tracks_newly_bound,
        fin.newly_bound@ == if before.tracks_newly_bound {
            before.newly_bound@.push(var)
        } else {
            before.newly_bound@
        },
    ensures
        fin.write_ensures(before, var, value),
{
    assert forall|v: u32| fin.slots_of(v) == mid.slots_of(v) by {}
    assert forall|v: u32, h: Trail| #![trigger fin.reading_at(v, h)]
        h <= before.trail_pos() implies fin.reading_at(v, h) == before.reading_at(v, h) by {
        if v == var {
            lemma_read_push(before.slots_of(var), slot, h);
        }
    }
    assert forall|v: u32, h: Trail| #![trigger fin.reading_at(v, h)]
        v != var implies fin.reading_at(v, h) == before.reading_at(v, h) by {}
    assert forall|h: Trail| #![trigger fin.reading_at(var, h)]
        h > before.trail_pos() implies fin.reading_at(var, h) == value by {
        lemma_read_push(before.slots_of(var), slot, h);
    }
    assert forall|v: u32| #![trigger fin.holds(v)]
        fin.holds(v) == if v == var {
            value is Some
        } else {
            before.holds(v)
        } by {
        if v == var {
            assert(fin.slots_of(var) == before.slots_of(var).push(slot));
        }
    }
}

impl<V: Clone> Table<V> {
    /// Take the variable's value out, returning it. An absent variable writes nothing.
    pub fn remove(&mut self, var: &u32) -> (r: Option<V>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            match r {
                Some(c) => {
                    &&& old(self).reading(*var) is Some
                    &&& cloned(old(self).reading(*var).unwrap(), c)
                    &&& final(self).write_ensures(*old(self), *var, None)
                },
                None => old(self).reading(*var) is None && *final(self) == *old(self),
            },
    {
        let value = self.get(var)?.clone();
        self.write(*var, None);
        Some(value)
    }
}

} // verus!

impl<V> Default for Table<V> {
    fn default() -> Self {
        Table::new()
    }
}

impl<V> Table<V> {
    /// The variables with a value: the dense ones in increasing order, then the rest.
    pub fn iter(&self) -> impl Iterator<Item = (u32, &V)> {
        let dense = (0..self.cells.len())
            .filter(|at| self.cells[*at].latest.is_some())
            .map(|at| self.base + at as u32);
        dense
            .chain(self.far.keys().copied())
            .filter_map(|var| Some((var, self.get(&var)?)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_table_as_it_stood() {
        let mut table = Table::default();
        table.insert(3, 'a');
        let mark = table.trail();
        table.insert(3, 'b');
        table.insert(5, 'c');
        assert_eq!(table.get(&3), Some(&'b'));
        table.view(mark);
        assert_eq!(table.get(&3), Some(&'a'));
        assert_eq!(table.get(&5), None);
        table.view(0);
        assert_eq!(table.get(&3), None);
        table.view(Trail::MAX);
        assert_eq!(table.iter().collect::<Vec<_>>(), [(3, &'b'), (5, &'c')]);
    }

    #[test]
    fn removal_is_an_absence_on_the_trail() {
        let mut table = Table::default();
        table.insert(1, 10);
        let before = table.trail();
        assert_eq!(table.remove(&1), Some(10));
        assert_eq!(table.remove(&1), None);
        assert_eq!(table.trail(), before + 1);
        assert!(!table.contains_key(&1));
        table.view(before);
        assert_eq!(table.get(&1), Some(&10));
    }

    #[test]
    fn a_huge_variable_does_not_allocate_a_huge_vector() {
        let mut table = Table::default();
        table.insert(2, 'a');
        table.insert(u32::MAX, 'b');
        table.insert(u32::MAX - 1, 'c');
        assert_eq!(table.get(&(u32::MAX - 1)), Some(&'c'));
        assert_eq!(table.get(&u32::MAX), Some(&'b'));
        assert_eq!(table.get(&0), None);
        assert_eq!(table.iter().count(), 3);
    }

    #[test]
    fn a_write_below_the_first_variable_is_kept() {
        let mut table = Table::default();
        table.insert(4, 'a');
        table.insert(1, 'b');
        assert_eq!(table.get(&1), Some(&'b'));
        assert_eq!(table.get(&4), Some(&'a'));
        assert_eq!(table.iter().count(), 2);
    }

    #[test]
    fn a_far_variable_stays_found_when_the_dense_cells_grow_over_it() {
        let mut table = Table::default();
        table.insert(5000, 'x');
        table.insert(10000, 'a');
        table.insert(9000, 'b');
        table.insert(10050, 'c');
        assert_eq!(table.get(&10000), Some(&'a'));
        table.insert(10000, 'd');
        assert_eq!(table.get(&10000), Some(&'d'));
        assert_eq!(table.iter().count(), 4);
        assert_eq!(table.remove(&10000), Some('d'));
        assert_eq!(table.iter().count(), 3);
    }

    #[test]
    fn newly_bound_lists_writes_once() {
        let mut table = Table::default();
        table.insert(2, ());
        table.insert(7, ());
        assert_eq!(table.take_newly_bound(), [2, 7]);
        assert!(table.take_newly_bound().is_empty());
    }

    #[test]
    fn is_empty_follows_values_not_writes() {
        let mut table = Table::default();
        assert!(table.is_empty());
        table.insert(1, 'a');
        table.insert(1, 'b');
        assert!(!table.is_empty());
        table.remove(&1);
        assert!(table.is_empty());
    }

    #[test]
    fn an_untracked_table_lists_no_writes() {
        let mut table = Table::untracked();
        table.insert(2, ());
        assert!(table.take_newly_bound().is_empty());
        assert!(table.contains_key(&2));
    }

    #[test]
    fn the_epoch_moves_with_writes_and_views() {
        let mut table = Table::default();
        let start = table.epoch();
        table.insert(0, ());
        let written = table.epoch();
        table.view(0);
        assert!(start < written && written < table.epoch());
    }
}
