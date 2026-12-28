//! Equality, the canonical form, `teq`, normal forms and the method receiver, over numbers.

use super::*;
use crate::env::*;

verus! {

pub open spec fn nf_ft(d: spec::Denv) -> spec_fn(u32, spec::STyp) -> spec::STyp {
    |b: u32, t: spec::STyp| spec::nf_typ(d, t)
}

pub open spec fn nf_fr(d: spec::Denv) -> spec_fn(u32, spec::SRow) -> spec::SRow {
    |b: u32, r: spec::SRow| spec::nf_row(d, r)
}

/// Whether `ins` goes past a row's head to put an entry labelled `l`.
spec fn passes(node: Node, l: nat) -> bool {
    match node {
        Node::Ext(l2, _, _) => l2 < l,
        Node::Maybe(l2, _, _, _) => l2 < l,
        _ => false,
    }
}

/// Frame `k` of the walk of `ins`: an entry it passes, whose rest is the next frame's node, or
/// `at` under the last.
spec fn pass(tab: Table, l: nat, frames: Seq<u32>, at: u32, k: int) -> bool {
    let node = frames[k];
    let next = if k + 1 < frames.len() {
        frames[k + 1]
    } else {
        at
    };
    &&& tab.is_row(node)
    &&& passes(tab.nodes@[node as int], l)
    &&& match tab.nodes@[node as int] {
        Node::Ext(_, _, rest) => rest == next,
        Node::Maybe(_, _, _, rest) => rest == next,
        _ => false,
    }
}

spec fn passed(tab: Table, l: nat, frames: Seq<u32>, at: u32) -> bool {
    forall|k: int| 0 <= k < frames.len() ==> #[trigger] pass(tab, l, frames, at, k)
}

proof fn lemma_passed_grown(old: Table, new: Table, l: nat, frames: Seq<u32>, at: u32)
    requires
        old.wf(),
        new.wf(),
        new.grows(&old),
        passed(old, l, frames, at),
    ensures
        passed(new, l, frames, at),
{
    broadcast use group_table;

    assert forall|k: int| 0 <= k < frames.len() implies #[trigger] pass(new, l, frames, at, k) by {
        assert(pass(old, l, frames, at, k));
        let node = frames[k];
        assert(new.nodes@[node as int] == old.nodes@[node as int]);
    }
}

proof fn lemma_passed_push(tab: Table, l: nat, frames: Seq<u32>, at: u32, next: u32)
    requires
        passed(tab, l, frames, at),
        pass(tab, l, seq![at], next, 0),
    ensures
        passed(tab, l, frames.push(at), next),
{
    let more = frames.push(at);
    assert forall|k: int| 0 <= k < more.len() implies #[trigger] pass(tab, l, more, next, k) by {
        if k < frames.len() {
            assert(pass(tab, l, frames, at, k));
        }
    }
}

proof fn lemma_passed_pop(tab: Table, l: nat, frames: Seq<u32>, at: u32)
    requires
        frames.len() > 0,
        passed(tab, l, frames, at),
    ensures
        passed(tab, l, frames.drop_last(), frames.last()),
{
    let fewer = frames.drop_last();
    assert forall|k: int| 0 <= k < fewer.len() implies #[trigger] pass(
        tab,
        l,
        fewer,
        frames.last(),
        k,
    ) by {
        assert(pass(tab, l, frames, at, k));
    }
}

/// Frame `k` of the walk down a row to its canonical form: a node, the presence and type its
/// entry is put back with, and as its rest the next frame's node, or `at` under the last.
spec fn canon_frame(tab: Table, frames: Seq<(u32, Option<u32>, u32)>, at: u32, k: int) -> bool {
    let (node, presence, x) = frames[k];
    let next = if k + 1 < frames.len() {
        frames[k + 1].0
    } else {
        at
    };
    &&& tab.is_row(node)
    &&& tab.is_typ(x)
    &&& match tab.nodes@[node as int] {
        Node::Ext(_, t, rest) => {
            &&& rest == next
            &&& presence is None
            &&& tab.typ(x) == spec::canon_typ(tab.typ(t))
        },
        Node::Maybe(_, p, t, rest) => {
            &&& rest == next
            &&& tab.typ(x) == spec::canon_typ(tab.typ(t))
            &&& match presence {
                None => spec::is_unit(spec::canon_typ(tab.typ(p))),
                Some(q) => {
                    &&& !spec::is_unit(spec::canon_typ(tab.typ(p)))
                    &&& tab.is_typ(q)
                    &&& tab.typ(q) == spec::canon_typ(tab.typ(p))
                },
            }
        },
        _ => false,
    }
}

spec fn canons(tab: Table, frames: Seq<(u32, Option<u32>, u32)>, at: u32) -> bool {
    forall|k: int| 0 <= k < frames.len() ==> #[trigger] canon_frame(tab, frames, at, k)
}

proof fn lemma_canons_grown(
    old: Table,
    new: Table,
    frames: Seq<(u32, Option<u32>, u32)>,
    at: u32,
)
    requires
        old.wf(),
        new.wf(),
        new.grows(&old),
        canons(old, frames, at),
    ensures
        canons(new, frames, at),
{
    broadcast use group_table;

    assert forall|k: int| 0 <= k < frames.len() implies #[trigger] canon_frame(new, frames, at, k) by {
        assert(canon_frame(old, frames, at, k));
        let (node, presence, x) = frames[k];
        lemma_node(old.nodes@, node);
        assert(new.nodes@[node as int] == old.nodes@[node as int]);
        assert(new.nodes@[x as int] == old.nodes@[x as int]);
        if let Some(q) = presence {
            assert(new.nodes@[q as int] == old.nodes@[q as int]);
        }
    }
}

proof fn lemma_canons_push(
    tab: Table,
    frames: Seq<(u32, Option<u32>, u32)>,
    at: u32,
    presence: Option<u32>,
    x: u32,
    next: u32,
)
    requires
        canons(tab, frames, at),
        canon_frame(tab, seq![(at, presence, x)], next, 0),
    ensures
        canons(tab, frames.push((at, presence, x)), next),
{
    let more = frames.push((at, presence, x));
    assert forall|k: int| 0 <= k < more.len() implies #[trigger] canon_frame(tab, more, next, k) by {
        if k < frames.len() {
            assert(canon_frame(tab, frames, at, k));
        }
    }
}

proof fn lemma_canons_pop(tab: Table, frames: Seq<(u32, Option<u32>, u32)>, at: u32)
    requires
        frames.len() > 0,
        canons(tab, frames, at),
    ensures
        canons(tab, frames.drop_last(), frames.last().0),
{
    let fewer = frames.drop_last();
    assert forall|k: int| 0 <= k < fewer.len() implies #[trigger] canon_frame(
        tab,
        fewer,
        frames.last().0,
        k,
    ) by {
        assert(canon_frame(tab, frames, at, k));
    }
}

impl Table {
    /// Whether the two numbers stand for one type. Equal numbers do; two that differ are
    /// compared part by part, which interning makes a walk down one path.
    pub fn same(&self, a: Id, b: Id) -> (r: bool)
        requires
            self.wf(),
            self.is_typ(a),
            self.is_typ(b),
        ensures
            r == (self.typ(a) == self.typ(b)),
        decreases a,
    {
        if a == b {
            return true;
        }
        match (self.node(a), self.node(b)) {
            (Node::Int, Node::Int) | (Node::Float, Node::Float) | (Node::Bool, Node::Bool) | (
                Node::Unit,
                Node::Unit,
            ) | (Node::String, Node::String) => true,
            (Node::Var(x), Node::Var(y)) => *x == *y,
            (Node::Bvar(x), Node::Bvar(y)) => *x == *y,
            (Node::Arrow(x, y), Node::Arrow(u, v)) => self.same(*x, *u) && self.same(*y, *v),
            (Node::Record(x), Node::Record(y)) => self.same_row(*x, *y),
            (Node::Mu(x), Node::Mu(y)) => self.same(*x, *y),
            (Node::Grp(w, x), Node::Grp(v, y)) => w.same(v) && self.same(*x, *y),
            _ => false,
        }
    }

    pub fn same_row(&self, a: Id, b: Id) -> (r: bool)
        requires
            self.wf(),
            self.is_row(a),
            self.is_row(b),
        ensures
            r == (self.row(a) == self.row(b)),
        decreases a,
    {
        if a == b {
            return true;
        }
        match (self.node(a), self.node(b)) {
            (Node::Empty, Node::Empty) => true,
            (Node::RowVar(x), Node::RowVar(y)) => *x == *y,
            (Node::Ext(l, t, rest), Node::Ext(m, u, more)) => *l == *m && self.same(*t, *u)
                && self.same_row(*rest, *more),
            (Node::Maybe(l, p, t, rest), Node::Maybe(m, q, u, more)) => *l == *m && self.same(
                *p,
                *q,
            ) && self.same(*t, *u) && self.same_row(*rest, *more),
            _ => false,
        }
    }

    fn keep_canon(&mut self, a: Id, v: Id)
        requires
            old(self).wf(),
            rewritten(
                old(self).nodes@,
                a,
                v,
                |t: spec::STyp| spec::canon_typ(t),
                |r: spec::SRow| spec::canon_row(r),
            ),
        ensures
            final(self).wf(),
            final(self).nodes@ == old(self).nodes@,
    {
        self.canon.put(a, 0, v);
        proof {
            let n = self.nodes@;
            assert forall|x: u32, y: u32, z: u32| #[trigger] self.canon.has(x, y, z) implies rewritten(
                n,
                x,
                z,
                |t: spec::STyp| canon_ft()(y, t),
                |r: spec::SRow| canon_fr()(y, r),
            ) by {
                if !old(self).canon.has(x, y, z) {
                    assert(x == a && z == v);
                }
            }
        }
    }

    /// `canon_typ`.
    pub fn canon(&mut self, i: Id) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(i),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::canon_typ(
                old(self).typ(i),
            ),
        decreases i,
    {
        broadcast use group_table;

        if let Some(known) = self.canon.get(i, 0) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    i,
                    known,
                    |t: spec::STyp| canon_ft()(0, t),
                    |r: spec::SRow| canon_fr()(0, r),
                ));
            }
            return Ok(known);
        }
        let ghost before = self.nodes@;
        let r = match self.node(i).clone() {
            Node::Arrow(a, b) => {
                let x = self.canon(a)?;
                let y = self.canon(b)?;
                self.intern(Node::Arrow(x, y))?
            },
            Node::Record(a) => {
                let x = self.canon_row(a)?;
                self.intern(Node::Record(x))?
            },
            Node::Mu(a) => {
                let x = self.canon(a)?;
                self.intern(Node::Mu(x))?
            },
            Node::Grp(w, a) => {
                let x = self.canon(a)?;
                self.intern(Node::Grp(w, x))?
            },
            _ => i,
        };
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
        }
        self.keep_canon(i, r);
        Ok(r)
    }

    /// `ins`: the entry `l`, with presence `p` when it has one, put into `row` in label order.
    fn insert_entry(&mut self, l: Label, p: Option<Id>, t: Id, row: Id) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(t),
            old(self).is_row(row),
            p is Some ==> old(self).is_typ(p->Some_0),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0) == spec::ins(
                old(self).entry(l, p, t),
                old(self).row(row),
            ),
    {
        broadcast use group_table;

        let ghost e = self.entry(l, p, t);
        let ghost start = self.row(row);
        let mut frames: Vec<Id> = Vec::new();
        let mut at = row;
        while self.passes(l, at)
            invariant
                *self == *old(self),
                self.wf(),
                self.is_row(at),
                passed(*self, l as nat, frames@, at),
                frames.len() == 0 ==> at == row,
                frames.len() > 0 ==> frames@[0] == row,
            decreases at,
        {
            broadcast use group_table;

            let rest = match *self.node(at) {
                Node::Ext(_, _, rest) => rest,
                Node::Maybe(_, _, _, rest) => rest,
                _ => return full(),
            };
            proof {
                lemma_node(self.nodes@, at);
                lemma_passed_push(*self, l as nat, frames@, at, rest);
            }
            frames.push(at);
            at = rest;
        }
        let ghost mid = *self;
        let put = self.put_entry(l, p, t, at);
        proof {
            lemma_passed_grown(mid, *self, l as nat, frames@, at);
        }
        let mut out = put?;
        let ghost mut under = at;
        while !frames.is_empty()
            invariant
                self.wf(),
                self.grows(old(self)),
                old(self).wf(),
                old(self).is_typ(t),
                p is Some ==> old(self).is_typ(p->Some_0),
                e == old(self).entry(l, p, t),
                spec::entry_label(e) == l as nat,
                self.is_row(under),
                self.is_row(out),
                self.row(out) == spec::ins(e, self.row(under)),
                passed(*self, l as nat, frames@, under),
                frames.len() > 0 ==> frames@[0] == row,
                frames.len() == 0 ==> under == row,
            ensures
                frames.len() == 0,
            decreases frames.len(),
        {
            broadcast use group_table;

            let ghost before = *self;
            let ghost held = frames@;
            let Some(node) = frames.pop() else {
                break;
            };
            proof {
                assert(before.is_row(out));
                assert(pass(before, l as nat, held, under, held.len() - 1));
                lemma_node(before.nodes@, node);
            }
            let joined = match *self.node(node) {
                Node::Ext(l2, u, _) => self.intern(Node::Ext(l2, u, out)),
                Node::Maybe(l2, q, u, _) => self.intern(Node::Maybe(l2, q, u, out)),
                _ => full(),
            };
            let joined = joined?;
            proof {
                lemma_passed_grown(before, *self, l as nat, held, under);
                lemma_passed_pop(*self, l as nat, held, under);
                assert(self.nodes@[node as int] == before.nodes@[node as int]);
                assert(self.nodes@[under as int] == before.nodes@[under as int]);
                assert(self.nodes@[out as int] == before.nodes@[out as int]);
                lemma_node(self.nodes@, node);
                assert(self.row(joined) == spec::ins(e, self.row(node)));
            }
            out = joined;
            proof {
                under = node;
            }
        }
        Ok(out)
    }

    /// Whether `ins` puts an entry labelled `l` somewhere past the first entry of `at`.
    fn passes(&self, l: Label, at: Id) -> (r: bool)
        requires
            self.wf(),
            self.is_row(at),
        ensures
            r == passes(self.nodes@[at as int], l as nat),
            !r ==> forall|e: spec::Entry|
                spec::entry_label(e) == l as nat ==> #[trigger] spec::ins(e, self.row(at))
                    == spec::entry_row(e, self.row(at)),
    {
        proof {
            broadcast use group_table;

            lemma_node(self.nodes@, at);
        }
        match *self.node(at) {
            Node::Ext(l2, _, _) => l2 < l,
            Node::Maybe(l2, _, _, _) => l2 < l,
            _ => false,
        }
    }

    pub open spec fn entry(&self, l: Label, p: Option<Id>, t: Id) -> spec::Entry {
        match p {
            Some(p) => spec::Entry::Maybe(l as nat, self.typ(p), self.typ(t)),
            None => spec::Entry::Ext(l as nat, self.typ(t)),
        }
    }

    fn put_entry(&mut self, l: Label, p: Option<Id>, t: Id, row: Id) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(t),
            old(self).is_row(row),
            p is Some ==> old(self).is_typ(p->Some_0),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0) == spec::entry_row(
                old(self).entry(l, p, t),
                old(self).row(row),
            ),
    {
        match p {
            Some(p) => self.intern(Node::Maybe(l, p, t, row)),
            None => self.intern(Node::Ext(l, t, row)),
        }
    }

    /// `canon_row`. A group of functions is a row with an entry for each, so the walk loops down
    /// the rests.
    pub fn canon_row(&mut self, i: Id) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_row(i),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0) == spec::canon_row(
                old(self).row(i),
            ),
        decreases i,
    {
        broadcast use group_table;

        let mut frames: Vec<(Id, Option<Id>, Id)> = Vec::new();
        let mut at = i;
        let mut end = self.canon_row_end(at);
        while end.is_none()
            invariant
                self.wf(),
                self.grows(old(self)),
                self.is_row(at),
                canons(*self, frames@, at),
                at <= i,
                frames.len() == 0 ==> at == i,
                frames.len() > 0 ==> frames@[0].0 == i,
                match end {
                    Some(e) => self.is_row(e) && self.row(e) == spec::canon_row(self.row(at)),
                    None => self.nodes@[at as int] is Ext || self.nodes@[at as int] is Maybe,
                },
            decreases at, (if end is None { 1nat } else { 0nat }),
        {
            broadcast use group_table;

            let ghost before = *self;
            let ghost held = frames@;
            proof {
                lemma_node(self.nodes@, at);
            }
            let (presence, x, rest) = match *self.node(at) {
                Node::Ext(_, t, rest) => {
                    let x = self.canon(t)?;
                    (None, x, rest)
                },
                Node::Maybe(_, p, t, rest) => {
                    let q = self.canon(p)?;
                    let ghost mid = *self;
                    let x = self.canon(t)?;
                    proof {
                        assert(self.nodes@[q as int] == mid.nodes@[q as int]);
                        assert(before.nodes@[t as int] == mid.nodes@[t as int]);
                        lemma_node(self.nodes@, q);
                    }
                    if matches!(self.node(q), Node::Unit) {
                        (None, x, rest)
                    } else {
                        (Some(q), x, rest)
                    }
                },
                _ => return full(),
            };
            proof {
                lemma_canons_grown(before, *self, held, at);
                assert(self.nodes@[at as int] == before.nodes@[at as int]);
                lemma_canons_push(*self, held, at, presence, x, rest);
            }
            frames.push((at, presence, x));
            at = rest;
            let ghost mid = *self;
            end = self.canon_row_end(at);
            proof {
                lemma_canons_grown(mid, *self, frames@, at);
            }
        }
        let Some(mut out) = end else {
            return full();
        };
        let ghost mut under = at;
        while !frames.is_empty()
            invariant
                self.wf(),
                self.grows(old(self)),
                self.is_row(under),
                self.is_row(out),
                self.row(out) == spec::canon_row(self.row(under)),
                canons(*self, frames@, under),
                frames.len() > 0 ==> frames@[0].0 == i,
                frames.len() == 0 ==> under == i,
            ensures
                frames.len() == 0,
            decreases frames.len(),
        {
            broadcast use group_table;

            let ghost before = *self;
            let ghost held = frames@;
            let Some((node, presence, x)) = frames.pop() else {
                break;
            };
            proof {
                assert(before.is_row(out));
                assert(canon_frame(before, held, under, held.len() - 1));
                lemma_node(before.nodes@, node);
            }
            let l = match *self.node(node) {
                Node::Ext(l, _, _) => l,
                Node::Maybe(l, _, _, _) => l,
                _ => return full(),
            };
            let joined = self.insert_entry(l, presence, x, out)?;
            proof {
                lemma_canons_grown(before, *self, held, under);
                lemma_canons_pop(*self, held, under);
                assert(self.nodes@[node as int] == before.nodes@[node as int]);
                assert(self.nodes@[under as int] == before.nodes@[under as int]);
                lemma_node(self.nodes@, node);
                assert(self.row(joined) == spec::canon_row(self.row(node)));
            }
            let ghost unkept = *self;
            self.keep_canon(node, joined);
            proof {
                lemma_canons_grown(unkept, *self, frames@, node);
            }
            out = joined;
            proof {
                under = node;
            }
        }
        Ok(out)
    }

    /// What the walk down a row makes of `at` when it goes no further.
    fn canon_row_end(&mut self, at: Id) -> (r: Option<Id>)
        requires
            old(self).wf(),
            old(self).is_row(at),
        ensures
            final(self).wf(),
            final(self).nodes@ == old(self).nodes@,
            match r {
                Some(end) => final(self).is_row(end) && final(self).row(end) == spec::canon_row(
                    old(self).row(at),
                ),
                None => old(self).nodes@[at as int] is Ext || old(self).nodes@[at as int] is Maybe,
            },
    {
        broadcast use group_table;

        if let Some(known) = self.canon.get(at, 0) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    at,
                    known,
                    |t: spec::STyp| canon_ft()(0, t),
                    |r: spec::SRow| canon_fr()(0, r),
                ));
            }
            return Some(known);
        }
        proof {
            lemma_node(self.nodes@, at);
        }
        if matches!(self.node(at), Node::Ext(..) | Node::Maybe(..)) {
            return None;
        }
        self.keep_canon(at, at);
        Some(at)
    }

    /// `teq`.
    pub fn teq(&mut self, a: Id, b: Id) -> (r: Res<bool>)
        requires
            old(self).wf(),
            old(self).is_typ(a),
            old(self).is_typ(b),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> r->Ok_0 == spec::teq(old(self).typ(a), old(self).typ(b)),
    {
        broadcast use group_table;

        if self.same(a, b) {
            return Ok(true);
        }
        let x = self.canon(a)?;
        let y = self.canon(b)?;
        Ok(self.same(x, y))
    }

    /// `nf_typ`; `memo` holds this `d`'s answers.
    pub(super) fn nf(&mut self, d: &Denv, i: Id, memo: &mut PairMap) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(i),
            memo_ok(*old(memo), old(self).nodes@, nf_ft(d@), nf_fr(d@)),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, nf_ft(d@), nf_fr(d@)),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::nf_typ(
                d@,
                old(self).typ(i),
            ),
        decreases i,
    {
        broadcast use group_table;

        if !self.meta(i).absent {
            return Ok(i);
        }
        if let Some(known) = memo.get(i, 0) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    i,
                    known,
                    |t: spec::STyp| nf_ft(d@)(0, t),
                    |r: spec::SRow| nf_fr(d@)(0, r),
                ));
            }
            return Ok(known);
        }
        let ghost before = self.nodes@;
        let ghost m0 = *memo;
        let r = match self.node(i).clone() {
            Node::Arrow(a, b) => {
                let x = self.nf(d, a, memo)?;
                let y = self.nf(d, b, memo)?;
                self.intern(Node::Arrow(x, y))
            },
            Node::Record(a) => {
                let x = self.nf_row(d, a, memo)?;
                self.intern(Node::Record(x))
            },
            Node::Grp(w, a) => {
                let x = self.nf(d, a, memo)?;
                self.intern(Node::Grp(w, x))
            },
            _ => Ok(i),
        };
        let ghost mid = self.nodes@;
        proof {
            lemma_memo_extends(*memo, self.nodes@, self.nodes@, nf_ft(d@), nf_fr(d@));
        }
        let r = r?;
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
        }
        if !self.is_leaf(i) {
            let ghost prior = *memo;
            memo.put(i, 0, r);
            proof {
                lemma_kept(prior, *memo, self.nodes@, i, 0, r, nf_ft(d@), nf_fr(d@));
            }
        }
        Ok(r)
    }

    fn nf_row(&mut self, d: &Denv, i: Id, memo: &mut PairMap) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_row(i),
            memo_ok(*old(memo), old(self).nodes@, nf_ft(d@), nf_fr(d@)),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, nf_ft(d@), nf_fr(d@)),
            r is Ok ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0) == spec::nf_row(
                d@,
                old(self).row(i),
            ),
        decreases i,
    {
        broadcast use group_table;

        if !self.meta(i).absent {
            return Ok(i);
        }
        if let Some(known) = memo.get(i, 0) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    i,
                    known,
                    |t: spec::STyp| nf_ft(d@)(0, t),
                    |r: spec::SRow| nf_fr(d@)(0, r),
                ));
            }
            return Ok(known);
        }
        let ghost before = self.nodes@;
        let r = match self.node(i).clone() {
            Node::Ext(l, t, rest) => {
                let x = self.nf(d, t, memo)?;
                let ghost mid = self.nodes@;
                let y = self.nf_row(d, rest, memo)?;
                self.intern(Node::Ext(l, x, y))?
            },
            Node::Maybe(l, p, t, rest) => {
                let y = self.nf_row(d, rest, memo)?;
                proof {
                    lemma_node(self.nodes@, p);
                }
                if matches!(self.node(p), Node::Bool) && self.rlacks_d(d, l, y) {
                    y
                } else {
                    let q = self.nf(d, p, memo)?;
                    let x = self.nf(d, t, memo)?;
                    self.intern(Node::Maybe(l, q, x, y))?
                }
            },
            _ => i,
        };
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
        }
        if !self.is_leaf(i) {
            let ghost prior = *memo;
            memo.put(i, 0, r);
            proof {
                lemma_kept(prior, *memo, self.nodes@, i, 0, r, nf_ft(d@), nf_fr(d@));
            }
        }
        Ok(r)
    }

    /// `teqD D a b`.
    pub fn teq_d(&mut self, d: &Denv, a: Id, b: Id) -> (r: Res<bool>)
        requires
            old(self).wf(),
            old(self).is_typ(a),
            old(self).is_typ(b),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> r->Ok_0 == spec::teq_d(d@, old(self).typ(a), old(self).typ(b)),
    {
        broadcast use group_table;

        let mut memo = PairMap::new();
        let x = self.nf(d, a, &mut memo)?;
        let y = self.nf(d, b, &mut memo)?;
        self.teq(x, y)
    }

    /// Whether the parameter `a` is the record of the row `rs`, as written or unrolled once.
    fn receives(&mut self, a: Id, rs: Id) -> (r: Res<bool>)
        requires
            old(self).wf(),
            old(self).is_typ(a),
            old(self).is_row(rs),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r == Ok::<bool, CertError>(true) ==> spec::receives(
                old(self).typ(a),
                old(self).row(rs),
            ),
    {
        broadcast use group_table;

        let shared = self.intern(Node::Record(rs))?;
        match self.node(a).clone() {
            Node::Mu(_) => {
                let unrolled = self.unroll(a)?;
                self.teq(unrolled, shared)
            },
            _ => self.teq(a, shared),
        }
    }

    /// `unroll_receiver`: `t` is a function from the receiver after at most `fuel` unrollings of a
    /// leading `mu`. Unrolling the parameter takes no fuel.
    pub fn meth_receiver(&mut self, fuel: u32, t: Id, rs: Id) -> (r: Res<bool>)
        requires
            old(self).wf(),
            old(self).is_typ(t),
            old(self).is_row(rs),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r == Ok::<bool, CertError>(true) ==> spec::unroll_receiver(
                fuel as nat,
                old(self).typ(t),
                old(self).row(rs),
            ),
    {
        broadcast use group_table;

        let ghost start = self.typ(t);
        let ghost row = self.row(rs);
        let ghost first = *self;
        let mut cur = t;
        let mut n = fuel;
        loop
            invariant
                self.wf(),
                self.grows(&first),
                self.is_typ(cur),
                self.is_row(rs),
                self.row(rs) == row,
                spec::unroll_receiver(n as nat, self.typ(cur), row) ==> spec::unroll_receiver(
                    fuel as nat,
                    start,
                    row,
                ),
                start == first.typ(t),
                row == first.row(rs),
                first == *old(self),
            decreases n,
        {
            broadcast use group_table;

            match self.node(cur).clone() {
                Node::Arrow(a, _) => return self.receives(a, rs),
                Node::Mu(_) => {
                    if n == 0 {
                        return Ok(false);
                    }
                    let next = self.unroll(cur)?;
                    cur = next;
                    n -= 1;
                },
                _ => return Ok(false),
            }
        }
    }
}

/// One more right answer keeps every answer right.
pub(super) proof fn lemma_kept(
    old: PairMap,
    new: PairMap,
    n: Seq<Node>,
    a: u32,
    b: u32,
    v: u32,
    ft: spec_fn(u32, spec::STyp) -> spec::STyp,
    fr: spec_fn(u32, spec::SRow) -> spec::SRow,
)
    requires
        memo_ok(old, n, ft, fr),
        forall|x: u32, y: u32, z: u32| #[trigger]
            new.has(x, y, z) <==> old.has(x, y, z) || (x == a && y == b && z == v),
        rewritten(n, a, v, |t: spec::STyp| ft(b, t), |r: spec::SRow| fr(b, r)),
    ensures
        memo_ok(new, n, ft, fr),
{
    assert forall|x: u32, y: u32, z: u32| #[trigger] new.has(x, y, z) implies rewritten(
        n,
        x,
        z,
        |t: spec::STyp| ft(y, t),
        |r: spec::SRow| fr(y, r),
    ) by {
        if !old.has(x, y, z) {
            assert(x == a && y == b && z == v);
        }
    }
}

} // verus!
