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
        decreases row,
    {
        broadcast use group_table;

        match self.node(row).clone() {
            Node::Ext(l2, u, rest) => {
                if l2 < l {
                    let x = self.insert_entry(l, p, t, rest)?;
                    self.intern(Node::Ext(l2, u, x))
                } else {
                    self.put_entry(l, p, t, row)
                }
            },
            Node::Maybe(l2, q, u, rest) => {
                if l2 < l {
                    let x = self.insert_entry(l, p, t, rest)?;
                    self.intern(Node::Maybe(l2, q, u, x))
                } else {
                    self.put_entry(l, p, t, row)
                }
            },
            _ => self.put_entry(l, p, t, row),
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

    /// `canon_row`.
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
            Node::Ext(l, t, rest) => {
                let x = self.canon(t)?;
                let y = self.canon_row(rest)?;
                self.insert_entry(l, None, x, y)?
            },
            Node::Maybe(l, p, t, rest) => {
                let q = self.canon(p)?;
                let x = self.canon(t)?;
                let y = self.canon_row(rest)?;
                proof {
                    lemma_node(self.nodes@, q);
                }
                if matches!(self.node(q), Node::Unit) {
                    self.insert_entry(l, None, x, y)?
                } else {
                    self.insert_entry(l, Some(q), x, y)?
                }
            },
            _ => i,
        };
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
        }
        self.keep_canon(i, r);
        Ok(r)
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
