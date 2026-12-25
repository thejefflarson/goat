//! Row removal and extension, and the types a tag group builds.

use super::*;
#[cfg(verus_keep_ghost)]
use crate::env::tag_fits;

verus! {

/// The numbers `v` read as types of the table `n`.
pub open spec fn typs(n: Seq<Node>, v: Seq<u32>) -> Seq<spec::STyp> {
    Seq::new(v.len(), |i: int| spec::dec_typ(n, v[i] as nat))
}

pub open spec fn typs_ok(n: Seq<Node>, v: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < v.len() ==> typ_ok(n, #[trigger] v[i])
}

pub proof fn lemma_typs_extends(old: Seq<Node>, new: Seq<Node>, v: Seq<u32>)
    requires
        extends(old, new),
        typs_ok(old, v),
    ensures
        typs_ok(new, v),
        typs(new, v) == typs(old, v),
{
    broadcast use group_table;

    assert forall|i: int| 0 <= i < v.len() implies typ_ok(new, #[trigger] v[i]) by {
        assert(typ_ok(old, v[i]));
        assert(new[v[i] as int] == old[v[i] as int]);
    }
    assert(typs(new, v) =~= typs(old, v)) by {
        assert forall|i: int| 0 <= i < v.len() implies typs(new, v)[i] == typs(old, v)[i] by {
            assert(typ_ok(old, v[i]));
        }
    }
}

impl Table {
    /// `rm l R T R'`: the first field `l` of `R` is `T`, and `R'` is `R` without it. A `Maybe`
    /// entry is a present `l` only when its presence is `Unit`.
    pub fn rm(&mut self, l: Label, i: Id) -> (x: Res<Option<(Id, Id)>>)
        requires
            old(self).wf(),
            old(self).is_row(i),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            match x {
                Ok(Some((t, rest))) => final(self).is_typ(t) && final(self).is_row(rest)
                    && spec::rmf(l as nat, old(self).row(i)) == Some(
                    (final(self).typ(t), final(self).row(rest)),
                ),
                _ => true,
            },
        decreases i,
    {
        broadcast use group_table;

        match self.node(i).clone() {
            Node::Ext(l2, t, rest) => {
                if l == l2 {
                    Ok(Some((t, rest)))
                } else {
                    match self.rm(l, rest)? {
                        Some((t0, r0)) => {
                            let kept = self.intern(Node::Ext(l2, t, r0))?;
                            Ok(Some((t0, kept)))
                        },
                        None => Ok(None),
                    }
                }
            },
            Node::Maybe(l2, p, t, rest) => {
                if l == l2 {
                    proof {
                        lemma_node(self.nodes@, p);
                    }
                    if matches!(self.node(p), Node::Unit) {
                        Ok(Some((t, rest)))
                    } else {
                        Ok(None)
                    }
                } else {
                    match self.rm(l, rest)? {
                        Some((t0, r0)) => {
                            let kept = self.intern(Node::Maybe(l2, p, t, r0))?;
                            Ok(Some((t0, kept)))
                        },
                        None => Ok(None),
                    }
                }
            },
            _ => Ok(None),
        }
    }

    /// The row with `rt` for its empty tail (`row_tail_with`).
    pub fn row_tail_with(&mut self, i: Id, rt: Id) -> (x: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_row(i),
            old(self).is_row(rt),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            x is Ok ==> final(self).is_row(x->Ok_0) && final(self).row(x->Ok_0)
                == spec::row_tail_with(old(self).row(i), old(self).row(rt)),
        decreases i,
    {
        broadcast use group_table;

        match self.node(i).clone() {
            Node::Empty => Ok(rt),
            Node::Ext(l, t, rest) => {
                let tail = self.row_tail_with(rest, rt)?;
                self.intern(Node::Ext(l, t, tail))
            },
            Node::Maybe(l, p, t, rest) => {
                let tail = self.row_tail_with(rest, rt)?;
                self.intern(Node::Maybe(l, p, t, tail))
            },
            _ => Ok(i),
        }
    }

    /// `spine Ts`: `(T0) -> (T1) -> ... -> Unit`.
    pub fn spine(&mut self, ts: &Vec<Id>) -> (r: Res<Id>)
        requires
            old(self).wf(),
            typs_ok(old(self).nodes@, ts@),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::spine(
                typs(old(self).nodes@, ts@),
            ),
    {
        broadcast use group_table;

        let ghost all = typs(self.nodes@, ts@);
        let ghost first = *self;
        let mut r = self.intern(Node::Unit)?;
        let mut i = ts.len();
        proof {
            assert(all.skip(i as int) =~= Seq::<spec::STyp>::empty());
        }
        while i > 0
            invariant
                i <= ts.len(),
                self.wf(),
                self.grows(&first),
                first == *old(self),
                all == typs(first.nodes@, ts@),
                typs_ok(first.nodes@, ts@),
                self.is_typ(r),
                self.typ(r) == spec::spine(all.skip(i as int)),
            decreases i,
        {
            broadcast use group_table;

            i -= 1;
            proof {
                let s = all.skip(i as int);
                assert(s.drop_first() =~= all.skip(i as int + 1));
                lemma_typs_extends(first.nodes@, self.nodes@, ts@);
                assert(typ_ok(self.nodes@, ts@[i as int]));
                assert(s[0] == typs(self.nodes@, ts@)[i as int]);
            }
            r = self.intern(Node::Arrow(ts[i], r))?;
        }
        proof {
            assert(all.skip(0) =~= all);
        }
        Ok(r)
    }

    fn slot_ty(&mut self, w: &Group, ts: &Vec<Id>, c: u32) -> (r: Res<Id>)
        requires
            old(self).wf(),
            typs_ok(old(self).nodes@, ts@),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::slot_ty(
                (**w)@,
                typs(old(self).nodes@, ts@),
                c as nat,
            ),
    {
        broadcast use group_table;

        match c {
            0 => {
                let spine = self.spine(ts)?;
                self.intern(Node::Grp(std::sync::Arc::clone(w), spine))
            },
            1 => self.intern(Node::Int),
            2 => self.intern(Node::Float),
            3 => self.intern(Node::Bool),
            4 => self.intern(Node::Unit),
            5 => self.intern(Node::String),
            _ => {
                let k = (c - 6) as usize;
                if k < ts.len() {
                    assert(typ_ok(self.nodes@, ts@[k as int]));
                    Ok(ts[k])
                } else {
                    self.intern(Node::Unit)
                }
            },
        }
    }

    /// The slots `cs[j..]` as a closed row labelled by position.
    fn slots_from(&mut self, w: &Group, ts: &Vec<Id>, cs: &Vec<u32>, j: usize) -> (r: Res<Id>)
        requires
            old(self).wf(),
            typs_ok(old(self).nodes@, ts@),
            j <= cs.len() <= u32::MAX,
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0) == spec::slots_row(
                (**w)@,
                typs(old(self).nodes@, ts@),
                j as nat,
                slots_view(cs@).skip(j as int),
            ),
        decreases cs.len() - j,
    {
        broadcast use group_table;

        if j == cs.len() {
            proof {
                assert(slots_view(cs@).skip(j as int) =~= Seq::<nat>::empty());
            }
            return self.intern(Node::Empty);
        }
        let ghost first = self.nodes@;
        let rest = self.slots_from(w, ts, cs, j + 1)?;
        proof {
            lemma_typs_extends(first, self.nodes@, ts@);
            let s = slots_view(cs@).skip(j as int);
            assert(s.drop_first() =~= slots_view(cs@).skip(j as int + 1));
            assert(s[0] == cs@[j as int] as nat);
        }
        let ghost mid = self.nodes@;
        let slot = self.slot_ty(w, ts, cs[j])?;
        self.intern(Node::Ext(j as u32, slot, rest))
    }

    /// The payload type of tag `tg` of `w` at the parameters `ts`: `Unit` for a bare tag,
    /// otherwise the closed record of its slots labelled by position; a tag outside the group
    /// has `Unit`.
    pub fn tag_payload(&mut self, w: &Group, ts: &Vec<Id>, tg: u32) -> (r: Res<Id>)
        requires
            old(self).wf(),
            typs_ok(old(self).nodes@, ts@),
            tag_fits(**w, tg),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0)
                == spec::tag_payload((**w)@, typs(old(self).nodes@, ts@), tg as nat),
    {
        broadcast use group_table;

        if (tg as usize) < w.tags.len() {
            let cs = &w.tags[tg as usize];
            if cs.is_empty() {
                self.intern(Node::Unit)
            } else {
                proof {
                    assert(slots_view(cs@).skip(0) =~= slots_view(cs@));
                }
                let row = self.slots_from(w, ts, cs, 0)?;
                self.intern(Node::Record(row))
            }
        } else {
            self.intern(Node::Unit)
        }
    }
}

} // verus!
