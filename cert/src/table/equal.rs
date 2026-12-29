//! Equality with every recursive type unrolled where need be (`geq_conv_eq`), decided over a set
//! of assumed pairs that ends `checked` (`proofs/Calculus/ConvEqCheck.v`).

#[cfg(verus_keep_ghost)]
use super::conv::{nf_fr, nf_ft};
#[cfg(verus_keep_ghost)]
use super::groups::{keyed, lemma_keyed_teq};
use super::*;
use crate::env::Denv;

#[cfg(verus_keep_ghost)]
type Pairs = Seq<(spec::STyp, spec::STyp)>;
#[cfg(not(verus_keep_ghost))]
type Pairs = ();

verus! {

/// What one walk has assumed. It is made for one `D` and dropped with its answer, so no pair
/// assumed at one `D`, or on a walk that failed, is read by another.
struct Walk {
    /// The assumed pairs, by number.
    seen: PairMap,
    /// The normal forms at this walk's `D`.
    normal: PairMap,
    pairs: Ghost<Pairs>,
}

impl Walk {
    spec fn ok(&self, d: spec::Denv, n: Seq<Node>) -> bool {
        &&& memo_ok(self.normal, n, nf_ft(d), nf_fr(d))
        &&& forall|a: u32, b: u32, v: u32| #[trigger]
            self.seen.has(a, b, v) ==> a < n.len() && b < n.len() && self.pairs@.contains(
                (spec::dec_typ(n, a as nat), spec::dec_typ(n, b as nat)),
            )
    }
}

/// `to` is `from` and then pairs whose heads match, given all of `to`.
spec fn closes(
    d: spec::Denv,
    from: Seq<(spec::STyp, spec::STyp)>,
    to: Seq<(spec::STyp, spec::STyp)>,
) -> bool {
    &&& prefix(from, to)
    &&& forall|i: int| from.len() <= i < to.len() ==> spec::heads_match(d, to, #[trigger] to[i])
}

spec fn prefix(from: Seq<(spec::STyp, spec::STyp)>, to: Seq<(spec::STyp, spec::STyp)>) -> bool {
    &&& from.len() <= to.len()
    &&& forall|i: int| 0 <= i < from.len() ==> #[trigger] to[i] == from[i]
}

proof fn lemma_contains_grows(
    from: Seq<(spec::STyp, spec::STyp)>,
    to: Seq<(spec::STyp, spec::STyp)>,
)
    requires
        prefix(from, to),
    ensures
        forall|p: (spec::STyp, spec::STyp)| #[trigger] from.contains(p) ==> to.contains(p),
{
    assert forall|p: (spec::STyp, spec::STyp)| #[trigger] from.contains(p) implies to.contains(p) by {
        let i = choose|i: int| 0 <= i < from.len() && from[i] == p;
        assert(to[i] == p);
    }
}

proof fn lemma_row_pw_grows(
    d: spec::Denv,
    from: Seq<(spec::STyp, spec::STyp)>,
    to: Seq<(spec::STyp, spec::STyp)>,
    r: spec::SRow,
    s: spec::SRow,
)
    requires
        prefix(from, to),
        spec::row_pw(d, from, r, s),
    ensures
        spec::row_pw(d, to, r, s),
    decreases r,
{
    lemma_contains_grows(from, to);
    match (r, s) {
        (spec::SRow::Ext(_, _, more), spec::SRow::Ext(_, _, other)) => {
            lemma_row_pw_grows(d, from, to, *more, *other);
        },
        (spec::SRow::Maybe(_, _, _, more), spec::SRow::Maybe(_, _, _, other)) => {
            lemma_row_pw_grows(d, from, to, *more, *other);
        },
        _ => {},
    }
}

proof fn lemma_hmatch_grows(
    d: spec::Denv,
    from: Seq<(spec::STyp, spec::STyp)>,
    to: Seq<(spec::STyp, spec::STyp)>,
    x: spec::STyp,
    y: spec::STyp,
)
    requires
        prefix(from, to),
        spec::hmatch(d, from, x, y),
    ensures
        spec::hmatch(d, to, x, y),
{
    lemma_contains_grows(from, to);
    match (x, y) {
        (spec::STyp::Record(r), spec::STyp::Record(s)) => {
            lemma_row_pw_grows(d, from, to, *r, *s);
        },
        _ => {},
    }
}

proof fn lemma_closes_trans(
    d: spec::Denv,
    a: Seq<(spec::STyp, spec::STyp)>,
    b: Seq<(spec::STyp, spec::STyp)>,
    c: Seq<(spec::STyp, spec::STyp)>,
)
    requires
        closes(d, a, b),
        closes(d, b, c),
    ensures
        closes(d, a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
        assert(b[i] == a[i]);
        assert(c[i] == b[i]);
    }
    assert forall|i: int| a.len() <= i < c.len() implies spec::heads_match(d, c, #[trigger] c[i]) by {
        if i < b.len() {
            assert(c[i] == b[i]);
            assert(spec::heads_match(d, b, b[i]));
            let (h, k) = choose|h: spec::STyp, k: spec::STyp| #[trigger]
                spec::heads(b[i], h, k) && spec::hmatch(
                    d,
                    b,
                    spec::canon_head(d, h),
                    spec::canon_head(d, k),
                );
            lemma_hmatch_grows(d, b, c, spec::canon_head(d, h), spec::canon_head(d, k));
            assert(spec::heads(c[i], h, k));
        }
    }
}

proof fn lemma_walk_extends(walk: Walk, d: spec::Denv, old: Seq<Node>, new: Seq<Node>)
    requires
        extends(old, new),
        walk.ok(d, old),
    ensures
        walk.ok(d, new),
{
    broadcast use group_table;

    lemma_memo_extends(walk.normal, old, new, nf_ft(d), nf_fr(d));
    assert forall|a: u32, b: u32, v: u32| #[trigger] walk.seen.has(a, b, v) implies a < new.len()
        && b < new.len() && walk.pairs@.contains(
        (spec::dec_typ(new, a as nat), spec::dec_typ(new, b as nat)),
    ) by {
        assert(new[a as int] == old[a as int]);
        assert(new[b as int] == old[b as int]);
    }
}

impl Table {
    /// Whether `a` and `b` are records seen to differ only in the order of their fields, which
    /// makes them `teqD`. `false` says nothing.
    fn reorders(&mut self, _d: &Denv, a: Id, b: Id) -> (r: bool)
        requires
            old(self).wf(),
            old(self).is_typ(a),
            old(self).is_typ(b),
        ensures
            final(self).wf(),
            final(self).nodes@ == old(self).nodes@,
            r ==> spec::teq_d(_d@, old(self).typ(a), old(self).typ(b)),
    {
        broadcast use group_table;

        if a == b {
            return false;
        }
        proof {
            lemma_node(self.nodes@, a);
            lemma_node(self.nodes@, b);
        }
        let &Node::Record(r) = self.node(a) else {
            return false;
        };
        let &Node::Record(s) = self.node(b) else {
            return false;
        };
        if !self.same_fields(r, s) {
            return false;
        }
        proof {
            let m = choose|m: Map<nat, spec::STyp>|
                #[trigger] keyed(self.row(r), m) && keyed(self.row(s), m);
            lemma_keyed_teq(_d@, self.row(r), self.row(s), m);
        }
        true
    }

    /// Whether `a` and `b` are `teqD`, or equal by a set of pairs that is `checked`.
    pub fn converts(&mut self, d: &Denv, a: Id, b: Id) -> (r: Res<bool>)
        requires
            old(self).wf(),
            old(self).is_typ(a),
            old(self).is_typ(b),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r == Ok::<bool, CertError>(true) ==> spec::converts(
                d@,
                old(self).typ(a),
                old(self).typ(b),
            ),
    {
        broadcast use group_table;

        let ghost start = self.nodes@;
        if self.reorders(d, a, b) || self.teq_d(d, a, b)? {
            assert(spec::checked(d@, Seq::empty()) && spec::agree(
                d@,
                Seq::empty(),
                self.typ(a),
                self.typ(b),
            ));
            return Ok(true);
        }
        let mut walk = Walk {
            seen: PairMap::new(),
            normal: PairMap::new(),
            pairs: Ghost(Seq::empty()),
        };
        assert(self.nodes@[a as int] == start[a as int]);
        assert(self.nodes@[b as int] == start[b as int]);
        // Each level assumes a pair not yet assumed, and a table lists at most `u32::MAX` nodes,
        // so the fuel is only the walk's proof of termination. Running out refuses.
        let r = self.equal_under(d, a, b, &mut walk, u64::MAX)?;
        if r {
            proof {
                let v = walk.pairs@;
                assert forall|i: int| 0 <= i < v.len() implies spec::heads_match(
                    d@,
                    v,
                    #[trigger] v[i],
                ) by {}
                assert(spec::checked(d@, v));
            }
        }
        Ok(r)
    }

    /// `t` unrolled through at most `k` leading `mu`s, when what is left is not one.
    fn unroll_to_head(&mut self, t: Id, k: u32) -> (r: Res<Option<Id>>)
        requires
            old(self).wf(),
            old(self).is_typ(t),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok && r->Ok_0 is Some ==> final(self).is_typ(r->Ok_0->Some_0) && spec::hnf(
                old(self).typ(t),
                final(self).typ(r->Ok_0->Some_0),
            ),
        decreases k,
    {
        broadcast use group_table;

        let ghost whole = self.typ(t);
        match self.node(t) {
            Node::Mu(_) => {
                if k == 0 {
                    return Ok(None);
                }
                let next = self.unroll(t)?;
                let ghost opened = self.typ(next);
                let r = self.unroll_to_head(next, k - 1)?;
                proof {
                    if let Some(h) = r {
                        let m = choose|m: nat| spec::hnf_in(m, opened, self.typ(h));
                        assert(spec::hnf_in(m + 1, whole, self.typ(h)));
                    }
                }
                Ok(r)
            },
            _ => {
                assert(spec::hnf_in(0, whole, whole));
                Ok(Some(t))
            },
        }
    }

    /// The head of `t`, or `None` when it has none: under its `mu`s is one of their own
    /// variables, so unrolling never ends.
    fn head(&mut self, t: Id) -> (r: Res<Option<Id>>)
        requires
            old(self).wf(),
            old(self).is_typ(t),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok && r->Ok_0 is Some ==> final(self).is_typ(r->Ok_0->Some_0) && spec::hnf(
                old(self).typ(t),
                final(self).typ(r->Ok_0->Some_0),
            ),
    {
        let mut under = t;
        let mut mus: u32 = 0;
        loop
            invariant
                self.wf(),
                self.nodes@ == old(self).nodes@,
                self.is_typ(under),
                under <= t,
                mus <= t - under,
            decreases under,
        {
            match self.node(under) {
                Node::Mu(b) => {
                    under = *b;
                    mus += 1;
                },
                Node::Bvar(_) => return Ok(None),
                _ => break ,
            }
        }
        self.unroll_to_head(t, mus)
    }

    /// `t`'s head as it is compared (`canon_head`).
    fn canon_head(&mut self, d: &Denv, t: Id, walk: &mut Walk) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(t),
            old(walk).ok(d@, old(self).nodes@),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            final(walk).ok(d@, final(self).nodes@),
            final(walk).pairs == old(walk).pairs,
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::canon_head(
                d@,
                old(self).typ(t),
            ),
    {
        broadcast use group_table;

        let ghost before = *walk;
        let ghost start = self.nodes@;
        let normal = self.nf(d, t, &mut walk.normal);
        proof {
            assert forall|a: u32, b: u32, v: u32| #[trigger] walk.seen.has(a, b, v) implies a
                < self.nodes@.len() && b < self.nodes@.len() && walk.pairs@.contains(
                (spec::dec_typ(self.nodes@, a as nat), spec::dec_typ(self.nodes@, b as nat)),
            ) by {
                assert(before.seen.has(a, b, v));
                assert(self.nodes@[a as int] == start[a as int]);
                assert(self.nodes@[b as int] == start[b as int]);
            }
        }
        let normal = normal?;
        let ghost mid = self.nodes@;
        let r = self.canon(normal);
        proof {
            lemma_walk_extends(*walk, d@, mid, self.nodes@);
        }
        r
    }

    /// Whether `a` and `b` agree under the walk's pairs, once it has assumed what it must.
    fn equal_under(&mut self, d: &Denv, a: Id, b: Id, walk: &mut Walk, fuel: u64) -> (r: Res<bool>)
        requires
            old(self).wf(),
            old(self).is_typ(a),
            old(self).is_typ(b),
            old(walk).ok(d@, old(self).nodes@),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            final(walk).ok(d@, final(self).nodes@),
            prefix(old(walk).pairs@, final(walk).pairs@),
            r == Ok::<bool, CertError>(true) ==> closes(d@, old(walk).pairs@, final(walk).pairs@)
                && spec::agree(d@, final(walk).pairs@, old(self).typ(a), old(self).typ(b)),
        decreases fuel, 1nat, 0nat,
    {
        broadcast use group_table;

        let ghost first = self.nodes@;
        let ghost pa = self.typ(a);
        let ghost pb = self.typ(b);
        let ghost v0 = walk.pairs@;
        if a == b {
            return Ok(true);
        }
        if walk.seen.get(a, b).is_some() {
            return Ok(true);
        }
        let x = self.head(a)?;
        proof {
            lemma_walk_extends(*walk, d@, first, self.nodes@);
            assert(self.nodes@[b as int] == first[b as int]);
        }
        let ghost mid = self.nodes@;
        let y = self.head(b)?;
        proof {
            lemma_walk_extends(*walk, d@, mid, self.nodes@);
        }
        let (Some(x), Some(y)) = (x, y) else {
            return Ok(false);
        };
        if fuel == 0 {
            return Ok(false);
        }
        let ghost hx = spec::dec_typ(mid, x as nat);
        let ghost hy = self.typ(y);
        proof {
            assert(self.nodes@[x as int] == mid[x as int]);
            assert(self.nodes@[a as int] == first[a as int]);
            assert(self.nodes@[b as int] == first[b as int]);
        }
        let ghost before = *walk;
        walk.pairs = Ghost(v0.push((pa, pb)));
        walk.seen.put(a, b, 0);
        let ghost v1 = walk.pairs@;
        proof {
            assert(v1[v0.len() as int] == (pa, pb));
            assert(prefix(v0, v1));
            lemma_contains_grows(v0, v1);
            assert forall|i: u32, j: u32, v: u32| #[trigger] walk.seen.has(i, j, v) implies i
                < self.nodes@.len() && j < self.nodes@.len() && v1.contains(
                (spec::dec_typ(self.nodes@, i as nat), spec::dec_typ(self.nodes@, j as nat)),
            ) by {
                if !before.seen.has(i, j, v) {
                    assert(i == a && j == b);
                }
            }
        }
        let ghost m1 = self.nodes@;
        let cx = self.canon_head(d, x, walk)?;
        let ghost m2 = self.nodes@;
        proof {
            assert(m2[y as int] == m1[y as int]);
        }
        let cy = self.canon_head(d, y, walk)?;
        proof {
            assert(self.nodes@[cx as int] == m2[cx as int]);
        }
        let same = self.heads_under(d, cx, cy, walk, fuel - 1)?;
        proof {
            let v2 = walk.pairs@;
            assert forall|i: int| 0 <= i < v0.len() implies #[trigger] v2[i] == v0[i] by {
                assert(v1[i] == v0[i]);
                assert(v2[i] == v1[i]);
            }
        }
        if same {
            proof {
                let v2 = walk.pairs@;
                lemma_contains_grows(v1, v2);
                assert(v2[v0.len() as int] == v1[v0.len() as int]);
                assert(spec::heads((pa, pb), hx, hy));
                assert(spec::heads_match(d@, v2, (pa, pb)));
                assert forall|i: int| v0.len() <= i < v2.len() implies spec::heads_match(
                    d@,
                    v2,
                    #[trigger] v2[i],
                ) by {
                    if i == v0.len() {
                    } else {
                        assert(v1.len() <= i);
                    }
                }
                assert(v2.contains((pa, pb)));
            }
        }
        Ok(same)
    }

    /// Whether the two rows match entry for entry.
    fn rows_under(&mut self, d: &Denv, r: Id, s: Id, walk: &mut Walk, fuel: u64) -> (out: Res<bool>)
        requires
            old(self).wf(),
            old(self).is_row(r),
            old(self).is_row(s),
            old(walk).ok(d@, old(self).nodes@),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            final(walk).ok(d@, final(self).nodes@),
            prefix(old(walk).pairs@, final(walk).pairs@),
            out == Ok::<bool, CertError>(true) ==> closes(d@, old(walk).pairs@, final(walk).pairs@)
                && spec::row_pw(d@, final(walk).pairs@, old(self).row(r), old(self).row(s)),
        decreases fuel, 2nat, r,
    {
        broadcast use group_table;

        let ghost first = self.nodes@;
        let ghost v0 = walk.pairs@;
        match (self.node(r).clone(), self.node(s).clone()) {
            (Node::Empty, Node::Empty) => Ok(true),
            (Node::RowVar(x), Node::RowVar(y)) => Ok(x == y),
            (Node::Ext(l, t, more), Node::Ext(m, u, other)) => {
                if l != m || !(more < r) {
                    return Ok(false);
                }
                if !self.equal_under(d, t, u, walk, fuel)? {
                    return Ok(false);
                }
                let ghost v1 = walk.pairs@;
                proof {
                    assert(self.nodes@[more as int] == first[more as int]);
                    assert(self.nodes@[other as int] == first[other as int]);
                }
                let rest = self.rows_under(d, more, other, walk, fuel)?;
                proof {
                    let v2 = walk.pairs@;
                    lemma_contains_grows(v1, v2);
                    if rest {
                        lemma_closes_trans(d@, v0, v1, v2);
                    }
                    assert forall|i: int| 0 <= i < v0.len() implies #[trigger] v2[i] == v0[i] by {
                        assert(v1[i] == v0[i]);
                        assert(v2[i] == v1[i]);
                    }
                }
                Ok(rest)
            },
            (Node::Maybe(l, p, t, more), Node::Maybe(m, q, u, other)) => {
                if l != m || !(more < r) {
                    return Ok(false);
                }
                if !self.equal_under(d, p, q, walk, fuel)? {
                    return Ok(false);
                }
                let ghost v1 = walk.pairs@;
                proof {
                    assert(self.nodes@[t as int] == first[t as int]);
                    assert(self.nodes@[u as int] == first[u as int]);
                }
                let ghost mid = self.nodes@;
                let field = self.equal_under(d, t, u, walk, fuel)?;
                let ghost v2 = walk.pairs@;
                if !field {
                    proof {
                        assert forall|i: int| 0 <= i < v0.len() implies #[trigger] v2[i] == v0[i] by {
                            assert(v1[i] == v0[i]);
                            assert(v2[i] == v1[i]);
                        }
                    }
                    return Ok(false);
                }
                proof {
                    lemma_closes_trans(d@, v0, v1, v2);
                    assert(self.nodes@[more as int] == first[more as int]);
                    assert(self.nodes@[other as int] == first[other as int]);
                }
                let rest = self.rows_under(d, more, other, walk, fuel)?;
                proof {
                    let v3 = walk.pairs@;
                    assert forall|i: int| 0 <= i < v1.len() implies #[trigger] v3[i] == v1[i] by {
                        assert(v2[i] == v1[i]);
                        assert(v3[i] == v2[i]);
                    }
                    lemma_contains_grows(v1, v3);
                    lemma_contains_grows(v2, v3);
                    if rest {
                        lemma_closes_trans(d@, v0, v2, v3);
                    }
                    assert forall|i: int| 0 <= i < v0.len() implies #[trigger] v3[i] == v0[i] by {
                        assert(v2[i] == v0[i]);
                        assert(v3[i] == v2[i]);
                    }
                }
                Ok(rest)
            },
            _ => Ok(false),
        }
    }

    /// Whether the two canonical heads match (`hmatch`).
    fn heads_under(&mut self, d: &Denv, x: Id, y: Id, walk: &mut Walk, fuel: u64) -> (out: Res<
        bool,
    >)
        requires
            old(self).wf(),
            old(self).is_typ(x),
            old(self).is_typ(y),
            old(walk).ok(d@, old(self).nodes@),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            final(walk).ok(d@, final(self).nodes@),
            prefix(old(walk).pairs@, final(walk).pairs@),
            out == Ok::<bool, CertError>(true) ==> closes(d@, old(walk).pairs@, final(walk).pairs@)
                && spec::hmatch(d@, final(walk).pairs@, old(self).typ(x), old(self).typ(y)),
        decreases fuel, 3nat, 0nat,
    {
        broadcast use group_table;

        let ghost first = self.nodes@;
        let ghost v0 = walk.pairs@;
        match (self.node(x).clone(), self.node(y).clone()) {
            (Node::Int, Node::Int) | (Node::Float, Node::Float) | (Node::Bool, Node::Bool) | (
                Node::Unit,
                Node::Unit,
            ) | (Node::String, Node::String) => Ok(true),
            (Node::Var(a), Node::Var(b)) => Ok(a == b),
            (Node::Bvar(a), Node::Bvar(b)) => Ok(a == b),
            (Node::Arrow(a, b), Node::Arrow(c, e)) => {
                if !self.equal_under(d, a, c, walk, fuel)? {
                    return Ok(false);
                }
                let ghost v1 = walk.pairs@;
                proof {
                    assert(self.nodes@[b as int] == first[b as int]);
                    assert(self.nodes@[e as int] == first[e as int]);
                }
                let result = self.equal_under(d, b, e, walk, fuel)?;
                proof {
                    let v2 = walk.pairs@;
                    lemma_contains_grows(v1, v2);
                    if result {
                        lemma_closes_trans(d@, v0, v1, v2);
                    }
                    assert forall|i: int| 0 <= i < v0.len() implies #[trigger] v2[i] == v0[i] by {
                        assert(v1[i] == v0[i]);
                        assert(v2[i] == v1[i]);
                    }
                }
                Ok(result)
            },
            (Node::Grp(w, a), Node::Grp(v, b)) => {
                if !w.same(&v) {
                    return Ok(false);
                }
                self.equal_under(d, a, b, walk, fuel)
            },
            (Node::Record(r), Node::Record(s)) => self.rows_under(d, r, s, walk, fuel),
            _ => Ok(false),
        }
    }
}

} // verus!
