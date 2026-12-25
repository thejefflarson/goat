//! Opening, instantiation, guardedness and free variables, over numbers. A part an operation
//! cannot change is passed by, and each part is visited once.

#[cfg(verus_keep_ghost)]
use super::conv::lemma_kept;
use super::*;
use crate::check::{first_row, first_typ};
use crate::trusted::*;
use std::collections::BTreeSet;

verus! {

pub open spec fn open_ft(u: spec::STyp) -> spec_fn(u32, spec::STyp) -> spec::STyp {
    |k: u32, t: spec::STyp| spec::open_typ(k as nat, u, t)
}

pub open spec fn open_fr(u: spec::STyp) -> spec_fn(u32, spec::SRow) -> spec::SRow {
    |k: u32, r: spec::SRow| spec::open_row(k as nat, u, r)
}

/// The instantiation `cs` of numbers, read over the table `n`.
pub open spec fn insts(n: Seq<Node>, cs: Seq<(u32, u32)>) -> Seq<(nat, spec::STyp)> {
    Seq::new(cs.len(), |i: int| (cs[i].0 as nat, spec::dec_typ(n, cs[i].1 as nat)))
}

pub open spec fn rinsts(n: Seq<Node>, cr: Seq<(u32, u32)>) -> Seq<(nat, spec::SRow)> {
    Seq::new(cr.len(), |i: int| (cr[i].0 as nat, spec::dec_row(n, cr[i].1 as nat)))
}

pub open spec fn insts_ok(n: Seq<Node>, cs: Seq<(u32, u32)>) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> typ_ok(n, #[trigger] cs[i].1)
}

pub open spec fn rinsts_ok(n: Seq<Node>, cr: Seq<(u32, u32)>) -> bool {
    forall|i: int| 0 <= i < cr.len() ==> row_ok(n, #[trigger] cr[i].1)
}

pub proof fn lemma_insts_extends(
    old: Seq<Node>,
    new: Seq<Node>,
    cs: Seq<(u32, u32)>,
    cr: Seq<(u32, u32)>,
)
    requires
        extends(old, new),
        insts_ok(old, cs),
        rinsts_ok(old, cr),
    ensures
        insts_ok(new, cs),
        rinsts_ok(new, cr),
        insts(new, cs) == insts(old, cs),
        rinsts(new, cr) == rinsts(old, cr),
{
    broadcast use group_table;

    assert forall|i: int| 0 <= i < cs.len() implies typ_ok(new, #[trigger] cs[i].1) by {
        assert(typ_ok(old, cs[i].1));
        assert(new[cs[i].1 as int] == old[cs[i].1 as int]);
    }
    assert forall|i: int| 0 <= i < cr.len() implies row_ok(new, #[trigger] cr[i].1) by {
        assert(row_ok(old, cr[i].1));
        assert(new[cr[i].1 as int] == old[cr[i].1 as int]);
    }
    assert(insts(new, cs) =~= insts(old, cs)) by {
        assert forall|i: int| 0 <= i < cs.len() implies insts(new, cs)[i] == insts(old, cs)[i] by {
            assert(typ_ok(old, cs[i].1));
        }
    }
    assert(rinsts(new, cr) =~= rinsts(old, cr)) by {
        assert forall|i: int| 0 <= i < cr.len() implies rinsts(new, cr)[i] == rinsts(old, cr)[i] by {
            assert(row_ok(old, cr[i].1));
        }
    }
}

/// Opening a type with no index from `k` on changes nothing.
pub proof fn lemma_open_closed(k: nat, u: spec::STyp, t: spec::STyp)
    requires
        spec::lct(k, t),
    ensures
        spec::open_typ(k, u, t) == t,
    decreases t,
{
    match t {
        spec::STyp::Arrow(a, b) => {
            lemma_open_closed(k, u, *a);
            lemma_open_closed(k, u, *b);
        },
        spec::STyp::Record(r) => lemma_open_row_closed(k, u, *r),
        spec::STyp::Mu(b) => lemma_open_closed(k + 1, u, *b),
        spec::STyp::Grp(_, a) => lemma_open_closed(k, u, *a),
        _ => {},
    }
}

pub proof fn lemma_open_row_closed(k: nat, u: spec::STyp, r: spec::SRow)
    requires
        spec::lcr(k, r),
    ensures
        spec::open_row(k, u, r) == r,
    decreases r,
{
    match r {
        spec::SRow::Ext(_, t, rest) => {
            lemma_open_closed(k, u, *t);
            lemma_open_row_closed(k, u, *rest);
        },
        spec::SRow::Maybe(_, p, t, rest) => {
            lemma_open_closed(k, u, *p);
            lemma_open_closed(k, u, *t);
            lemma_open_row_closed(k, u, *rest);
        },
        _ => {},
    }
}

pub proof fn lemma_gd_closed(rr: bool, f: bool, k: nat, t: spec::STyp)
    requires
        spec::lct(k, t),
    ensures
        spec::gd(rr, f, k, t),
    decreases t,
{
    match t {
        spec::STyp::Arrow(a, b) => {
            lemma_gd_closed(rr, true, k, *a);
            lemma_gd_closed(rr, true, k, *b);
        },
        spec::STyp::Record(row) => lemma_gdr_closed(true, f, k, *row),
        spec::STyp::Mu(b) => lemma_gd_closed(rr, f, k + 1, *b),
        spec::STyp::Grp(_, a) => lemma_gd_closed(true, true, k, *a),
        _ => {},
    }
}

pub proof fn lemma_gdr_closed(rr: bool, f: bool, k: nat, row: spec::SRow)
    requires
        spec::lcr(k, row),
    ensures
        spec::gdr(rr, f, k, row),
    decreases row,
{
    match row {
        spec::SRow::Ext(_, t, rest) => {
            lemma_gd_closed(rr, f, k, *t);
            lemma_gdr_closed(rr, f, k, *rest);
        },
        spec::SRow::Maybe(_, p, t, rest) => {
            lemma_gd_closed(rr, f, k, *p);
            lemma_gd_closed(rr, f, k, *t);
            lemma_gdr_closed(rr, f, k, *rest);
        },
        _ => {},
    }
}

proof fn lemma_union_empty(a: Set<nat>, b: Set<nat>)
    requires
        a.union(b) == Set::<nat>::empty(),
    ensures
        a == Set::<nat>::empty(),
        b == Set::<nat>::empty(),
{
    assert forall|x: nat| !a.contains(x) && !b.contains(x) by {
        assert(!a.union(b).contains(x));
    }
    assert(a =~= Set::<nat>::empty());
    assert(b =~= Set::<nat>::empty());
}

/// Instantiating a type with no variable changes nothing.
pub proof fn lemma_ap_ground(cs: Seq<(nat, spec::STyp)>, cr: Seq<(nat, spec::SRow)>, t: spec::STyp)
    requires
        spec::ftv_typ(t) == Set::<nat>::empty(),
        spec::frv_typ(t) == Set::<nat>::empty(),
    ensures
        spec::ap_typ(cs, cr, t) == t,
    decreases t,
{
    match t {
        spec::STyp::Arrow(a, b) => {
            lemma_union_empty(spec::ftv_typ(*a), spec::ftv_typ(*b));
            lemma_union_empty(spec::frv_typ(*a), spec::frv_typ(*b));
            lemma_ap_ground(cs, cr, *a);
            lemma_ap_ground(cs, cr, *b);
        },
        spec::STyp::Record(r) => lemma_ap_row_ground(cs, cr, *r),
        spec::STyp::Var(a) => {
            assert(Set::<nat>::empty().insert(a).contains(a));
        },
        spec::STyp::Mu(b) => lemma_ap_ground(cs, cr, *b),
        spec::STyp::Grp(_, a) => lemma_ap_ground(cs, cr, *a),
        _ => {},
    }
}

pub proof fn lemma_ap_row_ground(
    cs: Seq<(nat, spec::STyp)>,
    cr: Seq<(nat, spec::SRow)>,
    r: spec::SRow,
)
    requires
        spec::ftv_row(r) == Set::<nat>::empty(),
        spec::frv_row(r) == Set::<nat>::empty(),
    ensures
        spec::ap_row(cs, cr, r) == r,
    decreases r,
{
    match r {
        spec::SRow::Var(s) => {
            assert(Set::<nat>::empty().insert(s).contains(s));
        },
        spec::SRow::Ext(_, t, rest) => {
            lemma_union_empty(spec::ftv_typ(*t), spec::ftv_row(*rest));
            lemma_union_empty(spec::frv_typ(*t), spec::frv_row(*rest));
            lemma_ap_ground(cs, cr, *t);
            lemma_ap_row_ground(cs, cr, *rest);
        },
        spec::SRow::Maybe(_, p, t, rest) => {
            lemma_union_empty(spec::ftv_typ(*p).union(spec::ftv_typ(*t)), spec::ftv_row(*rest));
            lemma_union_empty(spec::ftv_typ(*p), spec::ftv_typ(*t));
            lemma_union_empty(spec::frv_typ(*p).union(spec::frv_typ(*t)), spec::frv_row(*rest));
            lemma_union_empty(spec::frv_typ(*p), spec::frv_typ(*t));
            lemma_ap_ground(cs, cr, *p);
            lemma_ap_ground(cs, cr, *t);
            lemma_ap_row_ground(cs, cr, *rest);
        },
        _ => {},
    }
}

/// The type or row variables of a type or of a row.
pub open spec fn vars(rows: bool, t: spec::STyp) -> Set<nat> {
    if rows {
        spec::frv_typ(t)
    } else {
        spec::ftv_typ(t)
    }
}

pub open spec fn row_vars(rows: bool, r: spec::SRow) -> Set<nat> {
    if rows {
        spec::frv_row(r)
    } else {
        spec::ftv_row(r)
    }
}

/// The variables of every number a walk has finished are in `out`.
pub open spec fn covered(seen: PairMap, n: Seq<Node>, rows: bool, out: Set<nat>) -> bool {
    forall|a: u32, b: u32, v: u32| #[trigger]
        seen.has(a, b, v) ==> a < n.len() && (typ_ok(n, a) ==> vars(
            rows,
            spec::dec_typ(n, a as nat),
        ).subset_of(out)) && (row_ok(n, a) ==> row_vars(
            rows,
            spec::dec_row(n, a as nat),
        ).subset_of(out))
}

pub open spec fn guard_key(r: bool, f: bool, k: u32) -> int {
    k as int * 4 + (if r {
        2int
    } else {
        0int
    }) + (if f {
        1int
    } else {
        0int
    })
}

/// Every number a walk has finished is guarded, under the key the walk had.
pub open spec fn guards(seen: PairMap, n: Seq<Node>) -> bool {
    forall|a: u32, b: u32, v: u32| #[trigger]
        seen.has(a, b, v) ==> a < n.len() && forall|r: bool, f: bool, k: u32|
            #![trigger guard_key(r, f, k)]
            guard_key(r, f, k) == b ==> (typ_ok(n, a) ==> spec::gd(
                r,
                f,
                k as nat,
                spec::dec_typ(n, a as nat),
            )) && (row_ok(n, a) ==> spec::gdr(r, f, k as nat, spec::dec_row(n, a as nat)))
}

const DEEPEST_GUARD: u32 = 0x1000_0000;

impl Table {
    /// `mu` unrolled once.
    pub fn unroll(&mut self, mu: Id) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(mu),
            old(self).typ(mu) is Mu,
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::open_typ(
                0,
                old(self).typ(mu),
                *old(self).typ(mu)->Mu_0,
            ),
    {
        broadcast use group_table;

        let body = match self.node(mu) {
            Node::Mu(b) => *b,
            _ => {
                return full();
            },
        };
        if let Some(known) = self.unrolled.get(body, 0) {
            return Ok(known);
        }
        let ghost u = self.typ(mu);
        let ghost before = self.nodes@;
        let mut memo = PairMap::new();
        let r = self.open(mu, 0, body, &mut memo)?;
        proof {
            assert(self.nodes@[body as int] == before[body as int]);
        }
        self.unrolled.put(body, 0, r);
        proof {
            let n = self.nodes@;
            assert forall|a: u32, b: u32, v: u32| #[trigger] self.unrolled.has(a, b, v) implies typ_ok(
                n,
                a,
            ) && typ_ok(n, v) && spec::dec_typ(n, v as nat) == spec::open_typ(
                0,
                spec::STyp::Mu(Box::new(spec::dec_typ(n, a as nat))),
                spec::dec_typ(n, a as nat),
            ) by {}
        }
        Ok(r)
    }

    /// `open_typ k u`, where `mu` is the number of `u`.
    fn open(
        &mut self,
        mu: Id,
        k: u32,
        i: Id,
        memo: &mut PairMap,
    ) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(mu),
            old(self).is_typ(i),
            memo_ok(*old(memo), old(self).nodes@, open_ft(old(self).typ(mu)), open_fr(old(self).typ(mu))),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, open_ft(old(self).typ(mu)), open_fr(old(self).typ(mu))),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::open_typ(
                k as nat,
                old(self).typ(mu),
                old(self).typ(i),
            ),
        decreases i,
    {
        let ghost u = self.typ(mu);
        broadcast use group_table;

        let meta = self.meta(i);
        if meta.bound <= k as u64 {
            proof {
                lemma_lct_weaken(meta.bound as nat, k as nat, self.typ(i));
                lemma_open_closed(k as nat, u, self.typ(i));
                lemma_memo_extends(*memo, self.nodes@, self.nodes@, open_ft(u), open_fr(u));
            }
            return Ok(i);
        }
        if let Some(known) = memo.get(i, k) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    i,
                    known,
                    |t: spec::STyp| open_ft(u)(k, t),
                    |r: spec::SRow| open_fr(u)(k, r),
                ));
            }
            return Ok(known);
        }
        let ghost before = self.nodes@;
        let r = match self.node(i).clone() {
            Node::Bvar(n) => if n < k {
                i
            } else if n == k {
                mu
            } else {
                self.intern(Node::Bvar(n - 1))?
            },
            Node::Arrow(a, b) => {
                let x = self.open(mu, k, a, memo)?;
                let y = self.open(mu, k, b, memo)?;
                self.intern(Node::Arrow(x, y))?
            },
            Node::Record(a) => {
                let x = self.open_row(mu, k, a, memo)?;
                self.intern(Node::Record(x))?
            },
            Node::Mu(a) => {
                if k == u32::MAX {
                    return full();
                }
                let x = self.open(mu, k + 1, a, memo)?;
                self.intern(Node::Mu(x))?
            },
            Node::Grp(w, a) => {
                let x = self.open(mu, k, a, memo)?;
                self.intern(Node::Grp(w, x))?
            },
            _ => i,
        };
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
            assert(self.nodes@[mu as int] == old(self).nodes@[mu as int]);
        }
        if !self.is_leaf(i) {
            let ghost prior = *memo;
            memo.put(i, k, r);
            proof {
                lemma_kept(prior, *memo, self.nodes@, i, k, r, open_ft(u), open_fr(u));
            }
        }
        Ok(r)
    }

    fn open_row(
        &mut self,
        mu: Id,
        k: u32,
        i: Id,
        memo: &mut PairMap,
    ) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(mu),
            old(self).is_row(i),
            memo_ok(*old(memo), old(self).nodes@, open_ft(old(self).typ(mu)), open_fr(old(self).typ(mu))),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, open_ft(old(self).typ(mu)), open_fr(old(self).typ(mu))),
            r is Ok ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0) == spec::open_row(
                k as nat,
                old(self).typ(mu),
                old(self).row(i),
            ),
        decreases i,
    {
        let ghost u = self.typ(mu);
        broadcast use group_table;

        let meta = self.meta(i);
        if meta.bound <= k as u64 {
            proof {
                lemma_lcr_weaken(meta.bound as nat, k as nat, self.row(i));
                lemma_open_row_closed(k as nat, u, self.row(i));
                lemma_memo_extends(*memo, self.nodes@, self.nodes@, open_ft(u), open_fr(u));
            }
            return Ok(i);
        }
        if let Some(known) = memo.get(i, k) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    i,
                    known,
                    |t: spec::STyp| open_ft(u)(k, t),
                    |r: spec::SRow| open_fr(u)(k, r),
                ));
            }
            return Ok(known);
        }
        let ghost before = self.nodes@;
        let r = match self.node(i).clone() {
            Node::Ext(l, t, rest) => {
                let x = self.open(mu, k, t, memo)?;
                let y = self.open_row(mu, k, rest, memo)?;
                self.intern(Node::Ext(l, x, y))?
            },
            Node::Maybe(l, p, t, rest) => {
                let q = self.open(mu, k, p, memo)?;
                let x = self.open(mu, k, t, memo)?;
                let y = self.open_row(mu, k, rest, memo)?;
                self.intern(Node::Maybe(l, q, x, y))?
            },
            _ => i,
        };
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
            assert(self.nodes@[mu as int] == old(self).nodes@[mu as int]);
        }
        if !self.is_leaf(i) {
            let ghost prior = *memo;
            memo.put(i, k, r);
            proof {
                lemma_kept(prior, *memo, self.nodes@, i, k, r, open_ft(u), open_fr(u));
            }
        }
        Ok(r)
    }

    /// Simultaneous substitution of the instantiation `cs`, `cr` (the first entry for a variable
    /// wins; other variables stay).
    pub fn ap(&mut self, cs: &Vec<(Atom, Id)>, cr: &Vec<(Atom, Id)>, i: Id) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(i),
            insts_ok(old(self).nodes@, cs@),
            rinsts_ok(old(self).nodes@, cr@),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::ap_typ(
                insts(old(self).nodes@, cs@),
                rinsts(old(self).nodes@, cr@),
                old(self).typ(i),
            ),
    {
        broadcast use group_table;

        let mut memo = PairMap::new();
        self.ap_in(cs, cr, i, &mut memo)
    }

    fn ap_in(
        &mut self,
        cs: &Vec<(Atom, Id)>,
        cr: &Vec<(Atom, Id)>,
        i: Id,
        memo: &mut PairMap,
    ) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_typ(i),
            insts_ok(old(self).nodes@, cs@),
            rinsts_ok(old(self).nodes@, cr@),
            memo_ok(*old(memo), old(self).nodes@, ap_ft(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@)), ap_fr(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@))),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, ap_ft(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@)), ap_fr(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@))),
            insts_ok(final(self).nodes@, cs@),
            rinsts_ok(final(self).nodes@, cr@),
            insts(final(self).nodes@, cs@) == insts(old(self).nodes@, cs@),
            rinsts(final(self).nodes@, cr@) == rinsts(old(self).nodes@, cr@),
            r is Ok ==> final(self).is_typ(r->Ok_0) && final(self).typ(r->Ok_0) == spec::ap_typ(
                insts(old(self).nodes@, cs@),
                rinsts(old(self).nodes@, cr@),
                old(self).typ(i),
            ),
        decreases i,
    {
        let ghost sc = insts(self.nodes@, cs@);
        let ghost sr = rinsts(self.nodes@, cr@);
        broadcast use group_table;

        let meta = self.meta(i);
        if !meta.tv && !meta.rv {
            proof {
                lemma_ap_ground(sc, sr, self.typ(i));
                lemma_memo_extends(*memo, self.nodes@, self.nodes@, ap_ft(sc, sr), ap_fr(sc, sr));
            }
            return Ok(i);
        }
        if let Some(known) = memo.get(i, 0) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    i,
                    known,
                    |t: spec::STyp| ap_ft(sc, sr)(0, t),
                    |r: spec::SRow| ap_fr(sc, sr)(0, r),
                ));
            }
            return Ok(known);
        }
        let ghost before = self.nodes@;
        let r = match self.node(i).clone() {
            Node::Var(a) => match first_typ(cs, a, Ghost(self.nodes@)) {
                Some(t) => t,
                None => i,
            },
            Node::Arrow(a, b) => {
                let x = self.ap_in(cs, cr, a, memo)?;
                let y = self.ap_in(cs, cr, b, memo)?;
                proof {
                    lemma_parts_extends(before, self.nodes@, before[i as int]);
                }
                self.intern(Node::Arrow(x, y))?
            },
            Node::Record(a) => {
                let x = self.ap_row_in(cs, cr, a, memo)?;
                self.intern(Node::Record(x))?
            },
            Node::Mu(a) => {
                let x = self.ap_in(cs, cr, a, memo)?;
                self.intern(Node::Mu(x))?
            },
            Node::Grp(w, a) => {
                let x = self.ap_in(cs, cr, a, memo)?;
                self.intern(Node::Grp(w, x))?
            },
            _ => i,
        };
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
            lemma_insts_extends(old(self).nodes@, self.nodes@, cs@, cr@);
        }
        if !self.is_leaf(i) {
            let ghost prior = *memo;
            memo.put(i, 0, r);
            proof {
                lemma_kept(prior, *memo, self.nodes@, i, 0, r, ap_ft(sc, sr), ap_fr(sc, sr));
            }
        }
        Ok(r)
    }

    fn ap_row_in(
        &mut self,
        cs: &Vec<(Atom, Id)>,
        cr: &Vec<(Atom, Id)>,
        i: Id,
        memo: &mut PairMap,
    ) -> (r: Res<Id>)
        requires
            old(self).wf(),
            old(self).is_row(i),
            insts_ok(old(self).nodes@, cs@),
            rinsts_ok(old(self).nodes@, cr@),
            memo_ok(*old(memo), old(self).nodes@, ap_ft(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@)), ap_fr(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@))),
        ensures
            final(self).wf(),
            final(self).grows(old(self)),
            memo_ok(*final(memo), final(self).nodes@, ap_ft(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@)), ap_fr(insts(old(self).nodes@, cs@), rinsts(old(self).nodes@, cr@))),
            insts_ok(final(self).nodes@, cs@),
            rinsts_ok(final(self).nodes@, cr@),
            insts(final(self).nodes@, cs@) == insts(old(self).nodes@, cs@),
            rinsts(final(self).nodes@, cr@) == rinsts(old(self).nodes@, cr@),
            r is Ok ==> final(self).is_row(r->Ok_0) && final(self).row(r->Ok_0) == spec::ap_row(
                insts(old(self).nodes@, cs@),
                rinsts(old(self).nodes@, cr@),
                old(self).row(i),
            ),
        decreases i,
    {
        let ghost sc = insts(self.nodes@, cs@);
        let ghost sr = rinsts(self.nodes@, cr@);
        broadcast use group_table;

        let meta = self.meta(i);
        if !meta.tv && !meta.rv {
            proof {
                lemma_ap_row_ground(sc, sr, self.row(i));
                lemma_memo_extends(*memo, self.nodes@, self.nodes@, ap_ft(sc, sr), ap_fr(sc, sr));
            }
            return Ok(i);
        }
        if let Some(known) = memo.get(i, 0) {
            proof {
                assert(rewritten(
                    self.nodes@,
                    i,
                    known,
                    |t: spec::STyp| ap_ft(sc, sr)(0, t),
                    |r: spec::SRow| ap_fr(sc, sr)(0, r),
                ));
            }
            return Ok(known);
        }
        let ghost before = self.nodes@;
        let r = match self.node(i).clone() {
            Node::RowVar(a) => match first_row(cr, a, Ghost(self.nodes@)) {
                Some(row) => row,
                None => i,
            },
            Node::Ext(l, t, rest) => {
                let x = self.ap_in(cs, cr, t, memo)?;
                let y = self.ap_row_in(cs, cr, rest, memo)?;
                self.intern(Node::Ext(l, x, y))?
            },
            Node::Maybe(l, p, t, rest) => {
                let q = self.ap_in(cs, cr, p, memo)?;
                let x = self.ap_in(cs, cr, t, memo)?;
                let y = self.ap_row_in(cs, cr, rest, memo)?;
                self.intern(Node::Maybe(l, q, x, y))?
            },
            _ => i,
        };
        proof {
            assert(self.nodes@[i as int] == before[i as int]);
            lemma_insts_extends(old(self).nodes@, self.nodes@, cs@, cr@);
        }
        if !self.is_leaf(i) {
            let ghost prior = *memo;
            memo.put(i, 0, r);
            proof {
                lemma_kept(prior, *memo, self.nodes@, i, 0, r, ap_ft(sc, sr), ap_fr(sc, sr));
            }
        }
        Ok(r)
    }

    /// The type variables of `i`, or its row variables when `rows`, put into `out`.
    pub fn free(&self, rows: bool, i: Id, out: &mut BTreeSet<Atom>, seen: &mut PairMap)
        requires
            self.wf(),
            i < self.nodes@.len(),
            covered(*old(seen), self.nodes@, rows, nat_set(old(out)@)),
        ensures
            covered(*final(seen), self.nodes@, rows, nat_set(final(out)@)),
            self.is_typ(i) ==> nat_set(final(out)@) == nat_set(old(out)@).union(
                vars(rows, self.typ(i)),
            ),
            self.is_row(i) ==> nat_set(final(out)@) == nat_set(old(out)@).union(
                row_vars(rows, self.row(i)),
            ),
        decreases i,
    {
        let ghost start = nat_set(out@);
        let meta = self.meta(i);
        let none = if rows {
            !meta.rv
        } else {
            !meta.tv
        };
        if none || seen.get(i, 0).is_some() {
            proof {
                if self.is_typ(i) {
                    assert(start.union(vars(rows, self.typ(i))) =~= start);
                }
                if self.is_row(i) {
                    assert(start.union(row_vars(rows, self.row(i))) =~= start);
                }
            }
            return;
        }
        let ghost want = if self.is_typ(i) {
            vars(rows, self.typ(i))
        } else {
            row_vars(rows, self.row(i))
        };
        match self.node(i) {
            Node::Var(a) => {
                if !rows {
                    let ghost prior = out@;
                    set_insert(out, *a);
                    proof {
                        lemma_nat_set_insert(prior, *a);
                    }
                }
            },
            Node::RowVar(a) => {
                if rows {
                    let ghost prior = out@;
                    set_insert(out, *a);
                    proof {
                        lemma_nat_set_insert(prior, *a);
                    }
                }
            },
            Node::Arrow(a, b) => {
                self.free(rows, *a, out, seen);
                self.free(rows, *b, out, seen);
            },
            Node::Record(a) => self.free(rows, *a, out, seen),
            Node::Mu(a) => self.free(rows, *a, out, seen),
            Node::Grp(_, a) => self.free(rows, *a, out, seen),
            Node::Ext(_, t, rest) => {
                self.free(rows, *t, out, seen);
                self.free(rows, *rest, out, seen);
            },
            Node::Maybe(_, p, t, rest) => {
                self.free(rows, *p, out, seen);
                self.free(rows, *t, out, seen);
                self.free(rows, *rest, out, seen);
            },
            _ => {},
        }
        assert(nat_set(out@) =~= start.union(want));
        if !self.is_leaf(i) {
            let ghost prior = *seen;
            seen.put(i, 0, 0);
            proof {
                let n = self.nodes@;
                let have = nat_set(out@);
                assert forall|a: u32, b: u32, v: u32| #[trigger] seen.has(a, b, v) implies a < n.len()
                    && (typ_ok(n, a) ==> vars(rows, spec::dec_typ(n, a as nat)).subset_of(have)) && (
                row_ok(n, a) ==> row_vars(rows, spec::dec_row(n, a as nat)).subset_of(have)) by {
                    if prior.has(a, b, v) {
                    } else {
                        assert(a == i);
                    }
                }
            }
        }
    }

    /// Whether every mention of the index `k` sits as `gd r f k` asks.
    fn gd(&self, r: bool, f: bool, k: u32, i: Id, seen: &mut PairMap) -> (out: bool)
        requires
            self.wf(),
            i < self.nodes@.len(),
            guards(*old(seen), self.nodes@),
        ensures
            guards(*final(seen), self.nodes@),
            out ==> self.is_typ(i) ==> spec::gd(r, f, k as nat, self.typ(i)),
            out ==> self.is_row(i) ==> spec::gdr(r, f, k as nat, self.row(i)),
        decreases i,
    {
        let meta = self.meta(i);
        if meta.bound <= k as u64 {
            proof {
                if self.is_typ(i) {
                    lemma_lct_weaken(meta.bound as nat, k as nat, self.typ(i));
                    lemma_gd_closed(r, f, k as nat, self.typ(i));
                }
                if self.is_row(i) {
                    lemma_lcr_weaken(meta.bound as nat, k as nat, self.row(i));
                    lemma_gdr_closed(r, f, k as nat, self.row(i));
                }
            }
            return true;
        }
        if k >= DEEPEST_GUARD {
            return false;
        }
        let key = k * 4 + if r {
            2u32
        } else {
            0u32
        } + if f {
            1u32
        } else {
            0u32
        };
        assert(key == guard_key(r, f, k));
        if seen.get(i, key).is_some() {
            return true;
        }
        let ok = match self.node(i) {
            Node::Bvar(n) => *n != k || (r && f),
            Node::Arrow(a, b) => self.gd(r, true, k, *a, seen) && self.gd(r, true, k, *b, seen),
            Node::Record(a) => self.gd(true, f, k, *a, seen),
            Node::Mu(a) => self.gd(r, f, k + 1, *a, seen),
            Node::Grp(_, a) => self.gd(true, true, k, *a, seen),
            Node::Ext(_, t, rest) => self.gd(r, f, k, *t, seen) && self.gd(r, f, k, *rest, seen),
            Node::Maybe(_, p, t, rest) => {
                proof {
                    lemma_node(self.nodes@, *p);
                }
                self.gd(r, f, k, *p, seen) && (matches!(self.node(*p), Node::Bool) || self.gd(
                    r,
                    f,
                    k,
                    *t,
                    seen,
                )) && self.gd(r, f, k, *rest, seen)
            },
            _ => true,
        };
        if !ok {
            return false;
        }
        assert(self.is_typ(i) ==> spec::gd(r, f, k as nat, self.typ(i)));
        assert(self.is_row(i) ==> spec::gdr(r, f, k as nat, self.row(i)));
        if !self.is_leaf(i) {
            let ghost prior = *seen;
            seen.put(i, key, 0);
            proof {
                let n = self.nodes@;
                assert forall|a: u32, b: u32, v: u32| #[trigger] seen.has(a, b, v) implies a < n.len()
                    && forall|r2: bool, f2: bool, k2: u32|
                    #![trigger guard_key(r2, f2, k2)]
                    guard_key(r2, f2, k2) == b ==> (typ_ok(n, a) ==> spec::gd(
                        r2,
                        f2,
                        k2 as nat,
                        spec::dec_typ(n, a as nat),
                    )) && (row_ok(n, a) ==> spec::gdr(r2, f2, k2 as nat, spec::dec_row(n, a as nat))) by {
                    if !prior.has(a, b, v) {
                        assert(a == i && b == key);
                        assert forall|r2: bool, f2: bool, k2: u32|
                            #![trigger guard_key(r2, f2, k2)]
                            guard_key(r2, f2, k2) == b implies r2 == r && f2 == f && k2 == k by {}
                    }
                }
            }
        }
        true
    }

    /// Whether the body `b` of a `mu` is guarded.
    pub fn guarded(&self, b: Id) -> (r: bool)
        requires
            self.wf(),
            self.is_typ(b),
        ensures
            r ==> spec::guarded(self.typ(b)),
    {
        let mut seen = PairMap::new();
        self.gd(false, false, 0, b, &mut seen)
    }
}

pub open spec fn ap_ft(sc: Seq<(nat, spec::STyp)>, sr: Seq<(nat, spec::SRow)>) -> spec_fn(
    u32,
    spec::STyp,
) -> spec::STyp {
    |b: u32, t: spec::STyp| spec::ap_typ(sc, sr, t)
}

pub open spec fn ap_fr(sc: Seq<(nat, spec::STyp)>, sr: Seq<(nat, spec::SRow)>) -> spec_fn(
    u32,
    spec::SRow,
) -> spec::SRow {
    |b: u32, r: spec::SRow| spec::ap_row(sc, sr, r)
}

} // verus!
