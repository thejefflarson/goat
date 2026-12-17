//! Step 2 for the function and record arms part way through (`mg_mid`): one sub-call at a time,
//! and the arm at its end.

use super::*;
use vstd::prelude::*;

verus! {

/// The function or record arm part way through: under every `fs` and `sg` that `mg_pre_xf` admits
/// for the whole pair, some `sg2` respects `s`, agrees with `sg` below the old limit, and carries
/// the premises from `s0`. The re-choice is empty, since a type in the class `xf_t` has no dead
/// place (`lemma_re_choice_xf`).
#[verifier::opaque]
pub open spec fn mg_mid(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> exists|sg2: Subst, fs2: Set<u32>|
            #![trigger carries(s0, s, fs, fs2, sg, sg2, s0.limit())]
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            }
}

/// The `k`-th pair `unify_funcs` hands to `unify_plain`: an argument of `q` against the same
/// argument of `p`, or, at `k` equal to the arity, the results.
pub open spec fn fn_sub(p: Ty, q: Ty, k: int) -> (Typ, Typ) {
    if k < p->Func_0@.len() {
        (typ_of(q->Func_0@[k]), typ_of(p->Func_0@[k]))
    } else {
        (ret_typ(p), ret_typ(q))
    }
}

/// The function arm starts with the store as it was.
pub(in crate::plain) proof fn lemma_mg_mid_start(s0: &Store, a: Typ, b: Typ)
    ensures
        mg_mid(s0, s0, a, b),
        xf_keeps(s0, s0),
{
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s0, fs, fs2, sg, sg2, s0.limit())]
        {
            &&& respects(sg2, s0)
            &&& agree(sg, sg2, s0.limit())
            &&& carries(s0, s0, fs, fs2, sg, sg2, s0.limit())
        } by {
        reveal(mg_pre_xf);
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
    }
    lemma_xf_keeps_refl(s0);
}

/// The `k`-th sub-pair of a function pair with no rows, read in a later store whose old
/// variables read with no rows: below the old limit, and with no rows itself.
pub(in crate::plain) proof fn lemma_mg_func_sub(s0: &Store, s1: &Store, tp: Typ, tq: Typ, p: Ty, q: Ty, k: int)
    requires
        s0.wf(),
        fin(s1),
        extends(s0, s1),
        p is Func,
        q is Func,
        p->Func_0@.len() == q->Func_0@.len(),
        0 <= k <= p->Func_0@.len(),
        res(s0, tp) == Some(typ_of(p)),
        res(s0, tq) == Some(typ_of(q)),
        typ_below(typ_of(p), s0.limit()),
        typ_below(typ_of(q), s0.limit()),
        xf_in(s0, tp, tq),
        xf_keeps(s0, s1),
    ensures
        typ_below(fn_sub(p, q, k).0, s0.limit()),
        typ_below(fn_sub(p, q, k).1, s0.limit()),
        xf_t(full(s0, fn_sub(p, q, k).0)),
        xf_t(full(s0, fn_sub(p, q, k).1)),
        xf_in(s1, fn_sub(p, q, k).0, fn_sub(p, q, k).1),
{
    let (u, v) = fn_sub(p, q, k);
    let n = p->Func_0@.len();
    lemma_func_parts(p, s0.limit());
    lemma_func_parts(q, s0.limit());
    let (xt, yt) = (args_of(p, n), args_of(q, n));
    lemma_full_func(s0, tp, xt, ret_typ(p));
    lemma_full_func(s0, tq, yt, ret_typ(q));
    let (fp, fq) = (full(s0, tp), full(s0, tq));
    assert(fp == Typ::Func(fp->Func_0, fp->Func_1));
    assert(fq == Typ::Func(fq->Func_0, fq->Func_1));
    if k < n {
        assert(xf_t(fq->Func_0[k]));
        assert(xf_t(fp->Func_0[k]));
    }
    lemma_full_free(s0, u);
    lemma_full_free(s0, v);
    lemma_full_below(s0, u, s0.limit());
    lemma_full_below(s0, v, s0.limit());
    lemma_full_full(s0, s1, u);
    lemma_full_full(s0, s1, v);
    lemma_xf_carry(s0, s1, full(s0, u));
    lemma_xf_carry(s0, s1, full(s0, v));
}

/// One sub-call of the function arm: `mg_mid` and `xf_keeps` pass from `s1` to `s2`.
pub(in crate::plain) proof fn lemma_mg_func_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    tp: Typ,
    tq: Typ,
    p: Ty,
    q: Ty,
    k: int,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        p is Func,
        q is Func,
        p->Func_0@.len() == q->Func_0@.len(),
        0 <= k <= p->Func_0@.len(),
        res(s0, tp) == Some(typ_of(p)),
        res(s0, tq) == Some(typ_of(q)),
        typ_below(typ_of(p), s0.limit()),
        typ_below(typ_of(q), s0.limit()),
        xf_in(s0, tp, tq),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, tp, tq),
        mg_out(s1, s2, fn_sub(p, q, k).0, fn_sub(p, q, k).1),
    ensures
        mg_mid(s0, s2, tp, tq),
        xf_keeps(s0, s2),
{
    let (u, v) = fn_sub(p, q, k);
    let n = p->Func_0@.len();
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    lemma_mg_func_sub(s0, s1, tp, tq, p, q, k);
    reveal(mg_out);
    assert(mg_call_xf(s1, s2, u, v) && xf_keeps(s1, s2));
    lemma_func_parts(p, lim0);
    lemma_func_parts(q, lim0);
    let (xt, yt) = (args_of(p, n), args_of(q, n));
    lemma_xf_keeps_trans(s0, s1, s2);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, tp, tq)]
        mg_pre_xf(s0, fs, sg, tp, tq) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s2, fs, fs2, sg, sg2, lim0)]
        {
            &&& respects(sg2, s2)
            &&& agree(sg, sg2, lim0)
            &&& carries(s0, s2, fs, fs2, sg, sg2, lim0)
        } by {
        reveal(mg_pre_xf);
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_func_unifies(sg, s0, tp, tq, p, q);
        assert(unifies(sg, u, v));
        lemma_apply_agree(sg, sg1, lim0, u);
        lemma_apply_agree(sg, sg1, lim0, v);
        lemma_full_func(s0, tp, xt, ret_typ(p));
        lemma_full_func(s0, tq, yt, ret_typ(q));
        lemma_prem_one_func(s0, sg, tp, xt, ret_typ(p));
        lemma_prem_one_func(s0, sg, tq, yt, ret_typ(q));
        let (fp, fq) = (full(s0, tp), full(s0, tq));
        assert(fp == Typ::Func(fp->Func_0, fp->Func_1));
        assert(fq == Typ::Func(fq->Func_0, fq->Func_1));
        if k < n {
            assert(fd_t(fs, fq->Func_0[k]));
            assert(fd_t(fs, fp->Func_0[k]));
            assert(prem_one(s0, sg, yt[k]));
            assert(prem_one(s0, sg, xt[k]));
        }
        assert(fd_t(fs, full(s0, u)) && fd_t(fs, full(s0, v)));
        assert(prem_one(s0, sg, u) && prem_one(s0, sg, v));
        lemma_full_below(s0, u, lim0);
        lemma_full_below(s0, v, lim0);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, u);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, v);
        assert(mg_pre_xf(s1, fs1, sg1, u, v));
        reveal(mg_call_xf);
        assert(mg_step(s1, s2, fs1, sg1, u, v));
        reveal(mg_step);
        let (sg1r, sg2, fs2) = choose|sg1r: Subst, sg2: Subst, fs2: Set<u32>|
            {
                &&& re_choice(s1, sg1, sg1r, u, v)
                &&& respects(sg2, s2)
                &&& agree(sg1r, sg2, lim1)
                &&& carries(s1, s2, fs1, fs2, sg1r, sg2, lim1)
            };
        reveal(mg_pre_xf);
        lemma_fd_flags_leaf(fs1, full(s1, u));
        lemma_fd_flags_leaf(fs1, full(s1, v));
        lemma_re_choice_xf(s1, sg1, sg1r, u, v);
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs2, sg, sg1, sg2, lim0, lim1);
        lemma_agree_trans(sg, sg1, sg2, lim0, lim1, lim0);
        assert(respects(sg2, s2) && agree(sg, sg2, lim0) && carries(
            s0,
            s2,
            fs,
            fs2,
            sg,
            sg2,
            lim0,
        ));
    }
}

/// The function or record arm at its end: `mg_mid` gives step 2 with the empty re-choice.
pub(in crate::plain) proof fn lemma_mg_mid_done(s0: &Store, s: &Store, a: Typ, b: Typ)
    requires
        xf_in(s0, a, b),
        mg_mid(s0, s, a, b),
        xf_keeps(s0, s),
    ensures
        mg_out(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        let (sg2, fs2) = choose|sg2: Subst, fs2: Set<u32>|
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            };
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, a, b);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, a, b));
    }
}

/// `u` and `v` are a part of the pair `a`, `b`, as the field or the rest of a record's entry is:
/// below the limit, in the class `xf_t`, and, under every `fs` and `sg` that `mg_pre_xf` admits for
/// the pair, made the same and meeting the premises and the discipline.
pub open spec fn xf_part(s0: &Store, a: Typ, b: Typ, u: Typ, v: Typ) -> bool {
    &&& typ_below(u, s0.limit())
    &&& typ_below(v, s0.limit())
    &&& xf_t(full(s0, u))
    &&& xf_t(full(s0, v))
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> {
            &&& unifies(sg, u, v)
            &&& prem_one(s0, sg, u)
            &&& prem_one(s0, sg, v)
            &&& fd_t(fs, full(s0, u))
            &&& fd_t(fs, full(s0, v))
        }
}

/// The same for the method flags of an entry: below the limit and, under every `fs` and `sg` that
/// `mg_pre_xf` admits for the pair, made the same and flags under `fs`.
pub open spec fn flag_part(s0: &Store, a: Typ, b: Typ, m1: Typ, m2: Typ) -> bool {
    &&& typ_below(m1, s0.limit())
    &&& typ_below(m2, s0.limit())
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> {
            &&& unifies(sg, m1, m2)
            &&& fd_flag(fs, full(s0, m1))
            &&& fd_flag(fs, full(s0, m2))
        }
}

/// A part of the pair, read in a later store whose old variables keep the class, is in the class.
pub(in crate::plain) proof fn lemma_mg_part_sub(s0: &Store, s1: &Store, a: Typ, b: Typ, u: Typ, v: Typ)
    requires
        s0.wf(),
        fin(s0),
        fin(s1),
        extends(s0, s1),
        xf_part(s0, a, b, u, v),
        xf_keeps(s0, s1),
    ensures
        xf_in(s1, u, v),
{
    lemma_full_free(s0, u);
    lemma_full_free(s0, v);
    lemma_full_below(s0, u, s0.limit());
    lemma_full_below(s0, v, s0.limit());
    lemma_full_full(s0, s1, u);
    lemma_full_full(s0, s1, v);
    lemma_xf_carry(s0, s1, full(s0, u));
    lemma_xf_carry(s0, s1, full(s0, v));
}

/// One sub-call on a part of the pair: `mg_mid` and `xf_keeps` pass from `s1` to `s2`.
pub(in crate::plain) proof fn lemma_mg_part_step(s0: &Store, s1: &Store, s2: &Store, a: Typ, b: Typ, u: Typ, v: Typ)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        xf_part(s0, a, b, u, v),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, a, b),
        mg_out(s1, s2, u, v),
    ensures
        mg_mid(s0, s2, a, b),
        xf_keeps(s0, s2),
{
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    lemma_mg_part_sub(s0, s1, a, b, u, v);
    reveal(mg_out);
    assert(mg_call_xf(s1, s2, u, v) && xf_keeps(s1, s2));
    lemma_xf_keeps_trans(s0, s1, s2);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s2, fs, fs2, sg, sg2, lim0)]
        {
            &&& respects(sg2, s2)
            &&& agree(sg, sg2, lim0)
            &&& carries(s0, s2, fs, fs2, sg, sg2, lim0)
        } by {
        assert(unifies(sg, u, v) && prem_one(s0, sg, u) && prem_one(s0, sg, v));
        assert(fd_t(fs, full(s0, u)) && fd_t(fs, full(s0, v)));
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_apply_agree(sg, sg1, lim0, u);
        lemma_apply_agree(sg, sg1, lim0, v);
        lemma_full_below(s0, u, lim0);
        lemma_full_below(s0, v, lim0);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, u);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, v);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s1, fs1, sg1, u, v));
        reveal(mg_call_xf);
        assert(mg_step(s1, s2, fs1, sg1, u, v));
        reveal(mg_step);
        let (sg1r, sg2, fs2) = choose|sg1r: Subst, sg2: Subst, fs2: Set<u32>|
            {
                &&& re_choice(s1, sg1, sg1r, u, v)
                &&& respects(sg2, s2)
                &&& agree(sg1r, sg2, lim1)
                &&& carries(s1, s2, fs1, fs2, sg1r, sg2, lim1)
            };
        reveal(mg_pre_xf);
        lemma_fd_flags_leaf(fs1, full(s1, u));
        lemma_fd_flags_leaf(fs1, full(s1, v));
        lemma_re_choice_xf(s1, sg1, sg1r, u, v);
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs2, sg, sg1, sg2, lim0, lim1);
        lemma_agree_trans(sg, sg1, sg2, lim0, lim1, lim0);
        assert(respects(sg2, s2) && agree(sg, sg2, lim0) && carries(
            s0,
            s2,
            fs,
            fs2,
            sg,
            sg2,
            lim0,
        ));
    }
}

/// Step 2 for a call whose inputs need not be in the class `xf_t`: `mg_call`, `mg_call_xf`, and the
/// class kept by what the old variables read as.
#[verifier::opaque]
pub open spec fn mg_res(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& mg_call(s0, s, a, b)
    &&& mg_call_xf(s0, s, a, b)
    &&& xf_keeps(s0, s)
}

/// An arm at its end: `mg_mid` gives step 2 with the empty re-choice, whatever class the inputs
/// are in.
pub(in crate::plain) proof fn lemma_mg_mid_res(s0: &Store, s: &Store, a: Typ, b: Typ)
    requires
        mg_mid(s0, s, a, b),
        xf_keeps(s0, s),
    ensures
        mg_res(s0, s, a, b),
{
    reveal(mg_res);
    reveal(mg_call);
    reveal(mg_call_xf);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        let (sg2, fs2) = choose|sg2: Subst, fs2: Set<u32>|
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            };
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, a, b);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, a, b));
    }
}

/// The swap arm's `surface` on the second row, from `s0` to `ss`: every `sg` that `mg_pre_xf`
/// admits for the pair has `l` in the second row's image, since the first row's head has it, so
/// `surface`'s witness carries the pair part way.
pub(in crate::plain) proof fn lemma_mg_mid_grow(
    s0: &Store,
    ss: &Store,
    ra: Rw,
    rb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    hb: Rw,
)
    requires
        rres(s0, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s0, rb) == Some(hb),
        grow_out(s0, ss, hb, l),
    ensures
        mg_mid(s0, ss, Typ::Record(ra), Typ::Record(rb)),
        xf_keeps(s0, ss),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let ha = Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na));
    reveal(grow_out);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies grow_wit(s0, ss, fs, sg) by {
        reveal(mg_pre_xf);
        assert(apply(sg, ta) == Typ::Record(apply_rw(sg, ra)));
        assert(apply(sg, tb) == Typ::Record(apply_rw(sg, rb)));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_apply_rres(sg, s0, rb, hb);
        lemma_kr_all_via(
            apply_rw(sg, ra),
            apply_rw(sg, rb),
            apply_rw(sg, ha),
            apply_rw(sg, hb),
        );
        lemma_kr_all_find(l, apply(sg, fa), apply(sg, ma), apply_rw(sg, na), apply_rw(sg, hb));
    }
}

/// A call that runs part way on the pair and then runs on the pair again from where it stopped:
/// step 2 for the whole.
pub(in crate::plain) proof fn lemma_mg_out_seq(s0: &Store, ss: &Store, s: &Store, a: Typ, b: Typ)
    requires
        s0.wf(),
        ss.wf(),
        fin(s0),
        fin(ss),
        fin(s),
        extends(s0, ss),
        extends(ss, s),
        s0.limit() <= ss.limit(),
        typ_below(a, s0.limit()),
        typ_below(b, s0.limit()),
        xf_in(s0, a, b),
        mg_mid(s0, ss, a, b),
        xf_keeps(s0, ss),
        mg_out(ss, s, a, b),
    ensures
        mg_out(s0, s, a, b),
{
    lemma_xf_part_self(s0, a, b);
    lemma_mg_part_step(s0, ss, s, a, b, a, b);
    lemma_mg_mid_done(s0, s, a, b);
}

/// `mg_out` reads its inputs through the store: pairs that resolve alike have one `mg_out`.
pub proof fn lemma_mg_out_res(s0: &Store, s: &Store, a: Typ, b: Typ, a2: Typ, b2: Typ)
    requires
        res(s0, a) is Some,
        res(s0, b) is Some,
        res(s0, a) == res(s0, a2),
        res(s0, b) == res(s0, b2),
        mg_out(s0, s, a2, b2),
    ensures
        mg_out(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    let (ha, hb) = (res(s0, a)->Some_0, res(s0, b)->Some_0);
    if fin(s0) {
        lemma_full_res_eq(s0, a, a2);
        lemma_full_res_eq(s0, b, b2);
    }
    assert forall|sg: Subst| respects(sg, s0) implies (unifies(sg, a, b) <==> unifies(
        sg,
        a2,
        b2,
    )) by {
        lemma_apply_res(sg, s0, a, ha);
        lemma_apply_res(sg, s0, a2, ha);
        lemma_apply_res(sg, s0, b, hb);
        lemma_apply_res(sg, s0, b2, hb);
        lemma_kall_via(apply(sg, a), apply(sg, b), apply(sg, ha), apply(sg, hb));
        lemma_kall_via(apply(sg, a2), apply(sg, b2), apply(sg, ha), apply(sg, hb));
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        assert(mg_pre(s0, fs, sg, a2, b2));
        lemma_mg_step_res(s0, s, fs, sg, a, b, a2, b2);
    }
    if xf_in(s0, a, b) {
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, a, b)]
            mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
            reveal(mg_pre_xf);
            assert(mg_pre_xf(s0, fs, sg, a2, b2));
            lemma_mg_step_res(s0, s, fs, sg, a, b, a2, b2);
        }
    }
}

/// A pair of variants has step 2 when the pair of records of the same rows has it: every premise,
/// `unifies` and the class read a variant's row as a record's, and the re-choice is empty.
pub(in crate::plain) proof fn lemma_mg_out_variant(s0: &Store, s: &Store, ra: Rw, rb: Rw)
    requires
        xf_in(s0, Typ::Variant(ra), Typ::Variant(rb)),
        xf_in(s0, Typ::Record(ra), Typ::Record(rb)) ==> mg_out(
            s0,
            s,
            Typ::Record(ra),
            Typ::Record(rb),
        ),
    ensures
        mg_out(s0, s, Typ::Variant(ra), Typ::Variant(rb)),
{
    let (va, vb, ta, tb) = (
        Typ::Variant(ra),
        Typ::Variant(rb),
        Typ::Record(ra),
        Typ::Record(rb),
    );
    lemma_res_of_stuck(s0, va);
    lemma_res_of_stuck(s0, vb);
    lemma_res_of_stuck(s0, ta);
    lemma_res_of_stuck(s0, tb);
    lemma_full_variant(s0, va, ra);
    lemma_full_variant(s0, vb, rb);
    lemma_full_record(s0, ta, ra);
    lemma_full_record(s0, tb, rb);
    let (fa, fb) = (full_rw(s0, ra), full_rw(s0, rb));
    assert(full(s0, va) == Typ::Variant(fa) && full(s0, ta) == Typ::Record(fa));
    assert(full(s0, vb) == Typ::Variant(fb) && full(s0, tb) == Typ::Record(fb));
    assert(xf_in(s0, ta, tb));
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, va, vb)]
        mg_pre_xf(s0, fs, sg, va, vb) implies mg_step(s0, s, fs, sg, va, vb) by {
        reveal(mg_pre_xf);
        assert(apply(sg, va) == Typ::Variant(apply_rw(sg, ra)));
        assert(apply(sg, vb) == Typ::Variant(apply_rw(sg, rb)));
        assert(apply(sg, ta) == Typ::Record(apply_rw(sg, ra)));
        assert(apply(sg, tb) == Typ::Record(apply_rw(sg, rb)));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        assert(ps_a(sg, full(s0, ta)) == ps_a(sg, full(s0, va)));
        assert(ps_a(sg, full(s0, tb)) == ps_a(sg, full(s0, vb)));
        assert(ld_t(s0, sg, full(s0, ta)) == ld_t(s0, sg, full(s0, va)));
        assert(ld_t(s0, sg, full(s0, tb)) == ld_t(s0, sg, full(s0, vb)));
        assert(af_t(sg, full(s0, ta)) == af_t(sg, full(s0, va)));
        assert(af_t(sg, full(s0, tb)) == af_t(sg, full(s0, vb)));
        assert(fd_t(fs, full(s0, ta)) == fd_t(fs, full(s0, va)));
        assert(fd_t(fs, full(s0, tb)) == fd_t(fs, full(s0, vb)));
        assert(mg_pre_xf(s0, fs, sg, ta, tb));
        assert(mg_step(s0, s, fs, sg, ta, tb));
        reveal(mg_step);
        let (sg1, sg2, fs2) = choose|sg1: Subst, sg2: Subst, fs2: Set<u32>|
            {
                &&& re_choice(s0, sg, sg1, ta, tb)
                &&& respects(sg2, s)
                &&& agree(sg1, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
            };
        lemma_fd_flags_leaf(fs, full(s0, ta));
        lemma_fd_flags_leaf(fs, full(s0, tb));
        lemma_re_choice_xf(s0, sg, sg1, ta, tb);
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, va, vb);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, va, vb)]
        mg_pre(s0, fs, sg, va, vb) implies mg_step(s0, s, fs, sg, va, vb) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, va, vb));
    }
}

proof fn lemma_mg_step_res(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    sg: Subst,
    a: Typ,
    b: Typ,
    a2: Typ,
    b2: Typ,
)
    requires
        full(s0, a) == full(s0, a2),
        full(s0, b) == full(s0, b2),
        mg_step(s0, s, fs, sg, a2, b2),
    ensures
        mg_step(s0, s, fs, sg, a, b),
{
    reveal(mg_step);
    let (sg1, sg2, fs2) = choose|sg1: Subst, sg2: Subst, fs2: Set<u32>|
        {
            &&& re_choice(s0, sg, sg1, a2, b2)
            &&& respects(sg2, s)
            &&& agree(sg1, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
        };
    assert(re_choice(s0, sg, sg1, a, b));
}

} // verus!
