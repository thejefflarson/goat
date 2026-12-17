//! Step 2 for `unify_flag` and for a presence bind: the bind of a flag or presence variable to a
//! leaf, and one such call on the flags or presences of a pair.

use super::*;
use vstd::prelude::*;

verus! {

/// Step 2 for `unify_flag` from `s0` to `s` on the flags `a` and `b`: every `sg` that respects
/// `s0`, makes the flags the same and reads them as flags under `fs` respects `s` and is its own
/// witness for what the call carries; and the old variables keep the class `xf_t`.
#[verifier::opaque]
pub open spec fn flag_out(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_flag(fs, full(s0, a)) && fd_flag(
            fs,
            full(s0, b),
        ) ==> respects(sg, s) && carries(s0, s, fs, fs, sg, sg, s0.limit())
    &&& fin(s0) ==> xf_keeps(s0, s)
}

/// A flag run that leaves the store as it was.
pub(in crate::plain) proof fn lemma_flag_out_refl(s0: &Store, a: Typ, b: Typ)
    ensures
        flag_out(s0, s0, a, b),
{
    reveal(flag_out);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s0, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_flag(fs, full(s0, a)) && fd_flag(
            fs,
            full(s0, b),
        ) implies respects(sg, s0) && carries(s0, s0, fs, fs, sg, sg, s0.limit()) by {
        lemma_carries_refl(s0, fs, sg, s0.limit());
    }
    lemma_xf_keeps_refl(s0);
}

/// `unify_flag`'s bind of the flag variable `x` to the leaf `tt`: the discipline puts `x` in `fs`
/// and makes `tt` a flag, which has no premise to meet.
pub(in crate::plain) proof fn lemma_mg_flag_bind(
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        tx == a && tt0 == b || tx == b && tt0 == a,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        leaf_t(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s),
    ensures
        flag_out(s0, s, a, b),
{
    reveal(flag_out);
    if fin(s0) {
        lemma_res_stuck(s0, tx, Typ::Var(x));
        lemma_res_of_stuck(s0, Typ::Var(x));
        lemma_full_res_eq(s0, tx, Typ::Var(x));
        lemma_full_leaf(s0, Typ::Var(x));
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_full_leaf(s0, tt);
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
            respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_flag(fs, full(s0, a))
                && fd_flag(fs, full(s0, b)) implies respects(sg, s) && carries(
            s0,
            s,
            fs,
            fs,
            sg,
            sg,
            s0.limit(),
        ) by {
            assert(respects(sg, s));
            assert(fd_var(fs, fs, x, full(s0, tt)));
            assert(prem_one(s0, sg, tt));
            lemma_carries_bind(s0, s, fs, sg, s0.limit(), x, tt);
        }
        lemma_xf_keeps_bind(s0, s, x, tt);
    }
}

/// A flag of a part, read in a later store, is a flag under the later set.
proof fn lemma_fd_flag_carry(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int, m: Typ)
    requires
        fin(s),
        fin(s2),
        extends(s, s2),
        fd_carries(s, s2, fs, fs2, lim),
        typ_below(full(s, m), lim),
        fd_flag(fs, full(s, m)),
    ensures
        fd_flag(fs2, full(s2, m)),
{
    let u = full(s, m);
    lemma_full_free(s, m);
    lemma_full_full(s, s2, m);
    if let Typ::Var(v) = u {
        assert(fd_var(fs, fs2, v, full(s2, Typ::Var(v))));
    } else {
        lemma_full_leaf(s2, u);
    }
}

/// One `unify_flag` call on the flags of the pair: `mg_mid` and `xf_keeps` pass from `s1` to `s2`,
/// each `sg1` its own witness.
pub(in crate::plain) proof fn lemma_mg_flag_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    a: Typ,
    b: Typ,
    m1: Typ,
    m2: Typ,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        flag_part(s0, a, b, m1, m2),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, a, b),
        flag_out(s1, s2, m1, m2),
    ensures
        mg_mid(s0, s2, a, b),
        xf_keeps(s0, s2),
{
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    reveal(flag_out);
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
        assert(unifies(sg, m1, m2) && fd_flag(fs, full(s0, m1)) && fd_flag(fs, full(s0, m2)));
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_apply_agree(sg, sg1, lim0, m1);
        lemma_apply_agree(sg, sg1, lim0, m2);
        lemma_full_below(s0, m1, lim0);
        lemma_full_below(s0, m2, lim0);
        lemma_fd_flag_carry(s0, s1, fs, fs1, lim0, m1);
        lemma_fd_flag_carry(s0, s1, fs, fs1, lim0, m2);
        assert(respects(sg1, s1) && unifies(sg1, m1, m2) && fin(s1));
        assert(fd_flag(fs1, full(s1, m1)) && fd_flag(fs1, full(s1, m2)));
        assert(carries(s1, s2, fs1, fs1, sg1, sg1, lim1));
        assert(respects(sg1, s2));
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs1, sg, sg1, sg1, lim0, lim1);
        lemma_agree_refl(sg1, lim1);
        lemma_agree_trans(sg, sg1, sg1, lim0, lim1, lim0);
        assert(respects(sg1, s2) && agree(sg, sg1, lim0) && carries(
            s0,
            s2,
            fs,
            fs1,
            sg,
            sg1,
            lim0,
        ));
    }
}

/// Step 2 for a presence bind from `s0` to `s` on the presences `a` and `b`: every `sg` that
/// respects `s0`, makes them the same and reads them as types under `fs` respects `s` and is its
/// own witness; and the old variables keep the class `xf_t`.
#[verifier::opaque]
pub open spec fn pres_out(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_t(fs, full(s0, a)) && fd_t(
            fs,
            full(s0, b),
        ) ==> respects(sg, s) && carries(s0, s, fs, fs, sg, sg, s0.limit())
    &&& fin(s0) ==> xf_keeps(s0, s)
}

/// A presence run that leaves the store as it was.
pub(in crate::plain) proof fn lemma_pres_out_refl(s0: &Store, a: Typ, b: Typ)
    ensures
        pres_out(s0, s0, a, b),
{
    reveal(pres_out);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s0, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_t(fs, full(s0, a)) && fd_t(
            fs,
            full(s0, b),
        ) implies respects(sg, s0) && carries(s0, s0, fs, fs, sg, sg, s0.limit()) by {
        lemma_carries_refl(s0, fs, sg, s0.limit());
    }
    lemma_xf_keeps_refl(s0);
}

/// A bind of the presence variable `x` to the leaf `tt`: the discipline keeps `x` out of `fs`, and
/// a leaf has no premise to meet.
pub(in crate::plain) proof fn lemma_mg_pres_bind(
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        tx == a && tt0 == b || tx == b && tt0 == a,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        leaf_t(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s),
    ensures
        pres_out(s0, s, a, b),
{
    reveal(pres_out);
    if fin(s0) {
        lemma_res_stuck(s0, tx, Typ::Var(x));
        lemma_res_of_stuck(s0, Typ::Var(x));
        lemma_full_res_eq(s0, tx, Typ::Var(x));
        lemma_full_leaf(s0, Typ::Var(x));
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_full_leaf(s0, tt);
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
            respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_t(fs, full(s0, a)) && fd_t(
                fs,
                full(s0, b),
            ) implies respects(sg, s) && carries(s0, s, fs, fs, sg, sg, s0.limit()) by {
            assert(respects(sg, s));
            assert(fd_var(fs, fs, x, full(s0, tt)));
            assert(prem_one(s0, sg, tt));
            lemma_carries_bind(s0, s, fs, sg, s0.limit(), x, tt);
        }
        lemma_xf_keeps_bind(s0, s, x, tt);
    }
}

/// The presences of an entry, as a part of the pair: below the limit and, under every `fs` and
/// `sg` that `mg_pre_xf` admits for the pair, made the same and types under `fs`.
pub open spec fn pres_part(s0: &Store, a: Typ, b: Typ, p: Typ, q: Typ) -> bool {
    &&& typ_below(p, s0.limit())
    &&& typ_below(q, s0.limit())
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> {
            &&& unifies(sg, p, q)
            &&& fd_t(fs, full(s0, p))
            &&& fd_t(fs, full(s0, q))
        }
}

/// One presence bind on the presences of the pair: `mg_mid` and `xf_keeps` pass from `s1` to
/// `s2`, each `sg1` its own witness.
pub(in crate::plain) proof fn lemma_mg_pres_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    a: Typ,
    b: Typ,
    p: Typ,
    q: Typ,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        pres_part(s0, a, b, p, q),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, a, b),
        pres_out(s1, s2, p, q),
    ensures
        mg_mid(s0, s2, a, b),
        xf_keeps(s0, s2),
{
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    reveal(pres_out);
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
        assert(unifies(sg, p, q) && fd_t(fs, full(s0, p)) && fd_t(fs, full(s0, q)));
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_apply_agree(sg, sg1, lim0, p);
        lemma_apply_agree(sg, sg1, lim0, q);
        lemma_full_below(s0, p, lim0);
        lemma_full_below(s0, q, lim0);
        lemma_full_free(s0, p);
        lemma_full_free(s0, q);
        lemma_fd_carry_t(s0, s1, fs, fs1, lim0, full(s0, p));
        lemma_fd_carry_t(s0, s1, fs, fs1, lim0, full(s0, q));
        lemma_full_full(s0, s1, p);
        lemma_full_full(s0, s1, q);
        assert(respects(sg1, s1) && unifies(sg1, p, q) && fin(s1));
        assert(fd_t(fs1, full(s1, p)) && fd_t(fs1, full(s1, q)));
        assert(carries(s1, s2, fs1, fs1, sg1, sg1, lim1));
        assert(respects(sg1, s2));
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs1, sg, sg1, sg1, lim0, lim1);
        lemma_agree_refl(sg1, lim1);
        lemma_agree_trans(sg, sg1, sg1, lim0, lim1, lim0);
        assert(respects(sg1, s2) && agree(sg, sg1, lim0) && carries(
            s0,
            s2,
            fs,
            fs1,
            sg,
            sg1,
            lim0,
        ));
    }
}

} // verus!
