//! The class `xf_t` of types with no recursive type and only entries of certain presence, and
//! how a call keeps its old variables in it.

use super::*;
use vstd::prelude::*;

verus! {

/// `t` has no recursive type in it, and every record and variant in it has only entries of
/// certain presence (`xf_rw`), ending in the empty row or a row variable. A flag is not asked
/// about.
pub open spec fn xf_t(t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => (forall|i: int| 0 <= i < xs.len() ==> xf_t(#[trigger] xs[i])) && xf_t(
            *r,
        ),
        Typ::Record(r) | Typ::Variant(r) => xf_rw(r),
        Typ::Rec(..) => false,
        _ => true,
    }
}

pub open spec fn xf_rw(r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => xf_t(*t) && xf_rw(*rest),
        Rw::Maybe(..) => false,
        _ => true,
    }
}

/// The inputs of a call, read through a finite store, are in the class `xf_t`.
pub open spec fn xf_in(s: &Store, a: Typ, b: Typ) -> bool {
    &&& fin(s)
    &&& xf_t(full(s, a))
    &&& xf_t(full(s, b))
}

/// Every old variable that `s` leaves free reads in `s2` as a type in the class `xf_t`, and every
/// old row variable as a row in it.
pub open spec fn xf_keeps(s: &Store, s2: &Store) -> bool {
    &&& forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < s.limit() && bound(s, v) is None ==> xf_t(full(s2, Typ::Var(v)))
    &&& forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < s.limit() && rbound(s, w) is None ==> xf_rw(full_rw(s2, Rw::Var(w)))
}

pub(in crate::plain) proof fn lemma_xf_keeps_refl(s0: &Store)
    ensures
        xf_keeps(s0, s0),
{
    assert forall|v: u32|
        #![trigger full(s0, Typ::Var(v))]
        v < s0.limit() && bound(s0, v) is None implies xf_t(full(s0, Typ::Var(v))) by {
        lemma_full_leaf(s0, Typ::Var(v));
    }
    assert forall|w: u32|
        #![trigger full_rw(s0, Rw::Var(w))]
        w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s0, Rw::Var(w))) by {
        lemma_full_rw_leaf(s0, Rw::Var(w));
    }
}

/// `t` in the class `xf_t`, and what its variables read as in `s2` too: `full(s2, t)` is.
pub(in crate::plain) proof fn lemma_xf_carry(s: &Store, s2: &Store, t: Typ)
    requires
        fin(s2),
        xf_keeps(s, s2),
        xf_t(t),
        free_t(s, t),
        typ_below(t, s.limit()),
    ensures
        xf_t(full(s2, t)),
    decreases t, 1nat,
{
    match t {
        Typ::Var(v) => {},
        Typ::Func(xs, r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_func(s2, t, xs, *r);
            let u = full(s2, t);
            let (us, ur) = (u->Func_0, *u->Func_1);
            assert(u == Typ::Func(us, Box::new(ur)));
            assert forall|i: int| #![trigger us[i]] 0 <= i < us.len() implies xf_t(us[i]) by {
                assert(typ_below(xs[i], s.limit()));
                assert(free_t(s, xs[i]));
                assert(xf_t(xs[i]));
                lemma_xf_carry(s, s2, xs[i]);
            }
            lemma_xf_carry(s, s2, *r);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_xf_carry_rw(s, s2, r);
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_xf_carry_rw(s, s2, r);
        },
        _ => {
            lemma_full_leaf(s2, t);
        },
    }
}

proof fn lemma_xf_carry_rw(s: &Store, s2: &Store, r: Rw)
    requires
        fin(s2),
        xf_keeps(s, s2),
        xf_rw(r),
        free_rw(s, r),
        rw_below(r, s.limit()),
        rw_fin(s2, r),
    ensures
        xf_rw(full_rw(s2, r)),
    decreases r, 0nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_xf_carry(s, s2, *t);
            lemma_xf_carry_rw(s, s2, *rest);
        },
        Rw::Var(w) => {},
        _ => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// A type that resolves to a recursive type is not in the class `xf_t`.
pub proof fn lemma_xf_head(s: &Store, t: Typ, h: Typ)
    requires
        fin(s),
        res(s, t) == Some(h),
        h is Rec,
    ensures
        !xf_t(full(s, t)),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    assert(full(s, t) == h);
}

/// The bind of `x` to `tt`, in the class `xf_t`: every old variable reads in the class after it.
pub(in crate::plain) proof fn lemma_xf_keeps_bind(s0: &Store, s: &Store, x: u32, tt: Typ)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        xf_t(full(s0, tt)),
    ensures
        xf_keeps(s0, s),
{
    let u = full(s0, tt);
    lemma_full_reads(s0, tt);
    let n = choose|n: nat| reads(s0, tt, u, n);
    assert(leaf_free(u, Tgt::Ty(x)));
    lemma_reads_bind(s0, s, Tgt::Ty(x), tt, u, n);
    lemma_full_is(s, tt, u, n);
    lemma_res_step(s, x, tt);
    lemma_full_res_eq(s, Typ::Var(x), tt);
    assert forall|v: u32|
        #![trigger full(s, Typ::Var(v))]
        v < s0.limit() && bound(s0, v) is None implies xf_t(full(s, Typ::Var(v))) by {
        if v != x {
            assert(bound(s, v) == bound(s0, v));
            lemma_full_leaf(s, Typ::Var(v));
        }
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s, Rw::Var(w))) by {
        assert(leaf_free_rw(Rw::Var(w), Tgt::Ty(x)));
        assert(rbound(s, w) == rbound(s0, w));
        lemma_full_rw_leaf(s, Rw::Var(w));
    }
}

/// What two stores in sequence keep of the class `xf_t` composes.
pub(in crate::plain) proof fn lemma_xf_keeps_trans(s0: &Store, s1: &Store, s2: &Store)
    requires
        s1.wf(),
        fin(s1),
        fin(s2),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        xf_keeps(s0, s1),
        xf_keeps(s1, s2),
    ensures
        xf_keeps(s0, s2),
{
    lemma_full_vars_below(s0, s1, s0.limit(), s1.limit());
    assert forall|w: u32|
        #![trigger full(s2, Typ::Var(w))]
        w < s0.limit() && bound(s0, w) is None implies xf_t(full(s2, Typ::Var(w))) by {
        let x = Typ::Var(w);
        assert(xf_t(full(s1, x)));
        lemma_full_free(s1, x);
        lemma_full_full(s1, s2, x);
        lemma_xf_carry(s1, s2, full(s1, x));
    }
    assert forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s2, Rw::Var(w))) by {
        let x = Rw::Var(w);
        assert(xf_rw(full_rw(s1, x)));
        lemma_full_rw_full(s1, s2, x);
        lemma_xf_carry_rw(s1, s2, full_rw(s1, x));
    }
}

/// The rest of the first entry of a record in the class `xf_t` makes a record in the class.
pub(in crate::plain) proof fn lemma_xf_rest(s: &Store, r: Rw)
    requires
        fin(s),
        xf_t(full(s, Typ::Record(r))),
        r is Ext,
    ensures
        xf_t(full(s, Typ::Record(*r->Ext_3))),
{
    let t = Typ::Record(r);
    lemma_res_of_stuck(s, t);
    lemma_full_record(s, t, r);
    lemma_row_fin(s, t);
    lemma_rres_of_stuck(s, r);
    if let Rw::Ext(l, f, m, rest) = r {
        lemma_full_rw_ext(s, r, l, *f, *m, *rest);
        let tr = Typ::Record(*rest);
        lemma_res_of_stuck(s, tr);
        lemma_full_record(s, tr, *rest);
        let fr = Rw::Ext(l, Box::new(full(s, *f)), Box::new(full(s, *m)), Box::new(full_rw(s, *rest)));
        assert(full_rw(s, r) == fr);
        assert(xf_rw(fr));
        assert(full(s, tr) == Typ::Record(full_rw(s, *rest)));
    }
}

/// A pair in the class is a part of itself.
pub(in crate::plain) proof fn lemma_xf_part_self(s0: &Store, a: Typ, b: Typ)
    requires
        typ_below(a, s0.limit()),
        typ_below(b, s0.limit()),
        xf_in(s0, a, b),
    ensures
        xf_part(s0, a, b, a, b),
{
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies {
        &&& unifies(sg, a, b)
        &&& prem_one(s0, sg, a)
        &&& prem_one(s0, sg, b)
        &&& fd_t(fs, full(s0, a))
        &&& fd_t(fs, full(s0, b))
    } by {
        reveal(mg_pre_xf);
    }
}

} // verus!
