//! Premises 2 to 4 of `UnifierMostGeneral` (`psA`, `ldT`, `af`) on the readings of a type: how they
//! split over constructors, and how `kall` carries `sat`.

use super::*;
use vstd::prelude::*;

verus! {

proof fn lemma_rl_d_mono(s: &Store, s2: &Store, r: Rw, l: Seq<char>)
    requires
        lacks_grow(s, s2),
        rl_d(s, r, l),
    ensures
        rl_d(s2, r, l),
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => lemma_rl_d_mono(s, s2, *rest, l),
        Rw::Maybe(_, _, _, _, rest) => lemma_rl_d_mono(s, s2, *rest, l),
        Rw::Var(w) => {
            assert(s2.lacks_at(w, u32::MAX, l));
        },
        Rw::Empty => {},
    }
}

/// `ld_t` holds on in a store whose lacks sets only grew.
pub(in crate::plain) proof fn lemma_ld_mono(s: &Store, s2: &Store, sg: Subst, t: Typ)
    requires
        lacks_grow(s, s2),
        ld_t(s, sg, t),
    ensures
        ld_t(s2, sg, t),
    decreases t, 1nat,
{
    match t {
        Typ::Func(xs, r) => {
            lemma_ld_func(s, sg, xs, *r);
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] ld_t(s2, sg, xs[i]) by {
                lemma_ld_mono(s, s2, sg, xs[i]);
            }
            lemma_ld_mono(s, s2, sg, *r);
            lemma_ld_func(s2, sg, xs, *r);
        },
        Typ::Record(r) => lemma_ldr_mono(s, s2, sg, r),
        Typ::Variant(r) => lemma_ldr_mono(s, s2, sg, r),
        _ => {},
    }
}

pub(in crate::plain) proof fn lemma_ldr_mono(s: &Store, s2: &Store, sg: Subst, r: Rw)
    requires
        lacks_grow(s, s2),
        ldr_d(s, sg, r),
    ensures
        ldr_d(s2, sg, r),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => {
            lemma_ld_mono(s, s2, sg, *t);
            lemma_ldr_mono(s, s2, sg, *rest);
        },
        Rw::Maybe(l, p, t, _, rest) => {
            if apply(sg, *p) == Typ::Bool {
                lemma_rl_d_mono(s, s2, *rest, l);
            }
            lemma_ld_mono(s, s2, sg, *t);
            lemma_ldr_mono(s, s2, sg, *rest);
        },
        _ => {},
    }
}

/// Premises 2 to 4 of `UnifierMostGeneral` on one input: `psA`, `ldT` and `af` of `full(s, t)`.
pub open spec fn prem_one(s: &Store, sg: Subst, t: Typ) -> bool {
    &&& ps_a(sg, full(s, t))
    &&& ld_t(s, sg, full(s, t))
    &&& af_t(sg, full(s, t))
}

/// Premises 2 to 5 on the two inputs of a call, with the store's bindings applied.
pub open spec fn prem_pair(s: &Store, sg: Subst, a: Typ, b: Typ) -> bool {
    &&& prem_one(s, sg, a)
    &&& prem_one(s, sg, b)
    &&& rows_agree(sg, full(s, a), full(s, b))
}

/// Premises 2 to 4 on a row, with the store's bindings applied.
pub open spec fn prem_rw(s: &Store, sg: Subst, r: Rw) -> bool {
    &&& psr_a(sg, full_rw(s, r))
    &&& ldr_d(s, sg, full_rw(s, r))
    &&& afr_t(sg, full_rw(s, r))
}

/// The premises on a function are the premises on its arguments and its result.
pub proof fn lemma_prem_one_func(s: &Store, sg: Subst, t: Typ, xs: Seq<Typ>, r: Typ)
    requires
        fin(s),
        res(s, t) == Some(Typ::Func(xs, Box::new(r))),
    ensures
        prem_one(s, sg, t) <==> ((forall|i: int|
            0 <= i < xs.len() ==> #[trigger] prem_one(s, sg, xs[i])) && prem_one(s, sg, r)),
{
    lemma_full_func(s, t, xs, r);
    let us = full(s, t)->Func_0;
    let ur = *full(s, t)->Func_1;
    assert(full(s, t) == Typ::Func(us, Box::new(ur)));
    lemma_ps_func(sg, us, ur);
    lemma_ld_func(s, sg, us, ur);
    lemma_af_func(sg, us, ur);
    if (forall|i: int| 0 <= i < xs.len() ==> #[trigger] prem_one(s, sg, xs[i]))
        && prem_one(s, sg, r) {
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] ps_a(sg, us[i]) by {
            assert(prem_one(s, sg, xs[i]));
        }
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] ld_t(s, sg, us[i]) by {
            assert(prem_one(s, sg, xs[i]));
        }
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] af_t(sg, us[i]) by {
            assert(prem_one(s, sg, xs[i]));
        }
    }
    if prem_one(s, sg, t) {
        assert forall|i: int| 0 <= i < xs.len() implies #[trigger] prem_one(s, sg, xs[i]) by {
            assert(ps_a(sg, us[i]));
            assert(ld_t(s, sg, us[i]));
            assert(af_t(sg, us[i]));
        }
    }
}

/// The premises on a record are the premises on its row.
pub proof fn lemma_prem_one_record(s: &Store, sg: Subst, t: Typ, ra: Rw)
    requires
        fin(s),
        res(s, t) == Some(Typ::Record(ra)),
    ensures
        prem_one(s, sg, t) <==> prem_rw(s, sg, ra),
{
    lemma_full_record(s, t, ra);
}

/// The premises on a row that reads to an extension are the premises on its field and its rest.
pub proof fn lemma_prem_rw_ext(s: &Store, sg: Subst, r: Rw, l: Seq<char>, t: Typ, f: Typ, rest: Rw)
    requires
        exists|u: Rw| is_full_rw(s, r, u),
        rres(s, r) == Some(Rw::Ext(l, Box::new(t), Box::new(f), Box::new(rest))),
    ensures
        prem_rw(s, sg, r) <==> (prem_one(s, sg, t) && prem_rw(s, sg, rest)),
{
    lemma_full_rw_ext(s, r, l, t, f, rest);
}

/// The same for an entry of uncertain presence: its presence is `Unit` or `Bool` under `sg`, and
/// when `Bool` its rest lacks the label (`rl_d`) and its field satisfies `Eq`.
pub proof fn lemma_prem_rw_maybe(
    s: &Store,
    sg: Subst,
    r: Rw,
    l: Seq<char>,
    p: Typ,
    t: Typ,
    f: Typ,
    rest: Rw,
)
    requires
        exists|u: Rw| is_full_rw(s, r, u),
        rres(s, r) == Some(Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(f), Box::new(rest))),
    ensures
        prem_rw(s, sg, r) <==> ({
            let pp = apply(sg, full(s, p));
            &&& pp == Typ::Unit || pp == Typ::Bool
            &&& pp == Typ::Bool ==> rl_d(s, full_rw(s, rest), l)
            &&& pp == Typ::Bool ==> sat_b(sg, Sort::Eq, apply(sg, full(s, t)), Seq::empty())
            &&& prem_one(s, sg, t)
            &&& prem_rw(s, sg, rest)
        }),
{
    lemma_full_rw_maybe(s, r, l, p, t, f, rest);
}

/// `kall` relates `Unit` and `Bool` only to themselves.
pub(in crate::plain) proof fn lemma_kall_pres(u: Typ, w: Typ)
    requires
        kall(u, w),
        u == Typ::Unit || u == Typ::Bool,
    ensures
        w == u,
{
    assert(kt(1, u, w));
}

/// What `rsat_b` asks of the row variable a row ends in.
pub open spec fn tail_sat(sg: Subst, k: Sort, r: Rw) -> bool {
    match rtail(r) {
        Rw::Var(v) => finer((sg.rsort)(v), k),
        _ => true,
    }
}

/// Every entry of `r` that `rcols` reads, unless its presence is `Bool`, has a field that
/// satisfies `k`.
pub open spec fn cols_sat(sg: Subst, k: Sort, r: Rw, bv: Seq<u32>) -> bool {
    forall|l: Seq<char>, i: int|
        #![trigger rcols(r, l)[i]]
        0 <= i < rcols(r, l).len() && rcols(r, l)[i].0 != Typ::Bool ==> sat_b(
            sg,
            k,
            rcols(r, l)[i].1,
            bv,
        )
}

proof fn lemma_rsat_tail(sg: Subst, k: Sort, r: Rw, bv: Seq<u32>)
    requires
        rsat_b(sg, k, r, bv),
    ensures
        tail_sat(sg, k, r),
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => lemma_rsat_tail(sg, k, *rest, bv),
        Rw::Maybe(_, _, _, _, rest) => lemma_rsat_tail(sg, k, *rest, bv),
        _ => {},
    }
}

/// `rsat_b` read through `rcols`: a row satisfies `k` when every entry `rcols` reads, unless
/// its presence is `Bool`, has a field that does, and its row variable does.
proof fn lemma_rsat_of_cols(sg: Subst, k: Sort, r: Rw, bv: Seq<u32>)
    requires
        cols_sat(sg, k, r, bv),
        tail_sat(sg, k, r),
    ensures
        rsat_b(sg, k, r, bv),
    decreases r,
{
    match r {
        Rw::Ext(l2, t, m, rest) => {
            assert(rcols(r, l2)[0] == (Typ::Unit, *t, *m));
            assert forall|l: Seq<char>, i: int|
                #![trigger rcols(*rest, l)[i]]
                0 <= i < rcols(*rest, l).len() && rcols(*rest, l)[i].0 != Typ::Bool implies sat_b(
                sg,
                k,
                rcols(*rest, l)[i].1,
                bv,
            ) by {
                if l == l2 {
                    assert(rcols(r, l)[i + 1] == rcols(*rest, l)[i]);
                } else {
                    assert(rcols(r, l) == rcols(*rest, l));
                }
            }
            lemma_rsat_of_cols(sg, k, *rest, bv);
        },
        Rw::Maybe(l2, p, t, m, rest) => {
            let dropped = *p == Typ::Bool && rcols(*rest, l2).len() == 0 && rtail(*rest)
                == Rw::Empty;
            if !dropped {
                assert(rcols(r, l2)[0] == (*p, *t, *m));
            }
            assert forall|l: Seq<char>, i: int|
                #![trigger rcols(*rest, l)[i]]
                0 <= i < rcols(*rest, l).len() && rcols(*rest, l)[i].0 != Typ::Bool implies sat_b(
                sg,
                k,
                rcols(*rest, l)[i].1,
                bv,
            ) by {
                if l == l2 {
                    assert(rcols(r, l)[i + 1] == rcols(*rest, l)[i]);
                } else {
                    assert(rcols(r, l) == rcols(*rest, l));
                }
            }
            lemma_rsat_of_cols(sg, k, *rest, bv);
        },
        _ => {},
    }
}

/// An entry `rcols` reads from a row that satisfies `k`, unless its presence is `Bool`, has a
/// field whose `kall`-equals satisfy `k`.
proof fn lemma_cols_sat_kall(sg: Subst, k: Sort, r: Rw, bv: Seq<u32>, l: Seq<char>, i: int, w: Typ)
    requires
        rsat_b(sg, k, r, bv),
        0 <= i < rcols(r, l).len(),
        rcols(r, l)[i].0 != Typ::Bool,
        kall(rcols(r, l)[i].1, w),
    ensures
        sat_b(sg, k, w, bv),
    decreases r, 0nat,
{
    match r {
        Rw::Ext(l2, t, m, rest) => {
            if l2 == l {
                if i == 0 {
                    lemma_sat_kall(sg, k, *t, w, bv);
                } else {
                    assert(rcols(r, l)[i] == rcols(*rest, l)[i - 1]);
                    lemma_cols_sat_kall(sg, k, *rest, bv, l, i - 1, w);
                }
            } else {
                lemma_cols_sat_kall(sg, k, *rest, bv, l, i, w);
            }
        },
        Rw::Maybe(l2, p, t, m, rest) => {
            if l2 == l {
                if i == 0 {
                    assert(rcols(r, l)[0] == (*p, *t, *m));
                    lemma_sat_kall(sg, k, *t, w, bv);
                } else {
                    assert(rcols(r, l)[i] == rcols(*rest, l)[i - 1]);
                    lemma_cols_sat_kall(sg, k, *rest, bv, l, i - 1, w);
                }
            } else {
                lemma_cols_sat_kall(sg, k, *rest, bv, l, i, w);
            }
        },
        _ => {},
    }
}

/// A row related by `kr_all` to one that satisfies `k` satisfies it.
pub proof fn lemma_rsat_kall(sg: Subst, k: Sort, ra: Rw, rb: Rw, bv: Seq<u32>)
    requires
        rsat_b(sg, k, ra, bv),
        kr_all(ra, rb),
    ensures
        rsat_b(sg, k, rb, bv),
    decreases ra, 1nat,
{
    assert(rperm(kt_eq(0), ra, rb));
    lemma_rsat_tail(sg, k, ra, bv);
    assert forall|l: Seq<char>, i: int|
        #![trigger rcols(rb, l)[i]]
        0 <= i < rcols(rb, l).len() && rcols(rb, l)[i].0 != Typ::Bool implies sat_b(
        sg,
        k,
        rcols(rb, l)[i].1,
        bv,
    ) by {
        let (ca, cb) = (rcols(ra, l), rcols(rb, l));
        assert(cols_rel(kt_eq(0), ca, cb));
        assert(erel(kt_eq(0), ca[i], cb[i]));
        assert forall|n: nat| #[trigger] kt(n, ca[i].1, cb[i].1) by {
            assert(rperm(kt_eq(n), ra, rb));
            assert(cols_rel(kt_eq(n), ca, cb));
            assert(erel(kt_eq(n), ca[i], cb[i]));
        }
        lemma_cols_sat_kall(sg, k, ra, bv, l, i, cb[i].1);
    }
    lemma_rsat_of_cols(sg, k, rb, bv);
}

/// A type related by `kall` to one that satisfies `k` satisfies it: `sat_b` reads a live
/// entry's field, which `kall` relates, and not a dead one's.
pub proof fn lemma_sat_kall(sg: Subst, k: Sort, u: Typ, v: Typ, bv: Seq<u32>)
    requires
        sat_b(sg, k, u, bv),
        kall(u, v),
    ensures
        sat_b(sg, k, v, bv),
    decreases u, 2nat,
{
    assert(kt(1, u, v));
    match (u, v) {
        (Typ::Record(ra), Typ::Record(rb)) => {
            lemma_kall_rows(ra, rb);
            if k != Sort::Any && k != Sort::Literal {
                lemma_rsat_kall(sg, k, ra, rb, bv);
            }
        },
        (Typ::Variant(ra), Typ::Variant(rb)) => {
            lemma_kall_rows(ra, rb);
            if k == Sort::Eq {
                lemma_rsat_kall(sg, k, ra, rb, bv);
            }
        },
        _ => {},
    }
}

} // verus!
