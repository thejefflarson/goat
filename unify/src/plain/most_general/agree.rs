//! Types the unifier made equal read as finite types that agree, and `lemma_finite_unifier`.

use super::*;
use vstd::prelude::*;

verus! {

proof fn lemma_reads_args_agree(
    s: &Store,
    xs: Seq<Typ>,
    ys: Seq<Typ>,
    us: Seq<Typ>,
    vs: Seq<Typ>,
    n1: nat,
    n2: nat,
    nn: nat,
    g: nat,
)
    requires
        eqv_args(s, xs, ys, nn),
        reads_args(s, xs, us, n1),
        reads_args(s, ys, vs, n2),
        forall|i: int| 0 <= i < us.len() ==> rec_free(#[trigger] us[i]),
        forall|i: int| 0 <= i < vs.len() ==> rec_free(#[trigger] vs[i]),
        nn >= g + n1 + n2 + 1,
    ensures
        teq_args_to(us, vs, g),
    decreases nn, 2nat, xs.len(),
{
    reveal_with_fuel(eqv_args, 2);
    reveal_with_fuel(reads_args, 2);
    reveal_with_fuel(teq_args_to, 2);
    lemma_reads_args_at_len(s, xs, us, n1);
    lemma_reads_args_at_len(s, ys, vs, n2);
    if xs.len() > 0 {
        lemma_reads_agree_at(s, xs[0], ys[0], us[0], vs[0], n1, n2, nn, g);
        lemma_reads_args_agree(
            s,
            xs.drop_first(),
            ys.drop_first(),
            us.drop_first(),
            vs.drop_first(),
            n1,
            n2,
            nn,
            g,
        );
    }
}

proof fn lemma_reads_agree_at(
    s: &Store,
    a: Typ,
    b: Typ,
    u: Typ,
    v: Typ,
    n1: nat,
    n2: nat,
    nn: nat,
    g: nat,
)
    requires
        eqv(s, a, b, nn),
        reads(s, a, u, n1),
        reads(s, b, v, n2),
        rec_free(u),
        rec_free(v),
        nn >= g + n1 + n2 + 1,
    ensures
        teq_to(u, v, g),
    decreases nn, 1nat,
{
    reveal_with_fuel(reads, 2);
    reveal_with_fuel(eqv, 2);
    reveal_with_fuel(teq_to, 2);
    if g > 0 {
        if let (Some(x), Some(y)) = (res(s, a), res(s, b)) {
            if !(x is Func || x is Record || x is Variant) {
                assert(u == x);
            }
            if !(y is Func || y is Record || y is Variant) {
                assert(v == y);
            }
            if !(x is Var) && !(y is Var) && (x is Rec || y is Rec) {
                assert(!rec_free(u) || !rec_free(v));
            }
            if !(x is Func || x is Record || x is Variant) && !(y is Func || y is Record
                || y is Variant) {
                assert(x == y);
                assert(teq_to(u, v, g));
            }
            if x is Func && y is Func {
                assert(u is Func && v is Func);
            }
            if x is Record && y is Record {
                assert(u is Record && v is Record);
            }
            if x is Variant && y is Variant {
                assert(u is Variant && v is Variant);
            }
        }
        if let (Some(Typ::Func(xs, r)), Some(Typ::Func(ys, q))) = (res(s, a), res(s, b)) {
            if let (Typ::Func(us, ur), Typ::Func(vs, vr)) = (u, v) {
                lemma_reads_args_agree(
                    s,
                    xs,
                    ys,
                    us,
                    vs,
                    (n1 - 1) as nat,
                    (n2 - 1) as nat,
                    (nn - 1) as nat,
                    (g - 1) as nat,
                );
                lemma_reads_agree_at(
                    s,
                    *r,
                    *q,
                    *ur,
                    *vr,
                    (n1 - 1) as nat,
                    (n2 - 1) as nat,
                    (nn - 1) as nat,
                    (g - 1) as nat,
                );
                assert(teq_to(u, v, g));
            }
        }
        if let (Some(Typ::Record(ra)), Some(Typ::Record(rb))) = (res(s, a), res(s, b)) {
            if let (Typ::Record(ua), Typ::Record(ub)) = (u, v) {
                lemma_reads_rw_agree(
                    s,
                    ra,
                    rb,
                    ua,
                    ub,
                    (n1 - 1) as nat,
                    (n2 - 1) as nat,
                    (nn - 1) as nat,
                    (g - 1) as nat,
                );
                assert(teq_to(u, v, g));
            }
        }
        if let (Some(Typ::Variant(ra)), Some(Typ::Variant(rb))) = (res(s, a), res(s, b)) {
            if let (Typ::Variant(ua), Typ::Variant(ub)) = (u, v) {
                lemma_reads_rw_agree(
                    s,
                    ra,
                    rb,
                    ua,
                    ub,
                    (n1 - 1) as nat,
                    (n2 - 1) as nat,
                    (nn - 1) as nat,
                    (g - 1) as nat,
                );
                assert(teq_to(u, v, g));
            }
        }
    }
}

/// A row that reads as a row with no entry of uncertain presence has none ahead of the entry
/// `rfind_m` finds, so `rfind_k` finds the same.
proof fn lemma_rfind_m_k(s: &Store, rb: Rw, ub: Rw, l: Seq<char>, k: nat, m: nat)
    requires
        reads_rw(s, rb, ub, m),
        rec_free_rw(ub),
        rfind_m(s, rb, l, k) is Some,
    ensures
        rfind_k(s, rb, l, k) == rfind_m(s, rb, l, k),
    decreases k,
{
    reveal_with_fuel(reads_rw, 2);
    if let Some(Rw::Ext(l2, t, f, rest)) = rres(s, rb) {
        if l2 != l {
            if let Rw::Ext(_, _, _, ur) = ub {
                lemma_rfind_m_k(s, *rest, *ur, l, (k - 1) as nat, (m - 1) as nat);
            }
        }
    }
}

/// The entry that `rfind_k` finds in a row is the entry `rfind_t` finds in what the row reads
/// as, and the row without it reads as the reading without it.
proof fn lemma_reads_rw_find(s: &Store, rb: Rw, ub: Rw, l: Seq<char>, k: nat, m: nat)
    requires
        reads_rw(s, rb, ub, m),
        rfind_k(s, rb, l, k) is Some,
        rec_free_rw(ub),
    ensures
        rfind_t(ub, l) is Some,
        rec_free(rfind_t(ub, l)->Some_0.0),
        rec_free(rfind_t(ub, l)->Some_0.1),
        rec_free_rw(rfind_t(ub, l)->Some_0.2),
        m > 0,
        reads(s, rfind_k(s, rb, l, k)->Some_0.0, rfind_t(ub, l)->Some_0.0, (m - 1) as nat),
        reads(s, rfind_k(s, rb, l, k)->Some_0.1, rfind_t(ub, l)->Some_0.1, (m - 1) as nat),
        reads_rw(s, rfind_k(s, rb, l, k)->Some_0.2, rfind_t(ub, l)->Some_0.2, m),
    decreases k,
{
    reveal_with_fuel(reads_rw, 2);
    if let Some(Rw::Ext(l2, t, mm, rest)) = rres(s, rb) {
        if let Rw::Ext(l3, tu, fu, ru) = ub {
            if l2 == l {
                lemma_reads_rw_mono(s, *rest, *ru, (m - 1) as nat, m);
            } else {
                lemma_reads_rw_find(s, *rest, *ru, l, (k - 1) as nat, (m - 1) as nat);
                let f = rfind_k(s, *rest, l, (k - 1) as nat)->Some_0;
                let g = rfind_t(*ru, l)->Some_0;
                lemma_reads_mono(s, f.0, g.0, (m - 2) as nat, (m - 1) as nat);
                lemma_reads_mono(s, f.1, g.1, (m - 2) as nat, (m - 1) as nat);
                let fe = Rw::Ext(l2, t, mm, Box::new(f.2));
                lemma_rres_of_stuck(s, fe);
                assert(reads_rw(s, fe, Rw::Ext(l3, tu, fu, Box::new(g.2)), m));
            }
        }
    }
}

proof fn lemma_reads_rw_agree(
    s: &Store,
    ra: Rw,
    rb: Rw,
    ua: Rw,
    ub: Rw,
    m1: nat,
    m2: nat,
    nn: nat,
    g: nat,
)
    requires
        eqv_rw(s, ra, rb, nn),
        reads_rw(s, ra, ua, m1),
        reads_rw(s, rb, ub, m2),
        rec_free_rw(ua),
        rec_free_rw(ub),
        nn >= g + m1 + m2 + 1,
    ensures
        req_to(ua, ub, g),
    decreases nn, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    reveal_with_fuel(eqv_rw, 2);
    reveal_with_fuel(req_to, 2);
    if g > 0 {
        if let (Some(Rw::Ext(l1, t, f1, r1)), Some(Rw::Ext(l2, u, f2, r2))) = (
            rres(s, ra),
            rres(s, rb),
        ) {
            if let (Rw::Ext(k1, tu, fu, ru), Rw::Ext(k2, tv, fv, rv)) = (ua, ub) {
                assert(m1 > 0 && m2 > 0);
                let (n1, n2, n3, g1) = (
                    (m1 - 1) as nat,
                    (m2 - 1) as nat,
                    (nn - 1) as nat,
                    (g - 1) as nat,
                );
                if l1 == l2 {
                    lemma_reads_agree_at(s, *t, *u, *tu, *tv, n1, n2, n3, g1);
                    lemma_reads_agree_at(s, *f1, *f2, *fu, *fv, n1, n2, n3, g1);
                    lemma_reads_rw_agree(s, *r1, *r2, *ru, *rv, n1, n2, n3, g1);
                } else if eqv_swap(s, l1, *t, *f1, *r1, rb, n3) {
                    let k = choose|k: nat|
                        #![trigger rfind_m(s, rb, l1, k)]
                        rfind_m(s, rb, l1, k) is Some && eqv(
                            s,
                            *t,
                            rfind_m(s, rb, l1, k)->Some_0.0,
                            n3,
                        ) && eqv(s, *f1, rfind_m(s, rb, l1, k)->Some_0.1, n3) && eqv_rw(
                            s,
                            *r1,
                            rfind_m(s, rb, l1, k)->Some_0.2,
                            n3,
                        );
                    lemma_rfind_m_k(s, rb, ub, l1, k, m2);
                    lemma_reads_rw_find(s, rb, ub, l1, k, m2);
                    assert(rec_free_rw(ub));
                    let f = rfind_k(s, rb, l1, k)->Some_0;
                    let w = rfind_t(ub, l1)->Some_0;
                    lemma_reads_agree_at(s, *t, f.0, *tu, w.0, n1, n2, n3, g1);
                    lemma_reads_agree_at(s, *f1, f.1, *fu, w.1, n1, n2, n3, g1);
                    lemma_reads_rw_agree(s, *r1, f.2, *ru, w.2, n1, m2, n3, g1);
                } else {
                    let k = choose|k: nat|
                        #![trigger rfind_m(s, ra, l2, k)]
                        rfind_m(s, ra, l2, k) is Some && eqv(
                            s,
                            *u,
                            rfind_m(s, ra, l2, k)->Some_0.0,
                            n3,
                        ) && eqv(s, *f2, rfind_m(s, ra, l2, k)->Some_0.1, n3) && eqv_rw(
                            s,
                            *r2,
                            rfind_m(s, ra, l2, k)->Some_0.2,
                            n3,
                        );
                    lemma_rfind_m_k(s, ra, ua, l2, k, m1);
                    lemma_reads_rw_find(s, ra, ua, l2, k, m1);
                    let f = rfind_k(s, ra, l2, k)->Some_0;
                    let w = rfind_t(ua, l2)->Some_0;
                    lemma_reads_agree_at(s, *u, f.0, *tv, w.0, n2, n1, n3, g1);
                    lemma_reads_agree_at(s, *f2, f.1, *fv, w.1, n2, n1, n3, g1);
                    lemma_reads_rw_agree(s, *r2, f.2, *rv, w.2, n2, m1, n3, g1);
                }
            }
        }
    }
}

/// Types the unifier made equal, and that read as finite types, read as finite types that are
/// equal up to `req` in their rows.
pub proof fn lemma_reads_agree(s: &Store, a: Typ, b: Typ, u: Typ, v: Typ, n: nat)
    requires
        sound(s, a, b),
        reads(s, a, u, n),
        reads(s, b, v, n),
        rec_free(u),
        rec_free(v),
    ensures
        teq_req(u, v),
{
    assert forall|g: nat| #[trigger] teq_to(u, v, g) by {
        let nn = g + n + n + 1;
        assert(eqv(s, a, b, nn));
        lemma_reads_agree_at(s, a, b, u, v, n, n, nn, g);
    }
}

/// A substitution that extends the store stands for each type as it stands for what the store
/// reads the type as, up to `req`: it factors through the store.
pub proof fn lemma_factors(sg: Subst, s: &Store, t: Typ, u: Typ, n: nat)
    requires
        respects(sg, s),
        reads(s, t, u, n),
        rec_free(u),
    ensures
        kall(apply(sg, t), apply(sg, u)),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let r = res(s, t)->Some_0;
    lemma_apply_res(sg, s, t, r);
    lemma_kall_refl(apply(sg, r));
    if let (Typ::Func(xs, rr), Typ::Func(us, ur)) = (r, u) {
        lemma_reads_args_at_len(s, xs, us, (n - 1) as nat);
        lemma_factors(sg, s, *rr, *ur, (n - 1) as nat);
        if let (Typ::Func(axs, ar), Typ::Func(aus, aur)) = (apply(sg, r), apply(sg, u)) {
            assert forall|i: int| 0 <= i < axs.len() implies #[trigger] kall(axs[i], aus[i]) by {
                lemma_reads_args_at(s, xs, us, (n - 1) as nat, i);
                lemma_factors(sg, s, xs[i], us[i], (n - 1) as nat);
            }
            lemma_kall_func(axs, *ar, aus, *aur);
        }
    }
    if let (Typ::Record(ra), Typ::Record(ua)) = (r, u) {
        lemma_factors_rw(sg, s, ra, ua, (n - 1) as nat);
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, ua));
    }
    if let (Typ::Variant(ra), Typ::Variant(ua)) = (r, u) {
        lemma_factors_rw(sg, s, ra, ua, (n - 1) as nat);
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, ua));
    }
    lemma_kall_trans(apply(sg, t), apply(sg, r), apply(sg, u));
}

proof fn lemma_factors_rw(sg: Subst, s: &Store, ra: Rw, ua: Rw, n: nat)
    requires
        respects(sg, s),
        reads_rw(s, ra, ua, n),
        rec_free_rw(ua),
    ensures
        kr_all(apply_rw(sg, ra), apply_rw(sg, ua)),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, ra)->Some_0;
    lemma_apply_rres(sg, s, ra, h);
    lemma_kr_all_refl(apply_rw(sg, h));
    if let (Rw::Ext(l1, t, f1, r1), Rw::Ext(l2, u, f2, r2)) = (h, ua) {
        lemma_factors(sg, s, *t, *u, (n - 1) as nat);
        lemma_factors(sg, s, *f1, *f2, (n - 1) as nat);
        lemma_factors_rw(sg, s, *r1, *r2, (n - 1) as nat);
        lemma_kr_all_cons(
            l1,
            apply(sg, *t),
            apply(sg, *f1),
            apply_rw(sg, *r1),
            apply(sg, *u),
            apply(sg, *f2),
            apply_rw(sg, *r2),
        );
    }
    lemma_kr_all_trans(apply_rw(sg, ra), apply_rw(sg, h), apply_rw(sg, ua));
}

pub(in crate::plain) proof fn lemma_reads_args_at_len(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat)
    requires
        reads_args(s, xs, us, n),
    ensures
        xs.len() == us.len(),
    decreases xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        lemma_reads_args_at_len(s, xs.drop_first(), us.drop_first(), n);
    }
}

/// When every type reads as a finite type, two types the unifier made equal read as the same
/// finite type.
pub proof fn lemma_finite_unifier(s: &Store, a: Typ, b: Typ)
    requires
        fin(s),
        sound(s, a, b),
    ensures
        exists|n: nat, u: Typ, v: Typ|
            reads(s, a, u, n) && reads(s, b, v, n) && (rec_free(u) && rec_free(v) ==> teq_req(u, v)),
{
    assert(has_reading(s, a));
    assert(has_reading(s, b));
    let (n1, u) = choose|n: nat, u: Typ| reads(s, a, u, n);
    let (n2, v) = choose|n: nat, v: Typ| reads(s, b, v, n);
    let n = if n1 > n2 {
        n1
    } else {
        n2
    };
    lemma_reads_mono(s, a, u, n1, n);
    lemma_reads_mono(s, b, v, n2, n);
    if rec_free(u) && rec_free(v) {
        lemma_reads_agree(s, a, b, u, v, n);
    }
}

} // verus!
