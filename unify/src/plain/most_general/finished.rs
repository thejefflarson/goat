//! Finished types equal to every depth: `teq_to` and `req_to`, and their agreement with `kall`.

use super::*;
use vstd::prelude::*;

verus! {

/// The type has no recursive type and no entry of uncertain presence in it.
pub open spec fn rec_free(t: Typ) -> bool
    decreases t,
{
    match t {
        Typ::Func(us, r) => (forall|i: int| 0 <= i < us.len() ==> rec_free(#[trigger] us[i]))
            && rec_free(*r),
        Typ::Record(r) | Typ::Variant(r) => rec_free_rw(r),
        Typ::Rec(..) => false,
        _ => true,
    }
}

pub open spec fn rec_free_rw(r: Rw) -> bool
    decreases r,
{
    match r {
        Rw::Ext(_, t, m, rest) => rec_free(*t) && rec_free(*m) && rec_free_rw(*rest),
        Rw::Maybe(..) => false,
        _ => true,
    }
}

/// `eqv` of two finished types, to `n` levels: the same shape, with rows equal up to `req`
/// (`req_to`). Any other pair is equal when it is the same type.
pub open spec fn teq_to(u: Typ, v: Typ, n: nat) -> bool
    decreases n, 1nat,
{
    if n == 0 {
        true
    } else {
        match (u, v) {
            (Typ::Func(xs, r), Typ::Func(ys, q)) => {
                teq_args_to(xs, ys, (n - 1) as nat) && teq_to(*r, *q, (n - 1) as nat)
            },
            (Typ::Record(ra), Typ::Record(rb)) => req_to(ra, rb, (n - 1) as nat),
            (Typ::Variant(ra), Typ::Variant(rb)) => req_to(ra, rb, (n - 1) as nat),
            _ => u == v,
        }
    }
}

/// The two argument lists have one length and are `teq_to` pairwise.
pub open spec fn teq_args_to(xs: Seq<Typ>, ys: Seq<Typ>, n: nat) -> bool
    decreases n, 2nat, xs.len(),
{
    if xs.len() != ys.len() {
        false
    } else if xs.len() == 0 {
        true
    } else {
        teq_to(xs[0], ys[0], n) && teq_args_to(xs.drop_first(), ys.drop_first(), n)
    }
}

/// `eqv_rw` of two finished rows.
pub open spec fn req_to(ra: Rw, rb: Rw, n: nat) -> bool
    decreases n, 2nat,
{
    if n == 0 {
        true
    } else {
        match (ra, rb) {
            (Rw::Ext(l1, t, m1, r1), Rw::Ext(l2, u, m2, r2)) => {
                if l1 == l2 {
                    teq_to(*t, *u, (n - 1) as nat) && teq_to(*m1, *m2, (n - 1) as nat) && req_to(
                        *r1,
                        *r2,
                        (n - 1) as nat,
                    )
                } else {
                    req_swap_to(l1, *t, *m1, *r1, rb, (n - 1) as nat) || req_swap_to(
                        l2,
                        *u,
                        *m2,
                        *r2,
                        ra,
                        (n - 1) as nat,
                    )
                }
            },
            _ => ra == rb,
        }
    }
}

/// `eqv_swap` of a finished row.
pub open spec fn req_swap_to(l: Seq<char>, t: Typ, m: Typ, r: Rw, other: Rw, n: nat) -> bool
    decreases n, 3nat,
{
    match rfind_t(other, l) {
        Some((ft, fm, fr)) => teq_to(t, ft, n) && teq_to(m, fm, n) && req_to(r, fr, n),
        None => false,
    }
}

/// Two finished types are equal to every depth, up to `req` in their rows.
pub open spec fn teq_req(u: Typ, v: Typ) -> bool {
    forall|n: nat| #[trigger] teq_to(u, v, n)
}

proof fn lemma_teq_args_all(xs: Seq<Typ>, ys: Seq<Typ>, n: nat)
    requires
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] teq_to(xs[i], ys[i], n),
    ensures
        teq_args_to(xs, ys, n),
    decreases xs.len(),
{
    reveal_with_fuel(teq_args_to, 2);
    if xs.len() > 0 {
        assert forall|i: int|
            0 <= i < xs.drop_first().len() implies #[trigger] teq_to(
            xs.drop_first()[i],
            ys.drop_first()[i],
            n,
        ) by {
            assert(xs.drop_first()[i] == xs[i + 1]);
            assert(ys.drop_first()[i] == ys[i + 1]);
            assert(teq_to(xs[i + 1], ys[i + 1], n));
        }
        assert(teq_to(xs[0], ys[0], n));
        lemma_teq_args_all(xs.drop_first(), ys.drop_first(), n);
    }
}

/// Rows related up to reordering to `n - 1` levels (`rperm`) satisfy `req_to` to `n` levels.
proof fn lemma_rperm_req_to(n: nat, ra: Rw, rb: Rw, k: nat)
    requires
        rec_free_rw(ra),
        rec_free_rw(rb),
        n > 0,
        rperm(kt_eq((n - 1) as nat), ra, rb),
        k <= n,
    ensures
        req_to(ra, rb, k),
    decreases n, 0nat, ra,
{
    reveal_with_fuel(req_to, 2);
    if k > 0 {
        let m = (n - 1) as nat;
        match ra {
            Rw::Ext(l, t, m1, r1) => {
                lemma_rperm_find(kt_eq(m), l, *t, *m1, *r1, rb);
                lemma_rfind_cols(rb, l);
                if let Some((ft, fm, fr)) = rfind_t(rb, l) {
                    lemma_rec_free_find(rb, l);
                    lemma_kt_teq_to(m, *t, ft, (k - 1) as nat);
                    lemma_kt_teq_to(m, *m1, fm, (k - 1) as nat);
                    lemma_rperm_req_to(n, *r1, fr, (k - 1) as nat);
                    if let Rw::Ext(l2, u, m2, r2) = rb {
                        if l2 != l {
                            assert(req_swap_to(l, *t, *m1, *r1, rb, (k - 1) as nat));
                        }
                    }
                }
            },
            _ => {
                lemma_rperm_end(kt_eq(m), ra, rb);
                if let Rw::Ext(l, ..) = rb {
                    assert(rcols(rb, l).len() > 0);
                }
            },
        }
    }
}

proof fn lemma_rec_free_find(r: Rw, l: Seq<char>)
    requires
        rec_free_rw(r),
        rfind_t(r, l) is Some,
    ensures
        rec_free(rfind_t(r, l)->Some_0.0),
        rec_free(rfind_t(r, l)->Some_0.1),
        rec_free_rw(rfind_t(r, l)->Some_0.2),
    decreases r,
{
    if let Rw::Ext(l2, _, _, rest) = r {
        if l2 != l {
            lemma_rec_free_find(*rest, l);
        }
    }
}

/// Types related to `n` levels up to reordering satisfy `teq_to` to every depth up to `n`.
proof fn lemma_kt_teq_to(n: nat, u: Typ, v: Typ, k: nat)
    requires
        rec_free(u),
        rec_free(v),
        kt(n, u, v),
        k <= n,
    ensures
        teq_to(u, v, k),
    decreases n, 1nat,
{
    reveal_with_fuel(kt, 2);
    reveal_with_fuel(teq_to, 2);
    if k > 0 {
        let m = (n - 1) as nat;
        match (u, v) {
            (Typ::Func(xs, r), Typ::Func(ys, q)) => {
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] teq_to(
                    xs[i],
                    ys[i],
                    (k - 1) as nat,
                ) by {
                    lemma_kt_args_at(m, xs, ys, i);
                    lemma_kt_teq_to(m, xs[i], ys[i], (k - 1) as nat);
                }
                lemma_teq_args_all(xs, ys, (k - 1) as nat);
                lemma_kt_teq_to(m, *r, *q, (k - 1) as nat);
            },
            (Typ::Record(ra), Typ::Record(rb)) => lemma_rperm_req_to(n, ra, rb, (k - 1) as nat),
            (Typ::Variant(ra), Typ::Variant(rb)) => lemma_rperm_req_to(n, ra, rb, (k - 1) as nat),
            _ => {},
        }
    }
}

/// Types related to every depth up to reordering are `teq_req`.
pub proof fn lemma_kall_teq_req(u: Typ, v: Typ)
    requires
        rec_free(u),
        rec_free(v),
        kall(u, v),
    ensures
        teq_req(u, v),
{
    assert forall|n: nat| #[trigger] teq_to(u, v, n) by {
        lemma_kt_teq_to(n, u, v, n);
    }
}

proof fn lemma_teq_args_at(xs: Seq<Typ>, ys: Seq<Typ>, n: nat, i: int)
    requires
        teq_args_to(xs, ys, n),
        0 <= i < xs.len(),
    ensures
        teq_to(xs[i], ys[i], n),
    decreases xs.len(),
{
    if i > 0 {
        lemma_teq_args_at(xs.drop_first(), ys.drop_first(), n, i - 1);
    }
}

/// `teq_to` to one more level gives `teq_to` to one less.
proof fn lemma_teq_to_mono(n: nat, u: Typ, v: Typ)
    requires
        teq_to(u, v, n + 1),
    ensures
        teq_to(u, v, n),
    decreases n, 1nat,
{
    reveal_with_fuel(teq_to, 2);
    if n > 0 {
        let k = (n - 1) as nat;
        match (u, v) {
            (Typ::Func(xs, r), Typ::Func(ys, q)) => {
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] teq_to(
                    xs[i],
                    ys[i],
                    k,
                ) by {
                    lemma_teq_args_at(xs, ys, n, i);
                    lemma_teq_to_mono(k, xs[i], ys[i]);
                }
                lemma_teq_args_all(xs, ys, k);
                lemma_teq_to_mono(k, *r, *q);
            },
            (Typ::Record(ra), Typ::Record(rb)) => lemma_req_to_mono(k, ra, rb),
            (Typ::Variant(ra), Typ::Variant(rb)) => lemma_req_to_mono(k, ra, rb),
            _ => {},
        }
    }
}

proof fn lemma_req_to_mono(n: nat, ra: Rw, rb: Rw)
    requires
        req_to(ra, rb, n + 1),
    ensures
        req_to(ra, rb, n),
    decreases n, 2nat,
{
    reveal_with_fuel(req_to, 2);
    if n > 0 {
        if let (Rw::Ext(l1, t, m1, r1), Rw::Ext(l2, u, m2, r2)) = (ra, rb) {
            let k = (n - 1) as nat;
            if l1 == l2 {
                lemma_teq_to_mono(k, *t, *u);
                lemma_teq_to_mono(k, *m1, *m2);
                lemma_req_to_mono(k, *r1, *r2);
            } else {
                if req_swap_to(l1, *t, *m1, *r1, rb, n) {
                    lemma_req_swap_to_mono(k, l1, *t, *m1, *r1, rb);
                }
                if req_swap_to(l2, *u, *m2, *r2, ra, n) {
                    lemma_req_swap_to_mono(k, l2, *u, *m2, *r2, ra);
                }
            }
        }
    }
}

proof fn lemma_req_swap_to_mono(n: nat, l: Seq<char>, t: Typ, m: Typ, r: Rw, other: Rw)
    requires
        req_swap_to(l, t, m, r, other, n + 1),
    ensures
        req_swap_to(l, t, m, r, other, n),
    decreases n, 3nat,
{
    if let Some((ft, fm, fr)) = rfind_t(other, l) {
        lemma_teq_to_mono(n, t, ft);
        lemma_teq_to_mono(n, m, fm);
        lemma_req_to_mono(n, r, fr);
    }
}

proof fn lemma_req_swap_to_down(
    l: Seq<char>,
    t: Typ,
    m: Typ,
    r: Rw,
    other: Rw,
    n: nat,
    k: nat,
)
    requires
        k <= n,
        req_swap_to(l, t, m, r, other, n),
    ensures
        req_swap_to(l, t, m, r, other, k),
    decreases n - k,
{
    if k < n {
        lemma_req_swap_to_mono((n - 1) as nat, l, t, m, r, other);
        lemma_req_swap_to_down(l, t, m, r, other, (n - 1) as nat, k);
    }
}

pub open spec fn rlen(r: Rw) -> nat
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => 1 + rlen(*rest),
        Rw::Maybe(_, _, _, _, rest) => 1 + rlen(*rest),
        _ => 0,
    }
}

proof fn lemma_rfind_len(r: Rw, l: Seq<char>)
    ensures
        match rfind_t(r, l) {
            Some((_, _, fr)) => (r is Ext || r is Maybe) && rlen(fr) + 1 == rlen(r),
            None => true,
        },
    decreases r,
{
    match r {
        Rw::Ext(l2, _, _, rest) => if l2 != l {
            lemma_rfind_len(*rest, l);
        },
        Rw::Maybe(l2, _, _, _, rest) => if l2 != l {
            lemma_rfind_len(*rest, l);
        },
        _ => {},
    }
}

/// Rows equal to every depth under `req_to` are related at every level by `kt` up to reordering,
/// given that their fields are.
proof fn lemma_req_inv(m: nat, ra: Rw, rb: Rw)
    requires
        forall|n: nat| #[trigger] req_to(ra, rb, n),
    ensures
        rperm(kt_eq(m), ra, rb),
    decreases m + 1, 1nat, rlen(ra) + rlen(rb),
{
    reveal_with_fuel(req_to, 2);
    let eq = kt_eq(m);
    assert forall|a: Typ| #[trigger] eq(a, a) by {
        lemma_kt_refl(m, a);
    }
    assert forall|a: Typ, b: Typ| eq(a, b) implies #[trigger] eq(b, a) by {
        lemma_kt_sym(m, a, b);
    }
    assert(req_to(ra, rb, 1));
    match ra {
        Rw::Ext(l, t, m1, r1) => {
            if let Rw::Ext(l2, u, m2, r2) = rb {
                if l == l2 {
                    assert forall|n: nat| #[trigger] teq_to(*t, *u, n) by {
                        assert(req_to(ra, rb, n + 1));
                    }
                    assert forall|n: nat| #[trigger] teq_to(*m1, *m2, n) by {
                        assert(req_to(ra, rb, n + 1));
                    }
                    assert forall|n: nat| #[trigger] req_to(*r1, *r2, n) by {
                        assert(req_to(ra, rb, n + 1));
                    }
                    lemma_teq_req_kt(m, *t, *u);
                    lemma_teq_req_kt(m, *m1, *m2);
                    lemma_req_inv(m, *r1, *r2);
                    assert(rfind_t(rb, l) == Some((*u, *m2, *r2)));
                    lemma_rperm_find(eq, l, *t, *m1, *r1, rb);
                } else if forall|n: nat| #[trigger] req_swap_to(l, *t, *m1, *r1, rb, n) {
                    assert(req_swap_to(l, *t, *m1, *r1, rb, 0));
                    if let Some((ft, fm, fr)) = rfind_t(rb, l) {
                        assert forall|n: nat| #[trigger] teq_to(*t, ft, n) by {
                            assert(req_swap_to(l, *t, *m1, *r1, rb, n));
                        }
                        assert forall|n: nat| #[trigger] teq_to(*m1, fm, n) by {
                            assert(req_swap_to(l, *t, *m1, *r1, rb, n));
                        }
                        assert forall|n: nat| #[trigger] req_to(*r1, fr, n) by {
                            assert(req_swap_to(l, *t, *m1, *r1, rb, n));
                        }
                        lemma_rfind_len(rb, l);
                        lemma_teq_req_kt(m, *t, ft);
                        lemma_teq_req_kt(m, *m1, fm);
                        lemma_req_inv(m, *r1, fr);
                        lemma_rperm_find(eq, l, *t, *m1, *r1, rb);
                    }
                } else {
                    let n0 = choose|n: nat| !req_swap_to(l, *t, *m1, *r1, rb, n);
                    assert forall|n: nat| #[trigger] req_swap_to(l2, *u, *m2, *r2, ra, n) by {
                        let big = if n > n0 {
                            n
                        } else {
                            n0
                        };
                        assert(req_to(ra, rb, big + 1));
                        if req_swap_to(l, *t, *m1, *r1, rb, big) {
                            lemma_req_swap_to_down(l, *t, *m1, *r1, rb, big, n0);
                        }
                        assert(req_swap_to(l2, *u, *m2, *r2, ra, big));
                        lemma_req_swap_to_down(l2, *u, *m2, *r2, ra, big, n);
                    }
                    assert(req_swap_to(l2, *u, *m2, *r2, ra, 0));
                    if let Some((ft, fm, fr)) = rfind_t(ra, l2) {
                        assert forall|n: nat| #[trigger] teq_to(*u, ft, n) by {
                            assert(req_swap_to(l2, *u, *m2, *r2, ra, n));
                        }
                        assert forall|n: nat| #[trigger] teq_to(*m2, fm, n) by {
                            assert(req_swap_to(l2, *u, *m2, *r2, ra, n));
                        }
                        assert forall|n: nat| #[trigger] req_to(*r2, fr, n) by {
                            assert(req_swap_to(l2, *u, *m2, *r2, ra, n));
                        }
                        lemma_rfind_len(ra, l2);
                        lemma_teq_req_kt(m, *u, ft);
                        lemma_teq_req_kt(m, *m2, fm);
                        lemma_req_inv(m, *r2, fr);
                        lemma_rperm_find(eq, l2, *u, *m2, *r2, ra);
                        lemma_rperm_sym(eq, rb, ra);
                    }
                }
            }
        },
        _ => {
            assert(ra == rb);
            lemma_rperm_refl(eq, ra);
        },
    }
}

/// Finished types that are `teq_req` are related to every depth `n` by `kt`.
proof fn lemma_teq_req_kt(n: nat, u: Typ, v: Typ)
    requires
        forall|k: nat| #[trigger] teq_to(u, v, k),
    ensures
        kt(n, u, v),
    decreases n, 2nat,
{
    reveal_with_fuel(kt, 2);
    reveal_with_fuel(teq_to, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        assert(teq_to(u, v, 1));
        match (u, v) {
            (Typ::Func(xs, r), Typ::Func(ys, q)) => {
                assert(xs.len() == ys.len());
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kt(m, xs[i], ys[i]) by {
                    assert forall|k: nat| #[trigger] teq_to(xs[i], ys[i], k) by {
                        assert(teq_to(u, v, k + 1));
                        lemma_teq_args_at(xs, ys, k, i);
                    }
                    lemma_teq_req_kt(m, xs[i], ys[i]);
                }
                lemma_kt_args_all(m, xs, ys);
                assert forall|k: nat| #[trigger] teq_to(*r, *q, k) by {
                    assert(teq_to(u, v, k + 1));
                }
                lemma_teq_req_kt(m, *r, *q);
            },
            (Typ::Record(ra), Typ::Record(rb)) => {
                assert forall|k: nat| #[trigger] req_to(ra, rb, k) by {
                    assert(teq_to(u, v, k + 1));
                }
                lemma_req_inv(m, ra, rb);
            },
            (Typ::Variant(ra), Typ::Variant(rb)) => {
                assert forall|k: nat| #[trigger] req_to(ra, rb, k) by {
                    assert(teq_to(u, v, k + 1));
                }
                lemma_req_inv(m, ra, rb);
            },
            _ => {},
        }
    }
}

/// `teq_req` is `kall`: finished types equal to every depth under `req_to` are related at every
/// level up to reordering, so `teq_req` is an equivalence relation.
pub proof fn lemma_teq_req_kall(u: Typ, v: Typ)
    requires
        teq_req(u, v),
    ensures
        kall(u, v),
{
    assert forall|n: nat| #[trigger] kt(n, u, v) by {
        lemma_teq_req_kt(n, u, v);
    }
}

pub proof fn lemma_req_trans(u: Typ, v: Typ, w: Typ)
    requires
        rec_free(u),
        rec_free(v),
        rec_free(w),
        teq_req(u, v),
        teq_req(v, w),
    ensures
        teq_req(u, w),
{
    lemma_teq_req_kall(u, v);
    lemma_teq_req_kall(v, w);
    lemma_kall_trans(u, v, w);
    lemma_kall_teq_req(u, w);
}

} // verus!
