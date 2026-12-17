//! What a type reads as through the store, to a finite depth, and `full`, the type with every
//! binding applied: the readings are unique, stay below the limit, leave no bound variable
//! behind, and `full` commutes with the type constructors.

use super::*;
use vstd::prelude::*;

verus! {

/// `t` reads as the finite type `u`, to `n` levels of constructors, under the substitution.
pub open spec fn reads(s: &Store, t: Typ, u: Typ, n: nat) -> bool
    decreases n, 1nat,
{
    match res(s, t) {
        Some(Typ::Func(xs, r)) => match u {
            Typ::Func(us, ur) => n > 0 && reads_args(s, xs, us, (n - 1) as nat) && reads(
                s,
                *r,
                *ur,
                (n - 1) as nat,
            ),
            _ => false,
        },
        Some(Typ::Record(ra)) => match u {
            Typ::Record(ua) => n > 0 && reads_rw(s, ra, ua, (n - 1) as nat),
            _ => false,
        },
        Some(Typ::Variant(ra)) => match u {
            Typ::Variant(ua) => n > 0 && reads_rw(s, ra, ua, (n - 1) as nat),
            _ => false,
        },
        Some(rb) => u == rb,
        None => false,
    }
}

/// The row, read through the substitution of row variables, reads as `ua`, entry by entry,
/// to `n` levels (each entry takes one); a row that is not an extension reads as itself.
pub open spec fn reads_rw(s: &Store, ra: Rw, ua: Rw, n: nat) -> bool
    decreases n, 2nat,
{
    match rres(s, ra) {
        Some(Rw::Ext(l1, t, f1, r1)) => match ua {
            Rw::Ext(l2, u, f2, r2) => {
                n > 0 && l1 == l2 && reads(s, *t, *u, (n - 1) as nat) && reads(
                    s,
                    *f1,
                    *f2,
                    (n - 1) as nat,
                ) && reads_rw(s, *r1, *r2, (n - 1) as nat)
            },
            _ => false,
        },
        Some(Rw::Maybe(l1, p1, t, f1, r1)) => match ua {
            Rw::Maybe(l2, p2, u, f2, r2) => {
                n > 0 && l1 == l2 && reads(s, *p1, *p2, (n - 1) as nat) && reads(
                    s,
                    *t,
                    *u,
                    (n - 1) as nat,
                ) && reads(s, *f1, *f2, (n - 1) as nat) && reads_rw(s, *r1, *r2, (n - 1) as nat)
            },
            _ => false,
        },
        Some(h) => ua == h,
        None => false,
    }
}

pub open spec fn reads_args(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat) -> bool
    decreases n, 2nat, xs.len(),
{
    if xs.len() != us.len() {
        false
    } else if xs.len() == 0 {
        true
    } else {
        reads(s, xs[0], us[0], n) && reads_args(s, xs.drop_first(), us.drop_first(), n)
    }
}

/// `u` is `t` with the store's bindings applied, read to some depth (`t`'s finite reading).
pub open spec fn is_full(s: &Store, t: Typ, u: Typ) -> bool {
    exists|n: nat| reads(s, t, u, n)
}

/// The same for a row.
pub open spec fn is_full_rw(s: &Store, r: Rw, u: Rw) -> bool {
    exists|n: nat| reads_rw(s, r, u, n)
}

/// `t` with every binding of the store applied, the type Coq's W hands to `unify_tD`. The premises
/// `ps_a`, `ld_t`, `af_t` and `rows_agree` are asked of it, not of `t`: none of them passes from a
/// variable to what the store binds it to (`example_rows_agree_not_through_binding`). It is
/// meaningful when `fin(s)`, which gives `t` a reading (`lemma_full_reads`); its parts are the
/// `full` of the parts of `t` (`lemma_full_func`, `lemma_full_record`, `lemma_full_rw_ext`).
pub open spec fn full(s: &Store, t: Typ) -> Typ {
    choose|u: Typ| is_full(s, t, u)
}

/// `full` of a row.
pub open spec fn full_rw(s: &Store, r: Rw) -> Rw {
    choose|u: Rw| is_full_rw(s, r, u)
}

proof fn lemma_reads_unique(s: &Store, t: Typ, u: Typ, n: nat, v: Typ, m: nat)
    requires
        reads(s, t, u, n),
        reads(s, t, v, m),
    ensures
        u == v,
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    match res(s, t) {
        Some(Typ::Func(xs, r)) => {
            if let (Typ::Func(us, ur), Typ::Func(vs, vr)) = (u, v) {
                lemma_reads_args_unique(s, xs, us, (n - 1) as nat, vs, (m - 1) as nat);
                lemma_reads_unique(s, *r, *ur, (n - 1) as nat, *vr, (m - 1) as nat);
            }
        },
        Some(Typ::Record(ra)) => {
            if let (Typ::Record(ua), Typ::Record(va)) = (u, v) {
                lemma_reads_rw_unique(s, ra, ua, (n - 1) as nat, va, (m - 1) as nat);
            }
        },
        Some(Typ::Variant(ra)) => {
            if let (Typ::Variant(ua), Typ::Variant(va)) = (u, v) {
                lemma_reads_rw_unique(s, ra, ua, (n - 1) as nat, va, (m - 1) as nat);
            }
        },
        _ => {},
    }
}

proof fn lemma_reads_rw_unique(s: &Store, ra: Rw, ua: Rw, n: nat, va: Rw, m: nat)
    requires
        reads_rw(s, ra, ua, n),
        reads_rw(s, ra, va, m),
    ensures
        ua == va,
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    match rres(s, ra) {
        Some(Rw::Ext(l1, t, f1, r1)) => {
            if let (Rw::Ext(_, u, f2, r2), Rw::Ext(_, v, f3, r3)) = (ua, va) {
                lemma_reads_unique(s, *t, *u, (n - 1) as nat, *v, (m - 1) as nat);
                lemma_reads_unique(s, *f1, *f2, (n - 1) as nat, *f3, (m - 1) as nat);
                lemma_reads_rw_unique(s, *r1, *r2, (n - 1) as nat, *r3, (m - 1) as nat);
            }
        },
        Some(Rw::Maybe(l1, p1, t, f1, r1)) => {
            if let (Rw::Maybe(_, p2, u, f2, r2), Rw::Maybe(_, p3, v, f3, r3)) = (ua, va) {
                lemma_reads_unique(s, *p1, *p2, (n - 1) as nat, *p3, (m - 1) as nat);
                lemma_reads_unique(s, *t, *u, (n - 1) as nat, *v, (m - 1) as nat);
                lemma_reads_unique(s, *f1, *f2, (n - 1) as nat, *f3, (m - 1) as nat);
                lemma_reads_rw_unique(s, *r1, *r2, (n - 1) as nat, *r3, (m - 1) as nat);
            }
        },
        _ => {},
    }
}

proof fn lemma_reads_args_unique(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, vs: Seq<Typ>, m: nat)
    requires
        reads_args(s, xs, us, n),
        reads_args(s, xs, vs, m),
    ensures
        us == vs,
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        lemma_reads_unique(s, xs[0], us[0], n, vs[0], m);
        lemma_reads_args_unique(
            s,
            xs.drop_first(),
            us.drop_first(),
            n,
            vs.drop_first(),
            m,
        );
        assert forall|i: int| 0 <= i < us.len() implies us[i] == vs[i] by {
            if i > 0 {
                assert(us.drop_first()[i - 1] == vs.drop_first()[i - 1]);
            }
        }
        assert(us =~= vs);
    }
}

/// A reading of `t` is `full(s, t)`.
pub(in crate::plain) proof fn lemma_full_is(s: &Store, t: Typ, u: Typ, n: nat)
    requires
        reads(s, t, u, n),
    ensures
        full(s, t) == u,
{
    assert(is_full(s, t, u));
    let w = full(s, t);
    let m = choose|m: nat| reads(s, t, w, m);
    lemma_reads_unique(s, t, w, m, u, n);
}

pub(in crate::plain) proof fn lemma_full_rw_is(s: &Store, r: Rw, u: Rw, n: nat)
    requires
        reads_rw(s, r, u, n),
    ensures
        full_rw(s, r) == u,
{
    assert(is_full_rw(s, r, u));
    let w = full_rw(s, r);
    let m = choose|m: nat| reads_rw(s, r, w, m);
    lemma_reads_rw_unique(s, r, w, m, u, n);
}

/// In a finite store `t` has a reading, and `full(s, t)` is it.
pub(in crate::plain) proof fn lemma_full_reads(s: &Store, t: Typ)
    requires
        fin(s),
    ensures
        exists|n: nat| reads(s, t, full(s, t), n),
{
    assert(has_reading(s, t));
    let (n, u) = choose|n: nat, u: Typ| reads(s, t, u, n);
    assert(is_full(s, t, u));
}

/// A chain of bindings from a type below `lim` stays below it: the store binds only variables it
/// has made, to types over them (`Store::lemma_bound_below`).
proof fn lemma_res_k_below(s: &Store, t: Typ, k: nat, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        typ_below(t, lim),
    ensures
        typ_below(res_k(s, t, k), lim),
    decreases k,
{
    if k > 0 {
        if let Typ::Var(v) = t {
            if let Some(u) = bound(s, v) {
                s.lemma_bound_below(v);
                lemma_typ_below_mono(u, s.limit(), lim);
                lemma_res_k_below(s, u, (k - 1) as nat, lim);
            }
        }
    }
}

proof fn lemma_rres_k_below(s: &Store, r: Rw, k: nat, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        rw_below(r, lim),
    ensures
        rw_below(rres_k(s, r, k), lim),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                s.lemma_bound_below(v);
                lemma_rw_below_mono(u, s.limit(), lim);
                lemma_rres_k_below(s, u, (k - 1) as nat, lim);
            }
        }
    }
}

proof fn lemma_res_below(s: &Store, t: Typ, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        typ_below(t, lim),
        res(s, t) is Some,
    ensures
        typ_below(res(s, t)->Some_0, lim),
{
    lemma_res_k_below(s, t, choose|k: nat| settles(s, t, k), lim);
}

proof fn lemma_rres_below(s: &Store, r: Rw, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        rw_below(r, lim),
        rres(s, r) is Some,
    ensures
        rw_below(rres(s, r)->Some_0, lim),
{
    lemma_rres_k_below(s, r, choose|k: nat| rsettles(s, r, k), lim);
}

proof fn lemma_reads_below(s: &Store, t: Typ, u: Typ, n: nat, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        typ_below(t, lim),
        reads(s, t, u, n),
    ensures
        typ_below(u, lim),
    decreases n, 1nat,
{
    lemma_res_below(s, t, lim);
    match res(s, t) {
        Some(Typ::Func(xs, r)) => {
            if let Typ::Func(us, ur) = u {
                lemma_reads_args_below(s, xs, us, (n - 1) as nat, lim);
                lemma_reads_below(s, *r, *ur, (n - 1) as nat, lim);
            }
        },
        Some(Typ::Record(ra)) => {
            if let Typ::Record(ua) = u {
                lemma_reads_rw_below(s, ra, ua, (n - 1) as nat, lim);
            }
        },
        Some(Typ::Variant(ra)) => {
            if let Typ::Variant(ua) = u {
                lemma_reads_rw_below(s, ra, ua, (n - 1) as nat, lim);
            }
        },
        _ => {},
    }
}

proof fn lemma_reads_rw_below(s: &Store, ra: Rw, ua: Rw, n: nat, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        rw_below(ra, lim),
        reads_rw(s, ra, ua, n),
    ensures
        rw_below(ua, lim),
    decreases n, 2nat,
{
    lemma_rres_below(s, ra, lim);
    match rres(s, ra) {
        Some(Rw::Ext(_, t, f1, r1)) => {
            if let Rw::Ext(_, u, f2, r2) = ua {
                lemma_reads_below(s, *t, *u, (n - 1) as nat, lim);
                lemma_reads_below(s, *f1, *f2, (n - 1) as nat, lim);
                lemma_reads_rw_below(s, *r1, *r2, (n - 1) as nat, lim);
            }
        },
        Some(Rw::Maybe(_, p1, t, f1, r1)) => {
            if let Rw::Maybe(_, p2, u, f2, r2) = ua {
                lemma_reads_below(s, *p1, *p2, (n - 1) as nat, lim);
                lemma_reads_below(s, *t, *u, (n - 1) as nat, lim);
                lemma_reads_below(s, *f1, *f2, (n - 1) as nat, lim);
                lemma_reads_rw_below(s, *r1, *r2, (n - 1) as nat, lim);
            }
        },
        _ => {},
    }
}

proof fn lemma_reads_args_below(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        forall|i: int| 0 <= i < xs.len() ==> typ_below(#[trigger] xs[i], lim),
        reads_args(s, xs, us, n),
    ensures
        forall|i: int| 0 <= i < us.len() ==> typ_below(#[trigger] us[i], lim),
    decreases n, 2nat, xs.len(),
{
    if xs.len() > 0 {
        lemma_reads_below(s, xs[0], us[0], n, lim);
        assert forall|i: int| 0 <= i < xs.len() - 1 implies typ_below(
            #[trigger] xs.drop_first()[i],
            lim,
        ) by {
            assert(xs.drop_first()[i] == xs[i + 1]);
        }
        lemma_reads_args_below(s, xs.drop_first(), us.drop_first(), n, lim);
        assert forall|i: int| 0 <= i < us.len() implies typ_below(#[trigger] us[i], lim) by {
            if i > 0 {
                assert(us[i] == us.drop_first()[i - 1]);
            }
        }
    }
}

/// `full` stays below a limit the store's variables are below.
pub proof fn lemma_full_below(s: &Store, t: Typ, lim: int)
    requires
        s.wf(),
        fin(s),
        s.limit() <= lim,
        typ_below(t, lim),
    ensures
        typ_below(full(s, t), lim),
{
    lemma_full_reads(s, t);
    lemma_reads_below(s, t, full(s, t), choose|n: nat| reads(s, t, full(s, t), n), lim);
}

pub proof fn lemma_full_rw_below(s: &Store, r: Rw, lim: int)
    requires
        s.wf(),
        rw_fin(s, r),
        s.limit() <= lim,
        rw_below(r, lim),
    ensures
        rw_below(full_rw(s, r), lim),
{
    let u = choose|u: Rw| is_full_rw(s, r, u);
    let n = choose|n: nat| reads_rw(s, r, u, n);
    lemma_full_rw_is(s, r, u, n);
    lemma_reads_rw_below(s, r, u, n, lim);
}

/// What the old variables of a call read as after it is below the store's limit, the `lim1` that
/// `lemma_carries_trans` asks of the next call.
pub proof fn lemma_full_vars_below(s0: &Store, s1: &Store, lim: int, lim1: int)
    requires
        s1.wf(),
        fin(s1),
        lim <= s1.limit(),
        s1.limit() <= lim1,
    ensures
        forall|v: u32|
            #![trigger full(s1, Typ::Var(v))]
            v < lim && bound(s0, v) is None ==> typ_below(full(s1, Typ::Var(v)), lim1),
        forall|w: u32|
            #![trigger full_rw(s1, Rw::Var(w))]
            w < lim && rbound(s0, w) is None ==> rw_below(full_rw(s1, Rw::Var(w)), lim1),
{
    assert forall|v: u32|
        #![trigger full(s1, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies typ_below(full(s1, Typ::Var(v)), lim1) by {
        lemma_full_below(s1, Typ::Var(v), lim1);
    }
    assert forall|w: u32|
        #![trigger full_rw(s1, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies rw_below(full_rw(s1, Rw::Var(w)), lim1) by {
        let t = Typ::Record(Rw::Var(w));
        lemma_res_of_stuck(s1, t);
        lemma_row_fin(s1, t);
        lemma_full_rw_below(s1, Rw::Var(w), lim1);
    }
}

/// Every variable `apply` reads in `t` is one the store leaves free.
pub open spec fn free_t(s: &Store, t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => bound(s, v) is None,
        Typ::Func(xs, r) => (forall|i: int| 0 <= i < xs.len() ==> free_t(s, #[trigger] xs[i]))
            && free_t(s, *r),
        Typ::Record(r) | Typ::Variant(r) => free_rw(s, r),
        _ => true,
    }
}

pub open spec fn free_rw(s: &Store, r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, f, rest) => free_t(s, *t) && free_t(s, *f) && free_rw(s, *rest),
        Rw::Maybe(_, p, t, f, rest) => free_t(s, *p) && free_t(s, *t) && free_t(s, *f) && free_rw(
            s,
            *rest,
        ),
        Rw::Var(w) => rbound(s, w) is None,
        Rw::Empty => true,
    }
}

/// A reading leaves no bound variable behind.
proof fn lemma_reads_free(s: &Store, t: Typ, u: Typ, n: nat)
    requires
        reads(s, t, u, n),
    ensures
        free_t(s, u),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let h = res(s, t)->Some_0;
    lemma_res_stuck(s, t, h);
    match (h, u) {
        (Typ::Func(xs, r), Typ::Func(us, ur)) => {
            assert forall|i: int| 0 <= i < us.len() implies free_t(s, #[trigger] us[i]) by {
                lemma_reads_args_free(s, xs, us, (n - 1) as nat, i);
            }
            lemma_reads_free(s, *r, *ur, (n - 1) as nat);
        },
        (Typ::Record(ra), Typ::Record(ua)) => {
            lemma_reads_rw_free(s, ra, ua, (n - 1) as nat);
        },
        (Typ::Variant(ra), Typ::Variant(ua)) => {
            lemma_reads_rw_free(s, ra, ua, (n - 1) as nat);
        },
        _ => {},
    }
}

proof fn lemma_reads_args_free(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, i: int)
    requires
        reads_args(s, xs, us, n),
        0 <= i < us.len(),
    ensures
        free_t(s, us[i]),
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if i == 0 {
        lemma_reads_free(s, xs[0], us[0], n);
    } else {
        lemma_reads_args_free(s, xs.drop_first(), us.drop_first(), n, i - 1);
    }
}

proof fn lemma_reads_rw_free(s: &Store, r: Rw, u: Rw, n: nat)
    requires
        reads_rw(s, r, u, n),
    ensures
        free_rw(s, u),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, r)->Some_0;
    lemma_rres_stuck(s, r, h);
    match (h, u) {
        (Rw::Ext(_, t, f, r1), Rw::Ext(_, ut, uf, ur)) => {
            lemma_reads_free(s, *t, *ut, (n - 1) as nat);
            lemma_reads_free(s, *f, *uf, (n - 1) as nat);
            lemma_reads_rw_free(s, *r1, *ur, (n - 1) as nat);
        },
        (Rw::Maybe(_, p, t, f, r1), Rw::Maybe(_, up, ut, uf, ur)) => {
            lemma_reads_free(s, *p, *up, (n - 1) as nat);
            lemma_reads_free(s, *t, *ut, (n - 1) as nat);
            lemma_reads_free(s, *f, *uf, (n - 1) as nat);
            lemma_reads_rw_free(s, *r1, *ur, (n - 1) as nat);
        },
        _ => {},
    }
}

/// `full(s, t)` leaves no bound variable behind.
pub proof fn lemma_full_free(s: &Store, t: Typ)
    requires
        fin(s),
    ensures
        free_t(s, full(s, t)),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    lemma_reads_free(s, t, full(s, t), n);
}

/// A type with no bound variable reads as itself.
proof fn lemma_reads_free_self(s: &Store, u: Typ, w: Typ, n: nat)
    requires
        reads(s, u, w, n),
        free_t(s, u),
    ensures
        w == u,
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    lemma_res_of_stuck(s, u);
    match (u, w) {
        (Typ::Func(xs, r), Typ::Func(ws, wr)) => {
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] ws[i] == xs[i] by {
                lemma_reads_args_free_self(s, xs, ws, (n - 1) as nat, i);
            }
            lemma_reads_free_self(s, *r, *wr, (n - 1) as nat);
            assert(ws =~= xs);
        },
        (Typ::Record(ra), Typ::Record(wa)) => {
            lemma_reads_rw_free_self(s, ra, wa, (n - 1) as nat);
        },
        (Typ::Variant(ra), Typ::Variant(wa)) => {
            lemma_reads_rw_free_self(s, ra, wa, (n - 1) as nat);
        },
        _ => {},
    }
}

proof fn lemma_reads_args_free_self(s: &Store, xs: Seq<Typ>, ws: Seq<Typ>, n: nat, i: int)
    requires
        reads_args(s, xs, ws, n),
        forall|j: int| 0 <= j < xs.len() ==> free_t(s, #[trigger] xs[j]),
        0 <= i < xs.len(),
    ensures
        ws.len() == xs.len(),
        ws[i] == xs[i],
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if i == 0 {
        lemma_reads_free_self(s, xs[0], ws[0], n);
    } else {
        assert(free_t(s, xs[i]));
        assert(xs.drop_first()[i - 1] == xs[i]);
        lemma_reads_args_free_self(s, xs.drop_first(), ws.drop_first(), n, i - 1);
    }
}

proof fn lemma_reads_rw_free_self(s: &Store, r: Rw, w: Rw, n: nat)
    requires
        reads_rw(s, r, w, n),
        free_rw(s, r),
    ensures
        w == r,
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    lemma_rres_of_stuck(s, r);
    match (r, w) {
        (Rw::Ext(_, t, f, r1), Rw::Ext(_, wt, wf, wr)) => {
            lemma_reads_free_self(s, *t, *wt, (n - 1) as nat);
            lemma_reads_free_self(s, *f, *wf, (n - 1) as nat);
            lemma_reads_rw_free_self(s, *r1, *wr, (n - 1) as nat);
        },
        (Rw::Maybe(_, p, t, f, r1), Rw::Maybe(_, wp, wt, wf, wr)) => {
            lemma_reads_free_self(s, *p, *wp, (n - 1) as nat);
            lemma_reads_free_self(s, *t, *wt, (n - 1) as nat);
            lemma_reads_free_self(s, *f, *wf, (n - 1) as nat);
            lemma_reads_rw_free_self(s, *r1, *wr, (n - 1) as nat);
        },
        _ => {},
    }
}

/// A type with no bound variable is its own `full`.
pub proof fn lemma_full_self(s: &Store, u: Typ)
    requires
        fin(s),
        free_t(s, u),
    ensures
        full(s, u) == u,
{
    lemma_full_reads(s, u);
    let n = choose|n: nat| reads(s, u, full(s, u), n);
    lemma_reads_free_self(s, u, full(s, u), n);
}

/// Two types the store resolves alike have one `full`.
pub proof fn lemma_full_res_eq(s: &Store, t: Typ, t2: Typ)
    requires
        fin(s),
        res(s, t) == res(s, t2),
    ensures
        full(s, t) == full(s, t2),
{
    lemma_full_reads(s, t2);
    let n = choose|n: nat| reads(s, t2, full(s, t2), n);
    lemma_reads_of_res_eq(s, t, t2, full(s, t2), n);
    lemma_full_is(s, t, full(s, t2), n);
}

/// `full` of a function is a function of the `full` of its parts.
pub proof fn lemma_full_func(s: &Store, t: Typ, xs: Seq<Typ>, r: Typ)
    requires
        fin(s),
        res(s, t) == Some(Typ::Func(xs, Box::new(r))),
    ensures
        full(s, t) is Func,
        full(s, t)->Func_0.len() == xs.len(),
        forall|i: int|
            0 <= i < xs.len() ==> #[trigger] full(s, t)->Func_0[i] == full(s, xs[i]),
        *full(s, t)->Func_1 == full(s, r),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    reveal_with_fuel(reads, 2);
    match full(s, t) {
        Typ::Func(us, ur) => {
            assert(n > 0);
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] us[i] == full(
                s,
                xs[i],
            ) by {
                lemma_reads_args_at(s, xs, us, (n - 1) as nat, i);
                lemma_full_is(s, xs[i], us[i], (n - 1) as nat);
            }
            lemma_full_is(s, r, *ur, (n - 1) as nat);
        },
        _ => {
            assert(false);
        },
    }
}

/// `full` of a record is a record, of the `full` of its row.
pub proof fn lemma_full_record(s: &Store, t: Typ, ra: Rw)
    requires
        fin(s),
        res(s, t) == Some(Typ::Record(ra)),
    ensures
        full(s, t) is Record,
        full(s, t)->Record_0 == full_rw(s, ra),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    reveal_with_fuel(reads, 2);
    match full(s, t) {
        Typ::Record(ua) => {
            assert(n > 0);
            lemma_full_rw_is(s, ra, ua, (n - 1) as nat);
        },
        _ => {
            assert(false);
        },
    }
}

/// `full` of a row that reads to an extension is the extension of the `full` of its parts, when
/// the row has a finite reading.
pub proof fn lemma_full_rw_ext(s: &Store, r: Rw, l: Seq<char>, t: Typ, f: Typ, rest: Rw)
    requires
        exists|u: Rw| is_full_rw(s, r, u),
        rres(s, r) == Some(Rw::Ext(l, Box::new(t), Box::new(f), Box::new(rest))),
    ensures
        full_rw(s, r) is Ext,
        full_rw(s, r)->Ext_0 == l,
        *full_rw(s, r)->Ext_1 == full(s, t),
        *full_rw(s, r)->Ext_2 == full(s, f),
        *full_rw(s, r)->Ext_3 == full_rw(s, rest),
{
    let u0 = choose|u: Rw| is_full_rw(s, r, u);
    let n = choose|n: nat| reads_rw(s, r, u0, n);
    lemma_full_rw_is(s, r, u0, n);
    reveal_with_fuel(reads_rw, 2);
    match u0 {
        Rw::Ext(_, tu, fu, ru) => {
            assert(n > 0);
            lemma_full_is(s, t, *tu, (n - 1) as nat);
            lemma_full_is(s, f, *fu, (n - 1) as nat);
            lemma_full_rw_is(s, rest, *ru, (n - 1) as nat);
        },
        _ => {
            assert(false);
        },
    }
}

/// `full` of a row that reads to an entry of uncertain presence, likewise.
pub proof fn lemma_full_rw_maybe(
    s: &Store,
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
        full_rw(s, r) is Maybe,
        full_rw(s, r)->Maybe_0 == l,
        *full_rw(s, r)->Maybe_1 == full(s, p),
        *full_rw(s, r)->Maybe_2 == full(s, t),
        *full_rw(s, r)->Maybe_3 == full(s, f),
        *full_rw(s, r)->Maybe_4 == full_rw(s, rest),
{
    let u0 = choose|u: Rw| is_full_rw(s, r, u);
    let n = choose|n: nat| reads_rw(s, r, u0, n);
    lemma_full_rw_is(s, r, u0, n);
    reveal_with_fuel(reads_rw, 2);
    match u0 {
        Rw::Maybe(_, pu, tu, fu, ru) => {
            assert(n > 0);
            lemma_full_is(s, p, *pu, (n - 1) as nat);
            lemma_full_is(s, t, *tu, (n - 1) as nat);
            lemma_full_is(s, f, *fu, (n - 1) as nat);
            lemma_full_rw_is(s, rest, *ru, (n - 1) as nat);
        },
        _ => {
            assert(false);
        },
    }
}

/// `full` of a variant is a variant, of the `full` of its row.
pub proof fn lemma_full_variant(s: &Store, t: Typ, ra: Rw)
    requires
        fin(s),
        res(s, t) == Some(Typ::Variant(ra)),
    ensures
        full(s, t) is Variant,
        full(s, t)->Variant_0 == full_rw(s, ra),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    reveal_with_fuel(reads, 2);
    match full(s, t) {
        Typ::Variant(ua) => {
            assert(n > 0);
            lemma_full_rw_is(s, ra, ua, (n - 1) as nat);
        },
        _ => {
            assert(false);
        },
    }
}

/// The row has a reading.
pub open spec fn rw_fin(s: &Store, r: Rw) -> bool {
    exists|u: Rw| is_full_rw(s, r, u)
}

/// The row of a record or a variant with a reading has a reading.
pub(in crate::plain) proof fn lemma_row_fin(s: &Store, t: Typ)
    requires
        fin(s),
        res(s, t) matches Some(h) && (h is Record || h is Variant),
    ensures
        res(s, t)->Some_0 is Record ==> rw_fin(s, res(s, t)->Some_0->Record_0),
        res(s, t)->Some_0 is Variant ==> rw_fin(s, res(s, t)->Some_0->Variant_0),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    reveal_with_fuel(reads, 2);
    match (res(s, t)->Some_0, full(s, t)) {
        (Typ::Record(ra), Typ::Record(ua)) => {
            assert(reads_rw(s, ra, ua, (n - 1) as nat));
            assert(is_full_rw(s, ra, ua));
        },
        (Typ::Variant(ra), Typ::Variant(ua)) => {
            assert(reads_rw(s, ra, ua, (n - 1) as nat));
            assert(is_full_rw(s, ra, ua));
        },
        _ => {},
    }
}

/// The rest of an entry of a row with a reading has a reading.
pub(in crate::plain) proof fn lemma_rest_fin(s: &Store, r: Rw)
    requires
        rw_fin(s, r),
        rres(s, r) matches Some(h) && (h is Ext || h is Maybe),
    ensures
        rres(s, r)->Some_0 is Ext ==> rw_fin(s, *rres(s, r)->Some_0->Ext_3),
        rres(s, r)->Some_0 is Maybe ==> rw_fin(s, *rres(s, r)->Some_0->Maybe_4),
{
    let u0 = choose|u: Rw| is_full_rw(s, r, u);
    let n = choose|n: nat| reads_rw(s, r, u0, n);
    reveal_with_fuel(reads_rw, 2);
    match (rres(s, r)->Some_0, u0) {
        (Rw::Ext(_, _, _, r1), Rw::Ext(_, _, _, r2)) => {
            assert(reads_rw(s, *r1, *r2, (n - 1) as nat));
            assert(is_full_rw(s, *r1, *r2));
        },
        (Rw::Maybe(_, _, _, _, r1), Rw::Maybe(_, _, _, _, r2)) => {
            assert(reads_rw(s, *r1, *r2, (n - 1) as nat));
            assert(is_full_rw(s, *r1, *r2));
        },
        _ => {},
    }
}

/// A type the store leaves alone that is no function, record or variant is its own `full`.
pub(in crate::plain) proof fn lemma_full_leaf(s: &Store, t: Typ)
    requires
        is_stuck(s, t),
        !(t is Func || t is Record || t is Variant),
    ensures
        full(s, t) == t,
{
    lemma_res_of_stuck(s, t);
    reveal_with_fuel(reads, 1);
    assert(reads(s, t, t, 0));
    lemma_full_is(s, t, t, 0);
}

/// The same for a row: the empty row, or a row variable the store leaves alone.
pub(in crate::plain) proof fn lemma_full_rw_leaf(s: &Store, r: Rw)
    requires
        is_rstuck(s, r),
        !(r is Ext || r is Maybe),
    ensures
        full_rw(s, r) == r,
{
    lemma_rres_of_stuck(s, r);
    reveal_with_fuel(reads_rw, 1);
    assert(reads_rw(s, r, r, 0));
    lemma_full_rw_is(s, r, r, 0);
}

/// Reading again in a store that extends the first: what `t` reads as in `s` reads in `s2` as
/// `t` itself does, at the same depth.
proof fn lemma_reads_ext_full(s: &Store, s2: &Store, t: Typ, u: Typ, n: nat, w: Typ, m: nat)
    requires
        extends(s, s2),
        reads(s, t, u, n),
        reads(s2, t, w, m),
    ensures
        reads(s2, u, w, m),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let h = res(s, t)->Some_0;
    lemma_res_ext(s, s2, t, h);
    match h {
        Typ::Func(xs, r) => {
            lemma_res_of_stuck(s2, h);
            lemma_res_of_stuck(s2, u);
            if let (Typ::Func(us, ur), Typ::Func(ws, wr)) = (u, w) {
                lemma_reads_args_ext_full(s, s2, xs, us, (n - 1) as nat, ws, (m - 1) as nat);
                lemma_reads_ext_full(s, s2, *r, *ur, (n - 1) as nat, *wr, (m - 1) as nat);
            }
        },
        Typ::Record(ra) => {
            lemma_res_of_stuck(s2, h);
            lemma_res_of_stuck(s2, u);
            if let (Typ::Record(ua), Typ::Record(wa)) = (u, w) {
                lemma_reads_rw_ext_full(s, s2, ra, ua, (n - 1) as nat, wa, (m - 1) as nat);
            }
        },
        Typ::Variant(ra) => {
            lemma_res_of_stuck(s2, h);
            lemma_res_of_stuck(s2, u);
            if let (Typ::Variant(ua), Typ::Variant(wa)) = (u, w) {
                lemma_reads_rw_ext_full(s, s2, ra, ua, (n - 1) as nat, wa, (m - 1) as nat);
            }
        },
        _ => {
            lemma_reads_of_res_eq(s2, u, t, w, m);
        },
    }
}

proof fn lemma_reads_rw_ext_full(s: &Store, s2: &Store, r: Rw, u: Rw, n: nat, w: Rw, m: nat)
    requires
        extends(s, s2),
        reads_rw(s, r, u, n),
        reads_rw(s2, r, w, m),
    ensures
        reads_rw(s2, u, w, m),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, r)->Some_0;
    lemma_rres_ext(s, s2, r, h);
    match h {
        Rw::Ext(_, t, f, r1) => {
            lemma_rres_of_stuck(s2, h);
            lemma_rres_of_stuck(s2, u);
            if let (Rw::Ext(_, ut, uf, ur), Rw::Ext(_, wt, wf, wr)) = (u, w) {
                lemma_reads_ext_full(s, s2, *t, *ut, (n - 1) as nat, *wt, (m - 1) as nat);
                lemma_reads_ext_full(s, s2, *f, *uf, (n - 1) as nat, *wf, (m - 1) as nat);
                lemma_reads_rw_ext_full(s, s2, *r1, *ur, (n - 1) as nat, *wr, (m - 1) as nat);
            }
        },
        Rw::Maybe(_, p, t, f, r1) => {
            lemma_rres_of_stuck(s2, h);
            lemma_rres_of_stuck(s2, u);
            if let (Rw::Maybe(_, up, ut, uf, ur), Rw::Maybe(_, wp, wt, wf, wr)) = (u, w) {
                lemma_reads_ext_full(s, s2, *p, *up, (n - 1) as nat, *wp, (m - 1) as nat);
                lemma_reads_ext_full(s, s2, *t, *ut, (n - 1) as nat, *wt, (m - 1) as nat);
                lemma_reads_ext_full(s, s2, *f, *uf, (n - 1) as nat, *wf, (m - 1) as nat);
                lemma_reads_rw_ext_full(s, s2, *r1, *ur, (n - 1) as nat, *wr, (m - 1) as nat);
            }
        },
        _ => {
            lemma_reads_rw_of_res_eq(s2, u, r, w, m);
        },
    }
}

proof fn lemma_reads_args_ext_full(
    s: &Store,
    s2: &Store,
    xs: Seq<Typ>,
    us: Seq<Typ>,
    n: nat,
    ws: Seq<Typ>,
    m: nat,
)
    requires
        extends(s, s2),
        reads_args(s, xs, us, n),
        reads_args(s2, xs, ws, m),
    ensures
        reads_args(s2, us, ws, m),
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        lemma_reads_ext_full(s, s2, xs[0], us[0], n, ws[0], m);
        lemma_reads_args_ext_full(
            s,
            s2,
            xs.drop_first(),
            us.drop_first(),
            n,
            ws.drop_first(),
            m,
        );
    }
}

/// Applying the bindings of `s`, then those of a store that extends it, is applying those of the
/// second: `full(s2, x)` is `full(s, x)` with the bindings the call added applied.
pub proof fn lemma_full_full(s: &Store, s2: &Store, x: Typ)
    requires
        fin(s),
        fin(s2),
        extends(s, s2),
    ensures
        full(s2, full(s, x)) == full(s2, x),
{
    lemma_full_reads(s, x);
    lemma_full_reads(s2, x);
    let n = choose|n: nat| reads(s, x, full(s, x), n);
    let m = choose|m: nat| reads(s2, x, full(s2, x), m);
    lemma_reads_ext_full(s, s2, x, full(s, x), n, full(s2, x), m);
    lemma_full_is(s2, full(s, x), full(s2, x), m);
}

/// `full_rw` through two stores is `full_rw` through the second, as `lemma_full_full` is for a
/// type.
pub(in crate::plain) proof fn lemma_full_rw_full(s: &Store, s2: &Store, r: Rw)
    requires
        fin(s),
        fin(s2),
        extends(s, s2),
    ensures
        full_rw(s2, full_rw(s, r)) == full_rw(s2, r),
        free_rw(s, full_rw(s, r)),
        rw_fin(s2, full_rw(s, r)),
{
    let t = Typ::Record(r);
    lemma_res_of_stuck(s, t);
    lemma_res_of_stuck(s2, t);
    lemma_full_record(s, t, r);
    lemma_full_record(s2, t, r);
    lemma_full_full(s, s2, t);
    lemma_full_free(s, t);
    let u = Typ::Record(full_rw(s, r));
    lemma_res_of_stuck(s2, u);
    lemma_full_record(s2, u, full_rw(s, r));
    lemma_row_fin(s2, u);
}

/// Two rows that resolve alike have one `full_rw`.
pub(in crate::plain) proof fn lemma_full_rw_res_eq(s: &Store, r: Rw, r2: Rw)
    requires
        rres(s, r) == rres(s, r2),
        rw_fin(s, r2),
    ensures
        full_rw(s, r) == full_rw(s, r2),
        rw_fin(s, r),
{
    let u = choose|u: Rw| is_full_rw(s, r2, u);
    let n = choose|n: nat| reads_rw(s, r2, u, n);
    lemma_full_rw_is(s, r2, u, n);
    assert(reads_rw(s, r, u, n));
    assert(is_full_rw(s, r, u));
    lemma_full_rw_is(s, r, u, n);
}

} // verus!
