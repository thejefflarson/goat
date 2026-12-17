//! What a binding step keeps: readings stay finite and stable, and the store only grows in
//! the way `good` allows.

use super::*;
use vstd::prelude::*;

verus! {

/// `t` reads as some finite type.
pub open spec fn has_reading(s: &Store, t: Typ) -> bool {
    exists|n: nat, u: Typ| reads(s, t, u, n)
}

/// Every type reads as a finite type: no chain of bindings is endless and no type contains
/// itself.
pub open spec fn fin(s: &Store) -> bool {
    forall|t: Typ| #[trigger] has_reading(s, t)
}

pub(super) proof fn lemma_reads_mono(s: &Store, t: Typ, u: Typ, n: nat, m: nat)
    requires
        reads(s, t, u, n),
        n <= m,
    ensures
        reads(s, t, u, m),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    if let (Some(Typ::Func(xs, r)), Typ::Func(us, ur)) = (res(s, t), u) {
        lemma_reads_args_mono(s, xs, us, (n - 1) as nat, (m - 1) as nat);
        lemma_reads_mono(s, *r, *ur, (n - 1) as nat, (m - 1) as nat);
    }
    if let (Some(Typ::Record(ra)), Typ::Record(ua)) = (res(s, t), u) {
        lemma_reads_rw_mono(s, ra, ua, (n - 1) as nat, (m - 1) as nat);
    }
    if let (Some(Typ::Variant(ra)), Typ::Variant(ua)) = (res(s, t), u) {
        lemma_reads_rw_mono(s, ra, ua, (n - 1) as nat, (m - 1) as nat);
    }
}

pub(super) proof fn lemma_reads_rw_mono(s: &Store, ra: Rw, ua: Rw, n: nat, m: nat)
    requires
        reads_rw(s, ra, ua, n),
        n <= m,
    ensures
        reads_rw(s, ra, ua, m),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    if let (Some(Rw::Ext(l1, t, f1, r1)), Rw::Ext(l2, u, f2, r2)) = (rres(s, ra), ua) {
        lemma_reads_mono(s, *t, *u, (n - 1) as nat, (m - 1) as nat);
        lemma_reads_mono(s, *f1, *f2, (n - 1) as nat, (m - 1) as nat);
        lemma_reads_rw_mono(s, *r1, *r2, (n - 1) as nat, (m - 1) as nat);
    }
    if let (Some(Rw::Maybe(l1, p1, t, f1, r1)), Rw::Maybe(l2, p2, u, f2, r2)) = (rres(s, ra), ua) {
        lemma_reads_mono(s, *p1, *p2, (n - 1) as nat, (m - 1) as nat);
        lemma_reads_mono(s, *t, *u, (n - 1) as nat, (m - 1) as nat);
        lemma_reads_mono(s, *f1, *f2, (n - 1) as nat, (m - 1) as nat);
        lemma_reads_rw_mono(s, *r1, *r2, (n - 1) as nat, (m - 1) as nat);
    }
}

/// Two rows that read to the same head read the same.
pub(super) proof fn lemma_reads_rw_of_res_eq(s: &Store, ra: Rw, rb: Rw, ua: Rw, n: nat)
    requires
        rres(s, ra) == rres(s, rb),
        reads_rw(s, rb, ua, n),
    ensures
        reads_rw(s, ra, ua, n),
{
    reveal_with_fuel(reads_rw, 2);
}

pub(super) proof fn lemma_reads_args_mono(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, m: nat)
    requires
        reads_args(s, xs, us, n),
        n <= m,
    ensures
        reads_args(s, xs, us, m),
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        lemma_reads_mono(s, xs[0], us[0], n, m);
        lemma_reads_args_mono(s, xs.drop_first(), us.drop_first(), n, m);
    }
}

pub(super) proof fn lemma_reads_args_at(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, i: int)
    requires
        reads_args(s, xs, us, n),
        0 <= i < xs.len(),
    ensures
        us.len() == xs.len(),
        reads(s, xs[i], us[i], n),
    decreases xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if i > 0 {
        lemma_reads_args_at(s, xs.drop_first(), us.drop_first(), n, i - 1);
    }
}

pub(super) proof fn lemma_reads_args_all(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat)
    requires
        xs.len() == us.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] reads(s, xs[i], us[i], n),
    ensures
        reads_args(s, xs, us, n),
    decreases xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        assert forall|i: int|
            0 <= i < xs.drop_first().len() implies #[trigger] reads(
            s,
            xs.drop_first()[i],
            us.drop_first()[i],
            n,
        ) by {
            assert(xs.drop_first()[i] == xs[i + 1]);
            assert(us.drop_first()[i] == us[i + 1]);
            assert(reads(s, xs[i + 1], us[i + 1], n));
        }
        assert(reads(s, xs[0], us[0], n));
        lemma_reads_args_all(s, xs.drop_first(), us.drop_first(), n);
    }
}

/// Two types that read to the same head read the same.
pub(super) proof fn lemma_reads_of_res_eq(s: &Store, t: Typ, t2: Typ, u: Typ, n: nat)
    requires
        res(s, t) == res(s, t2),
        reads(s, t2, u, n),
    ensures
        reads(s, t, u, n),
{
    reveal_with_fuel(reads, 2);
}

/// `s2` differs from `s` at most in what the target stands for: it keeps every binding, and
/// every variable other than the target keeps its binding or lack of one.
pub open spec fn grows(s: &Store, s2: &Store, g: Tgt) -> bool {
    &&& extends(s, s2)
    &&& forall|y: u32| #![trigger bound(s2, y)]
        leaf_free(Typ::Var(y), g) ==> bound(s2, y) == bound(s, y)
    &&& forall|y: u32| #![trigger rbound(s2, y)]
        leaf_free_rw(Rw::Var(y), g) ==> rbound(s2, y) == rbound(s, y)
}

/// A finite reading that does not end in the target is the same once the target is bound.
pub(super) proof fn lemma_reads_bind(s: &Store, s2: &Store, g: Tgt, t: Typ, u: Typ, n: nat)
    requires
        grows(s, s2, g),
        reads(s, t, u, n),
        leaf_free(u, g),
    ensures
        reads(s2, t, u, n),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let r = res(s, t)->Some_0;
    lemma_res_ext(s, s2, t, r);
    lemma_res_stuck(s, t, r);
    if let Typ::Var(y) = r {
        assert(u == r);
        assert(leaf_free(Typ::Var(y), g));
        assert(bound(s2, y) == bound(s, y));
    }
    lemma_res_of_stuck(s2, r);
    if let (Typ::Func(xs, rr), Typ::Func(us, ur)) = (r, u) {
        assert(u == Typ::Func(us, ur));
        lemma_reads_args_bind(s, s2, g, xs, us, (n - 1) as nat);
        lemma_reads_bind(s, s2, g, *rr, *ur, (n - 1) as nat);
    }
    if let (Typ::Record(ra), Typ::Record(ua)) = (r, u) {
        lemma_reads_rw_bind(s, s2, g, ra, ua, (n - 1) as nat);
    }
    if let (Typ::Variant(ra), Typ::Variant(ua)) = (r, u) {
        lemma_reads_rw_bind(s, s2, g, ra, ua, (n - 1) as nat);
    }
}

pub(super) proof fn lemma_reads_rw_bind(s: &Store, s2: &Store, g: Tgt, ra: Rw, ua: Rw, n: nat)
    requires
        grows(s, s2, g),
        reads_rw(s, ra, ua, n),
        leaf_free_rw(ua, g),
    ensures
        reads_rw(s2, ra, ua, n),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, ra)->Some_0;
    lemma_rres_ext(s, s2, ra, h);
    lemma_rres_stuck(s, ra, h);
    if let Rw::Var(y) = h {
        assert(ua == h);
        assert(leaf_free_rw(Rw::Var(y), g));
        assert(rbound(s2, y) == rbound(s, y));
    }
    lemma_rres_of_stuck(s2, h);
    if let (Rw::Ext(l1, t, f1, r1), Rw::Ext(l2, u, f2, r2)) = (h, ua) {
        lemma_reads_bind(s, s2, g, *t, *u, (n - 1) as nat);
        lemma_reads_bind(s, s2, g, *f1, *f2, (n - 1) as nat);
        lemma_reads_rw_bind(s, s2, g, *r1, *r2, (n - 1) as nat);
    }
    if let (Rw::Maybe(l1, p1, t, f1, r1), Rw::Maybe(l2, p2, u, f2, r2)) = (h, ua) {
        lemma_reads_bind(s, s2, g, *p1, *p2, (n - 1) as nat);
        lemma_reads_bind(s, s2, g, *t, *u, (n - 1) as nat);
        lemma_reads_bind(s, s2, g, *f1, *f2, (n - 1) as nat);
        lemma_reads_rw_bind(s, s2, g, *r1, *r2, (n - 1) as nat);
    }
}

pub(super) proof fn lemma_reads_args_bind(s: &Store, s2: &Store, g: Tgt, xs: Seq<Typ>, us: Seq<Typ>, n: nat)
    requires
        grows(s, s2, g),
        reads_args(s, xs, us, n),
        forall|i: int| 0 <= i < us.len() ==> leaf_free(#[trigger] us[i], g),
    ensures
        reads_args(s2, xs, us, n),
    decreases n, 2nat, xs.len(),
{
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] reads(s2, xs[i], us[i], n) by {
        lemma_reads_args_at(s, xs, us, n, i);
        lemma_reads_bind(s, s2, g, xs[i], us[i], n);
    }
    lemma_reads_args_all(s2, xs, us, n);
}

/// `new` differs from `old` in the one type variable `x`, which `old` left unbound.
pub open spec fn rebinds(old: &Store, new: &Store, x: u32) -> bool {
    &&& bound(old, x) is None
    &&& forall|v: u32| v != x ==> #[trigger] bound(new, v) == bound(old, v)
    &&& forall|v: u32| #[trigger] rbound(new, v) == rbound(old, v)
}

/// `new` differs from `old` in the one row variable `x`, which `old` left unbound.
pub open spec fn rrebinds(old: &Store, new: &Store, x: u32) -> bool {
    &&& rbound(old, x) is None
    &&& forall|v: u32| v != x ==> #[trigger] rbound(new, v) == rbound(old, v)
    &&& forall|v: u32| #[trigger] bound(new, v) == bound(old, v)
}

pub(super) proof fn lemma_rebinds_grows(old: &Store, new: &Store, x: u32)
    requires
        rebinds(old, new, x),
    ensures
        grows(old, new, Tgt::Ty(x)),
{
    assert forall|y: u32| #![trigger bound(new, y)]
        leaf_free(Typ::Var(y), Tgt::Ty(x)) implies bound(new, y) == bound(old, y) by {
        assert(y != x);
    }
}

pub(super) proof fn lemma_rrebinds_grows(old: &Store, new: &Store, x: u32)
    requires
        rrebinds(old, new, x),
    ensures
        grows(old, new, Tgt::Row(x)),
{
    assert forall|y: u32| #![trigger rbound(new, y)]
        leaf_free_rw(Rw::Var(y), Tgt::Row(x)) implies rbound(new, y) == rbound(old, y) by {
        assert(y != x);
    }
}

/// What a bind leaves: `s2` grows from `s` at the target, which `s` left unbound and `s2`
/// binds to `tt` (a type variable) or `rr` (a row variable), neither of which the target
/// reaches.
pub open spec fn bnd_ok(s: &Store, s2: &Store, g: Tgt, tt: Typ, rr: Rw) -> bool {
    &&& grows(s, s2, g)
    &&& match g {
        Tgt::Ty(x) => {
            bound(s, x) is None && bound(s2, x) == Some(tt) && occ_free(s, g, tt)
        },
        Tgt::Row(x) => {
            rbound(s, x) is None && rbound(s2, x) == Some(rr) && occ_free_rw(s, g, rr)
        },
        Tgt::None => true,
    }
}

pub(super) proof fn lemma_fin_args(
    s: &Store,
    s2: &Store,
    g: Tgt,
    tt: Typ,
    rr: Rw,
    xs: Seq<Typ>,
    us: Seq<Typ>,
    n: nat,
)
    requires
        fin(s),
        bnd_ok(s, s2, g, tt, rr),
        reads_args(s, xs, us, n),
    ensures
        exists|m: nat, vs: Seq<Typ>| reads_args(s2, xs, vs, m),
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() == 0 {
        assert(reads_args(s2, xs, Seq::<Typ>::empty(), 0nat));
    } else {
        lemma_reads_args_at(s, xs, us, n, 0);
        lemma_fin_reads(s, s2, g, tt, rr, xs[0], us[0], n);
        let (m1, v1) = choose|m: nat, v: Typ| reads(s2, xs[0], v, m);
        lemma_fin_args(s, s2, g, tt, rr, xs.drop_first(), us.drop_first(), n);
        let (m2, vt) = choose|m: nat, vs: Seq<Typ>| reads_args(s2, xs.drop_first(), vs, m);
        let m = if m1 > m2 {
            m1
        } else {
            m2
        };
        lemma_reads_mono(s2, xs[0], v1, m1, m);
        lemma_reads_args_mono(s2, xs.drop_first(), vt, m2, m);
        let vs = seq![v1].add(vt);
        assert(vs.drop_first() =~= vt);
        assert(vs[0] == v1);
        assert(reads_args(s2, xs, vs, m));
    }
}

/// A finite reading of `t` before the target is bound gives a finite reading after, if no
/// finite reading of what it is bound to ends in the target.
pub(super) proof fn lemma_fin_reads(s: &Store, s2: &Store, g: Tgt, tt: Typ, rr: Rw, t: Typ, u: Typ, n: nat)
    requires
        fin(s),
        bnd_ok(s, s2, g, tt, rr),
        reads(s, t, u, n),
    ensures
        has_reading(s2, t),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let r = res(s, t)->Some_0;
    lemma_res_ext(s, s2, t, r);
    lemma_res_stuck(s, t, r);
    if r is Var && !leaf_free(r, g) {
        let x = r->Var_0;
        assert(g == Tgt::Ty(x));
        lemma_res_step(s2, x, tt);
        assert(has_reading(s, tt));
        let (k, ut) = choose|k: nat, ut: Typ| reads(s, tt, ut, k);
        assert(leaf_free(ut, g));
        lemma_reads_bind(s, s2, g, tt, ut, k);
        lemma_reads_of_res_eq(s2, t, tt, ut, k);
        assert(reads(s2, t, ut, k));
    } else {
        if let Typ::Var(y) = r {
            assert(leaf_free(Typ::Var(y), g));
            assert(bound(s2, y) == bound(s, y));
        }
        lemma_res_of_stuck(s2, r);
        if let (Typ::Func(xs, rr2), Typ::Func(us, ur)) = (r, u) {
            lemma_fin_args(s, s2, g, tt, rr, xs, us, (n - 1) as nat);
            lemma_fin_reads(s, s2, g, tt, rr, *rr2, *ur, (n - 1) as nat);
            let (m1, vs) = choose|m: nat, vs: Seq<Typ>| reads_args(s2, xs, vs, m);
            let (m2, vr) = choose|m: nat, v: Typ| reads(s2, *rr2, v, m);
            let m = if m1 > m2 {
                m1
            } else {
                m2
            };
            lemma_reads_args_mono(s2, xs, vs, m1, m);
            lemma_reads_mono(s2, *rr2, vr, m2, m);
            assert(reads(s2, t, Typ::Func(vs, Box::new(vr)), m + 1));
        } else if let (Typ::Record(ra), Typ::Record(ua)) = (r, u) {
            lemma_fin_rw(s, s2, g, tt, rr, ra, ua, (n - 1) as nat);
            let (m, va) = choose|m: nat, va: Rw| reads_rw(s2, ra, va, m);
            assert(reads(s2, t, Typ::Record(va), m + 1));
        } else if let (Typ::Variant(ra), Typ::Variant(ua)) = (r, u) {
            lemma_fin_rw(s, s2, g, tt, rr, ra, ua, (n - 1) as nat);
            let (m, va) = choose|m: nat, va: Rw| reads_rw(s2, ra, va, m);
            assert(reads(s2, t, Typ::Variant(va), m + 1));
        } else {
            assert(reads(s2, t, r, 0nat));
        }
    }
}

pub(super) proof fn lemma_fin_rw(s: &Store, s2: &Store, g: Tgt, tt: Typ, rr: Rw, ra: Rw, ua: Rw, n: nat)
    requires
        fin(s),
        bnd_ok(s, s2, g, tt, rr),
        reads_rw(s, ra, ua, n),
    ensures
        exists|m: nat, va: Rw| reads_rw(s2, ra, va, m),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, ra)->Some_0;
    lemma_rres_ext(s, s2, ra, h);
    lemma_rres_stuck(s, ra, h);
    if h is Var && !leaf_free_rw(h, g) {
        let y = h->Var_0;
        assert(g == Tgt::Row(y));
        lemma_rres_step(s2, y, rr);
        lemma_res_of_stuck(s, Typ::Record(rr));
        assert(has_reading(s, Typ::Record(rr)));
        let (k, uu) = choose|k: nat, uu: Typ| reads(s, Typ::Record(rr), uu, k);
        reveal_with_fuel(reads, 2);
        if let Typ::Record(w) = uu {
            assert(reads_rw(s, rr, w, (k - 1) as nat));
            assert(leaf_free_rw(w, g));
            lemma_reads_rw_bind(s, s2, g, rr, w, (k - 1) as nat);
            lemma_reads_rw_of_res_eq(s2, ra, rr, w, (k - 1) as nat);
            assert(reads_rw(s2, ra, w, (k - 1) as nat));
        }
    } else {
        if let Rw::Var(y) = h {
            assert(leaf_free_rw(Rw::Var(y), g));
            assert(rbound(s2, y) == rbound(s, y));
        }
        lemma_rres_of_stuck(s2, h);
        if let (Rw::Ext(l1, t, f1, r1), Rw::Ext(l2, u, f2, r2)) = (h, ua) {
            lemma_fin_reads(s, s2, g, tt, rr, *t, *u, (n - 1) as nat);
            lemma_fin_reads(s, s2, g, tt, rr, *f1, *f2, (n - 1) as nat);
            lemma_fin_rw(s, s2, g, tt, rr, *r1, *r2, (n - 1) as nat);
            let (m1, v1) = choose|m: nat, v: Typ| reads(s2, *t, v, m);
            let (mf, vf) = choose|m: nat, v: Typ| reads(s2, *f1, v, m);
            let (m2, v2) = choose|m: nat, v: Rw| reads_rw(s2, *r1, v, m);
            let m = if m1 > m2 && m1 > mf {
                m1
            } else if mf > m2 {
                mf
            } else {
                m2
            };
            lemma_reads_mono(s2, *t, v1, m1, m);
            lemma_reads_mono(s2, *f1, vf, mf, m);
            lemma_reads_rw_mono(s2, *r1, v2, m2, m);
            let va = Rw::Ext(l1, Box::new(v1), Box::new(vf), Box::new(v2));
            assert(reads_rw(s2, ra, va, m + 1));
        } else if let (Rw::Maybe(l1, p1, t, f1, r1), Rw::Maybe(l2, p2, u, f2, r2)) = (h, ua) {
            lemma_fin_reads(s, s2, g, tt, rr, *p1, *p2, (n - 1) as nat);
            lemma_fin_reads(s, s2, g, tt, rr, *t, *u, (n - 1) as nat);
            lemma_fin_reads(s, s2, g, tt, rr, *f1, *f2, (n - 1) as nat);
            lemma_fin_rw(s, s2, g, tt, rr, *r1, *r2, (n - 1) as nat);
            let (mp, vp) = choose|m: nat, v: Typ| reads(s2, *p1, v, m);
            let (m1, v1) = choose|m: nat, v: Typ| reads(s2, *t, v, m);
            let (mf, vf) = choose|m: nat, v: Typ| reads(s2, *f1, v, m);
            let (m2, v2) = choose|m: nat, v: Rw| reads_rw(s2, *r1, v, m);
            let m = if mp > m1 && mp > mf && mp > m2 {
                mp
            } else if m1 > mf && m1 > m2 {
                m1
            } else if mf > m2 {
                mf
            } else {
                m2
            };
            lemma_reads_mono(s2, *p1, vp, mp, m);
            lemma_reads_mono(s2, *t, v1, m1, m);
            lemma_reads_mono(s2, *f1, vf, mf, m);
            lemma_reads_rw_mono(s2, *r1, v2, m2, m);
            let va = Rw::Maybe(
                l1,
                Box::new(vp),
                Box::new(v1),
                Box::new(vf),
                Box::new(v2),
            );
            assert(reads_rw(s2, ra, va, m + 1));
        } else {
            assert(reads_rw(s2, ra, h, 0nat));
        }
    }
}

/// Binding a variable to a type or row that does not reach it keeps every type finite.
pub(super) proof fn lemma_fin_bind(s: &Store, s2: &Store, g: Tgt, tt: Typ, rr: Rw)
    requires
        fin(s),
        bnd_ok(s, s2, g, tt, rr),
    ensures
        fin(s2),
{
    assert forall|t: Typ| #[trigger] has_reading(s2, t) by {
        assert(has_reading(s, t));
        let (n, u) = choose|n: nat, u: Typ| reads(s, t, u, n);
        lemma_fin_reads(s, s2, g, tt, rr, t, u, n);
    }
}

/// What a plain call leaves behind: the substitutions only grew, no kind changed, lacks sets
/// only grew, and the variables it bound had no kinds. Ids it took are above the old limit, so
/// they were unbound and unkinded before.
pub open spec fn good(old: &Store, new: &Store) -> bool {
    &&& extends(old, new)
    &&& sorts_ok(old, new)
    &&& rsorts_ok(old, new)
    &&& lacks_grow(old, new)
    &&& new.limit() >= old.limit()
    &&& binds_sorted(old, new)
}

/// A run that bound only variables of sort `Any` and changed no kinds is `good`.
pub(super) proof fn lemma_good_of_plain(old: &Store, new: &Store)
    requires
        extends(old, new),
        new.kinds == old.kinds,
        new.row_kinds == old.row_kinds,
        lacks_grow(old, new),
        new.limit() >= old.limit(),
        binds_only_any(old, new),
    ensures
        good(old, new),
{
    assert forall|v: u32| #![trigger bound(new, v)]
        bound(new, v) is None implies finer(new.sort_at(v, u32::MAX), old.sort_at(v, u32::MAX)) by {
        old.lemma_sorts_follow_kinds(new, v, u32::MAX);
    }
    assert forall|v: u32| #![trigger bound(new, v)]
        bound(old, v) is None && bound(new, v) is Some implies ssat(
        new,
        old.sort_at(v, u32::MAX),
        bound(new, v)->Some_0,
    ) by {
        lemma_ssat_any(new, bound(new, v)->Some_0);
    }
    assert forall|v: u32| #![trigger rbound(new, v)]
        rbound(new, v) is None implies finer(
        new.row_sort_at(v, u32::MAX),
        old.row_sort_at(v, u32::MAX),
    ) by {
        old.lemma_row_sorts_follow_row_kinds(new, v, u32::MAX);
    }
    assert forall|v: u32| #![trigger rbound(new, v)]
        rbound(old, v) is None && rbound(new, v) is Some implies rssat(
        new,
        old.row_sort_at(v, u32::MAX),
        rbound(new, v)->Some_0,
    ) by {
        lemma_rssat_any(new, rbound(new, v)->Some_0);
    }
}

pub(super) proof fn lemma_good_refl(a: &Store)
    ensures
        good(a, a),
{
}

pub(super) proof fn lemma_good_trans(a: &Store, b: &Store, c: &Store)
    requires
        good(a, b),
        good(b, c),
    ensures
        good(a, c),
{
    assert forall|v: u32| #![trigger bound(c, v)]
        bound(c, v) is None implies finer(c.sort_at(v, u32::MAX), a.sort_at(v, u32::MAX)) by {
        assert(bound(b, v) is None);
        lemma_finer_trans(c.sort_at(v, u32::MAX), b.sort_at(v, u32::MAX), a.sort_at(v, u32::MAX));
    }
    assert forall|v: u32| #![trigger bound(c, v)]
        bound(a, v) is None && bound(c, v) is Some implies ssat(
        c,
        a.sort_at(v, u32::MAX),
        bound(c, v)->Some_0,
    ) by {
        if bound(b, v) is None {
            lemma_ssat_finer(c, b.sort_at(v, u32::MAX), a.sort_at(v, u32::MAX), bound(c, v)->Some_0);
        } else {
            assert(bound(c, v) == bound(b, v));
            lemma_ssat_ext(b, c, a.sort_at(v, u32::MAX), bound(b, v)->Some_0);
        }
    }
    assert forall|v: u32| #![trigger rbound(c, v)]
        rbound(c, v) is None implies finer(c.row_sort_at(v, u32::MAX), a.row_sort_at(v, u32::MAX)) by {
        assert(rbound(b, v) is None);
        lemma_finer_trans(
            c.row_sort_at(v, u32::MAX),
            b.row_sort_at(v, u32::MAX),
            a.row_sort_at(v, u32::MAX),
        );
    }
    assert forall|v: u32| #![trigger rbound(c, v)]
        rbound(a, v) is None && rbound(c, v) is Some implies rssat(
        c,
        a.row_sort_at(v, u32::MAX),
        rbound(c, v)->Some_0,
    ) by {
        if rbound(b, v) is None {
            lemma_rssat_finer(
                c,
                b.row_sort_at(v, u32::MAX),
                a.row_sort_at(v, u32::MAX),
                rbound(c, v)->Some_0,
            );
        } else {
            assert(rbound(c, v) == rbound(b, v));
            lemma_rssat_ext(b, c, a.row_sort_at(v, u32::MAX), rbound(b, v)->Some_0);
        }
    }
}

/// A substitution that respects the store and makes two types the same, one reading as the
/// variable `x` and the other as `t`, gives `x` what it gives `t`.
pub(super) proof fn lemma_unify_var(
    sg: Subst,
    s: &Store,
    ta: Typ,
    tb: Typ,
    tx: Typ,
    tt: Typ,
    x: u32,
    t: Typ,
    var_first: bool,
)
    requires
        respects(sg, s),
        unifies(sg, ta, tb),
        var_first ==> tx == ta && tt == tb,
        !var_first ==> tx == tb && tt == ta,
        res(s, tx) == Some(Typ::Var(x)),
        res(s, tt) == Some(t),
    ensures
        kall((sg.ty)(x), apply(sg, t)),
{
    lemma_apply_res(sg, s, tx, Typ::Var(x));
    lemma_apply_res(sg, s, tt, t);
    if !var_first {
        lemma_kall_sym(apply(sg, ta), apply(sg, tb));
    }
    assert(apply(sg, Typ::Var(x)) == (sg.ty)(x));
    lemma_kall_sym(apply(sg, tx), (sg.ty)(x));
    lemma_kall_trans((sg.ty)(x), apply(sg, tx), apply(sg, tt));
    lemma_kall_trans((sg.ty)(x), apply(sg, tt), apply(sg, t));
}

} // verus!
