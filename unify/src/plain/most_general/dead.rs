//! The dead-only frame: a substitution that differs from `sg` only at atoms dead in a type leaves
//! the type's image unchanged up to `req`.

use super::*;
use vstd::prelude::*;

verus! {

/// No type or row variable of `ps` occurs where `apply` reads the type (it does not read a
/// recursive type).
pub open spec fn typ_avoids(t: Typ, ps: Set<u32>) -> bool
    decreases t,
{
    match t {
        Typ::Func(xs, r) => (forall|i: int|
            0 <= i < xs.len() ==> typ_avoids(#[trigger] xs[i], ps)) && typ_avoids(*r, ps),
        Typ::Record(r) | Typ::Variant(r) => rw_avoids(r, ps),
        Typ::Var(v) => !ps.contains(v),
        _ => true,
    }
}

pub open spec fn rw_avoids(r: Rw, ps: Set<u32>) -> bool
    decreases r,
{
    match r {
        Rw::Ext(_, t, m, rest) => typ_avoids(*t, ps) && typ_avoids(*m, ps) && rw_avoids(*rest, ps),
        Rw::Maybe(_, p, t, m, rest) => {
            typ_avoids(*p, ps) && typ_avoids(*t, ps) && typ_avoids(*m, ps) && rw_avoids(*rest, ps)
        },
        Rw::Var(w) => !ps.contains(w),
        Rw::Empty => true,
    }
}

/// An atom that a type does not mention occurs in it only where `sg` reads it dead.
proof fn lemma_dead_avoids(sg: Subst, p: u32, d: bool, t: Typ)
    requires
        typ_avoids(t, Set::empty().insert(p)),
    ensures
        dead_t(sg, p, d, t),
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => {
            assert forall|i: int| 0 <= i < xs.len() implies dead_t(sg, p, d, xs[i]) by {
                lemma_dead_avoids(sg, p, d, xs[i]);
            }
            lemma_dead_avoids(sg, p, d, *r);
        },
        Typ::Record(r) => lemma_dead_rw_avoids(sg, p, d, r),
        Typ::Variant(r) => lemma_dead_rw_avoids(sg, p, d, r),
        _ => {},
    }
}

proof fn lemma_dead_rw_avoids(sg: Subst, p: u32, d: bool, r: Rw)
    requires
        rw_avoids(r, Set::empty().insert(p)),
    ensures
        dead_rw(sg, p, d, r),
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            lemma_dead_avoids(sg, p, d, *t);
            lemma_dead_avoids(sg, p, d, *m);
            lemma_dead_rw_avoids(sg, p, d, *rest);
        },
        Rw::Maybe(_, q, t, m, rest) => {
            lemma_dead_avoids(sg, p, d, *q);
            lemma_dead_avoids(sg, p, d || apply(sg, *q) == Typ::Bool, *t);
            lemma_dead_avoids(sg, p, d, *m);
            lemma_dead_rw_avoids(sg, p, d, *rest);
        },
        _ => {},
    }
}

/// A leaf that `sg1` changes no live atom of reads the same under `sg1` as under `sg`.
proof fn lemma_leaf_same(sg: Subst, sg1: Subst, t: Typ)
    requires
        off_dead(sg, sg1, t),
        leaf_t(t),
    ensures
        apply(sg1, t) == apply(sg, t),
{
    if let Typ::Var(v) = t {
        assert(!dead_t(sg, v, false, t));
        assert(same_at(sg, sg1, v));
    }
}

/// A row related to another stays related when both gain an entry in front whose presences are
/// the same and whose fields and flags are related unless the presence is `Bool`.
pub(in crate::plain) proof fn lemma_rperm_cons_maybe(
    eq: spec_fn(Typ, Typ) -> bool,
    l: Seq<char>,
    p: Typ,
    t1: Typ,
    m1: Typ,
    r1: Rw,
    t2: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        rperm(eq, r1, r2),
        p == Typ::Bool || (eq(t1, t2) && eq(m1, m2)),
    ensures
        rperm(
            eq,
            Rw::Maybe(l, Box::new(p), Box::new(t1), Box::new(m1), Box::new(r1)),
            Rw::Maybe(l, Box::new(p), Box::new(t2), Box::new(m2), Box::new(r2)),
        ),
{
    let a = Rw::Maybe(l, Box::new(p), Box::new(t1), Box::new(m1), Box::new(r1));
    let b = Rw::Maybe(l, Box::new(p), Box::new(t2), Box::new(m2), Box::new(r2));
    assert(rtail(a) == rtail(r1) && rtail(b) == rtail(r2));
    assert forall|l2: Seq<char>| #[trigger] cols_rel(eq, rcols(a, l2), rcols(b, l2)) by {
        assert(cols_rel(eq, rcols(r1, l2), rcols(r2, l2)));
        if l2 == l {
            let (c1, c2) = (rcols(r1, l), rcols(r2, l));
            if !(p == Typ::Bool && c1.len() == 0 && rtail(r1) == Rw::Empty) {
                let (x, y) = (rcols(a, l), rcols(b, l));
                assert(x == seq![(p, t1, m1)].add(c1));
                assert(y == seq![(p, t2, m2)].add(c2));
                assert forall|i: int| #![trigger x[i], y[i]] 0 <= i < x.len() implies erel(
                    eq,
                    x[i],
                    y[i],
                ) by {
                    if i > 0 {
                        assert(x[i] == c1[i - 1]);
                        assert(y[i] == c2[i - 1]);
                        lemma_cols_at(eq, c1, c2, i - 1);
                    }
                }
            }
        }
    }
}

/// The same for an extension.
proof fn lemma_rperm_cons_ext(
    eq: spec_fn(Typ, Typ) -> bool,
    l: Seq<char>,
    t1: Typ,
    m1: Typ,
    r1: Rw,
    t2: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        rperm(eq, r1, r2),
        eq(t1, t2),
        eq(m1, m2),
    ensures
        rperm(
            eq,
            Rw::Ext(l, Box::new(t1), Box::new(m1), Box::new(r1)),
            Rw::Ext(l, Box::new(t2), Box::new(m2), Box::new(r2)),
        ),
{
    lemma_rperm_find(eq, l, t1, m1, r1, Rw::Ext(l, Box::new(t2), Box::new(m2), Box::new(r2)));
}

/// The frame at one depth: when `sg1` differs from `sg` only at atoms that occur in `t` only
/// inside fields `sg` reads absent, `t` reads under the two as types equal to `n` levels. The
/// presences of `t` are leaves (`ps_a`), so they read the same, and a field they make absent is
/// not compared.
proof fn lemma_kt_dead(sg: Subst, sg1: Subst, n: nat, t: Typ)
    requires
        off_dead(sg, sg1, t),
        ps_a(sg, t),
        flags_leaf(t),
    ensures
        kt(n, apply(sg1, t), apply(sg, t)),
    decreases t, 1nat, 0nat,
{
    reveal_with_fuel(kt, 2);
    match t {
        Typ::Func(xs, r) => {
            if n > 0 {
                lemma_ps_func(sg, xs, *r);
                let (a1, a2) = (apply(sg1, t), apply(sg, t));
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kt(
                    (n - 1) as nat,
                    a1->Func_0[i],
                    a2->Func_0[i],
                ) by {
                    assert(flags_leaf(xs[i]));
                    assert forall|p: u32| #[trigger]
                        same_at(sg, sg1, p) || dead_t(sg, p, false, xs[i]) by {
                        if !same_at(sg, sg1, p) {
                            assert(dead_t(sg, p, false, t));
                        }
                    }
                    lemma_kt_dead(sg, sg1, (n - 1) as nat, xs[i]);
                }
                assert forall|p: u32| #[trigger] same_at(sg, sg1, p) || dead_t(sg, p, false, *r) by {
                    if !same_at(sg, sg1, p) {
                        assert(dead_t(sg, p, false, t));
                    }
                }
                lemma_kt_dead(sg, sg1, (n - 1) as nat, *r);
                lemma_kt_args_all((n - 1) as nat, a1->Func_0, a2->Func_0);
            }
        },
        Typ::Record(r) => {
            if n > 0 {
                assert forall|p: u32| #[trigger] same_at(sg, sg1, p) || dead_rw(sg, p, false, r) by {
                    if !same_at(sg, sg1, p) {
                        assert(dead_t(sg, p, false, t));
                    }
                }
                lemma_rperm_dead(sg, sg1, (n - 1) as nat, r);
            }
        },
        Typ::Variant(r) => {
            if n > 0 {
                assert forall|p: u32| #[trigger] same_at(sg, sg1, p) || dead_rw(sg, p, false, r) by {
                    if !same_at(sg, sg1, p) {
                        assert(dead_t(sg, p, false, t));
                    }
                }
                lemma_rperm_dead(sg, sg1, (n - 1) as nat, r);
            }
        },
        Typ::Var(v) => {
            lemma_leaf_same(sg, sg1, t);
            lemma_kt_refl(n, apply(sg1, t));
        },
        _ => {
            lemma_kt_refl(n, apply(sg1, t));
        },
    }
}

proof fn lemma_rperm_dead(sg: Subst, sg1: Subst, n: nat, r: Rw)
    requires
        off_dead_rw(sg, sg1, r),
        psr_a(sg, r),
        flags_leaf_rw(r),
    ensures
        rperm(kt_eq(n), apply_rw(sg1, r), apply_rw(sg, r)),
    decreases r, 1nat, 0nat,
{
    let eq = kt_eq(n);
    match r {
        Rw::Ext(l, t, m, rest) => {
            assert forall|p: u32| #[trigger]
                same_at(sg, sg1, p) || (dead_t(sg, p, false, *t) && dead_t(sg, p, false, *m)
                    && dead_rw(sg, p, false, *rest)) by {
                if !same_at(sg, sg1, p) {
                    assert(dead_rw(sg, p, false, r));
                }
            }
            lemma_kt_dead(sg, sg1, n, *t);
            lemma_leaf_same(sg, sg1, *m);
            lemma_kt_refl(n, apply(sg, *m));
            lemma_rperm_dead(sg, sg1, n, *rest);
            lemma_rperm_cons_ext(
                eq,
                l,
                apply(sg1, *t),
                apply(sg1, *m),
                apply_rw(sg1, *rest),
                apply(sg, *t),
                apply(sg, *m),
                apply_rw(sg, *rest),
            );
        },
        Rw::Maybe(l, q, t, m, rest) => {
            let dq = apply(sg, *q) == Typ::Bool;
            assert forall|p: u32| #[trigger]
                same_at(sg, sg1, p) || (dead_t(sg, p, false, *q) && dead_t(sg, p, dq, *t)
                    && dead_t(sg, p, false, *m) && dead_rw(sg, p, false, *rest)) by {
                if !same_at(sg, sg1, p) {
                    assert(dead_rw(sg, p, false, r));
                }
            }
            assert(leaf_t(*q));
            lemma_leaf_same(sg, sg1, *q);
            let pp = apply(sg, *q);
            if !dq {
                lemma_kt_dead(sg, sg1, n, *t);
            }
            lemma_leaf_same(sg, sg1, *m);
            lemma_kt_refl(n, apply(sg, *m));
            lemma_rperm_dead(sg, sg1, n, *rest);
            lemma_rperm_cons_maybe(
                eq,
                l,
                pp,
                apply(sg1, *t),
                apply(sg1, *m),
                apply_rw(sg1, *rest),
                apply(sg, *t),
                apply(sg, *m),
                apply_rw(sg, *rest),
            );
        },
        _ => {
            if let Rw::Var(w) = r {
                assert(!dead_rw(sg, w, false, r));
                assert(same_at(sg, sg1, w));
            }
            assert forall|a: Typ| #[trigger] eq(a, a) by {
                lemma_kt_refl(n, a);
            }
            lemma_rperm_refl(eq, apply_rw(sg, r));
        },
    }
}

/// The dead-only frame: a `sg1` that differs from `sg` only at atoms dead-only in `t` leaves `t`
/// the same type up to `req`, whatever images it gives them.
pub proof fn lemma_dead_frame(sg: Subst, sg1: Subst, t: Typ)
    requires
        ps_a(sg, t),
        flags_leaf(t),
        forall|p: u32| #![trigger same_at(sg, sg1, p)] same_at(sg, sg1, p) || dead_only(sg, p, t),
    ensures
        re_keeps(sg, sg1, t),
{
    assert(off_dead(sg, sg1, t));
    assert forall|n: nat| #[trigger] kt(n, apply(sg1, t), apply(sg, t)) by {
        lemma_kt_dead(sg, sg1, n, t);
    }
}

/// A leaf reads dead alike under any two substitutions.
proof fn lemma_dead_leaf(sg: Subst, sg1: Subst, p: u32, d: bool, t: Typ)
    requires
        leaf_t(t),
    ensures
        dead_t(sg1, p, d, t) == dead_t(sg, p, d, t),
{
}

/// Where `sg1` differs from `sg` only at atoms dead in `t`, `sg1` reads an atom dead in `t`
/// only where `sg` does: the presences at live places read the same.
pub(in crate::plain) proof fn lemma_dead_re(sg: Subst, sg1: Subst, p: u32, d: bool, t: Typ)
    requires
        ps_a(sg, t),
        flags_leaf(t),
        forall|c: u32| #![trigger same_at(sg, sg1, c)] same_at(sg, sg1, c) || dead_t(sg, c, d, t),
        dead_t(sg1, p, d, t),
    ensures
        dead_t(sg, p, d, t),
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => {
            lemma_ps_func(sg, xs, *r);
            assert forall|i: int| 0 <= i < xs.len() implies dead_t(sg, p, d, #[trigger] xs[i]) by {
                assert(flags_leaf(xs[i]));
                assert forall|c: u32| #[trigger] same_at(sg, sg1, c) || dead_t(sg, c, d, xs[i]) by {
                    if !same_at(sg, sg1, c) {
                        assert(dead_t(sg, c, d, t));
                    }
                }
                assert(dead_t(sg1, p, d, xs[i]));
                lemma_dead_re(sg, sg1, p, d, xs[i]);
            }
            assert forall|c: u32| #[trigger] same_at(sg, sg1, c) || dead_t(sg, c, d, *r) by {
                if !same_at(sg, sg1, c) {
                    assert(dead_t(sg, c, d, t));
                }
            }
            lemma_dead_re(sg, sg1, p, d, *r);
        },
        Typ::Record(r) | Typ::Variant(r) => {
            assert forall|c: u32| #[trigger] same_at(sg, sg1, c) || dead_rw(sg, c, d, r) by {
                if !same_at(sg, sg1, c) {
                    assert(dead_t(sg, c, d, t));
                }
            }
            lemma_dead_re_rw(sg, sg1, p, d, r);
        },
        _ => {},
    }
}

proof fn lemma_dead_re_rw(sg: Subst, sg1: Subst, p: u32, d: bool, r: Rw)
    requires
        psr_a(sg, r),
        flags_leaf_rw(r),
        forall|c: u32| #![trigger same_at(sg, sg1, c)] same_at(sg, sg1, c) || dead_rw(sg, c, d, r),
        dead_rw(sg1, p, d, r),
    ensures
        dead_rw(sg, p, d, r),
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            assert forall|c: u32| #[trigger]
                same_at(sg, sg1, c) || (dead_t(sg, c, d, *t) && dead_rw(sg, c, d, *rest)) by {
                if !same_at(sg, sg1, c) {
                    assert(dead_rw(sg, c, d, r));
                }
            }
            lemma_dead_re(sg, sg1, p, d, *t);
            lemma_dead_leaf(sg, sg1, p, d, *m);
            lemma_dead_re_rw(sg, sg1, p, d, *rest);
        },
        Rw::Maybe(_, q, t, m, rest) => {
            let dq = d || apply(sg, *q) == Typ::Bool;
            assert forall|c: u32| #[trigger]
                same_at(sg, sg1, c) || (dead_t(sg, c, d, *q) && dead_t(sg, c, dq, *t) && dead_rw(
                    sg,
                    c,
                    d,
                    *rest,
                )) by {
                if !same_at(sg, sg1, c) {
                    assert(dead_rw(sg, c, d, r));
                }
            }
            assert(leaf_t(*q));
            if !d {
                lemma_leaf_same(sg, sg1, *q);
            }
            assert(dq == (d || apply(sg1, *q) == Typ::Bool));
            lemma_dead_leaf(sg, sg1, p, d, *q);
            lemma_dead_re(sg, sg1, p, dq, *t);
            lemma_dead_leaf(sg, sg1, p, d, *m);
            lemma_dead_re_rw(sg, sg1, p, d, *rest);
        },
        _ => {},
    }
}

} // verus!
