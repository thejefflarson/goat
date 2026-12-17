//! What a call hands on (`carries`) and how it passes premises 2 to 4 from a type to its reading
//! in a later store; binds, the empty call and two calls in sequence carry.

use super::*;
use vstd::prelude::*;

verus! {

/// What a bind of `x` to `tt` carries, with the substitution unchanged: `x` now reads as what
/// `tt` read as (the occurs check keeps `x` out of it), so its premises are those of `tt`'s side;
/// every other old variable `s0` left free is still free. `tt`'s side reads by `x`'s sort.
pub proof fn lemma_carries_bind(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    sg: Subst,
    lim: int,
    x: u32,
    tt: Typ,
)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        respects(sg, s),
        prem_one(s0, sg, tt),
        fd_var(fs, fs, x, full(s0, tt)),
        flags_leaf(full(s0, tt)),
    ensures
        carries(s0, s, fs, fs, sg, sg, lim),
{
    lemma_fd_bind(s0, s, fs, lim, x, tt);
    let u = full(s0, tt);
    lemma_full_reads(s0, tt);
    let n = choose|n: nat| reads(s0, tt, u, n);
    assert(leaf_free(u, Tgt::Ty(x)));
    lemma_reads_bind(s0, s, Tgt::Ty(x), tt, u, n);
    lemma_full_is(s, tt, u, n);
    lemma_res_step(s, x, tt);
    lemma_full_res_eq(s, Typ::Var(x), tt);
    lemma_ld_mono(s0, s, sg, u);
    assert forall|v: u32|
        #![trigger full(s, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies {
        &&& kall((sg.ty)(v), apply(sg, full(s, Typ::Var(v))))
        &&& ps_a(sg, full(s, Typ::Var(v)))
        &&& ld_t(s, sg, full(s, Typ::Var(v)))
        &&& af_t(sg, full(s, Typ::Var(v)))
    } by {
        if v == x {
            assert(kall((sg.ty)(x), apply(sg, tt)));
            lemma_apply_full(sg, s, tt);
            lemma_kall_trans((sg.ty)(x), apply(sg, tt), apply(sg, u));
        } else {
            assert(leaf_free(Typ::Var(v), Tgt::Ty(x)));
            assert(bound(s, v) == bound(s0, v));
            lemma_full_leaf(s, Typ::Var(v));
            lemma_kall_refl((sg.ty)(v));
        }
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies {
        &&& kr_all((sg.row)(w), apply_rw(sg, full_rw(s, Rw::Var(w))))
        &&& psr_a(sg, full_rw(s, Rw::Var(w)))
        &&& ldr_d(s, sg, full_rw(s, Rw::Var(w)))
        &&& afr_t(sg, full_rw(s, Rw::Var(w)))
    } by {
        assert(leaf_free_rw(Rw::Var(w), Tgt::Ty(x)));
        assert(rbound(s, w) == rbound(s0, w));
        lemma_full_rw_leaf(s, Rw::Var(w));
        lemma_kr_all_refl((sg.row)(w));
    }
    assert forall|w: u32, l: Seq<char>|
        #![trigger s0.lacks_at(w, u32::MAX, l)]
        w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l) implies rl_d(
        s,
        full_rw(s, Rw::Var(w)),
        l,
    ) by {
        assert(leaf_free_rw(Rw::Var(w), Tgt::Ty(x)));
        assert(rbound(s, w) == rbound(s0, w));
        lemma_full_rw_leaf(s, Rw::Var(w));
        assert(s.lacks_at(w, u32::MAX, l));
    }
}

/// What a call hands on, for premises 2 to 4 (`PkgD`'s `psA`, `PkgE`'s `ldT` and `PkgF`'s `af`
/// of `GoatUnifySpec.v`): each old variable that `s` leaves free reads in `s2` as a type whose image under `sg2` is, up
/// to `req`, its image under `sg`, and meets `ps_a`, `ld_t` and `af_t` there; each old row
/// variable reads as a row that meets them, whose image is the variable's up to `req`, and that
/// lacks, read in `s2`, what the variable lacked in `s`. The sorts are `sg`'s. The flag discipline
/// passes from `fs` to `fs2` (`fd_carries`).
pub open spec fn carries(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
) -> bool {
    &&& fd_carries(s, s2, fs, fs2, lim)
    &&& sg2.tsort == sg.tsort
    &&& sg2.rsort == sg.rsort
    &&& forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < lim && bound(s, v) is None ==> {
            &&& kall((sg.ty)(v), apply(sg2, full(s2, Typ::Var(v))))
            &&& ps_a(sg2, full(s2, Typ::Var(v)))
            &&& ld_t(s2, sg2, full(s2, Typ::Var(v)))
            &&& af_t(sg2, full(s2, Typ::Var(v)))
        }
    &&& forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < lim && rbound(s, w) is None ==> {
            &&& kr_all((sg.row)(w), apply_rw(sg2, full_rw(s2, Rw::Var(w))))
            &&& psr_a(sg2, full_rw(s2, Rw::Var(w)))
            &&& ldr_d(s2, sg2, full_rw(s2, Rw::Var(w)))
            &&& afr_t(sg2, full_rw(s2, Rw::Var(w)))
        }
    &&& forall|w: u32, l: Seq<char>|
        #![trigger s.lacks_at(w, u32::MAX, l)]
        w < lim && rbound(s, w) is None && s.lacks_at(w, u32::MAX, l) ==> rl_d(
            s2,
            full_rw(s2, Rw::Var(w)),
            l,
        )
}

/// `rl_d` passes from a row to its reading in a later store.
proof fn lemma_carry_rl(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    r: Rw,
    l: Seq<char>,
)
    requires
        carries(s, s2, fs, fs2, sg, sg2, lim),
        rw_below(r, lim),
        free_rw(s, r),
        rw_fin(s2, r),
        rl_d(s, r, l),
    ensures
        rl_d(s2, full_rw(s2, r), l),
    decreases r,
{
    match r {
        Rw::Ext(l2, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l2, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_rl(s, s2, fs, fs2, sg, sg2, lim, *rest, l);
        },
        Rw::Maybe(l2, p, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_maybe(s2, r, l2, *p, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_rl(s, s2, fs, fs2, sg, sg2, lim, *rest, l);
            if l == l2 {
                lemma_full_leaf(s2, *p);
            }
        },
        Rw::Var(w) => {},
        Rw::Empty => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// A sort that the image of `t` under `sg` satisfies, the image of its reading in a later store
/// under `sg2` satisfies, given what the call carries.
proof fn lemma_sat_carry(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    k: Sort,
    t: Typ,
    bv: Seq<u32>,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        typ_below(t, lim),
        free_t(s, t),
        ps_a(sg, t),
        sat_b(sg, k, apply(sg, t), bv),
    ensures
        sat_b(sg2, k, apply(sg2, full(s2, t)), bv),
    decreases t, 1nat,
{
    match t {
        Typ::Var(v) => {
            let w = apply(sg2, full(s2, t));
            lemma_sat_kall(sg, k, (sg.ty)(v), w, bv);
            lemma_sat_agree(sg, sg2, k, w, bv);
        },
        Typ::Func(xs, r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_func(s2, t, xs, *r);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            if k != Sort::Any && k != Sort::Literal {
                lemma_rsat_carry(s, s2, fs, fs2, sg, sg2, lim, k, r, bv);
            }
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            if k == Sort::Eq {
                lemma_rsat_carry(s, s2, fs, fs2, sg, sg2, lim, k, r, bv);
            }
        },
        _ => {
            lemma_full_leaf(s2, t);
            lemma_sat_agree(sg, sg2, k, t, bv);
        },
    }
}

proof fn lemma_rsat_carry(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    k: Sort,
    r: Rw,
    bv: Seq<u32>,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        rw_below(r, lim),
        free_rw(s, r),
        rw_fin(s2, r),
        psr_a(sg, r),
        rsat_b(sg, k, apply_rw(sg, r), bv),
    ensures
        rsat_b(sg2, k, apply_rw(sg2, full_rw(s2, r)), bv),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_sat_carry(s, s2, fs, fs2, sg, sg2, lim, k, *t, bv);
            lemma_rsat_carry(s, s2, fs, fs2, sg, sg2, lim, k, *rest, bv);
        },
        Rw::Maybe(l, q, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_maybe(s2, r, l, *q, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_pres(s, s2, fs, fs2, sg, sg2, lim, *q);
            if apply(sg, *q) != Typ::Bool {
                lemma_sat_carry(s, s2, fs, fs2, sg, sg2, lim, k, *t, bv);
            }
            lemma_rsat_carry(s, s2, fs, fs2, sg, sg2, lim, k, *rest, bv);
        },
        Rw::Var(w) => {
            let u = apply_rw(sg2, full_rw(s2, r));
            lemma_rsat_kall(sg, k, (sg.row)(w), u, bv);
            lemma_rsat_agree(sg, sg2, k, u, bv);
        },
        Rw::Empty => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// A presence `ps_a` allows reads the same in a later store.
proof fn lemma_carry_pres(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    q: Typ,
)
    requires
        carries(s, s2, fs, fs2, sg, sg2, lim),
        typ_below(q, lim),
        free_t(s, q),
        apply(sg, q) == Typ::Unit || apply(sg, q) == Typ::Bool,
    ensures
        apply(sg2, full(s2, q)) == apply(sg, q),
{
    match q {
        Typ::Var(v) => {
            assert(v < lim);
            lemma_kall_pres(apply(sg, q), apply(sg2, full(s2, q)));
        },
        _ => {
            lemma_full_leaf(s2, q);
        },
    }
}

/// Premises 2 to 4 pass from a type to its reading in a later store, given what the call
/// carries for the variables in it.
proof fn lemma_carry_t(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    t: Typ,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        typ_below(t, lim),
        free_t(s, t),
        ps_a(sg, t),
        ld_t(s, sg, t),
        af_t(sg, t),
    ensures
        ps_a(sg2, full(s2, t)),
        ld_t(s2, sg2, full(s2, t)),
        af_t(sg2, full(s2, t)),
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
            lemma_ps_func(sg, xs, *r);
            lemma_ld_func(s, sg, xs, *r);
            lemma_af_func(sg, xs, *r);
            assert forall|i: int| #![trigger us[i]]
                0 <= i < us.len() implies ps_a(sg2, us[i]) && ld_t(s2, sg2, us[i]) && af_t(
                sg2,
                us[i],
            ) by {
                assert(typ_below(xs[i], lim));
                lemma_carry_t(s, s2, fs, fs2, sg, sg2, lim, xs[i]);
            }
            lemma_carry_t(s, s2, fs, fs2, sg, sg2, lim, *r);
            lemma_ps_func(sg2, us, ur);
            lemma_ld_func(s2, sg2, us, ur);
            lemma_af_func(sg2, us, ur);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_carry_rw(s, s2, fs, fs2, sg, sg2, lim, r);
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_carry_rw(s, s2, fs, fs2, sg, sg2, lim, r);
        },
        _ => {
            lemma_full_leaf(s2, t);
        },
    }
}

proof fn lemma_carry_rw(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    r: Rw,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        rw_below(r, lim),
        free_rw(s, r),
        rw_fin(s2, r),
        psr_a(sg, r),
        ldr_d(s, sg, r),
        afr_t(sg, r),
    ensures
        psr_a(sg2, full_rw(s2, r)),
        ldr_d(s2, sg2, full_rw(s2, r)),
        afr_t(sg2, full_rw(s2, r)),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_t(s, s2, fs, fs2, sg, sg2, lim, *t);
            lemma_carry_rw(s, s2, fs, fs2, sg, sg2, lim, *rest);
        },
        Rw::Maybe(l, q, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_maybe(s2, r, l, *q, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_t(s, s2, fs, fs2, sg, sg2, lim, *t);
            lemma_carry_rw(s, s2, fs, fs2, sg, sg2, lim, *rest);
            let pq = apply(sg, *q);
            lemma_carry_pres(s, s2, fs, fs2, sg, sg2, lim, *q);
            if pq == Typ::Bool {
                lemma_carry_rl(s, s2, fs, fs2, sg, sg2, lim, *rest, l);
                lemma_sat_carry(s, s2, fs, fs2, sg, sg2, lim, Sort::Eq, *t, Seq::empty());
            }
        },
        Rw::Var(w) => {},
        Rw::Empty => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// Premises 2 to 4 on an input, read in the store a call started from, pass to the input read in
/// the store it left, given what the call carries for the old variables (`PkgD`, `PkgE`, `PkgF`).
/// `rows_agree` does not pass this way (`example_rows_agree_not_through_binding`): it is asked
/// of each call's own pair. The flag discipline passes the same way.
pub proof fn lemma_prem_carry(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    x: Typ,
)
    requires
        fin(s),
        fin(s2),
        extends(s, s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        typ_below(full(s, x), lim),
        prem_one(s, sg, x),
    ensures
        prem_one(s2, sg2, x),
        fd_t(fs, full(s, x)) ==> fd_t(fs2, full(s2, x)),
{
    lemma_full_free(s, x);
    lemma_carry_t(s, s2, fs, fs2, sg, sg2, lim, full(s, x));
    lemma_full_full(s, s2, x);
    if fd_t(fs, full(s, x)) {
        lemma_fd_carry_t(s, s2, fs, fs2, lim, full(s, x));
    }
}

/// The image of a type under `sg` and the image of its reading in a later store under `sg2` are
/// equal up to `req`, given what the call carries for the variables in it: `lemma_apply_reads`
/// across a call. Its presences are `Unit` or `Bool` under `sg` and its flags are leaves, for the
/// reasons `lemma_apply_reads` gives.
proof fn lemma_carry_kall(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    t: Typ,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        typ_below(t, lim),
        free_t(s, t),
        ps_a(sg, t),
        flags_leaf(t),
    ensures
        kall(apply(sg, t), apply(sg2, full(s2, t))),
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
            lemma_ps_func(sg, xs, *r);
            let (at, au) = (apply(sg, t), apply(sg2, u));
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kall(
                at->Func_0[i],
                au->Func_0[i],
            ) by {
                assert(typ_below(xs[i], lim));
                assert(free_t(s, xs[i]));
                assert(flags_leaf(xs[i]));
                lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, xs[i]);
            }
            lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, *r);
            lemma_kall_func(at->Func_0, *at->Func_1, au->Func_0, *au->Func_1);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_carry_kall_rw(s, s2, fs, fs2, sg, sg2, lim, r);
            lemma_kall_rows(apply_rw(sg, r), apply_rw(sg2, full_rw(s2, r)));
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_carry_kall_rw(s, s2, fs, fs2, sg, sg2, lim, r);
            lemma_kall_rows(apply_rw(sg, r), apply_rw(sg2, full_rw(s2, r)));
        },
        _ => {
            lemma_full_leaf(s2, t);
            lemma_kall_refl(t);
        },
    }
}

proof fn lemma_carry_kall_rw(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    r: Rw,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        rw_below(r, lim),
        free_rw(s, r),
        rw_fin(s2, r),
        psr_a(sg, r),
        flags_leaf_rw(r),
    ensures
        kr_all(apply_rw(sg, r), apply_rw(sg2, full_rw(s2, r))),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, *t);
            lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, *f);
            lemma_carry_kall_rw(s, s2, fs, fs2, sg, sg2, lim, *rest);
            lemma_kr_all_cons(
                l,
                apply(sg, *t),
                apply(sg, *f),
                apply_rw(sg, *rest),
                apply(sg2, full(s2, *t)),
                apply(sg2, full(s2, *f)),
                apply_rw(sg2, full_rw(s2, *rest)),
            );
        },
        Rw::Maybe(l, q, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_maybe(s2, r, l, *q, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_pres(s, s2, fs, fs2, sg, sg2, lim, *q);
            let pp = apply(sg, *q);
            lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, *t);
            lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, *f);
            lemma_carry_kall_rw(s, s2, fs, fs2, sg, sg2, lim, *rest);
            lemma_kr_all_cons_maybe(
                l,
                pp,
                apply(sg, *t),
                apply(sg, *f),
                apply_rw(sg, *rest),
                apply(sg2, full(s2, *t)),
                apply(sg2, full(s2, *f)),
                apply_rw(sg2, full_rw(s2, *rest)),
            );
        },
        Rw::Var(w) => {},
        Rw::Empty => {
            lemma_full_rw_leaf(s2, r);
            lemma_kr_all_refl(r);
        },
    }
}

/// A call that changes nothing carries everything, with `sg` as its own witness.
pub(in crate::plain) proof fn lemma_carries_refl(s0: &Store, fs: Set<u32>, sg: Subst, lim: int)
    ensures
        carries(s0, s0, fs, fs, sg, sg, lim),
{
    assert forall|v: u32|
        #![trigger full(s0, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies full(s0, Typ::Var(v)) == Typ::Var(v) && kall(
        (sg.ty)(v),
        apply(sg, Typ::Var(v)),
    ) by {
        lemma_full_leaf(s0, Typ::Var(v));
        lemma_kall_refl((sg.ty)(v));
    }
    assert forall|w: u32|
        #![trigger full_rw(s0, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies full_rw(s0, Rw::Var(w)) == Rw::Var(w) && kr_all(
        (sg.row)(w),
        apply_rw(sg, Rw::Var(w)),
    ) by {
        lemma_full_rw_leaf(s0, Rw::Var(w));
        lemma_kr_all_refl((sg.row)(w));
    }
    assert forall|w: u32, l: Seq<char>|
        #![trigger s0.lacks_at(w, u32::MAX, l)]
        w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l) implies rl_d(
        s0,
        full_rw(s0, Rw::Var(w)),
        l,
    ) by {
        lemma_full_rw_leaf(s0, Rw::Var(w));
    }
}

/// What a bind of the row variable `x` to `rr` carries, with the substitution unchanged: `x` now
/// reads as what `rr` read as, so its premises are those of `rr`, and it lacks what it lacked as
/// `rr` does in `s`; every other old variable is still free.
pub proof fn lemma_carries_bind_row(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    sg: Subst,
    lim: int,
    x: u32,
    rr: Rw,
)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Row(x), Typ::Unit, rr),
        lacks_grow(s0, s),
        respects(sg, s0),
        kr_all((sg.row)(x), apply_rw(sg, rr)),
        prem_rw(s0, sg, rr),
        fd_rw(fs, full_rw(s0, rr)),
        forall|l: Seq<char>|
            #![trigger s0.lacks_at(x, u32::MAX, l)]
            s0.lacks_at(x, u32::MAX, l) ==> rl_d(s, full_rw(s0, rr), l),
    ensures
        carries(s0, s, fs, fs, sg, sg, lim),
{
    lemma_fd_bind_row(s0, s, fs, fs, lim, x, rr);
    let ur = full_rw(s0, rr);
    let t = Typ::Record(rr);
    lemma_res_of_stuck(s0, t);
    lemma_full_record(s0, t, rr);
    lemma_fd_flags_leaf(fs, Typ::Record(ur));
    lemma_apply_full(sg, s0, t);
    lemma_kall_rows(apply_rw(sg, rr), apply_rw(sg, ur));
    lemma_kr_all_trans((sg.row)(x), apply_rw(sg, rr), apply_rw(sg, ur));
    lemma_ldr_mono(s0, s, sg, ur);
    assert forall|v: u32|
        #![trigger full(s, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies {
        &&& kall((sg.ty)(v), apply(sg, full(s, Typ::Var(v))))
        &&& ps_a(sg, full(s, Typ::Var(v)))
        &&& ld_t(s, sg, full(s, Typ::Var(v)))
        &&& af_t(sg, full(s, Typ::Var(v)))
    } by {
        assert(leaf_free(Typ::Var(v), Tgt::Row(x)));
        assert(bound(s, v) == bound(s0, v));
        lemma_full_leaf(s, Typ::Var(v));
        lemma_kall_refl((sg.ty)(v));
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies {
        &&& kr_all((sg.row)(w), apply_rw(sg, full_rw(s, Rw::Var(w))))
        &&& psr_a(sg, full_rw(s, Rw::Var(w)))
        &&& ldr_d(s, sg, full_rw(s, Rw::Var(w)))
        &&& afr_t(sg, full_rw(s, Rw::Var(w)))
    } by {
        if w != x {
            assert(leaf_free_rw(Rw::Var(w), Tgt::Row(x)));
            assert(rbound(s, w) == rbound(s0, w));
            lemma_full_rw_leaf(s, Rw::Var(w));
            lemma_kr_all_refl((sg.row)(w));
        }
    }
    assert forall|w: u32, l: Seq<char>|
        #![trigger s0.lacks_at(w, u32::MAX, l)]
        w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l) implies rl_d(
        s,
        full_rw(s, Rw::Var(w)),
        l,
    ) by {
        if w != x {
            assert(leaf_free_rw(Rw::Var(w), Tgt::Row(x)));
            assert(rbound(s, w) == rbound(s0, w));
            lemma_full_rw_leaf(s, Rw::Var(w));
            assert(s.lacks_at(w, u32::MAX, l));
        }
    }
}

/// What two calls in sequence carry composes: an old variable of the first reads, after the
/// first, as a type the second carries on (`lemma_carry_t`, `lemma_carry_kall`), and its reading
/// after the second is that type's (`lemma_full_full`). The flags of what it reads as after the
/// first are leaves by the discipline the first carries, which `lemma_carry_kall` needs.
pub proof fn lemma_carries_trans(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs1: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg1: Subst,
    sg2: Subst,
    lim: int,
    lim1: int,
)
    requires
        fin(s1),
        fin(s2),
        extends(s1, s2),
        carries(s0, s1, fs, fs1, sg, sg1, lim),
        carries(s1, s2, fs1, fs2, sg1, sg2, lim1),
        s1.wf(),
        lim <= s1.limit(),
        s1.limit() <= lim1,
    ensures
        carries(s0, s2, fs, fs2, sg, sg2, lim),
{
    lemma_full_vars_below(s0, s1, lim, lim1);
    lemma_fd_carries_trans(s0, s1, s2, fs, fs1, fs2, lim, lim1);
    assert forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies {
        &&& kall((sg.ty)(v), apply(sg2, full(s2, Typ::Var(v))))
        &&& ps_a(sg2, full(s2, Typ::Var(v)))
        &&& ld_t(s2, sg2, full(s2, Typ::Var(v)))
        &&& af_t(sg2, full(s2, Typ::Var(v)))
    } by {
        let x = Typ::Var(v);
        let u1 = full(s1, x);
        assert(typ_below(u1, lim1));
        lemma_fd_carries_flags_leaf(s0, s1, fs, fs1, lim, v);
        lemma_full_free(s1, x);
        lemma_full_full(s1, s2, x);
        lemma_carry_t(s1, s2, fs1, fs2, sg1, sg2, lim1, u1);
        lemma_carry_kall(s1, s2, fs1, fs2, sg1, sg2, lim1, u1);
        lemma_kall_trans((sg.ty)(v), apply(sg1, u1), apply(sg2, full(s2, x)));
    }
    assert forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies {
        &&& kr_all((sg.row)(w), apply_rw(sg2, full_rw(s2, Rw::Var(w))))
        &&& psr_a(sg2, full_rw(s2, Rw::Var(w)))
        &&& ldr_d(s2, sg2, full_rw(s2, Rw::Var(w)))
        &&& afr_t(sg2, full_rw(s2, Rw::Var(w)))
    } by {
        let r = Rw::Var(w);
        let u1 = full_rw(s1, r);
        assert(rw_below(u1, lim1));
        assert(fd_rw(fs1, u1));
        lemma_fd_flags_leaf_rw(fs1, u1);
        lemma_full_rw_full(s1, s2, r);
        lemma_carry_rw(s1, s2, fs1, fs2, sg1, sg2, lim1, u1);
        lemma_carry_kall_rw(s1, s2, fs1, fs2, sg1, sg2, lim1, u1);
        lemma_kr_all_trans((sg.row)(w), apply_rw(sg1, u1), apply_rw(sg2, full_rw(s2, r)));
    }
    assert forall|w: u32, l: Seq<char>|
        #![trigger s0.lacks_at(w, u32::MAX, l)]
        w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l) implies rl_d(
        s2,
        full_rw(s2, Rw::Var(w)),
        l,
    ) by {
        let r = Rw::Var(w);
        let u1 = full_rw(s1, r);
        assert(full_rw(s1, r) == u1);
        assert(rw_below(u1, lim1));
        assert(rl_d(s1, u1, l));
        lemma_full_rw_full(s1, s2, r);
        lemma_carry_rl(s1, s2, fs1, fs2, sg1, sg2, lim1, u1, l);
    }
}

} // verus!
