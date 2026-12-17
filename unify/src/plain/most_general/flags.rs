//! The flag discipline: the flag variables of a call are leaves, and the discipline passes from a
//! type to its reading in a later store.

use super::*;
use vstd::prelude::*;

verus! {

/// The flag discipline (`fd`) on `t`, read at a type position: the variables of `fs` are the flag
/// variables. Every method flag is a constant or a flag variable, and every variable at a type or
/// a presence is not a flag variable. The calculus has no flags, so it has no twin in
/// `GoatUnifySpec.v`. Without it a call can bind a flag variable that also stands at a type to a
/// function (`example_flag_bound_off_leaf`); the checker never makes such a variable, since it
/// mints a flag variable fresh for a flag position only.
pub open spec fn fd_t(fs: Set<u32>, t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => !fs.contains(v),
        Typ::Func(xs, r) => (forall|i: int| 0 <= i < xs.len() ==> fd_t(fs, #[trigger] xs[i]))
            && fd_t(fs, *r),
        Typ::Record(r) | Typ::Variant(r) => fd_rw(fs, r),
        _ => true,
    }
}

pub open spec fn fd_rw(fs: Set<u32>, r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => fd_t(fs, *t) && fd_flag(fs, *m) && fd_rw(fs, *rest),
        Rw::Maybe(_, p, t, m, rest) => fd_t(fs, *p) && fd_t(fs, *t) && fd_flag(fs, *m) && fd_rw(
            fs,
            *rest,
        ),
        _ => true,
    }
}

/// A method flag under the discipline: a constant, or a variable of `fs`.
pub open spec fn fd_flag(fs: Set<u32>, m: Typ) -> bool {
    &&& leaf_t(m)
    &&& m is Var ==> fs.contains(m->Var_0)
}

/// The discipline on the two inputs of a call, read through the store: an input premise of
/// `UnifierMostGeneral`'s Verus statement beside `ps_a`, `ld_t` and `af_t`.
pub open spec fn flag_disc(s: &Store, fs: Set<u32>, a: Typ, b: Typ) -> bool {
    &&& fd_t(fs, full(s, a))
    &&& fd_t(fs, full(s, b))
}

/// What the old variable `v` reads as keeps its sort: a flag variable reads as a flag, any other
/// as a type, both under the later set `fs2`.
pub open spec fn fd_var(fs: Set<u32>, fs2: Set<u32>, v: u32, u: Typ) -> bool {
    if fs.contains(v) {
        fd_flag(fs2, u)
    } else {
        fd_t(fs2, u)
    }
}

/// The discipline a call hands on: every old variable `s` leaves free reads in `s2` as a flag or
/// a type by its sort, and every old row variable as a row, under the flag variables `fs2`.
pub open spec fn fd_carries(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int) -> bool {
    &&& forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < lim && bound(s, v) is None ==> fd_var(fs, fs2, v, full(s2, Typ::Var(v)))
    &&& forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < lim && rbound(s, w) is None ==> fd_rw(fs2, full_rw(s2, Rw::Var(w)))
}

/// The discipline makes every flag a leaf.
pub proof fn lemma_fd_flags_leaf(fs: Set<u32>, t: Typ)
    requires
        fd_t(fs, t),
    ensures
        flags_leaf(t),
    decreases t, 1nat,
{
    match t {
        Typ::Func(xs, r) => {
            assert forall|i: int| 0 <= i < xs.len() implies flags_leaf(#[trigger] xs[i]) by {
                lemma_fd_flags_leaf(fs, xs[i]);
            }
            lemma_fd_flags_leaf(fs, *r);
        },
        Typ::Record(r) => lemma_fd_flags_leaf_rw(fs, r),
        Typ::Variant(r) => lemma_fd_flags_leaf_rw(fs, r),
        _ => {},
    }
}

pub(in crate::plain) proof fn lemma_fd_flags_leaf_rw(fs: Set<u32>, r: Rw)
    requires
        fd_rw(fs, r),
    ensures
        flags_leaf_rw(r),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => {
            lemma_fd_flags_leaf(fs, *t);
            lemma_fd_flags_leaf_rw(fs, *rest);
        },
        Rw::Maybe(_, _, t, _, rest) => {
            lemma_fd_flags_leaf(fs, *t);
            lemma_fd_flags_leaf_rw(fs, *rest);
        },
        _ => {},
    }
}

/// An old variable reads, after a call that carries the discipline, as a type whose flags are
/// leaves: a flag variable as a leaf, any other as a type under the discipline.
pub proof fn lemma_fd_carries_flags_leaf(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    lim: int,
    v: u32,
)
    requires
        fd_carries(s, s2, fs, fs2, lim),
        v < lim,
        bound(s, v) is None,
    ensures
        flags_leaf(full(s2, Typ::Var(v))),
{
    let u = full(s2, Typ::Var(v));
    assert(fd_var(fs, fs2, v, u));
    if !fs.contains(v) {
        lemma_fd_flags_leaf(fs2, u);
    }
}

/// The discipline passes from a type to its reading in a later store, given what the call
/// carries for the variables in it.
pub(in crate::plain) proof fn lemma_fd_carry_t(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int, t: Typ)
    requires
        fin(s2),
        fd_carries(s, s2, fs, fs2, lim),
        typ_below(t, lim),
        free_t(s, t),
        fd_t(fs, t),
    ensures
        fd_t(fs2, full(s2, t)),
    decreases t, 1nat,
{
    match t {
        Typ::Var(v) => {
            assert(fd_var(fs, fs2, v, full(s2, t)));
        },
        Typ::Func(xs, r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_func(s2, t, xs, *r);
            let u = full(s2, t);
            let (us, ur) = (u->Func_0, *u->Func_1);
            assert(u == Typ::Func(us, Box::new(ur)));
            assert forall|i: int| #![trigger us[i]] 0 <= i < us.len() implies fd_t(fs2, us[i]) by {
                assert(typ_below(xs[i], lim));
                assert(free_t(s, xs[i]));
                assert(fd_t(fs, xs[i]));
                lemma_fd_carry_t(s, s2, fs, fs2, lim, xs[i]);
            }
            lemma_fd_carry_t(s, s2, fs, fs2, lim, *r);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_fd_carry_rw(s, s2, fs, fs2, lim, r);
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_fd_carry_rw(s, s2, fs, fs2, lim, r);
        },
        _ => {
            lemma_full_leaf(s2, t);
        },
    }
}

/// A flag under the discipline reads as one in a later store.
proof fn lemma_fd_carry_flag(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int, m: Typ)
    requires
        fd_carries(s, s2, fs, fs2, lim),
        typ_below(m, lim),
        free_t(s, m),
        fd_flag(fs, m),
    ensures
        fd_flag(fs2, full(s2, m)),
{
    match m {
        Typ::Var(v) => {
            assert(fd_var(fs, fs2, v, full(s2, m)));
        },
        _ => {
            lemma_full_leaf(s2, m);
        },
    }
}

proof fn lemma_fd_carry_rw(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int, r: Rw)
    requires
        fin(s2),
        fd_carries(s, s2, fs, fs2, lim),
        rw_below(r, lim),
        free_rw(s, r),
        rw_fin(s2, r),
        fd_rw(fs, r),
    ensures
        fd_rw(fs2, full_rw(s2, r)),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_fd_carry_t(s, s2, fs, fs2, lim, *t);
            lemma_fd_carry_flag(s, s2, fs, fs2, lim, *f);
            lemma_fd_carry_rw(s, s2, fs, fs2, lim, *rest);
        },
        Rw::Maybe(l, q, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_maybe(s2, r, l, *q, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_fd_carry_t(s, s2, fs, fs2, lim, *q);
            lemma_fd_carry_t(s, s2, fs, fs2, lim, *t);
            lemma_fd_carry_flag(s, s2, fs, fs2, lim, *f);
            lemma_fd_carry_rw(s, s2, fs, fs2, lim, *rest);
        },
        Rw::Var(w) => {},
        Rw::Empty => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// A bind of a type variable carries the discipline with the flag variables unchanged when what
/// it binds to has the variable's sort: a type for a type variable (`unify_plain`'s bind arm,
/// `bind_record`), a flag for a flag variable (`unify_flag`, which binds to a leaf), and `Unit`,
/// `Bool` or a presence variable for a presence variable (`unify_pres`, `absent_pres`).
pub proof fn lemma_fd_bind(s0: &Store, s: &Store, fs: Set<u32>, lim: int, x: u32, tt: Typ)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        fd_var(fs, fs, x, full(s0, tt)),
    ensures
        fd_carries(s0, s, fs, fs, lim),
        full(s, Typ::Var(x)) == full(s0, tt),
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
        v < lim && bound(s0, v) is None implies fd_var(fs, fs, v, full(s, Typ::Var(v))) by {
        if v != x {
            assert(leaf_free(Typ::Var(v), Tgt::Ty(x)));
            assert(bound(s, v) == bound(s0, v));
            lemma_full_leaf(s, Typ::Var(v));
        }
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies fd_rw(fs, full_rw(s, Rw::Var(w))) by {
        assert(leaf_free_rw(Rw::Var(w), Tgt::Ty(x)));
        assert(rbound(s, w) == rbound(s0, w));
        lemma_full_rw_leaf(s, Rw::Var(w));
    }
}

/// A bind of a row variable carries the discipline to any `fs2` that agrees with `fs` on the old
/// variables and under which the row it binds to reads by the discipline: `surface` grows a row
/// variable with a fresh flag variable, which joins `fs2`, and a fresh field variable, which does
/// not.
pub proof fn lemma_fd_bind_row(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    lim: int,
    w: u32,
    rr: Rw,
)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Row(w), Typ::Unit, rr),
        forall|v: u32|
            #![trigger fs2.contains(v)]
            v < lim ==> (fs2.contains(v) <==> fs.contains(v)),
        fd_rw(fs2, full_rw(s0, rr)),
    ensures
        fd_carries(s0, s, fs, fs2, lim),
        full_rw(s, Rw::Var(w)) == full_rw(s0, rr),
{
    let ur = full_rw(s0, rr);
    lemma_res_of_stuck(s0, Typ::Record(rr));
    lemma_row_fin(s0, Typ::Record(rr));
    let n = choose|n: nat| reads_rw(s0, rr, ur, n);
    assert(leaf_free_rw(ur, Tgt::Row(w)));
    lemma_reads_rw_bind(s0, s, Tgt::Row(w), rr, ur, n);
    lemma_rres_step(s, w, rr);
    assert(reads_rw(s, Rw::Var(w), ur, n));
    lemma_full_rw_is(s, Rw::Var(w), ur, n);
    assert forall|v: u32|
        #![trigger full(s, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies fd_var(fs, fs2, v, full(s, Typ::Var(v))) by {
        assert(leaf_free(Typ::Var(v), Tgt::Row(w)));
        assert(bound(s, v) == bound(s0, v));
        lemma_full_leaf(s, Typ::Var(v));
        assert(fs2.contains(v) <==> fs.contains(v));
    }
    assert forall|w2: u32|
        #![trigger full_rw(s, Rw::Var(w2))]
        w2 < lim && rbound(s0, w2) is None implies fd_rw(fs2, full_rw(s, Rw::Var(w2))) by {
        if w2 != w {
            assert(leaf_free_rw(Rw::Var(w2), Tgt::Row(w)));
            assert(rbound(s, w2) == rbound(s0, w2));
            lemma_full_rw_leaf(s, Rw::Var(w2));
        }
    }
}

/// `surface`'s growth of a row variable (`grown_row`) carries the discipline: the fresh flag
/// variable `first + 2` joins the flag variables, and the fresh field variable `first` is not one.
pub proof fn lemma_fd_grown(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    lim: int,
    w: u32,
    first: u32,
    l: Seq<char>,
)
    requires
        fin(s0),
        fin(s),
        lim <= first,
        first + 2 < u32::MAX,
        bound(s0, first) is None,
        bound(s0, (first + 2) as u32) is None,
        rbound(s0, (first + 1) as u32) is None,
        bnd_ok(
            s0,
            s,
            Tgt::Row(w),
            Typ::Unit,
            Rw::Ext(
                l,
                Box::new(Typ::Var(first)),
                Box::new(Typ::Var((first + 2) as u32)),
                Box::new(Rw::Var((first + 1) as u32)),
            ),
        ),
    ensures
        fd_carries(s0, s, fs, fs.remove(first).insert((first + 2) as u32), lim),
        full_rw(s, Rw::Var(w)) == Rw::Ext(
            l,
            Box::new(Typ::Var(first)),
            Box::new(Typ::Var((first + 2) as u32)),
            Box::new(Rw::Var((first + 1) as u32)),
        ),
{
    let rr = Rw::Ext(
        l,
        Box::new(Typ::Var(first)),
        Box::new(Typ::Var((first + 2) as u32)),
        Box::new(Rw::Var((first + 1) as u32)),
    );
    let fs2 = fs.remove(first).insert((first + 2) as u32);
    let t = Typ::Record(rr);
    assert(free_t(s0, Typ::Var(first)));
    assert(free_t(s0, Typ::Var((first + 2) as u32)));
    assert(free_rw(s0, Rw::Var((first + 1) as u32)));
    assert(free_rw(s0, rr));
    lemma_res_of_stuck(s0, t);
    lemma_full_record(s0, t, rr);
    lemma_full_self(s0, t);
    assert(fd_t(fs2, Typ::Var(first)));
    assert(fd_flag(fs2, Typ::Var((first + 2) as u32)));
    assert(fd_rw(fs2, Rw::Var((first + 1) as u32)));
    assert(fd_rw(fs2, rr));
    assert forall|v: u32| #![trigger fs2.contains(v)] v < lim implies (fs2.contains(v)
        <==> fs.contains(v)) by {
        assert(v != first && v != (first + 2) as u32);
    }
    lemma_fd_bind_row(s0, s, fs, fs2, lim, w, rr);
}

/// The discipline a call hands on composes: what the first call's old variables read as is, in
/// the second's store, read further by the second.
pub proof fn lemma_fd_carries_trans(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs1: Set<u32>,
    fs2: Set<u32>,
    lim: int,
    lim1: int,
)
    requires
        fin(s1),
        fin(s2),
        extends(s1, s2),
        fd_carries(s0, s1, fs, fs1, lim),
        fd_carries(s1, s2, fs1, fs2, lim1),
        s1.wf(),
        lim <= s1.limit(),
        s1.limit() <= lim1,
    ensures
        fd_carries(s0, s2, fs, fs2, lim),
{
    lemma_full_vars_below(s0, s1, lim, lim1);
    assert forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies fd_var(fs, fs2, v, full(s2, Typ::Var(v))) by {
        let x = Typ::Var(v);
        let u1 = full(s1, x);
        assert(fd_var(fs, fs1, v, u1));
        assert(typ_below(u1, lim1));
        lemma_full_free(s1, x);
        lemma_full_full(s1, s2, x);
        if fs.contains(v) {
            lemma_fd_carry_flag(s1, s2, fs1, fs2, lim1, u1);
        } else {
            lemma_fd_carry_t(s1, s2, fs1, fs2, lim1, u1);
        }
    }
    assert forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies fd_rw(fs2, full_rw(s2, Rw::Var(w))) by {
        let r = Rw::Var(w);
        let u1 = full_rw(s1, r);
        assert(fd_rw(fs1, u1));
        assert(rw_below(u1, lim1));
        lemma_full_rw_full(s1, s2, r);
        lemma_fd_carry_rw(s1, s2, fs1, fs2, lim1, u1);
    }
}

} // verus!
