//! Counterexamples that fix the shape of the most-general statement: why conclusion 1 and the
//! premises on the inputs are what they are.

use super::*;
use vstd::prelude::*;

verus! {

/// A call can give an old type a flag that is not a leaf, so `flags_leaf(full(s0, x))` does not
/// carry to `full(s, x)`. Nothing keeps a variable that stands in a flag position out of a type
/// position: `unify_plain` on `f ~ () -> Int` takes its bind arm (no kinds, the occurs check
/// passes) and binds `f` to the function, and the record `{l^f: Int}`, flag `f`, then reads with
/// the function as its flag. `ps_a`, `ld_t`, `af_t`, `rows_agree` and `rows_nodup` do not read a
/// flag, so none of them rules this out; the flag discipline does (`fd_t`): `f` cannot be both a
/// flag variable and a variable at a type. `bind_record` binds a variable to a record the same
/// way; `unify_flag`, `unify_pres` and `absent_pres` bind only to a leaf, and a row binding binds
/// no type variable.
pub(in crate::plain) proof fn example_flag_bound_off_leaf(s0: &Store, s: &Store, f: u32)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Ty(f), Typ::Func(Seq::empty(), Box::new(Typ::Int)), Rw::Empty),
    ensures
        ({
            let fun = Typ::Func(Seq::empty(), Box::new(Typ::Int));
            let x = Typ::Record(
                Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Var(f)), Box::new(Rw::Empty)),
            );
            &&& full(s0, x) == x
            &&& flags_leaf(full(s0, x))
            &&& full(s, x) == Typ::Record(
                Rw::Ext("l"@, Box::new(Typ::Int), Box::new(fun), Box::new(Rw::Empty)),
            )
            &&& !flags_leaf(full(s, x))
        }),
{
    let fun = Typ::Func(Seq::empty(), Box::new(Typ::Int));
    let ra = Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Var(f)), Box::new(Rw::Empty));
    let x = Typ::Record(ra);
    assert(free_t(s0, Typ::Var(f)));
    assert(free_t(s0, Typ::Int));
    assert(free_rw(s0, Rw::Empty));
    assert(free_rw(s0, ra));
    lemma_full_self(s0, x);
    lemma_res_of_stuck(s, x);
    lemma_full_record(s, x, ra);
    lemma_row_fin(s, x);
    lemma_rres_of_stuck(s, ra);
    lemma_full_rw_ext(s, ra, "l"@, Typ::Int, Typ::Var(f), Rw::Empty);
    lemma_full_self(s, Typ::Int);
    lemma_res_step(s, f, fun);
    lemma_full_res_eq(s, Typ::Var(f), fun);
    assert(free_t(s, Typ::Int));
    assert(free_t(s, fun));
    lemma_full_self(s, fun);
    lemma_rres_of_stuck(s, Rw::Empty);
    lemma_full_rw_leaf(s, Rw::Empty);
    assert(full_rw(s, ra) == Rw::Ext("l"@, Box::new(Typ::Int), Box::new(fun), Box::new(Rw::Empty)));
    assert(flags_leaf(Typ::Int));
    assert(flags_leaf_rw(Rw::Empty));
    assert(flags_leaf_rw(ra));
    assert(flags_leaf(x));
    assert(!leaf_t(fun));
    let rs = Rw::Ext("l"@, Box::new(Typ::Int), Box::new(fun), Box::new(Rw::Empty));
    assert(full(s, x) == Typ::Record(rs));
    assert(!flags_leaf_rw(rs));
}

/// The presence atom of a live entry is not dead-only, whatever `sg` reads it as: a new image
/// there could revive the entry.
proof fn example_dead_only_live_presence(sg: Subst, p: u32, l: Seq<char>)
    ensures
        !dead_only(
            sg,
            p,
            Typ::Record(
                Rw::Maybe(
                    l,
                    Box::new(Typ::Var(p)),
                    Box::new(Typ::Int),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
        ),
{
    reveal_with_fuel(dead_t, 4);
    reveal_with_fuel(dead_rw, 4);
}

/// An atom that occurs inside the field of an entry that `sg` reads absent is dead-only, whatever
/// `sg` makes of the atom.
proof fn example_dead_only_in_dead_field(sg: Subst, p: u32, q: u32, l: Seq<char>)
    requires
        (sg.ty)(q) == Typ::Bool,
        p != q,
    ensures
        dead_only(
            sg,
            p,
            Typ::Record(
                Rw::Maybe(
                    l,
                    Box::new(Typ::Var(q)),
                    Box::new(Typ::Var(p)),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
        ),
{
    reveal_with_fuel(dead_t, 4);
    reveal_with_fuel(dead_rw, 4);
}

/// A record of two plain fields `a` and `b`.
pub open spec fn cx_rec(ta: Typ, tb: Typ) -> Typ {
    Typ::Record(
        Rw::Ext(
            "a"@,
            Box::new(ta),
            Box::new(Typ::Unit),
            Box::new(Rw::Ext("b"@, Box::new(tb), Box::new(Typ::Unit), Box::new(Rw::Empty))),
        ),
    )
}

/// The closed record `{l^p: t}` of one entry of uncertain presence.
pub open spec fn cx_maybe(p: Typ, t: Typ) -> Typ {
    Typ::Record(Rw::Maybe("l"@, Box::new(p), Box::new(t), Box::new(Typ::Unit), Box::new(Rw::Empty)))
}

/// `sg` with `y` read as `t`.
pub open spec fn cx_with(sg: Subst, y: u32, t: Typ) -> Subst {
    Sub {
        ty: |x: u32|
            if x == y {
                t
            } else {
                (sg.ty)(x)
            },
        ..sg
    }
}

/// The counterexample of #1021 to step 2 with a re-choice of presence atoms only. The unifier
/// takes `{a: v, b: v}` against `{a: {l^r: y}, b: {l^q: Bool}}` to a store that binds `v` to
/// `{l^r: y}`, `r` to `q` and `y` to `Bool`. `sg` sends `v` to `{}`, `r` and `q` to `Bool` and `y`
/// to `Int`, and unifies the two. `y` is no presence atom of either input, so a `sg1` that differs
/// from `sg` only at presence atoms keeps `y` at `Int`, and no `sg2` agrees with it at `y` and
/// respects the store.
pub(in crate::plain) proof fn example_presence_rechoice_misses_dead_field(
    sg: Subst,
    sg1: Subst,
    s: &Store,
    sg2: Subst,
    v: u32,
    r: u32,
    q: u32,
    y: u32,
)
    requires
        v != r && v != q && v != y && r != q && r != y && q != y,
        (sg.ty)(v) == Typ::Record(Rw::Empty),
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
        (sg.ty)(y) == Typ::Int,
        forall|p: u32|
            #![trigger same_at(sg, sg1, p)]
            same_at(sg, sg1, p) || pres_t(p, cx_rec(Typ::Var(v), Typ::Var(v))) || pres_t(
                p,
                cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool)),
            ),
        bound(s, y) == Some(Typ::Bool),
        respects(sg2, s),
    ensures
        unifies(
            sg,
            cx_rec(Typ::Var(v), Typ::Var(v)),
            cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool)),
        ),
        !agree(sg1, sg2, y as int + 1),
{
    let e = Rw::Empty;
    let (l, u) = ("l"@, Typ::Unit);
    let ma = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Int), Box::new(u), Box::new(e));
    let mb = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Bool), Box::new(u), Box::new(e));
    let t2 = cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool));
    reveal_with_fuel(apply, 3);
    reveal_with_fuel(apply_rw, 3);
    assert(apply(sg, cx_maybe(Typ::Var(r), Typ::Var(y))) == Typ::Record(ma));
    assert(apply(sg, cx_maybe(Typ::Var(q), Typ::Bool)) == Typ::Record(mb));
    assert(apply(sg, cx_rec(Typ::Var(v), Typ::Var(v))) == cx_rec(Typ::Record(e), Typ::Record(e)));
    assert(apply(sg, t2) == cx_rec(Typ::Record(ma), Typ::Record(mb)));
    lemma_kr_all_abs(l, Typ::Int, u, e);
    lemma_kr_all_abs(l, Typ::Bool, u, e);
    lemma_kr_all_sym(ma, e);
    lemma_kr_all_sym(mb, e);
    lemma_kall_rows(e, ma);
    lemma_kall_rows(e, mb);
    lemma_kall_refl(u);
    lemma_kr_all_refl(e);
    let rb1 = Rw::Ext("b"@, Box::new(Typ::Record(e)), Box::new(u), Box::new(e));
    let rb2 = Rw::Ext("b"@, Box::new(Typ::Record(mb)), Box::new(u), Box::new(e));
    lemma_kr_all_cons("b"@, Typ::Record(e), u, e, Typ::Record(mb), u, e);
    lemma_kr_all_cons("a"@, Typ::Record(e), u, rb1, Typ::Record(ma), u, rb2);
    lemma_kall_rows(
        Rw::Ext("a"@, Box::new(Typ::Record(e)), Box::new(u), Box::new(rb1)),
        Rw::Ext("a"@, Box::new(Typ::Record(ma)), Box::new(u), Box::new(rb2)),
    );
    reveal_with_fuel(pres_t, 3);
    reveal_with_fuel(pres_r, 3);
    let rv = Rw::Ext("b"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(e));
    assert(!pres_r(y, rv));
    assert(!pres_r(y, Rw::Ext("a"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(rv))));
    assert(!pres_t(y, cx_maybe(Typ::Var(r), Typ::Var(y))));
    assert(!pres_t(y, cx_maybe(Typ::Var(q), Typ::Bool)));
    assert(!pres_t(y, cx_rec(Typ::Var(v), Typ::Var(v))));
    assert(!pres_t(y, t2));
    assert(same_at(sg, sg1, y));
    assert(apply(sg2, Typ::Bool) == Typ::Bool);
    assert(kall(sub_ty(sg2, y), Typ::Bool));
    lemma_kall_clash(Typ::Int, Typ::Bool);
}

/// The counterexample of #1021 meets conclusion 1 at the re-choice that reads `y` as `Bool`, the
/// type the unifier binds it to: `y` stands in the second input only inside the field of the
/// entry `l^r`, which `sg` reads absent.
proof fn example_rechoice_dead_field_var(sg: Subst, v: u32, r: u32, q: u32, y: u32)
    requires
        v != r && v != q && v != y && r != q && r != y && q != y,
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
    ensures
        ({
            let t1 = cx_rec(Typ::Var(v), Typ::Var(v));
            let t2 = cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool));
            let sy = cx_with(sg, y, Typ::Bool);
            &&& re_at(sg, sy, t1, t2)
            &&& re_keeps(sg, sy, t1)
            &&& re_keeps(sg, sy, t2)
        }),
{
    let t1 = cx_rec(Typ::Var(v), Typ::Var(v));
    let ta = cx_maybe(Typ::Var(r), Typ::Var(y));
    let tb = cx_maybe(Typ::Var(q), Typ::Bool);
    let t2 = cx_rec(ta, tb);
    let sy = cx_with(sg, y, Typ::Bool);
    reveal_with_fuel(occ_t, 3);
    reveal_with_fuel(occ_rw, 3);
    reveal_with_fuel(dead_t, 3);
    reveal_with_fuel(dead_rw, 3);
    reveal_with_fuel(ps_a, 3);
    reveal_with_fuel(psr_a, 3);
    reveal_with_fuel(flags_leaf, 3);
    reveal_with_fuel(flags_leaf_rw, 3);
    assert(occ_t(y, ta));
    assert(occ_t(y, t2));
    assert(dead_only(sg, y, ta));
    assert(dead_only(sg, y, tb));
    assert(dead_only(sg, y, t2));
    assert(dead_only(sg, y, t1));
    assert forall|p: u32| #![trigger same_at(sg, sy, p)]
        same_at(sg, sy, p) || ((occ_t(p, t1) || occ_t(p, t2)) && dead_only(sg, p, t1)
            && dead_only(sg, p, t2)) by {
        if p != y {
            assert(sub_ty(sy, p) == sub_ty(sg, p));
        }
    }
    let (e, u) = (Rw::Empty, Typ::Unit);
    let ra = Rw::Maybe("l"@, Box::new(Typ::Var(r)), Box::new(Typ::Var(y)), Box::new(u), Box::new(e));
    let rb = Rw::Maybe("l"@, Box::new(Typ::Var(q)), Box::new(Typ::Bool), Box::new(u), Box::new(e));
    let r1b = Rw::Ext("b"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(e));
    let r2b = Rw::Ext("b"@, Box::new(tb), Box::new(u), Box::new(e));
    assert(ta == Typ::Record(ra) && tb == Typ::Record(rb));
    assert(t1 == Typ::Record(Rw::Ext("a"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(r1b))));
    assert(t2 == Typ::Record(Rw::Ext("a"@, Box::new(ta), Box::new(u), Box::new(r2b))));
    assert(apply(sg, Typ::Var(r)) == Typ::Bool && apply(sg, Typ::Var(q)) == Typ::Bool);
    assert(psr_a(sg, ra) && psr_a(sg, rb));
    assert(ps_a(sg, ta) && ps_a(sg, tb));
    assert(psr_a(sg, r2b) && psr_a(sg, r1b));
    assert(ps_a(sg, t2) && ps_a(sg, t1));
    assert(flags_leaf_rw(ra) && flags_leaf_rw(rb));
    assert(flags_leaf(ta) && flags_leaf(tb));
    assert(flags_leaf_rw(r2b) && flags_leaf_rw(r1b));
    assert(flags_leaf(t2) && flags_leaf(t1));
    lemma_dead_frame(sg, sy, t1);
    lemma_dead_frame(sg, sy, t2);
}

/// The record `{a: ta, b: tb, c: tc}` of three plain fields.
pub open spec fn cx_rec3(ta: Typ, tb: Typ, tc: Typ) -> Typ {
    let u = Typ::Unit;
    Typ::Record(
        Rw::Ext(
            "a"@,
            Box::new(ta),
            Box::new(u),
            Box::new(
                Rw::Ext(
                    "b"@,
                    Box::new(tb),
                    Box::new(u),
                    Box::new(Rw::Ext("c"@, Box::new(tc), Box::new(u), Box::new(Rw::Empty))),
                ),
            ),
        ),
    )
}

/// A counterexample to step 2 under `rows_agree` alone, with the re-choice over dead-only atoms;
/// `meets_agree` excludes `sg` (`example_meets_agree_excludes_live_copy`). The unifier takes
/// `{a: v, b: v, c: y}` against `{a: {l^r: y}, b: {l^q: Int}, c: w}` cleanly to a store that
/// binds `v` to `{l^r: y}`, `r` to `q`, `y` to `Int` and `w` to `Int`. `sg` sends `v` to `{}`,
/// `r` and `q` to `Bool` and `y` and `w` to `Bool`; it unifies the two and the rows agree, since
/// the two `l` entries are never paired in the inputs' images. `y` stands live in the `c` entry of
/// the first input, so it is not dead-only and every re-choice keeps it at `Bool`, and no `sg2`
/// agrees with it at `y` and respects the store.
proof fn example_rechoice_misses_live_copy(
    sg: Subst,
    sg1: Subst,
    s: &Store,
    sg2: Subst,
    v: u32,
    r: u32,
    q: u32,
    y: u32,
    w: u32,
)
    requires
        v != r && v != q && v != y && v != w && r != q && r != y && r != w && q != y && q != w && y
            != w,
        (sg.ty)(v) == Typ::Record(Rw::Empty),
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
        (sg.ty)(y) == Typ::Bool,
        (sg.ty)(w) == Typ::Bool,
        re_at(
            sg,
            sg1,
            cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y)),
            cx_rec3(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int), Typ::Var(w)),
        ),
        bound(s, y) == Some(Typ::Int),
        respects(sg2, s),
    ensures
        unifies(
            sg,
            cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y)),
            cx_rec3(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int), Typ::Var(w)),
        ),
        rows_agree(
            sg,
            cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y)),
            cx_rec3(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int), Typ::Var(w)),
        ),
        !agree(sg1, sg2, y as int + 1),
{
    let e = Rw::Empty;
    let (l, u, bl) = ("l"@, Typ::Unit, Typ::Bool);
    let t1 = cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y));
    let t2 = cx_rec3(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int), Typ::Var(w));
    let ma = Rw::Maybe(l, Box::new(bl), Box::new(bl), Box::new(u), Box::new(e));
    let mb = Rw::Maybe(l, Box::new(bl), Box::new(Typ::Int), Box::new(u), Box::new(e));
    let (te, ta, tb) = (Typ::Record(e), Typ::Record(ma), Typ::Record(mb));
    reveal_with_fuel(apply, 4);
    reveal_with_fuel(apply_rw, 4);
    assert(apply(sg, cx_maybe(Typ::Var(r), Typ::Var(y))) == ta);
    assert(apply(sg, cx_maybe(Typ::Var(q), Typ::Int)) == tb);
    assert(apply(sg, t1) == cx_rec3(te, te, bl));
    let rw2 = Rw::Ext("c"@, Box::new(Typ::Var(w)), Box::new(u), Box::new(e));
    let rw1 = Rw::Ext("b"@, Box::new(cx_maybe(Typ::Var(q), Typ::Int)), Box::new(u), Box::new(rw2));
    assert(apply_rw(sg, rw2) == Rw::Ext("c"@, Box::new(bl), Box::new(u), Box::new(e)));
    assert(apply_rw(sg, rw1) == Rw::Ext(
        "b"@,
        Box::new(tb),
        Box::new(u),
        Box::new(Rw::Ext("c"@, Box::new(bl), Box::new(u), Box::new(e))),
    ));
    assert(apply(sg, t2) == cx_rec3(ta, tb, bl));
    lemma_kr_all_abs(l, bl, u, e);
    lemma_kr_all_abs(l, Typ::Int, u, e);
    lemma_kr_all_sym(ma, e);
    lemma_kr_all_sym(mb, e);
    lemma_kall_rows(e, ma);
    lemma_kall_rows(e, mb);
    lemma_kall_refl(u);
    lemma_kall_refl(bl);
    lemma_kr_all_refl(e);
    let rc = Rw::Ext("c"@, Box::new(bl), Box::new(u), Box::new(e));
    let rb1 = Rw::Ext("b"@, Box::new(te), Box::new(u), Box::new(rc));
    let rb2 = Rw::Ext("b"@, Box::new(tb), Box::new(u), Box::new(rc));
    let ra1 = Rw::Ext("a"@, Box::new(te), Box::new(u), Box::new(rb1));
    let ra2 = Rw::Ext("a"@, Box::new(ta), Box::new(u), Box::new(rb2));
    lemma_kr_all_cons("c"@, bl, u, e, bl, u, e);
    lemma_kr_all_cons("b"@, te, u, rc, tb, u, rc);
    lemma_kr_all_cons("a"@, te, u, rb1, ta, u, rb2);
    lemma_kall_rows(ra1, ra2);
    reveal_with_fuel(rents, 4);
    reveal_with_fuel(ag_l, 3);
    reveal_with_fuel(ag_l_eq, 2);
    reveal_with_fuel(ag_n, 2);
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(e, m), rents(ma, m)) by {
        assert(rents(e, m) =~= Seq::<(bool, Typ, Typ)>::empty());
    }
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(e, m), rents(mb, m)) by {
        assert(rents(e, m) =~= Seq::<(bool, Typ, Typ)>::empty());
    }
    lemma_ag_record(0, e, ma);
    lemma_ag_record(0, e, mb);
    assert(ag_n(1, bl, bl));
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(1)(rents(ra1, m), rents(ra2, m)) by {
        if m == "a"@ {
            assert(rents(ra1, m) =~= seq![(false, te, u)]);
            assert(rents(ra2, m) =~= seq![(false, ta, u)]);
        } else if m == "b"@ {
            assert(rents(ra1, m) =~= seq![(false, te, u)]);
            assert(rents(ra2, m) =~= seq![(false, tb, u)]);
        } else if m == "c"@ {
            assert(rents(ra1, m) =~= seq![(false, bl, u)]);
            assert(rents(ra2, m) =~= seq![(false, bl, u)]);
        } else {
            assert(rents(ra1, m) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(1, ra1, ra2);
    assert(ag_n(2, apply(sg, t1), apply(sg, t2)));
    reveal_with_fuel(dead_t, 2);
    reveal_with_fuel(dead_rw, 4);
    let ry = Rw::Ext("c"@, Box::new(Typ::Var(y)), Box::new(u), Box::new(e));
    let ry1 = Rw::Ext("b"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(ry));
    assert(!dead_t(sg, y, false, Typ::Var(y)));
    assert(!dead_rw(sg, y, false, ry));
    assert(!dead_rw(sg, y, false, ry1));
    assert(t1 == Typ::Record(Rw::Ext("a"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(ry1))));
    assert(!dead_only(sg, y, t1));
    assert(same_at(sg, sg1, y));
    assert(apply(sg2, Typ::Int) == Typ::Int);
    assert(kall(sub_ty(sg2, y), Typ::Int));
    lemma_kall_clash(bl, Typ::Int);
}

/// `meets_agree` excludes the witness of `example_rechoice_misses_live_copy`. The two `l` entries
/// both meet `v`, so they meet each other, and `sg` reads both absent with fields `Bool` and
/// `Int`. No re-choice helps: `r`, `q` and `y` each stand somewhere `sg` reads live.
proof fn example_meets_agree_excludes_live_copy(
    s: &Store,
    sg: Subst,
    v: u32,
    r: u32,
    q: u32,
    y: u32,
    w: u32,
)
    requires
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
        (sg.ty)(y) == Typ::Bool,
    ensures
        !meets_agree(
            s,
            sg,
            cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y)),
            cx_rec3(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int), Typ::Var(w)),
        ),
{
    let (ta, tb) = (cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int));
    let t1 = cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y));
    let t2 = cx_rec3(ta, tb, Typ::Var(w));
    let (r1, r2) = (t1->Record_0, t2->Record_0);
    let (tv, u, e) = (Typ::Var(v), Typ::Unit, Rw::Empty);
    reveal_with_fuel(rents, 4);
    assert(rents(r1, "a"@) =~= seq![(false, tv, u)]);
    assert(rents(r2, "a"@) =~= seq![(false, ta, u)]);
    assert(rents(r1, "b"@) =~= seq![(false, tv, u)]);
    assert(rents(r2, "b"@) =~= seq![(false, tb, u)]);
    assert(rents(r1, "a"@)[0].1 == tv && rents(r2, "a"@)[0].1 == ta);
    assert(rents(r1, "b"@)[0].1 == tv && rents(r2, "b"@)[0].1 == tb);
    assert(row_part(s, t1, r1, r2, tv, ta));
    assert(row_part(s, t1, r1, r2, tv, tb));
    assert(meet_part(s, t1, t2, tv, ta));
    assert(meet_part(s, t1, t2, tv, tb));
    assert(meets(s, 0, t1, t2, t1, t2));
    lemma_meets_part(s, 0, t1, t2, t1, t2, tv, ta);
    lemma_meets_part(s, 0, t1, t2, t1, t2, tv, tb);
    lemma_meets_sym(s, 1, t1, t2, tv, ta);
    lemma_meets_sym(s, 1, t1, t2, tv, tb);
    lemma_meets_junction(s, 2, t1, t2, ta, tv, tb);
    lemma_meets_sym(s, 3, t1, t2, ta, tb);
    reveal_with_fuel(dead_t, 2);
    reveal_with_fuel(dead_rw, 4);
    let ry = Rw::Ext("c"@, Box::new(Typ::Var(y)), Box::new(u), Box::new(e));
    let ry1 = Rw::Ext("b"@, Box::new(tv), Box::new(u), Box::new(ry));
    assert(!dead_rw(sg, y, false, ry));
    assert(!dead_rw(sg, y, false, ry1));
    assert(t1 == Typ::Record(Rw::Ext("a"@, Box::new(tv), Box::new(u), Box::new(ry1))));
    assert(!dead_only(sg, y, t1));
    let rw = Rw::Ext("c"@, Box::new(Typ::Var(w)), Box::new(u), Box::new(e));
    let rq = Rw::Ext("b"@, Box::new(tb), Box::new(u), Box::new(rw));
    assert(t2 == Typ::Record(Rw::Ext("a"@, Box::new(ta), Box::new(u), Box::new(rq))));
    let mr = Rw::Maybe("l"@, Box::new(Typ::Var(r)), Box::new(Typ::Var(y)), Box::new(u), Box::new(e));
    let mq = Rw::Maybe("l"@, Box::new(Typ::Var(q)), Box::new(Typ::Int), Box::new(u), Box::new(e));
    assert(ta == Typ::Record(mr) && tb == Typ::Record(mq));
    assert(!dead_t(sg, r, false, Typ::Var(r)));
    assert(!dead_rw(sg, r, false, mr));
    assert(!dead_t(sg, r, false, ta));
    assert(!dead_only(sg, r, t2));
    assert(!dead_t(sg, q, false, Typ::Var(q)));
    assert(!dead_rw(sg, q, false, mq));
    assert(!dead_t(sg, q, false, tb));
    assert(!dead_rw(sg, q, false, rq));
    assert(!dead_only(sg, q, t2));
    reveal_with_fuel(apply, 4);
    reveal_with_fuel(apply_rw, 4);
    let ma = Rw::Maybe("l"@, Box::new(Typ::Bool), Box::new(Typ::Bool), Box::new(u), Box::new(e));
    let mb = Rw::Maybe("l"@, Box::new(Typ::Bool), Box::new(Typ::Int), Box::new(u), Box::new(e));
    if meets_agree(s, sg, t1, t2) {
        let sg1 = choose|sg1: Subst| #[trigger] re_at(sg, sg1, t1, t2) && meets_ag(s, sg1, t1, t2);
        assert(same_at(sg, sg1, r));
        assert(same_at(sg, sg1, q));
        assert(same_at(sg, sg1, y));
        assert(apply(sg1, ta) == Typ::Record(ma));
        assert(apply(sg1, tb) == Typ::Record(mb));
        assert(rows_agree(sg1, tb, ta));
        let m = choose|m: nat| ag_n(m, apply(sg1, tb), apply(sg1, ta));
        example_rows_agree_rejects_dead_clash(m);
    }
}

/// Every pair the inputs meet is in `p`, when `p` holds of the inputs and is closed under one step.
proof fn lemma_meets_in(
    s: &Store,
    n: nat,
    t1: Typ,
    t2: Typ,
    a: Typ,
    b: Typ,
    p: spec_fn(Typ, Typ) -> bool,
)
    requires
        p(t1, t2),
        forall|x: Typ, y: Typ| #[trigger] meets_from(s, p, x, y) ==> p(x, y),
        meets(s, n, t1, t2, a, b),
    ensures
        p(a, b),
    decreases n,
{
    if !(a == t1 && b == t2) {
        let m = meets_eq(s, (n - 1) as nat, t1, t2);
        assert forall|x: Typ, y: Typ| #[trigger] m(x, y) implies p(x, y) by {
            lemma_meets_in(s, (n - 1) as nat, t1, t2, x, y, p);
        }
        lemma_meets_from_mono(s, m, p, a, b);
    }
}

proof fn lemma_meets_from_mono(
    s: &Store,
    m: spec_fn(Typ, Typ) -> bool,
    p: spec_fn(Typ, Typ) -> bool,
    a: Typ,
    b: Typ,
)
    requires
        meets_from(s, m, a, b),
        forall|x: Typ, y: Typ| #[trigger] m(x, y) ==> p(x, y),
    ensures
        meets_from(s, p, a, b),
{
    if exists|j: Typ| junction(j) && #[trigger] m(a, j) && m(j, b) {
        let j = choose|j: Typ| junction(j) && #[trigger] m(a, j) && m(j, b);
        assert(p(a, j) && p(j, b));
    }
    if exists|c: Typ, d: Typ| #[trigger] m(c, d) && meet_part(s, c, d, a, b) {
        let (c, d) = choose|c: Typ, d: Typ| #[trigger] m(c, d) && meet_part(s, c, d, a, b);
        assert(p(c, d));
    }
}

/// The pairs `{a: v, b: v}` and `{a: {l^r: y}, b: {l^q: Bool}}` meet: the inputs, the fields of
/// each label against `v`, the two `l` entries against each other through `v`, their fields
/// against each other through `y`, and the flags.
pub open spec fn cx_bound_pairs(v: u32, r: u32, q: u32, y: u32) -> spec_fn(Typ, Typ) -> bool {
    let (tv, ty, u, bl) = (Typ::Var(v), Typ::Var(y), Typ::Unit, Typ::Bool);
    let (ma, mb) = (cx_maybe(Typ::Var(r), ty), cx_maybe(Typ::Var(q), bl));
    let (t1, t2) = (cx_rec(tv, tv), cx_rec(ma, mb));
    |a: Typ, b: Typ|
        {
            ||| a == t1 && b == t2
            ||| a == t2 && b == t1
            ||| a == tv && (b == ma || b == mb)
            ||| b == tv && (a == ma || a == mb)
            ||| a == u && b == u
            ||| (a == ma || a == mb) && (b == ma || b == mb)
            ||| (a == ty || a == bl) && (b == ty || b == bl)
        }
}

proof fn lemma_cx_bound_closed(s: &Store, v: u32, r: u32, q: u32, y: u32, a: Typ, b: Typ)
    requires
        v != r && v != q && v != y && r != q && r != y && q != y,
        meets_from(s, cx_bound_pairs(v, r, q, y), a, b),
    ensures
        cx_bound_pairs(v, r, q, y)(a, b),
{
    let p = cx_bound_pairs(v, r, q, y);
    let (tv, ty, u, bl, e) = (Typ::Var(v), Typ::Var(y), Typ::Unit, Typ::Bool, Rw::Empty);
    let (ma, mb) = (cx_maybe(Typ::Var(r), ty), cx_maybe(Typ::Var(q), bl));
    let (t1, t2) = (cx_rec(tv, tv), cx_rec(ma, mb));
    let l = "l"@;
    let mr = Rw::Maybe(l, Box::new(Typ::Var(r)), Box::new(ty), Box::new(u), Box::new(e));
    let mq = Rw::Maybe(l, Box::new(Typ::Var(q)), Box::new(bl), Box::new(u), Box::new(e));
    let rb1 = Rw::Ext("b"@, Box::new(tv), Box::new(u), Box::new(e));
    let rb2 = Rw::Ext("b"@, Box::new(mb), Box::new(u), Box::new(e));
    let r1 = Rw::Ext("a"@, Box::new(tv), Box::new(u), Box::new(rb1));
    let r2 = Rw::Ext("a"@, Box::new(ma), Box::new(u), Box::new(rb2));
    assert(t1 == Typ::Record(r1) && t2 == Typ::Record(r2));
    assert(ma == Typ::Record(mr) && mb == Typ::Record(mq));
    assert(ma != mb);
    reveal_with_fuel(row_tail, 3);
    reveal_with_fuel(rents, 3);
    if exists|j: Typ| junction(j) && #[trigger] p(a, j) && p(j, b) {
        let j = choose|j: Typ| junction(j) && #[trigger] p(a, j) && p(j, b);
        assert(j == tv || j == ty);
    }
    if exists|c: Typ, d: Typ| #[trigger] p(c, d) && meet_part(s, c, d, a, b) {
        let (c, d) = choose|c: Typ, d: Typ| #[trigger] p(c, d) && meet_part(s, c, d, a, b);
        assert(c is Record && d is Record);
        let (rc, rd) = (c->Record_0, d->Record_0);
        assert(row_part(s, c, rc, rd, a, b));
        assert(row_tail(rc) == e);
        let (lb, k) = choose|lb: Seq<char>, k: int|
            0 <= k < rents(rc, lb).len() && k < rents(rd, lb).len() && {
                ||| a == #[trigger] rents(rc, lb)[k].1 && b == rents(rd, lb)[k].1
                ||| a == rents(rc, lb)[k].2 && b == rents(rd, lb)[k].2
            };
        if c == t1 || c == t2 {
            assert(d == t1 || d == t2);
            if lb == "a"@ {
                assert(rents(r1, lb) =~= seq![(false, tv, u)]);
                assert(rents(r2, lb) =~= seq![(false, ma, u)]);
            } else if lb == "b"@ {
                assert(rents(r1, lb) =~= seq![(false, tv, u)]);
                assert(rents(r2, lb) =~= seq![(false, mb, u)]);
            } else {
                assert(rents(r1, lb) =~= Seq::<(bool, Typ, Typ)>::empty());
            }
        } else {
            assert(c == ma || c == mb);
            assert(d == ma || d == mb);
            if lb == l {
                assert(rents(mr, lb) =~= seq![(false, ty, u)]);
                assert(rents(mq, lb) =~= seq![(false, bl, u)]);
            } else {
                assert(rents(mr, lb) =~= Seq::<(bool, Typ, Typ)>::empty());
                assert(rents(mq, lb) =~= Seq::<(bool, Typ, Typ)>::empty());
            }
        }
    }
}

/// The inputs of #1021's first counterexample, `{a: v, b: v}` against
/// `{a: {l^r: y}, b: {l^q: Bool}}`, meet `meets_agree` at the re-choice that reads `y` as `Bool`.
proof fn example_meets_agree_dead_field_var(s: &Store, sg: Subst, v: u32, r: u32, q: u32, y: u32)
    requires
        v != r && v != q && v != y && r != q && r != y && q != y,
        (sg.ty)(v) == Typ::Record(Rw::Empty),
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
    ensures
        meets_agree(
            s,
            sg,
            cx_rec(Typ::Var(v), Typ::Var(v)),
            cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool)),
        ),
{
    let p = cx_bound_pairs(v, r, q, y);
    let (tv, ty, u, bl, e) = (Typ::Var(v), Typ::Var(y), Typ::Unit, Typ::Bool, Rw::Empty);
    let (ma, mb) = (cx_maybe(Typ::Var(r), ty), cx_maybe(Typ::Var(q), bl));
    let (t1, t2) = (cx_rec(tv, tv), cx_rec(ma, mb));
    let sy = cx_with(sg, y, bl);
    example_rechoice_dead_field_var(sg, v, r, q, y);
    assert forall|x: Typ, z: Typ| #[trigger] meets_from(s, p, x, z) implies p(x, z) by {
        lemma_cx_bound_closed(s, v, r, q, y, x, z);
    }
    let mm = Rw::Maybe("l"@, Box::new(bl), Box::new(bl), Box::new(u), Box::new(e));
    let (te, tm) = (Typ::Record(e), Typ::Record(mm));
    reveal_with_fuel(apply, 3);
    reveal_with_fuel(apply_rw, 3);
    assert(sub_ty(sy, v) == te && sub_ty(sy, r) == bl && sub_ty(sy, q) == bl && sub_ty(sy, y)
        == bl);
    assert(apply(sy, tv) == te);
    assert(apply(sy, ma) == tm);
    assert(apply(sy, mb) == tm);
    let rb1 = Rw::Ext("b"@, Box::new(te), Box::new(u), Box::new(e));
    let rb2 = Rw::Ext("b"@, Box::new(tm), Box::new(u), Box::new(e));
    let r1 = Rw::Ext("a"@, Box::new(te), Box::new(u), Box::new(rb1));
    let r2 = Rw::Ext("a"@, Box::new(tm), Box::new(u), Box::new(rb2));
    assert(apply(sy, t1) == Typ::Record(r1));
    assert(apply_rw(sy, Rw::Ext("b"@, Box::new(mb), Box::new(u), Box::new(e))) == rb2);
    assert(apply(sy, t2) == Typ::Record(r2));
    reveal_with_fuel(rents, 3);
    reveal_with_fuel(ag_l, 3);
    reveal_with_fuel(ag_l_eq, 2);
    reveal_with_fuel(ag_n, 2);
    lemma_kall_refl(bl);
    lemma_kall_refl(u);
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(e, m), rents(mm, m)) by {
        assert(rents(e, m) =~= Seq::<(bool, Typ, Typ)>::empty());
    }
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(mm, m), rents(e, m)) by {
        assert(rents(e, m) =~= Seq::<(bool, Typ, Typ)>::empty());
    }
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(mm, m), rents(mm, m)) by {
        if m == "l"@ {
            assert(rents(mm, m) =~= seq![(true, bl, u)]);
        } else {
            assert(rents(mm, m) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(0, e, mm);
    lemma_ag_record(0, mm, e);
    lemma_ag_record(0, mm, mm);
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(1)(rents(r1, m), rents(r2, m)) by {
        if m == "a"@ || m == "b"@ {
            assert(rents(r1, m) =~= seq![(false, te, u)]);
            assert(rents(r2, m) =~= seq![(false, tm, u)]);
        } else {
            assert(rents(r1, m) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(1)(rents(r2, m), rents(r1, m)) by {
        if m == "a"@ || m == "b"@ {
            assert(rents(r1, m) =~= seq![(false, te, u)]);
            assert(rents(r2, m) =~= seq![(false, tm, u)]);
        } else {
            assert(rents(r1, m) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(1, r1, r2);
    lemma_ag_record(1, r2, r1);
    assert forall|n: nat, a: Typ, b: Typ| #[trigger] meets(s, n, t1, t2, a, b) implies rows_agree(
        sy,
        a,
        b,
    ) by {
        lemma_meets_in(s, n, t1, t2, a, b, p);
        if a == t1 && b == t2 {
            assert(ag_n(2, apply(sy, a), apply(sy, b)));
        } else if a == t2 && b == t1 {
            assert(ag_n(2, apply(sy, a), apply(sy, b)));
        } else {
            assert(ag_n(1, apply(sy, a), apply(sy, b)));
        }
    }
    assert(re_at(sg, sy, t1, t2) && meets_ag(s, sy, t1, t2));
}

/// The inputs of `example_meets_agree_dead_field_var` on a store `s0` that binds an old variable
/// `x` to `y`, with `sg` reading `x` as `Int`. The unifier binds `y` to `Bool`, and the final
/// store `s` reads `x` as `y`, so `agree` and `respects(_, s)` both fix the re-choice's image of
/// `x`. The re-choice `sx` that reads `y` as `Bool` reads `x` as `Bool` too (`re_bound`), and meets
/// the binding clauses of `respects(_, s)` at `x` and `y`.
#[verifier::spinoff_prover]
pub(in crate::plain) proof fn example_rechoice_reaches_bound_copy(
    sg: Subst,
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    v: u32,
    r: u32,
    q: u32,
    y: u32,
    x: u32,
)
    requires
        v != r && v != q && v != y && r != q && r != y && q != y,
        x != v && x != r && x != q && x != y,
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
        (sg.ty)(x) == Typ::Int,
        full(s0, a) == cx_rec(Typ::Var(v), Typ::Var(v)),
        full(s0, b) == cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool)),
        bound(s0, x) is Some,
        full(s0, Typ::Var(x)) == Typ::Var(y),
        bound(s, x) == Some(Typ::Var(y)),
        bound(s, y) == Some(Typ::Bool),
    ensures
        ({
            let sx = cx_with(cx_with(sg, y, Typ::Bool), x, Typ::Bool);
            &&& re_choice(s0, sg, sx, a, b)
            &&& kall(sub_ty(sx, x), apply(sx, bound(s, x)->Some_0))
            &&& kall(sub_ty(sx, y), apply(sx, bound(s, y)->Some_0))
        }),
{
    let (tv, ty, bl) = (Typ::Var(v), Typ::Var(y), Typ::Bool);
    let (ma, mb) = (cx_maybe(Typ::Var(r), ty), cx_maybe(Typ::Var(q), bl));
    let (t1, t2) = (cx_rec(tv, tv), cx_rec(ma, mb));
    let sy = cx_with(sg, y, bl);
    let sx = cx_with(sy, x, bl);
    reveal_with_fuel(occ_t, 3);
    reveal_with_fuel(occ_rw, 3);
    reveal_with_fuel(occ_args, 2);
    reveal_with_fuel(dead_t, 3);
    reveal_with_fuel(dead_rw, 3);
    assert(occ_t(y, ma));
    assert(occ_t(y, t2));
    assert(dead_only(sg, y, ma));
    assert(dead_only(sg, y, mb));
    assert(dead_only(sg, y, t2));
    assert(dead_only(sg, y, t1));
    assert(re_free(sg, y, t1, t2));
    assert(dead_only(sg, x, ma));
    assert(dead_only(sg, x, mb));
    assert(dead_only(sg, x, t2));
    assert(dead_only(sg, x, t1));
    assert(occ_t(y, full(s0, Typ::Var(x))));
    assert(apply(sx, full(s0, Typ::Var(x))) == bl);
    assert(re_bound(s0, sg, sx, t1, t2, x));
    assert forall|p: u32| #![trigger same_at(sg, sx, p)]
        same_at(sg, sx, p) || re_free(sg, p, t1, t2) || re_bound(s0, sg, sx, t1, t2, p) by {
        if p != y && p != x {
            assert(sub_ty(sx, p) == sub_ty(sg, p));
        }
    }
    assert(re_at_s(s0, sg, sx, t1, t2));
    assert forall|p: u32| #![trigger same_at(sg, sx, p)] same_at(sg, sx, p) || dead_only(sg, p, t1) by {
        if p != y && p != x {
            assert(sub_ty(sx, p) == sub_ty(sg, p));
        }
    }
    assert forall|p: u32| #![trigger same_at(sg, sx, p)] same_at(sg, sx, p) || dead_only(sg, p, t2) by {
        if p != y && p != x {
            assert(sub_ty(sx, p) == sub_ty(sg, p));
        }
    }
    reveal_with_fuel(ps_a, 3);
    reveal_with_fuel(psr_a, 3);
    reveal_with_fuel(flags_leaf, 3);
    reveal_with_fuel(flags_leaf_rw, 3);
    let (e, u) = (Rw::Empty, Typ::Unit);
    let ra = Rw::Maybe("l"@, Box::new(Typ::Var(r)), Box::new(ty), Box::new(u), Box::new(e));
    let rb = Rw::Maybe("l"@, Box::new(Typ::Var(q)), Box::new(bl), Box::new(u), Box::new(e));
    let r1b = Rw::Ext("b"@, Box::new(tv), Box::new(u), Box::new(e));
    let r2b = Rw::Ext("b"@, Box::new(mb), Box::new(u), Box::new(e));
    assert(ma == Typ::Record(ra) && mb == Typ::Record(rb));
    assert(t1 == Typ::Record(Rw::Ext("a"@, Box::new(tv), Box::new(u), Box::new(r1b))));
    assert(t2 == Typ::Record(Rw::Ext("a"@, Box::new(ma), Box::new(u), Box::new(r2b))));
    assert(apply(sg, Typ::Var(r)) == bl && apply(sg, Typ::Var(q)) == bl);
    assert(psr_a(sg, ra) && psr_a(sg, rb));
    assert(ps_a(sg, ma) && ps_a(sg, mb));
    assert(psr_a(sg, r2b) && psr_a(sg, r1b));
    assert(ps_a(sg, t2) && ps_a(sg, t1));
    assert(flags_leaf_rw(ra) && flags_leaf_rw(rb));
    assert(flags_leaf(ma) && flags_leaf(mb));
    assert(flags_leaf_rw(r2b) && flags_leaf_rw(r1b));
    assert(flags_leaf(t2) && flags_leaf(t1));
    lemma_dead_frame(sg, sx, t1);
    lemma_dead_frame(sg, sx, t2);
    lemma_kall_refl(bl);
}

} // verus!
