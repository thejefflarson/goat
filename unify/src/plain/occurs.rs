//! Occurs check: whether a variable shows in a type as the plain fragment reads it, with the
//! proof that a miss means no reading of the type ends in the variable.

use super::*;
use vstd::prelude::*;

verus! {

pub(super) proof fn lemma_occ_free_var(s: &Store, g: Tgt, v: u32)
    requires
        bound(s, v) is None,
        leaf_free(Typ::Var(v), g),
    ensures
        occ_free(s, g, Typ::Var(v)),
{
    lemma_res_of_stuck(s, Typ::Var(v));
    reveal_with_fuel(reads, 2);
}

pub(super) proof fn lemma_occ_free_bound(s: &Store, g: Tgt, v: u32, u: Typ)
    requires
        bound(s, v) == Some(u),
        occ_free(s, g, u),
    ensures
        occ_free(s, g, Typ::Var(v)),
{
    lemma_res_step(s, v, u);
    assert forall|w: Typ, n: nat| #[trigger] reads(s, Typ::Var(v), w, n) implies leaf_free(w, g) by {
        lemma_reads_of_res_eq(s, u, Typ::Var(v), w, n);
    }
}

pub(super) proof fn lemma_occ_free_func(s: &Store, g: Tgt, xs: Seq<Typ>, r: Typ)
    requires
        forall|i: int| 0 <= i < xs.len() ==> occ_free(s, g, #[trigger] xs[i]),
        occ_free(s, g, r),
    ensures
        occ_free(s, g, Typ::Func(xs, Box::new(r))),
{
    let f = Typ::Func(xs, Box::new(r));
    lemma_res_of_stuck(s, f);
    assert forall|w: Typ, n: nat| #[trigger] reads(s, f, w, n) implies leaf_free(w, g) by {
        reveal_with_fuel(reads, 2);
        if let Typ::Func(us, ur) = w {
            assert forall|i: int| 0 <= i < us.len() implies leaf_free(#[trigger] us[i], g) by {
                lemma_reads_args_at_len(s, xs, us, (n - 1) as nat);
                lemma_reads_args_at(s, xs, us, (n - 1) as nat, i);
                assert(reads(s, xs[i], us[i], (n - 1) as nat));
            }
            assert(reads(s, r, *ur, (n - 1) as nat));
            assert(leaf_free(*ur, g));
            reveal_with_fuel(leaf_free, 2);
        }
    }
}

pub(super) proof fn lemma_occ_free_vnt(s: &Store, g: Tgt, r: Rw)
    requires
        occ_free_rw(s, g, r),
    ensures
        occ_free(s, g, Typ::Variant(r)),
{
    let vnt = Typ::Variant(r);
    lemma_res_of_stuck(s, vnt);
    assert forall|w: Typ, n: nat| #[trigger] reads(s, vnt, w, n) implies leaf_free(w, g) by {
        reveal_with_fuel(reads, 2);
        if let Typ::Variant(ur) = w {
            assert(reads_rw(s, r, ur, (n - 1) as nat));
        }
    }
}

pub(super) proof fn lemma_occ_free_rcd(s: &Store, g: Tgt, r: Rw)
    requires
        occ_free_rw(s, g, r),
    ensures
        occ_free(s, g, Typ::Record(r)),
{
    let rec = Typ::Record(r);
    lemma_res_of_stuck(s, rec);
    assert forall|w: Typ, n: nat| #[trigger] reads(s, rec, w, n) implies leaf_free(w, g) by {
        reveal_with_fuel(reads, 2);
        if let Typ::Record(ur) = w {
            assert(reads_rw(s, r, ur, (n - 1) as nat));
        }
    }
}

pub(super) proof fn lemma_occ_free_rw_empty(s: &Store, g: Tgt)
    ensures
        occ_free_rw(s, g, Rw::Empty),
{
    lemma_rres_of_stuck(s, Rw::Empty);
    reveal_with_fuel(reads_rw, 2);
}

pub(super) proof fn lemma_occ_free_rw_var(s: &Store, g: Tgt, v: u32)
    requires
        rbound(s, v) is None,
        leaf_free_rw(Rw::Var(v), g),
    ensures
        occ_free_rw(s, g, Rw::Var(v)),
{
    lemma_rres_of_stuck(s, Rw::Var(v));
    reveal_with_fuel(reads_rw, 2);
}

pub(super) proof fn lemma_occ_free_rw_bound(s: &Store, g: Tgt, v: u32, u: Rw)
    requires
        rbound(s, v) == Some(u),
        occ_free_rw(s, g, u),
    ensures
        occ_free_rw(s, g, Rw::Var(v)),
{
    lemma_rres_step(s, v, u);
    assert forall|w: Rw, n: nat| #[trigger] reads_rw(s, Rw::Var(v), w, n) implies leaf_free_rw(w, g) by {
        lemma_reads_rw_of_res_eq(s, u, Rw::Var(v), w, n);
    }
}

pub(super) proof fn lemma_occ_free_rw_ext(s: &Store, g: Tgt, l: Seq<char>, t: Typ, f: Typ, rest: Rw)
    requires
        occ_free(s, g, t),
        occ_free(s, g, f),
        occ_free_rw(s, g, rest),
    ensures
        occ_free_rw(s, g, Rw::Ext(l, Box::new(t), Box::new(f), Box::new(rest))),
{
    let r = Rw::Ext(l, Box::new(t), Box::new(f), Box::new(rest));
    lemma_rres_of_stuck(s, r);
    assert forall|u: Rw, n: nat| #[trigger] reads_rw(s, r, u, n) implies leaf_free_rw(u, g) by {
        reveal_with_fuel(reads_rw, 2);
        if let Rw::Ext(l2, tu, fu, ru) = u {
            assert(reads(s, t, *tu, (n - 1) as nat));
            assert(reads(s, f, *fu, (n - 1) as nat));
            assert(reads_rw(s, rest, *ru, (n - 1) as nat));
        }
    }
}

pub(super) proof fn lemma_occ_free_rw_maybe(
    s: &Store,
    g: Tgt,
    l: Seq<char>,
    p: Typ,
    t: Typ,
    f: Typ,
    rest: Rw,
)
    requires
        occ_free(s, g, p),
        occ_free(s, g, t),
        occ_free(s, g, f),
        occ_free_rw(s, g, rest),
    ensures
        occ_free_rw(
            s,
            g,
            Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(f), Box::new(rest)),
        ),
{
    let r = Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(f), Box::new(rest));
    lemma_rres_of_stuck(s, r);
    assert forall|u: Rw, n: nat| #[trigger] reads_rw(s, r, u, n) implies leaf_free_rw(u, g) by {
        reveal_with_fuel(reads_rw, 2);
        if let Rw::Maybe(l2, pu, tu, fu, ru) = u {
            assert(reads(s, p, *pu, (n - 1) as nat));
            assert(reads(s, t, *tu, (n - 1) as nat));
            assert(reads(s, f, *fu, (n - 1) as nat));
            assert(reads_rw(s, rest, *ru, (n - 1) as nat));
        }
    }
}

/// Whether the type variable `x`, or the row variable `x` when `row_t`, shows in the type `t`,
/// as the plain fragment reads it: followed through both substitutions, through functions and
/// records. The answer is `true` too when `t` leaves the fragment or is bigger than the
/// budgets, so a `false` answer is the proof that no reading of `t` ends in `x`.
pub(super) fn occurs_plain(s: &Store, x: TypeVar, row_t: bool, t: &Ty, depth: u32, work: &mut u32) -> (hit: bool)
    requires
        s.wf(),
        s.now(),
    ensures
        !hit ==> occ_free(s, tgt(x, row_t), typ_of(*t)),
    decreases depth, 1nat,
{
    if depth == 0 || *work == 0 {
        return true;
    }
    *work -= 1;
    match t {
        Ty::Var(v) => {
            if !row_t && *v == x {
                return true;
            }
            match s.bound_ty(v) {
                None => {
                    proof {
                        lemma_occ_free_var(s, tgt(x, row_t), *v);
                    }
                    false
                },
                Some(rc) => {
                    let inner: &Ty = rc;
                    let hit = occurs_plain(s, x, row_t, inner, depth - 1, work);
                    proof {
                        if !hit {
                            lemma_occ_free_bound(s, tgt(x, row_t), *v, typ_of(*inner));
                        }
                    }
                    hit
                },
            }
        },
        Ty::Func(args, r) => {
            let mut i: usize = 0;
            while i < args.len()
                invariant
                    s.wf(),
                    s.now(),
                    depth > 0,
                    i <= args.len(),
                    forall|j: int| 0 <= j < i ==> occ_free(s, tgt(x, row_t), typ_of(args@[j])),
                decreases args.len() - i,
            {
                if occurs_plain(s, x, row_t, &args[i], depth - 1, work) {
                    return true;
                }
                i += 1;
            }
            let ret: &Ty = r;
            let hit = occurs_plain(s, x, row_t, ret, depth - 1, work);
            proof {
                if !hit {
                    lemma_args_of(*t, args@.len());
                    assert forall|j: int|
                        0 <= j < args@.len() implies occ_free(
                        s,
                        tgt(x, row_t),
                        #[trigger] args_of(*t, args@.len())[j],
                    ) by {
                        assert(args_of(*t, args@.len())[j] == typ_of(args@[j]));
                    }
                    lemma_occ_free_func(
                        s,
                        tgt(x, row_t),
                        args_of(*t, args@.len()),
                        typ_of(*ret),
                    );
                }
            }
            hit
        },
        Ty::Record(row) => {
            let hit = occurs_row_plain(s, x, row_t, row, depth, work);
            proof {
                if !hit {
                    assert(typ_of(*t) == Typ::Record(rw_of(*row)));
                    lemma_occ_free_rcd(s, tgt(x, row_t), rw_of(*row));
                }
            }
            hit
        },
        Ty::Variant(row) => {
            let hit = occurs_row_plain(s, x, row_t, row, depth, work);
            proof {
                if !hit {
                    assert(typ_of(*t) == Typ::Variant(rw_of(*row)));
                    lemma_occ_free_vnt(s, tgt(x, row_t), rw_of(*row));
                }
            }
            hit
        },
        Ty::Rec(_, body) => {
            let hit = occurs_plain(s, x, row_t, body, depth - 1, work);
            proof {
                lemma_occ_free_const(s, tgt(x, row_t), typ_of(*t));
            }
            hit
        },
        _ => {
            proof {
                lemma_occ_free_const(s, tgt(x, row_t), typ_of(*t));
            }
            false
        },
    }
}

/// The same for a row: its fields and its tail, which is followed through the row
/// substitution. An entry of uncertain presence is walked like an extension, its presence variable
/// included.
pub(super) fn occurs_row_plain(
    s: &Store,
    x: TypeVar,
    row_t: bool,
    row: &Row,
    depth: u32,
    work: &mut u32,
) -> (hit: bool)
    requires
        s.wf(),
        s.now(),
        depth > 0,
    ensures
        !hit ==> occ_free_rw(s, tgt(x, row_t), rw_of(*row)),
    decreases depth, 0nat,
{
    let mut cur: &Row = row;
    loop
        invariant
            s.wf(),
            s.now(),
            depth > 0,
            occ_free_rw(s, tgt(x, row_t), rw_of(*cur)) ==> occ_free_rw(
                s,
                tgt(x, row_t),
                rw_of(*row),
            ),
        decreases rw_of(*cur),
    {
        match cur {
            Row::Empty => {
                proof {
                    lemma_occ_free_rw_empty(s, tgt(x, row_t));
                }
                return false;
            },
            Row::Var(v) => {
                if row_t && *v == x {
                    return true;
                }
                match s.bound_row(v) {
                    None => {
                        proof {
                            lemma_occ_free_rw_var(s, tgt(x, row_t), *v);
                        }
                        return false;
                    },
                    Some(rc) => {
                        if depth == 1 || *work == 0 {
                            return true;
                        }
                        *work -= 1;
                        let inner: &Row = rc;
                        let hit = occurs_row_plain(s, x, row_t, inner, depth - 1, work);
                        proof {
                            if !hit {
                                lemma_occ_free_rw_bound(s, tgt(x, row_t), *v, rw_of(*inner));
                            }
                        }
                        return hit;
                    },
                }
            },
            Row::Extend { label: _label, field, method, rest, .. } => {
                if *work == 0 {
                    return true;
                }
                *work -= 1;
                let f: &Ty = field;
                if occurs_plain(s, x, row_t, f, depth - 1, work) {
                    return true;
                }
                let fl: &Ty = method;
                if occurs_plain(s, x, row_t, fl, depth - 1, work) {
                    return true;
                }
                let next: &Row = rest;
                proof {
                    assert(rw_of(*cur) == Rw::Ext(
                        _label@,
                        Box::new(typ_of(**field)),
                        Box::new(typ_of(**method)),
                        Box::new(rw_of(*next)),
                    ));
                    reveal_with_fuel(leaf_free_rw, 2);
                    assert(leaf_free_rw(rw_of(*cur), tgt(x, row_t)) ==> leaf_free_rw(
                        rw_of(*next),
                        tgt(x, row_t),
                    ));
                    if occ_free_rw(s, tgt(x, row_t), rw_of(*next)) {
                        lemma_occ_free_rw_ext(
                            s,
                            tgt(x, row_t),
                            _label@,
                            typ_of(*f),
                            typ_of(*fl),
                            rw_of(*next),
                        );
                    }
                }
                cur = next;
            },
            Row::Maybe { label: _label, pres, field, method, rest } => {
                if *work == 0 {
                    return true;
                }
                *work -= 1;
                let pt = Ty::Var(*pres);
                if occurs_plain(s, x, row_t, &pt, depth - 1, work) {
                    return true;
                }
                let f: &Ty = field;
                if occurs_plain(s, x, row_t, f, depth - 1, work) {
                    return true;
                }
                let fl: &Ty = method;
                if occurs_plain(s, x, row_t, fl, depth - 1, work) {
                    return true;
                }
                let next: &Row = rest;
                proof {
                    assert(rw_of(*cur) == Rw::Maybe(
                        _label@,
                        Box::new(typ_of(pt)),
                        Box::new(typ_of(**field)),
                        Box::new(typ_of(**method)),
                        Box::new(rw_of(*next)),
                    ));
                    reveal_with_fuel(leaf_free_rw, 2);
                    assert(leaf_free_rw(rw_of(*cur), tgt(x, row_t)) ==> leaf_free_rw(
                        rw_of(*next),
                        tgt(x, row_t),
                    ));
                    if occ_free_rw(s, tgt(x, row_t), rw_of(*next)) {
                        lemma_occ_free_rw_maybe(
                            s,
                            tgt(x, row_t),
                            _label@,
                            typ_of(pt),
                            typ_of(*f),
                            typ_of(*fl),
                            rw_of(*next),
                        );
                    }
                }
                cur = next;
            },
        }
    }
}

/// The variable an occurs check looks for: a type variable or a row variable. `None` is no
/// variable, for stores that agree on every binding.
#[cfg(verus_keep_ghost)]
pub enum Tgt {
    Ty(u32),
    Row(u32),
    None,
}

/// The target of an occurs check for the variable `x`: a row variable when `row_t`.
pub open spec fn tgt(x: u32, row_t: bool) -> Tgt {
    if row_t {
        Tgt::Row(x)
    } else {
        Tgt::Ty(x)
    }
}

/// The target does not show in `u` as a variable, through functions and records.
pub open spec fn leaf_free(u: Typ, g: Tgt) -> bool
    decreases u,
{
    match u {
        Typ::Var(y) => g != Tgt::Ty(y),
        Typ::Func(us, r) => (forall|i: int|
            0 <= i < us.len() ==> leaf_free(#[trigger] us[i], g)) && leaf_free(*r, g),
        Typ::Record(r) | Typ::Variant(r) => leaf_free_rw(r, g),
        _ => true,
    }
}

pub open spec fn leaf_free_rw(r: Rw, g: Tgt) -> bool
    decreases r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(y) => g != Tgt::Row(y),
        Rw::Ext(_, t, m, rest) => leaf_free(*t, g) && leaf_free(*m, g) && leaf_free_rw(*rest, g),
        Rw::Maybe(_, p, t, m, rest) => {
            leaf_free(*p, g) && leaf_free(*t, g) && leaf_free(*m, g) && leaf_free_rw(*rest, g)
        },
    }
}

/// The target is not a variable that any finite reading of `t` ends in.
pub open spec fn occ_free(s: &Store, g: Tgt, t: Typ) -> bool {
    forall|u: Typ, n: nat| #[trigger] reads(s, t, u, n) ==> leaf_free(u, g)
}

/// The same for a row.
pub open spec fn occ_free_rw(s: &Store, g: Tgt, r: Rw) -> bool {
    forall|u: Rw, n: nat| #[trigger] reads_rw(s, r, u, n) ==> leaf_free_rw(u, g)
}

/// Nodes an occurs check walks before it gives up, and how deep it recurses. A type that
/// passes the unfolding budget has at most `MAX_UNFOLDED_TERMS` terms and nests at most
/// `MAX_UNFOLDED_DEPTH` deep, so the check never gives up on one that the budget lets through.
pub const OCCURS_WORK: u32 = 32_769;
pub const OCCURS_DEPTH: u32 = 1_537;

pub(super) proof fn lemma_occ_free_const(s: &Store, g: Tgt, t: Typ)
    requires
        t is Int || t is Float || t is Str || t is Bool || t is Unit || t is Foreign || t is Rec,
    ensures
        occ_free(s, g, t),
{
    lemma_res_of_stuck(s, t);
    reveal_with_fuel(reads, 2);
}

/// `p` stands in `t` as a type or a row variable, a flag included, where `apply` reads `t`
/// (`occT` of `proofs/Completeness/UnifierSpec.v`). A function's arguments are read by a recursion on the index, as
/// `pres_args` reads them.
pub open spec fn occ_t(p: u32, t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Var(v) => v == p,
        Typ::Func(_, r) => occ_args(p, t, 0) || occ_t(p, *r),
        Typ::Record(r) => occ_rw(p, r),
        Typ::Variant(r) => occ_rw(p, r),
        _ => false,
    }
}

pub open spec fn occ_args(p: u32, t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            occ_t(p, xs[i as int]) || occ_args(p, t, i + 1)
        } else {
            false
        },
        _ => false,
    }
}

pub open spec fn occ_rw(p: u32, r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => occ_t(p, *t) || occ_t(p, *m) || occ_rw(p, *rest),
        Rw::Maybe(_, q, t, m, rest) => occ_t(p, *q) || occ_t(p, *t) || occ_t(p, *m) || occ_rw(
            p,
            *rest,
        ),
        Rw::Var(w) => w == p,
        Rw::Empty => false,
    }
}

} // verus!
