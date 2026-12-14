//! Unification of the plain fragment (type variables, constructors, functions) over the checker's
//! store, with its soundness proof. A node outside the fragment, or any constraint on a variable,
//! is handed to the rest of the unifier through [`Outside::escape`].
//!
//! `eqv` below says when two types read as the same type under the store's substitution; see
//! `proofs/verus/README.md` for how it restates `teq` of `goat.ott`.

use crate::kinds::is_list_tag;
use crate::store::Store;
use crate::ty::{Origin, Row, Ty, TypeVar};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

use crate::kinds::{Kinds, Leaf};
#[cfg(verus_keep_ghost)]
use crate::kinds::{finer, leaf_sat, lemma_finer_trans, lemma_leaf_sat_finer, Sort};
#[cfg(verus_keep_ghost)]
use crate::store::{args_of, lemma_rw_below_mono, lemma_typ_below_mono, rw_below, rw_of, typ_below, typ_of};

#[cfg(verus_keep_ghost)]
use crate::store::{Rw, Typ};
#[cfg(verus_keep_ghost)]
use crate::req::{
    kall, kr_all, kt, kt_eq, lemma_kall_clash, lemma_kall_func, lemma_kall_refl, lemma_kall_rows,
    lemma_kall_sym, lemma_kall_trans, lemma_kr_all_abs, lemma_kr_all_cons, lemma_kr_all_end, lemma_kr_all_find,
    lemma_kr_all_pre,
    lemma_kr_all_refl, lemma_kr_all_sym, lemma_kr_all_trans, lemma_kt_args_at, lemma_rperm_end,
    lemma_rperm_find, lemma_rfind_cols, rcols, rlacks_t, rfind_t, rperm, rtail, cols_rel, lemma_kall_via,
    lemma_kr_all_via, lemma_kt_refl, lemma_kt_sym, lemma_kt_args_all, lemma_rperm_refl, lemma_rperm_sym,
    erel, lemma_cols_at,
};

/// What the store binds `v` to now.
pub open spec fn bound(s: &Store, v: u32) -> Option<Typ> {
    s.typ_at(v, u32::MAX)
}

/// `t` followed through `k` bindings, stopping early at a type that is not a bound variable.
pub open spec fn res_k(s: &Store, t: Typ, k: nat) -> Typ
    decreases k,
{
    if k == 0 {
        t
    } else {
        match t {
            Typ::Var(v) => match bound(s, v) {
                Some(u) => res_k(s, u, (k - 1) as nat),
                None => t,
            },
            _ => t,
        }
    }
}

/// Not a bound variable: a constructor, or a variable the store leaves alone.
pub open spec fn is_stuck(s: &Store, t: Typ) -> bool {
    match t {
        Typ::Var(v) => bound(s, v) is None,
        _ => true,
    }
}

pub open spec fn settles(s: &Store, t: Typ, k: nat) -> bool {
    is_stuck(s, res_k(s, t, k))
}

/// Where the chain of bindings from `t` ends, or `None` for a chain that never ends.
pub open spec fn res(s: &Store, t: Typ) -> Option<Typ> {
    if exists|k: nat| settles(s, t, k) {
        Some(res_k(s, t, choose|k: nat| settles(s, t, k)))
    } else {
        None
    }
}

/// What the store binds the row variable `v` to now.
pub open spec fn rbound(s: &Store, v: u32) -> Option<Rw> {
    s.row_at(v, u32::MAX)
}

/// `r` followed through `k` bindings of row variables.
pub open spec fn rres_k(s: &Store, r: Rw, k: nat) -> Rw
    decreases k,
{
    if k == 0 {
        r
    } else {
        match r {
            Rw::Var(v) => match rbound(s, v) {
                Some(u) => rres_k(s, u, (k - 1) as nat),
                None => r,
            },
            _ => r,
        }
    }
}

/// Not a bound row variable: an extension, the empty row, or a row variable the store leaves
/// alone.
pub open spec fn is_rstuck(s: &Store, r: Rw) -> bool {
    match r {
        Rw::Var(v) => rbound(s, v) is None,
        _ => true,
    }
}

pub open spec fn rsettles(s: &Store, r: Rw, k: nat) -> bool {
    is_rstuck(s, rres_k(s, r, k))
}

/// Where the chain of row bindings from `r` ends, or `None` for a chain that never ends.
pub open spec fn rres(s: &Store, r: Rw) -> Option<Rw> {
    if exists|k: nat| rsettles(s, r, k) {
        Some(rres_k(s, r, choose|k: nat| rsettles(s, r, k)))
    } else {
        None
    }
}

/// `new` keeps every binding of `old`, of type variables and of row variables.
pub open spec fn extends(old: &Store, new: &Store) -> bool {
    &&& forall|v: u32| #![trigger bound(new, v)]
        bound(old, v) is Some ==> bound(new, v) == bound(old, v)
    &&& forall|v: u32| #![trigger rbound(new, v)]
        rbound(old, v) is Some ==> rbound(new, v) == rbound(old, v)
}

/// `t[v := w]`, as `Ty::substitute` does it: a binder for `v` shadows it, and a binder is not
/// renamed. The row variable of a record is not a type variable, so it is left alone.
pub open spec fn subst_ty(t: Typ, v: u32, w: Typ) -> Typ
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(x) => if x == v {
            w
        } else {
            t
        },
        Typ::Func(xs, r) => Typ::Func(subst_args(t, v, w, xs.len()), Box::new(subst_ty(*r, v, w))),
        Typ::Record(r) => Typ::Record(subst_rw(r, v, w)),
        Typ::Variant(r) => Typ::Variant(subst_rw(r, v, w)),
        Typ::Rec(b, body) => if b == v {
            t
        } else {
            Typ::Rec(b, Box::new(subst_ty(*body, v, w)))
        },
        _ => t,
    }
}

/// The first `n` arguments of the function type `t`, with `v := w` applied to each.
pub open spec fn subst_args(t: Typ, v: u32, w: Typ, n: nat) -> Seq<Typ>
    decreases t, 0nat, n,
{
    match t {
        Typ::Func(xs, _) => if n == 0 || n > xs.len() {
            Seq::empty()
        } else {
            subst_args(t, v, w, (n - 1) as nat).push(subst_ty(xs[(n - 1) as int], v, w))
        },
        _ => Seq::empty(),
    }
}

pub open spec fn subst_rw(r: Rw, v: u32, w: Typ) -> Rw
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(l, t, m, rest) => Rw::Ext(
            l,
            Box::new(subst_ty(*t, v, w)),
            Box::new(subst_ty(*m, v, w)),
            Box::new(subst_rw(*rest, v, w)),
        ),
        Rw::Maybe(l, p, t, m, rest) => Rw::Maybe(
            l,
            p,
            Box::new(subst_ty(*t, v, w)),
            Box::new(subst_ty(*m, v, w)),
            Box::new(subst_rw(*rest, v, w)),
        ),
        _ => r,
    }
}

/// One unfolding of a recursive type: `μv. B` becomes `B[v := μv. B]` (`Ty::unfold`).
pub open spec fn unf(t: Typ) -> Typ {
    match t {
        Typ::Rec(v, b) => subst_ty(*b, v, t),
        _ => t,
    }
}

/// The recursive binders stacked at the head of `t`.
pub open spec fn stacked(t: Typ) -> nat
    decreases t,
{
    match t {
        Typ::Rec(_, b) => 1 + stacked(*b),
        _ => 0,
    }
}

/// `t` unfolded `k` times, or until its head is not a recursive type.
pub open spec fn unf_k(t: Typ, k: nat) -> Typ
    decreases k,
{
    if k == 0 {
        t
    } else {
        match t {
            Typ::Rec(..) => unf_k(unf(t), (k - 1) as nat),
            _ => t,
        }
    }
}

/// `t` unfolded until its head is a constructor: one unfolding per binder stacked at the head,
/// and one more for a type whose body is a constructor (`Ty::unfold_head`). A vacuous
/// `μv. v` stays folded.
pub open spec fn open_head(t: Typ) -> Typ {
    unf_k(t, stacked(t) + 1)
}

/// `a` and `b` read as the same type, to `n` levels of constructors. Variables read as what
/// their chain of bindings ends at (a chain that never ends reads as anything); an unbound
/// variable equals only itself; two functions are equal when their arguments and results are
/// (`teq_arrow`); two records are equal when their rows are, entry by entry in order
/// (`eqv_rw`); a recursive type that meets a constructor or another recursive type is equal
/// when the two, unfolded to their constructors, are equal one level down (`unroll_eq`); any
/// other pair is equal when it is the same type.
pub open spec fn eqv(s: &Store, a: Typ, b: Typ, n: nat) -> bool
    decreases n, 1nat,
{
    if n == 0 {
        true
    } else {
        match (res(s, a), res(s, b)) {
            (Some(x), Some(y)) if !(x is Var) && !(y is Var) && (x is Rec || y is Rec) => {
                eqv(s, open_head(x), open_head(y), (n - 1) as nat)
            },
            (Some(Typ::Func(xs, r)), Some(Typ::Func(ys, q))) => {
                eqv_args(s, xs, ys, (n - 1) as nat) && eqv(s, *r, *q, (n - 1) as nat)
            },
            (Some(Typ::Record(ra)), Some(Typ::Record(rb))) => eqv_rw(s, ra, rb, (n - 1) as nat),
            (Some(Typ::Variant(ra)), Some(Typ::Variant(rb))) => eqv_rw(s, ra, rb, (n - 1) as nat),
            (Some(ra), Some(rb)) => ra == rb,
            _ => true,
        }
    }
}

/// The first entry labeled `l` of the row, read through the substitution of row variables
/// within `k` entries: its field, its method flag and the row without it. The entries ahead of
/// it stay, in order.
pub open spec fn rfind_k(s: &Store, r: Rw, l: Seq<char>, k: nat) -> Option<(Typ, Typ, Rw)>
    decreases k,
{
    if k == 0 {
        None
    } else {
        match rres(s, r) {
            Some(Rw::Ext(l2, t, m, rest)) => if l2 == l {
                Some((*t, *m, *rest))
            } else {
                match rfind_k(s, *rest, l, (k - 1) as nat) {
                    Some((ft, fm, fr)) => Some((ft, fm, Rw::Ext(l2, t, m, Box::new(fr)))),
                    None => None,
                }
            },
            _ => None,
        }
    }
}

/// `rfind_k`, passing entries of uncertain presence with other labels: an entry of the label that
/// has uncertain presence is not found.
pub open spec fn rfind_m(s: &Store, r: Rw, l: Seq<char>, k: nat) -> Option<(Typ, Typ, Rw)>
    decreases k,
{
    if k == 0 {
        None
    } else {
        match rres(s, r) {
            Some(Rw::Ext(l2, t, m, rest)) => if l2 == l {
                Some((*t, *m, *rest))
            } else {
                match rfind_m(s, *rest, l, (k - 1) as nat) {
                    Some((ft, fm, fr)) => Some((ft, fm, Rw::Ext(l2, t, m, Box::new(fr)))),
                    None => None,
                }
            },
            Some(Rw::Maybe(l2, p, t, m, rest)) => if l2 == l {
                None
            } else {
                match rfind_m(s, *rest, l, (k - 1) as nat) {
                    Some((ft, fm, fr)) => Some(
                        (ft, fm, Rw::Maybe(l2, p, t, m, Box::new(fr))),
                    ),
                    None => None,
                }
            },
            _ => None,
        }
    }
}

/// The presence `p` reads as present (`Unit`).
pub open spec fn pres_in(s: &Store, p: Typ) -> bool {
    res(s, p) == Some(Typ::Unit)
}

/// A head whose presence reads as present is the extension it stands for.
pub open spec fn kept(s: &Store, h: Rw) -> Rw {
    match h {
        Rw::Maybe(l, p, t, m, rest) => if pres_in(s, *p) {
            Rw::Ext(l, t, m, rest)
        } else {
            h
        },
        _ => h,
    }
}

/// The entry of uncertain presence `h` reads as absent: its presence is `Bool`.
pub open spec fn gone(s: &Store, h: Rw) -> bool {
    match h {
        Rw::Maybe(_, p, _, _, _) => res(s, *p) == Some(Typ::Bool),
        _ => false,
    }
}

/// The row behind the first entry of `h`.
pub open spec fn rest_of(h: Rw) -> Rw {
    match h {
        Rw::Ext(_, _, _, r) => *r,
        Rw::Maybe(_, _, _, _, r) => *r,
        _ => Rw::Empty,
    }
}

/// The two rows, read through the substitution of row variables, are equal up to `req` of
/// `GoatDefs.v` (`req_head` and `req_swap`, with the symmetry and transitivity they close
/// under). An entry of uncertain presence whose presence reads as absent is dropped, and the
/// drop takes a level, as every entry does; the entry on the left goes first. One whose presence
/// reads as present is the extension it stands for; one whose presence reads as neither is an
/// entry of its own, equal to an entry of uncertain presence with the same label when the
/// presences read the same, the fields and flags are equal and the rows behind them are. Two
/// extensions with one label read as the same entry when their fields do and the rows behind
/// them are equal (`req_head`). Two extensions with different labels are equal when the label
/// of one is in the other row, ahead of which only entries with other labels stand, and the
/// field and the rows without that entry are equal: the entries ahead are moved past it by
/// `req_swap`. A row that is not an extension, or meets one that is not, is equal only to
/// itself, so an unbound row variable equals only itself. Each entry takes a level, as each
/// constructor does.
///
/// Charging a level per dropped entry keeps `lemma_eqv_rw_ext` at a fixed depth: the two
/// entries of a pair that was equal while its presence was open are both dropped once the
/// presence reads as absent, which costs two levels where the pair cost one, and the rows behind
/// them were equal one level deeper than they are asked to be.
pub open spec fn eqv_rw(s: &Store, ra: Rw, rb: Rw, n: nat) -> bool
    decreases n, 2nat,
{
    if n == 0 {
        true
    } else {
        match (rres(s, ra), rres(s, rb)) {
            (Some(x), Some(y)) => if gone(s, x) {
                eqv_rw(s, rest_of(x), rb, (n - 1) as nat)
            } else if gone(s, y) {
                eqv_rw(s, ra, rest_of(y), (n - 1) as nat)
            } else {
                match (kept(s, x), kept(s, y)) {
                    (Rw::Ext(l1, t, m1, r1), Rw::Ext(l2, u, m2, r2)) => {
                        if l1 == l2 {
                            eqv(s, *t, *u, (n - 1) as nat) && eqv(s, *m1, *m2, (n - 1) as nat)
                                && eqv_rw(s, *r1, *r2, (n - 1) as nat)
                        } else {
                            eqv_swap(s, l1, *t, *m1, *r1, rb, (n - 1) as nat) || eqv_swap(
                                s,
                                l2,
                                *u,
                                *m2,
                                *r2,
                                ra,
                                (n - 1) as nat,
                            )
                        }
                    },
                    (Rw::Maybe(l1, p1, t, m1, r1), Rw::Maybe(l2, p2, u, m2, r2)) if l1 == l2 => {
                        res(s, *p1) == res(s, *p2) && eqv(s, *t, *u, (n - 1) as nat) && eqv(
                            s,
                            *m1,
                            *m2,
                            (n - 1) as nat,
                        ) && eqv_rw(s, *r1, *r2, (n - 1) as nat)
                    },
                    (Rw::Ext(l1, t, m1, r1), Rw::Maybe(..)) => {
                        eqv_swap(s, l1, *t, *m1, *r1, rb, (n - 1) as nat)
                    },
                    (Rw::Maybe(..), Rw::Ext(l2, u, m2, r2)) => {
                        eqv_swap(s, l2, *u, *m2, *r2, ra, (n - 1) as nat)
                    },
                    (kx, ky) => kx == ky,
                }
            },
            _ => true,
        }
    }
}

/// The entry `l: t, m` followed by `r` is equal to `other`: `other` has an entry `l` whose
/// field and flag read as `t` and `m`, and the row without that entry reads as `r`.
pub open spec fn eqv_swap(s: &Store, l: Seq<char>, t: Typ, m: Typ, r: Rw, other: Rw, n: nat) -> bool
    decreases n, 3nat,
{
    exists|k: nat|
        #![trigger rfind_m(s, other, l, k)]
        rfind_m(s, other, l, k) is Some && eqv(s, t, rfind_m(s, other, l, k)->Some_0.0, n) && eqv(
            s,
            m,
            rfind_m(s, other, l, k)->Some_0.1,
            n,
        ) && eqv_rw(s, r, rfind_m(s, other, l, k)->Some_0.2, n)
}

/// The two argument lists have one length and read as the same types pairwise.
pub open spec fn eqv_args(s: &Store, xs: Seq<Typ>, ys: Seq<Typ>, n: nat) -> bool
    decreases n, 2nat, xs.len(),
{
    if xs.len() != ys.len() {
        false
    } else if xs.len() == 0 {
        true
    } else {
        eqv(s, xs[0], ys[0], n) && eqv_args(s, xs.drop_first(), ys.drop_first(), n)
    }
}

proof fn lemma_args_at(s: &Store, xs: Seq<Typ>, ys: Seq<Typ>, n: nat, i: int)
    requires
        eqv_args(s, xs, ys, n),
        0 <= i < xs.len(),
    ensures
        eqv(s, xs[i], ys[i], n),
    decreases xs.len(),
{
    if i > 0 {
        lemma_args_at(s, xs.drop_first(), ys.drop_first(), n, i - 1);
    }
}

proof fn lemma_args_all(s: &Store, xs: Seq<Typ>, ys: Seq<Typ>, n: nat)
    requires
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] eqv(s, xs[i], ys[i], n),
    ensures
        eqv_args(s, xs, ys, n),
    decreases xs.len(),
{
    reveal_with_fuel(eqv_args, 2);
    if xs.len() > 0 {
        assert forall|i: int|
            0 <= i < xs.drop_first().len() implies #[trigger] eqv(
            s,
            xs.drop_first()[i],
            ys.drop_first()[i],
            n,
        ) by {
            assert(xs.drop_first()[i] == xs[i + 1]);
            assert(ys.drop_first()[i] == ys[i + 1]);
            assert(eqv(s, xs[i + 1], ys[i + 1], n));
        }
        assert(eqv(s, xs[0], ys[0], n));
        lemma_args_all(s, xs.drop_first(), ys.drop_first(), n);
    }
}

/// The two types read as the same type to every depth: they are equal as possibly infinite trees.
pub open spec fn sound(s: &Store, a: Typ, b: Typ) -> bool {
    forall|n: nat| #[trigger] eqv(s, a, b, n)
}

/// Every pair in `e` reads as the same type to `n` levels.
pub open spec fn hyp(s: &Store, e: Set<(Typ, Typ)>, n: nat) -> bool {
    forall|p: (Typ, Typ)| #[trigger] e.contains(p) ==> eqv(s, p.0, p.1, n)
}

/// Read in any store that extends `s`, `a` and `b` are equal to `n` levels whenever the pairs in
/// `e0` are, and then so are the pairs in `e1`. This is `sound` for a call that took the
/// pairs in `e0` as given (the recursive types the unifier was already unifying above it) and
/// added the pairs in `e1` that are not in `e0` to those it was unifying. With no pair in `e0`
/// it is `sound`.
pub open spec fn gives(
    s: &Store,
    e0: Set<(Typ, Typ)>,
    e1: Set<(Typ, Typ)>,
    a: Typ,
    b: Typ,
) -> bool {
    forall|sf: Store, n: nat|
        #![trigger hyp(&sf, e0, n)]
        extends(s, &sf) && hyp(&sf, e0, n) ==> eqv(&sf, a, b, n) && hyp(&sf, e1, n)
}

/// `gives` for two rows.
pub open spec fn gives_rw(
    s: &Store,
    e0: Set<(Typ, Typ)>,
    e1: Set<(Typ, Typ)>,
    ra: Rw,
    rb: Rw,
) -> bool {
    forall|sf: Store, n: nat|
        #![trigger hyp(&sf, e0, n)]
        extends(s, &sf) && hyp(&sf, e0, n) ==> eqv_rw(&sf, ra, rb, n) && hyp(&sf, e1, n)
}

proof fn lemma_hyp_mono(s: &Store, e: Set<(Typ, Typ)>, n: nat)
    requires
        hyp(s, e, n + 1),
    ensures
        hyp(s, e, n),
{
    assert forall|p: (Typ, Typ)| #[trigger] e.contains(p) implies eqv(s, p.0, p.1, n) by {
        lemma_eqv_mono(s, p.0, p.1, n);
    }
}

proof fn lemma_gives_use(
    s: &Store,
    sf: &Store,
    e0: Set<(Typ, Typ)>,
    e1: Set<(Typ, Typ)>,
    a: Typ,
    b: Typ,
    n: nat,
)
    requires
        gives(s, e0, e1, a, b),
        extends(s, sf),
        hyp(sf, e0, n),
    ensures
        eqv(sf, a, b, n),
        hyp(sf, e1, n),
{
}

proof fn lemma_gives_rw_use(
    s: &Store,
    sf: &Store,
    e0: Set<(Typ, Typ)>,
    e1: Set<(Typ, Typ)>,
    ra: Rw,
    rb: Rw,
    n: nat,
)
    requires
        gives_rw(s, e0, e1, ra, rb),
        extends(s, sf),
        hyp(sf, e0, n),
    ensures
        eqv_rw(sf, ra, rb, n),
        hyp(sf, e1, n),
{
}

proof fn lemma_gives_of_sound(s: &Store, e: Set<(Typ, Typ)>, a: Typ, b: Typ)
    requires
        sound(s, a, b),
    ensures
        gives(s, e, e, a, b),
{
    assert forall|sf: Store, n: nat| extends(s, &sf) && #[trigger] hyp(&sf, e, n) implies eqv(
        &sf,
        a,
        b,
        n,
    ) && hyp(&sf, e, n) by {
        lemma_eqv_ext(s, &sf, a, b, n);
    }
}

proof fn lemma_gives_rw_of_all(s: &Store, e: Set<(Typ, Typ)>, ra: Rw, rb: Rw)
    requires
        forall|n: nat| #[trigger] eqv_rw(s, ra, rb, n),
    ensures
        gives_rw(s, e, e, ra, rb),
{
    assert forall|sf: Store, n: nat| extends(s, &sf) && #[trigger] hyp(&sf, e, n) implies eqv_rw(
        &sf,
        ra,
        rb,
        n,
    ) && hyp(&sf, e, n) by {
        lemma_eqv_rw_ext(s, &sf, ra, rb, n);
    }
}

proof fn lemma_res_stable(s: &Store, t: Typ, k: nat, j: nat)
    requires
        settles(s, t, k),
        k <= j,
    ensures
        res_k(s, t, j) == res_k(s, t, k),
    decreases j,
{
    if j > k {
        if let Typ::Var(v) = t {
            if let Some(u) = bound(s, v) {
                lemma_res_stable(s, u, (k - 1) as nat, (j - 1) as nat);
            }
        }
    }
}

proof fn lemma_res_is(s: &Store, t: Typ, k: nat)
    requires
        settles(s, t, k),
    ensures
        res(s, t) == Some(res_k(s, t, k)),
{
    let c = choose|c: nat| settles(s, t, c);
    if c <= k {
        lemma_res_stable(s, t, c, k);
    } else {
        lemma_res_stable(s, t, k, c);
    }
}

proof fn lemma_res_stuck(s: &Store, t: Typ, r: Typ)
    requires
        res(s, t) == Some(r),
    ensures
        is_stuck(s, r),
{
    assert(exists|k: nat| settles(s, t, k));
}

proof fn lemma_res_of_stuck(s: &Store, t: Typ)
    requires
        is_stuck(s, t),
    ensures
        res(s, t) == Some(t),
{
    assert(settles(s, t, 0));
    lemma_res_is(s, t, 0);
}

proof fn lemma_res_step(s: &Store, v: u32, u: Typ)
    requires
        bound(s, v) == Some(u),
    ensures
        res(s, Typ::Var(v)) == res(s, u),
{
    if exists|k: nat| settles(s, u, k) {
        let k = choose|k: nat| settles(s, u, k);
        assert(settles(s, Typ::Var(v), k + 1));
        lemma_res_is(s, u, k);
        lemma_res_is(s, Typ::Var(v), k + 1);
    } else {
        if exists|m: nat| settles(s, Typ::Var(v), m) {
            let m = choose|m: nat| settles(s, Typ::Var(v), m);
            assert(m > 0);
            assert(settles(s, u, (m - 1) as nat));
        }
    }
}

proof fn lemma_res_ext(s: &Store, s2: &Store, t: Typ, r: Typ)
    requires
        extends(s, s2),
        res(s, t) == Some(r),
    ensures
        res(s2, t) == res(s2, r),
{
    assert(exists|k: nat| settles(s, t, k));
    let k = choose|k: nat| settles(s, t, k);
    lemma_res_is(s, t, k);
    lemma_res_ext_k(s, s2, t, k);
}

proof fn lemma_res_ext_k(s: &Store, s2: &Store, t: Typ, k: nat)
    requires
        extends(s, s2),
        settles(s, t, k),
    ensures
        res(s2, t) == res(s2, res_k(s, t, k)),
    decreases k,
{
    if k > 0 {
        if let Typ::Var(v) = t {
            if let Some(u) = bound(s, v) {
                lemma_res_ext_k(s, s2, u, (k - 1) as nat);
                lemma_res_step(s2, v, u);
            }
        }
    }
}

proof fn lemma_res_none_ext(s: &Store, s2: &Store, t: Typ)
    requires
        extends(s, s2),
        res(s, t) is None,
    ensures
        res(s2, t) is None,
{
    if res(s2, t) is Some {
        assert(exists|k: nat| settles(s2, t, k));
        let k = choose|k: nat| settles(s2, t, k);
        lemma_none_ext_k(s, s2, t, k);
    }
}

proof fn lemma_none_ext_k(s: &Store, s2: &Store, t: Typ, k: nat)
    requires
        extends(s, s2),
        res(s, t) is None,
        settles(s2, t, k),
    ensures
        false,
    decreases k,
{
    if let Typ::Var(v) = t {
        match bound(s, v) {
            Some(u) => {
                lemma_res_step(s, v, u);
                assert(bound(s2, v) == Some(u));
                assert(k > 0);
                lemma_none_ext_k(s, s2, u, (k - 1) as nat);
            },
            None => {
                lemma_res_of_stuck(s, t);
            },
        }
    } else {
        lemma_res_of_stuck(s, t);
    }
}

proof fn lemma_eqv_refl(s: &Store, a: Typ, n: nat)
    ensures
        eqv(s, a, a, n),
    decreases n, 1nat,
{
    lemma_eqv_of_res_eq(s, a, a, n);
}

proof fn lemma_eqv_of_res_eq(s: &Store, a: Typ, b: Typ, n: nat)
    requires
        res(s, a) == res(s, b),
    ensures
        eqv(s, a, b, n),
    decreases n, 0nat,
{
    reveal_with_fuel(eqv, 2);
    if n > 0 {
        if let Some(Typ::Rec(..)) = res(s, a) {
            lemma_eqv_refl(s, open_head(res(s, a)->Some_0), (n - 1) as nat);
        }
        if let Some(Typ::Func(xs, q)) = res(s, a) {
            assert forall|i: int|
                0 <= i < xs.len() implies #[trigger] eqv(s, xs[i], xs[i], (n - 1) as nat) by {
                lemma_eqv_refl(s, xs[i], (n - 1) as nat);
            }
            lemma_args_all(s, xs, xs, (n - 1) as nat);
            lemma_eqv_refl(s, *q, (n - 1) as nat);
        }
        if let Some(Typ::Record(ra)) = res(s, a) {
            lemma_eqv_rw_refl(s, ra, (n - 1) as nat);
        }
        if let Some(Typ::Variant(ra)) = res(s, a) {
            lemma_eqv_rw_refl(s, ra, (n - 1) as nat);
        }
    }
}

proof fn lemma_eqv_rw_refl(s: &Store, r: Rw, n: nat)
    ensures
        eqv_rw(s, r, r, n),
    decreases n, 3nat,
{
    lemma_eqv_rw_of_res_eq(s, r, r, n);
}

/// Two rows that read to the same head are equal.
proof fn lemma_eqv_rw_of_res_eq(s: &Store, ra: Rw, rb: Rw, n: nat)
    requires
        rres(s, ra) == rres(s, rb),
    ensures
        eqv_rw(s, ra, rb, n),
    decreases n, 2nat,
{
    reveal_with_fuel(eqv_rw, 2);
    if n > 0 {
        if let Some(x) = rres(s, ra) {
            if gone(s, x) {
                if n > 1 {
                    lemma_drop_right(s, rest_of(x), rb, (n - 1) as nat);
                    lemma_eqv_rw_refl(s, rest_of(x), (n - 2) as nat);
                }
            } else {
                match kept(s, x) {
                    Rw::Ext(_, t, m, rest) => {
                        lemma_eqv_refl(s, *t, (n - 1) as nat);
                        lemma_eqv_refl(s, *m, (n - 1) as nat);
                        lemma_eqv_rw_refl(s, *rest, (n - 1) as nat);
                    },
                    Rw::Maybe(_, _, t, m, rest) => {
                        lemma_eqv_refl(s, *t, (n - 1) as nat);
                        lemma_eqv_refl(s, *m, (n - 1) as nat);
                        lemma_eqv_rw_refl(s, *rest, (n - 1) as nat);
                    },
                    _ => {},
                }
            }
        }
    }
}

/// Dropping the absent entry at the head of the right row takes one level, whatever the left
/// row is.
proof fn lemma_drop_right(s: &Store, ra: Rw, rb: Rw, n: nat)
    requires
        n > 0,
        rres(s, rb) is Some,
        gone(s, rres(s, rb)->Some_0),
    ensures
        eqv_rw(s, ra, rb, n) == eqv_rw(s, ra, rest_of(rres(s, rb)->Some_0), (n - 1) as nat),
    decreases n,
{
    reveal_with_fuel(eqv_rw, 2);
    if let Some(x) = rres(s, ra) {
        if gone(s, x) && n > 1 {
            lemma_drop_right(s, rest_of(x), rb, (n - 1) as nat);
        }
    }
}

proof fn lemma_args_sym(s: &Store, xs: Seq<Typ>, ys: Seq<Typ>, n: nat)
    requires
        eqv_args(s, xs, ys, n),
        forall|i: int|
            0 <= i < xs.len() && eqv(s, xs[i], ys[i], n) ==> #[trigger] eqv(s, ys[i], xs[i], n),
    ensures
        eqv_args(s, ys, xs, n),
{
    assert forall|i: int| 0 <= i < ys.len() implies #[trigger] eqv(s, ys[i], xs[i], n) by {
        lemma_args_at(s, xs, ys, n, i);
    }
    lemma_args_all(s, ys, xs, n);
}

/// An extension at the head of `ra` (a present entry of uncertain presence counts) whose label is
/// found in `rb`, passing only entries with other labels, makes the rows equal: `rb` may open with
/// an absent entry, which is dropped, or with one of uncertain presence, which `eqv_rw` leaves to
/// the swap.
proof fn lemma_swap_head_l(s: &Store, ra: Rw, rb: Rw, l: Seq<char>, t: Typ, m: Typ, r: Rw, n: nat)
    requires
        n > 0,
        rres(s, ra) is Some,
        !gone(s, rres(s, ra)->Some_0),
        kept(s, rres(s, ra)->Some_0) == Rw::Ext(l, Box::new(t), Box::new(m), Box::new(r)),
        eqv_swap(s, l, t, m, r, rb, (n - 1) as nat),
    ensures
        eqv_rw(s, ra, rb, n),
    decreases n,
{
    reveal_with_fuel(eqv_rw, 2);
    reveal_with_fuel(rfind_m, 2);
    let k = choose|k: nat|
        #![trigger rfind_m(s, rb, l, k)]
        rfind_m(s, rb, l, k) is Some && eqv(s, t, rfind_m(s, rb, l, k)->Some_0.0, (n - 1) as nat)
            && eqv(s, m, rfind_m(s, rb, l, k)->Some_0.1, (n - 1) as nat) && eqv_rw(
            s,
            r,
            rfind_m(s, rb, l, k)->Some_0.2,
            (n - 1) as nat,
        );
    let hb = rres(s, rb)->Some_0;
    if gone(s, hb) {
        if n > 1 {
            if let Rw::Maybe(l2, p, t2, m2, rest) = hb {
                let f = rfind_m(s, *rest, l, (k - 1) as nat)->Some_0;
                lemma_eqv_mono(s, t, f.0, (n - 2) as nat);
                lemma_eqv_mono(s, m, f.1, (n - 2) as nat);
                let mrow = Rw::Maybe(l2, p, t2, m2, Box::new(f.2));
                assert(rfind_m(s, rb, l, k)->Some_0.2 == mrow);
                lemma_rres_of_stuck(s, mrow);
                lemma_drop_right(s, r, mrow, (n - 1) as nat);
                assert(eqv_swap(s, l, t, m, r, *rest, (n - 2) as nat));
                lemma_swap_head_l(s, ra, *rest, l, t, m, r, (n - 1) as nat);
            }
        }
        lemma_drop_right(s, ra, rb, n);
    }
}

/// The same with the extension at the head of `rb` and the row it is found in on the left.
proof fn lemma_swap_head_r(s: &Store, ra: Rw, rb: Rw, l: Seq<char>, t: Typ, m: Typ, r: Rw, n: nat)
    requires
        n > 0,
        rres(s, rb) is Some,
        !gone(s, rres(s, rb)->Some_0),
        kept(s, rres(s, rb)->Some_0) == Rw::Ext(l, Box::new(t), Box::new(m), Box::new(r)),
        eqv_swap(s, l, t, m, r, ra, (n - 1) as nat),
    ensures
        eqv_rw(s, ra, rb, n),
    decreases n,
{
    reveal_with_fuel(eqv_rw, 2);
    reveal_with_fuel(rfind_m, 2);
    let k = choose|k: nat|
        #![trigger rfind_m(s, ra, l, k)]
        rfind_m(s, ra, l, k) is Some && eqv(s, t, rfind_m(s, ra, l, k)->Some_0.0, (n - 1) as nat)
            && eqv(s, m, rfind_m(s, ra, l, k)->Some_0.1, (n - 1) as nat) && eqv_rw(
            s,
            r,
            rfind_m(s, ra, l, k)->Some_0.2,
            (n - 1) as nat,
        );
    let ha = rres(s, ra)->Some_0;
    if gone(s, ha) {
        if n > 1 {
            if let Rw::Maybe(l2, p, t2, m2, rest) = ha {
                let f = rfind_m(s, *rest, l, (k - 1) as nat)->Some_0;
                lemma_eqv_mono(s, t, f.0, (n - 2) as nat);
                lemma_eqv_mono(s, m, f.1, (n - 2) as nat);
                let mrow = Rw::Maybe(l2, p, t2, m2, Box::new(f.2));
                assert(rfind_m(s, ra, l, k)->Some_0.2 == mrow);
                lemma_rres_of_stuck(s, mrow);
                lemma_drop_right(s, r, mrow, (n - 1) as nat);
                assert(eqv_swap(s, l, t, m, r, *rest, (n - 2) as nat));
                lemma_swap_head_r(s, *rest, rb, l, t, m, r, (n - 1) as nat);
            }
        }
    } else if let Rw::Ext(l1, t1, m1, r1) = kept(s, ha) {
        if l1 == l {
            let f = rfind_m(s, ra, l, k)->Some_0;
            lemma_eqv_sym(s, t, f.0, (n - 1) as nat);
            lemma_eqv_sym(s, m, f.1, (n - 1) as nat);
            lemma_eqv_rw_sym(s, r, f.2, (n - 1) as nat);
        }
    }
}

proof fn lemma_eqv_rw_sym(s: &Store, ra: Rw, rb: Rw, n: nat)
    requires
        eqv_rw(s, ra, rb, n),
    ensures
        eqv_rw(s, rb, ra, n),
    decreases n, 2nat,
{
    reveal_with_fuel(eqv_rw, 2);
    if n > 0 {
        if let (Some(x), Some(y)) = (rres(s, ra), rres(s, rb)) {
            if gone(s, x) {
                lemma_eqv_rw_sym(s, rest_of(x), rb, (n - 1) as nat);
                lemma_drop_right(s, rb, ra, n);
            } else if gone(s, y) {
                lemma_eqv_rw_sym(s, ra, rest_of(y), (n - 1) as nat);
            } else {
                match (kept(s, x), kept(s, y)) {
                    (Rw::Ext(l1, t, m1, r1), Rw::Ext(l2, u, m2, r2)) => {
                        if l1 == l2 {
                            lemma_eqv_sym(s, *t, *u, (n - 1) as nat);
                            lemma_eqv_sym(s, *m1, *m2, (n - 1) as nat);
                            lemma_eqv_rw_sym(s, *r1, *r2, (n - 1) as nat);
                        }
                    },
                    (Rw::Maybe(l1, p1, t, m1, r1), Rw::Maybe(l2, p2, u, m2, r2)) => {
                        if l1 == l2 {
                            lemma_eqv_sym(s, *t, *u, (n - 1) as nat);
                            lemma_eqv_sym(s, *m1, *m2, (n - 1) as nat);
                            lemma_eqv_rw_sym(s, *r1, *r2, (n - 1) as nat);
                        }
                    },
                    _ => {},
                }
            }
        }
    }
}

proof fn lemma_eqv_sym(s: &Store, a: Typ, b: Typ, n: nat)
    requires
        eqv(s, a, b, n),
    ensures
        eqv(s, b, a, n),
    decreases n, 1nat,
{
    reveal_with_fuel(eqv, 2);
    if n > 0 {
        if let (Some(x), Some(y)) = (res(s, a), res(s, b)) {
            if !(x is Var) && !(y is Var) && (x is Rec || y is Rec) {
                lemma_eqv_sym(s, open_head(x), open_head(y), (n - 1) as nat);
            }
        }
        if let (Some(Typ::Func(xs, r)), Some(Typ::Func(ys, q))) = (res(s, a), res(s, b)) {
            assert forall|i: int|
                0 <= i < xs.len() && eqv(s, xs[i], ys[i], (n - 1) as nat) implies #[trigger] eqv(
                s,
                ys[i],
                xs[i],
                (n - 1) as nat,
            ) by {
                lemma_eqv_sym(s, xs[i], ys[i], (n - 1) as nat);
            }
            lemma_args_sym(s, xs, ys, (n - 1) as nat);
            lemma_eqv_sym(s, *r, *q, (n - 1) as nat);
        }
        if let (Some(Typ::Record(ra)), Some(Typ::Record(rb))) = (res(s, a), res(s, b)) {
            lemma_eqv_rw_sym(s, ra, rb, (n - 1) as nat);
        }
        if let (Some(Typ::Variant(ra)), Some(Typ::Variant(rb))) = (res(s, a), res(s, b)) {
            lemma_eqv_rw_sym(s, ra, rb, (n - 1) as nat);
        }
    }
}

/// Equal to `n + 1` levels is equal to `n`.
proof fn lemma_eqv_mono(s: &Store, a: Typ, b: Typ, n: nat)
    requires
        eqv(s, a, b, n + 1),
    ensures
        eqv(s, a, b, n),
    decreases n, 1nat,
{
    reveal_with_fuel(eqv, 2);
    if n > 0 {
        if let (Some(x), Some(y)) = (res(s, a), res(s, b)) {
            if !(x is Var) && !(y is Var) && (x is Rec || y is Rec) {
                lemma_eqv_mono(s, open_head(x), open_head(y), (n - 1) as nat);
            }
        }
        if let (Some(Typ::Func(xs, r)), Some(Typ::Func(ys, q))) = (res(s, a), res(s, b)) {
            assert forall|i: int|
                0 <= i < xs.len() implies #[trigger] eqv(s, xs[i], ys[i], (n - 1) as nat) by {
                lemma_args_at(s, xs, ys, n, i);
                lemma_eqv_mono(s, xs[i], ys[i], (n - 1) as nat);
            }
            lemma_args_all(s, xs, ys, (n - 1) as nat);
            lemma_eqv_mono(s, *r, *q, (n - 1) as nat);
        }
        if let (Some(Typ::Record(ra)), Some(Typ::Record(rb))) = (res(s, a), res(s, b)) {
            lemma_eqv_rw_mono(s, ra, rb, (n - 1) as nat);
        }
        if let (Some(Typ::Variant(ra)), Some(Typ::Variant(rb))) = (res(s, a), res(s, b)) {
            lemma_eqv_rw_mono(s, ra, rb, (n - 1) as nat);
        }
    }
}

proof fn lemma_eqv_swap_mono(s: &Store, l: Seq<char>, t: Typ, m: Typ, r: Rw, other: Rw, n: nat)
    requires
        eqv_swap(s, l, t, m, r, other, n + 1),
    ensures
        eqv_swap(s, l, t, m, r, other, n),
    decreases n, 4nat,
{
    let k = choose|k: nat|
        #![trigger rfind_m(s, other, l, k)]
        rfind_m(s, other, l, k) is Some && eqv(s, t, rfind_m(s, other, l, k)->Some_0.0, n + 1)
            && eqv(s, m, rfind_m(s, other, l, k)->Some_0.1, n + 1) && eqv_rw(
            s,
            r,
            rfind_m(s, other, l, k)->Some_0.2,
            n + 1,
        );
    let f = rfind_m(s, other, l, k)->Some_0;
    lemma_eqv_mono(s, t, f.0, n);
    lemma_eqv_mono(s, m, f.1, n);
    lemma_eqv_rw_mono(s, r, f.2, n);
    assert(rfind_m(s, other, l, k) is Some && eqv(s, t, f.0, n) && eqv(s, m, f.1, n) && eqv_rw(
        s,
        r,
        f.2,
        n,
    ));
}

proof fn lemma_eqv_rw_mono(s: &Store, ra: Rw, rb: Rw, n: nat)
    requires
        eqv_rw(s, ra, rb, n + 1),
    ensures
        eqv_rw(s, ra, rb, n),
    decreases n, 2nat,
{
    reveal_with_fuel(eqv_rw, 2);
    if n > 0 {
        if let (Some(x), Some(y)) = (rres(s, ra), rres(s, rb)) {
            if gone(s, x) {
                lemma_eqv_rw_mono(s, rest_of(x), rb, (n - 1) as nat);
            } else if gone(s, y) {
                lemma_eqv_rw_mono(s, ra, rest_of(y), (n - 1) as nat);
            } else {
                match (kept(s, x), kept(s, y)) {
                    (Rw::Ext(l1, t, m1, r1), Rw::Ext(l2, u, m2, r2)) => {
                        if l1 == l2 {
                            lemma_eqv_mono(s, *t, *u, (n - 1) as nat);
                            lemma_eqv_mono(s, *m1, *m2, (n - 1) as nat);
                            lemma_eqv_rw_mono(s, *r1, *r2, (n - 1) as nat);
                        } else {
                            if eqv_swap(s, l1, *t, *m1, *r1, rb, n) {
                                lemma_eqv_swap_mono(s, l1, *t, *m1, *r1, rb, (n - 1) as nat);
                            } else {
                                lemma_eqv_swap_mono(s, l2, *u, *m2, *r2, ra, (n - 1) as nat);
                            }
                        }
                    },
                    (Rw::Maybe(l1, p1, t, m1, r1), Rw::Maybe(l2, p2, u, m2, r2)) => {
                        if l1 == l2 {
                            lemma_eqv_mono(s, *t, *u, (n - 1) as nat);
                            lemma_eqv_mono(s, *m1, *m2, (n - 1) as nat);
                            lemma_eqv_rw_mono(s, *r1, *r2, (n - 1) as nat);
                        }
                    },
                    (Rw::Ext(l1, t, m1, r1), Rw::Maybe(..)) => {
                        lemma_eqv_swap_mono(s, l1, *t, *m1, *r1, rb, (n - 1) as nat);
                    },
                    (Rw::Maybe(..), Rw::Ext(l2, u, m2, r2)) => {
                        lemma_eqv_swap_mono(s, l2, *u, *m2, *r2, ra, (n - 1) as nat);
                    },
                    _ => {},
                }
            }
        }
    }
}

/// An entry found in a row is found, the same, in a store that extends it.
proof fn lemma_rfind_m_ext(s: &Store, s2: &Store, r: Rw, l: Seq<char>, k: nat)
    requires
        extends(s, s2),
        rfind_m(s, r, l, k) is Some,
    ensures
        rfind_m(s2, r, l, k) == rfind_m(s, r, l, k),
    decreases k,
{
    if let Some(Rw::Ext(l2, t, m, rest)) = rres(s, r) {
        lemma_rres_ext(s, s2, r, Rw::Ext(l2, t, m, rest));
        lemma_rres_stuck(s, r, Rw::Ext(l2, t, m, rest));
        lemma_rres_of_stuck(s2, Rw::Ext(l2, t, m, rest));
        if l2 != l {
            lemma_rfind_m_ext(s, s2, *rest, l, (k - 1) as nat);
        }
    }
    if let Some(Rw::Maybe(l2, p, t, m, rest)) = rres(s, r) {
        lemma_rres_ext(s, s2, r, Rw::Maybe(l2, p, t, m, rest));
        lemma_rres_stuck(s, r, Rw::Maybe(l2, p, t, m, rest));
        lemma_rres_of_stuck(s2, Rw::Maybe(l2, p, t, m, rest));
        if l2 != l {
            lemma_rfind_m_ext(s, s2, *rest, l, (k - 1) as nat);
        }
    }
}

/// An entry found in a row is found, the same, in a store that extends it.
proof fn lemma_rfind_ext(s: &Store, s2: &Store, r: Rw, l: Seq<char>, k: nat)
    requires
        extends(s, s2),
        rfind_k(s, r, l, k) is Some,
    ensures
        rfind_k(s2, r, l, k) == rfind_k(s, r, l, k),
    decreases k,
{
    if let Some(Rw::Ext(l2, t, m, rest)) = rres(s, r) {
        lemma_rres_ext(s, s2, r, Rw::Ext(l2, t, m, rest));
        lemma_rres_stuck(s, r, Rw::Ext(l2, t, m, rest));
        lemma_rres_of_stuck(s2, Rw::Ext(l2, t, m, rest));
        if l2 != l {
            lemma_rfind_ext(s, s2, *rest, l, (k - 1) as nat);
        }
    }
}

/// An entry `rfind_k` finds, `rfind_m` finds the same.
proof fn lemma_rfind_k_m(s: &Store, r: Rw, l: Seq<char>, k: nat)
    requires
        rfind_k(s, r, l, k) is Some,
    ensures
        rfind_m(s, r, l, k) == rfind_k(s, r, l, k),
    decreases k,
{
    if let Some(Rw::Ext(l2, t, m, rest)) = rres(s, r) {
        if l2 != l {
            lemma_rfind_k_m(s, *rest, l, (k - 1) as nat);
        }
    }
}

proof fn lemma_eqv_swap_ext(
    s: &Store,
    s2: &Store,
    l: Seq<char>,
    t: Typ,
    m: Typ,
    r: Rw,
    other: Rw,
    n: nat,
)
    requires
        extends(s, s2),
        eqv_swap(s, l, t, m, r, other, n),
    ensures
        eqv_swap(s2, l, t, m, r, other, n),
    decreases n, 4nat,
{
    let k = choose|k: nat|
        #![trigger rfind_m(s, other, l, k)]
        rfind_m(s, other, l, k) is Some && eqv(s, t, rfind_m(s, other, l, k)->Some_0.0, n) && eqv(
            s,
            m,
            rfind_m(s, other, l, k)->Some_0.1,
            n,
        ) && eqv_rw(s, r, rfind_m(s, other, l, k)->Some_0.2, n);
    lemma_rfind_m_ext(s, s2, other, l, k);
    let f = rfind_m(s, other, l, k)->Some_0;
    lemma_eqv_ext(s, s2, t, f.0, n);
    lemma_eqv_ext(s, s2, m, f.1, n);
    lemma_eqv_rw_ext(s, s2, r, f.2, n);
    assert(rfind_m(s2, other, l, k) is Some && eqv(s2, t, f.0, n) && eqv(s2, m, f.1, n) && eqv_rw(
        s2,
        r,
        f.2,
        n,
    ));
}

/// A presence that reads as present in `s` reads so in a store that extends it.
proof fn lemma_pres_in_ext(s: &Store, s2: &Store, p: Typ)
    requires
        extends(s, s2),
        pres_in(s, p),
    ensures
        pres_in(s2, p),
{
    lemma_res_ext(s, s2, p, Typ::Unit);
    lemma_res_of_stuck(s2, Typ::Unit);
}

/// Two presences that read alike in `s` read alike in a store that extends it.
proof fn lemma_pres_same_ext(s: &Store, s2: &Store, p1: Typ, p2: Typ)
    requires
        extends(s, s2),
        res(s, p1) == res(s, p2),
    ensures
        res(s2, p1) == res(s2, p2),
{
    match res(s, p1) {
        Some(q) => {
            lemma_res_ext(s, s2, p1, q);
            lemma_res_ext(s, s2, p2, q);
        },
        None => {
            lemma_res_none_ext(s, s2, p1);
            lemma_res_none_ext(s, s2, p2);
        },
    }
}

/// A presence that reads as absent in `s` reads so in a store that extends it.
proof fn lemma_gone_ext(s: &Store, s2: &Store, h: Rw)
    requires
        extends(s, s2),
        gone(s, h),
    ensures
        gone(s2, h),
{
    if let Rw::Maybe(_, p, _, _, _) = h {
        lemma_res_ext(s, s2, *p, Typ::Bool);
        lemma_res_of_stuck(s2, Typ::Bool);
    }
}

proof fn lemma_eqv_rw_ext(s: &Store, s2: &Store, ra: Rw, rb: Rw, n: nat)
    requires
        extends(s, s2),
        eqv_rw(s, ra, rb, n),
    ensures
        eqv_rw(s2, ra, rb, n),
    decreases n, 2nat,
{
    reveal_with_fuel(eqv_rw, 2);
    if n > 0 {
        match (rres(s, ra), rres(s, rb)) {
            (Some(ha), Some(hb)) => {
                lemma_rres_ext(s, s2, ra, ha);
                lemma_rres_ext(s, s2, rb, hb);
                lemma_rres_stuck(s, ra, ha);
                lemma_rres_stuck(s, rb, hb);
                if gone(s, ha) {
                    lemma_rres_of_stuck(s2, ha);
                    lemma_gone_ext(s, s2, ha);
                    lemma_eqv_rw_ext(s, s2, rest_of(ha), rb, (n - 1) as nat);
                } else if gone(s, hb) {
                    lemma_rres_of_stuck(s2, hb);
                    lemma_gone_ext(s, s2, hb);
                    lemma_eqv_rw_ext(s, s2, ra, rest_of(hb), (n - 1) as nat);
                    lemma_drop_right(s2, ra, rb, n);
                } else if let Rw::Var(x) = ha {
                    assert(hb == ha);
                    lemma_eqv_rw_of_res_eq(s2, ra, rb, n);
                } else if let Rw::Var(y) = hb {
                    assert(ha == hb);
                } else {
                    lemma_rres_of_stuck(s2, ha);
                    lemma_rres_of_stuck(s2, hb);
                    {
                        if let Rw::Maybe(_, p, _, _, _) = ha {
                            if pres_in(s, *p) {
                                lemma_pres_in_ext(s, s2, *p);
                            }
                        }
                        if let Rw::Maybe(_, p, _, _, _) = hb {
                            if pres_in(s, *p) {
                                lemma_pres_in_ext(s, s2, *p);
                            }
                        }
                        match (kept(s, ha), kept(s, hb)) {
                            (Rw::Ext(l1, t, m1, r1), Rw::Ext(l2, u, m2, r2)) => {
                                if l1 == l2 {
                                    lemma_eqv_ext(s, s2, *t, *u, (n - 1) as nat);
                                    lemma_eqv_ext(s, s2, *m1, *m2, (n - 1) as nat);
                                    lemma_eqv_rw_ext(s, s2, *r1, *r2, (n - 1) as nat);
                                } else if eqv_swap(s, l1, *t, *m1, *r1, rb, (n - 1) as nat) {
                                    lemma_eqv_swap_ext(s, s2, l1, *t, *m1, *r1, rb, (n - 1) as nat);
                                } else {
                                    lemma_eqv_swap_ext(s, s2, l2, *u, *m2, *r2, ra, (n - 1) as nat);
                                }
                            },
                            (Rw::Maybe(l1, p1, t, m1, r1), Rw::Maybe(l2, p2, u, m2, r2)) => {
                                if l1 == l2 {
                                    lemma_pres_same_ext(s, s2, *p1, *p2);
                                    lemma_eqv_ext(s, s2, *t, *u, (n - 1) as nat);
                                    lemma_eqv_ext(s, s2, *m1, *m2, (n - 1) as nat);
                                    lemma_eqv_rw_ext(s, s2, *r1, *r2, (n - 1) as nat);
                                    if gone(s2, ha) && n > 1 {
                                        lemma_eqv_rw_mono(s2, *r1, *r2, (n - 2) as nat);
                                        lemma_drop_right(s2, *r1, rb, (n - 1) as nat);
                                    }
                                } else {
                                    lemma_eqv_rw_of_res_eq(s2, ra, rb, n);
                                }
                            },
                            (Rw::Ext(l1, t, m1, r1), Rw::Maybe(..)) => {
                                lemma_eqv_swap_ext(s, s2, l1, *t, *m1, *r1, rb, (n - 1) as nat);
                                lemma_swap_head_l(s2, ra, rb, l1, *t, *m1, *r1, n);
                            },
                            (Rw::Maybe(..), Rw::Ext(l2, u, m2, r2)) => {
                                lemma_eqv_swap_ext(s, s2, l2, *u, *m2, *r2, ra, (n - 1) as nat);
                                lemma_swap_head_r(s2, ra, rb, l2, *u, *m2, *r2, n);
                            },
                            _ => {
                                assert(kept(s, ha) == kept(s, hb));
                                lemma_eqv_rw_of_res_eq(s2, ra, rb, n);
                            },
                        }
                    }
                }
            },
            (None, _) => {
                lemma_rres_none_ext(s, s2, ra);
            },
            (_, None) => {
                lemma_rres_none_ext(s, s2, rb);
            },
        }
    }
}

proof fn lemma_rres_stable(s: &Store, r: Rw, k: nat, j: nat)
    requires
        rsettles(s, r, k),
        k <= j,
    ensures
        rres_k(s, r, j) == rres_k(s, r, k),
    decreases j,
{
    if j > k {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rres_stable(s, u, (k - 1) as nat, (j - 1) as nat);
            }
        }
    }
}

proof fn lemma_rres_is(s: &Store, r: Rw, k: nat)
    requires
        rsettles(s, r, k),
    ensures
        rres(s, r) == Some(rres_k(s, r, k)),
{
    let c = choose|c: nat| rsettles(s, r, c);
    if c <= k {
        lemma_rres_stable(s, r, c, k);
    } else {
        lemma_rres_stable(s, r, k, c);
    }
}

proof fn lemma_rres_stuck(s: &Store, r: Rw, h: Rw)
    requires
        rres(s, r) == Some(h),
    ensures
        is_rstuck(s, h),
{
    assert(exists|k: nat| rsettles(s, r, k));
}

proof fn lemma_rres_of_stuck(s: &Store, r: Rw)
    requires
        is_rstuck(s, r),
    ensures
        rres(s, r) == Some(r),
{
    assert(rsettles(s, r, 0));
    lemma_rres_is(s, r, 0);
}

proof fn lemma_rres_step(s: &Store, v: u32, u: Rw)
    requires
        rbound(s, v) == Some(u),
    ensures
        rres(s, Rw::Var(v)) == rres(s, u),
{
    if exists|k: nat| rsettles(s, u, k) {
        let k = choose|k: nat| rsettles(s, u, k);
        assert(rsettles(s, Rw::Var(v), k + 1));
        lemma_rres_is(s, u, k);
        lemma_rres_is(s, Rw::Var(v), k + 1);
    } else {
        if exists|m: nat| rsettles(s, Rw::Var(v), m) {
            let m = choose|m: nat| rsettles(s, Rw::Var(v), m);
            assert(m > 0);
            assert(rsettles(s, u, (m - 1) as nat));
        }
    }
}

proof fn lemma_rres_ext(s: &Store, s2: &Store, r: Rw, h: Rw)
    requires
        extends(s, s2),
        rres(s, r) == Some(h),
    ensures
        rres(s2, r) == rres(s2, h),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    lemma_rres_is(s, r, k);
    lemma_rres_ext_k(s, s2, r, k);
}

proof fn lemma_rres_ext_k(s: &Store, s2: &Store, r: Rw, k: nat)
    requires
        extends(s, s2),
        rsettles(s, r, k),
    ensures
        rres(s2, r) == rres(s2, rres_k(s, r, k)),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rres_ext_k(s, s2, u, (k - 1) as nat);
                lemma_rres_step(s2, v, u);
            }
        }
    }
}

proof fn lemma_rres_none_ext(s: &Store, s2: &Store, r: Rw)
    requires
        extends(s, s2),
        rres(s, r) is None,
    ensures
        rres(s2, r) is None,
{
    if rres(s2, r) is Some {
        assert(exists|k: nat| rsettles(s2, r, k));
        let k = choose|k: nat| rsettles(s2, r, k);
        lemma_rnone_ext_k(s, s2, r, k);
    }
}

proof fn lemma_rnone_ext_k(s: &Store, s2: &Store, r: Rw, k: nat)
    requires
        extends(s, s2),
        rres(s, r) is None,
        rsettles(s2, r, k),
    ensures
        false,
    decreases k,
{
    if let Rw::Var(v) = r {
        match rbound(s, v) {
            Some(u) => {
                lemma_rres_step(s, v, u);
                assert(rbound(s2, v) == Some(u));
                assert(k > 0);
                lemma_rnone_ext_k(s, s2, u, (k - 1) as nat);
            },
            None => {
                lemma_rres_of_stuck(s, r);
            },
        }
    } else {
        lemma_rres_of_stuck(s, r);
    }
}

proof fn lemma_eqv_ext(s: &Store, s2: &Store, a: Typ, b: Typ, n: nat)
    requires
        extends(s, s2),
        eqv(s, a, b, n),
    ensures
        eqv(s2, a, b, n),
    decreases n, 1nat,
{
    reveal_with_fuel(eqv, 2);
    if n > 0 {
        match (res(s, a), res(s, b)) {
            (Some(ra), Some(rb)) => {
                lemma_res_ext(s, s2, a, ra);
                lemma_res_ext(s, s2, b, rb);
                lemma_res_stuck(s, a, ra);
                lemma_res_stuck(s, b, rb);
                if let Typ::Var(x) = ra {
                    assert(rb == ra);
                    lemma_eqv_of_res_eq(s2, a, b, n);
                } else {
                    lemma_res_of_stuck(s2, ra);
                    if let Typ::Var(y) = rb {
                        assert(ra == rb);
                    } else {
                        lemma_res_of_stuck(s2, rb);
                        if ra is Rec || rb is Rec {
                            lemma_eqv_ext(s, s2, open_head(ra), open_head(rb), (n - 1) as nat);
                        }
                        if let (Typ::Func(xs, r), Typ::Func(ys, q)) = (ra, rb) {
                            assert forall|i: int|
                                0 <= i < xs.len() implies #[trigger] eqv(
                                s2,
                                xs[i],
                                ys[i],
                                (n - 1) as nat,
                            ) by {
                                lemma_args_at(s, xs, ys, (n - 1) as nat, i);
                                lemma_eqv_ext(s, s2, xs[i], ys[i], (n - 1) as nat);
                            }
                            lemma_args_all(s2, xs, ys, (n - 1) as nat);
                            lemma_eqv_ext(s, s2, *r, *q, (n - 1) as nat);
                        }
                        if let (Typ::Record(ra2), Typ::Record(rb2)) = (ra, rb) {
                            lemma_eqv_rw_ext(s, s2, ra2, rb2, (n - 1) as nat);
                        }
                        if let (Typ::Variant(ra2), Typ::Variant(rb2)) = (ra, rb) {
                            lemma_eqv_rw_ext(s, s2, ra2, rb2, (n - 1) as nat);
                        }
                    }
                }
            },
            (None, _) => {
                lemma_res_none_ext(s, s2, a);
            },
            (_, None) => {
                lemma_res_none_ext(s, s2, b);
            },
        }
    }
}


/// Whether the head shows a constructor the plain fragment leaves to the rest of the unifier.
pub open spec fn outside(t: Ty) -> bool {
    matches!(t, Ty::Rec(..))
}

/// What the result of a function type reads as.
pub open spec fn ret_typ(t: Ty) -> Typ {
    typ_of(*t->Func_1)
}

pub proof fn lemma_args_of(t: Ty, n: nat)
    requires
        t is Func,
        n <= t->Func_0@.len(),
    ensures
        args_of(t, n).len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] args_of(t, n)[i] == typ_of(t->Func_0@[i]),
    decreases n,
{
    if n > 0 {
        lemma_args_of(t, (n - 1) as nat);
    }
}

/// The arguments and result of a function type, and what they read as.
proof fn lemma_func_parts(t: Ty, n: int)
    requires
        t is Func,
        typ_below(typ_of(t), n),
    ensures
        typ_of(t) == Typ::Func(args_of(t, t->Func_0@.len()), Box::new(typ_of(*t->Func_1))),
        args_of(t, t->Func_0@.len()).len() == t->Func_0@.len(),
        forall|i: int|
            0 <= i < t->Func_0@.len() ==> #[trigger] args_of(t, t->Func_0@.len())[i] == typ_of(
                t->Func_0@[i],
            ) && typ_below(typ_of(t->Func_0@[i]), n),
        typ_below(typ_of(*t->Func_1), n),
{
    lemma_args_of(t, t->Func_0@.len());
    assert(typ_of(t) == Typ::Func(args_of(t, t->Func_0@.len()), Box::new(typ_of(*t->Func_1))));
    let xs = args_of(t, t->Func_0@.len());
    assert(typ_below(Typ::Func(xs, Box::new(typ_of(*t->Func_1))), n));
    reveal_with_fuel(typ_below, 2);
    assert forall|i: int|
        0 <= i < t->Func_0@.len() implies #[trigger] typ_below(typ_of(t->Func_0@[i]), n) by {
        assert(xs.len() == t->Func_0@.len());
        let tf = Typ::Func(xs, Box::new(typ_of(*t->Func_1)));
        assert(typ_below(tf, n));
        assert(0 <= i < tf->Func_0.len());
        assert(typ_below(tf->Func_0[i], n));
        assert(typ_below(xs[i], n));
    }
}

proof fn lemma_sound_sym(s: &Store, a: Typ, b: Typ)
    requires
        sound(s, a, b),
    ensures
        sound(s, b, a),
{
    assert forall|n: nat| #[trigger] eqv(s, b, a, n) by {
        lemma_eqv_sym(s, a, b, n);
    }
}

proof fn lemma_sound_ext(s: &Store, s2: &Store, a: Typ, b: Typ)
    requires
        extends(s, s2),
        sound(s, a, b),
    ensures
        sound(s2, a, b),
{
    assert forall|n: nat| #[trigger] eqv(s2, a, b, n) by {
        lemma_eqv_ext(s, s2, a, b, n);
    }
}

proof fn lemma_sound_of_res_eq(s: &Store, a: Typ, b: Typ)
    requires
        res(s, a) == res(s, b),
    ensures
        sound(s, a, b),
{
    assert forall|n: nat| #[trigger] eqv(s, a, b, n) by {
        lemma_eqv_of_res_eq(s, a, b, n);
    }
}

/// Binding the unbound variable `x`, which `a` reads as, to the head `rb` that `b` reads as
/// makes the two read the same.
proof fn lemma_bind_sound(s: &Store, s2: &Store, a: Typ, b: Typ, x: u32, rb: Typ)
    requires
        extends(s, s2),
        res(s, a) == Some(Typ::Var(x)),
        res(s, b) == Some(rb),
        bound(s2, x) == Some(rb),
    ensures
        sound(s2, a, b),
{
    lemma_res_ext(s, s2, a, Typ::Var(x));
    lemma_res_ext(s, s2, b, rb);
    lemma_res_step(s2, x, rb);
    lemma_sound_of_res_eq(s2, a, b);
}

/// Two functions whose arguments and results (the arguments paired the other way round, as
/// the unifier walks them) read the same, read the same.
proof fn lemma_func_sound(
    s: &Store,
    a: Typ,
    b: Typ,
    xs: Seq<Typ>,
    r: Box<Typ>,
    ys: Seq<Typ>,
    q: Box<Typ>,
)
    requires
        res(s, a) == Some(Typ::Func(xs, r)),
        res(s, b) == Some(Typ::Func(ys, q)),
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] sound(s, ys[i], xs[i]),
        sound(s, *r, *q),
    ensures
        sound(s, a, b),
{
    assert forall|n: nat| #[trigger] eqv(s, a, b, n) by {
        reveal_with_fuel(eqv, 2);
        if n > 0 {
            assert forall|i: int|
                0 <= i < xs.len() implies #[trigger] eqv(s, xs[i], ys[i], (n - 1) as nat) by {
                assert(sound(s, xs[i], ys[i])) by {
                    lemma_sound_sym(s, ys[i], xs[i]);
                }
            }
            lemma_args_all(s, xs, ys, (n - 1) as nat);
            assert(eqv(s, *r, *q, (n - 1) as nat));
            assert(eqv_args(s, xs, ys, (n - 1) as nat));
        }
    }
}


proof fn lemma_res_k_step(s: &Store, t: Typ, j: nat)
    ensures
        res_k(s, t, j + 1) == res_k(s, res_k(s, t, j), 1),
    decreases j,
{
    if j > 0 {
        if let Typ::Var(v) = t {
            if let Some(u) = bound(s, v) {
                lemma_res_k_step(s, u, (j - 1) as nat);
            }
        }
    }
}

/// Where a type's chain of bindings ends.
pub enum Head {
    /// The type itself is where it ends.
    Itself,
    Shared(Rc<Ty>),
    /// The walk did not end within `u32::MAX` bindings.
    Lost,
}

/// Follows the substitution from `t` to a constructor or an unbound variable.
pub fn head(s: &Store, t: &Ty) -> (r: Head)
    requires
        s.wf(),
        s.now(),
    ensures
        match r {
            Head::Itself => res(s, typ_of(*t)) == Some(typ_of(*t)),
            Head::Shared(rc) => res(s, typ_of(*t)) == Some(typ_of(*rc)) && typ_below(
                typ_of(*rc),
                s.limit(),
            ),
            Head::Lost => !settles(s, typ_of(*t), u32::MAX as nat),
        },
{
    match t {
        Ty::Var(v) => match s.bound_ty(v) {
            None => {
                proof {
                    lemma_res_of_stuck(s, typ_of(*t));
                }
                Head::Itself
            },
            Some(first) => {
                let mut cur: Rc<Ty> = Rc::clone(first);
                let mut steps: u32 = 0;
                proof {
                    reveal_with_fuel(res_k, 2);
                    assert(typ_of(*t) == Typ::Var(*v));
                }
                while steps < u32::MAX
                    invariant
                        s.wf(),
                        s.now(),
                        res_k(s, typ_of(*t), (steps + 1) as nat) == typ_of(*cur),
                        typ_below(typ_of(*cur), s.limit()),
                        !settles(s, typ_of(*t), steps as nat),
                    decreases u32::MAX - steps,
                {
                    match &*cur {
                        Ty::Var(n) => match s.bound_ty(n) {
                            Some(next) => {
                                proof {
                                    reveal_with_fuel(res_k, 2);
                                    lemma_res_k_step(s, typ_of(*t), (steps + 1) as nat);
                                    assert(typ_of(*cur) == Typ::Var(*n));
                                }
                                cur = Rc::clone(next);
                                steps += 1;
                            },
                            None => {
                                proof {
                                    lemma_res_is(s, typ_of(*t), (steps + 1) as nat);
                                }
                                return Head::Shared(cur);
                            },
                        },
                        _ => {
                            proof {
                                lemma_res_is(s, typ_of(*t), (steps + 1) as nat);
                            }
                            return Head::Shared(cur);
                        },
                    }
                }
                Head::Lost
            },
        },
        _ => {
            proof {
                lemma_res_of_stuck(s, typ_of(*t));
            }
            Head::Itself
        },
    }
}


proof fn lemma_rres_k_step(s: &Store, r: Rw, j: nat)
    ensures
        rres_k(s, r, j + 1) == rres_k(s, rres_k(s, r, j), 1),
    decreases j,
{
    if j > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rres_k_step(s, u, (j - 1) as nat);
            }
        }
    }
}

/// Where a row's chain of row bindings ends.
pub enum RHead {
    /// The row itself is where it ends.
    Itself,
    Shared(Rc<Row>),
    /// The walk did not end within `u32::MAX` bindings.
    Lost,
}

/// Follows the row substitution from `r` to an extension, the empty row or an unbound row
/// variable.
pub fn row_head(s: &Store, r: &Row) -> (res: RHead)
    requires
        s.wf(),
        s.now(),
    ensures
        match res {
            RHead::Itself => rres(s, rw_of(*r)) == Some(rw_of(*r)),
            RHead::Shared(rc) => rres(s, rw_of(*r)) == Some(rw_of(*rc)) && rw_below(
                rw_of(*rc),
                s.limit(),
            ),
            RHead::Lost => true,
        },
{
    match r {
        Row::Var(v) => match s.bound_row(v) {
            None => {
                proof {
                    lemma_rres_of_stuck(s, rw_of(*r));
                }
                RHead::Itself
            },
            Some(first) => {
                let mut cur: Rc<Row> = Rc::clone(first);
                let mut steps: u32 = 0;
                proof {
                    reveal_with_fuel(rres_k, 2);
                    assert(rw_of(*r) == Rw::Var(*v));
                }
                while steps < u32::MAX
                    invariant
                        s.wf(),
                        s.now(),
                        rres_k(s, rw_of(*r), (steps + 1) as nat) == rw_of(*cur),
                        rw_below(rw_of(*cur), s.limit()),
                    decreases u32::MAX - steps,
                {
                    match &*cur {
                        Row::Var(n) => match s.bound_row(n) {
                            Some(next) => {
                                proof {
                                    reveal_with_fuel(rres_k, 2);
                                    lemma_rres_k_step(s, rw_of(*r), (steps + 1) as nat);
                                    assert(rw_of(*cur) == Rw::Var(*n));
                                }
                                cur = Rc::clone(next);
                                steps += 1;
                            },
                            None => {
                                proof {
                                    lemma_rres_is(s, rw_of(*r), (steps + 1) as nat);
                                }
                                return RHead::Shared(cur);
                            },
                        },
                        _ => {
                            proof {
                                lemma_rres_is(s, rw_of(*r), (steps + 1) as nat);
                            }
                            return RHead::Shared(cur);
                        },
                    }
                }
                RHead::Lost
            },
        },
        _ => {
            proof {
                lemma_rres_of_stuck(s, rw_of(*r));
            }
            RHead::Itself
        },
    }
}

/// A copy of `r`, which reads as `r` does.
#[verifier::external_body]
fn copy_row(r: &Row) -> (c: Row)
    ensures
        rw_of(c) == rw_of(*r),
{
    r.clone()
}

/// A row that reads as `r`, with the entry kept.
#[verifier::external_body]
#[allow(clippy::ptr_arg)]
fn kept_entry(label: &String, field: &Ty, method: &Ty, at: &Origin, rest: Row) -> (r: Row)
    ensures
        rw_of(r) == Rw::Ext(
            label@,
            Box::new(typ_of(*field)),
            Box::new(typ_of(*method)),
            Box::new(rw_of(rest)),
        ),
{
    Row::Extend {
        label: label.clone(),
        field: std::sync::Arc::new(field.clone()),
        method: std::sync::Arc::new(method.clone()),
        at: *at,
        rest: std::sync::Arc::new(rest),
    }
}

/// A row that reads as `r`, with the entry of uncertain presence kept.
#[verifier::external_body]
#[allow(clippy::ptr_arg)]
fn kept_maybe(label: &String, pres: TypeVar, field: &Ty, method: &Ty, rest: Row) -> (r: Row)
    ensures
        rw_of(r) == Rw::Maybe(
            label@,
            Box::new(Typ::Var(pres)),
            Box::new(typ_of(*field)),
            Box::new(typ_of(*method)),
            Box::new(rw_of(rest)),
        ),
{
    Row::Maybe {
        label: label.clone(),
        pres,
        field: std::sync::Arc::new(field.clone()),
        method: std::sync::Arc::new(method.clone()),
        rest: std::sync::Arc::new(rest),
    }
}

/// The row a row variable is bound to when `surface` grows it: the new entry's field and flag
/// are the variables `first` and `first + 2`, and what follows is the row variable `first + 1`.
#[verifier::external_body]
#[allow(clippy::ptr_arg)]
fn grown_row(label: &String, first: TypeVar) -> (r: Row)
    requires
        first + 2 < u32::MAX,
    ensures
        rw_of(r) == Rw::Ext(
            label@,
            Box::new(Typ::Var(first)),
            Box::new(Typ::Var((first + 2) as u32)),
            Box::new(Rw::Var((first + 1) as u32)),
        ),
{
    Row::Extend {
        label: label.clone(),
        field: std::sync::Arc::new(Ty::Var(first)),
        method: std::sync::Arc::new(Ty::Var(first + 2)),
        at: Origin::default(),
        rest: std::sync::Arc::new(Row::Var(first + 1)),
    }
}

#[verifier::external_body]
fn var_ty(v: TypeVar) -> (t: Ty)
    ensures
        typ_of(t) == Typ::Var(v),
{
    Ty::Var(v)
}

#[verifier::external_body]
fn var_row(v: TypeVar) -> (r: Row)
    ensures
        rw_of(r) == Rw::Var(v),
{
    Row::Var(v)
}

/// Entries a row walk passes before it hands the rest of the pair to the rest of the unifier,
/// which then starts it afresh.
pub const ROW_SPINE: u32 = 1_024;

/// A copy of `t`, which reads as `t` does.
#[verifier::external_body]
fn copy_ty(t: &Ty) -> (r: Ty)
    ensures
        typ_of(r) == typ_of(*t),
{
    t.clone()
}

/// Nodes an occurs check walks before it gives up, and how deep it recurses. A type that
/// passes the unfolding budget has at most `MAX_UNFOLDED_TERMS` terms and nests at most
/// `MAX_UNFOLDED_DEPTH` deep, so the check never gives up on one that the budget lets through.
pub const OCCURS_WORK: u32 = 32_769;
pub const OCCURS_DEPTH: u32 = 1_537;

proof fn lemma_occ_free_const(s: &Store, g: Tgt, t: Typ)
    requires
        t is Int || t is Float || t is Str || t is Bool || t is Unit || t is Foreign || t is Rec,
    ensures
        occ_free(s, g, t),
{
    lemma_res_of_stuck(s, t);
    reveal_with_fuel(reads, 2);
}

/// What a call of [`unify_plain`] did, beyond the store.
pub struct Run {
    /// No failure was raised.
    pub clean: bool,
    /// Every node the call met was in the plain fragment, so the rest of the unifier was not
    /// called and the substitution only grew.
    pub plain: bool,
    /// A constructor clash or an arity failure was raised.
    pub refuted: bool,
    /// A recursive type was unfolded or met again, or an entry of uncertain presence was
    /// unified. The claims about substitutions (`respects`, `refuted`) leave such a call out:
    /// `apply` treats a recursive type as a constant, which the unfolding does not, and
    /// `req.rs` reads an entry of uncertain presence as the end of its row.
    pub unclaimed: bool,
    /// Why a run that is not plain and not refuted gave up, for statement A's lemma
    /// (`lemma_statement_a`), which assumes each of these away.
    pub gap: Ghost<Gap>,
}

/// The causes of an escape that statement A's lemma takes as hypotheses.
// Constructed only in ghost code, which a normal build erases.
#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub enum Gap {
    /// None: the run is plain, refuted, or outside the fragment.
    None,
    /// Fuel ran out, a head was `Lost`, a budget was spent (`within_budget`, a spine, a walk's
    /// work or depth).
    Limit,
    /// The occurs check hit: the pair needs a type that contains itself.
    Cycle,
    /// `Ordered` refused a type its reading as `Any` lets through (D5).
    Ordered,
    /// The run met an entry of uncertain presence, whose claims are V3c's (#1021).
    Maybe,
    /// The mirrored order against a row that ends in an open row variable (V4b).
    Mirror,
    /// An arm not yet moved into the plain fragment or refuted at its site.
    Open,
    /// A part of the run met a store or a pair outside the fragment. No run that starts inside
    /// the fragment has it: every plain step keeps `frag_store`.
    Left,
}

/// A run that is not plain was refuted, or gave up for a reason in its `gap`.
pub open spec fn excused(r: Run) -> bool {
    r.plain || (r.refuted && !r.unclaimed) || r.gap@ != Gap::None
}

/// The gap of a run whose first part that is not plain is `c`, when `lost` says an earlier part
/// was unclaimed: a refutation of `c` then claims nothing for the whole.
pub open spec fn gap_after(lost: bool, c: Run) -> Gap {
    if c.plain {
        Gap::None
    } else if c.gap@ != Gap::None {
        c.gap@
    } else if !(c.refuted && !c.unclaimed) {
        Gap::Left
    } else if lost {
        Gap::Maybe
    } else {
        Gap::None
    }
}

/// What [`Outside::assume`] did with a pair of recursive types.
pub enum Assume {
    /// The two are the same type.
    Same,
    /// The set of assumed pairs is full.
    TooMany,
    /// The pair was in the set already.
    Hit,
    /// The pair was new, and is in the set now.
    New,
}

/// What the rest of the unifier does for [`unify_plain`]: the budget, the
/// failures it raises and the nodes outside the plain fragment.
pub trait Outside {
    /// The pairs of types the unifier is unifying or has unified, within one top-level unify,
    /// as the types they read as.
    open spec fn assumed(&self) -> Set<(Typ, Typ)> {
        Set::empty()
    }

    /// Whether `ty` is small enough to bind a variable to.
    fn within_budget(&mut self, store: &mut Store, ty: &Ty) -> bool
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Called just before `var` is bound to `ty`, which it does not change: where the rest of the
    /// unifier holds that no variable a scheme quantifies is bound any way the environment
    /// index does not allow for.
    fn binding(&mut self, store: &Store, var: TypeVar, ty: &Ty)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Called just before the row variable `var` is bound, which it does not change.
    fn row_binding(&mut self, var: TypeVar)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Notes that `var` was bound to a type.
    fn note_bound(&mut self, var: TypeVar)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Reports a spent budget.
    fn too_complex(&mut self, store: &mut Store)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of two constructors that differ.
    fn clash(&mut self, store: &mut Store, a: &Ty, b: &Ty)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of a scalar kind (`Literal` or `Ordered`) asked of the type `t`, which
    /// is not a number: the variable keeps its kinds and stays unbound.
    fn not_number(&mut self, store: &mut Store, t: &Ty, found_is_number: bool)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of two method flags that are different constants.
    fn method_flag(&mut self, store: &mut Store, label: &str)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of two functions that take different numbers of arguments.
    fn arity(&mut self, store: &mut Store, a: &Ty, b: &Ty)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of `label`, an entry of the open side `a`, which the closed row `b`
    /// does not have (`UnifyFailure::Unexpected`). `variant` says which kind of row the two are.
    fn unexpected_label(&mut self, store: &mut Store, label: &str, a: &Row, b: &Row, variant: bool)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of `label`, an entry of `b` that the closed row `a` does not have
    /// (`UnifyFailure::Missing`).
    fn missing_label(&mut self, store: &mut Store, label: &str, a: &Row, b: &Row, variant: bool)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Whether `row` is small enough to bind a row variable to.
    fn within_row_budget(&mut self, store: &mut Store, row: &Row) -> bool
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Notes that `surface` grew the row variable `grown`, taking the ids `first` to `first + 2`.
    fn surfaced(&mut self, grown: TypeVar, first: TypeVar)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Notes that a pair of records was unified, and whether the plain fragment kept all of it.
    fn note_rows(&mut self, plain: bool)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Whether no substitution makes the two field types equal (`Unifier::fields_clash`). Soundness
    /// does not depend on the answer: it decides only whether the entries are settled as absent.
    fn fields_clash(&mut self, store: &mut Store, a: &Ty, b: &Ty) -> bool
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Records that the entries labeled `label` were decided absent because their fields clash.
    fn forced_absent(&mut self, store: &mut Store, label: &str, a: &Ty, b: &Ty)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Marks where the failures of one record entry's field start.
    fn entry_start(&mut self) -> usize
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Notes, on the failures raised since `start`, where the entry was written.
    fn entry_done(&mut self, start: usize, a: &Origin, b: &Origin)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Looks `(a, b)` up among the assumed pairs: whether the two are the same type, the set is
    /// full, the pair is there, or it was new and is there now.
    fn assume(&mut self, a: &Ty, b: &Ty) -> (r: Assume)
        ensures
            match r {
                Assume::Same => typ_of(*a) == typ_of(*b) && final(self).assumed() == old(
                    self,
                ).assumed(),
                Assume::TooMany => final(self).assumed() == old(self).assumed(),
                Assume::Hit => old(self).assumed().contains((typ_of(*a), typ_of(*b)))
                    && final(self).assumed() == old(self).assumed(),
                Assume::New => !old(self).assumed().contains((typ_of(*a), typ_of(*b)))
                    && final(self).assumed() == old(self).assumed().insert(
                    (typ_of(*a), typ_of(*b)),
                ),
            },
    ;

    /// Unifies a pair of record rows the plain fragment does not cover, by the rest of the
    /// unifier, from this pair on. It may write any table, and leaves the store well formed. A
    /// store with `lacks_kept` still has it (trusted: see the README).
    fn escape_row(&mut self, store: &mut Store, a: &Row, b: &Row, variant: bool)
        requires
            old(store).wf(),
            old(store).now(),
            rw_below(rw_of(*a), old(store).limit()),
            rw_below(rw_of(*b), old(store).limit()),
        ensures
            final(store).wf(),
            final(store).now(),
            final(store).limit() >= old(store).limit(),
            lacks_kept(&*old(store)) ==> lacks_kept(&*final(store)),
    ;

    /// Unifies a pair the plain fragment does not cover, by the rest of the unifier. It may
    /// write any table, and leaves the store well formed. A store with `lacks_kept` still has it
    /// (trusted: see the README).
    fn escape(&mut self, store: &mut Store, a: &Ty, b: &Ty)
        requires
            old(store).wf(),
            old(store).now(),
            typ_below(typ_of(*a), old(store).limit()),
            typ_below(typ_of(*b), old(store).limit()),
        ensures
            final(store).wf(),
            final(store).now(),
            final(store).limit() >= old(store).limit(),
            lacks_kept(&*old(store)) ==> lacks_kept(&*final(store)),
    ;
}

/// Every type variable bound between `old` and `new` had sort `Any` in `old`, and so did every
/// row variable. A row variable may have had a lacks set: the row it was bound to has none of
/// those labels (checked in `lack_tail`), which `respects` carries to substitutions.
pub open spec fn binds_only_any(old: &Store, new: &Store) -> bool {
    &&& forall|v: u32| #![trigger bound(new, v)]
        bound(old, v) is None && bound(new, v) is Some ==> old.sort_at(v, u32::MAX) == Sort::Any
    &&& forall|v: u32| #![trigger rbound(new, v)]
        rbound(old, v) is None && rbound(new, v) is Some ==> old.row_sort_at(v, u32::MAX)
            == Sort::Any
}

/// Every label a row variable lacks in `old` it still lacks in `new`.
pub open spec fn lacks_grow(old: &Store, new: &Store) -> bool {
    forall|v: u32, l: Seq<char>| #![trigger new.lacks_at(v, u32::MAX, l)]
        old.lacks_at(v, u32::MAX, l) ==> new.lacks_at(v, u32::MAX, l)
}

/// The row has no entry labeled `l` and ends in `Empty` (`rlacks` of `Goat_ott.v` under `d_any`,
/// where a row variable lacks nothing, as `KR D d_any` reads the image of a substitution). A row
/// variable's lacks set in the store is not consulted: a substitution's image that ends in a row
/// variable keeps the entries `kr_all` keeps. `s` is unused.
pub open spec fn rl(s: &Store, r: Rw, l: Seq<char>) -> bool
    decreases r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(_) => false,
        Rw::Ext(l2, _, _, rest) => l != l2 && rl(s, *rest, l),
        Rw::Maybe(l2, p, _, _, rest) => if l != l2 {
            rl(s, *rest, l)
        } else {
            *p == Typ::Bool && rlacks_t(*rest, l)
        },
    }
}

proof fn lemma_rl_mono(s: &Store, s2: &Store, r: Rw, l: Seq<char>)
    requires
        lacks_grow(s, s2),
        rl(s, r, l),
    ensures
        rl(s2, r, l),
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => lemma_rl_mono(s, s2, *rest, l),
        Rw::Maybe(l2, _, _, _, rest) => if l != l2 {
            lemma_rl_mono(s, s2, *rest, l)
        },
        _ => {},
    }
}

proof fn lemma_rl_cols(s: &Store, r: Rw, l: Seq<char>)
    ensures
        rl(s, r, l) <==> (rcols(r, l).len() == 0 && rl(s, rtail(r), l)),
    decreases r,
{
    match r {
        Rw::Ext(l2, t, m, rest) => {
            lemma_rl_cols(s, *rest, l);
            if l2 == l {
                assert(rcols(r, l) == seq![(Typ::Unit, *t, *m)].add(rcols(*rest, l)));
            }
        },
        Rw::Maybe(_, _, _, _, rest) => lemma_rl_cols(s, *rest, l),
        _ => {},
    }
}

/// Rows related up to reordering lack the same labels.
proof fn lemma_rl_kr(s: &Store, ra: Rw, rb: Rw, l: Seq<char>)
    requires
        kr_all(ra, rb),
    ensures
        rl(s, ra, l) == rl(s, rb, l),
{
    assert(rperm(kt_eq(0), ra, rb));
    assert(cols_rel(kt_eq(0), rcols(ra, l), rcols(rb, l)));
    lemma_rl_cols(s, ra, l);
    lemma_rl_cols(s, rb, l);
}

/// `r`, read through the row bindings and with its absent entries dropped, has no entry labeled
/// `l` and ends in `Empty` or in an unbound row variable that lacks `l`. `n` bounds the bindings
/// followed.
pub open spec fn rl_rd(s: &Store, r: Rw, l: Seq<char>, n: nat) -> bool
    decreases n, r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(w) => match rbound(s, w) {
            Some(b) => n > 0 && rl_rd(s, b, l, (n - 1) as nat),
            None => s.lacks_at(w, u32::MAX, l),
        },
        Rw::Ext(l2, _, _, rest) => l != l2 && rl_rd(s, *rest, l, n),
        Rw::Maybe(l2, _, _, _, rest) => (l != l2 || gone(s, r)) && rl_rd(s, *rest, l, n),
    }
}

pub open spec fn rl_ex(s: &Store, r: Rw, l: Seq<char>) -> bool {
    exists|n: nat| rl_rd(s, r, l, n)
}

/// `r`, read through the row bindings and with its absent entries dropped, is `Empty`.
pub open spec fn closed_rd(s: &Store, r: Rw, n: nat) -> bool
    decreases n, r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(w) => match rbound(s, w) {
            Some(b) => n > 0 && closed_rd(s, b, (n - 1) as nat),
            None => false,
        },
        Rw::Ext(..) => false,
        Rw::Maybe(_, _, _, _, rest) => gone(s, r) && closed_rd(s, *rest, n),
    }
}

pub open spec fn closed_ex(s: &Store, r: Rw) -> bool {
    exists|n: nat| closed_rd(s, r, n)
}

/// A row variable's binding lacks every label the variable lacks (`absent_lacks` of the README):
/// `lack_tail` checks it when a row variable is bound, and passes the labels on to the variable
/// the row ends in.
pub open spec fn lacks_kept(s: &Store) -> bool {
    forall|v: u32, l: Seq<char>|
        #![trigger s.lacks_at(v, u32::MAX, l)]
        s.lacks_at(v, u32::MAX, l) && rbound(s, v) is Some ==> rl_ex(s, rbound(s, v)->Some_0, l)
}

/// Every row variable bound between `s` and `s2` that lacked `l` in `s` is bound to a row that
/// lacks `l` in `s2`.
pub open spec fn rebind_keeps(s: &Store, s2: &Store) -> bool {
    forall|w: u32, l: Seq<char>|
        #![trigger s.lacks_at(w, u32::MAX, l)]
        s.lacks_at(w, u32::MAX, l) && rbound(s, w) is None && rbound(s2, w) is Some ==> rl_ex(
            s2,
            rbound(s2, w)->Some_0,
            l,
        )
}

proof fn lemma_closed_rl(s: &Store, r: Rw, l: Seq<char>, n: nat)
    requires
        closed_rd(s, r, n),
    ensures
        rl_rd(s, r, l, n),
    decreases n, r,
{
    match r {
        Rw::Var(w) => {
            if let Some(b) = rbound(s, w) {
                lemma_closed_rl(s, b, l, (n - 1) as nat);
            }
        },
        Rw::Maybe(_, _, _, _, rest) => lemma_closed_rl(s, *rest, l, n),
        _ => {},
    }
}

proof fn lemma_closed_rres_k(s: &Store, s2: &Store, r: Rw, k: nat, n: nat)
    requires
        extends(s, s2),
        rsettles(s, r, k),
        closed_rd(s2, rres_k(s, r, k), n),
    ensures
        closed_ex(s2, r),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_closed_rres_k(s, s2, u, (k - 1) as nat, n);
                let m = choose|m: nat| closed_rd(s2, u, m);
                assert(rbound(s2, v) == Some(u));
                assert(closed_rd(s2, r, m + 1));
            }
        }
    }
}

/// A row that reads as `t` in `s` reads as closed in a store that extends `s` and reads `t` as
/// closed.
proof fn lemma_closed_of_rres(s: &Store, s2: &Store, r: Rw, t: Rw, n: nat)
    requires
        extends(s, s2),
        rres(s, r) == Some(t),
        closed_rd(s2, t, n),
    ensures
        closed_ex(s2, r),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    lemma_closed_rres_k(s, s2, r, k, n);
}

/// A row that lacks `l` in `s` lacks it in a store that binds more row variables, as long as each
/// newly bound variable that lacked `l` is bound to a row that lacks it (`rebind_keeps`).
proof fn lemma_rl_persist(s: &Store, s2: &Store, r: Rw, l: Seq<char>, n: nat)
    requires
        extends(s, s2),
        lacks_grow(s, s2),
        rebind_keeps(s, s2),
        rl_rd(s, r, l, n),
    ensures
        rl_ex(s2, r, l),
    decreases n, r,
{
    match r {
        Rw::Empty => {
            assert(rl_rd(s2, r, l, 0));
        },
        Rw::Var(w) => match rbound(s, w) {
            Some(b) => {
                lemma_rl_persist(s, s2, b, l, (n - 1) as nat);
                let m = choose|m: nat| rl_rd(s2, b, l, m);
                assert(rbound(s2, w) == Some(b));
                assert(rl_rd(s2, r, l, m + 1));
            },
            None => {
                assert(s2.lacks_at(w, u32::MAX, l));
                match rbound(s2, w) {
                    Some(b2) => {
                        let m = choose|m: nat| rl_rd(s2, b2, l, m);
                        assert(rl_rd(s2, r, l, m + 1));
                    },
                    None => {
                        assert(rl_rd(s2, r, l, 0));
                    },
                }
            },
        },
        Rw::Ext(_, _, _, rest) => {
            lemma_rl_persist(s, s2, *rest, l, n);
            let m = choose|m: nat| rl_rd(s2, *rest, l, m);
            assert(rl_rd(s2, r, l, m));
        },
        Rw::Maybe(_, _, _, _, rest) => {
            lemma_rl_persist(s, s2, *rest, l, n);
            let m = choose|m: nat| rl_rd(s2, *rest, l, m);
            if gone(s, r) {
                lemma_gone_ext(s, s2, r);
            }
            assert(rl_rd(s2, r, l, m));
        },
    }
}

/// A step that binds no row variable and gives no bound row variable a label keeps `lacks_kept`.
/// A store that lacks at least what `s` did and keeps `lacks_kept` binds each variable that lacked
/// `l` to a row that lacks it.
proof fn lemma_rebind_keeps_of_kept(s: &Store, s2: &Store)
    requires
        lacks_grow(s, s2),
        lacks_kept(s2),
    ensures
        rebind_keeps(s, s2),
{
    assert forall|w: u32, l: Seq<char>| #![trigger s.lacks_at(w, u32::MAX, l)]
        s.lacks_at(w, u32::MAX, l) && rbound(s, w) is None && rbound(s2, w) is Some implies rl_ex(
        s2,
        rbound(s2, w)->Some_0,
        l,
    ) by {
        assert(s2.lacks_at(w, u32::MAX, l));
    }
}

/// A row that lacks `l` still does after any step that keeps what the variables lacked.
proof fn lemma_rl_stays(s: &Store, s2: &Store, r: Rw, l: Seq<char>)
    requires
        extends(s, s2),
        lacks_grow(s, s2),
        lacks_kept(s2),
        rl_ex(s, r, l),
    ensures
        rl_ex(s2, r, l),
{
    lemma_rebind_keeps_of_kept(s, s2);
    let n = choose|n: nat| rl_rd(s, r, l, n);
    lemma_rl_persist(s, s2, r, l, n);
}

/// The bindings stay well formed through a step that binds well formed rows.
proof fn lemma_binds_wf_step(s: &Store, s2: &Store)
    requires
        binds_wf(s),
        extends(s, s2),
        lacks_grow(s, s2),
        rebind_keeps(s, s2),
        rebind_wf(s, s2),
    ensures
        binds_wf(s2),
{
    assert forall|v: u32| #![trigger rbound(s2, v)]
        rbound(s2, v) is Some implies rows_wf(s2, rbound(s2, v)->Some_0) by {
        if rbound(s, v) is Some {
            assert(rbound(s2, v) == rbound(s, v));
            let n = choose|n: nat| rwf_rd(s, rbound(s, v)->Some_0, n);
            lemma_rwf_persist(s, s2, rbound(s, v)->Some_0, n);
        }
    }
}

proof fn lemma_rl_rres_down(s: &Store, r: Rw, l: Seq<char>, k: nat, n: nat)
    requires
        rsettles(s, r, k),
        rl_rd(s, r, l, n),
    ensures
        rl_ex(s, rres_k(s, r, k), l),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rl_rres_down(s, u, l, (k - 1) as nat, (n - 1) as nat);
            } else {
                assert(rl_rd(s, rres_k(s, r, k), l, n));
            }
        } else {
            assert(rl_rd(s, rres_k(s, r, k), l, n));
        }
    } else {
        assert(rl_rd(s, rres_k(s, r, k), l, n));
    }
}

/// What a row reads as lacks `l` when the row does.
proof fn lemma_rl_to_rres(s: &Store, r: Rw, t: Rw, l: Seq<char>)
    requires
        rres(s, r) == Some(t),
        rl_ex(s, r, l),
    ensures
        rl_ex(s, t, l),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    let n = choose|n: nat| rl_rd(s, r, l, n);
    lemma_rl_rres_down(s, r, l, k, n);
}

proof fn lemma_rwf_rres_down(s: &Store, r: Rw, k: nat, n: nat)
    requires
        rsettles(s, r, k),
        rwf_rd(s, r, n),
    ensures
        rows_wf(s, rres_k(s, r, k)),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rwf_rres_down(s, u, (k - 1) as nat, (n - 1) as nat);
            } else {
                assert(rwf_rd(s, rres_k(s, r, k), n));
            }
        } else {
            assert(rwf_rd(s, rres_k(s, r, k), n));
        }
    } else {
        assert(rwf_rd(s, rres_k(s, r, k), n));
    }
}

/// What a row reads as is well formed when the row is.
proof fn lemma_rwf_to_rres(s: &Store, r: Rw, t: Rw)
    requires
        rres(s, r) == Some(t),
        rows_wf(s, r),
    ensures
        rows_wf(s, t),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    let n = choose|n: nat| rwf_rd(s, r, n);
    lemma_rwf_rres_down(s, r, k, n);
}

/// A row that is well formed stays so through a step that keeps the invariants.
proof fn lemma_rows_wf_good(s: &Store, s2: &Store, r: Rw)
    requires
        rows_wf(s, r),
        good(s, s2),
        lacks_kept(s2),
        rebind_wf(s, s2),
    ensures
        rows_wf(s2, r),
{
    lemma_rebind_keeps_of_kept(s, s2);
    let n = choose|n: nat| rwf_rd(s, r, n);
    lemma_rwf_persist(s, s2, r, n);
}

/// In a row that is well formed, the entry at the head that reads as absent has a row behind it that
/// lacks its label, in any store a step later that keeps the invariants. This is `req_abs` for
/// every entry that reads a presence variable `unify_absent` or `settle_absent` bound.
proof fn lemma_wf_gone_lacks(s: &Store, s2: &Store, r: Rw, h: Rw)
    requires
        rows_wf(s, r),
        good(s, s2),
        lacks_kept(s2),
        rebind_wf(s, s2),
        rres(s, r) == Some(h),
        h is Maybe,
        gone(s2, h),
    ensures
        rl_ex(s2, rest_of(h), h->Maybe_0),
{
    lemma_rwf_to_rres(s, r, h);
    reveal_with_fuel(rwf_rd, 2);
    let n = choose|n: nat| rwf_rd(s, h, n);
    assert(rl_ex(s, rest_of(h), h->Maybe_0));
    lemma_rl_stays(s, s2, rest_of(h), h->Maybe_0);
}

proof fn lemma_rl_rres_k(s: &Store, r: Rw, l: Seq<char>, k: nat, n: nat)
    requires
        rsettles(s, r, k),
        rl_rd(s, rres_k(s, r, k), l, n),
    ensures
        rl_ex(s, r, l),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rl_rres_k(s, u, l, (k - 1) as nat, n);
                let m = choose|m: nat| rl_rd(s, u, l, m);
                assert(rl_rd(s, r, l, m + 1));
            }
        }
    }
}

/// A row that reads as `t` lacks `l` when `t` does.
proof fn lemma_rl_of_rres(s: &Store, r: Rw, t: Rw, l: Seq<char>, n: nat)
    requires
        rres(s, r) == Some(t),
        rl_rd(s, t, l, n),
    ensures
        rl_ex(s, r, l),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    lemma_rl_rres_k(s, r, l, k, n);
}

proof fn lemma_kept_nobind(s0: &Store, s1: &Store)
    requires
        lacks_kept(s0),
        extends(s0, s1),
        lacks_grow(s0, s1),
        forall|v: u32| #[trigger] rbound(s1, v) == rbound(s0, v),
        forall|v: u32, l: Seq<char>|
            #[trigger] s1.lacks_at(v, u32::MAX, l) && !s0.lacks_at(v, u32::MAX, l) ==> rbound(
                s0,
                v,
            ) is None,
    ensures
        lacks_kept(s1),
{
    assert forall|v: u32, l: Seq<char>| #![trigger s1.lacks_at(v, u32::MAX, l)]
        s1.lacks_at(v, u32::MAX, l) && rbound(s1, v) is Some implies rl_ex(
        s1,
        rbound(s1, v)->Some_0,
        l,
    ) by {
        assert(s0.lacks_at(v, u32::MAX, l));
        let n = choose|n: nat| rl_rd(s0, rbound(s0, v)->Some_0, l, n);
        lemma_rl_persist(s0, s1, rbound(s0, v)->Some_0, l, n);
    }
}

/// Every entry of the row `r`, read through the row bindings, has a row behind it that lacks its
/// label (`rlacks` in the calculus's well-formed rows; an entry that reads absent is dropped by
/// `eqv_rw`, and this is what makes that drop `req_abs`). It is a claim about the spine of `r`: a
/// record in a field is a row of its own.
pub open spec fn rwf_rd(s: &Store, r: Rw, n: nat) -> bool
    decreases n, r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(w) => match rbound(s, w) {
            Some(b) => n > 0 && rwf_rd(s, b, (n - 1) as nat),
            None => true,
        },
        Rw::Ext(l, _, _, rest) => rl_ex(s, *rest, l) && rwf_rd(s, *rest, n),
        Rw::Maybe(l, _, _, _, rest) => rl_ex(s, *rest, l) && rwf_rd(s, *rest, n),
    }
}

pub open spec fn rows_wf(s: &Store, r: Rw) -> bool {
    exists|n: nat| rwf_rd(s, r, n)
}

/// Every row variable that is bound is bound to a row that is well formed.
pub open spec fn binds_wf(s: &Store) -> bool {
    forall|v: u32| #![trigger rbound(s, v)] rbound(s, v) is Some ==> rows_wf(s, rbound(s, v)->Some_0)
}

/// Every row variable bound between `s` and `s2` is bound to a well formed row.
pub open spec fn rebind_wf(s: &Store, s2: &Store) -> bool {
    forall|w: u32|
        #![trigger rbound(s2, w)]
        rbound(s, w) is None && rbound(s2, w) is Some ==> rows_wf(s2, rbound(s2, w)->Some_0)
}

/// A row that is well formed stays so in a store that binds more row variables, when each one it
/// binds is bound to a well formed row (`rebind_wf`) and lacks what it lacked (`rebind_keeps`).
proof fn lemma_rwf_persist(s: &Store, s2: &Store, r: Rw, n: nat)
    requires
        extends(s, s2),
        lacks_grow(s, s2),
        rebind_keeps(s, s2),
        rebind_wf(s, s2),
        rwf_rd(s, r, n),
    ensures
        rows_wf(s2, r),
    decreases n, r,
{
    match r {
        Rw::Empty => {
            assert(rwf_rd(s2, r, 0));
        },
        Rw::Var(w) => match rbound(s, w) {
            Some(b) => {
                lemma_rwf_persist(s, s2, b, (n - 1) as nat);
                let m = choose|m: nat| rwf_rd(s2, b, m);
                assert(rbound(s2, w) == Some(b));
                assert(rwf_rd(s2, r, m + 1));
            },
            None => match rbound(s2, w) {
                Some(b2) => {
                    let m = choose|m: nat| rwf_rd(s2, b2, m);
                    assert(rwf_rd(s2, r, m + 1));
                },
                None => {
                    assert(rwf_rd(s2, r, 0));
                },
            },
        },
        Rw::Ext(l, _, _, rest) => {
            let k = choose|k: nat| rl_rd(s, *rest, l, k);
            lemma_rl_persist(s, s2, *rest, l, k);
            lemma_rwf_persist(s, s2, *rest, n);
            let m = choose|m: nat| rwf_rd(s2, *rest, m);
            assert(rwf_rd(s2, r, m));
        },
        Rw::Maybe(l, _, _, _, rest) => {
            let k = choose|k: nat| rl_rd(s, *rest, l, k);
            lemma_rl_persist(s, s2, *rest, l, k);
            lemma_rwf_persist(s, s2, *rest, n);
            let m = choose|m: nat| rwf_rd(s2, *rest, m);
            assert(rwf_rd(s2, r, m));
        },
    }
}

/// A step that writes neither the row bindings nor the lacks sets keeps `lacks_kept`.
proof fn lemma_kept_same_rows(s0: &Store, s1: &Store)
    requires
        lacks_kept(s0),
        extends(s0, s1),
        s0.row_subst == s1.row_subst,
        s0.lacks == s1.lacks,
    ensures
        lacks_kept(s1),
{
    s0.lemma_row_at_follows_row_subst(s1);
    lemma_lacks_same_grow(s0, s1);
    s0.lemma_lacks_at_follows_lacks(s1);
    lemma_kept_nobind(s0, s1);
}

/// A step that binds the row variable `x`, and gives labels only to variables unbound before,
/// keeps `lacks_kept` when the row `x` is bound to lacks every label `x` lacks afterwards.
proof fn lemma_kept_bind(s0: &Store, s1: &Store, x: u32)
    requires
        lacks_kept(s0),
        rbound(s0, x) is None,
        rbound(s1, x) is Some,
        forall|v: u32| v != x ==> #[trigger] rbound(s1, v) == rbound(s0, v),
        extends(s0, s1),
        lacks_grow(s0, s1),
        forall|v: u32, l: Seq<char>|
            #[trigger] s1.lacks_at(v, u32::MAX, l) && !s0.lacks_at(v, u32::MAX, l) ==> rbound(
                s0,
                v,
            ) is None,
        forall|l: Seq<char>|
            #[trigger] s1.lacks_at(x, u32::MAX, l) ==> rl_ex(s1, rbound(s1, x)->Some_0, l),
    ensures
        lacks_kept(s1),
{
    assert forall|w: u32, l: Seq<char>| #![trigger s0.lacks_at(w, u32::MAX, l)]
        s0.lacks_at(w, u32::MAX, l) && rbound(s0, w) is None && rbound(s1, w) is Some implies rl_ex(
        s1,
        rbound(s1, w)->Some_0,
        l,
    ) by {
        if w != x {
            assert(rbound(s1, w) == rbound(s0, w));
        }
        assert(s1.lacks_at(w, u32::MAX, l));
    }
    assert(rebind_keeps(s0, s1));
    assert forall|v: u32, l: Seq<char>| #![trigger s1.lacks_at(v, u32::MAX, l)]
        s1.lacks_at(v, u32::MAX, l) && rbound(s1, v) is Some implies rl_ex(
        s1,
        rbound(s1, v)->Some_0,
        l,
    ) by {
        if v != x {
            assert(s0.lacks_at(v, u32::MAX, l));
            let n = choose|n: nat| rl_rd(s0, rbound(s0, v)->Some_0, l, n);
            lemma_rl_persist(s0, s1, rbound(s0, v)->Some_0, l, n);
        }
    }
}

proof fn lemma_extends_trans(a: &Store, b: &Store, c: &Store)
    requires
        extends(a, b),
        extends(b, c),
    ensures
        extends(a, c),
{
}

proof fn lemma_extends_refl(a: &Store)
    ensures
        extends(a, a),
{
}


/// A substitution in the calculus: what each type variable stands for, as a type, and what
/// each row variable stands for, as a row.
#[cfg(verus_keep_ghost)]
pub struct Sub {
    pub ty: spec_fn(u32) -> Typ,
    pub row: spec_fn(u32) -> Rw,
    pub tsort: spec_fn(u32) -> Sort,
    pub rsort: spec_fn(u32) -> Sort,
}

#[cfg(verus_keep_ghost)]
pub type Subst = Sub;

/// `t` with every variable replaced as `sg` says. A record, a variant or a recursive type is
/// left as it is: the plain fragment never looks inside one.
pub open spec fn apply(sg: Subst, t: Typ) -> Typ
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => (sg.ty)(v),
        Typ::Func(xs, r) => Typ::Func(
            Seq::new(
                xs.len(),
                |i: int| if 0 <= i < xs.len() {
                    apply(sg, xs[i])
                } else {
                    Typ::Unit
                },
            ),
            Box::new(apply(sg, *r)),
        ),
        Typ::Record(r) => Typ::Record(apply_rw(sg, r)),
        Typ::Variant(r) => Typ::Variant(apply_rw(sg, r)),
        _ => t,
    }
}

/// A row with `sg` applied to its fields and to its row variable, which becomes the row `sg`
/// gives it.
pub open spec fn apply_rw(sg: Subst, r: Rw) -> Rw
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(l, t, m, rest) => Rw::Ext(
            l,
            Box::new(apply(sg, *t)),
            Box::new(apply(sg, *m)),
            Box::new(apply_rw(sg, *rest)),
        ),
        Rw::Maybe(l, p, t, m, rest) => Rw::Maybe(
            l,
            Box::new(apply(sg, *p)),
            Box::new(apply(sg, *t)),
            Box::new(apply(sg, *m)),
            Box::new(apply_rw(sg, *rest)),
        ),
        Rw::Var(v) => (sg.row)(v),
        Rw::Empty => r,
    }
}

/// `sg` makes the two rows the same up to `req` (`kr_all`).
pub open spec fn unifies_rw(sg: Subst, ra: Rw, rb: Rw) -> bool {
    kr_all(apply_rw(sg, ra), apply_rw(sg, rb))
}

/// `sg` makes `a` and `b` the same type up to `req` (`kall`) in the rows of records and
/// variants, wherever they sit.
pub open spec fn unifies(sg: Subst, a: Typ, b: Typ) -> bool {
    kall(apply(sg, a), apply(sg, b))
}

/// No entry of the row has its label in what follows it, and none is followed by a row variable
/// that does not lack its label (`rwf` of the kinding of rows in `GoatDefs.v`).
pub open spec fn rwf(s: &Store, r: Rw) -> bool
    decreases r,
{
    match r {
        Rw::Ext(l, _, _, rest) => rl(s, *rest, l) && rwf(s, *rest),
        Rw::Maybe(l, _, _, _, rest) => rl(s, *rest, l) && rwf(s, *rest),
        _ => true,
    }
}

/// `sg` extends the store's substitution (each bound variable stands for what its binding
/// stands for, up to `req`), gives each row variable a well-kinded row (`rwf`) that lacks the
/// labels the variable lacks, and gives each variable an image of the sort the store gives it.
pub open spec fn respects(sg: Subst, s: &Store) -> bool {
    &&& forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
        bound(s, v) == Some(u) ==> kall((sg.ty)(v), apply(sg, u))
    &&& forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
        rbound(s, v) == Some(u) ==> kr_all((sg.row)(v), apply_rw(sg, u))
    &&& forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
        s.lacks_at(v, u32::MAX, l) ==> rl(s, (sg.row)(v), l)
    &&& forall|v: u32| #![trigger rwf(s, (sg.row)(v))] rwf(s, (sg.row)(v))
    &&& sorted_by(sg, s)
}

/// `psA` of `GoatUnifySpec.v`: the presence of every entry of `t`, under `sg`, is `Unit` or
/// `Bool`. Presences are compared with `==`, which is `teq` on `Unit` and `Bool`. The calculus's
/// arrows take one argument and its entries carry no method flag, so a flag is not asked about,
/// and a variant's row is read as a record's.
pub open spec fn ps_a(sg: Subst, t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => ps_args(sg, t, 0) && ps_a(sg, *r),
        Typ::Record(r) => psr_a(sg, r),
        Typ::Variant(r) => psr_a(sg, r),
        _ => true,
    }
}

pub open spec fn psr_a(sg: Subst, r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => ps_a(sg, *t) && psr_a(sg, *rest),
        Rw::Maybe(_, p, t, _, rest) => {
            &&& apply(sg, *p) == Typ::Unit || apply(sg, *p) == Typ::Bool
            &&& ps_a(sg, *t)
            &&& psr_a(sg, *rest)
        },
        _ => true,
    }
}

/// `rlacksD D l r` of `GoatDefs.v`, with the lacks set of a row variable read from the store: an
/// entry of `r` labeled `l` is absent with the same property behind it, and `r` ends in `Empty`
/// or in a row variable that lacks `l`.
pub open spec fn rl_d(s: &Store, r: Rw, l: Seq<char>) -> bool
    decreases r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(w) => s.lacks_at(w, u32::MAX, l),
        Rw::Ext(l2, _, _, rest) => l != l2 && rl_d(s, *rest, l),
        Rw::Maybe(l2, p, _, _, rest) => if l != l2 {
            rl_d(s, *rest, l)
        } else {
            *p == Typ::Bool && rl_d(s, *rest, l)
        },
    }
}

/// `ldT D Sg t` of `GoatUnifySpec.v`: every entry `sg` makes absent has a rest that lacks its
/// label (the side condition of `req_abs`), the lack read from the store as `D` gives it.
pub open spec fn ld_t(s: &Store, sg: Subst, t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => ld_args(s, sg, t, 0) && ld_t(s, sg, *r),
        Typ::Record(r) => ldr_d(s, sg, r),
        Typ::Variant(r) => ldr_d(s, sg, r),
        _ => true,
    }
}

pub open spec fn ldr_d(s: &Store, sg: Subst, r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => ld_t(s, sg, *t) && ldr_d(s, sg, *rest),
        Rw::Maybe(l, p, t, _, rest) => {
            &&& apply(sg, *p) == Typ::Bool ==> rl_d(s, *rest, l)
            &&& ld_t(s, sg, *t)
            &&& ldr_d(s, sg, *rest)
        },
        _ => true,
    }
}

/// `af d_any Sg t` of `GoatUnifySpec.v`: the field of an entry `sg` makes absent satisfies `Eq`,
/// the most a row's kind asks in the fragment, at the sorts `sg` gives its variables.
pub open spec fn af_t(sg: Subst, t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => af_args(sg, t, 0) && af_t(sg, *r),
        Typ::Record(r) => afr_t(sg, r),
        Typ::Variant(r) => afr_t(sg, r),
        _ => true,
    }
}

pub open spec fn afr_t(sg: Subst, r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => af_t(sg, *t) && afr_t(sg, *rest),
        Rw::Maybe(_, p, t, _, rest) => {
            &&& apply(sg, *p) == Typ::Bool ==> sat_b(sg, Sort::Eq, apply(sg, *t), Seq::empty())
            &&& af_t(sg, *t)
            &&& afr_t(sg, *rest)
        },
        _ => true,
    }
}

/// The entries of `r` labeled `l`, in order, each with whether its presence is `Bool`, its field
/// and its flag (`rents` of `GoatUnifySpec.v`, which has no flags).
pub open spec fn rents(r: Rw, l: Seq<char>) -> Seq<(bool, Typ, Typ)>
    decreases r,
{
    match r {
        Rw::Ext(l2, t, f, rest) => if l2 == l {
            seq![(false, *t, *f)].add(rents(*rest, l))
        } else {
            rents(*rest, l)
        },
        Rw::Maybe(l2, p, t, f, rest) => if l2 == l {
            seq![(*p == Typ::Bool, *t, *f)].add(rents(*rest, l))
        } else {
            rents(*rest, l)
        },
        _ => Seq::empty(),
    }
}

/// `AgT` of `GoatUnifySpec.v` by a derivation of depth `n`: the entries of one label that the
/// rows' alignment pairs (the k-th entry of the label on each side), at any depth, have equal
/// fields and equal flags (`kall`) whenever one of the pair reads absent. The calculus has no
/// flags; a dead entry's flag, like its field, carries no meaning, and the unifier unifies both.
/// Two functions or two records are related only through their parts; any other pair is related
/// (`AgOther`).
pub open spec fn ag_n(n: nat, a: Typ, b: Typ) -> bool
    decreases n, 1nat, 0nat,
{
    if a is Func && b is Func {
        n > 0 && ag_args((n - 1) as nat, a->Func_0, b->Func_0) && ag_n(
            (n - 1) as nat,
            *a->Func_1,
            *b->Func_1,
        )
    } else if a is Record && b is Record {
        n > 0 && ag_rows(ag_l_eq((n - 1) as nat), a->Record_0, b->Record_0)
    } else {
        true
    }
}

/// `ag_l` at depth `n`, as a relation to hand to `ag_rows`; going through a function value keeps
/// the quantifier in `ag_rows` out of the recursion, as `kt_eq` does for `rperm`.
pub open spec fn ag_l_eq(n: nat) -> spec_fn(Seq<(bool, Typ, Typ)>, Seq<(bool, Typ, Typ)>) -> bool
    decreases n, 3nat,
{
    |xs: Seq<(bool, Typ, Typ)>, ys: Seq<(bool, Typ, Typ)>| ag_l(n, xs, ys)
}

/// The entries of every label of the two rows are related by `eq`.
pub open spec fn ag_rows(
    eq: spec_fn(Seq<(bool, Typ, Typ)>, Seq<(bool, Typ, Typ)>) -> bool,
    r1: Rw,
    r2: Rw,
) -> bool {
    forall|l: Seq<char>| #[trigger] eq(rents(r1, l), rents(r2, l))
}

pub open spec fn ag_args(n: nat, xs: Seq<Typ>, ys: Seq<Typ>) -> bool
    decreases n, 2nat, xs.len(),
{
    if xs.len() != ys.len() {
        false
    } else if xs.len() == 0 {
        true
    } else {
        ag_n(n, xs[0], ys[0]) && ag_args(n, xs.drop_first(), ys.drop_first())
    }
}

/// `AgL`: the k-th entries of the two lists agree, as far as the shorter list reaches.
pub open spec fn ag_l(n: nat, xs: Seq<(bool, Typ, Typ)>, ys: Seq<(bool, Typ, Typ)>) -> bool
    decreases n, 2nat, xs.len(),
{
    if xs.len() == 0 || ys.len() == 0 {
        true
    } else {
        &&& (xs[0].0 || ys[0].0) ==> kall(xs[0].1, ys[0].1) && kall(xs[0].2, ys[0].2)
        &&& ag_n(n, xs[0].1, ys[0].1)
        &&& ag_l(n, xs.drop_first(), ys.drop_first())
    }
}

/// `RowsAgree Sg a b`: `a` and `b`, with `sg` applied, agree to some depth.
pub open spec fn rows_agree(sg: Subst, a: Typ, b: Typ) -> bool {
    exists|n: nat| ag_n(n, apply(sg, a), apply(sg, b))
}

/// A variable, or a record or variant whose row is a variable. Two types that meet one junction
/// meet each other: the unifier binds it to the first and unifies the second with that binding.
pub open spec fn junction(t: Typ) -> bool {
    ||| t is Var
    ||| t is Record && t->Record_0 is Var
    ||| t is Variant && t->Variant_0 is Var
}

pub open spec fn row_tail(r: Rw) -> Rw
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => row_tail(*rest),
        Rw::Maybe(_, _, _, _, rest) => row_tail(*rest),
        _ => r,
    }
}

/// `r` less its first entry labeled `l`.
pub open spec fn rw_less(r: Rw, l: Seq<char>) -> Rw
    decreases r,
{
    match r {
        Rw::Ext(l2, t, f, rest) => if l2 == l {
            *rest
        } else {
            Rw::Ext(l2, t, f, Box::new(rw_less(*rest, l)))
        },
        Rw::Maybe(l2, p, t, f, rest) => if l2 == l {
            *rest
        } else {
            Rw::Maybe(l2, p, t, f, Box::new(rw_less(*rest, l)))
        },
        _ => r,
    }
}

/// `r2` less one entry of each label for each entry of `r1`.
pub open spec fn rw_drop(r1: Rw, r2: Rw) -> Rw
    decreases r1,
{
    match r1 {
        Rw::Ext(l, _, _, rest) => rw_drop(*rest, rw_less(r2, l)),
        Rw::Maybe(l, _, _, _, rest) => rw_drop(*rest, rw_less(r2, l)),
        _ => r2,
    }
}

/// `r` less the entries whose label `s` says `w` lacks: the unifier settles such an entry absent
/// and does not hand it to `w`.
pub open spec fn rw_keep(s: &Store, w: u32, r: Rw) -> Rw
    decreases r,
{
    match r {
        Rw::Ext(l, t, f, rest) => if s.lacks_at(w, u32::MAX, l) {
            rw_keep(s, w, *rest)
        } else {
            Rw::Ext(l, t, f, Box::new(rw_keep(s, w, *rest)))
        },
        Rw::Maybe(l, p, t, f, rest) => if s.lacks_at(w, u32::MAX, l) {
            rw_keep(s, w, *rest)
        } else {
            Rw::Maybe(l, p, t, f, Box::new(rw_keep(s, w, *rest)))
        },
        _ => r,
    }
}

/// Every entry of `r1` has a partner in `r2`, or `r2`'s end takes none of it. Then `r1`'s row
/// variable meets exactly `r2` less `r1`'s entries; otherwise both row variables meet rows that
/// end in one fresh variable, which no pair of the inputs names.
pub open spec fn covered(s: &Store, r1: Rw, r2: Rw) -> bool {
    forall|l: Seq<char>|
        #![trigger rents(r1, l)]
        rents(r1, l).len() <= rents(r2, l).len() || row_tail(r2) is Empty || (row_tail(r2) is Var
            && s.lacks_at(row_tail(r2)->Var_0, u32::MAX, l))
}

/// `(a, b)` are parts of two rows that the unifier unifies when it unifies the rows: the fields,
/// or the flags, of the k-th entries of one label, or, when `covered`, the first row's variable,
/// wrapped as `c` is, against the second row less the first row's entries and the labels the
/// variable lacks.
pub open spec fn row_part(s: &Store, c: Typ, r1: Rw, r2: Rw, a: Typ, b: Typ) -> bool {
    let w = row_tail(r1);
    let rest = rw_keep(s, w->Var_0, rw_drop(r1, r2));
    ||| exists|l: Seq<char>, k: int|
        0 <= k < rents(r1, l).len() && k < rents(r2, l).len() && {
            ||| a == #[trigger] rents(r1, l)[k].1 && b == rents(r2, l)[k].1
            ||| a == rents(r1, l)[k].2 && b == rents(r2, l)[k].2
        }
    ||| w is Var && covered(s, r1, r2) && c is Record && a == Typ::Record(w) && b == Typ::Record(rest)
    ||| w is Var && covered(s, r1, r2) && c is Variant && a == Typ::Variant(w) && b == Typ::Variant(
        rest,
    )
}

/// `(a, b)` are parts of `(c, d)` that the unifier unifies when it unifies `c` with `d`: arguments
/// or results of two functions of one arity, or `row_part` of two records or two variants. A
/// recursive type is not entered.
pub open spec fn meet_part(s: &Store, c: Typ, d: Typ, a: Typ, b: Typ) -> bool {
    ||| c is Func && d is Func && c->Func_0.len() == d->Func_0.len() && {
        ||| a == *c->Func_1 && b == *d->Func_1
        ||| exists|i: int| 0 <= i < c->Func_0.len() && a == #[trigger] c->Func_0[i] && b == d->Func_0[i]
    }
    ||| c is Record && d is Record && row_part(s, c, c->Record_0, d->Record_0, a, b)
    ||| c is Variant && d is Variant && row_part(s, c, c->Variant_0, d->Variant_0, a, b)
}

/// `Meets D T1 T2 a b` of `GoatUnifySpec.v` by a derivation of depth `n`: unifying `t1` with `t2`
/// unifies `a` with `b`, read over the inputs and the lacks of `s` alone. The pairs are
/// `(t1, t2)`, closed under symmetry, `meet_part`, and meeting through a `junction`.
pub open spec fn meets(s: &Store, n: nat, t1: Typ, t2: Typ, a: Typ, b: Typ) -> bool
    decreases n, 1nat,
{
    ||| a == t1 && b == t2
    ||| n > 0 && meets_from(s, meets_eq(s, (n - 1) as nat, t1, t2), a, b)
}

/// `meets` at depth `n`, as a relation to hand to `meets_from`; going through a function value
/// keeps the quantifiers in `meets_from` out of the recursion, as `ag_l_eq` does for `ag_rows`.
pub open spec fn meets_eq(s: &Store, n: nat, t1: Typ, t2: Typ) -> spec_fn(Typ, Typ) -> bool
    decreases n, 2nat,
{
    |a: Typ, b: Typ| meets(s, n, t1, t2, a, b)
}

/// One step of `meets` from the pairs of `m`.
pub open spec fn meets_from(s: &Store, m: spec_fn(Typ, Typ) -> bool, a: Typ, b: Typ) -> bool {
    ||| m(a, b)
    ||| m(b, a)
    ||| exists|j: Typ| junction(j) && #[trigger] m(a, j) && m(j, b)
    ||| exists|c: Typ, d: Typ| #[trigger] m(c, d) && meet_part(s, c, d, a, b)
}

/// Every pair the inputs meet agrees under `sg1` (`rows_agree`).
pub open spec fn meets_ag(s: &Store, sg1: Subst, t1: Typ, t2: Typ) -> bool {
    forall|n: nat, a: Typ, b: Typ| #[trigger] meets(s, n, t1, t2, a, b) ==> rows_agree(sg1, a, b)
}

/// `MeetsAgree D Sg T1 T2`: some re-choice of `sg` (`re_at`) makes every pair the inputs meet
/// agree. An optional field keeps one type whether or not it is present, so two entries that meet
/// through a shared variable agree even where `sg`'s image of it drops them; the re-choice lets a
/// witness differ from an agreeing one at atoms it reads only in dead fields.
pub open spec fn meets_agree(s: &Store, sg: Subst, t1: Typ, t2: Typ) -> bool {
    exists|sg1: Subst| #[trigger] re_at(sg, sg1, t1, t2) && meets_ag(s, sg1, t1, t2)
}

proof fn lemma_meets_sym(s: &Store, n: nat, t1: Typ, t2: Typ, a: Typ, b: Typ)
    requires
        meets(s, n, t1, t2, a, b),
    ensures
        meets(s, n + 1, t1, t2, b, a),
        meets(s, n + 1, t1, t2, a, b),
{
    assert(meets_eq(s, n, t1, t2)(a, b));
    lemma_meets_step(s, n, t1, t2, b, a);
    lemma_meets_step(s, n, t1, t2, a, b);
}

proof fn lemma_meets_step(s: &Store, n: nat, t1: Typ, t2: Typ, a: Typ, b: Typ)
    requires
        meets_from(s, meets_eq(s, n, t1, t2), a, b),
    ensures
        meets(s, n + 1, t1, t2, a, b),
{
    assert(((n + 1) - 1) as nat == n);
}

proof fn lemma_meets_part(s: &Store, n: nat, t1: Typ, t2: Typ, c: Typ, d: Typ, a: Typ, b: Typ)
    requires
        meets(s, n, t1, t2, c, d),
        meet_part(s, c, d, a, b),
    ensures
        meets(s, n + 1, t1, t2, a, b),
{
    assert(meets_eq(s, n, t1, t2)(c, d) && meet_part(s, c, d, a, b));
    lemma_meets_step(s, n, t1, t2, a, b);
}

proof fn lemma_meets_junction(s: &Store, n: nat, t1: Typ, t2: Typ, a: Typ, j: Typ, b: Typ)
    requires
        junction(j),
        meets(s, n, t1, t2, a, j),
        meets(s, n, t1, t2, j, b),
    ensures
        meets(s, n + 1, t1, t2, a, b),
{
    assert(junction(j) && meets_eq(s, n, t1, t2)(a, j) && meets_eq(s, n, t1, t2)(j, b));
    lemma_meets_step(s, n, t1, t2, a, b);
}

/// The labels along a row's spine, an entry of uncertain presence included (`spine` of
/// `GoatUnifySpec.v`).
pub open spec fn spine(r: Rw) -> Seq<Seq<char>>
    decreases r,
{
    match r {
        Rw::Ext(l, _, _, rest) => seq![l].add(spine(*rest)),
        Rw::Maybe(l, _, _, _, rest) => seq![l].add(spine(*rest)),
        _ => Seq::empty(),
    }
}

/// `nodupT` of `GoatUnifySpec.v`, the premise on the run's inputs: no label repeats on any record
/// spine of `t`, a row's rest may be any variable, and a field's type is checked with a fresh
/// spine. It is read syntactically, with no store and no lacks. A variant's row is read as a
/// record's.
pub open spec fn rows_nodup(t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => nodup_args(t, 0) && rows_nodup(*r),
        Typ::Record(r) => spine(r).no_duplicates() && nodup_fields(r),
        Typ::Variant(r) => spine(r).no_duplicates() && nodup_fields(r),
        _ => true,
    }
}

pub open spec fn nodup_fields(r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => rows_nodup(*t) && nodup_fields(*rest),
        Rw::Maybe(_, _, t, _, rest) => rows_nodup(*t) && nodup_fields(*rest),
        _ => true,
    }
}

/// The arguments of the function `t` from the `i`-th on satisfy `ps_a`. The arguments are read by
/// a recursion on the index, not by a `forall` triggered on a call of `ps_a` inside its own
/// body: such a quantifier never fires from outside (`lemma_ps_func` is how a caller uses it).
pub open spec fn ps_args(sg: Subst, t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            ps_a(sg, xs[i as int]) && ps_args(sg, t, i + 1)
        } else {
            true
        },
        _ => true,
    }
}

proof fn lemma_ps_args(sg: Subst, xs: Seq<Typ>, r: Typ, i: nat)
    ensures
        ps_args(sg, Typ::Func(xs, Box::new(r)), i) <==> forall|j: int|
            i <= j < xs.len() ==> #[trigger] ps_a(sg, xs[j]),
    decreases (xs.len() - i) as nat,
{
    reveal_with_fuel(ps_args, 2);
    let t = Typ::Func(xs, Box::new(r));
    if i < xs.len() {
        lemma_ps_args(sg, xs, r, i + 1);
        assert(ps_args(sg, t, i) == (ps_a(sg, xs[i as int]) && ps_args(sg, t, i + 1)));
        if ps_args(sg, t, i) {
            assert forall|j: int| i <= j < xs.len() implies #[trigger] ps_a(sg, xs[j]) by {
                if j > i {
                    assert(i + 1 <= j);
                }
            }
        }
        if forall|j: int| i <= j < xs.len() ==> #[trigger] ps_a(sg, xs[j]) {
            assert(ps_a(sg, xs[i as int]));
            assert(forall|j: int| i + 1 <= j < xs.len() ==> #[trigger] ps_a(sg, xs[j]));
        }
    }
}

/// A function satisfies `ps_a` when its arguments and result do, and only then.
pub proof fn lemma_ps_func(sg: Subst, xs: Seq<Typ>, r: Typ)
    ensures
        ps_a(sg, Typ::Func(xs, Box::new(r))) <==> ((forall|i: int|
            0 <= i < xs.len() ==> #[trigger] ps_a(sg, xs[i])) && ps_a(sg, r)),
{
    lemma_ps_args(sg, xs, r, 0);
}

/// The arguments of the function `t` from the `i`-th on satisfy `ld_t`. The arguments are read by
/// a recursion on the index, not by a `forall` triggered on a call of `ld_t` inside its own
/// body: such a quantifier never fires from outside (`lemma_ld_func` is how a caller uses it).
pub open spec fn ld_args(s: &Store, sg: Subst, t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            ld_t(s, sg, xs[i as int]) && ld_args(s, sg, t, i + 1)
        } else {
            true
        },
        _ => true,
    }
}

proof fn lemma_ld_args(s: &Store, sg: Subst, xs: Seq<Typ>, r: Typ, i: nat)
    ensures
        ld_args(s, sg, Typ::Func(xs, Box::new(r)), i) <==> forall|j: int|
            i <= j < xs.len() ==> #[trigger] ld_t(s, sg, xs[j]),
    decreases (xs.len() - i) as nat,
{
    reveal_with_fuel(ld_args, 2);
    let t = Typ::Func(xs, Box::new(r));
    if i < xs.len() {
        lemma_ld_args(s, sg, xs, r, i + 1);
        assert(ld_args(s, sg, t, i) == (ld_t(s, sg, xs[i as int]) && ld_args(s, sg, t, i + 1)));
        if ld_args(s, sg, t, i) {
            assert forall|j: int| i <= j < xs.len() implies #[trigger] ld_t(s, sg, xs[j]) by {
                if j > i {
                    assert(i + 1 <= j);
                }
            }
        }
        if forall|j: int| i <= j < xs.len() ==> #[trigger] ld_t(s, sg, xs[j]) {
            assert(ld_t(s, sg, xs[i as int]));
            assert(forall|j: int| i + 1 <= j < xs.len() ==> #[trigger] ld_t(s, sg, xs[j]));
        }
    }
}

/// A function satisfies `ld_t` when its arguments and result do, and only then.
pub proof fn lemma_ld_func(s: &Store, sg: Subst, xs: Seq<Typ>, r: Typ)
    ensures
        ld_t(s, sg, Typ::Func(xs, Box::new(r))) <==> ((forall|i: int|
            0 <= i < xs.len() ==> #[trigger] ld_t(s, sg, xs[i])) && ld_t(s, sg, r)),
{
    lemma_ld_args(s, sg, xs, r, 0);
}

/// The arguments of the function `t` from the `i`-th on satisfy `af_t`. The arguments are read by
/// a recursion on the index, not by a `forall` triggered on a call of `af_t` inside its own
/// body: such a quantifier never fires from outside (`lemma_af_func` is how a caller uses it).
pub open spec fn af_args(sg: Subst, t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            af_t(sg, xs[i as int]) && af_args(sg, t, i + 1)
        } else {
            true
        },
        _ => true,
    }
}

proof fn lemma_af_args(sg: Subst, xs: Seq<Typ>, r: Typ, i: nat)
    ensures
        af_args(sg, Typ::Func(xs, Box::new(r)), i) <==> forall|j: int|
            i <= j < xs.len() ==> #[trigger] af_t(sg, xs[j]),
    decreases (xs.len() - i) as nat,
{
    reveal_with_fuel(af_args, 2);
    let t = Typ::Func(xs, Box::new(r));
    if i < xs.len() {
        lemma_af_args(sg, xs, r, i + 1);
        assert(af_args(sg, t, i) == (af_t(sg, xs[i as int]) && af_args(sg, t, i + 1)));
        if af_args(sg, t, i) {
            assert forall|j: int| i <= j < xs.len() implies #[trigger] af_t(sg, xs[j]) by {
                if j > i {
                    assert(i + 1 <= j);
                }
            }
        }
        if forall|j: int| i <= j < xs.len() ==> #[trigger] af_t(sg, xs[j]) {
            assert(af_t(sg, xs[i as int]));
            assert(forall|j: int| i + 1 <= j < xs.len() ==> #[trigger] af_t(sg, xs[j]));
        }
    }
}

/// A function satisfies `af_t` when its arguments and result do, and only then.
pub proof fn lemma_af_func(sg: Subst, xs: Seq<Typ>, r: Typ)
    ensures
        af_t(sg, Typ::Func(xs, Box::new(r))) <==> ((forall|i: int|
            0 <= i < xs.len() ==> #[trigger] af_t(sg, xs[i])) && af_t(sg, r)),
{
    lemma_af_args(sg, xs, r, 0);
}

/// The arguments of the function `t` from the `i`-th on satisfy `rows_nodup`. The arguments are read by
/// a recursion on the index, not by a `forall` triggered on a call of `rows_nodup` inside its own
/// body: such a quantifier never fires from outside (`lemma_nodup_func` is how a caller uses it).
pub open spec fn nodup_args(t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            rows_nodup(xs[i as int]) && nodup_args(t, i + 1)
        } else {
            true
        },
        _ => true,
    }
}

proof fn lemma_nodup_args(xs: Seq<Typ>, r: Typ, i: nat)
    ensures
        nodup_args(Typ::Func(xs, Box::new(r)), i) <==> forall|j: int|
            i <= j < xs.len() ==> #[trigger] rows_nodup(xs[j]),
    decreases (xs.len() - i) as nat,
{
    reveal_with_fuel(nodup_args, 2);
    let t = Typ::Func(xs, Box::new(r));
    if i < xs.len() {
        lemma_nodup_args(xs, r, i + 1);
        assert(nodup_args(t, i) == (rows_nodup(xs[i as int]) && nodup_args(t, i + 1)));
        if nodup_args(t, i) {
            assert forall|j: int| i <= j < xs.len() implies #[trigger] rows_nodup(xs[j]) by {
                if j > i {
                    assert(i + 1 <= j);
                }
            }
        }
        if forall|j: int| i <= j < xs.len() ==> #[trigger] rows_nodup(xs[j]) {
            assert(rows_nodup(xs[i as int]));
            assert(forall|j: int| i + 1 <= j < xs.len() ==> #[trigger] rows_nodup(xs[j]));
        }
    }
}

/// A function satisfies `rows_nodup` when its arguments and result do, and only then.
pub proof fn lemma_nodup_func(xs: Seq<Typ>, r: Typ)
    ensures
        rows_nodup(Typ::Func(xs, Box::new(r))) <==> ((forall|i: int|
            0 <= i < xs.len() ==> #[trigger] rows_nodup(xs[i])) && rows_nodup(r)),
{
    lemma_nodup_args(xs, r, 0);
}

/// `RowsAgree` does not pass from a variable to what the store binds it to. Let `v` be bound to
/// the record `{l: Int | rho}`, `rho` lack `l`, and `sg` send `v` to `{l: Int}` and `rho` to a
/// row with an absent `l` of `Bool`; `respects` holds, since `{l: Int}` and `{l: Int, l absent}`
/// are related. Against `{l: Int | sigma}`, where `sigma` goes to an absent `l` of `Int`, the
/// two rows agree at `v` (the shorter list ends the pairing) and disagree at the binding's
/// target (two absent entries of one label with fields `Bool` and `Int`), though `sg` unifies
/// them. The inputs are free of duplicate labels (`rows_nodup`).
proof fn example_rows_agree_not_through_binding()
    ensures
        ({
            let l = "l"@;
            let at_v = Typ::Record(Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty)));
            let dead_bool = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Bool), Box::new(Typ::Unit), Box::new(Rw::Empty));
            let dead_int = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty));
            let at_u = Typ::Record(Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(dead_bool)));
            let at_q = Typ::Record(Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(dead_int)));
            &&& kall(at_v, at_u)
            &&& kall(at_v, at_q)
            &&& ag_n(1, at_v, at_q)
            &&& forall|n: nat| !ag_n(n, at_u, at_q)
        }),
{
    let l = "l"@;
    let e = Rw::Empty;
    let dead_bool = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Bool), Box::new(Typ::Unit), Box::new(e));
    let dead_int = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(e));
    let rv = Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(e));
    let ru = Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(dead_bool));
    let rq = Rw::Ext(l, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(dead_int));
    lemma_kr_all_abs(l, Typ::Bool, Typ::Unit, e);
    lemma_kr_all_abs(l, Typ::Int, Typ::Unit, e);
    lemma_kr_all_sym(dead_bool, e);
    lemma_kr_all_sym(dead_int, e);
    lemma_kall_refl(Typ::Int);
    lemma_kall_refl(Typ::Unit);
    lemma_kr_all_cons(l, Typ::Int, Typ::Unit, e, Typ::Int, Typ::Unit, dead_bool);
    lemma_kr_all_cons(l, Typ::Int, Typ::Unit, e, Typ::Int, Typ::Unit, dead_int);
    lemma_kall_rows(rv, ru);
    lemma_kall_rows(rv, rq);
    reveal_with_fuel(rents, 3);
    reveal_with_fuel(ag_l, 3);
    reveal_with_fuel(ag_n, 2);
    reveal_with_fuel(ag_l_eq, 2);
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(rv, m), rents(rq, m)) by {
        if m == l {
            assert(rents(rv, m) =~= seq![(false, Typ::Int, Typ::Unit)]);
            assert(rents(rq, m) =~= seq![(false, Typ::Int, Typ::Unit), (true, Typ::Int, Typ::Unit)]);
        } else {
            assert(rents(rv, m) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(0, rv, rq);
    assert forall|n: nat| !ag_n(n, Typ::Record(ru), Typ::Record(rq)) by {
        if ag_n(n, Typ::Record(ru), Typ::Record(rq)) {
            assert(n > 0);
            let k = (n - 1) as nat;
            lemma_ag_record(k, ru, rq);
            assert(k + 1 == n);
            lemma_ag_rows_at(k, ru, rq, l);
            assert(rents(ru, l) =~= seq![(false, Typ::Int, Typ::Unit), (true, Typ::Bool, Typ::Unit)]);
            assert(rents(rq, l) =~= seq![(false, Typ::Int, Typ::Unit), (true, Typ::Int, Typ::Unit)]);
            lemma_kall_clash(Typ::Bool, Typ::Int);
            assert(false);
        }
    }
}

/// `respects` reads a lack as `KR D d_any` does: the image of a row variable that has a lacks set
/// is not a row that ends in a row variable, whatever lacks set the store gives that variable.
proof fn lemma_respects_lack_syntactic(sg: Subst, s: &Store, v: u32, w: u32, l: Seq<char>)
    requires
        respects(sg, s),
        s.lacks_at(v, u32::MAX, l),
    ensures
        (sg.row)(v) != Rw::Var(w),
{
}

/// Rows that agree agree label by label.
proof fn lemma_ag_rows_at(n: nat, r1: Rw, r2: Rw, l: Seq<char>)
    requires
        ag_rows(ag_l_eq(n), r1, r2),
    ensures
        ag_l(n, rents(r1, l), rents(r2, l)),
{
    assert(ag_l_eq(n)(rents(r1, l), rents(r2, l)));
    reveal_with_fuel(ag_l_eq, 2);
}

/// Two records agree to depth `n + 1` when their rows agree to depth `n`.
proof fn lemma_ag_record(n: nat, r1: Rw, r2: Rw)
    ensures
        ag_n(n + 1, Typ::Record(r1), Typ::Record(r2)) <==> ag_rows(ag_l_eq(n), r1, r2),
{
    reveal_with_fuel(ag_n, 2);
    assert(((n + 1) - 1) as nat == n);
}

/// `RowsAgree` asks nothing of two present entries' fields (`rowsagree_live_free`).
proof fn example_rows_agree_live_free()
    ensures
        ag_n(
            1,
            Typ::Record(
                Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty)),
            ),
            Typ::Record(
                Rw::Ext("l"@, Box::new(Typ::Bool), Box::new(Typ::Unit), Box::new(Rw::Empty)),
            ),
        ),
{
    let r1 = Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty));
    let r2 = Rw::Ext("l"@, Box::new(Typ::Bool), Box::new(Typ::Unit), Box::new(Rw::Empty));
    reveal_with_fuel(rents, 2);
    reveal_with_fuel(ag_l, 3);
    reveal_with_fuel(ag_l_eq, 2);
    reveal_with_fuel(ag_n, 2);
    assert forall|l: Seq<char>| #[trigger] ag_l_eq(0)(rents(r1, l), rents(r2, l)) by {
        if l == "l"@ {
            assert(rents(r1, l) =~= seq![(false, Typ::Int, Typ::Unit)]);
            assert(rents(r2, l) =~= seq![(false, Typ::Bool, Typ::Unit)]);
        } else {
            assert(rents(r1, l) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(0, r1, r2);
}

/// `RowsAgree` rejects a dead field that disagrees with the entry it is paired with
/// (`rowsagree_rejects_dead_clash`).
proof fn example_rows_agree_rejects_dead_clash(n: nat)
    ensures
        !ag_n(
            n,
            Typ::Record(
                Rw::Maybe(
                    "l"@,
                    Box::new(Typ::Bool),
                    Box::new(Typ::Int),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
            Typ::Record(
                Rw::Maybe(
                    "l"@,
                    Box::new(Typ::Bool),
                    Box::new(Typ::Bool),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
        ),
{
    let r1 = Rw::Maybe(
        "l"@,
        Box::new(Typ::Bool),
        Box::new(Typ::Int),
        Box::new(Typ::Unit),
        Box::new(Rw::Empty),
    );
    let r2 = Rw::Maybe(
        "l"@,
        Box::new(Typ::Bool),
        Box::new(Typ::Bool),
        Box::new(Typ::Unit),
        Box::new(Rw::Empty),
    );
    reveal_with_fuel(ag_n, 2);
    reveal_with_fuel(rents, 2);
    reveal_with_fuel(ag_l, 2);
    let l = "l"@;
    assert(rents(r1, l) =~= seq![(true, Typ::Int, Typ::Unit)]);
    assert(rents(r2, l) =~= seq![(true, Typ::Bool, Typ::Unit)]);
    lemma_kall_clash(Typ::Int, Typ::Bool);
    if ag_n(n, Typ::Record(r1), Typ::Record(r2)) {
        assert(n > 0);
        let m = (n - 1) as nat;
        lemma_ag_record(m, r1, r2);
        assert(m + 1 == n);
        lemma_ag_rows_at(m, r1, r2, l);
        assert(false);
    }
}

/// `RowsAgree` accepts a dead field that agrees with its pair (`rowsagree_accepts_dead_agreement`).
proof fn example_rows_agree_accepts_dead_agreement()
    ensures
        ag_n(
            1,
            Typ::Record(
                Rw::Maybe(
                    "l"@,
                    Box::new(Typ::Bool),
                    Box::new(Typ::Int),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
            Typ::Record(
                Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty)),
            ),
        ),
{
    let r1 = Rw::Maybe(
        "l"@,
        Box::new(Typ::Bool),
        Box::new(Typ::Int),
        Box::new(Typ::Unit),
        Box::new(Rw::Empty),
    );
    let r2 = Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Unit), Box::new(Rw::Empty));
    reveal_with_fuel(rents, 2);
    reveal_with_fuel(ag_l, 3);
    reveal_with_fuel(ag_l_eq, 2);
    reveal_with_fuel(ag_n, 2);
    assert forall|l: Seq<char>| #[trigger] ag_l_eq(0)(rents(r1, l), rents(r2, l)) by {
        if l == "l"@ {
            assert(rents(r1, l) =~= seq![(true, Typ::Int, Typ::Unit)]);
            assert(rents(r2, l) =~= seq![(false, Typ::Int, Typ::Unit)]);
            lemma_kall_refl(Typ::Int);
            lemma_kall_refl(Typ::Unit);
        } else {
            assert(rents(r1, l) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(0, r1, r2);
}

/// `psA` rejects a presence that is neither `Unit` nor `Bool`, and `ldT` an absent entry whose
/// rest does not lack its label.
proof fn example_ps_ld(sg: Subst, s: &Store)
    requires
        forall|v: u32| #[trigger] (sg.ty)(v) == Typ::Int,
    ensures
        !ps_a(
            sg,
            Typ::Record(
                Rw::Maybe(
                    "l"@,
                    Box::new(Typ::Var(0)),
                    Box::new(Typ::Int),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
        ),
        !ld_t(
            s,
            sg,
            Typ::Record(
                Rw::Maybe(
                    "l"@,
                    Box::new(Typ::Bool),
                    Box::new(Typ::Int),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Ext(
                        "l"@,
                        Box::new(Typ::Int),
                        Box::new(Typ::Unit),
                        Box::new(Rw::Empty),
                    )),
                ),
            ),
        ),
{
    reveal_with_fuel(ps_a, 2);
    reveal_with_fuel(psr_a, 2);
    reveal_with_fuel(ld_t, 2);
    reveal_with_fuel(ldr_d, 2);
    reveal_with_fuel(rl_d, 2);
}

pub open spec fn sub_ty(sg: Subst, v: u32) -> Typ {
    (sg.ty)(v)
}

pub open spec fn sub_row(sg: Subst, v: u32) -> Rw {
    (sg.row)(v)
}

/// `sg2` stands for every variable below `lim` as `sg` does, and has the same sorts.
pub open spec fn agree(sg: Subst, sg2: Subst, lim: int) -> bool {
    &&& forall|v: u32| #![trigger sub_ty(sg2, v)] v < lim ==> sub_ty(sg2, v) == sub_ty(sg, v)
    &&& forall|v: u32| #![trigger sub_row(sg2, v)] v < lim ==> sub_row(sg2, v) == sub_row(sg, v)
    &&& sg2.tsort == sg.tsort
    &&& sg2.rsort == sg.rsort
}

proof fn lemma_agree_refl(sg: Subst, lim: int)
    ensures
        agree(sg, sg, lim),
{
}

/// Every substitution agrees with itself, as a fact the solver can instantiate.
proof fn lemma_agree_self()
    ensures
        forall|sg: Subst, lim: int| #[trigger] agree(sg, sg, lim),
{
    assert forall|sg: Subst, lim: int| #[trigger] agree(sg, sg, lim) by {
        lemma_agree_refl(sg, lim);
    }
}

proof fn lemma_agree_trans(a: Subst, b: Subst, c: Subst, l1: int, l2: int, l: int)
    requires
        agree(a, b, l1),
        agree(b, c, l2),
        l <= l1,
        l <= l2,
    ensures
        agree(a, c, l),
{
    assert forall|v: u32| #![trigger sub_ty(c, v)] v < l implies sub_ty(c, v) == sub_ty(a, v) by {
        assert(sub_ty(b, v) == sub_ty(a, v));
    }
    assert forall|v: u32| #![trigger sub_row(c, v)] v < l implies sub_row(c, v) == sub_row(a, v) by {
        assert(sub_row(b, v) == sub_row(a, v));
    }
}

proof fn lemma_apply_agree(sg: Subst, sg2: Subst, lim: int, t: Typ)
    requires
        agree(sg, sg2, lim),
        typ_below(t, lim),
    ensures
        apply(sg2, t) == apply(sg, t),
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => {
            assert forall|i: int| 0 <= i < xs.len() implies apply(sg2, xs[i]) == apply(
                sg,
                xs[i],
            ) by {
                lemma_apply_agree(sg, sg2, lim, xs[i]);
            }
            lemma_apply_agree(sg, sg2, lim, *r);
            assert(apply(sg2, t)->Func_0 =~= apply(sg, t)->Func_0);
        },
        Typ::Record(r) => lemma_apply_rw_agree(sg, sg2, lim, r),
        Typ::Variant(r) => lemma_apply_rw_agree(sg, sg2, lim, r),
        Typ::Var(v) => {
            assert(sub_ty(sg2, v) == sub_ty(sg, v));
        },
        _ => {},
    }
}

proof fn lemma_apply_rw_agree(sg: Subst, sg2: Subst, lim: int, r: Rw)
    requires
        agree(sg, sg2, lim),
        rw_below(r, lim),
    ensures
        apply_rw(sg2, r) == apply_rw(sg, r),
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            lemma_apply_agree(sg, sg2, lim, *t);
            lemma_apply_agree(sg, sg2, lim, *m);
            lemma_apply_rw_agree(sg, sg2, lim, *rest);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            lemma_apply_agree(sg, sg2, lim, *p);
            lemma_apply_agree(sg, sg2, lim, *t);
            lemma_apply_agree(sg, sg2, lim, *m);
            lemma_apply_rw_agree(sg, sg2, lim, *rest);
        },
        Rw::Var(v) => {
            assert(sub_row(sg2, v) == sub_row(sg, v));
        },
        _ => {},
    }
}

proof fn lemma_rwf_mono(s: &Store, s2: &Store, r: Rw)
    requires
        lacks_grow(s, s2),
        rwf(s, r),
    ensures
        rwf(s2, r),
    decreases r,
{
    match r {
        Rw::Ext(l, _, _, rest) => {
            lemma_rl_mono(s, s2, *rest, l);
            lemma_rwf_mono(s, s2, *rest);
        },
        Rw::Maybe(l, _, _, _, rest) => {
            lemma_rl_mono(s, s2, *rest, l);
            lemma_rwf_mono(s, s2, *rest);
        },
        _ => {},
    }
}

/// A store whose lacks sets only grew keeps every row of a substitution well kinded.
proof fn lemma_respects_rwf(sg: Subst, s: &Store, s2: &Store)
    requires
        respects(sg, s),
        lacks_grow(s, s2),
    ensures
        forall|v: u32| #![trigger rwf(s2, (sg.row)(v))] rwf(s2, (sg.row)(v)),
{
    assert forall|v: u32| #![trigger rwf(s2, (sg.row)(v))] rwf(s2, (sg.row)(v)) by {
        assert(rwf(s, (sg.row)(v)));
        lemma_rwf_mono(s, s2, (sg.row)(v));
    }
}

/// `sat` of `GoatDefs.v`: `t` may stand where a variable of sort `k` stands, a variable of `t`
/// having the sort `sg` gives it (`kres`'s target environment). `bv` holds the binders of
/// recursive types around `t`, which count as `Eq`.
pub open spec fn sat_b(sg: Subst, k: Sort, t: Typ, bv: Seq<u32>) -> bool
    decreases t,
{
    match t {
        Typ::Var(v) => if bv.contains(v) {
            k == Sort::Any || k == Sort::Eq
        } else {
            finer((sg.tsort)(v), k)
        },
        Typ::Int => leaf_sat(k, Leaf::Int),
        Typ::Float => leaf_sat(k, Leaf::Float),
        Typ::Str => leaf_sat(k, Leaf::Str),
        Typ::Bool => leaf_sat(k, Leaf::Bool),
        Typ::Unit => leaf_sat(k, Leaf::Unit),
        Typ::Foreign(_) => k == Sort::Any || k == Sort::Eq,
        Typ::Func(_, _) => k == Sort::Any,
        Typ::Record(r) => match k {
            Sort::Any => true,
            Sort::Eq | Sort::Numeric | Sort::Quot => rsat_b(sg, k, r, bv),
            Sort::Literal => false,
        },
        Typ::Variant(r) => match k {
            Sort::Any => true,
            Sort::Eq => rsat_b(sg, k, r, bv),
            _ => false,
        },
        Typ::Rec(v, b) => match k {
            Sort::Any => true,
            Sort::Eq => sat_b(sg, k, *b, bv.push(v)),
            _ => false,
        },
    }
}

/// `rsat` of `GoatDefs.v`: every field of the row satisfies `k`, and so does its row variable.
pub open spec fn rsat_b(sg: Subst, k: Sort, r: Rw, bv: Seq<u32>) -> bool
    decreases r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(v) => finer((sg.rsort)(v), k),
        Rw::Ext(_, t, _, rest) => sat_b(sg, k, *t, bv) && rsat_b(sg, k, *rest, bv),
        Rw::Maybe(_, p, t, _, rest) => (*p == Typ::Bool || sat_b(sg, k, *t, bv)) && rsat_b(
            sg,
            k,
            *rest,
            bv,
        ),
    }
}

/// Each variable's image is, up to `req`, a type that satisfies the sort the store gives the
/// variable.
pub open spec fn sorted_by(sg: Subst, s: &Store) -> bool {
    &&& forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        exists|t: Typ| kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty())
    &&& forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
        exists|r: Rw| kr_all((sg.row)(v), r) && rsat_b(sg, s.row_sort_at(v, u32::MAX), r, Seq::empty())
}

proof fn lemma_sat_any(sg: Subst, t: Typ, bv: Seq<u32>)
    ensures
        sat_b(sg, Sort::Any, t, bv),
    decreases t,
{
}

proof fn lemma_rsat_any(sg: Subst, r: Rw, bv: Seq<u32>)
    ensures
        rsat_b(sg, Sort::Any, r, bv),
    decreases r,
{
    match r {
        Rw::Ext(_, t, _, rest) => {
            lemma_sat_any(sg, *t, bv);
            lemma_rsat_any(sg, *rest, bv);
        },
        Rw::Maybe(_, p, t, _, rest) => {
            lemma_sat_any(sg, *t, bv);
            lemma_rsat_any(sg, *rest, bv);
        },
        _ => {},
    }
}

proof fn lemma_sat_agree(sg: Subst, sg2: Subst, k: Sort, t: Typ, bv: Seq<u32>)
    requires
        sg2.tsort == sg.tsort,
        sg2.rsort == sg.rsort,
    ensures
        sat_b(sg2, k, t, bv) == sat_b(sg, k, t, bv),
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Record(r) => lemma_rsat_agree(sg, sg2, k, r, bv),
        Typ::Variant(r) => lemma_rsat_agree(sg, sg2, k, r, bv),
        Typ::Rec(v, b) => lemma_sat_agree(sg, sg2, k, *b, bv.push(v)),
        _ => {},
    }
}

proof fn lemma_rsat_agree(sg: Subst, sg2: Subst, k: Sort, r: Rw, bv: Seq<u32>)
    requires
        sg2.tsort == sg.tsort,
        sg2.rsort == sg.rsort,
    ensures
        rsat_b(sg2, k, r, bv) == rsat_b(sg, k, r, bv),
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => {
            lemma_sat_agree(sg, sg2, k, *t, bv);
            lemma_rsat_agree(sg, sg2, k, *rest, bv);
        },
        Rw::Maybe(_, _, t, _, rest) => {
            lemma_sat_agree(sg, sg2, k, *t, bv);
            lemma_rsat_agree(sg, sg2, k, *rest, bv);
        },
        _ => {},
    }
}

/// A row that has a label has it exactly where `rfind_t` says, up to `req`: whether a row has an
/// entry with the label is the same for rows related up to `req`.
proof fn lemma_rfind_some_kr(x: Rw, y: Rw, l: Seq<char>)
    requires
        kr_all(x, y),
    ensures
        rfind_t(x, l) is Some <==> rfind_t(y, l) is Some,
{
    lemma_rfind_cols(x, l);
    lemma_rfind_cols(y, l);
    assert(rperm(kt_eq(0), x, y));
    assert(cols_rel(kt_eq(0), rcols(x, l), rcols(y, l)));
}

/// A row that lacks a label has a rest that lacks it.
proof fn lemma_rl_maybe_rest(s: &Store, r: Rw, l: Seq<char>)
    requires
        r is Maybe,
        rl(s, r, l),
    ensures
        rl(s, *r->Maybe_4, l),
{
    if let Rw::Maybe(l2, p, _, _, rest) = r {
        if l == l2 {
            lemma_rl_cols(s, *rest, l);
        }
    }
}

/// Taking an entry out of a row keeps what the row lacks.
proof fn lemma_rl_remove(s: &Store, r: Rw, l: Seq<char>, l2: Seq<char>)
    requires
        rl(s, r, l2),
        rfind_t(r, l) is Some,
    ensures
        rl(s, rfind_t(r, l)->Some_0.2, l2),
    decreases r,
{
    match r {
        Rw::Ext(l3, _, _, rest) => if l3 != l {
            lemma_rl_remove(s, *rest, l, l2);
        },
        Rw::Maybe(l3, p, _, _, rest) => if l3 == l {
            if l2 == l {
                assert(false);
            } else {
                assert(rl(s, *rest, l2));
            }
        } else {
            lemma_rfind_cols(*rest, l);
            if l3 != l2 {
                lemma_rl_remove(s, *rest, l, l2);
            } else {
                lemma_rfind_cols(*rest, l);
            }
        },
        _ => {},
    }
}

/// Taking the first entry with a label out of a well-kinded row leaves a well-kinded row that
/// lacks the label.
proof fn lemma_rwf_find(s: &Store, r: Rw, l: Seq<char>)
    requires
        rwf(s, r),
        rfind_t(r, l) is Some,
    ensures
        rl(s, rfind_t(r, l)->Some_0.2, l),
        rwf(s, rfind_t(r, l)->Some_0.2),
    decreases r,
{
    match r {
        Rw::Ext(l2, t, m, rest) => if l2 != l {
            lemma_rwf_find(s, *rest, l);
            lemma_rl_remove(s, *rest, l, l2);
        },
        Rw::Maybe(l2, p, t, m, rest) => if l2 != l {
            lemma_rwf_find(s, *rest, l);
            lemma_rl_remove(s, *rest, l, l2);
        },
        _ => {},
    }
}

proof fn lemma_sorted_by_kinds(sg: Subst, s0: &Store, s: &Store)
    requires
        sorted_by(sg, s0),
        s.kinds == s0.kinds,
        s.row_kinds == s0.row_kinds,
    ensures
        sorted_by(sg, s),
{
    assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        exists|t: Typ| kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()) by {
        s0.lemma_sorts_follow_kinds(s, v, u32::MAX);
    }
    assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
        exists|r: Rw| kr_all((sg.row)(v), r) && rsat_b(
            sg,
            s.row_sort_at(v, u32::MAX),
            r,
            Seq::empty(),
        ) by {
        s0.lemma_row_sorts_follow_row_kinds(s, v, u32::MAX);
    }
}

/// What the kinds step of binding `x` leaves: `x` has sort `Any`, every other variable keeps its
/// sort except `y`, the variable `x` is bound to, if any, which takes on the kinds of both and so
/// gets a sort that is one of the two and finer than both.
pub open spec fn kind_step(s0: &Store, s: &Store, x: u32, y: Option<u32>) -> bool {
    &&& s.row_kinds == s0.row_kinds
    &&& s.sort_at(x, u32::MAX) == Sort::Any
    &&& forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        v != x && y != Some(v) ==> s.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX)
    &&& match y {
        Some(w) => {
            &&& w != x
            &&& finer(s.sort_at(w, u32::MAX), s0.sort_at(w, u32::MAX))
            &&& finer(s.sort_at(w, u32::MAX), s0.sort_at(x, u32::MAX))
            &&& (s.sort_at(w, u32::MAX) == s0.sort_at(w, u32::MAX) || s.sort_at(w, u32::MAX)
                == s0.sort_at(x, u32::MAX))
        },
        None => true,
    }
}

pub open spec fn leaf_typ(l: Leaf) -> Typ {
    match l {
        Leaf::Int => Typ::Int,
        Leaf::Float => Typ::Float,
        Leaf::Str => Typ::Str,
        Leaf::Bool => Typ::Bool,
        Leaf::Unit => Typ::Unit,
    }
}

proof fn lemma_leaf_ok_of(k: Sort, l: Leaf)
    requires
        leaf_sat(k, l),
    ensures
        leaf_ok(k, leaf_typ(l)),
{
}

/// A constructor with no parts, or a foreign type, that satisfies `k`.
pub open spec fn leaf_ok(k: Sort, t: Typ) -> bool {
    match t {
        Typ::Int => leaf_sat(k, Leaf::Int),
        Typ::Float => leaf_sat(k, Leaf::Float),
        Typ::Str => leaf_sat(k, Leaf::Str),
        Typ::Bool => leaf_sat(k, Leaf::Bool),
        Typ::Unit => leaf_sat(k, Leaf::Unit),
        Typ::Foreign(_) => k == Sort::Any || k == Sort::Eq,
        _ => false,
    }
}

fn leaf_of(t: &Ty) -> (r: Option<Leaf>)
    ensures
        match r {
            Some(l) => typ_of(*t) == leaf_typ(l),
            None => !(typ_of(*t) is Int || typ_of(*t) is Float || typ_of(*t) is Str
                || typ_of(*t) is Bool || typ_of(*t) is Unit),
        },
        *t == Ty::Float ==> r == Some(Leaf::Float),
{
    match t {
        Ty::Int => Some(Leaf::Int),
        Ty::Float => Some(Leaf::Float),
        Ty::Str => Some(Leaf::Str),
        Ty::Bool => Some(Leaf::Bool),
        Ty::Unit => Some(Leaf::Unit),
        _ => None,
    }
}

/// Whether the kinds `k` accept `t`, a constructor with no parts or a foreign type, as
/// `Unifier::constrain` decides it, or `None` for any other type.
fn allows_head(k: Kinds, t: &Ty) -> (r: Option<bool>)
    ensures
        r == Some(true) ==> leaf_ok(k.sort(), typ_of(*t)),
        *t == Ty::Float && !k.is_app() ==> r == Some(true),
        r is None ==> typ_of(*t) is Var || typ_of(*t) is Func || typ_of(*t) is Record
            || typ_of(*t) is Variant || typ_of(*t) is Rec,
        r == Some(false) && k.fragment() ==> kind_blocks(Some(k), typ_of(*t))
            || ordered_refuses_ty(k, typ_of(*t)),
{
    match t {
        Ty::Foreign(_) => Some(k.asks_only_eq()),
        _ => match leaf_of(t) {
            Some(l) => {
                let ok = k.allows(l);
                proof {
                    if ok {
                        lemma_leaf_ok_of(k.sort(), l);
                    }
                }
                Some(ok)
            },
            None => None,
        },
    }
}

proof fn lemma_kind_step_keeps(s0: &Store, sk: &Store, s: &Store, x: u32, y: Option<u32>)
    requires
        kind_step(s0, sk, x, y),
        s.kinds == sk.kinds,
        s.row_kinds == sk.row_kinds,
    ensures
        kind_step(s0, s, x, y),
{
    sk.lemma_sorts_follow_kinds(s, x, u32::MAX);
    if let Some(w) = y {
        sk.lemma_sorts_follow_kinds(s, w, u32::MAX);
    }
    assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        v != x && y != Some(v) implies s.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX) by {
        sk.lemma_sorts_follow_kinds(s, v, u32::MAX);
    }
}

/// The type `x` is bound to reads as satisfying the sort `x` had.
proof fn lemma_ssat_step(s0: &Store, s: &Store, x: u32, y: Option<u32>, tt: Typ)
    requires
        kind_step(s0, s, x, y),
        is_stuck(s0, tt),
        forall|v: u32| v != x ==> #[trigger] bound(s, v) == bound(s0, v),
        match y {
            Some(w) => tt == Typ::Var(w),
            None => s0.sort_at(x, u32::MAX) == Sort::Any || leaf_ok(s0.sort_at(x, u32::MAX), tt),
        },
    ensures
        ssat(s, s0.sort_at(x, u32::MAX), tt),
{
    reveal(ssat);
    if let Some(w) = y {
        assert(bound(s, w) == bound(s0, w));
        lemma_res_of_stuck(s, tt);
        assert(ssat_n(s, s0.sort_at(x, u32::MAX), tt, 0nat));
    } else if s0.sort_at(x, u32::MAX) == Sort::Any {
        lemma_ssat_any(s, tt);
        reveal(ssat);
    } else {
        lemma_res_of_stuck(s, tt);
        assert(ssat_n(s, s0.sort_at(x, u32::MAX), tt, 0nat));
    }
}

/// Binding `x` after the kinds step leaves a `good` store.
proof fn lemma_good_of_step(s0: &Store, s: &Store, x: u32, y: Option<u32>, tt: Typ)
    requires
        extends(s0, s),
        lacks_grow(s0, s),
        s.limit() == s0.limit(),
        kind_step(s0, s, x, y),
        bound(s0, x) is None,
        forall|v: u32| v != x ==> #[trigger] bound(s, v) == bound(s0, v),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s0, v),
        bound(s, x) == Some(tt),
        ssat(s, s0.sort_at(x, u32::MAX), tt),
    ensures
        good(s0, s),
{
    assert forall|v: u32| #![trigger bound(s, v)]
        bound(s, v) is None implies finer(s.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)) by {
        assert(v != x);
    }
    assert forall|v: u32| #![trigger bound(s, v)]
        bound(s0, v) is None && bound(s, v) is Some implies ssat(
        s,
        s0.sort_at(v, u32::MAX),
        bound(s, v)->Some_0,
    ) by {
        if v != x {
            assert(bound(s, v) == bound(s0, v));
        }
    }
    assert forall|v: u32| #![trigger rbound(s, v)]
        rbound(s0, v) is None && rbound(s, v) is Some implies rssat(
        s,
        s0.row_sort_at(v, u32::MAX),
        rbound(s, v)->Some_0,
    ) by {
        assert(rbound(s, v) == rbound(s0, v));
    }
    assert forall|v: u32| #![trigger rbound(s, v)]
        rbound(s, v) is None implies finer(
        s.row_sort_at(v, u32::MAX),
        s0.row_sort_at(v, u32::MAX),
    ) by {
        s0.lemma_row_sorts_follow_row_kinds(s, v, u32::MAX);
    }
}

/// A substitution that satisfies the old sorts and gives `x` and `y` the same image satisfies
/// the sorts after the kinds step.
proof fn lemma_sorted_step(sg: Subst, s0: &Store, s: &Store, x: u32, y: Option<u32>)
    requires
        sorted_by(sg, s0),
        kind_step(s0, s, x, y),
        match y {
            Some(w) => kall((sg.ty)(w), (sg.ty)(x)),
            None => true,
        },
    ensures
        sorted_by(sg, s),
{
    assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        exists|t: Typ| kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()) by {
        let tv = choose|t: Typ|
            kall((sg.ty)(v), t) && sat_b(sg, s0.sort_at(v, u32::MAX), t, Seq::empty());
        let tx = choose|t: Typ|
            kall((sg.ty)(x), t) && sat_b(sg, s0.sort_at(x, u32::MAX), t, Seq::empty());
        if v == x {
            lemma_kall_refl((sg.ty)(v));
            lemma_sat_any(sg, (sg.ty)(v), Seq::empty());
        } else if let Some(w) = y {
            if v == w {
                if s.sort_at(v, u32::MAX) == s0.sort_at(x, u32::MAX) {
                    lemma_kall_trans((sg.ty)(w), (sg.ty)(x), tx);
                }
            }
        }
    }
    assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
        exists|r: Rw| kr_all((sg.row)(v), r) && rsat_b(
            sg,
            s.row_sort_at(v, u32::MAX),
            r,
            Seq::empty(),
        ) by {
        s0.lemma_row_sorts_follow_row_kinds(s, v, u32::MAX);
    }
}

/// Every unbound variable's sort only got finer.
pub open spec fn sorts_ok(old: &Store, new: &Store) -> bool {
    forall|v: u32| #![trigger bound(new, v)]
        bound(new, v) is None ==> finer(new.sort_at(v, u32::MAX), old.sort_at(v, u32::MAX))
}

/// The sort `k` holds of what `t` reads as, with `d` levels of record fields to look into: a
/// variable the store leaves alone is at least as fine as `k`, a constructor with no parts
/// satisfies it, a record satisfies a sort of `sat` that asks of its fields (and a variant `Eq`)
/// when each field and the row's end satisfy it, and any other constructor is read as satisfying
/// only `Any`.
pub open spec fn ssat_n(s: &Store, k: Sort, t: Typ, d: nat) -> bool
    decreases d,
{
    k == Sort::Any || match res(s, t) {
        None => true,
        Some(h) => match h {
            Typ::Var(w) => finer(s.sort_at(w, u32::MAX), k),
            Typ::Int => leaf_sat(k, Leaf::Int),
            Typ::Float => leaf_sat(k, Leaf::Float),
            Typ::Str => leaf_sat(k, Leaf::Str),
            Typ::Bool => leaf_sat(k, Leaf::Bool),
            Typ::Unit => leaf_sat(k, Leaf::Unit),
            Typ::Foreign(_) => k == Sort::Eq,
            Typ::Record(r) => (k == Sort::Eq || k == Sort::Numeric || k == Sort::Quot) && d > 0
                && rssat_n(s, k, r, (d - 1) as nat),
            Typ::Variant(r) => k == Sort::Eq && d > 0 && rssat_n(s, k, r, (d - 1) as nat),
            _ => false,
        },
    }
}

/// `ssat_n` for a row: every entry's field, and the row variable it ends in. An entry of
/// uncertain presence is read as satisfying only `Any`.
pub open spec fn rssat_n(s: &Store, k: Sort, r: Rw, d: nat) -> bool
    decreases d,
{
    match rres(s, r) {
        None => true,
        Some(h) => match h {
            Rw::Empty => true,
            Rw::Var(v) => finer(s.row_sort_at(v, u32::MAX), k),
            Rw::Ext(_, f, _, rest) => d > 0 && ssat_n(s, k, *f, (d - 1) as nat) && rssat_n(
                s,
                k,
                *rest,
                (d - 1) as nat,
            ),
            Rw::Maybe(..) => false,
        },
    }
}

/// `ssat_n` at some depth.
#[verifier::opaque]
pub open spec fn ssat(s: &Store, k: Sort, t: Typ) -> bool {
    exists|d: nat| #[trigger] ssat_n(s, k, t, d)
}

/// Every type variable bound between `old` and `new` is bound to a type that reads as
/// satisfying the sort it had in `old`, and every row variable had sort `Any`.
pub open spec fn binds_sorted(old: &Store, new: &Store) -> bool {
    &&& forall|v: u32| #![trigger bound(new, v)]
        bound(old, v) is None && bound(new, v) is Some ==> ssat(
            new,
            old.sort_at(v, u32::MAX),
            bound(new, v)->Some_0,
        )
    &&& forall|v: u32| #![trigger rbound(new, v)]
        rbound(old, v) is None && rbound(new, v) is Some ==> rssat(
            new,
            old.row_sort_at(v, u32::MAX),
            rbound(new, v)->Some_0,
        )
}

/// Every unbound row variable's sort only got finer.
pub open spec fn rsorts_ok(old: &Store, new: &Store) -> bool {
    forall|v: u32| #![trigger rbound(new, v)]
        rbound(new, v) is None ==> finer(new.row_sort_at(v, u32::MAX), old.row_sort_at(v, u32::MAX))
}

/// `rssat_n` at some depth, or the sort is `Any`.
#[verifier::opaque]
pub open spec fn rssat(s: &Store, k: Sort, r: Rw) -> bool {
    k == Sort::Any || exists|d: nat| #[trigger] rssat_n(s, k, r, d)
}

proof fn lemma_rssat_any(s: &Store, r: Rw)
    ensures
        rssat(s, Sort::Any, r),
{
    reveal(rssat);
}

proof fn lemma_rssat_finer(s: &Store, a: Sort, b: Sort, r: Rw)
    requires
        finer(a, b),
        rssat(s, a, r),
    ensures
        rssat(s, b, r),
{
    reveal(rssat);
    if b != Sort::Any {
        assert(a != Sort::Any);
        let d = choose|d: nat| rssat_n(s, a, r, d);
        lemma_rssat_n_finer(s, a, b, r, d);
    }
}

proof fn lemma_ssat_any(s: &Store, t: Typ)
    ensures
        ssat(s, Sort::Any, t),
{
    reveal(ssat);
    assert(ssat_n(s, Sort::Any, t, 0nat));
}

proof fn lemma_ssat_n_mono(s: &Store, k: Sort, t: Typ, d: nat, e: nat)
    requires
        ssat_n(s, k, t, d),
        d <= e,
    ensures
        ssat_n(s, k, t, e),
    decreases d,
{
    if k != Sort::Any {
        match res(s, t) {
            Some(Typ::Record(r)) | Some(Typ::Variant(r)) => {
                lemma_rssat_n_mono(s, k, r, (d - 1) as nat, (e - 1) as nat);
            },
            _ => {},
        }
    }
}

proof fn lemma_rssat_n_mono(s: &Store, k: Sort, r: Rw, d: nat, e: nat)
    requires
        rssat_n(s, k, r, d),
        d <= e,
    ensures
        rssat_n(s, k, r, e),
    decreases d,
{
    if let Some(Rw::Ext(_, f, _, rest)) = rres(s, r) {
        lemma_ssat_n_mono(s, k, *f, (d - 1) as nat, (e - 1) as nat);
        lemma_rssat_n_mono(s, k, *rest, (d - 1) as nat, (e - 1) as nat);
    }
}

proof fn lemma_ssat_n_finer(s: &Store, a: Sort, b: Sort, t: Typ, d: nat)
    requires
        finer(a, b),
        ssat_n(s, a, t, d),
    ensures
        ssat_n(s, b, t, d),
    decreases d,
{
    if b != Sort::Any {
        match res(s, t) {
            None => {},
            Some(h) => match h {
                Typ::Var(w) => lemma_finer_trans(s.sort_at(w, u32::MAX), a, b),
                Typ::Int => lemma_leaf_sat_finer(a, b, Leaf::Int),
                Typ::Float => lemma_leaf_sat_finer(a, b, Leaf::Float),
                Typ::Str => lemma_leaf_sat_finer(a, b, Leaf::Str),
                Typ::Bool => lemma_leaf_sat_finer(a, b, Leaf::Bool),
                Typ::Unit => lemma_leaf_sat_finer(a, b, Leaf::Unit),
                Typ::Record(r) | Typ::Variant(r) => lemma_rssat_n_finer(s, a, b, r, (d - 1) as nat),
                _ => {},
            },
        }
    }
}

proof fn lemma_rssat_n_finer(s: &Store, a: Sort, b: Sort, r: Rw, d: nat)
    requires
        finer(a, b),
        a != Sort::Any,
        rssat_n(s, a, r, d),
    ensures
        rssat_n(s, b, r, d),
    decreases d,
{
    match rres(s, r) {
        Some(Rw::Var(v)) => lemma_finer_trans(s.row_sort_at(v, u32::MAX), a, b),
        Some(Rw::Ext(_, f, _, rest)) => {
            lemma_ssat_n_finer(s, a, b, *f, (d - 1) as nat);
            lemma_rssat_n_finer(s, a, b, *rest, (d - 1) as nat);
        },
        _ => {},
    }
}

proof fn lemma_ssat_finer(s: &Store, a: Sort, b: Sort, t: Typ)
    requires
        finer(a, b),
        ssat(s, a, t),
    ensures
        ssat(s, b, t),
{
    reveal(ssat);
    let d = choose|d: nat| ssat_n(s, a, t, d);
    lemma_ssat_n_finer(s, a, b, t, d);
}

/// What reads as satisfying a sort still does after the store grows as `good` says.
proof fn lemma_ssat_ext(old: &Store, new: &Store, k: Sort, t: Typ)
    requires
        extends(old, new),
        sorts_ok(old, new),
        binds_sorted(old, new),
        rsorts_ok(old, new),
        ssat(old, k, t),
    ensures
        ssat(new, k, t),
{
    reveal(ssat);
    let d = choose|d: nat| ssat_n(old, k, t, d);
    lemma_ssat_n_ext(old, new, k, t, d);
}

proof fn lemma_rssat_ext(old: &Store, new: &Store, k: Sort, r: Rw)
    requires
        extends(old, new),
        sorts_ok(old, new),
        binds_sorted(old, new),
        rsorts_ok(old, new),
        rssat(old, k, r),
    ensures
        rssat(new, k, r),
{
    reveal(rssat);
    if k != Sort::Any {
        let d = choose|d: nat| rssat_n(old, k, r, d);
        let e = lemma_rssat_n_ext(old, new, k, r, d);
    }
}

proof fn lemma_ssat_n_ext(old: &Store, new: &Store, k: Sort, t: Typ, d: nat)
    requires
        extends(old, new),
        sorts_ok(old, new),
        binds_sorted(old, new),
        rsorts_ok(old, new),
        ssat_n(old, k, t, d),
    ensures
        ssat(new, k, t),
    decreases d,
{
    reveal(ssat);
    if k == Sort::Any {
        lemma_ssat_any(new, t);
    } else {
        match res(old, t) {
            None => {
                lemma_res_none_ext(old, new, t);
                assert(ssat_n(new, k, t, 0nat));
            },
            Some(h) => {
                lemma_res_ext(old, new, t, h);
                lemma_res_stuck(old, t, h);
                match h {
                    Typ::Var(w) => match bound(new, w) {
                        None => {
                            lemma_res_of_stuck(new, h);
                            lemma_finer_trans(new.sort_at(w, u32::MAX), old.sort_at(w, u32::MAX), k);
                            assert(ssat_n(new, k, t, 0nat));
                        },
                        Some(u) => {
                            lemma_res_step(new, w, u);
                            lemma_ssat_finer(new, old.sort_at(w, u32::MAX), k, u);
                            let e = choose|e: nat| ssat_n(new, k, u, e);
                            assert(ssat_n(new, k, t, e));
                        },
                    },
                    Typ::Record(r) | Typ::Variant(r) => {
                        lemma_res_of_stuck(new, h);
                        let e = lemma_rssat_n_ext(old, new, k, r, (d - 1) as nat);
                        assert(ssat_n(new, k, t, e + 1));
                    },
                    _ => {
                        lemma_res_of_stuck(new, h);
                        assert(ssat_n(new, k, t, 0nat));
                    },
                }
            },
        }
    }
}

proof fn lemma_rssat_n_ext(old: &Store, new: &Store, k: Sort, r: Rw, d: nat) -> (e: nat)
    requires
        extends(old, new),
        sorts_ok(old, new),
        binds_sorted(old, new),
        rsorts_ok(old, new),
        k != Sort::Any,
        rssat_n(old, k, r, d),
    ensures
        rssat_n(new, k, r, e),
    decreases d,
{
    reveal(ssat);
    match rres(old, r) {
        None => {
            lemma_rres_none_ext(old, new, r);
            0
        },
        Some(h) => {
            lemma_rres_ext(old, new, r, h);
            lemma_rres_stuck(old, r, h);
            match h {
                Rw::Var(v) => {
                    assert(rbound(old, v) is None);
                    match rbound(new, v) {
                        None => {
                            lemma_rres_of_stuck(new, h);
                            lemma_finer_trans(
                                new.row_sort_at(v, u32::MAX),
                                old.row_sort_at(v, u32::MAX),
                                k,
                            );
                            0
                        },
                        Some(u) => {
                            lemma_rres_step(new, v, u);
                            lemma_rssat_finer(new, old.row_sort_at(v, u32::MAX), k, u);
                            reveal(rssat);
                            choose|e: nat| rssat_n(new, k, u, e)
                        },
                    }
                },
                Rw::Ext(_, f, _, rest) => {
                    lemma_rres_of_stuck(new, h);
                    lemma_ssat_n_ext(old, new, k, *f, (d - 1) as nat);
                    let e1 = choose|e: nat| ssat_n(new, k, *f, e);
                    let e2 = lemma_rssat_n_ext(old, new, k, *rest, (d - 1) as nat);
                    let m = if e1 > e2 { e1 } else { e2 };
                    lemma_ssat_n_mono(new, k, *f, e1, m);
                    lemma_rssat_n_mono(new, k, *rest, e2, m);
                    m + 1
                },
                _ => {
                    lemma_rres_of_stuck(new, h);
                    0
                },
            }
        },
    }
}

proof fn lemma_apply_res_k(sg: Subst, s: &Store, t: Typ, k: nat)
    requires
        respects(sg, s),
    ensures
        kall(apply(sg, t), apply(sg, res_k(s, t, k))),
    decreases k,
{
    lemma_kall_refl(apply(sg, t));
    if k > 0 {
        if let Typ::Var(v) = t {
            if let Some(u) = bound(s, v) {
                lemma_apply_res_k(sg, s, u, (k - 1) as nat);
                lemma_kall_trans(
                    apply(sg, t),
                    apply(sg, u),
                    apply(sg, res_k(s, u, (k - 1) as nat)),
                );
            }
        }
    }
}

proof fn lemma_apply_rres_k(sg: Subst, s: &Store, r: Rw, k: nat)
    requires
        respects(sg, s),
    ensures
        kr_all(apply_rw(sg, r), apply_rw(sg, rres_k(s, r, k))),
    decreases k,
{
    lemma_kr_all_refl(apply_rw(sg, r));
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_apply_rres_k(sg, s, u, (k - 1) as nat);
                lemma_kr_all_trans(
                    apply_rw(sg, r),
                    apply_rw(sg, u),
                    apply_rw(sg, rres_k(s, u, (k - 1) as nat)),
                );
            }
        }
    }
}

/// A row reads as its head under any substitution that extends the store.
proof fn lemma_apply_rres(sg: Subst, s: &Store, r: Rw, h: Rw)
    requires
        respects(sg, s),
        rres(s, r) == Some(h),
    ensures
        kr_all(apply_rw(sg, r), apply_rw(sg, h)),
{
    assert(exists|k: nat| rsettles(s, r, k));
    let k = choose|k: nat| rsettles(s, r, k);
    lemma_rres_is(s, r, k);
    lemma_apply_rres_k(sg, s, r, k);
}

/// A type reads as its head under any substitution that extends the store.
proof fn lemma_apply_res(sg: Subst, s: &Store, t: Typ, r: Typ)
    requires
        respects(sg, s),
        res(s, t) == Some(r),
    ensures
        kall(apply(sg, t), apply(sg, r)),
{
    assert(exists|k: nat| settles(s, t, k));
    let k = choose|k: nat| settles(s, t, k);
    lemma_res_is(s, t, k);
    lemma_apply_res_k(sg, s, t, k);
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

/// `t` reads as some finite type.
pub open spec fn has_reading(s: &Store, t: Typ) -> bool {
    exists|n: nat, u: Typ| reads(s, t, u, n)
}

/// Every type reads as a finite type: no chain of bindings is endless and no type contains
/// itself.
pub open spec fn fin(s: &Store) -> bool {
    forall|t: Typ| #[trigger] has_reading(s, t)
}

proof fn lemma_reads_mono(s: &Store, t: Typ, u: Typ, n: nat, m: nat)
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

proof fn lemma_reads_rw_mono(s: &Store, ra: Rw, ua: Rw, n: nat, m: nat)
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
proof fn lemma_reads_rw_of_res_eq(s: &Store, ra: Rw, rb: Rw, ua: Rw, n: nat)
    requires
        rres(s, ra) == rres(s, rb),
        reads_rw(s, rb, ua, n),
    ensures
        reads_rw(s, ra, ua, n),
{
    reveal_with_fuel(reads_rw, 2);
}

proof fn lemma_reads_args_mono(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, m: nat)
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

proof fn lemma_reads_args_at(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, i: int)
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

proof fn lemma_reads_args_all(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat)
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
proof fn lemma_reads_of_res_eq(s: &Store, t: Typ, t2: Typ, u: Typ, n: nat)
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
proof fn lemma_reads_bind(s: &Store, s2: &Store, g: Tgt, t: Typ, u: Typ, n: nat)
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

proof fn lemma_reads_rw_bind(s: &Store, s2: &Store, g: Tgt, ra: Rw, ua: Rw, n: nat)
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

proof fn lemma_reads_args_bind(s: &Store, s2: &Store, g: Tgt, xs: Seq<Typ>, us: Seq<Typ>, n: nat)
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

proof fn lemma_rebinds_grows(old: &Store, new: &Store, x: u32)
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

proof fn lemma_rrebinds_grows(old: &Store, new: &Store, x: u32)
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

proof fn lemma_fin_args(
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
proof fn lemma_fin_reads(s: &Store, s2: &Store, g: Tgt, tt: Typ, rr: Rw, t: Typ, u: Typ, n: nat)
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

proof fn lemma_fin_rw(s: &Store, s2: &Store, g: Tgt, tt: Typ, rr: Rw, ra: Rw, ua: Rw, n: nat)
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
proof fn lemma_fin_bind(s: &Store, s2: &Store, g: Tgt, tt: Typ, rr: Rw)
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
proof fn lemma_good_of_plain(old: &Store, new: &Store)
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

proof fn lemma_good_refl(a: &Store)
    ensures
        good(a, a),
{
}

proof fn lemma_lacks_same_grow(a: &Store, b: &Store)
    requires
        a.lacks == b.lacks,
    ensures
        lacks_grow(a, b),
{
    a.lemma_lacks_at_follows_lacks(b);
}

proof fn lemma_good_trans(a: &Store, b: &Store, c: &Store)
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

proof fn lemma_occ_free_var(s: &Store, g: Tgt, v: u32)
    requires
        bound(s, v) is None,
        leaf_free(Typ::Var(v), g),
    ensures
        occ_free(s, g, Typ::Var(v)),
{
    lemma_res_of_stuck(s, Typ::Var(v));
    reveal_with_fuel(reads, 2);
}

proof fn lemma_occ_free_bound(s: &Store, g: Tgt, v: u32, u: Typ)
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

proof fn lemma_occ_free_func(s: &Store, g: Tgt, xs: Seq<Typ>, r: Typ)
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

proof fn lemma_occ_free_vnt(s: &Store, g: Tgt, r: Rw)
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

proof fn lemma_occ_free_rcd(s: &Store, g: Tgt, r: Rw)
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

proof fn lemma_occ_free_rw_empty(s: &Store, g: Tgt)
    ensures
        occ_free_rw(s, g, Rw::Empty),
{
    lemma_rres_of_stuck(s, Rw::Empty);
    reveal_with_fuel(reads_rw, 2);
}

proof fn lemma_occ_free_rw_var(s: &Store, g: Tgt, v: u32)
    requires
        rbound(s, v) is None,
        leaf_free_rw(Rw::Var(v), g),
    ensures
        occ_free_rw(s, g, Rw::Var(v)),
{
    lemma_rres_of_stuck(s, Rw::Var(v));
    reveal_with_fuel(reads_rw, 2);
}

proof fn lemma_occ_free_rw_bound(s: &Store, g: Tgt, v: u32, u: Rw)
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

proof fn lemma_occ_free_rw_ext(s: &Store, g: Tgt, l: Seq<char>, t: Typ, f: Typ, rest: Rw)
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

proof fn lemma_occ_free_rw_maybe(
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
fn occurs_plain(s: &Store, x: TypeVar, row_t: bool, t: &Ty, depth: u32, work: &mut u32) -> (hit: bool)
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
fn occurs_row_plain(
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

/// Where the labels a row variable lacks end up when it is bound to a row.
pub enum Lack {
    /// A label the variable lacks shows on the row's spine,
    /// or the walk spent its budget: the rest of the unifier sees to the pair.
    Hit,
    /// A label the variable lacks shows on the row's spine as an extension, so no substitution
    /// that respects the store makes the variable the row.
    Clash,
    /// The row ends in `Empty`.
    Closed,
    /// The row ends in this unbound row variable.
    Tail(TypeVar),
}

/// A substitution that respects the store and lacks what `r` (substituted) lacks also lacks it
/// at the variable `u`: `u` ends the spine of `r`.
pub open spec fn tail_goal(s: &Store, r: Rw, u: u32) -> bool {
    forall|sg: Subst, l: Seq<char>|
        #![trigger rl(s, apply_rw(sg, r), l)]
        respects(sg, s) && rl(s, apply_rw(sg, r), l) ==> rl(s, (sg.row)(u), l)
}

/// Walks the spine of `row` through the row substitution, as `Unifier::lack` does, and reports
/// where it ends. A label that the row variable `x` lacks on the spine, or an entry of
/// uncertain presence, is a `Hit`. It writes nothing.
fn lack_tail(s: &Store, x: &TypeVar, row: &Row, depth: u32, work: &mut u32) -> (r: Lack)
    requires
        s.wf(),
        s.now(),
        depth > 0,
        rw_below(rw_of(*row), s.limit()),
    ensures
        match r {
            Lack::Tail(u) => u < s.limit() && rbound(s, u) is None && tail_goal(
                s,
                rw_of(*row),
                u,
            ),
            _ => true,
        },
        r is Clash ==> exists|l: Seq<char>|
            #![trigger s.lacks_at(*x, u32::MAX, l)]
            s.lacks_at(*x, u32::MAX, l) && forall|sg: Subst|
                respects(sg, s) ==> !rl(s, apply_rw(sg, rw_of(*row)), l),
        forall|s2: Store, l: Seq<char>|
            #![trigger rl_ex(&s2, rw_of(*row), l)]
            (r is Closed || r is Tail) && s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2) && (r
                is Tail ==> s2.lacks_at(r->Tail_0, u32::MAX, l) && rbound(&s2, r->Tail_0) is None)
                ==> rl_ex(&s2, rw_of(*row), l),
    decreases depth, 0nat,
{
    let mut cur: &Row = row;
    loop
        invariant
            s.wf(),
            s.now(),
            depth > 0,
            rw_below(rw_of(*cur), s.limit()),
            forall|u: u32| tail_goal(s, rw_of(*cur), u) ==> tail_goal(s, rw_of(*row), u),
            forall|sg: Subst, l: Seq<char>|
                #![trigger rl(s, apply_rw(sg, rw_of(*cur)), l)]
                respects(sg, s) && rl(s, apply_rw(sg, rw_of(*row)), l) ==> rl(
                    s,
                    apply_rw(sg, rw_of(*cur)),
                    l,
                ),
            forall|s2: Store, l: Seq<char>|
                #![trigger rl_ex(&s2, rw_of(*row), l)]
                s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2) && rl_ex(
                    &s2,
                    rw_of(*cur),
                    l,
                ) ==> rl_ex(&s2, rw_of(*row), l),
        decreases rw_of(*cur),
    {
        match cur {
            Row::Empty => {
                proof {
                    assert forall|s2: Store, l: Seq<char>|
                        s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2)
                            implies #[trigger] rl_ex(&s2, rw_of(*row), l) by {
                        assert(rw_of(*cur) == Rw::Empty);
                        assert(rl_rd(&s2, Rw::Empty, l, 0));
                    }
                }
                return Lack::Closed;
            },
            Row::Var(v) => match s.bound_row(v) {
                None => {
                    proof {
                        assert forall|sg: Subst, l: Seq<char>|
                            #![trigger rl(s, apply_rw(sg, rw_of(*cur)), l)]
                            respects(sg, s) && rl(s, apply_rw(sg, rw_of(*cur)), l) implies rl(
                            s,
                            (sg.row)(*v),
                            l,
                        ) by {
                            assert(rw_of(*cur) == Rw::Var(*v));
                        }
                        assert forall|s2: Store, l: Seq<char>|
                            s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2)
                                && s2.lacks_at(*v, u32::MAX, l) && rbound(&s2, *v) is None
                                implies #[trigger] rl_ex(&s2, rw_of(*row), l) by {
                            assert(rl_rd(&s2, rw_of(*cur), l, 0));
                        }
                    }
                    return Lack::Tail(*v);
                },
                Some(rc) => {
                    if depth == 1 || *work == 0 {
                        return Lack::Hit;
                    }
                    *work -= 1;
                    let inner: &Row = rc;
                    let found = lack_tail(s, x, inner, depth - 1, work);
                    proof {
                        assert forall|s2: Store, l: Seq<char>|
                            (found is Closed || found is Tail) && s.lacks_at(*x, u32::MAX, l)
                                && extends(s, &s2)
                                && lacks_grow(s, &s2) && (found is Tail ==> s2.lacks_at(
                                found->Tail_0,
                                u32::MAX,
                                l,
                            ) && rbound(&s2, found->Tail_0) is None) implies #[trigger] rl_ex(
                            &s2,
                            rw_of(*row),
                            l,
                        ) by {
                            assert(rl_ex(&s2, rw_of(*inner), l));
                            let m = choose|m: nat| rl_rd(&s2, rw_of(*inner), l, m);
                            assert(rbound(&s2, *v) == Some(rw_of(*inner)));
                            assert(rw_of(*cur) == Rw::Var(*v));
                            assert(rl_rd(&s2, rw_of(*cur), l, m + 1));
                        }
                    }
                    if matches!(found, Lack::Tail(_)) {
                        proof {
                            let u = found->Tail_0;
                            assert(rw_of(*cur) == Rw::Var(*v));
                            assert forall|sg: Subst, l: Seq<char>|
                                #![trigger rl(s, apply_rw(sg, rw_of(*cur)), l)]
                                respects(sg, s) && rl(s, apply_rw(sg, rw_of(*cur)), l) implies rl(
                                s,
                                (sg.row)(u),
                                l,
                            ) by {
                                assert(rbound(s, *v) == Some(rw_of(*inner)));
                                lemma_rl_kr(s, (sg.row)(*v), apply_rw(sg, rw_of(*inner)), l);
                            }
                        }
                    }
                    if matches!(found, Lack::Clash) {
                        proof {
                            let l = choose|l: Seq<char>|
                                s.lacks_at(*x, u32::MAX, l) && forall|sg: Subst|
                                    respects(sg, s) ==> !rl(s, apply_rw(sg, rw_of(*inner)), l);
                            assert(rw_of(*cur) == Rw::Var(*v));
                            assert(rbound(s, *v) == Some(rw_of(*inner)));
                            assert forall|sg: Subst|
                                respects(sg, s) implies !rl(
                                s,
                                apply_rw(sg, rw_of(*row)),
                                l,
                            ) by {
                                if rl(s, apply_rw(sg, rw_of(*row)), l) {
                                    assert(rl(s, apply_rw(sg, rw_of(*cur)), l));
                                    lemma_rl_kr(s, (sg.row)(*v), apply_rw(sg, rw_of(*inner)), l);
                                }
                            }
                        }
                    }
                    return found;
                },
            },
            Row::Extend { label, field: _field, method: _method, rest, .. } => {
                if *work == 0 {
                    return Lack::Hit;
                }
                let next: &Row = rest;
                if s.lacks_has(x, label) {
                    proof {
                        assert(rw_of(*cur) == Rw::Ext(
                            label@,
                            Box::new(typ_of(**_field)),
                            Box::new(typ_of(**_method)),
                            Box::new(rw_of(*next)),
                        ));
                        assert forall|sg: Subst|
                            respects(sg, s) implies !rl(s, apply_rw(sg, rw_of(*row)), label@) by {
                            if rl(s, apply_rw(sg, rw_of(*row)), label@) {
                                assert(rl(s, apply_rw(sg, rw_of(*cur)), label@));
                            }
                        }
                    }
                    return Lack::Clash;
                }
                *work -= 1;
                proof {
                    assert forall|sg: Subst, l: Seq<char>|
                        #![trigger rl(s, apply_rw(sg, rw_of(*next)), l)]
                        respects(sg, s) && rl(s, apply_rw(sg, rw_of(*row)), l) implies rl(
                        s,
                        apply_rw(sg, rw_of(*next)),
                        l,
                    ) by {
                        assert(rl(s, apply_rw(sg, rw_of(*cur)), l));
                    }
                    assert(rw_of(*cur) == Rw::Ext(
                        label@,
                        Box::new(typ_of(**_field)),
                        Box::new(typ_of(**_method)),
                        Box::new(rw_of(*next)),
                    ));
                    assert forall|s2: Store, l: Seq<char>|
                        s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2)
                            && rl_ex(&s2, rw_of(*next), l) implies #[trigger] rl_ex(
                        &s2,
                        rw_of(*row),
                        l,
                    ) by {
                        let m = choose|m: nat| rl_rd(&s2, rw_of(*next), l, m);
                        assert(label@ != l);
                        assert(rl_rd(&s2, rw_of(*cur), l, m));
                    }
                    assert forall|u: u32|
                        tail_goal(s, rw_of(*next), u) implies tail_goal(s, rw_of(*cur), u) by {
                        assert forall|sg: Subst, l: Seq<char>|
                            #![trigger rl(s, apply_rw(sg, rw_of(*cur)), l)]
                            respects(sg, s) && rl(s, apply_rw(sg, rw_of(*cur)), l) implies rl(
                            s,
                            (sg.row)(u),
                            l,
                        ) by {
                            assert(rl(s, apply_rw(sg, rw_of(*next)), l));
                        }
                    }
                }
                cur = next;
            },
            Row::Maybe { label, pres: _pres, field: _field, method: _method, rest } => {
                if *work == 0 || s.lacks_has(x, label) {
                    return Lack::Hit;
                }
                *work -= 1;
                let next: &Row = rest;
                proof {
                    assert forall|sg: Subst, l: Seq<char>|
                        #![trigger rl(s, apply_rw(sg, rw_of(*next)), l)]
                        respects(sg, s) && rl(s, apply_rw(sg, rw_of(*row)), l) implies rl(
                        s,
                        apply_rw(sg, rw_of(*next)),
                        l,
                    ) by {
                        assert(rw_of(*cur) == Rw::Maybe(
                            label@,
                            Box::new(Typ::Var(*_pres)),
                            Box::new(typ_of(**_field)),
                            Box::new(typ_of(**_method)),
                            Box::new(rw_of(*next)),
                        ));
                        assert(rl(s, apply_rw(sg, rw_of(*cur)), l));
                        lemma_rl_maybe_rest(s, apply_rw(sg, rw_of(*cur)), l);
                    }
                    assert(rw_of(*cur) == Rw::Maybe(
                        label@,
                        Box::new(Typ::Var(*_pres)),
                        Box::new(typ_of(**_field)),
                        Box::new(typ_of(**_method)),
                        Box::new(rw_of(*next)),
                    ));
                    assert forall|s2: Store, l: Seq<char>|
                        s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2)
                            && rl_ex(&s2, rw_of(*next), l) implies #[trigger] rl_ex(
                        &s2,
                        rw_of(*row),
                        l,
                    ) by {
                        let m = choose|m: nat| rl_rd(&s2, rw_of(*next), l, m);
                        assert(label@ != l);
                        assert(rl_rd(&s2, rw_of(*cur), l, m));
                    }
                    assert forall|u: u32|
                        tail_goal(s, rw_of(*next), u) implies tail_goal(s, rw_of(*cur), u) by {
                        assert forall|sg: Subst, l: Seq<char>|
                            #![trigger rl(s, apply_rw(sg, rw_of(*cur)), l)]
                            respects(sg, s) && rl(s, apply_rw(sg, rw_of(*cur)), l) implies rl(
                            s,
                            (sg.row)(u),
                            l,
                        ) by {
                            lemma_rl_maybe_rest(s, apply_rw(sg, rw_of(*cur)), l);
                            assert(rl(s, apply_rw(sg, rw_of(*next)), l));
                        }
                    }
                }
                cur = next;
            },
        }
    }
}

/// Giving the row variable `u`, which ends the spine of `other`, the labels `x` lacks keeps a
/// substitution that lacks them at `x` respecting the store.
proof fn lemma_inherit_respects(sg: Subst, s0: &Store, s1: &Store, x: u32, u: u32, other: Rw)
    requires
        respects(sg, s0),
        tail_goal(s0, other, u),
        kr_all((sg.row)(x), apply_rw(sg, other)),
        forall|v: u32, l: Seq<char>|
            #[trigger] s1.lacks_at(v, u32::MAX, l) == (s0.lacks_at(v, u32::MAX, l) || (v == u
                && s0.lacks_at(x, u32::MAX, l))),
        forall|v: u32| #[trigger] bound(s1, v) == bound(s0, v),
        forall|v: u32| #[trigger] rbound(s1, v) == rbound(s0, v),
        s1.kinds == s0.kinds,
        s1.row_kinds == s0.row_kinds,
    ensures
        respects(sg, s1),
{
    lemma_sorted_by_kinds(sg, s0, s1);
    assert(lacks_grow(s0, s1));
    lemma_respects_rwf(sg, s0, s1);
    assert forall|v: u32, l: Seq<char>| #![trigger s1.lacks_at(v, u32::MAX, l)]
        s1.lacks_at(v, u32::MAX, l) implies rl(s1, (sg.row)(v), l) by {
        if s0.lacks_at(v, u32::MAX, l) {
            lemma_rl_mono(s0, s1, (sg.row)(v), l);
        } else {
            assert(v == u && s0.lacks_at(x, u32::MAX, l));
            lemma_rl_kr(s0, (sg.row)(x), apply_rw(sg, other), l);
            lemma_rl_mono(s0, s1, (sg.row)(u), l);
        }
    }
    assert forall|v: u32, w: Typ| #![trigger bound(s1, v), apply(sg, w)]
        bound(s1, v) == Some(w) implies kall((sg.ty)(v), apply(sg, w)) by {
        assert(bound(s0, v) == Some(w));
    }
    assert forall|v: u32, w: Rw| #![trigger rbound(s1, v), apply_rw(sg, w)]
        rbound(s1, v) == Some(w) implies kr_all((sg.row)(v), apply_rw(sg, w)) by {
        assert(rbound(s0, v) == Some(w));
    }
}

/// A store that binds nothing new and whose lacks sets only grew keeps every reading.
proof fn lemma_tail_goal_ext(s0: &Store, s1: &Store, r: Rw, u: u32)
    requires
        extends(s0, s1),
        s0.lacks == s1.lacks,
        s0.kinds == s1.kinds,
        s0.row_kinds == s1.row_kinds,
        tail_goal(s0, r, u),
    ensures
        tail_goal(s1, r, u),
{
    s0.lemma_lacks_at_follows_lacks(s1);
    lemma_lacks_same_grow(s0, s1);
    lemma_lacks_same_grow(s1, s0);
    assert forall|sg: Subst, l: Seq<char>|
        #![trigger rl(s1, apply_rw(sg, r), l)]
        respects(sg, s1) && rl(s1, apply_rw(sg, r), l) implies rl(s1, (sg.row)(u), l) by {
        lemma_sorted_by_kinds(sg, s1, s0);
        lemma_respects_rwf(sg, s1, s0);
        assert forall|v: u32, w: Typ| #![trigger bound(s0, v), apply(sg, w)]
            bound(s0, v) == Some(w) implies kall((sg.ty)(v), apply(sg, w)) by {
            assert(bound(s1, v) == Some(w));
        }
        assert forall|v: u32, w: Rw| #![trigger rbound(s0, v), apply_rw(sg, w)]
            rbound(s0, v) == Some(w) implies kr_all((sg.row)(v), apply_rw(sg, w)) by {
            assert(rbound(s1, v) == Some(w));
        }
        assert forall|v: u32, m: Seq<char>| #![trigger s0.lacks_at(v, u32::MAX, m)]
            s0.lacks_at(v, u32::MAX, m) implies rl(s0, (sg.row)(v), m) by {
            assert(s1.lacks_at(v, u32::MAX, m));
            lemma_rl_mono(s1, s0, (sg.row)(v), m);
        }
        lemma_rl_mono(s1, s0, apply_rw(sg, r), l);
        lemma_rl_mono(s0, s1, (sg.row)(u), l);
    }
}

/// Gives the row variable that ends the spine of the row `x` was bound to the labels `x`
/// lacks, as `Unifier::lack` does.
fn pass_lacks(s: &mut Store, x: &TypeVar, lack: &Lack)
    requires
        old(s).wf(),
        old(s).now(),
        lack is Tail ==> lack->Tail_0 < old(s).limit(),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).subst == old(s).subst,
        final(s).row_subst == old(s).row_subst,
        final(s).kinds == old(s).kinds,
        final(s).row_kinds == old(s).row_kinds,
        forall|v: u32| #[trigger] bound(&*final(s), v) == bound(&*old(s), v),
        forall|v: u32| #[trigger] rbound(&*final(s), v) == rbound(&*old(s), v),
        good(&*old(s), &*final(s)),
        fin(&*old(s)) ==> fin(&*final(s)),
        lack is Tail ==> forall|v: u32, l: Seq<char>|
            #[trigger] final(s).lacks_at(v, u32::MAX, l) == (old(s).lacks_at(v, u32::MAX, l) || (v
                == lack->Tail_0 && old(s).lacks_at(*x, u32::MAX, l))),
        !(lack is Tail) ==> *final(s) == *old(s),
        frag_store(&*old(s)) ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
    }
    if let Lack::Tail(u) = lack {
        s.inherit_lacks(x, *u);
        proof {
            if frag_store(&s0) {
                lemma_frag_lacks(&s0, s);
            }
            s.lemma_typ_at_follows_subst(&s0);
            s.lemma_row_at_follows_row_subst(&s0);
            assert forall|v: u32| #[trigger] bound(s, v) == bound(&s0, v) by {}
            assert forall|v: u32| #[trigger] rbound(s, v) == rbound(&s0, v) by {}
            assert(extends(&s0, s));
            assert(lacks_grow(&s0, s));
            assert forall|v: u32| #![trigger bound(s, v)]
                bound(&s0, v) is None && bound(s, v) is Some implies s0.sort_at(
                v,
                u32::MAX,
            ) == Sort::Any by {}
            assert forall|v: u32| #![trigger rbound(s, v)]
                rbound(&s0, v) is None && rbound(s, v) is Some implies s0.row_sort_at(
                v,
                u32::MAX,
            ) == Sort::Any by {}
            lemma_good_of_plain(&s0, s);
            if fin(&s0) {
                lemma_fin_bind(&s0, s, Tgt::None, Typ::Unit, Rw::Empty);
            }
        }
    }
}

/// A substitution that respects the store and makes two types the same, one reading as the
/// variable `x` and the other as `t`, gives `x` what it gives `t`.
proof fn lemma_unify_var(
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

/// The same for rows: a row variable `x` and a row `ro`.
proof fn lemma_unify_rvar(
    sg: Subst,
    s: &Store,
    ra: Rw,
    rb: Rw,
    rx: Rw,
    ro: Rw,
    x: u32,
    h: Rw,
    var_first: bool,
)
    requires
        respects(sg, s),
        unifies_rw(sg, ra, rb),
        var_first ==> rx == ra && ro == rb,
        !var_first ==> rx == rb && ro == ra,
        rres(s, rx) == Some(Rw::Var(x)),
        rres(s, ro) == Some(h),
    ensures
        kr_all((sg.row)(x), apply_rw(sg, h)),
{
    lemma_apply_rres(sg, s, rx, Rw::Var(x));
    lemma_apply_rres(sg, s, ro, h);
    if !var_first {
        lemma_kr_all_sym(apply_rw(sg, ra), apply_rw(sg, rb));
    }
    assert(apply_rw(sg, Rw::Var(x)) == (sg.row)(x));
    lemma_kr_all_sym(apply_rw(sg, rx), (sg.row)(x));
    lemma_kr_all_trans((sg.row)(x), apply_rw(sg, rx), apply_rw(sg, ro));
    lemma_kr_all_trans((sg.row)(x), apply_rw(sg, ro), apply_rw(sg, h));
}

/// A row that `rfind_k` finds an entry in reads, under a substitution that respects the store, as
/// that entry in front of the rest, up to `req`.
proof fn lemma_rfind_apply(sg: Subst, s: &Store, r: Rw, l: Seq<char>, k: nat)
    requires
        respects(sg, s),
        rfind_k(s, r, l, k) is Some,
    ensures
        match rfind_k(s, r, l, k) {
            Some((ft, fm, fr)) => kr_all(
                apply_rw(sg, r),
                Rw::Ext(
                    l,
                    Box::new(apply(sg, ft)),
                    Box::new(apply(sg, fm)),
                    Box::new(apply_rw(sg, fr)),
                ),
            ),
            None => true,
        },
    decreases k,
{
    reveal_with_fuel(rfind_k, 2);
    if let Some(Rw::Ext(l2, t, m, rest)) = rres(s, r) {
        let h = Rw::Ext(l2, t, m, rest);
        lemma_apply_rres(sg, s, r, h);
        if l2 != l {
            lemma_rfind_apply(sg, s, *rest, l, (k - 1) as nat);
            let (ft, fm, fr1) = rfind_k(s, *rest, l, (k - 1) as nat)->Some_0;
            let (at, am) = (apply(sg, *t), apply(sg, *m));
            let (aft, afm, f) = (apply(sg, ft), apply(sg, fm), apply_rw(sg, fr1));
            let inner = Rw::Ext(l, Box::new(aft), Box::new(afm), Box::new(f));
            let x1 = apply_rw(sg, h);
            let x2 = Rw::Ext(l2, Box::new(at), Box::new(am), Box::new(inner));
            let y = Rw::Ext(
                l,
                Box::new(aft),
                Box::new(afm),
                Box::new(Rw::Ext(l2, Box::new(at), Box::new(am), Box::new(f))),
            );
            lemma_kall_refl(at);
            lemma_kall_refl(am);
            lemma_kr_all_cons(l2, at, am, apply_rw(sg, *rest), at, am, inner);
            lemma_kr_all_trans(apply_rw(sg, r), x1, x2);
            reveal_with_fuel(rfind_t, 3);
            assert(rfind_t(y, l2) == Some((at, am, inner)));
            lemma_kr_all_refl(inner);
            lemma_kr_all_find(l2, at, am, inner, y);
            lemma_kr_all_trans(apply_rw(sg, r), x2, y);
        }
    }
}

/// Two rows that start with entries of one label, made the same by a substitution that respects
/// the store, have the same field, flag and rest.
proof fn lemma_unify_rows_cons(
    sg: Subst,
    s: &Store,
    ra: Rw,
    rb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    fb: Typ,
    mb: Typ,
    nb: Rw,
)
    requires
        respects(sg, s),
        unifies_rw(sg, ra, rb),
        rres(s, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s, rb) == Some(Rw::Ext(l, Box::new(fb), Box::new(mb), Box::new(nb))),
    ensures
        unifies(sg, fa, fb),
        unifies(sg, ma, mb),
        unifies_rw(sg, na, nb),
{
    let (ha, hb) = (
        Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na)),
        Rw::Ext(l, Box::new(fb), Box::new(mb), Box::new(nb)),
    );
    lemma_apply_rres(sg, s, ra, ha);
    lemma_apply_rres(sg, s, rb, hb);
    lemma_kr_all_via(apply_rw(sg, ra), apply_rw(sg, rb), apply_rw(sg, ha), apply_rw(sg, hb));
    lemma_kr_all_cons(
        l,
        apply(sg, fa),
        apply(sg, ma),
        apply_rw(sg, na),
        apply(sg, fb),
        apply(sg, mb),
        apply_rw(sg, nb),
    );
}

/// Two rows, the first starting with an entry and the second holding an entry of that label that
/// `rfind_k` finds, made the same by a substitution that respects the store: the entries and the
/// rows without them are made the same.
proof fn lemma_unify_rows_swap(
    sg: Subst,
    s: &Store,
    ra: Rw,
    rb: Rw,
    hb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    fb: Typ,
    mb: Typ,
    nb: Rw,
    k: nat,
)
    requires
        respects(sg, s),
        unifies_rw(sg, ra, rb),
        rres(s, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s, rb) == Some(hb),
        rfind_k(s, hb, l, k) == Some((fb, mb, nb)),
    ensures
        unifies(sg, fa, fb),
        unifies(sg, ma, mb),
        unifies_rw(sg, na, nb),
{
    let ha = Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na));
    lemma_apply_rres(sg, s, ra, ha);
    lemma_apply_rres(sg, s, rb, hb);
    lemma_rfind_apply(sg, s, hb, l, k);
    let hf = Rw::Ext(
        l,
        Box::new(apply(sg, fb)),
        Box::new(apply(sg, mb)),
        Box::new(apply_rw(sg, nb)),
    );
    lemma_kr_all_via(apply_rw(sg, ra), apply_rw(sg, rb), apply_rw(sg, ha), apply_rw(sg, hb));
    lemma_kr_all_refl(apply_rw(sg, ha));
    lemma_kr_all_via(apply_rw(sg, ha), apply_rw(sg, hb), apply_rw(sg, ha), hf);
    lemma_kr_all_cons(
        l,
        apply(sg, fa),
        apply(sg, ma),
        apply_rw(sg, na),
        apply(sg, fb),
        apply(sg, mb),
        apply_rw(sg, nb),
    );
}

/// Two functions that one substitution makes the same take the same number of arguments.
proof fn lemma_func_apply_len(sg: Subst, t: Typ, u: Typ)
    requires
        t is Func,
        u is Func,
        t->Func_0.len() != u->Func_0.len(),
    ensures
        !kall(apply(sg, t), apply(sg, u)),
{
    assert(apply(sg, t)->Func_0.len() == t->Func_0.len());
    assert(apply(sg, u)->Func_0.len() == u->Func_0.len());
    if let (Typ::Func(xs, r), Typ::Func(ys, q)) = (apply(sg, t), apply(sg, u)) {
        lemma_kall_func(xs, *r, ys, *q);
    }
}

/// What a substitution that makes two functions the same makes of their parts. `p` and `q`
/// are the functions the types `tp` and `tq` read as.
proof fn lemma_func_unifies(sg: Subst, s: &Store, tp: Typ, tq: Typ, p: Ty, q: Ty)
    requires
        respects(sg, s),
        p is Func,
        q is Func,
        res(s, tp) == Some(typ_of(p)),
        res(s, tq) == Some(typ_of(q)),
        unifies(sg, tp, tq),
        typ_below(typ_of(p), s.limit()),
        typ_below(typ_of(q), s.limit()),
    ensures
        p->Func_0@.len() == q->Func_0@.len() ==> {
            &&& forall|j: int|
                0 <= j < p->Func_0@.len() ==> #[trigger] unifies(
                    sg,
                    typ_of(q->Func_0@[j]),
                    typ_of(p->Func_0@[j]),
                )
            &&& unifies(sg, ret_typ(p), ret_typ(q))
        },
{
    lemma_apply_res(sg, s, tp, typ_of(p));
    lemma_apply_res(sg, s, tq, typ_of(q));
    lemma_kall_sym(apply(sg, tp), apply(sg, typ_of(p)));
    lemma_kall_trans(apply(sg, typ_of(p)), apply(sg, tp), apply(sg, tq));
    lemma_kall_trans(apply(sg, typ_of(p)), apply(sg, tq), apply(sg, typ_of(q)));
    let (n, m) = (p->Func_0@.len(), q->Func_0@.len());
    lemma_args_of(p, n);
    lemma_args_of(q, m);
    let (xt, yt) = (args_of(p, n), args_of(q, m));
    assert(typ_of(p) == Typ::Func(xt, Box::new(ret_typ(p))));
    assert(typ_of(q) == Typ::Func(yt, Box::new(ret_typ(q))));
    if n == m {
        let (ap, aq) = (apply(sg, typ_of(p)), apply(sg, typ_of(q)));
        if let (Typ::Func(axs, ar), Typ::Func(ays, aq2)) = (ap, aq) {
            lemma_kall_func(axs, *ar, ays, *aq2);
            assert forall|j: int|
                0 <= j < n implies #[trigger] unifies(
                sg,
                typ_of(q->Func_0@[j]),
                typ_of(p->Func_0@[j]),
            ) by {
                assert(axs[j] == apply(sg, xt[j]));
                assert(ays[j] == apply(sg, yt[j]));
                lemma_kall_sym(axs[j], ays[j]);
            }
        }
    }
}

/// Two types that differ in head, neither a variable nor outside the fragment, are made
/// different by every substitution.
proof fn lemma_clash(sg: Subst, p: Ty, q: Ty)
    requires
        !(p is Var),
        !(q is Var),
        !outside(p),
        !outside(q),
        !(p is Func && q is Func),
        !(p is Record && q is Record),
        !(p is Variant && q is Variant),
        typ_of(p) != typ_of(q),
    ensures
        !unifies(sg, typ_of(p), typ_of(q)),
{
    let (ap, aq) = (apply(sg, typ_of(p)), apply(sg, typ_of(q)));
    assert(ap is Func <==> p is Func);
    assert(aq is Func <==> q is Func);
    assert(ap is Record <==> p is Record);
    assert(aq is Record <==> q is Record);
    assert(ap is Variant <==> p is Variant);
    assert(aq is Variant <==> q is Variant);
    if ap == aq {
        assert(typ_of(p) == typ_of(q));
    }
    lemma_kall_clash(ap, aq);
}

#[verifier::external_body]
fn same_label(a: &String, b: &String) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    a == b
}

/// Binding the unbound row variable `x`, which `ra` reads as, to the head `h` that `rb` reads
/// as makes the two read the same.
proof fn lemma_bind_row_sound(s: &Store, s2: &Store, ra: Rw, rb: Rw, x: u32, h: Rw)
    requires
        extends(s, s2),
        rres(s, ra) == Some(Rw::Var(x)),
        rres(s, rb) == Some(h),
        rbound(s2, x) == Some(h),
    ensures
        forall|n: nat| #[trigger] eqv_rw(s2, ra, rb, n),
{
    lemma_rres_ext(s, s2, ra, Rw::Var(x));
    lemma_rres_ext(s, s2, rb, h);
    lemma_rres_step(s2, x, h);
    assert forall|n: nat| #[trigger] eqv_rw(s2, ra, rb, n) by {
        lemma_eqv_rw_of_res_eq(s2, ra, rb, n);
    }
}

/// Whether the head is a constant: `Int`, `Float`, `Str`, `Bool` or `Unit`.
pub open spec fn constant(t: Ty) -> bool {
    matches!(t, Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_))
}

fn is_leaf(t: &Ty) -> (r: bool)
    ensures
        r == (t is Var || constant(*t)),
{
    matches!(t, Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_))
}

/// Makes two presences agree as `Unifier::unify_presence` does when neither reads as absent: a
/// variable takes the other presence (the first side's variable when both are variables). A
/// presence that is not a variable or `Unit`, or a variable that has kinds, leaves the store as
/// it was and gives `false`: the entry goes to the rest of the unifier. Like the old code this
/// takes no budget and no fresh id, and raises no failure.
fn unify_pres<O: Outside>(s: &mut Store, out: &mut O, a: &Ty, b: &Ty) -> (ok: bool)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
    ensures
        final(out).assumed() == old(out).assumed(),
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        !ok ==> *final(s) == *old(s),
        ok ==> good(&*old(s), &*final(s)),
        ok ==> res(&*final(s), typ_of(*a)) is Some && res(&*final(s), typ_of(*a)) == res(
            &*final(s),
            typ_of(*b),
        ),
        fin(&*old(s)) && ok ==> fin(&*final(s)),
        ok ==> pres_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        frag_store(&*old(s)) && ok ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
        lemma_pres_out_refl(&s0, typ_of(*a), typ_of(*b));
    }
    let ha = head(s, a);
    let hb = head(s, b);
    if matches!(ha, Head::Lost) || matches!(hb, Head::Lost) {
        return false;
    }
    let a_ref: &Ty = match &ha {
        Head::Shared(rc) => rc,
        _ => a,
    };
    let b_ref: &Ty = match &hb {
        Head::Shared(rc) => rc,
        _ => b,
    };
    let ghost (ta, tb) = (typ_of(*a), typ_of(*b));
    proof {
        assert(res(&s0, ta) == Some(typ_of(*a_ref)));
        assert(res(&s0, tb) == Some(typ_of(*b_ref)));
    }
    match (a_ref, b_ref) {
        (Ty::Var(x), Ty::Var(y)) if *x == *y => {
            return true;
        },
        (Ty::Unit, Ty::Unit) => {
            return true;
        },
        _ => {},
    }
    let (x, other): (TypeVar, &Ty) = match (a_ref, b_ref) {
        (Ty::Var(x), Ty::Var(_)) | (Ty::Var(x), Ty::Unit) => (*x, b_ref),
        (Ty::Unit, Ty::Var(y)) => (*y, a_ref),
        _ => {
            return false;
        },
    };
    let ghost var_first = a_ref is Var;
    proof {
        let tx = if var_first { ta } else { tb };
        let tt = if var_first { tb } else { ta };
        assert(res(&s0, tx) == Some(Typ::Var(x)));
        assert(res(&s0, tt) == Some(typ_of(*other)));
        lemma_res_stuck(&s0, tx, Typ::Var(x));
        assert(other is Unit || other is Var);
    }
    if !s.is_unkinded(&x) {
        return false;
    }
    let ghost tx = if var_first { ta } else { tb };
    let ghost tt = if var_first { tb } else { ta };
    proof {
        match *other {
            Ty::Var(y) => {
                assert(y != x);
                assert(bound(&s0, y) is None) by {
                    lemma_res_stuck(&s0, tt, typ_of(*other));
                }
                lemma_occ_free_var(&s0, Tgt::Ty(x), y);
            },
            _ => {
                lemma_occ_free_const(&s0, Tgt::Ty(x), typ_of(*other));
            },
        }
    }
    let bound_ty = Rc::new(copy_ty(other));
    out.binding(s, x, &bound_ty);
    s.bind_ty(x, bound_ty);
    proof {
        if frag_store(&s0) {
            lemma_frag_bind(&s0, s, x, typ_of(*other));
        }
    }
    proof {
        s.lemma_row_at_follows_row_subst(&s0);
        assert forall|v: u32| #![trigger rbound(s, v)] rbound(&s0, v) is Some implies rbound(
            s,
            v,
        ) == rbound(&s0, v) by {}
        assert forall|v: u32| #![trigger bound(s, v)]
            bound(&s0, v) is None && bound(s, v) is Some implies s0.sort_at(
            v,
            u32::MAX,
        ) == Sort::Any by {
            if v != x {
                assert(bound(s, v) == bound(&s0, v));
            }
        }
        assert forall|v: u32| #[trigger] rbound(s, v) == rbound(&s0, v) by {}
        assert(rebinds(&s0, s, x));
        lemma_rebinds_grows(&s0, s, x);
        lemma_lacks_same_grow(&s0, s);
        s0.lemma_lacks_at_follows_lacks(s);
        lemma_good_of_plain(&s0, s);
        if fin(&s0) {
            lemma_fin_bind(&s0, s, Tgt::Ty(x), typ_of(*other), Rw::Empty);
        }
        lemma_res_ext(&s0, s, tx, Typ::Var(x));
        lemma_res_ext(&s0, s, tt, typ_of(*other));
        lemma_res_step(s, x, typ_of(*other));
        match *other {
            Ty::Var(y) => {
                assert(bound(s, y) == bound(&s0, y));
                lemma_res_of_stuck(s, typ_of(*other));
            },
            _ => {
                lemma_res_of_stuck(s, typ_of(*other));
            },
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies #[trigger] respects(sg, s) by {
            lemma_sorted_by_kinds(sg, &s0, s);
            lemma_respects_rwf(sg, &s0, s);
            lemma_unify_var(sg, &s0, ta, tb, tx, tt, x, typ_of(*other), var_first);
            assert forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
                bound(s, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
                if v != x {
                    assert(bound(s, v) == bound(&s0, v));
                }
            }
            assert forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
                rbound(s, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
                assert(rbound(s, v) == rbound(&s0, v));
            }
            assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
                s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
                lemma_rl_mono(&s0, s, (sg.row)(v), l);
            }
        }
        lemma_mg_pres_bind(&s0, s, ta, tb, tx, tt, x, typ_of(*other));
    }
    true
}

/// Binds a presence that reads as a variable with no kinds to absent (`Bool`), as the old code
/// does for an entry of uncertain presence that meets a closed end. A presence that is anything
/// else, or a variable that has kinds, leaves the store as it was and gives `false`.
fn absent_pres<O: Outside>(s: &mut Store, out: &mut O, a: &Ty) -> (ok: bool)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
    ensures
        final(out).assumed() == old(out).assumed(),
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        !ok ==> *final(s) == *old(s),
        ok ==> good(&*old(s), &*final(s)),
        ok ==> res(&*final(s), typ_of(*a)) == Some(Typ::Bool),
        ok ==> forall|t: Typ|
            #![trigger res(&*final(s), t)]
            res(&*old(s), t) == res(&*old(s), typ_of(*a)) ==> res(&*final(s), t) == Some(
                Typ::Bool,
            ),
        fin(&*old(s)) && ok ==> fin(&*final(s)),
        ok ==> pres_out(&*old(s), &*final(s), typ_of(*a), Typ::Bool),
        frag_store(&*old(s)) && ok ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
    }
    let ha = head(s, a);
    if matches!(ha, Head::Lost) {
        return false;
    }
    let a_ref: &Ty = match &ha {
        Head::Shared(rc) => rc,
        _ => a,
    };
    let ghost ta = typ_of(*a);
    proof {
        assert(res(&s0, ta) == Some(typ_of(*a_ref)));
    }
    let x: TypeVar = match a_ref {
        Ty::Var(x) => *x,
        _ => {
            return false;
        },
    };
    proof {
        lemma_res_stuck(&s0, ta, Typ::Var(x));
    }
    if !s.is_unkinded(&x) {
        return false;
    }
    proof {
        lemma_occ_free_const(&s0, Tgt::Ty(x), Typ::Bool);
    }
    out.binding(s, x, &Ty::Bool);
    s.bind_ty(x, Rc::new(Ty::Bool));
    proof {
        if frag_store(&s0) {
            lemma_frag_bind(&s0, s, x, Typ::Bool);
        }
    }
    proof {
        s.lemma_row_at_follows_row_subst(&s0);
        assert forall|v: u32| #![trigger rbound(s, v)] rbound(&s0, v) is Some implies rbound(
            s,
            v,
        ) == rbound(&s0, v) by {}
        assert forall|v: u32| #![trigger bound(s, v)]
            bound(&s0, v) is None && bound(s, v) is Some implies s0.sort_at(
            v,
            u32::MAX,
        ) == Sort::Any by {
            if v != x {
                assert(bound(s, v) == bound(&s0, v));
            }
        }
        assert forall|v: u32| #[trigger] rbound(s, v) == rbound(&s0, v) by {}
        assert(rebinds(&s0, s, x));
        lemma_rebinds_grows(&s0, s, x);
        lemma_lacks_same_grow(&s0, s);
        s0.lemma_lacks_at_follows_lacks(s);
        lemma_good_of_plain(&s0, s);
        if fin(&s0) {
            lemma_fin_bind(&s0, s, Tgt::Ty(x), Typ::Bool, Rw::Empty);
        }
        lemma_res_ext(&s0, s, ta, Typ::Var(x));
        lemma_res_step(s, x, Typ::Bool);
        lemma_res_of_stuck(s, Typ::Bool);
        assert forall|t: Typ|
            #![trigger res(&*s, t)]
            res(&s0, t) == res(&s0, ta) implies res(&*s, t) == Some(Typ::Bool) by {
            lemma_res_ext(&s0, s, t, Typ::Var(x));
        }
        lemma_res_of_stuck(&s0, Typ::Bool);
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, Typ::Bool) implies #[trigger] respects(
            sg,
            s,
        ) by {
            lemma_sorted_by_kinds(sg, &s0, s);
            lemma_respects_rwf(sg, &s0, s);
            lemma_unify_var(sg, &s0, ta, Typ::Bool, ta, Typ::Bool, x, Typ::Bool, true);
            assert forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
                bound(s, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
                if v != x {
                    assert(bound(s, v) == bound(&s0, v));
                }
            }
            assert forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
                rbound(s, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
                assert(rbound(s, v) == rbound(&s0, v));
            }
            assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
                s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
                lemma_rl_mono(&s0, s, (sg.row)(v), l);
            }
        }
        lemma_mg_pres_bind(&s0, s, ta, Typ::Bool, ta, Typ::Bool, x, Typ::Bool);
    }
    true
}

/// Makes two method flags agree as `Unifier::unify_method` does: a variable takes the other
/// flag, and two constants that differ raise `MethodFlag` for `label`. A flag that is not a
/// variable or a constant, a variable that has kinds, or an occurs hit leaves the store as it
/// was and is not `plain`: the caller hands the entry to the rest of the unifier. Like the old
/// code this raises no budget failure, takes no fresh id and does not note the binding.
fn unify_flag<O: Outside>(s: &mut Store, out: &mut O, label: &str, a: &Ty, b: &Ty) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        !r.plain ==> *final(s) == *old(s),
        final(out).assumed() == old(out).assumed(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        r.plain ==> forall|sg: Subst|
            #![trigger respects(sg, &*final(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> respects(
                sg,
                &*final(s),
            ),
        r.plain && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean ==> flag_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        !r.plain ==> r.gap@ != Gap::None,
        frag_store(&*old(s)) && r.plain ==> frag_store(&*final(s)),
        r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    proof {
        lemma_good_refl(&s0);
        lemma_flag_out_refl(&s0, typ_of(*a), typ_of(*b));
    }
    let ha = head(s, a);
    let hb = head(s, b);
    if matches!(ha, Head::Lost) || matches!(hb, Head::Lost) {
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Limit) };
    }
    let a_ref: &Ty = match &ha {
        Head::Shared(rc) => rc,
        _ => a,
    };
    let b_ref: &Ty = match &hb {
        Head::Shared(rc) => rc,
        _ => b,
    };
    let ghost (ta, tb) = (typ_of(*a), typ_of(*b));
    proof {
        assert(res(&s0, ta) == Some(typ_of(*a_ref)));
        assert(res(&s0, tb) == Some(typ_of(*b_ref)));
        assert(typ_below(typ_of(*a_ref), s0.limit()));
        assert(typ_below(typ_of(*b_ref), s0.limit()));
        assert forall|sg: Subst| respects(sg, &s0) implies kall(
            apply(sg, ta),
            apply(sg, typ_of(*a_ref)),
        ) && kall(apply(sg, tb), apply(sg, typ_of(*b_ref))) by {
            lemma_apply_res(sg, &s0, ta, typ_of(*a_ref));
            lemma_apply_res(sg, &s0, tb, typ_of(*b_ref));
        }
    }
    match (a_ref, b_ref) {
        (Ty::Var(x), Ty::Var(y)) if *x == *y => {
            proof {
                assert(typ_of(*a_ref) == typ_of(*b_ref));
                lemma_sound_of_res_eq(&s0, ta, tb);
                lemma_gives_of_sound(&s0, out.assumed(), ta, tb);
            }
            return Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
        },
        _ => {},
    }
    if matches!(a_ref, Ty::Var(_)) || matches!(b_ref, Ty::Var(_)) {
        let (x, other): (TypeVar, &Ty) = match a_ref {
            Ty::Var(x) => (*x, b_ref),
            _ => match b_ref {
                Ty::Var(x) => (*x, a_ref),
                _ => (0, a_ref),
            },
        };
        let ghost var_first = a_ref is Var;
        if !is_leaf(other) {
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
        }
        proof {
            let tx = if var_first { ta } else { tb };
            let tt = if var_first { tb } else { ta };
            assert(res(&s0, tx) == Some(Typ::Var(x)));
            assert(res(&s0, tt) == Some(typ_of(*other)));
            lemma_res_stuck(&s0, tx, Typ::Var(x));
        }
        let mut work = OCCURS_WORK;
        if occurs_plain(s, x, false, other, OCCURS_DEPTH, &mut work) {
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Cycle) };
        }
        if !s.is_unkinded(&x) {
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
        }
        proof {
            assert(occ_free(&s0, Tgt::Ty(x), typ_of(*other)));
        }
        let bound_ty = Rc::new(copy_ty(other));
        out.binding(s, x, &bound_ty);
        s.bind_ty(x, bound_ty);
        proof {
            if frag_store(&s0) {
                lemma_frag_bind(&s0, s, x, typ_of(*other));
            }
        }
        proof {
            let tx = if var_first { ta } else { tb };
            let tt = if var_first { tb } else { ta };
            s.lemma_row_at_follows_row_subst(&s0);
            assert forall|v: u32| #![trigger rbound(s, v)] rbound(&s0, v) is Some implies rbound(
                s,
                v,
            ) == rbound(&s0, v) by {}
            lemma_bind_sound(&s0, s, tx, tt, x, typ_of(*other));
            if !var_first {
                lemma_sound_sym(s, tx, tt);
            }
            lemma_gives_of_sound(s, out.assumed(), ta, tb);
            assert forall|v: u32| #![trigger bound(s, v)]
                bound(&s0, v) is None && bound(s, v) is Some implies s0.sort_at(
                v,
                u32::MAX,
            ) == Sort::Any by {
                if v == x {
                } else {
                    assert(bound(s, v) == bound(&s0, v));
                }
            }
            s.lemma_row_at_follows_row_subst(&s0);
            assert forall|v: u32| #[trigger] rbound(s, v) == rbound(&s0, v) by {}
            assert(rebinds(&s0, s, x));
            lemma_rebinds_grows(&s0, s, x);
            lemma_lacks_same_grow(&s0, s);
            s0.lemma_lacks_at_follows_lacks(s);
            lemma_good_of_plain(&s0, s);
            if fin(&s0) {
                lemma_fin_bind(&s0, s, Tgt::Ty(x), typ_of(*other), Rw::Empty);
            }
            assert forall|sg: Subst|
                respects(sg, &s0) && unifies(sg, ta, tb) implies #[trigger] respects(sg, s) by {
                lemma_sorted_by_kinds(sg, &s0, s);
                lemma_respects_rwf(sg, &s0, s);
                lemma_unify_var(sg, &s0, ta, tb, tx, tt, x, typ_of(*other), var_first);
                assert forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
                    bound(s, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
                    if v != x {
                        assert(bound(s, v) == bound(&s0, v));
                    }
                }
                assert forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
                    rbound(s, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
                    assert(rbound(s, v) == rbound(&s0, v));
                }
                assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
                    s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
                    lemma_rl_mono(&s0, s, (sg.row)(v), l);
                }
            }
            lemma_mg_flag_bind(&s0, s, ta, tb, tx, tt, x, typ_of(*other));
        }
        return Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
    }
    match (a_ref, b_ref) {
        (Ty::Int, Ty::Int) | (Ty::Float, Ty::Float) | (Ty::Str, Ty::Str) | (Ty::Bool, Ty::Bool) | (
            Ty::Unit,
            Ty::Unit,
        ) => {
            proof {
                assert(typ_of(*a_ref) == typ_of(*b_ref));
                lemma_sound_of_res_eq(&s0, ta, tb);
                lemma_gives_of_sound(&s0, out.assumed(), ta, tb);
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
        (Ty::Foreign(x), Ty::Foreign(y)) if x == y => {
            proof {
                assert(typ_of(*a_ref) == typ_of(*b_ref));
                lemma_sound_of_res_eq(&s0, ta, tb);
                lemma_gives_of_sound(&s0, out.assumed(), ta, tb);
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
        _ => {
            if !is_leaf(a_ref) || !is_leaf(b_ref) {
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
            }
            out.method_flag(s, label);
            proof {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(sg, ta, tb) by {
                    lemma_clash(sg, *a_ref, *b_ref);
                    lemma_kall_via(
                        apply(sg, ta),
                        apply(sg, tb),
                        apply(sg, typ_of(*a_ref)),
                        apply(sg, typ_of(*b_ref)),
                    );
                }
            }
            Run { clean: false, plain: true, refuted: true, unclaimed: false, gap: Ghost(Gap::None) }
        },
    }
}

/// The same head gives the same entry.
proof fn lemma_rfind_of_res_eq(s: &Store, r1: Rw, r2: Rw, l: Seq<char>, k: nat)
    requires
        rres(s, r1) == rres(s, r2),
    ensures
        rfind_k(s, r1, l, k) == rfind_k(s, r2, l, k),
{
    reveal_with_fuel(rfind_k, 2);
}

proof fn lemma_rfind_m_of_res_eq(s: &Store, r1: Rw, r2: Rw, l: Seq<char>, k: nat)
    requires
        rres(s, r1) == rres(s, r2),
    ensures
        rfind_m(s, r1, l, k) == rfind_m(s, r2, l, k),
{
    reveal_with_fuel(rfind_m, 2);
}

/// Growing the row variable `v` with an entry `l` on the fresh ids `first` to `first + 2` (the field,
/// what follows, the flag) keeps a substitution that gives `v` a row with an entry `l` respecting
/// the store, once it gives the fresh ids what the entry and the rest of that row are.
proof fn lemma_grow_respects(
    sg: Subst,
    sg2: Subst,
    s0: &Store,
    s: &Store,
    v: u32,
    first: u32,
    l: Seq<char>,
    ft: Typ,
    fm: Typ,
    fr: Rw,
)
    requires
        s0.wf(),
        respects(sg, s0),
        first as int == s0.limit(),
        first + 3 < u32::MAX,
        v < s0.limit(),
        forall|w: u32| #[trigger] bound(s, w) == bound(s0, w),
        forall|w: u32| w != v ==> #[trigger] rbound(s, w) == rbound(s0, w),
        rbound(s, v) == Some(
            Rw::Ext(
                l,
                Box::new(Typ::Var(first)),
                Box::new(Typ::Var((first + 2) as u32)),
                Box::new(Rw::Var((first + 1) as u32)),
            ),
        ),
        forall|w: u32, l2: Seq<char>|
            #[trigger] s.lacks_at(w, u32::MAX, l2) == (s0.lacks_at(w, u32::MAX, l2) || (w == first
                + 1 && (s0.lacks_at(v, u32::MAX, l2) || l2 == l))),
        s.kinds == s0.kinds,
        s.row_kinds == s0.row_kinds,
        rfind_t((sg.row)(v), l) == Some((ft, fm, fr)),
        forall|w: u32|
            #[trigger] sub_ty(sg2, w) == if w == first {
                ft
            } else if w == first + 2 {
                fm
            } else {
                sub_ty(sg, w)
            },
        forall|w: u32|
            #[trigger] sub_row(sg2, w) == if w == first + 1 {
                fr
            } else {
                sub_row(sg, w)
            },
        sg2.tsort == sg.tsort,
        sg2.rsort == sg.rsort,
    ensures
        agree(sg, sg2, s0.limit()),
        respects(sg2, s),
{
    let x = (sg.row)(v);
    lemma_rwf_find(s0, x, l);
    assert(lacks_grow(s0, s)) by {
        assert forall|w: u32, l2: Seq<char>| #![trigger s.lacks_at(w, u32::MAX, l2)]
            s0.lacks_at(w, u32::MAX, l2) implies s.lacks_at(w, u32::MAX, l2) by {}
    }
    assert(agree(sg, sg2, s0.limit())) by {
        assert forall|w: u32| #![trigger sub_ty(sg2, w)] w < s0.limit() implies sub_ty(sg2, w)
            == sub_ty(sg, w) by {}
        assert forall|w: u32| #![trigger sub_row(sg2, w)] w < s0.limit() implies sub_row(sg2, w)
            == sub_row(sg, w) by {}
    }
    let g = Rw::Ext(
        l,
        Box::new(Typ::Var(first)),
        Box::new(Typ::Var((first + 2) as u32)),
        Box::new(Rw::Var((first + 1) as u32)),
    );
    let ext = Rw::Ext(l, Box::new(ft), Box::new(fm), Box::new(fr));
    lemma_kr_all_refl(fr);
    lemma_kall_refl(ft);
    lemma_kall_refl(fm);
    lemma_kr_all_find(l, ft, fm, fr, x);
    lemma_kr_all_sym(ext, x);
    assert(sub_ty(sg2, first) == ft);
    assert(sub_ty(sg2, (first + 2) as u32) == fm);
    assert(sub_row(sg2, (first + 1) as u32) == fr);
    assert(apply(sg2, Typ::Var(first)) == ft);
    assert(apply(sg2, Typ::Var((first + 2) as u32)) == fm);
    assert(apply_rw(sg2, Rw::Var((first + 1) as u32)) == fr);
    assert(apply_rw(sg2, g) == ext);
    assert forall|w: u32, u: Typ| #![trigger bound(s, w), apply(sg2, u)]
        bound(s, w) == Some(u) implies kall((sg2.ty)(w), apply(sg2, u)) by {
        assert(bound(s0, w) == Some(u));
        s0.lemma_bound_below(w);
        lemma_apply_agree(sg, sg2, s0.limit(), u);
        assert(sub_ty(sg2, w) == sub_ty(sg, w));
    }
    assert forall|w: u32, u: Rw| #![trigger rbound(s, w), apply_rw(sg2, u)]
        rbound(s, w) == Some(u) implies kr_all((sg2.row)(w), apply_rw(sg2, u)) by {
        if w == v {
            assert(sub_row(sg2, v) == sub_row(sg, v));
        } else {
            assert(rbound(s0, w) == Some(u));
            s0.lemma_bound_below(w);
            lemma_apply_rw_agree(sg, sg2, s0.limit(), u);
            assert(sub_row(sg2, w) == sub_row(sg, w));
        }
    }
    assert forall|w: u32, l2: Seq<char>| #![trigger s.lacks_at(w, u32::MAX, l2)]
        s.lacks_at(w, u32::MAX, l2) implies rl(s, (sg2.row)(w), l2) by {
        if s0.lacks_at(w, u32::MAX, l2) {
            if w >= s0.limit() {
                s0.lemma_unbound_above(w);
            }
            assert(sub_row(sg2, w) == sub_row(sg, w));
            lemma_rl_mono(s0, s, (sg.row)(w), l2);
        } else {
            assert(w == first + 1);
            assert(sub_row(sg2, w) == fr);
            if s0.lacks_at(v, u32::MAX, l2) {
                lemma_rl_kr(s0, ext, x, l2);
                lemma_rl_mono(s0, s, fr, l2);
            } else {
                lemma_rl_mono(s0, s, fr, l2);
            }
        }
    }
    assert forall|w: u32| #![trigger rwf(s, (sg2.row)(w))] rwf(s, (sg2.row)(w)) by {
        if w == first + 1 {
            lemma_rwf_mono(s0, s, fr);
        } else {
            assert(sub_row(sg2, w) == sub_row(sg, w));
            assert(rwf(s0, (sg.row)(w)));
            lemma_rwf_mono(s0, s, (sg.row)(w));
        }
    }
    assert(sorted_by(sg2, s)) by {
        assert forall|w: u32| #![trigger s.sort_at(w, u32::MAX)]
            exists|t: Typ| kall((sg2.ty)(w), t) && sat_b(
                sg2,
                s.sort_at(w, u32::MAX),
                t,
                Seq::empty(),
            ) by {
            s0.lemma_sorts_follow_kinds(s, w, u32::MAX);
            if w == first || w == first + 2 {
                s0.lemma_unbound_above(w);
                lemma_kall_refl((sg2.ty)(w));
                lemma_sat_any(sg2, (sg2.ty)(w), Seq::empty());
            } else {
                let t = choose|t: Typ|
                    kall((sg.ty)(w), t) && sat_b(
                        sg,
                        s0.sort_at(w, u32::MAX),
                        t,
                        Seq::empty(),
                    );
                assert(sub_ty(sg2, w) == sub_ty(sg, w));
                lemma_sat_agree(sg, sg2, s0.sort_at(w, u32::MAX), t, Seq::empty());
            }
        }
        assert forall|w: u32| #![trigger s.row_sort_at(w, u32::MAX)]
            exists|r: Rw| kr_all((sg2.row)(w), r) && rsat_b(
                sg2,
                s.row_sort_at(w, u32::MAX),
                r,
                Seq::empty(),
            ) by {
            s0.lemma_row_sorts_follow_row_kinds(s, w, u32::MAX);
            if w == first + 1 {
                s0.lemma_unbound_above(w);
                lemma_kr_all_refl((sg2.row)(w));
                lemma_rsat_any(sg2, (sg2.row)(w), Seq::empty());
            } else {
                let r = choose|r: Rw|
                    kr_all((sg.row)(w), r) && rsat_b(
                        sg,
                        s0.row_sort_at(w, u32::MAX),
                        r,
                        Seq::empty(),
                    );
                assert(sub_row(sg2, w) == sub_row(sg, w));
                lemma_rsat_agree(sg, sg2, s0.row_sort_at(w, u32::MAX), r, Seq::empty());
            }
        }
    }
}

/// Whether `label` is a tag a list is built from.
#[verifier::external_body]
fn list_tag(label: &str) -> (r: bool) {
    is_list_tag(label)
}

/// Growing the row variable `v`, whose kinds `k` go to the fresh field (without `Appendable`) and
/// the fresh rest, is `good`: `v` is bound to an entry whose field and rest read as satisfying the
/// sort `v` had, and the two fresh variables took sorts of that sort over `Any`.
proof fn lemma_good_kinded_grow(s0: &Store, s: &Store, v: u32, first: u32, l: Seq<char>, k: Kinds)
    requires
        s0.wf(),
        s.wf(),
        extends(s0, s),
        lacks_grow(s0, s),
        first as int == s0.limit(),
        v < s0.limit(),
        s.limit() == s0.limit() + 3,
        first + 3 < u32::MAX,
        forall|w: u32| #[trigger] bound(s, w) == bound(s0, w),
        forall|w: u32| w != v ==> #[trigger] rbound(s, w) == rbound(s0, w),
        rbound(s0, v) is None,
        rbound(s, v) == Some(
            Rw::Ext(
                l,
                Box::new(Typ::Var(first)),
                Box::new(Typ::Var((first + 2) as u32)),
                Box::new(Rw::Var((first + 1) as u32)),
            ),
        ),
        s0.row_sort_at(v, u32::MAX) == k.sort(),
        s.sort_at(first, u32::MAX) == k.sort(),
        s.row_sort_at((first + 1) as u32, u32::MAX) == k.sort(),
        forall|w: u32| w != first ==> #[trigger] s.sort_at(w, u32::MAX) == s0.sort_at(w, u32::MAX),
        forall|w: u32|
            w != first + 1 ==> #[trigger] s.row_sort_at(w, u32::MAX) == s0.row_sort_at(
                w,
                u32::MAX,
            ),
    ensures
        good(s0, s),
{
    let ks = k.sort();
    let g = Rw::Ext(
        l,
        Box::new(Typ::Var(first)),
        Box::new(Typ::Var((first + 2) as u32)),
        Box::new(Rw::Var((first + 1) as u32)),
    );
    s0.lemma_unbound_above(first);
    s0.lemma_unbound_above((first + 1) as u32);
    assert forall|w: u32| #![trigger bound(s, w)]
        bound(s, w) is None implies finer(s.sort_at(w, u32::MAX), s0.sort_at(w, u32::MAX)) by {
        if w == first {
            assert(s0.sort_at(w, u32::MAX) == Sort::Any);
        }
    }
    assert forall|w: u32| #![trigger rbound(s, w)]
        rbound(s, w) is None implies finer(
        s.row_sort_at(w, u32::MAX),
        s0.row_sort_at(w, u32::MAX),
    ) by {
        if w == first + 1 {
            assert(s0.row_sort_at(w, u32::MAX) == Sort::Any);
        }
    }
    assert forall|w: u32| #![trigger rbound(s, w)]
        rbound(s0, w) is None && rbound(s, w) is Some implies rssat(
        s,
        s0.row_sort_at(w, u32::MAX),
        rbound(s, w)->Some_0,
    ) by {
        assert(w == v);
        reveal(rssat);
        reveal_with_fuel(ssat_n, 2);
        reveal_with_fuel(rssat_n, 3);
        assert(bound(s, first) is None);
        assert(rbound(s, (first + 1) as u32) is None);
        lemma_rres_of_stuck(s, g);
        lemma_res_of_stuck(s, Typ::Var(first));
        lemma_rres_of_stuck(s, Rw::Var((first + 1) as u32));
        assert(rssat_n(s, ks, g, 2));
    }
}

/// Finds `label` in the entries of `row`, as `Unifier::surface` does for a field known to be
/// present: the field's type, its method flag and the row without it, the entries ahead of it
/// kept. A row that ends in an unkinded row variable that does not lack `label` is grown there
/// with the entry, on three fresh ids (the field, what follows, the flag), and the variable
/// that follows lacks what the grown one lacks and `label`. Any other row, or one that is too
/// long or too near the end of the ids, leaves the store as it was and gives `None`. With `grow`
/// unset a row variable is never grown, so the store is always as it was.
#[verifier::spinoff_prover]
#[allow(clippy::question_mark)]
fn surface<O: Outside>(
    s: &mut Store,
    out: &mut O,
    label: &String,
    row: &Row,
    depth: u32,
    maybe_ok: bool,
    grow: bool,
) -> (r: Option<(Ty, Ty, Row)>)
    requires
        old(s).wf(),
        old(s).now(),
        rw_below(rw_of(*row), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        final(out).assumed() == old(out).assumed(),
        r is None ==> *final(s) == *old(s),
        !grow ==> *final(s) == *old(s),
        final(s).limit() == old(s).limit() ==> *final(s) == *old(s),
        r is Some && !maybe_ok && fin(&*old(s)) && xf_t(full(&*old(s), Typ::Record(rw_of(*row))))
            ==> grow_out(&*old(s), &*final(s), rw_of(*row), label@),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        r is Some ==> good(&*old(s), &*final(s)),
        r is Some ==> (fin(&*old(s)) ==> fin(&*final(s))),
        r is Some ==> typ_below(typ_of(r->Some_0.0), final(s).limit()),
        r is Some ==> typ_below(typ_of(r->Some_0.1), final(s).limit()),
        r is Some ==> rw_below(rw_of(r->Some_0.2), final(s).limit()),
        r is Some ==> exists|k: nat|
            rfind_m(&*final(s), rw_of(*row), label@, k) == Some(
                (typ_of(r->Some_0.0), typ_of(r->Some_0.1), rw_of(r->Some_0.2)),
            ),
        r is Some && (!maybe_ok || !grow && fin(&*old(s)) && xf_t(
            full(&*old(s), Typ::Record(rw_of(*row))),
        )) ==> exists|k: nat|
            rfind_k(&*final(s), rw_of(*row), label@, k) == Some(
                (typ_of(r->Some_0.0), typ_of(r->Some_0.1), rw_of(r->Some_0.2)),
            ),
        lacks_kept(&*old(s)) && binds_wf(&*old(s)) ==> binds_wf(&*final(s)),
        lacks_kept(&*old(s)) && r is Some ==> forall|l: Seq<char>|
            #![trigger rl_ex(&*final(s), rw_of(r->Some_0.2), l)]
            l != label@ && rl_ex(&*old(s), rw_of(*row), l) ==> rl_ex(
                &*final(s),
                rw_of(r->Some_0.2),
                l,
            ),
        lacks_kept(&*old(s)) && r is Some && rows_wf(&*old(s), rw_of(*row)) ==> rows_wf(
            &*final(s),
            rw_of(r->Some_0.2),
        ),
        r is Some && !maybe_ok ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && rfind_t(apply_rw(sg, rw_of(*row)), label@) is Some
                ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        frag_store(&*old(s)) && no_rec_rw(rw_of(*row)) && r is Some ==> frag_store(&*final(s)) && no_rec(typ_of(r->Some_0.0)) && no_rec(typ_of(r->Some_0.1)) && no_rec_rw(rw_of(r->Some_0.2)),
    decreases depth,
{
    let ghost s0 = *s;
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
        lemma_agree_self();
    }
    if depth == 0 {
        return None;
    }
    let h = row_head(s, row);
    if matches!(h, RHead::Lost) {
        return None;
    }
    let cur: &Row = match &h {
        RHead::Shared(rc) => rc,
        _ => row,
    };
    proof {
        if frag_store(&s0) && no_rec_rw(rw_of(*row)) {
            lemma_rres_no_rec(&s0, rw_of(*row));
        }
        assert(rres(&s0, rw_of(*row)) == Some(rw_of(*cur)));
        assert(rw_below(rw_of(*cur), s0.limit()));
        lemma_rres_stuck(&s0, rw_of(*row), rw_of(*cur));
        reveal_with_fuel(rfind_k, 2);
        reveal_with_fuel(rfind_m, 2);
    }
    match cur {
        Row::Extend { label: l2, field, method, at, rest } => {
            let fr: &Ty = field;
            let mr: &Ty = method;
            let rr: &Row = rest;
            proof {
                assert(rw_of(*cur) == Rw::Ext(
                    l2@,
                    Box::new(typ_of(*fr)),
                    Box::new(typ_of(*mr)),
                    Box::new(rw_of(*rr)),
                ));
            }
            if same_label(l2, label) {
                let f = copy_ty(fr);
                let m = copy_ty(mr);
                let r = copy_row(rr);
                proof {
                    lemma_grow_out_refl(&s0, rw_of(*row), label@);
                    assert(rfind_k(&s0, rw_of(*row), label@, 1) == Some(
                        (typ_of(f), typ_of(m), rw_of(r)),
                    ));
                    assert(rfind_m(&s0, rw_of(*row), label@, 1) == Some(
                        (typ_of(f), typ_of(m), rw_of(r)),
                    ));
                    assert forall|sg: Subst|
                        respects(sg, &s0) && rfind_t(apply_rw(sg, rw_of(*row)), label@) is Some
                            implies exists|sg2: Subst|
                        #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                        lemma_agree_refl(sg, s0.limit());
                    }
                    if lacks_kept(&s0) {
                        assert forall|l: Seq<char>|
                            l != label@ && rl_ex(&s0, rw_of(*row), l) implies #[trigger] rl_ex(
                            &*s,
                            rw_of(r),
                            l,
                        ) by {
                            lemma_rl_to_rres(&s0, rw_of(*row), rw_of(*cur), l);
                            let n = choose|n: nat| rl_rd(&s0, rw_of(*cur), l, n);
                            assert(rl_rd(&s0, rw_of(r), l, n));
                        }
                        if rows_wf(&s0, rw_of(*row)) {
                            lemma_rwf_to_rres(&s0, rw_of(*row), rw_of(*cur));
                            let n = choose|n: nat| rwf_rd(&s0, rw_of(*cur), n);
                            assert(rwf_rd(&s0, rw_of(r), n));
                        }
                    }
                }
                Some((f, m, r))
            } else {
                let ghost s_pre = *s;
                proof {
                    if fin(&s0) && xf_t(full(&s0, Typ::Record(rw_of(*row)))) {
                        lemma_xf_rows_head(&s0, rw_of(*row), rw_of(*cur));
                        lemma_xf_rest(&s0, rw_of(*cur));
                    }
                }
                match surface(s, out, label, rr, depth - 1, maybe_ok, grow) {
                    None => None,
                    Some((f, m, r)) => {
                        let ghost inner_row = rw_of(r);
                        let built = kept_entry(l2, fr, mr, at, r);
                        proof {
                            assert(s_pre == s0);
                            if !maybe_ok && fin(&s0) && xf_t(full(&s0, Typ::Record(rw_of(*row)))) {
                                lemma_grow_out_past(
                                    &s0,
                                    &*s,
                                    rw_of(*row),
                                    l2@,
                                    typ_of(*fr),
                                    typ_of(*mr),
                                    rw_of(*rr),
                                    label@,
                                );
                            }
                            assert forall|sg: Subst|
                                !maybe_ok && respects(sg, &s0) && rfind_t(
                                    apply_rw(sg, rw_of(*row)),
                                    label@,
                                ) is Some implies exists|sg2: Subst|
                                #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                                lemma_apply_rres(sg, &s0, rw_of(*row), rw_of(*cur));
                                lemma_rfind_some_kr(
                                    apply_rw(sg, rw_of(*row)),
                                    apply_rw(sg, rw_of(*cur)),
                                    label@,
                                );
                                assert(rfind_t(apply_rw(sg, rw_of(*rr)), label@) is Some);
                            }
                            lemma_rw_below_mono(rw_of(*cur), s0.limit(), s.limit());
                            lemma_rres_ext(&s0, &*s, rw_of(*row), rw_of(*cur));
                            lemma_rres_of_stuck(&*s, rw_of(*cur));
                            let km = choose|k: nat|
                                rfind_m(&*s, rw_of(*rr), label@, k) == Some(
                                    (typ_of(f), typ_of(m), inner_row),
                                );
                            assert(rfind_m(&*s, rw_of(*row), label@, km + 1) == Some(
                                (typ_of(f), typ_of(m), rw_of(built)),
                            ));
                            if !maybe_ok || !grow && fin(&s0) && xf_t(
                                full(&s0, Typ::Record(rw_of(*row))),
                            ) {
                                let k = choose|k: nat|
                                    rfind_k(&*s, rw_of(*rr), label@, k) == Some(
                                        (typ_of(f), typ_of(m), inner_row),
                                    );
                                assert(rfind_k(&*s, rw_of(*row), label@, k + 1) == Some(
                                    (typ_of(f), typ_of(m), rw_of(built)),
                                ));
                            }
                            if lacks_kept(&s0) {
                                assert forall|l: Seq<char>|
                                    l != label@ && rl_ex(&s0, rw_of(*row), l) implies #[trigger] rl_ex(
                                    &*s,
                                    rw_of(built),
                                    l,
                                ) by {
                                    lemma_rl_to_rres(&s0, rw_of(*row), rw_of(*cur), l);
                                    let n = choose|n: nat| rl_rd(&s0, rw_of(*cur), l, n);
                                    assert(l != l2@);
                                    assert(rl_rd(&s0, rw_of(*rr), l, n));
                                    assert(rl_ex(&s0, rw_of(*rr), l));
                                    assert(rl_ex(&*s, inner_row, l));
                                    let m2 = choose|m2: nat| rl_rd(&*s, inner_row, l, m2);
                                    assert(rl_rd(&*s, rw_of(built), l, m2));
                                }
                                if rows_wf(&s0, rw_of(*row)) {
                                    lemma_rwf_to_rres(&s0, rw_of(*row), rw_of(*cur));
                                    let n = choose|n: nat| rwf_rd(&s0, rw_of(*cur), n);
                                    reveal_with_fuel(rwf_rd, 2);
                                    assert(rl_ex(&s0, rw_of(*rr), l2@));
                                    assert(rwf_rd(&s0, rw_of(*rr), n));
                                    assert(rows_wf(&s0, rw_of(*rr)));
                                    assert(rl_ex(&*s, inner_row, l2@));
                                    assert(rows_wf(&*s, inner_row));
                                    let m3 = choose|m3: nat| rwf_rd(&*s, inner_row, m3);
                                    let m4 = choose|m4: nat| rl_rd(&*s, inner_row, l2@, m4);
                                    assert(rwf_rd(&*s, rw_of(built), m3));
                                }
                            }
                        }
                        Some((f, m, built))
                    },
                }
            }
        },
        Row::Var(v) => {
            proof {
                assert(rw_of(*cur) == Rw::Var(*v));
                assert(is_rstuck(&s0, Rw::Var(*v)));
                if fin(&s0) && xf_t(full(&s0, Typ::Record(rw_of(*row)))) {
                    lemma_xf_rows_head(&s0, rw_of(*row), rw_of(*cur));
                }
            }
            let ks = s.row_kinds_of(v);
            if !grow || s.lacks_has(v, label) {
                return None;
            }
            let refused = match ks {
                Some(k) => !maybe_ok || (k.appendable() && !list_tag(label.as_str())),
                None => false,
            };
            if refused {
                return None;
            }
            let first = match s.take_three_ids() {
                None => return None,
                Some(a) => a,
            };
            let ghost s1 = *s;
            s.inherit_lacks(v, first + 1);
            let ghost s2 = *s;
            s.ban_label(first + 1, label);
            let grown = Rc::new(grown_row(label, first));
            let ghost g = Rw::Ext(
                label@,
                Box::new(Typ::Var(first)),
                Box::new(Typ::Var((first + 2) as u32)),
                Box::new(Rw::Var((first + 1) as u32)),
            );
            let ghost s3 = *s;
            proof {
                assert(rw_of(*grown) == g);
                assert(s3.limit() == s0.limit() + 3);
                assert(first < s3.limit() && first + 1 < s3.limit() && first + 2 < s3.limit());
                reveal_with_fuel(rw_below, 3);
                reveal_with_fuel(typ_below, 2);
                assert(rw_below(g, s3.limit()));
            }
            out.row_binding(*v);
            s.bind_row(*v, grown);
            out.surfaced(*v, first);
            let ghost s4 = *s;
            proof {
                if frag_store(&s0) {
                    lemma_frag_lacks(&s0, &s1);
                    lemma_frag_lacks(&s1, &s2);
                    lemma_frag_lacks(&s2, &s3);
                    assert(no_rec_rw(g)) by {
                        reveal_with_fuel(no_rec_rw, 2);
                    }
                    lemma_frag_bind_row(&s3, &s4, *v, g);
                }
            }
            if let Some(k) = ks {
                s.set_kinds(first, k.for_fields());
                let ghost s5 = *s;
                s.set_row_kinds(first + 1, k);
                proof {
                    if frag_store(&s0) {
                        assert(s0.row_kinds.reading_at(*v, u32::MAX) == Some(k));
                        lemma_frag_kinds(&s4, &s5);
                        lemma_frag_row_kinds(&s5, &*s);
                    }
                }
                proof {
                    assert forall|w: u32| #![trigger s.sort_at(w, u32::MAX)]
                        w != first implies s.sort_at(w, u32::MAX) == s0.sort_at(w, u32::MAX) by {
                        s0.lemma_sorts_follow_kinds(&s4, w, u32::MAX);
                        s5.lemma_sorts_follow_kinds(&*s, w, u32::MAX);
                    }
                    s5.lemma_sorts_follow_kinds(&*s, first, u32::MAX);
                    assert forall|w: u32| #![trigger s.row_sort_at(w, u32::MAX)]
                        w != first + 1 implies s.row_sort_at(w, u32::MAX) == s0.row_sort_at(
                        w,
                        u32::MAX,
                    ) by {
                        s0.lemma_row_sorts_follow_row_kinds(&s5, w, u32::MAX);
                    }
                }
            }
            proof {
                s4.lemma_typ_at_follows_subst(&*s);
                s4.lemma_row_at_follows_row_subst(&*s);
                s0.lemma_unbound_above(first);
                s0.lemma_unbound_above((first + 1) as u32);
                s0.lemma_unbound_above((first + 2) as u32);
                s.lemma_typ_at_follows_subst(&s0);
                assert forall|w: u32| #[trigger] bound(&*s, w) == bound(&s0, w) by {}
                s3.lemma_row_at_follows_row_subst(&s0);
                assert forall|w: u32| w != *v implies #[trigger] rbound(&*s, w) == rbound(
                    &s0,
                    w,
                ) by {
                    assert(rbound(&s3, w) == rbound(&s0, w));
                }
                assert(rbound(&s0, *v) is None);
                assert(rrebinds(&s0, &*s, *v));
                lemma_rrebinds_grows(&s0, &*s, *v);
                assert(extends(&s0, &*s));
                s.lemma_lacks_at_follows_lacks(&s3);
                s1.lemma_lacks_at_follows_lacks(&s0);
                assert(lacks_grow(&s0, &*s)) by {
                    assert forall|w: u32, l: Seq<char>| #![trigger s.lacks_at(w, u32::MAX, l)]
                        s0.lacks_at(w, u32::MAX, l) implies s.lacks_at(w, u32::MAX, l) by {
                        assert(s1.lacks_at(w, u32::MAX, l));
                        assert(s2.lacks_at(w, u32::MAX, l));
                        assert(s3.lacks_at(w, u32::MAX, l));
                    }
                }
                if ks is None {
                    assert(s.kinds == s0.kinds);
                    assert(s.row_kinds == s0.row_kinds);
                    assert forall|w: u32| #![trigger rbound(&*s, w)]
                        rbound(&s0, w) is None && rbound(&*s, w) is Some implies s0.row_sort_at(
                        w,
                        u32::MAX,
                    ) == Sort::Any by {
                        assert(w == *v);
                    }
                    assert forall|w: u32| #![trigger bound(&*s, w)]
                        bound(&s0, w) is None && bound(&*s, w) is Some implies s0.sort_at(
                        w,
                        u32::MAX,
                    ) == Sort::Any by {}
                    lemma_good_of_plain(&s0, &*s);
                }
                if fin(&s0) {
                    assert(occ_free_rw(&s0, Tgt::Row(*v), g)) by {
                        assert forall|u: Rw, n: nat| #[trigger] reads_rw(&s0, g, u, n) implies
                            leaf_free_rw(u, Tgt::Row(*v)) by {
                            reveal_with_fuel(reads_rw, 2);
                            reveal_with_fuel(reads, 2);
                            lemma_rres_of_stuck(&s0, g);
                            lemma_res_of_stuck(&s0, Typ::Var(first));
                            lemma_res_of_stuck(&s0, Typ::Var((first + 2) as u32));
                            lemma_rres_of_stuck(&s0, Rw::Var((first + 1) as u32));
                            reveal_with_fuel(leaf_free_rw, 2);
                            reveal_with_fuel(leaf_free, 2);
                            if let Rw::Ext(l, tu, fu, ru) = u {
                                assert(*v < s0.limit());
                                assert(n > 0);
                                assert(*tu == Typ::Var(first));
                                assert(*fu == Typ::Var((first + 2) as u32));
                                assert(*ru == Rw::Var((first + 1) as u32));
                            }
                        }
                    }
                    lemma_fin_bind(&s0, &*s, Tgt::Row(*v), Typ::Unit, g);
                }
                lemma_rres_ext(&s0, &*s, rw_of(*row), rw_of(*cur));
                lemma_rres_step(&*s, *v, g);
                lemma_rres_of_stuck(&*s, g);
                assert(rfind_k(&*s, rw_of(*row), label@, 1) == Some(
                    (Typ::Var(first), Typ::Var((first + 2) as u32), Rw::Var((first + 1) as u32)),
                ));
                assert(rfind_m(&*s, rw_of(*row), label@, 1) == Some(
                    (Typ::Var(first), Typ::Var((first + 2) as u32), Rw::Var((first + 1) as u32)),
                ));
                assert(rbound(&*s, *v) == Some(g));
                assert(*v < s0.limit());
                if ks is Some {
                    lemma_good_kinded_grow(&s0, &*s, *v, first, label@, ks->Some_0);
                }
                assert forall|w: u32, l2: Seq<char>|
                    #[trigger] s.lacks_at(w, u32::MAX, l2) == (s0.lacks_at(w, u32::MAX, l2) || (w
                        == first + 1 && (s0.lacks_at(*v, u32::MAX, l2) || l2 == label@))) by {
                    s0.lemma_lacks_at_follows_lacks(&s1);
                    s3.lemma_lacks_at_follows_lacks(&*s);
                    assert(s1.lacks_at(*v, u32::MAX, l2) == s0.lacks_at(*v, u32::MAX, l2));
                    assert(s1.lacks_at(w, u32::MAX, l2) == s0.lacks_at(w, u32::MAX, l2));
                    assert(s3.lacks_at(w, u32::MAX, l2) == s.lacks_at(w, u32::MAX, l2));
                }
                assert forall|sg: Subst|
                    ks is None && respects(sg, &s0) && rfind_t(
                        apply_rw(sg, rw_of(*row)),
                        label@,
                    ) is Some implies exists|sg2: Subst|
                    #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                    lemma_apply_rres(sg, &s0, rw_of(*row), rw_of(*cur));
                    assert(apply_rw(sg, Rw::Var(*v)) == (sg.row)(*v));
                    lemma_rfind_some_kr(
                        apply_rw(sg, rw_of(*row)),
                        (sg.row)(*v),
                        label@,
                    );
                    let (ft, fm, fr) = rfind_t((sg.row)(*v), label@)->Some_0;
                    let sg2 = Sub {
                        ty: |w: u32|
                            if w == first {
                                ft
                            } else if w == first + 2 {
                                fm
                            } else {
                                (sg.ty)(w)
                            },
                        row: |w: u32|
                            if w == first + 1 {
                                fr
                            } else {
                                (sg.row)(w)
                            },
                        tsort: sg.tsort,
                        rsort: sg.rsort,
                    };
                    assert forall|w: u32|
                        #[trigger] sub_ty(sg2, w) == if w == first {
                            ft
                        } else if w == first + 2 {
                            fm
                        } else {
                            sub_ty(sg, w)
                        } by {}
                    assert forall|w: u32|
                        #[trigger] sub_row(sg2, w) == if w == first + 1 {
                            fr
                        } else {
                            sub_row(sg, w)
                        } by {}
                    lemma_grow_respects(sg, sg2, &s0, &*s, *v, first, label@, ft, fm, fr);
                }
                if ks is None && fin(&s0) {
                    assert(!s0.lacks_at(*v, u32::MAX, label@));
                    lemma_grow_out_grown(&s0, &*s, rw_of(*row), *v, first, label@);
                }
            }
            proof {
                if lacks_kept(&s0) {
                    let t = (first + 1) as u32;
                    assert(rbound(&s0, t) is None);
                    assert(rbound(&*s, t) is None);
                    assert forall|l: Seq<char>| #[trigger] s.lacks_at(*v, u32::MAX, l) implies rl_ex(
                        &*s,
                        g,
                        l,
                    ) by {
                        assert(s0.lacks_at(*v, u32::MAX, l));
                        assert(l != label@);
                        assert(s.lacks_at(t, u32::MAX, l));
                        reveal_with_fuel(rl_rd, 3);
                        assert(rl_rd(&*s, g, l, 0));
                    }
                    lemma_kept_bind(&s0, &*s, *v);
                    assert forall|l: Seq<char>|
                        l != label@ && rl_ex(&s0, rw_of(*row), l) implies #[trigger] rl_ex(
                        &*s,
                        Rw::Var(t),
                        l,
                    ) by {
                        lemma_rl_to_rres(&s0, rw_of(*row), rw_of(*cur), l);
                        let n = choose|n: nat| rl_rd(&s0, rw_of(*cur), l, n);
                        assert(s0.lacks_at(*v, u32::MAX, l));
                        assert(s.lacks_at(t, u32::MAX, l));
                        assert(rl_rd(&*s, Rw::Var(t), l, 0));
                    }
                    assert(rl_ex(&*s, Rw::Var(t), label@)) by {
                        assert(rl_rd(&*s, Rw::Var(t), label@, 0));
                    }
                    assert(rwf_rd(&*s, Rw::Var(t), 0));
                    assert(rows_wf(&*s, Rw::Var(t)));
                    assert(rwf_rd(&*s, g, 0)) by {
                        reveal_with_fuel(rwf_rd, 3);
                    }
                    assert(rebind_wf(&s0, &*s)) by {
                        assert forall|w: u32| #![trigger rbound(&*s, w)]
                            rbound(&s0, w) is None && rbound(&*s, w) is Some implies rows_wf(
                            &*s,
                            rbound(&*s, w)->Some_0,
                        ) by {
                            assert(w == *v);
                            assert(rbound(&*s, *v) == Some(g));
                        }
                    }
                    lemma_rebind_keeps_of_kept(&s0, &*s);
                    if binds_wf(&s0) {
                        lemma_binds_wf_step(&s0, &*s);
                    }
                }
            }
            Some((var_ty(first), var_ty(first + 2), var_row(first + 1)))
        },
        Row::Maybe { label: l2, pres, field, method, rest } => {
            proof {
                if fin(&s0) && xf_t(full(&s0, Typ::Record(rw_of(*row)))) {
                    lemma_xf_rows_head(&s0, rw_of(*row), rw_of(*cur));
                }
            }
            if !maybe_ok || same_label(l2, label) {
                return None;
            }
            let fr: &Ty = field;
            let mr: &Ty = method;
            let rr: &Row = rest;
            proof {
                assert(rw_of(*cur) == Rw::Maybe(
                    l2@,
                    Box::new(Typ::Var(*pres)),
                    Box::new(typ_of(*fr)),
                    Box::new(typ_of(*mr)),
                    Box::new(rw_of(*rr)),
                ));
            }
            let ghost s_pre = *s;
            match surface(s, out, label, rr, depth - 1, maybe_ok, grow) {
                None => None,
                Some((f, m, r)) => {
                    let ghost inner_row = rw_of(r);
                    let built = kept_maybe(l2, *pres, fr, mr, r);
                    proof {
                        assert(s_pre == s0);
                        assert forall|sg: Subst|
                            !maybe_ok && respects(sg, &s0) && rfind_t(
                                apply_rw(sg, rw_of(*row)),
                                label@,
                            ) is Some implies exists|sg2: Subst|
                            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                            assert(false);
                        }
                        lemma_rw_below_mono(rw_of(*cur), s0.limit(), s.limit());
                        lemma_rres_ext(&s0, &*s, rw_of(*row), rw_of(*cur));
                        lemma_rres_of_stuck(&*s, rw_of(*cur));
                        let km = choose|k: nat|
                            rfind_m(&*s, rw_of(*rr), label@, k) == Some(
                                (typ_of(f), typ_of(m), inner_row),
                            );
                        assert(rfind_m(&*s, rw_of(*row), label@, km + 1) == Some(
                            (typ_of(f), typ_of(m), rw_of(built)),
                        ));
                        if lacks_kept(&s0) {
                            assert forall|l: Seq<char>|
                                l != label@ && rl_ex(&s0, rw_of(*row), l) implies #[trigger] rl_ex(
                                &*s,
                                rw_of(built),
                                l,
                            ) by {
                                lemma_rl_to_rres(&s0, rw_of(*row), rw_of(*cur), l);
                                let n = choose|n: nat| rl_rd(&s0, rw_of(*cur), l, n);
                                assert(rl_rd(&s0, rw_of(*rr), l, n));
                                assert(rl_ex(&s0, rw_of(*rr), l));
                                assert(rl_ex(&*s, inner_row, l));
                                let m2 = choose|m2: nat| rl_rd(&*s, inner_row, l, m2);
                                if l == l2@ {
                                    assert(gone(&s0, rw_of(*cur)));
                                    lemma_gone_ext(&s0, &*s, rw_of(*cur));
                                    assert(gone(&*s, rw_of(built)));
                                }
                                assert(rl_rd(&*s, rw_of(built), l, m2));
                            }
                            if rows_wf(&s0, rw_of(*row)) {
                                lemma_rwf_to_rres(&s0, rw_of(*row), rw_of(*cur));
                                let n = choose|n: nat| rwf_rd(&s0, rw_of(*cur), n);
                                reveal_with_fuel(rwf_rd, 2);
                                assert(rl_ex(&s0, rw_of(*rr), l2@));
                                assert(rwf_rd(&s0, rw_of(*rr), n));
                                assert(rows_wf(&s0, rw_of(*rr)));
                                assert(rl_ex(&*s, inner_row, l2@));
                                assert(rows_wf(&*s, inner_row));
                                let m3 = choose|m3: nat| rwf_rd(&*s, inner_row, m3);
                                let m4 = choose|m4: nat| rl_rd(&*s, inner_row, l2@, m4);
                                assert(rwf_rd(&*s, rw_of(built), m3));
                            }
                        }
                    }
                    Some((f, m, built))
                },
            }
        },
        _ => None,
    }
}

/// The parts of an entry: its label, its presence (`Unit` for an extension), its field, its flag
/// and the row behind it.
fn entry_parts(r: &Row) -> (parts: (&String, Ty, &Ty, &Ty, &Row))
    requires
        r is Extend || r is Maybe,
    ensures
        r is Extend ==> rw_of(*r) == Rw::Ext(
            parts.0@,
            Box::new(typ_of(*parts.2)),
            Box::new(typ_of(*parts.3)),
            Box::new(rw_of(*parts.4)),
        ),
        r is Extend ==> typ_of(parts.1) == Typ::Unit,
        r is Maybe ==> rw_of(*r) == Rw::Maybe(
            parts.0@,
            Box::new(typ_of(parts.1)),
            Box::new(typ_of(*parts.2)),
            Box::new(typ_of(*parts.3)),
            Box::new(rw_of(*parts.4)),
        ),
        r is Maybe ==> parts.1 is Var,
{
    match r {
        Row::Extend { label, field, method, rest, .. } => {
            let (f, m, n): (&Ty, &Ty, &Row) = (field, method, rest);
            (label, Ty::Unit, f, m, n)
        },
        Row::Maybe { label, pres, field, method, rest } => {
            let (f, m, n): (&Ty, &Ty, &Row) = (field, method, rest);
            (label, Ty::Var(*pres), f, m, n)
        },
        _ => {
            proof {
                assert(false);
            }
            vstd::pervasive::unreached()
        },
    }
}

/// Whether the type reads as a variable with no kinds, which `Unifier::fields_clash` never
/// finds a clash against.
fn is_open_var(s: &Store, t: &Ty) -> (r: bool)
    requires
        s.wf(),
        s.now(),
    ensures
        r ==> res(s, typ_of(*t)) matches Some(Typ::Var(_)),
        open_t(s, typ_of(*t)) ==> r,
{
    match head(s, t) {
        Head::Lost => false,
        Head::Itself => match t {
            Ty::Var(v) => s.is_unkinded(v),
            _ => false,
        },
        Head::Shared(rc) => match &*rc {
            Ty::Var(v) => s.is_unkinded(v),
            _ => false,
        },
    }
}

/// `t` reads, within `u32::MAX` bindings, as a variable with no kinds (what `is_open_var` finds).
pub open spec fn open_t(s: &Store, t: Typ) -> bool {
    &&& settles(s, t, u32::MAX as nat)
    &&& res(s, t) matches Some(Typ::Var(v)) && s.kinds.reading_at(v, u32::MAX) is None
}

/// Whether the presence reads as a variable.
fn pres_is_var(s: &Store, t: &Ty) -> bool
    requires
        s.wf(),
        s.now(),
{
    match head(s, t) {
        Head::Lost => false,
        Head::Itself => matches!(t, Ty::Var(_)),
        Head::Shared(rc) => matches!(&*rc, Ty::Var(_)),
    }
}

/// Whether `row` has no entry labeled `label` within `depth` entries and ends in the empty row
/// or a row variable that lacks the label (`Unifier::row_lacks`). A row that is too long to tell
/// gives `false`, and the caller hands the pair to the old code, which decides it.
fn row_lacks(s: &Store, row: &Row, label: &String, depth: u32) -> (r: bool)
    requires
        s.wf(),
        s.now(),
    ensures
        r ==> rl_ex(s, rw_of(*row), label@),
    decreases depth,
{
    if depth == 0 {
        return false;
    }
    let h = row_head(s, row);
    let cur: &Row = match &h {
        RHead::Lost => {
            return false;
        },
        RHead::Shared(rc) => rc,
        RHead::Itself => row,
    };
    proof {
        assert(rres(s, rw_of(*row)) == Some(rw_of(*cur)));
        lemma_rres_stuck(s, rw_of(*row), rw_of(*cur));
        reveal_with_fuel(rl_rd, 2);
    }
    match cur {
        Row::Empty => {
            proof {
                lemma_rl_of_rres(s, rw_of(*row), rw_of(*cur), label@, 0);
            }
            true
        },
        Row::Var(v) => {
            let r = s.lacks_has(v, label);
            proof {
                if r {
                    lemma_rl_of_rres(s, rw_of(*row), rw_of(*cur), label@, 0);
                }
            }
            r
        },
        Row::Extend { label: l, rest, .. } | Row::Maybe { label: l, rest, .. } => {
            let rr: &Row = rest;
            let r = !same_label(l, label) && row_lacks(s, rr, label, depth - 1);
            proof {
                if r {
                    let n = choose|n: nat| rl_rd(s, rw_of(*rr), label@, n);
                    lemma_rl_of_rres(s, rw_of(*row), rw_of(*cur), label@, n);
                }
            }
            r
        },
    }
}

/// Unifies two entries of uncertain presence with one label whose fields clash and whose rows
/// behind them lack the label, as `Unifier::settle_absent` does: both entries are decided absent,
/// the clash is recorded for the diagnostics, and the rows behind them are unified. Any other
/// pair, or a presence that has kinds, is handed to `Unifier::unify_row`. The run is
/// `unclaimed`; step 2 (`mg_res_ag`) is claimed when the fields' heads clash (`settle_ok`).
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
fn settle_absent<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    variant: bool,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Maybe,
        b_ref is Maybe,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        (r.plain || r.refuted) ==> r.unclaimed,
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        lacks_kept(&*old(s)) && r.plain ==> {
            let (ha, hb) = (rw_of(*a_ref), rw_of(*b_ref));
            &&& gone(&*final(s), ha)
            &&& gone(&*final(s), hb)
            &&& rl_ex(&*final(s), rest_of(ha), ha->Maybe_0)
            &&& rl_ex(&*final(s), rest_of(hb), hb->Maybe_0)
        },
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && fin(&*old(s)) && settle_ok(&*old(s), rw_of(*a_ref), rw_of(*b_ref))
            ==> mg_res_ag(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 0nat,
{
    let ghost s0 = *s;
    proof {
        if in_fragment(&s0, Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) {
            lemma_rres_no_rec(&s0, rw_of(*ra));
            lemma_rres_no_rec(&s0, rw_of(*rb));
        }
    }
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
        reveal_with_fuel(rw_below, 2);
    }
    let (la, pa, fa, _, na) = entry_parts(a_ref);
    let (lb, pb, fb, _, nb) = entry_parts(b_ref);
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    let ghost (ha, hb) = (rw_of(*a_ref), rw_of(*b_ref));
    let ghost (va, vb) = (settle_v(ha, false), settle_v(hb, true));
    let ghost (rna, rnb) = (Typ::Record(rw_of(*na)), Typ::Record(rw_of(*nb)));
    let ghost sok = fin(&s0) && settle_ok(&s0, ha, hb);
    proof {
        if sok {
            lemma_settle_parts(&s0, ha, hb);
            lemma_settle_pre(&s0, rw_of(*ra), rw_of(*rb), ha, hb);
        }
    }
    if !same_label(la, lb) || !pres_is_var(s, &pa) || !pres_is_var(s, &pb) || !out.fields_clash(
        s,
        fa,
        fb,
    ) || !row_lacks(s, na, la, ROW_SPINE) || !row_lacks(s, nb, lb, ROW_SPINE) {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    if !unify_pres(s, out, &pa, &pb) {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    let ghost sp = *s;
    proof {
        lemma_rw_below_mono(rw_of(*ra), s0.limit(), sp.limit());
        lemma_rw_below_mono(rw_of(*rb), s0.limit(), sp.limit());
        if lacks_kept(&s0) {
            lemma_kept_same_rows(&s0, &sp);
        }
        if sok {
            lemma_mg_mid_start(&s0, va, vb);
            lemma_mg_pres_step(&s0, &s0, &sp, va, vb, typ_of(pa), typ_of(pb));
        }
    }
    if !absent_pres(s, out, &pa) {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    let ghost sq = *s;
    proof {
        if lacks_kept(&sp) {
            lemma_kept_same_rows(&sp, &sq);
        }
        if sok {
            lemma_mg_pres_step(&s0, &sp, &sq, va, vb, typ_of(pa), Typ::Bool);
            lemma_extends_trans(&s0, &sp, &sq);
            lemma_mg_part_sub(&s0, &sq, va, vb, rna, rnb);
        }
    }
    out.forced_absent(s, la.as_str(), fa, fb);
    let ghost ea = out.assumed();
    proof {
        lemma_rw_below_mono(rw_of(*ra), s0.limit(), sq.limit());
        lemma_rw_below_mono(rw_of(*rb), s0.limit(), sq.limit());
        lemma_rw_below_mono(rw_of(*na), s0.limit(), sq.limit());
        lemma_rw_below_mono(rw_of(*nb), s0.limit(), sq.limit());
        lemma_good_trans(&s0, &sp, &sq);
    }
    let d = unify_rows(s, out, na, nb, variant, fuel, spine - 1);
    proof {
        if sok && d.plain && d.clean {
            lemma_mg_part_step(&s0, &sq, s, va, vb, rna, rnb);
            lemma_mm_res(&s0, s, xa, xb, va, vb);
        }
    }
    proof {
        if d.plain {
            lemma_good_trans(&s0, &sq, s);
            if lacks_kept(&s0) {
                let (ha, hb) = (rw_of(*a_ref), rw_of(*b_ref));
                assert(rest_of(ha) == rw_of(*na));
                assert(rest_of(hb) == rw_of(*nb));
                assert(la@ == lb@);
                lemma_rl_stays(&s0, &*s, rw_of(*na), la@);
                lemma_rl_stays(&s0, &*s, rw_of(*nb), lb@);
                lemma_res_ext(&sq, &*s, typ_of(pa), Typ::Bool);
                lemma_res_ext(&sq, &*s, typ_of(pb), Typ::Bool);
                lemma_res_of_stuck(&*s, Typ::Bool);
            }
            if d.clean {
                let ed = out.assumed();
                let (ta, tb) = (typ_of(pa), typ_of(pb));
                assert forall|sf: Store, n: nat|
                    extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                    &sf,
                    rw_of(*ra),
                    rw_of(*rb),
                    n,
                ) && hyp(&sf, ed, n) by {
                    reveal_with_fuel(eqv_rw, 2);
                    lemma_extends_trans(&sq, s, &sf);
                    lemma_extends_trans(&s0, s, &sf);
                    lemma_gives_rw_use(s, &sf, ea, ed, rw_of(*na), rw_of(*nb), n);
                    if n > 0 {
                        let m = (n - 1) as nat;
                        lemma_hyp_mono(&sf, ea, m);
                        lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                        lemma_res_ext(&sq, &sf, ta, Typ::Bool);
                        lemma_res_ext(&sq, &sf, tb, Typ::Bool);
                        lemma_res_of_stuck(&sf, Typ::Bool);
                        if n > 1 {
                            let m2 = (n - 2) as nat;
                            lemma_hyp_mono(&sf, ea, m2);
                            lemma_gives_rw_use(s, &sf, ea, ed, rw_of(*na), rw_of(*nb), m2);
                            lemma_drop_right(&sf, rw_of(*na), rw_of(*rb), m);
                        }
                    }
                }
            }
            if fin(&s0) {
                assert(fin(&sp));
                assert(fin(&sq));
            }
        }
    }
    Run { clean: d.clean, plain: d.plain, refuted: d.refuted, unclaimed: true, gap: Ghost(gap_after(true, d)) }
}

/// Unifies two entries with one label, at least one of which has uncertain presence, as
/// `Unifier::unify_row` does: the presences, the flags, the fields, then the rows behind them.
/// `a_ref` and `b_ref` are what `ra` and `rb` read as. Two entries of uncertain presence whose
/// fields could clash (which would make both absent), a presence that is not a variable or `Unit`,
/// and a flag or presence variable with kinds, are handed to `Unifier::unify_row`. The run is
/// `unclaimed`; step 2 (`mg_res`) is claimed when one entry is an extension and the parts are in
/// the class `xf_t`, and `mg_res_ag` when both entries have uncertain presence (`mm_ok`,
/// `settle_ok`).
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
fn unify_entries<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    variant: bool,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Extend || a_ref is Maybe,
        b_ref is Extend || b_ref is Maybe,
        a_ref is Maybe || b_ref is Maybe,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        (r.plain || r.refuted) ==> r.unclaimed,
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && !(a_ref is Maybe && b_ref is Maybe) && fin(&*old(s)) && ent_xf(
            &*old(s),
            rw_of(*a_ref),
        ) && ent_xf(&*old(s), rw_of(*b_ref)) ==> mg_res(
            &*old(s),
            &*final(s),
            Typ::Record(rw_of(*ra)),
            Typ::Record(rw_of(*rb)),
        ),
        r.plain && r.clean && fin(&*old(s)) && (mm_ok(&*old(s), rw_of(*a_ref), rw_of(*b_ref))
            || settle_ok(&*old(s), rw_of(*a_ref), rw_of(*b_ref))) ==> mg_res_ag(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 1nat,
{
    let ghost s0 = *s;
    proof {
        if in_fragment(&s0, Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) {
            lemma_rres_no_rec(&s0, rw_of(*ra));
            lemma_rres_no_rec(&s0, rw_of(*rb));
        }
    }
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
    }
    let (la, pa, fa, ma, na) = entry_parts(a_ref);
    let (lb, pb, fb, mb, nb) = entry_parts(b_ref);
    if !same_label(la, lb) {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    let a_maybe = matches!(a_ref, Row::Maybe { .. });
    let b_maybe = matches!(b_ref, Row::Maybe { .. });
    if a_maybe && b_maybe && !(is_open_var(s, fa) || is_open_var(s, fb)) {
        assert(!mm_ok(&s0, rw_of(*a_ref), rw_of(*b_ref)));
        return settle_absent(s, out, ra, rb, a_ref, b_ref, variant, fuel, spine);
    }
    assert(!settle_ok(&s0, rw_of(*a_ref), rw_of(*b_ref)));
    let ghost (rna, rnb) = (Typ::Record(rw_of(*na)), Typ::Record(rw_of(*nb)));
    let ghost admitted = !(a_maybe && b_maybe) && fin(&s0) && ent_xf(&s0, rw_of(*a_ref)) && ent_xf(
        &s0,
        rw_of(*b_ref),
    );
    let ghost mm = fin(&s0) && mm_ok(&s0, rw_of(*a_ref), rw_of(*b_ref));
    let ghost (wa, wb) = if mm {
        (mm_v(rw_of(*a_ref)), mm_v(rw_of(*b_ref)))
    } else {
        (xa, xb)
    };
    let ghost go = admitted || mm;
    proof {
        if admitted {
            lemma_entries_parts(&s0, rw_of(*ra), rw_of(*rb), rw_of(*a_ref), rw_of(*b_ref));
            assert(pres_of(rw_of(*a_ref)) == typ_of(pa));
            assert(pres_of(rw_of(*b_ref)) == typ_of(pb));
        }
        if mm {
            lemma_mm_parts(&s0, rw_of(*a_ref), rw_of(*b_ref));
            lemma_mm_pre(&s0, rw_of(*ra), rw_of(*rb), rw_of(*a_ref), rw_of(*b_ref));
        }
    }
    proof {
        if a_ref is Maybe {
            reveal_with_fuel(rw_below, 2);
        }
        if b_ref is Maybe {
            reveal_with_fuel(rw_below, 2);
        }
    }
    if !unify_pres(s, out, &pa, &pb) {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    let ghost sp = *s;
    proof {
        lemma_typ_below_mono(typ_of(*ma), s0.limit(), sp.limit());
        lemma_typ_below_mono(typ_of(*mb), s0.limit(), sp.limit());
        if lacks_kept(&s0) {
            lemma_kept_same_rows(&s0, &sp);
        }
        if go {
            lemma_mg_mid_start(&s0, wa, wb);
            lemma_mg_pres_step(&s0, &s0, &sp, wa, wb, typ_of(pa), typ_of(pb));
        }
    }
    let dflt = Origin::default();
    let at_a: &Origin = match a_ref {
        Row::Extend { at, .. } => at,
        _ => &dflt,
    };
    let ghost ea = out.assumed();
    let first = out.entry_start();
    let e = unify_flag(s, out, la.as_str(), ma, mb);
    if !e.plain {
        proof {
            lemma_rw_below_mono(rw_of(*ra), s0.limit(), s.limit());
            lemma_rw_below_mono(rw_of(*rb), s0.limit(), s.limit());
        }
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(e.gap@) };
    }
    let ghost s1 = *s;
    proof {
        lemma_typ_below_mono(typ_of(*fa), s0.limit(), s1.limit());
        lemma_typ_below_mono(typ_of(*fb), s0.limit(), s1.limit());
        if lacks_kept(&sp) {
            lemma_kept_same_rows(&sp, &s1);
        }
        if go && e.clean {
            lemma_mg_flag_step(&s0, &sp, &s1, wa, wb, typ_of(*ma), typ_of(*mb));
            lemma_extends_trans(&s0, &sp, &s1);
            lemma_mg_part_sub(&s0, &s1, wa, wb, typ_of(*fa), typ_of(*fb));
        }
    }
    let c = unify_plain(s, out, fa, fb, fuel - 1);
    let ghost ec = out.assumed();
    if !a_maybe {
        out.entry_done(first, at_a, &dflt);
    }
    let ghost s2 = *s;
    proof {
        lemma_rw_below_mono(rw_of(*na), s0.limit(), s2.limit());
        lemma_rw_below_mono(rw_of(*nb), s0.limit(), s2.limit());
        if go && e.clean && c.plain && c.clean {
            lemma_xf_rows_field(
                &s0,
                &s1,
                &s2,
                wa,
                wb,
                typ_of(*fa),
                typ_of(*fb),
                rna,
                rnb,
            );
        }
    }
    let d = unify_rows(s, out, na, nb, variant, fuel, spine - 1);
    proof {
        if go && e.clean && c.plain && c.clean && d.plain && d.clean {
            lemma_extends_trans(&s0, &s1, &s2);
            lemma_mg_part_step(&s0, &s2, s, wa, wb, rna, rnb);
            if admitted {
                lemma_mg_mid_res(&s0, s, xa, xb);
            } else {
                lemma_mm_res(&s0, s, xa, xb, wa, wb);
            }
        }
    }
    proof {
        if c.plain && d.plain {
            lemma_good_trans(&s0, &sp, &s1);
            lemma_good_trans(&s0, &s1, &s2);
            lemma_good_trans(&s0, &s2, s);
            lemma_good_trans(&sp, &s1, &s2);
            lemma_good_trans(&sp, &s2, s);
            lemma_good_trans(&s1, &s2, s);
            if fin(&s0) {
                assert(fin(&sp));
                assert(fin(&s1));
                assert(fin(&s2));
            }
            if e.clean && c.clean && d.clean {
                let ed = out.assumed();
                let ta = typ_of(pa);
                let tb = typ_of(pb);
                assert forall|sf: Store, n: nat|
                    extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                    &sf,
                    rw_of(*ra),
                    rw_of(*rb),
                    n,
                ) && hyp(&sf, ed, n) by {
                    reveal_with_fuel(eqv_rw, 2);
                    lemma_extends_trans(&sp, &s1, &sf);
                    lemma_extends_trans(&s1, s, &sf);
                    lemma_extends_trans(&s2, s, &sf);
                    lemma_extends_trans(&sp, s, &sf);
                    lemma_extends_trans(&s0, s, &sf);
                    lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(*mb), n);
                    lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(*fb), n);
                    lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(*nb), n);
                    if n > 0 {
                        let m = (n - 1) as nat;
                        lemma_hyp_mono(&sf, ea, m);
                        lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(*mb), m);
                        lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(*fb), m);
                        lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(*nb), m);
                        lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                        let q = res(&sp, ta)->Some_0;
                        lemma_res_ext(&sp, &sf, ta, q);
                        lemma_res_ext(&sp, &sf, tb, q);
                        if a_ref is Extend {
                            lemma_res_of_stuck(&sf, Typ::Unit);
                        }
                        if b_ref is Extend {
                            lemma_res_of_stuck(&sf, Typ::Unit);
                        }
                        lemma_res_of_stuck(&sf, Typ::Bool);
                        if res(&sf, ta) == Some(Typ::Bool) {
                            if n > 1 {
                                let m2 = (n - 2) as nat;
                                lemma_hyp_mono(&sf, ea, m2);
                                lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(*mb), m2);
                                lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(*fb), m2);
                                lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(*nb), m2);
                                lemma_drop_right(&sf, rw_of(*na), rw_of(*rb), m);
                            }
                        }
                    }
                }
            }
        }
    }
    Run {
        clean: e.clean && c.clean && d.clean,
        plain: c.plain && d.plain,
        refuted: e.refuted || c.refuted || d.refuted,
        unclaimed: true,
        gap: Ghost(if !c.plain { gap_after(true, c) } else { gap_after(true, d) }),
    }
}

/// Unifies an extension with an entry of uncertain presence that has another label, as
/// `Unifier::unify_row` does for an extension: the label is found in the other row, past the entry
/// (`surface` grows the row variable the other row ends in when it is not there), the flags and
/// fields are unified, and so are the rows without the entry. No claim about substitutions is made
/// for a run that took this path: it is `unclaimed`.
#[verifier::rlimit(200)]
#[allow(clippy::too_many_arguments)]
fn unify_swap_maybe<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    variant: bool,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Extend,
        b_ref is Maybe,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        (r.plain || r.refuted) ==> r.unclaimed,
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 1nat,
{
    let ghost s0 = *s;
    proof {
        if in_fragment(&s0, Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) {
            lemma_rres_no_rec(&s0, rw_of(*ra));
            lemma_rres_no_rec(&s0, rw_of(*rb));
        }
    }
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
    }
    let (l1, _, fa, ma, na) = entry_parts(a_ref);
    if !out.within_row_budget(s, b_ref) {
        out.too_complex(s);
        return Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) };
    }
    let ghost ea = out.assumed();
    let (fb, mb, b_rest): (Ty, Ty, Row) = match surface(s, out, l1, b_ref, ROW_SPINE, true, true) {
        None => {
            out.escape_row(s, ra, rb, variant);
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
        },
        Some(found) => found,
    };
    let ghost ss = *s;
    proof {
        reveal_with_fuel(rw_below, 2);
        lemma_typ_below_mono(typ_of(*fa), s0.limit(), ss.limit());
        lemma_typ_below_mono(typ_of(*ma), s0.limit(), ss.limit());
        lemma_rw_below_mono(rw_of(*na), s0.limit(), ss.limit());
    }
    let first = out.entry_start();
    let e = unify_flag(s, out, l1.as_str(), ma, &mb);
    if !e.plain {
        proof {
            lemma_rw_below_mono(rw_of(*ra), s0.limit(), s.limit());
            lemma_rw_below_mono(rw_of(*rb), s0.limit(), s.limit());
        }
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(e.gap@) };
    }
    let ghost s1 = *s;
    proof {
        lemma_typ_below_mono(typ_of(*fa), ss.limit(), s1.limit());
        lemma_typ_below_mono(typ_of(fb), ss.limit(), s1.limit());
        if lacks_kept(&ss) {
            lemma_kept_same_rows(&ss, &s1);
        }
    }
    let c = unify_plain(s, out, fa, &fb, fuel - 1);
    let ghost ec = out.assumed();
    let dflt = Origin::default();
    let at_a: &Origin = match a_ref {
        Row::Extend { at, .. } => at,
        _ => &dflt,
    };
    out.entry_done(first, at_a, &dflt);
    let ghost s2 = *s;
    proof {
        lemma_rw_below_mono(rw_of(*na), ss.limit(), s2.limit());
        lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s2.limit());
    }
    let d = unify_rows(s, out, na, &b_rest, variant, fuel, spine - 1);
    proof {
        if c.plain && d.plain {
            lemma_good_trans(&s0, &ss, &s1);
            lemma_good_trans(&s0, &s1, &s2);
            lemma_good_trans(&s0, &s2, s);
            if fin(&s0) {
                assert(fin(&ss));
                assert(fin(&s1));
                assert(fin(&s2));
            }
            if e.clean && c.clean && d.clean {
                let ed = out.assumed();
                assert forall|sf: Store, n: nat|
                    extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                    &sf,
                    rw_of(*ra),
                    rw_of(*rb),
                    n,
                ) && hyp(&sf, ed, n) by {
                    reveal_with_fuel(eqv_rw, 2);
                    lemma_extends_trans(&ss, &s1, &sf);
                    lemma_extends_trans(&s1, s, &sf);
                    lemma_extends_trans(&s2, s, &sf);
                    lemma_extends_trans(&ss, s, &sf);
                    lemma_extends_trans(&s0, &ss, &sf);
                    lemma_extends_trans(&s0, s, &sf);
                    lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(mb), n);
                    lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(fb), n);
                    lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(b_rest), n);
                    if n > 0 {
                        let m = (n - 1) as nat;
                        lemma_hyp_mono(&sf, ea, m);
                        lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(mb), m);
                        lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(fb), m);
                        lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(b_rest), m);
                        lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                        let k = choose|k: nat|
                            rfind_m(&ss, rw_of(*b_ref), l1@, k) == Some(
                                (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                            );
                        lemma_rfind_m_ext(&ss, &sf, rw_of(*b_ref), l1@, k);
                        lemma_rfind_m_of_res_eq(&sf, rw_of(*rb), rw_of(*b_ref), l1@, k);
                        assert(eqv_swap(
                            &sf,
                            l1@,
                            typ_of(*fa),
                            typ_of(*ma),
                            rw_of(*na),
                            rw_of(*rb),
                            m,
                        ));
                        lemma_swap_head_l(
                            &sf,
                            rw_of(*ra),
                            rw_of(*rb),
                            l1@,
                            typ_of(*fa),
                            typ_of(*ma),
                            rw_of(*na),
                            n,
                        );
                    }
                }
            }
        }
    }
    Run {
        clean: e.clean && c.clean && d.clean,
        plain: c.plain && d.plain,
        refuted: e.refuted || c.refuted || d.refuted,
        unclaimed: true,
        gap: Ghost(if !c.plain { gap_after(true, c) } else { gap_after(true, d) }),
    }
}

/// Unifies an entry of uncertain presence with an extension that has another label, as
/// `Unifier::unify_row` does for an entry: its label is looked for in the other row, past the
/// extension. A label found there makes the entry present, and the flags, the fields and the rows
/// without the entry are unified. A row that has no such label and ends in `Empty` or in a row
/// variable that lacks it makes the entry absent, and the rest of the entry meets the other row.
/// A row that would have to grow (the old code grows it with an entry of uncertain presence, which
/// `eqv_rw` cannot find again) goes to the rest of the unifier. No claim about substitutions is
/// made for a run that took this path: it is `unclaimed`.
#[verifier::rlimit(200)]
#[allow(clippy::too_many_arguments)]
fn unify_mirror<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    variant: bool,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Maybe,
        b_ref is Extend,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        (r.plain || r.refuted) ==> r.unclaimed,
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && fin(&*old(s)) && ent_xf(&*old(s), rw_of(*a_ref)) && xf_t(
            full(&*old(s), Typ::Record(rw_of(*rb))),
        ) ==> mg_res(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 1nat,
{
    let ghost s0 = *s;
    proof {
        if in_fragment(&s0, Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) {
            lemma_rres_no_rec(&s0, rw_of(*ra));
            lemma_rres_no_rec(&s0, rw_of(*rb));
        }
    }
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    let ghost admitted = fin(&s0) && ent_xf(&s0, rw_of(*a_ref)) && xf_t(full(&s0, xb));
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
        reveal_with_fuel(rw_below, 2);
        if admitted {
            lemma_xf_rows_head(&s0, rw_of(*rb), rw_of(*b_ref));
        }
    }
    let (l1, pa, fa, ma, na) = entry_parts(a_ref);
    let ghost rna = Typ::Record(rw_of(*na));
    if !out.within_row_budget(s, b_ref) {
        out.too_complex(s);
        return Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) };
    }
    let ghost ea = out.assumed();
    match surface(s, out, l1, b_ref, ROW_SPINE, true, false) {
        None => {
            if !row_lacks(s, b_ref, l1, ROW_SPINE) {
                out.escape_row(s, ra, rb, variant);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Mirror) };
            }
            if !absent_pres(s, out, &pa) {
                out.escape_row(s, ra, rb, variant);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
            }
            let ghost sp = *s;
            proof {
                if admitted {
                    lemma_mirror_absent_parts(
                        &s0,
                        rw_of(*ra),
                        rw_of(*rb),
                        rw_of(*a_ref),
                        rw_of(*b_ref),
                    );
                    lemma_mg_mid_start(&s0, xa, xb);
                    lemma_mg_pres_step(&s0, &s0, &sp, xa, xb, typ_of(pa), Typ::Bool);
                    lemma_mg_part_sub(&s0, &sp, xa, xb, rna, xb);
                }
                lemma_rw_below_mono(rw_of(*ra), s0.limit(), sp.limit());
                lemma_rw_below_mono(rw_of(*rb), s0.limit(), sp.limit());
                lemma_rw_below_mono(rw_of(*na), s0.limit(), sp.limit());
                if lacks_kept(&s0) {
                    lemma_kept_same_rows(&s0, &sp);
                }
                lemma_rres_ext(&s0, &sp, rw_of(*rb), rw_of(*b_ref));
                lemma_rres_of_stuck(&sp, rw_of(*b_ref));
            }
            let d = unify_rows(s, out, na, rb, variant, fuel, spine - 1);
            proof {
                if d.plain {
                    lemma_good_trans(&s0, &sp, s);
                    if d.clean && admitted {
                        lemma_mg_part_step(&s0, &sp, s, xa, xb, rna, xb);
                        lemma_mg_mid_res(&s0, s, xa, xb);
                    }
                    if d.clean {
                        let ed = out.assumed();
                        assert forall|sf: Store, n: nat|
                            extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                            &sf,
                            rw_of(*ra),
                            rw_of(*rb),
                            n,
                        ) && hyp(&sf, ed, n) by {
                            reveal_with_fuel(eqv_rw, 2);
                            lemma_extends_trans(&sp, s, &sf);
                            lemma_extends_trans(&s0, s, &sf);
                            lemma_gives_rw_use(s, &sf, ea, ed, rw_of(*na), rw_of(*rb), n);
                            if n > 0 {
                                let m = (n - 1) as nat;
                                lemma_hyp_mono(&sf, ea, m);
                                lemma_gives_rw_use(s, &sf, ea, ed, rw_of(*na), rw_of(*rb), m);
                                lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                                lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                                lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                                lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                                let tp = typ_of(pa);
                                lemma_res_ext(&sp, &sf, tp, Typ::Bool);
                                lemma_res_of_stuck(&sf, Typ::Bool);
                            }
                        }
                    }
                    if fin(&s0) {
                        assert(fin(&sp));
                    }
                }
            }
            Run { clean: d.clean, plain: d.plain, refuted: d.refuted, unclaimed: true, gap: Ghost(gap_after(true, d)) }
        },
        Some((fb, mb, b_rest)) => {
            let ghost ss = *s;
            let ghost rnb = Typ::Record(rw_of(b_rest));
            proof {
                assert(ss == s0);
                if admitted {
                    let k = choose|k: nat|
                        rfind_k(&s0, rw_of(*b_ref), l1@, k) == Some(
                            (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                        );
                    lemma_mirror_found_parts(
                        &s0,
                        rw_of(*ra),
                        rw_of(*rb),
                        rw_of(*a_ref),
                        rw_of(*b_ref),
                        k,
                        typ_of(fb),
                        typ_of(mb),
                        rw_of(b_rest),
                    );
                    lemma_mg_mid_start(&s0, xa, xb);
                }
                lemma_typ_below_mono(typ_of(*fa), s0.limit(), ss.limit());
                lemma_typ_below_mono(typ_of(*ma), s0.limit(), ss.limit());
                lemma_rw_below_mono(rw_of(*na), s0.limit(), ss.limit());
            }
            if !unify_pres(s, out, &pa, &Ty::Unit) {
                out.escape_row(s, ra, rb, variant);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
            }
            let ghost sp = *s;
            proof {
                if admitted {
                    lemma_mg_pres_step(&s0, &s0, &sp, xa, xb, typ_of(pa), Typ::Unit);
                }
                lemma_typ_below_mono(typ_of(*ma), ss.limit(), sp.limit());
                lemma_typ_below_mono(typ_of(mb), ss.limit(), sp.limit());
                if lacks_kept(&ss) {
                    lemma_kept_same_rows(&ss, &sp);
                }
            }
            let e = unify_flag(s, out, l1.as_str(), ma, &mb);
            if !e.plain {
                proof {
                    lemma_rw_below_mono(rw_of(*ra), s0.limit(), s.limit());
                    lemma_rw_below_mono(rw_of(*rb), s0.limit(), s.limit());
                }
                out.escape_row(s, ra, rb, variant);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(e.gap@) };
            }
            let ghost s1 = *s;
            proof {
                if admitted && e.clean {
                    lemma_mg_flag_step(&s0, &sp, &s1, xa, xb, typ_of(*ma), typ_of(mb));
                    lemma_extends_trans(&s0, &sp, &s1);
                    lemma_mg_part_sub(&s0, &s1, xa, xb, typ_of(*fa), typ_of(fb));
                }
                lemma_typ_below_mono(typ_of(*fa), sp.limit(), s1.limit());
                lemma_typ_below_mono(typ_of(fb), sp.limit(), s1.limit());
                if lacks_kept(&sp) {
                    lemma_kept_same_rows(&sp, &s1);
                }
            }
            let c = unify_plain(s, out, fa, &fb, fuel - 1);
            let ghost ec = out.assumed();
            let ghost s2 = *s;
            proof {
                lemma_rw_below_mono(rw_of(*na), ss.limit(), s2.limit());
                lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s2.limit());
                if admitted && e.clean && c.plain && c.clean {
                    lemma_xf_rows_field(
                        &s0,
                        &s1,
                        &s2,
                        xa,
                        xb,
                        typ_of(*fa),
                        typ_of(fb),
                        rna,
                        rnb,
                    );
                }
            }
            let d = unify_rows(s, out, na, &b_rest, variant, fuel, spine - 1);
            proof {
                if admitted && e.clean && c.plain && c.clean && d.plain && d.clean {
                    lemma_extends_trans(&s0, &s1, &s2);
                    lemma_mg_part_step(&s0, &s2, s, xa, xb, rna, rnb);
                    lemma_mg_mid_res(&s0, s, xa, xb);
                }
                if c.plain && d.plain {
                    lemma_good_trans(&s0, &sp, &s1);
                    lemma_good_trans(&s0, &s1, &s2);
                    lemma_good_trans(&s0, &s2, s);
                    if fin(&s0) {
                        assert(fin(&sp));
                        assert(fin(&s1));
                        assert(fin(&s2));
                    }
                    if e.clean && c.clean && d.clean {
                        let ed = out.assumed();
                        let ta = typ_of(pa);
                        assert forall|sf: Store, n: nat|
                            extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                            &sf,
                            rw_of(*ra),
                            rw_of(*rb),
                            n,
                        ) && hyp(&sf, ed, n) by {
                            reveal_with_fuel(eqv_rw, 2);
                            lemma_extends_trans(&sp, &s1, &sf);
                            lemma_extends_trans(&s1, s, &sf);
                            lemma_extends_trans(&s2, s, &sf);
                            lemma_extends_trans(&sp, s, &sf);
                            lemma_extends_trans(&s0, &sp, &sf);
                            lemma_extends_trans(&s0, s, &sf);
                            lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(mb), n);
                            lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(fb), n);
                            lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(b_rest), n);
                            if n > 0 {
                                let m = (n - 1) as nat;
                                lemma_hyp_mono(&sf, ea, m);
                                lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(mb), m);
                                lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(fb), m);
                                lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(b_rest), m);
                                lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                                lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                                lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                                lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                                lemma_res_of_stuck(&sp, Typ::Unit);
                                lemma_res_ext(&sp, &sf, ta, Typ::Unit);
                                lemma_res_of_stuck(&sf, Typ::Unit);
                                let k = choose|k: nat|
                                    rfind_m(&ss, rw_of(*b_ref), l1@, k) == Some(
                                        (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                                    );
                                lemma_rfind_m_ext(&ss, &sf, rw_of(*b_ref), l1@, k);
                                lemma_rfind_m_of_res_eq(&sf, rw_of(*rb), rw_of(*b_ref), l1@, k);
                                assert(eqv_swap(
                                    &sf,
                                    l1@,
                                    typ_of(*fa),
                                    typ_of(*ma),
                                    rw_of(*na),
                                    rw_of(*rb),
                                    m,
                                ));
                                lemma_swap_head_l(
                                    &sf,
                                    rw_of(*ra),
                                    rw_of(*rb),
                                    l1@,
                                    typ_of(*fa),
                                    typ_of(*ma),
                                    rw_of(*na),
                                    n,
                                );
                            }
                        }
                    }
                }
            }
            Run {
                clean: e.clean && c.clean && d.clean,
                plain: c.plain && d.plain,
                refuted: e.refuted || c.refuted || d.refuted,
                unclaimed: true,
                gap: Ghost(if !c.plain { gap_after(true, c) } else { gap_after(true, d) }),
            }
        },
    }
}

/// Unifies an entry of uncertain presence with the closed end of the other row, as
/// `Unifier::unify_row` does: the entry is absent, and the row behind it meets the closed end.
/// `a_ref` and `b_ref` are what `ra` and `rb` read as, one of them the entry and the other the
/// closed end. A presence that is not a variable with no kinds is handed to
/// `Unifier::unify_row`. The run is `unclaimed`; step 2 (`mg_res`) is claimed when the record of
/// the row behind the entry is in the class `xf_t`.
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
fn unify_absent<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    variant: bool,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Maybe && b_ref is Empty || a_ref is Empty && b_ref is Maybe,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        (r.plain || r.refuted) ==> r.unclaimed,
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        r.plain && r.clean ==> closed_ex(&*final(s), rw_of(*ra)) && closed_ex(
            &*final(s),
            rw_of(*rb),
        ),
        r.plain && r.clean ==> {
            let h = if a_ref is Maybe {
                rw_of(*a_ref)
            } else {
                rw_of(*b_ref)
            };
            &&& gone(&*final(s), h)
            &&& rl_ex(&*final(s), rest_of(h), h->Maybe_0)
        },
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && fin(&*old(s)) && xf_t(
            full(
                &*old(s),
                Typ::Record(
                    rest_of(
                        if a_ref is Maybe {
                            rw_of(*a_ref)
                        } else {
                            rw_of(*b_ref)
                        },
                    ),
                ),
            ),
        ) ==> mg_res(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 0nat,
{
    let ghost s0 = *s;
    proof {
        if in_fragment(&s0, Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) {
            lemma_rres_no_rec(&s0, rw_of(*ra));
            lemma_rres_no_rec(&s0, rw_of(*rb));
        }
    }
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
        reveal_with_fuel(rw_below, 2);
    }
    let left = matches!(a_ref, Row::Maybe { .. });
    let entry: &Row = if left { a_ref } else { b_ref };
    let (_, pres, _, _, behind) = entry_parts(entry);
    let ghost (sub_a, sub_b) = if left {
        (Typ::Record(rw_of(*behind)), xb)
    } else {
        (xa, Typ::Record(rw_of(*behind)))
    };
    let ghost admitted = fin(&s0) && xf_t(full(&s0, Typ::Record(rw_of(*behind))));
    proof {
        if admitted {
            lemma_absent_parts(&s0, rw_of(*ra), rw_of(*rb), rw_of(*entry), left);
        }
    }
    if !absent_pres(s, out, &pres) {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    let ghost sp = *s;
    let ghost ea = out.assumed();
    proof {
        if admitted {
            lemma_mg_mid_start(&s0, xa, xb);
            lemma_mg_pres_step(&s0, &s0, &sp, xa, xb, typ_of(pres), Typ::Bool);
            lemma_mg_part_sub(&s0, &sp, xa, xb, sub_a, sub_b);
        }
    }
    proof {
        lemma_rw_below_mono(rw_of(*ra), s0.limit(), sp.limit());
        lemma_rw_below_mono(rw_of(*rb), s0.limit(), sp.limit());
        lemma_rw_below_mono(rw_of(*behind), s0.limit(), sp.limit());
        if lacks_kept(&s0) {
            lemma_kept_same_rows(&s0, &sp);
        }
        let (closed_ref, closed_row) = if left {
            (b_ref, rb)
        } else {
            (a_ref, ra)
        };
        lemma_rres_ext(&s0, &sp, rw_of(*closed_row), rw_of(*closed_ref));
        lemma_rres_of_stuck(&sp, rw_of(*closed_ref));
    }
    let d = if left {
        unify_rows(s, out, behind, rb, variant, fuel, spine - 1)
    } else {
        unify_rows(s, out, ra, behind, variant, fuel, spine - 1)
    };
    proof {
        if d.plain {
            lemma_good_trans(&s0, &sp, s);
            if d.clean && admitted {
                lemma_mg_part_step(&s0, &sp, s, xa, xb, sub_a, sub_b);
                lemma_mg_mid_res(&s0, s, xa, xb);
            }
            if d.clean {
                let h = if left {
                    rw_of(*a_ref)
                } else {
                    rw_of(*b_ref)
                };
                assert(rest_of(h) == rw_of(*behind));
                assert(gone(&sp, h));
                lemma_gone_ext(&sp, s, h);
                let m = choose|m: nat| closed_rd(&*s, rw_of(*behind), m);
                assert(closed_rd(&*s, h, m));
                lemma_closed_rl(&*s, rw_of(*behind), h->Maybe_0, m);
                lemma_closed_of_rres(&s0, &*s, if left { rw_of(*ra) } else { rw_of(*rb) }, h, m);
                lemma_closed_of_rres(
                    &s0,
                    &*s,
                    if left { rw_of(*rb) } else { rw_of(*ra) },
                    Rw::Empty,
                    0,
                );
                let ed = out.assumed();
                let (rest_a, rest_b) = if left {
                    (rw_of(*behind), rw_of(*rb))
                } else {
                    (rw_of(*ra), rw_of(*behind))
                };
                assert forall|sf: Store, n: nat|
                    extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                    &sf,
                    rw_of(*ra),
                    rw_of(*rb),
                    n,
                ) && hyp(&sf, ed, n) by {
                    reveal_with_fuel(eqv_rw, 2);
                    lemma_extends_trans(&sp, s, &sf);
                    lemma_extends_trans(&s0, s, &sf);
                    lemma_gives_rw_use(s, &sf, ea, ed, rest_a, rest_b, n);
                    if n > 0 {
                        let m = (n - 1) as nat;
                        lemma_hyp_mono(&sf, ea, m);
                        lemma_gives_rw_use(s, &sf, ea, ed, rest_a, rest_b, m);
                        lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                        let tp = typ_of(pres);
                        lemma_res_ext(&sp, &sf, tp, Typ::Bool);
                        lemma_res_of_stuck(&sf, Typ::Bool);
                    }
                }
            }
            if fin(&s0) {
                assert(fin(&sp));
            }
        }
    }
    Run { clean: d.clean, plain: d.plain, refuted: d.refuted, unclaimed: true, gap: Ghost(gap_after(true, d)) }
}

/// Unifies two rows as `Unifier::unify_row` does, entry by entry and field against field: a
/// row variable with no kinds and no lacks takes the other row, and anything else (a field
/// of uncertain presence, two labels that differ, a closed end against an entry) is handed
/// to `Unifier::unify_row` from that pair on.
#[verifier::rlimit(500)]
#[verifier::spinoff_prover]
fn unify_rows<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    variant: bool,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) ==> exists|
                sg2: Subst,
            |
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies_rw(sg, rw_of(*ra), rw_of(*rb)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        r.plain && r.clean && (rres(&*old(s), rw_of(*ra)) == Some(Rw::Empty) || rres(
            &*old(s),
            rw_of(*rb),
        ) == Some(Rw::Empty)) ==> closed_ex(&*final(s), rw_of(*ra)) && closed_ex(
            &*final(s),
            rw_of(*rb),
        ),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && xf_in(
            &*old(s),
            Typ::Record(rw_of(*ra)),
            Typ::Record(rw_of(*rb)),
        ) ==> mg_out(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 2nat,
{
    let ghost s0 = *s;
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_agree_self();
    }
    if spine == 0 {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Limit) };
    }
    let ha = row_head(s, ra);
    let hb = row_head(s, rb);
    if matches!(ha, RHead::Lost) || matches!(hb, RHead::Lost) {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Limit) };
    }
    let a_ref: &Row = match &ha {
        RHead::Shared(rc) => rc,
        _ => ra,
    };
    let b_ref: &Row = match &hb {
        RHead::Shared(rc) => rc,
        _ => rb,
    };
    proof {
        assert(rres(&s0, rw_of(*ra)) == Some(rw_of(*a_ref)));
        assert(rres(&s0, rw_of(*rb)) == Some(rw_of(*b_ref)));
        assert(rw_below(rw_of(*a_ref), s0.limit()));
        assert(rw_below(rw_of(*b_ref), s0.limit()));
        if xf_in(&s0, xa, xb) {
            lemma_xf_rows_head(&s0, rw_of(*ra), rw_of(*a_ref));
            lemma_xf_rows_head(&s0, rw_of(*rb), rw_of(*b_ref));
        }
        lemma_rres_stuck(&s0, rw_of(*ra), rw_of(*a_ref));
        lemma_rres_stuck(&s0, rw_of(*rb), rw_of(*b_ref));
        assert forall|sg: Subst| respects(sg, &s0) implies kr_all(
            apply_rw(sg, rw_of(*ra)),
            apply_rw(sg, rw_of(*a_ref)),
        ) && kr_all(apply_rw(sg, rw_of(*rb)), apply_rw(sg, rw_of(*b_ref))) by {
            lemma_apply_rres(sg, &s0, rw_of(*ra), rw_of(*a_ref));
            lemma_apply_rres(sg, &s0, rw_of(*rb), rw_of(*b_ref));
        }
    }
    if matches!(a_ref, Row::Var(_)) || matches!(b_ref, Row::Var(_)) {
        return unify_row_var(s, out, ra, rb, a_ref, b_ref, variant);
    }
    match (a_ref, b_ref) {
        (Row::Empty, Row::Empty) => {
            proof {
                assert(rw_of(*a_ref) == rw_of(*b_ref));
                assert forall|n: nat| #[trigger] eqv_rw(&s0, rw_of(*ra), rw_of(*rb), n) by {
                    lemma_eqv_rw_of_res_eq(&s0, rw_of(*ra), rw_of(*rb), n);
                }
                lemma_gives_rw_of_all(&s0, out.assumed(), rw_of(*ra), rw_of(*rb));
                lemma_closed_of_rres(&s0, &s0, rw_of(*ra), Rw::Empty, 0);
                lemma_closed_of_rres(&s0, &s0, rw_of(*rb), Rw::Empty, 0);
                lemma_mg_refl(&s0, xa, xb);
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
        (Row::Extend { label: l1, .. }, Row::Extend { label: l2, .. }) => {
            if !same_label(l1, l2) {
                unify_ext_swap(s, out, ra, rb, a_ref, b_ref, variant, fuel, spine)
            } else {
                unify_ext_same(s, out, ra, rb, a_ref, b_ref, variant, fuel, spine)
            }
        },
        (Row::Extend { label: l1, .. }, Row::Maybe { label: l2, .. }) if !same_label(l1, l2) => {
            proof {
                reveal_with_fuel(rw_below, 2);
            }
            unify_swap_maybe(s, out, ra, rb, a_ref, b_ref, variant, fuel, spine)
        },
        (Row::Maybe { label: l1, .. }, Row::Extend { label: l2, .. }) if !same_label(l1, l2) => {
            proof {
                reveal_with_fuel(rw_below, 2);
            }
            unify_mirror(s, out, ra, rb, a_ref, b_ref, variant, fuel, spine)
        },
        (Row::Maybe { .. }, Row::Maybe { .. })
        | (Row::Maybe { .. }, Row::Extend { .. })
        | (Row::Extend { .. }, Row::Maybe { .. }) => {
            proof {
                reveal_with_fuel(rw_below, 2);
            }
            unify_entries(s, out, ra, rb, a_ref, b_ref, variant, fuel, spine)
        },
        (Row::Maybe { .. }, Row::Empty) | (Row::Empty, Row::Maybe { .. }) => {
            unify_absent(s, out, ra, rb, a_ref, b_ref, variant, fuel, spine)
        },
        (Row::Extend { label, .. }, Row::Empty) => {
            out.unexpected_label(s, label, a_ref, b_ref, variant);
            Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) }
        },
        (Row::Empty, Row::Extend { label, .. }) => {
            out.missing_label(s, label, a_ref, b_ref, variant);
            Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) }
        },
        _ => {
            proof {
                assert(false);
            }
            out.escape_row(s, ra, rb, variant);
            Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
    }
}

/// `unify_rows` when either row resolves to a row variable: the variable is bound to the other
/// row, which must not mention it and must lack what it lacks, with its lacks and kinds passed on.
#[verifier::rlimit(500)]
#[verifier::spinoff_prover]
#[allow(unused_variables, clippy::too_many_arguments)]
fn unify_row_var<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    variant: bool,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Var || b_ref is Var,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) ==> exists|
                sg2: Subst,
            |
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies_rw(sg, rw_of(*ra), rw_of(*rb)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        r.plain && r.clean && (rres(&*old(s), rw_of(*ra)) == Some(Rw::Empty) || rres(
            &*old(s),
            rw_of(*rb),
        ) == Some(Rw::Empty)) ==> closed_ex(&*final(s), rw_of(*ra)) && closed_ex(
            &*final(s),
            rw_of(*rb),
        ),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && xf_in(
            &*old(s),
            Typ::Record(rw_of(*ra)),
            Typ::Record(rw_of(*rb)),
        ) ==> mg_out(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_agree_self();
        lemma_rres_stuck(&s0, rw_of(*ra), rw_of(*a_ref));
        lemma_rres_stuck(&s0, rw_of(*rb), rw_of(*b_ref));
        assert forall|sg: Subst| respects(sg, &s0) implies kr_all(
            apply_rw(sg, rw_of(*ra)),
            apply_rw(sg, rw_of(*a_ref)),
        ) && kr_all(apply_rw(sg, rw_of(*rb)), apply_rw(sg, rw_of(*b_ref))) by {
            lemma_apply_rres(sg, &s0, rw_of(*ra), rw_of(*a_ref));
            lemma_apply_rres(sg, &s0, rw_of(*rb), rw_of(*b_ref));
        }
    }
    match (a_ref, b_ref) {
        (Row::Var(x), Row::Var(y)) if *x == *y => {
            proof {
                assert(rw_of(*a_ref) == rw_of(*b_ref));
                assert forall|n: nat| #[trigger] eqv_rw(&s0, rw_of(*ra), rw_of(*rb), n) by {
                    lemma_eqv_rw_of_res_eq(&s0, rw_of(*ra), rw_of(*rb), n);
                }
                lemma_gives_rw_of_all(&s0, out.assumed(), rw_of(*ra), rw_of(*rb));
                lemma_mg_refl(&s0, xa, xb);
            }
            return Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
        },
        _ => {},
    }
    let (x, other): (TypeVar, &Row) = match a_ref {
        Row::Var(x) => (*x, b_ref),
        _ => match b_ref {
            Row::Var(x) => (*x, a_ref),
            _ => (0, a_ref),
        },
    };
    let ghost var_first = a_ref is Var;
    proof {
        let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
        let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
        assert(rres(&s0, rx) == Some(Rw::Var(x)));
        assert(rres(&s0, ro) == Some(rw_of(*other)));
        lemma_rres_stuck(&s0, rx, Rw::Var(x));
    }
    let kxo = s.row_kinds_of(&x);
    let kinds_fit = match kxo {
        Some(k) => k.fits_record(),
        None => true,
    };
    if !kinds_fit {
        proof {
            assert(!frag_store(&s0));
        }
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
    }
    let mut lack_work = OCCURS_WORK;
    let lack = lack_tail(s, &x, other, OCCURS_DEPTH, &mut lack_work);
    if matches!(lack, Lack::Clash) {
        proof {
            let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
            let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
            assert(*s == s0);
            assert forall|sg: Subst| respects(sg, &s0) implies !unifies_rw(
                sg,
                rw_of(*ra),
                rw_of(*rb),
            ) by {
                if unifies_rw(sg, rw_of(*ra), rw_of(*rb)) {
                    lemma_unify_rvar(
                        sg,
                        &s0,
                        rw_of(*ra),
                        rw_of(*rb),
                        rx,
                        ro,
                        x,
                        rw_of(*other),
                        var_first,
                    );
                    let l = choose|l: Seq<char>|
                        s0.lacks_at(x, u32::MAX, l) && forall|sg2: Subst|
                            respects(sg2, &s0) ==> !rl(&s0, apply_rw(sg2, rw_of(*other)), l);
                    lemma_rl_kr(&s0, (sg.row)(x), apply_rw(sg, rw_of(*other)), l);
                }
            }
        }
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: true, unclaimed: false, gap: Ghost(Gap::None) };
    }
    if matches!(lack, Lack::Hit) {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    proof {
        let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
        let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
        assert(rw_of(*if var_first { a_ref } else { b_ref }) == Rw::Var(x));
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies kr_all(
            (sg.row)(x),
            apply_rw(sg, rw_of(*other)),
        ) by {
            lemma_unify_rvar(
                sg,
                &s0,
                rw_of(*ra),
                rw_of(*rb),
                rx,
                ro,
                x,
                rw_of(*other),
                var_first,
            );
        }
    }
    if !out.within_row_budget(s, other) {
        let ghost s_full = *s;
        pass_lacks(s, &x, &lack);
        proof {
            if lacks_kept(&s0) {
                assert(s_full == s0);
                if lack is Tail {
                    lemma_kept_nobind(&s0, &*s);
                }
            }
        }
        out.too_complex(s);
        proof {
            if let Lack::Tail(u) = lack {
                assert forall|sg: Subst|
                    respects(sg, &s_full) && unifies_rw(
                        sg,
                        rw_of(*ra),
                        rw_of(*rb),
                    ) implies #[trigger] respects(sg, s) by {
                    lemma_inherit_respects(sg, &s_full, s, x, u, rw_of(*other));
                }
                assert forall|sg: Subst|
                    respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies exists|
                    sg2: Subst,
                | #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                    assert(s_full == s0);
                    assert(respects(sg, &*s));
                }
            } else {
                assert forall|sg: Subst|
                    respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies exists|
                    sg2: Subst,
                | #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                    assert(*s == s0);
                }
            }
        }
        return Run { clean: false, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
    }
    let mut work = OCCURS_WORK;
    if occurs_row_plain(s, x, true, other, OCCURS_DEPTH, &mut work) {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Cycle) };
    }
    let pushable = match kxo {
        Some(k) => check_row(s, k, u32::MAX, other, OCCURS_DEPTH, false),
        None => true,
    };
    if !pushable {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
    }
    proof {
        assert(*s == s0);
    }
    if matches!(lack, Lack::Tail(u) if u == x) {
        out.escape_row(s, ra, rb, variant);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Cycle) };
    }
    let bound_row = Rc::new(copy_row(other));
    out.row_binding(x);
    s.bind_row(x, bound_row);
    let ghost s_b = *s;
    pass_lacks(s, &x, &lack);
    let ghost s_f = *s;
    proof {
        if in_fragment(&s0, xa, xb) {
            let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
            assert(rres(&s0, ro) == Some(rw_of(*other)));
            lemma_rres_no_rec(&s0, ro);
            s_b.lemma_typ_at_follows_subst(&s0);
            lemma_frag_bind_row(&s0, &s_b, x, rw_of(*other));
            if let Some(k) = kxo {
                assert(s0.row_kinds.reading_at(x, u32::MAX) == Some(k));
                assert(k.fits());
            }
        }
    }
    proof {
        let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
        let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
        s_b.lemma_typ_at_follows_subst(&s0);
        assert forall|v: u32| #[trigger] bound(&s_b, v) == bound(&s0, v) by {}
        assert forall|v: u32| #![trigger rbound(&s_b, v)] rbound(&s0, v) is Some implies rbound(
            &s_b,
            v,
        ) == rbound(&s0, v) by {
            assert(v != x);
        }
        assert forall|v: u32| v != x implies #[trigger] rbound(&s_b, v) == rbound(&s0, v) by {}
        assert(rrebinds(&s0, &s_b, x));
        lemma_rrebinds_grows(&s0, &s_b, x);
        assert(extends(&s0, &s_b));
        lemma_bind_row_sound(&s0, &s_b, rx, ro, x, rw_of(*other));
        lemma_lacks_same_grow(&s0, &s_b);
        assert forall|v: u32| #![trigger rbound(&s_b, v)]
            rbound(&s0, v) is None && rbound(&s_b, v) is Some && kxo is None implies s0.row_sort_at(
            v,
            u32::MAX,
        ) == Sort::Any by {
            assert(v == x);
        }
        assert forall|v: u32| #![trigger bound(&s_b, v)]
            bound(&s0, v) is None && bound(&s_b, v) is Some implies s0.sort_at(
            v,
            u32::MAX,
        ) == Sort::Any by {}
        if kxo is None {
            lemma_good_of_plain(&s0, &s_b);
            lemma_good_trans(&s0, &s_b, s);
        }
        if fin(&s0) {
            assert(occ_free_rw(&s0, Tgt::Row(x), rw_of(*other)));
            lemma_fin_bind(&s0, &s_b, Tgt::Row(x), Typ::Unit, rw_of(*other));
        }
        assert(extends(&s_b, s));
        assert forall|n: nat| #[trigger] eqv_rw(s, rw_of(*ra), rw_of(*rb), n) by {
            if !var_first {
                lemma_eqv_rw_sym(&s_b, rx, ro, n);
            }
            lemma_eqv_rw_ext(&s_b, s, rw_of(*ra), rw_of(*rb), n);
        }
        lemma_gives_rw_of_all(s, out.assumed(), rw_of(*ra), rw_of(*rb));
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies #[trigger] respects(
            sg,
            s,
        ) by {
            lemma_unify_rvar(
                sg,
                &s0,
                rw_of(*ra),
                rw_of(*rb),
                rx,
                ro,
                x,
                rw_of(*other),
                var_first,
            );
            assert forall|v: u32, u: Typ| #![trigger bound(&s_b, v), apply(sg, u)]
                bound(&s_b, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
                assert(bound(&s0, v) == Some(u));
            }
            assert forall|v: u32, u: Rw| #![trigger rbound(&s_b, v), apply_rw(sg, u)]
                rbound(&s_b, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
                if v != x {
                    assert(rbound(&s0, v) == Some(u));
                }
            }
            s0.lemma_lacks_at_follows_lacks(&s_b);
            lemma_sorted_by_kinds(sg, &s0, &s_b);
            lemma_respects_rwf(sg, &s0, &s_b);
            assert forall|v: u32, l: Seq<char>| #![trigger s_b.lacks_at(v, u32::MAX, l)]
                s_b.lacks_at(v, u32::MAX, l) implies rl(&s_b, (sg.row)(v), l) by {
                lemma_rl_mono(&s0, &s_b, (sg.row)(v), l);
            }
            assert(respects(sg, &s_b));
            if let Lack::Tail(u) = lack {
                lemma_tail_goal_ext(&s0, &s_b, rw_of(*other), u);
                lemma_inherit_respects(sg, &s_b, s, x, u, rw_of(*other));
            } else {
                assert(*s == s_b);
            }
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies exists|
            sg2: Subst,
        | #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
            assert(respects(sg, &*s));
        }
    }
    proof {
        assert(rbound(&s_f, x) == Some(rw_of(*other)));
        s0.lemma_lacks_at_follows_lacks(&s_b);
        if lacks_kept(&s0) {
            assert forall|l: Seq<char>| #[trigger] s_f.lacks_at(x, u32::MAX, l) implies rl_ex(
                &s_f,
                rbound(&s_f, x)->Some_0,
                l,
            ) by {
                assert(s0.lacks_at(x, u32::MAX, l));
                assert(extends(&s0, &s_f));
                assert(lacks_grow(&s0, &s_f));
                if let Lack::Tail(u) = lack {
                    assert(s_f.lacks_at(u, u32::MAX, l));
                    assert(rbound(&s_f, u) is None);
                }
                assert(rl_ex(&s_f, rw_of(*other), l));
            }
            lemma_kept_bind(&s0, &s_f, x);
        }
    }
    if let Some(k) = kxo {
        let ghost s_pl = *s;
        proof {
            assert(s_pl.row_kinds == s0.row_kinds);
            s0.lemma_row_sorts_follow_row_kinds(&s_pl, x, u32::MAX);
            assert(rbound(&s_pl, x) == Some(rw_of(*other)));
        }
        if !push_bound_row(s, k, x, other) {
            proof {
                lemma_same_tables(&s_pl, &*s);
                if lacks_kept(&s_pl) {
                    lemma_kept_same_rows(&s_pl, &*s);
                }
            }
            out.escape_row(s, ra, rb, variant);
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
        }
        proof {
            let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
            let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
            lemma_good_rowbind(&s0, &s_pl, &*s, x, rw_of(*other));
            assert(extends(&s_pl, &*s));
            assert forall|n: nat| #[trigger] eqv_rw(&*s, rw_of(*ra), rw_of(*rb), n) by {
                lemma_eqv_rw_ext(&s_pl, &*s, rw_of(*ra), rw_of(*rb), n);
            }
            lemma_gives_rw_of_all(&*s, out.assumed(), rw_of(*ra), rw_of(*rb));
            assert forall|sg: Subst|
                respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies exists|
                sg2: Subst,
            | #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                assert(respects(sg, &s_pl));
                assert(respects(sg, &*s));
            }
            if lacks_kept(&s_f) {
                lemma_kept_same_rows(&s_f, &*s);
            }
        }
    }
    proof {
        let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
        let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
        assert(s.row_subst == s_f.row_subst);
        s_f.lemma_row_at_follows_row_subst(&*s);
        assert(extends(&s_f, &*s));
        lemma_extends_trans(&s0, &s_f, &*s);
        if rres(&s0, ro) == Some(Rw::Empty) {
            assert(rw_of(*other) == Rw::Empty);
            assert(rbound(&*s, x) == Some(Rw::Empty));
            reveal_with_fuel(closed_rd, 2);
            assert(closed_rd(&*s, Rw::Var(x), 1));
            lemma_closed_of_rres(&s0, &*s, rx, Rw::Var(x), 1);
            lemma_closed_of_rres(&s0, &*s, ro, Rw::Empty, 0);
        }
        if xf_in(&s0, xa, xb) {
            s.lemma_typ_at_follows_subst(&s_f);
            assert forall|v: u32| #[trigger] bound(&*s, v) == bound(&s_b, v) by {}
            assert forall|v: u32| #[trigger] rbound(&*s, v) == rbound(&s_b, v) by {}
            assert(bnd_ok(&s0, &*s, Tgt::Row(x), Typ::Unit, rw_of(*other)));
            assert(lacks_grow(&s0, &*s));
            assert forall|sg: Subst|
                #![trigger respects(sg, &s0)]
                respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies respects(
                sg,
                &*s,
            ) by {
                assert(respects(sg, &s_f));
            }
            assert forall|l: Seq<char>| #[trigger] s0.lacks_at(x, u32::MAX, l) implies rl_ex(
                &*s,
                rw_of(*other),
                l,
            ) by {
                if let Lack::Tail(u) = lack {
                    assert(s_f.lacks_at(u, u32::MAX, l));
                    assert(s.lacks_at(u, u32::MAX, l));
                    assert(rbound(&*s, u) == rbound(&s0, u));
                }
            }
            lemma_mg_bind_row_arm(
                &s0,
                &*s,
                rw_of(*ra),
                rw_of(*rb),
                rx,
                ro,
                x,
                rw_of(*other),
                var_first,
            );
        }
    }
    Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
}

/// `unify_rows` on two extensions whose labels differ: `surface` finds the first's label in the
/// second row, and the flags, the fields and the rows without the two entries are unified.
#[verifier::rlimit(500)]
#[verifier::spinoff_prover]
#[allow(unused_variables, clippy::too_many_arguments)]
fn unify_ext_swap<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    variant: bool,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Extend,
        b_ref is Extend,
        rw_of(*a_ref)->Ext_0 != rw_of(*b_ref)->Ext_0,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) ==> exists|
                sg2: Subst,
            |
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies_rw(sg, rw_of(*ra), rw_of(*rb)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && xf_in(
            &*old(s),
            Typ::Record(rw_of(*ra)),
            Typ::Record(rw_of(*rb)),
        ) ==> mg_out(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 1nat,
{
    let ghost s0 = *s;
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_agree_self();
        lemma_rres_stuck(&s0, rw_of(*ra), rw_of(*a_ref));
        lemma_rres_stuck(&s0, rw_of(*rb), rw_of(*b_ref));
        if xf_in(&s0, xa, xb) {
            lemma_xf_rows_head(&s0, rw_of(*ra), rw_of(*a_ref));
            lemma_xf_rows_head(&s0, rw_of(*rb), rw_of(*b_ref));
        }
    }
    match (a_ref, b_ref) {
        (
            Row::Extend { label: l1, field: f1, method: m1, at: at1, rest: r1 },
            Row::Extend { label: l2, field: f2, method: m2, at: at2, rest: r2 },
        ) => {
            let (fa, ma, na): (&Ty, &Ty, &Row) = (f1, m1, r1);
            proof {
                assert(rw_of(*a_ref) == Rw::Ext(
                    l1@,
                    Box::new(typ_of(*fa)),
                    Box::new(typ_of(*ma)),
                    Box::new(rw_of(*na)),
                ));
                assert(rw_of(*b_ref) == Rw::Ext(
                    l2@,
                    Box::new(typ_of(**f2)),
                    Box::new(typ_of(**m2)),
                    Box::new(rw_of(**r2)),
                ));
            }
            if !out.within_row_budget(s, b_ref) {
                out.too_complex(s);
                return Run { clean: false, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
            }
            let ghost ea = out.assumed();
            proof {
                if in_fragment(&s0, xa, xb) {
                    lemma_rres_no_rec(&s0, rw_of(*ra));
                    lemma_rres_no_rec(&s0, rw_of(*rb));
                }
            }
            let (fb, mb, b_rest): (Ty, Ty, Row) = match surface(
                s,
                out,
                l1,
                b_ref,
                ROW_SPINE,
                false,
                true,
            ) {
                None => {
                    if row_lacks(s, b_ref, l1, ROW_SPINE) {
                        out.unexpected_label(s, l1, a_ref, b_ref, variant);
                        return Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) };
                    }
                    out.escape_row(s, ra, rb, variant);
                    return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
                },
                Some(found) => found,
            };
            let ghost ss = *s;
            proof {
                lemma_typ_below_mono(typ_of(*fa), s0.limit(), ss.limit());
                lemma_typ_below_mono(typ_of(*ma), s0.limit(), ss.limit());
                lemma_rw_below_mono(rw_of(*na), s0.limit(), ss.limit());
                if xf_in(&s0, xa, xb) {
                    lemma_mg_mid_grow(
                        &s0,
                        &ss,
                        rw_of(*ra),
                        rw_of(*rb),
                        l1@,
                        typ_of(*fa),
                        typ_of(*ma),
                        rw_of(*na),
                        rw_of(*b_ref),
                    );
                    lemma_xf_part_self(&s0, xa, xb);
                    lemma_mg_part_sub(&s0, &ss, xa, xb, xa, xb);
                    lemma_rres_ext(&s0, &ss, rw_of(*ra), rw_of(*a_ref));
                    lemma_rres_ext(&s0, &ss, rw_of(*rb), rw_of(*b_ref));
                    lemma_rres_of_stuck(&ss, rw_of(*a_ref));
                    lemma_rres_of_stuck(&ss, rw_of(*b_ref));
                }
            }
            let first = out.entry_start();
            proof {
                if in_fragment(&s0, xa, xb) {
                    assert(frag_store(&ss) && no_rec(typ_of(*ma)) && no_rec(typ_of(mb)));
                }
            }
            let e = unify_flag(s, out, l1.as_str(), ma, &mb);
            if !e.plain {
                proof {
                    lemma_rw_below_mono(rw_of(*ra), s0.limit(), s.limit());
                    lemma_rw_below_mono(rw_of(*rb), s0.limit(), s.limit());
                }
                out.escape_row(s, ra, rb, variant);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(e.gap@) };
            }
            let ghost s1 = *s;
            proof {
                lemma_typ_below_mono(typ_of(*fa), ss.limit(), s1.limit());
                lemma_typ_below_mono(typ_of(fb), ss.limit(), s1.limit());
                if lacks_kept(&ss) {
                    lemma_kept_same_rows(&ss, &s1);
                }
                if e.clean && xf_in(&s0, xa, xb) {
                    lemma_xf_rows_flag(
                        &ss,
                        &s1,
                        rw_of(*ra),
                        rw_of(*rb),
                        l1@,
                        typ_of(*fa),
                        typ_of(*ma),
                        rw_of(*na),
                        rw_of(*b_ref),
                        typ_of(fb),
                        typ_of(mb),
                        rw_of(b_rest),
                    );
                }
            }
            proof {
                if in_fragment(&s0, xa, xb) {
                    assert(in_fragment(&s1, typ_of(*fa), typ_of(fb)));
                }
            }
            let c = unify_plain(s, out, fa, &fb, fuel - 1);
            let ghost ec = out.assumed();
            out.entry_done(first, at1, &Origin::default());
            let ghost s2 = *s;
            proof {
                lemma_rw_below_mono(rw_of(*na), ss.limit(), s2.limit());
                lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s2.limit());
                if e.clean && c.plain && c.clean && xf_in(&s0, xa, xb) {
                    lemma_xf_rows_field(
                        &ss,
                        &s1,
                        &s2,
                        xa,
                        xb,
                        typ_of(*fa),
                        typ_of(fb),
                        Typ::Record(rw_of(*na)),
                        Typ::Record(rw_of(b_rest)),
                    );
                }
            }
            proof {
                if in_fragment(&s0, xa, xb) && c.plain {
                    assert(in_fragment(&s2, Typ::Record(rw_of(*na)), Typ::Record(rw_of(b_rest))));
                }
            }
            let d = unify_rows(s, out, na, &b_rest, variant, fuel, spine - 1);
            proof {
                if e.clean && c.plain && c.clean && d.plain && d.clean && xf_in(&s0, xa, xb) {
                    lemma_extends_trans(&ss, &s1, &s2);
                    lemma_xf_rows_rest(
                        &ss,
                        &s2,
                        s,
                        xa,
                        xb,
                        Typ::Record(rw_of(*na)),
                        Typ::Record(rw_of(b_rest)),
                    );
                    lemma_extends_trans(&ss, &s2, s);
                    lemma_mg_out_seq(&s0, &ss, s, xa, xb);
                }
            }
            proof {
                if c.plain && d.plain {
                    lemma_good_trans(&s0, &ss, &s1);
                    lemma_good_trans(&s0, &s1, &s2);
                    lemma_good_trans(&s0, &s2, s);
                    if fin(&s0) {
                        assert(fin(&ss));
                        assert(fin(&s1));
                        assert(fin(&s2));
                    }
                    if e.clean && c.clean && d.clean {
                        let ed = out.assumed();
                        assert forall|sf: Store, n: nat|
                            extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                            &sf,
                            rw_of(*ra),
                            rw_of(*rb),
                            n,
                        ) && hyp(&sf, ed, n) by {
                            reveal_with_fuel(eqv_rw, 2);
                            lemma_extends_trans(&ss, &s1, &sf);
                            lemma_extends_trans(&s1, s, &sf);
                            lemma_extends_trans(&s2, s, &sf);
                            lemma_extends_trans(&ss, s, &sf);
                            lemma_extends_trans(&s0, &ss, &sf);
                            lemma_extends_trans(&s0, s, &sf);
                            lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(mb), n);
                            lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(fb), n);
                            lemma_gives_rw_use(
                                s,
                                &sf,
                                ec,
                                ed,
                                rw_of(*na),
                                rw_of(b_rest),
                                n,
                            );
                            if n > 0 {
                                let m = (n - 1) as nat;
                                lemma_hyp_mono(&sf, ea, m);
                                lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(mb), m);
                                lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(fb), m);
                                lemma_gives_rw_use(
                                    s,
                                    &sf,
                                    ec,
                                    ed,
                                    rw_of(*na),
                                    rw_of(b_rest),
                                    m,
                                );
                                lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                                lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                                lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                                lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                                let k = choose|k: nat|
                                    rfind_k(&ss, rw_of(*b_ref), l1@, k) == Some(
                                        (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                                    );
                                lemma_rfind_ext(&ss, &sf, rw_of(*b_ref), l1@, k);
                                lemma_rfind_of_res_eq(&sf, rw_of(*rb), rw_of(*b_ref), l1@, k);
                                lemma_rfind_k_m(&sf, rw_of(*rb), l1@, k);
                                assert(eqv_swap(
                                    &sf,
                                    l1@,
                                    typ_of(*fa),
                                    typ_of(*ma),
                                    rw_of(*na),
                                    rw_of(*rb),
                                    m,
                                ));
                            }
                        }
                    }
                    if !c.unclaimed && !d.unclaimed {
                        let k = choose|k: nat|
                            rfind_k(&ss, rw_of(*b_ref), l1@, k) == Some(
                                (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                            );
                        assert(extends(&s0, &ss));
                        lemma_rres_ext(&s0, &ss, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &ss, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&ss, rw_of(*a_ref));
                        lemma_rres_of_stuck(&ss, rw_of(*b_ref));
                        lemma_rw_below_mono(rw_of(*ra), s0.limit(), ss.limit());
                        lemma_rw_below_mono(rw_of(*rb), s0.limit(), ss.limit());
                        assert forall|sg: Subst|
                            respects(sg, &s0) && unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) implies exists|sg2: Subst|
                            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                            lemma_apply_rres(sg, &s0, rw_of(*ra), rw_of(*a_ref));
                            lemma_apply_rres(sg, &s0, rw_of(*rb), rw_of(*b_ref));
                            lemma_kr_all_via(
                                apply_rw(sg, rw_of(*ra)),
                                apply_rw(sg, rw_of(*rb)),
                                apply_rw(sg, rw_of(*a_ref)),
                                apply_rw(sg, rw_of(*b_ref)),
                            );
                            lemma_kr_all_find(
                                l1@,
                                apply(sg, typ_of(*fa)),
                                apply(sg, typ_of(*ma)),
                                apply_rw(sg, rw_of(*na)),
                                apply_rw(sg, rw_of(*b_ref)),
                            );
                            let sg_s = choose|sg_s: Subst|
                                respects(sg_s, &ss) && agree(sg, sg_s, s0.limit());
                            lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*ra));
                            lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*rb));
                            lemma_unify_rows_swap(
                                sg_s,
                                &ss,
                                rw_of(*ra),
                                rw_of(*rb),
                                rw_of(*b_ref),
                                l1@,
                                typ_of(*fa),
                                typ_of(*ma),
                                rw_of(*na),
                                typ_of(fb),
                                typ_of(mb),
                                rw_of(b_rest),
                                k,
                            );
                            assert(unifies(sg_s, typ_of(*ma), typ_of(mb)));
                            assert(respects(sg_s, &s1));
                            assert(unifies(sg_s, typ_of(*fa), typ_of(fb)));
                            let sg_c = choose|sg_c: Subst|
                                respects(sg_c, &s2) && agree(sg_s, sg_c, s1.limit());
                            lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                            lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s1.limit());
                            lemma_apply_rw_agree(sg_s, sg_c, s1.limit(), rw_of(*na));
                            lemma_apply_rw_agree(sg_s, sg_c, s1.limit(), rw_of(b_rest));
                            assert(unifies_rw(sg_c, rw_of(*na), rw_of(b_rest)));
                            let sg_d = choose|sg_d: Subst|
                                respects(sg_d, &*s) && agree(sg_c, sg_d, s2.limit());
                            lemma_agree_trans(
                                sg,
                                sg_s,
                                sg_c,
                                s0.limit(),
                                s1.limit(),
                                s0.limit(),
                            );
                            lemma_agree_trans(
                                sg,
                                sg_c,
                                sg_d,
                                s0.limit(),
                                s2.limit(),
                                s0.limit(),
                            );
                        }
                        if e.refuted || c.refuted || d.refuted {
                            assert forall|sg: Subst| respects(sg, &s0) implies !unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) by {
                                if unifies_rw(sg, rw_of(*ra), rw_of(*rb)) {
                                    lemma_apply_rres(sg, &s0, rw_of(*ra), rw_of(*a_ref));
                                    lemma_apply_rres(sg, &s0, rw_of(*rb), rw_of(*b_ref));
                                    lemma_kr_all_via(
                                        apply_rw(sg, rw_of(*ra)),
                                        apply_rw(sg, rw_of(*rb)),
                                        apply_rw(sg, rw_of(*a_ref)),
                                        apply_rw(sg, rw_of(*b_ref)),
                                    );
                                    lemma_kr_all_find(
                                        l1@,
                                        apply(sg, typ_of(*fa)),
                                        apply(sg, typ_of(*ma)),
                                        apply_rw(sg, rw_of(*na)),
                                        apply_rw(sg, rw_of(*b_ref)),
                                    );
                                    let sg_s = choose|sg_s: Subst|
                                        respects(sg_s, &ss) && agree(sg, sg_s, s0.limit());
                                    lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*ra));
                                    lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*rb));
                                    lemma_unify_rows_swap(
                                        sg_s,
                                        &ss,
                                        rw_of(*ra),
                                        rw_of(*rb),
                                        rw_of(*b_ref),
                                        l1@,
                                        typ_of(*fa),
                                        typ_of(*ma),
                                        rw_of(*na),
                                        typ_of(fb),
                                        typ_of(mb),
                                        rw_of(b_rest),
                                        k,
                                    );
                                    assert(unifies(sg_s, typ_of(*ma), typ_of(mb)));
                                    assert(respects(sg_s, &s1));
                                    assert(unifies(sg_s, typ_of(*fa), typ_of(fb)));
                                    let sg_c = choose|sg_c: Subst|
                                        respects(sg_c, &s2) && agree(sg_s, sg_c, s1.limit());
                                    lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                                    lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s1.limit());
                                    lemma_apply_rw_agree(sg_s, sg_c, s1.limit(), rw_of(*na));
                                    lemma_apply_rw_agree(
                                        sg_s,
                                        sg_c,
                                        s1.limit(),
                                        rw_of(b_rest),
                                    );
                                    assert(unifies_rw(sg_c, rw_of(*na), rw_of(b_rest)));
                                }
                            }
                        }
                    }
                }
            }
            proof {
if !(c.plain && d.plain) && !c.unclaimed && (!c.plain || !d.unclaimed) && (e.refuted || c.refuted
 || (c.plain && d.refuted)) {
                        let k = choose|k: nat|
                            rfind_k(&ss, rw_of(*b_ref), l1@, k) == Some(
                                (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                            );
                        assert(extends(&s0, &ss));
                        lemma_rres_ext(&s0, &ss, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &ss, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&ss, rw_of(*a_ref));
                        lemma_rres_of_stuck(&ss, rw_of(*b_ref));
                        lemma_rw_below_mono(rw_of(*ra), s0.limit(), ss.limit());
                        lemma_rw_below_mono(rw_of(*rb), s0.limit(), ss.limit());

                            assert forall|sg: Subst| respects(sg, &s0) implies !unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) by {
                                if unifies_rw(sg, rw_of(*ra), rw_of(*rb)) {
                                    lemma_apply_rres(sg, &s0, rw_of(*ra), rw_of(*a_ref));
                                    lemma_apply_rres(sg, &s0, rw_of(*rb), rw_of(*b_ref));
                                    lemma_kr_all_via(
                                        apply_rw(sg, rw_of(*ra)),
                                        apply_rw(sg, rw_of(*rb)),
                                        apply_rw(sg, rw_of(*a_ref)),
                                        apply_rw(sg, rw_of(*b_ref)),
                                    );
                                    lemma_kr_all_find(
                                        l1@,
                                        apply(sg, typ_of(*fa)),
                                        apply(sg, typ_of(*ma)),
                                        apply_rw(sg, rw_of(*na)),
                                        apply_rw(sg, rw_of(*b_ref)),
                                    );
                                    let sg_s = choose|sg_s: Subst|
                                        respects(sg_s, &ss) && agree(sg, sg_s, s0.limit());
                                    lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*ra));
                                    lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*rb));
                                    lemma_unify_rows_swap(
                                        sg_s,
                                        &ss,
                                        rw_of(*ra),
                                        rw_of(*rb),
                                        rw_of(*b_ref),
                                        l1@,
                                        typ_of(*fa),
                                        typ_of(*ma),
                                        rw_of(*na),
                                        typ_of(fb),
                                        typ_of(mb),
                                        rw_of(b_rest),
                                        k,
                                    );
                                    assert(unifies(sg_s, typ_of(*ma), typ_of(mb)));
                                    assert(respects(sg_s, &s1));
                                    assert(unifies(sg_s, typ_of(*fa), typ_of(fb)));
                                    if c.plain {
let sg_c = choose|sg_c: Subst|
                                        respects(sg_c, &s2) && agree(sg_s, sg_c, s1.limit());
                                    lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                                    lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s1.limit());
                                    lemma_apply_rw_agree(sg_s, sg_c, s1.limit(), rw_of(*na));
                                    lemma_apply_rw_agree(
                                        sg_s,
                                        sg_c,
                                        s1.limit(),
                                        rw_of(b_rest),
                                    );
                                    assert(unifies_rw(sg_c, rw_of(*na), rw_of(b_rest)));
}
                                }
                            }
                        }
}
            Run {
                clean: e.clean && c.clean && d.clean,
                plain: c.plain && d.plain,
                refuted: e.refuted || c.refuted || (c.plain && d.refuted),
                unclaimed: c.unclaimed || (c.plain && d.unclaimed),
                gap: Ghost(if !c.plain { gap_after(false, c) } else { gap_after(c.unclaimed, d) }),
            }
        },
        _ => {
            proof {
                assert(false);
            }
            Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
    }
}

/// `unify_rows` on two extensions of one label: the flags, the fields and the rests are unified.
#[verifier::rlimit(500)]
#[verifier::spinoff_prover]
#[allow(unused_variables, clippy::too_many_arguments)]
fn unify_ext_same<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    variant: bool,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Extend,
        b_ref is Extend,
        rw_of(*a_ref)->Ext_0 == rw_of(*b_ref)->Ext_0,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) ==> exists|
                sg2: Subst,
            |
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies_rw(sg, rw_of(*ra), rw_of(*rb)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && xf_in(
            &*old(s),
            Typ::Record(rw_of(*ra)),
            Typ::Record(rw_of(*rb)),
        ) ==> mg_out(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 1nat,
{
    let ghost s0 = *s;
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_agree_self();
        lemma_rres_stuck(&s0, rw_of(*ra), rw_of(*a_ref));
        lemma_rres_stuck(&s0, rw_of(*rb), rw_of(*b_ref));
        if xf_in(&s0, xa, xb) {
            lemma_xf_rows_head(&s0, rw_of(*ra), rw_of(*a_ref));
            lemma_xf_rows_head(&s0, rw_of(*rb), rw_of(*b_ref));
        }
    }
    match (a_ref, b_ref) {
        (
            Row::Extend { label: l1, field: f1, method: m1, at: at1, rest: r1 },
            Row::Extend { label: l2, field: f2, method: m2, at: at2, rest: r2 },
        ) => {
            let (fa, fb): (&Ty, &Ty) = (f1, f2);
            let (ma, mb): (&Ty, &Ty) = (m1, m2);
            let (na, nb): (&Row, &Row) = (r1, r2);
            proof {
                assert(rw_of(*a_ref) == Rw::Ext(
                    l1@,
                    Box::new(typ_of(*fa)),
                    Box::new(typ_of(*ma)),
                    Box::new(rw_of(*na)),
                ));
                assert(rw_of(*b_ref) == Rw::Ext(
                    l2@,
                    Box::new(typ_of(*fb)),
                    Box::new(typ_of(*mb)),
                    Box::new(rw_of(*nb)),
                ));
                assert(l1@ == l2@);
            }
            let ghost ea = out.assumed();
            let first = out.entry_start();
            proof {
                if in_fragment(&s0, xa, xb) {
                    lemma_rres_no_rec(&s0, rw_of(*ra));
                    lemma_rres_no_rec(&s0, rw_of(*rb));
                }
            }
            let e = unify_flag(s, out, l1.as_str(), ma, mb);
            if !e.plain {
                out.escape_row(s, ra, rb, variant);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(e.gap@) };
            }
            let ghost s1 = *s;
            proof {
                lemma_typ_below_mono(typ_of(*fa), s0.limit(), s1.limit());
                lemma_typ_below_mono(typ_of(*fb), s0.limit(), s1.limit());
                if lacks_kept(&s0) {
                    lemma_kept_same_rows(&s0, &s1);
                }
                if e.clean && xf_in(&s0, xa, xb) {
                    lemma_rfind_one(&s0, rw_of(*b_ref));
                    lemma_xf_rows_flag(
                        &s0,
                        &s1,
                        rw_of(*ra),
                        rw_of(*rb),
                        l1@,
                        typ_of(*fa),
                        typ_of(*ma),
                        rw_of(*na),
                        rw_of(*b_ref),
                        typ_of(*fb),
                        typ_of(*mb),
                        rw_of(*nb),
                    );
                }
            }
            proof {
                if in_fragment(&s0, xa, xb) {
                    assert(in_fragment(&s1, typ_of(*fa), typ_of(*fb)));
                }
            }
            let c = unify_plain(s, out, fa, fb, fuel - 1);
            let ghost ec = out.assumed();
            out.entry_done(first, at1, at2);
            let ghost s2 = *s;
            proof {
                lemma_rw_below_mono(rw_of(*na), s0.limit(), s2.limit());
                lemma_rw_below_mono(rw_of(*nb), s0.limit(), s2.limit());
                if e.clean && c.plain && c.clean && xf_in(&s0, xa, xb) {
                    lemma_xf_rows_field(
                        &s0,
                        &s1,
                        &s2,
                        xa,
                        xb,
                        typ_of(*fa),
                        typ_of(*fb),
                        Typ::Record(rw_of(*na)),
                        Typ::Record(rw_of(*nb)),
                    );
                }
            }
            proof {
                if in_fragment(&s0, xa, xb) && c.plain {
                    assert(in_fragment(&s2, Typ::Record(rw_of(*na)), Typ::Record(rw_of(*nb))));
                }
            }
            let d = unify_rows(s, out, na, nb, variant, fuel, spine - 1);
            proof {
                if e.clean && c.plain && c.clean && d.plain && d.clean && xf_in(&s0, xa, xb) {
                    lemma_extends_trans(&s0, &s1, &s2);
                    lemma_xf_rows_rest(
                        &s0,
                        &s2,
                        s,
                        xa,
                        xb,
                        Typ::Record(rw_of(*na)),
                        Typ::Record(rw_of(*nb)),
                    );
                }
            }
            proof {
                if c.plain && d.plain {
                    lemma_good_trans(&s0, &s1, &s2);
                    lemma_good_trans(&s0, &s2, s);
                    lemma_good_trans(&s1, &s2, s);
                    if e.clean && c.clean && d.clean {
                        let ed = out.assumed();
                        assert forall|sf: Store, n: nat|
                            extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                            &sf,
                            rw_of(*ra),
                            rw_of(*rb),
                            n,
                        ) && hyp(&sf, ed, n) by {
                            reveal_with_fuel(eqv_rw, 2);
                            lemma_extends_trans(&s1, s, &sf);
                            lemma_extends_trans(&s2, s, &sf);
                            lemma_extends_trans(&s0, s, &sf);
                            lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(*mb), n);
                            lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(*fb), n);
                            lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(*nb), n);
                            if n > 0 {
                                let m = (n - 1) as nat;
                                lemma_hyp_mono(&sf, ea, m);
                                lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(*mb), m);
                                lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(*fb), m);
                                lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(*nb), m);
                                lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                                lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                                lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                                lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                            }
                        }
                    }
                    if !c.unclaimed && !d.unclaimed {
                        assert forall|sg: Subst|
                            respects(sg, &s0) && unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) implies exists|sg2: Subst|
                            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                            lemma_unify_rows_cons(
                                sg,
                                &s0,
                                rw_of(*ra),
                                rw_of(*rb),
                                l1@,
                                typ_of(*fa),
                                typ_of(*ma),
                                rw_of(*na),
                                typ_of(*fb),
                                typ_of(*mb),
                                rw_of(*nb),
                            );
                            assert(unifies(sg, typ_of(*ma), typ_of(*mb)));
                            assert(respects(sg, &s1));
                            assert(unifies(sg, typ_of(*fa), typ_of(*fb)));
                            let sg_c = choose|sg_c: Subst|
                                respects(sg_c, &s2) && agree(sg, sg_c, s1.limit());
                            lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                            lemma_rw_below_mono(rw_of(*nb), s0.limit(), s1.limit());
                            lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*na));
                            lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*nb));
                            assert(unifies_rw(sg_c, rw_of(*na), rw_of(*nb)));
                            let sg_d = choose|sg_d: Subst|
                                respects(sg_d, &*s) && agree(sg_c, sg_d, s2.limit());
                            lemma_agree_trans(
                                sg,
                                sg_c,
                                sg_d,
                                s0.limit(),
                                s2.limit(),
                                s0.limit(),
                            );
                        }
                        if e.refuted || c.refuted || d.refuted {
                            assert forall|sg: Subst| respects(sg, &s0) implies !unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) by {
                                if unifies_rw(sg, rw_of(*ra), rw_of(*rb)) {
                                    lemma_unify_rows_cons(
                                        sg,
                                        &s0,
                                        rw_of(*ra),
                                        rw_of(*rb),
                                        l1@,
                                        typ_of(*fa),
                                        typ_of(*ma),
                                        rw_of(*na),
                                        typ_of(*fb),
                                        typ_of(*mb),
                                        rw_of(*nb),
                                    );
                                    assert(unifies(sg, typ_of(*ma), typ_of(*mb)));
                                    assert(respects(sg, &s1));
                                    assert(unifies(sg, typ_of(*fa), typ_of(*fb)));
                                    let sg_c = choose|sg_c: Subst|
                                        respects(sg_c, &s2) && agree(sg, sg_c, s1.limit());
                                    lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                                    lemma_rw_below_mono(rw_of(*nb), s0.limit(), s1.limit());
                                    lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*na));
                                    lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*nb));
                                    assert(unifies_rw(sg_c, rw_of(*na), rw_of(*nb)));
                                }
                            }
                        }
                    }
                    if fin(&s0) {
                        assert(fin(&s1));
                        assert(fin(&s2));
                    }
                }
            }
            proof {
if !(c.plain && d.plain) && !c.unclaimed && (!c.plain || !d.unclaimed) && (e.refuted || c.refuted
 || (c.plain && d.refuted)) {

                            assert forall|sg: Subst| respects(sg, &s0) implies !unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) by {
                                if unifies_rw(sg, rw_of(*ra), rw_of(*rb)) {
                                    lemma_unify_rows_cons(
                                        sg,
                                        &s0,
                                        rw_of(*ra),
                                        rw_of(*rb),
                                        l1@,
                                        typ_of(*fa),
                                        typ_of(*ma),
                                        rw_of(*na),
                                        typ_of(*fb),
                                        typ_of(*mb),
                                        rw_of(*nb),
                                    );
                                    assert(unifies(sg, typ_of(*ma), typ_of(*mb)));
                                    assert(respects(sg, &s1));
                                    assert(unifies(sg, typ_of(*fa), typ_of(*fb)));
                                    if c.plain {
let sg_c = choose|sg_c: Subst|
                                        respects(sg_c, &s2) && agree(sg, sg_c, s1.limit());
                                    lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                                    lemma_rw_below_mono(rw_of(*nb), s0.limit(), s1.limit());
                                    lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*na));
                                    lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*nb));
                                    assert(unifies_rw(sg_c, rw_of(*na), rw_of(*nb)));
}
                                }
                            }
                        }
}
Run {
                clean: e.clean && c.clean && d.clean,
                plain: c.plain && d.plain,
                refuted: e.refuted || c.refuted || (c.plain && d.refuted),
                unclaimed: c.unclaimed || (c.plain && d.unclaimed),
                gap: Ghost(if !c.plain { gap_after(false, c) } else { gap_after(c.unclaimed, d) }),
            }
        },
        _ => {
            proof {
                assert(false);
            }
            Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
    }
}

/// Two rows that `gives_rw` make the records (or variants) they close equal.
proof fn lemma_gives_of_rows(
    s0: &Store,
    s: &Store,
    e0: Set<(Typ, Typ)>,
    e1: Set<(Typ, Typ)>,
    tp: Typ,
    tq: Typ,
    hp: Typ,
    hq: Typ,
    pr: Rw,
    qr: Rw,
)
    requires
        extends(s0, s),
        res(s0, tp) == Some(hp),
        res(s0, tq) == Some(hq),
        (hp == Typ::Record(pr) && hq == Typ::Record(qr)) || (hp == Typ::Variant(pr) && hq
            == Typ::Variant(qr)),
        gives_rw(s, e0, e1, pr, qr),
    ensures
        gives(s, e0, e1, tp, tq),
{
    assert forall|sf: Store, n: nat| extends(s, &sf) && #[trigger] hyp(&sf, e0, n) implies eqv(
        &sf,
        tp,
        tq,
        n,
    ) && hyp(&sf, e1, n) by {
        reveal_with_fuel(eqv, 2);
        lemma_extends_trans(s0, s, &sf);
        lemma_gives_rw_use(s, &sf, e0, e1, pr, qr, n);
        if n > 0 {
            lemma_hyp_mono(&sf, e0, (n - 1) as nat);
            lemma_gives_rw_use(s, &sf, e0, e1, pr, qr, (n - 1) as nat);
            lemma_res_ext(s0, &sf, tp, hp);
            lemma_res_ext(s0, &sf, tq, hq);
            lemma_res_stuck(s0, tp, hp);
            lemma_res_stuck(s0, tq, hq);
            lemma_res_of_stuck(&sf, hp);
            lemma_res_of_stuck(&sf, hq);
        }
    }
}

/// Two functions read the same, at one level, when their arguments (paired the other way
/// round, as the unifier walks them) and results do, one level down.
proof fn lemma_eqv_func_at(
    sf: &Store,
    tp: Typ,
    tq: Typ,
    xs: Seq<Typ>,
    r: Box<Typ>,
    ys: Seq<Typ>,
    q: Box<Typ>,
    n: nat,
)
    requires
        n > 0,
        res(sf, tp) == Some(Typ::Func(xs, r)),
        res(sf, tq) == Some(Typ::Func(ys, q)),
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] eqv(sf, ys[i], xs[i], (n - 1) as nat),
        eqv(sf, *r, *q, (n - 1) as nat),
    ensures
        eqv(sf, tp, tq, n),
{
    reveal_with_fuel(eqv, 2);
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] eqv(
        sf,
        xs[i],
        ys[i],
        (n - 1) as nat,
    ) by {
        lemma_eqv_sym(sf, ys[i], xs[i], (n - 1) as nat);
    }
    lemma_args_all(sf, xs, ys, (n - 1) as nat);
}

/// Unfolding a recursive type keeps every variable inside the bound.
proof fn lemma_subst_below(t: Typ, v: u32, w: Typ, n: int)
    requires
        typ_below(t, n),
        typ_below(w, n),
    ensures
        typ_below(subst_ty(t, v, w), n),
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => {
            lemma_subst_args_below(t, v, w, n, xs.len());
            lemma_subst_below(*r, v, w, n);
            let ys = subst_args(t, v, w, xs.len());
            reveal_with_fuel(typ_below, 2);
            assert forall|i: int| 0 <= i < ys.len() implies typ_below(#[trigger] ys[i], n) by {}
        },
        Typ::Record(r) | Typ::Variant(r) => lemma_subst_rw_below(r, v, w, n),
        Typ::Rec(b, body) => {
            if b != v {
                lemma_subst_below(*body, v, w, n);
            }
        },
        _ => {},
    }
}

proof fn lemma_subst_args_below(t: Typ, v: u32, w: Typ, n: int, k: nat)
    requires
        t is Func,
        typ_below(t, n),
        typ_below(w, n),
        k <= t->Func_0.len(),
    ensures
        subst_args(t, v, w, k).len() == k,
        forall|i: int|
            0 <= i < k ==> #[trigger] subst_args(t, v, w, k)[i] == subst_ty(t->Func_0[i], v, w)
                && typ_below(subst_args(t, v, w, k)[i], n),
    decreases t, 0nat, k,
{
    if k > 0 {
        lemma_subst_args_below(t, v, w, n, (k - 1) as nat);
        let xs = t->Func_0;
        assert(typ_below(xs[(k - 1) as int], n));
        lemma_subst_below(xs[(k - 1) as int], v, w, n);
    }
}

proof fn lemma_subst_rw_below(r: Rw, v: u32, w: Typ, n: int)
    requires
        rw_below(r, n),
        typ_below(w, n),
    ensures
        rw_below(subst_rw(r, v, w), n),
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            lemma_subst_below(*t, v, w, n);
            lemma_subst_below(*m, v, w, n);
            lemma_subst_rw_below(*rest, v, w, n);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            lemma_subst_below(*t, v, w, n);
            lemma_subst_below(*m, v, w, n);
            lemma_subst_rw_below(*rest, v, w, n);
        },
        _ => {},
    }
}

proof fn lemma_unf_below(t: Typ, n: int)
    requires
        typ_below(t, n),
    ensures
        typ_below(unf(t), n),
{
    if let Typ::Rec(v, b) = t {
        lemma_subst_below(*b, v, t, n);
    }
}

proof fn lemma_unf_k_below(t: Typ, n: int, k: nat)
    requires
        typ_below(t, n),
    ensures
        typ_below(unf_k(t, k), n),
    decreases k,
{
    if k > 0 {
        if let Typ::Rec(..) = t {
            lemma_unf_below(t, n);
            lemma_unf_k_below(unf(t), n, (k - 1) as nat);
        }
    }
}

proof fn lemma_open_head_below(t: Typ, n: int)
    requires
        typ_below(t, n),
    ensures
        typ_below(open_head(t), n),
{
    lemma_unf_k_below(t, n, stacked(t) + 1);
}

/// `unfold_head` of `Ty::unfold_head`: the type unfolded to its constructor.
#[verifier::external_body]
fn unfold_head(t: &Ty) -> (r: Ty)
    ensures
        typ_of(r) == open_head(typ_of(*t)),
{
    t.unfold_head()
}

/// A recursive pair that unifies, taking itself as given, unifies: each pair in `e0` holds to
/// `n` levels, then the recursive pair holds to `n` levels by induction on `n`, because each
/// level of it is the unfolding one level down.
proof fn lemma_rec_levels(
    sf: &Store,
    e0: Set<(Typ, Typ)>,
    e1: Set<(Typ, Typ)>,
    hp: Typ,
    hq: Typ,
    n: nat,
)
    requires
        !(hp is Var),
        !(hq is Var),
        hp is Rec || hq is Rec,
        is_stuck(sf, hp),
        is_stuck(sf, hq),
        forall|m: nat|
            #![trigger hyp(sf, e0.insert((hp, hq)), m)]
            hyp(sf, e0.insert((hp, hq)), m) ==> eqv(sf, open_head(hp), open_head(hq), m)
                && hyp(sf, e1, m),
        hyp(sf, e0, n),
    ensures
        eqv(sf, hp, hq, n),
    decreases n,
{
    reveal_with_fuel(eqv, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_hyp_mono(sf, e0, m);
        lemma_rec_levels(sf, e0, e1, hp, hq, m);
        assert(hyp(sf, e0.insert((hp, hq)), m)) by {
            assert forall|p: (Typ, Typ)| #[trigger] e0.insert((hp, hq)).contains(p) implies eqv(
                sf,
                p.0,
                p.1,
                m,
            ) by {
                if p != (hp, hq) {
                    assert(e0.contains(p));
                }
            }
        }
        assert(eqv(sf, open_head(hp), open_head(hq), m));
        lemma_res_of_stuck(sf, hp);
        lemma_res_of_stuck(sf, hq);
    }
}

/// The variable a type is, if it is one.
pub open spec fn ty_var(t: Ty) -> Option<u32> {
    match t {
        Ty::Var(y) => Some(y),
        _ => None,
    }
}

/// The head of the type reads as a variable the sort `k` can stand for, or as a constructor
/// with no parts that satisfies it.
pub open spec fn field_ok(s: &Store, k: Sort, f: Typ) -> bool {
    match res(s, f) {
        Some(Typ::Var(w)) => finer(s.sort_at(w, u32::MAX), k),
        Some(h) => leaf_ok(k, h),
        None => false,
    }
}

/// The row reads, through the row substitution, as entries with these field types and then
/// ends in `e`, which is `Empty` or a row variable.
pub open spec fn entries(s: &Store, r: Rw, fs: Seq<Typ>, e: Rw) -> bool
    decreases fs.len(),
{
    if fs.len() == 0 {
        rres(s, r) == Some(e)
    } else {
        match rres(s, r) {
            Some(Rw::Ext(_, f, _, rest)) => *f == fs[0] && entries(s, *rest, fs.drop_first(), e),
            _ => false,
        }
    }
}

/// The end of a record's row is `Empty` or a row variable.
pub open spec fn tail_end(e: Rw) -> bool {
    e == Rw::Empty || e is Var
}

/// The end of a record's row satisfies the sort `k`: a row variable is at least as fine.
pub open spec fn end_ok(s: &Store, k: Sort, e: Rw) -> bool {
    match e {
        Rw::Var(rv) => finer(s.row_sort_at(rv, u32::MAX), k),
        _ => true,
    }
}

/// What the kinds step leaves of row sorts when the record's row ends in `e`: a closed row
/// changes none, and an open one takes on the sort of the variable it ends in, which becomes one
/// of its old sort and `ks` and finer than both.
pub open spec fn row_pushed(s0: &Store, s: &Store, ks: Sort, e: Rw) -> bool {
    match e {
        Rw::Var(rv) => {
            &&& finer(s.row_sort_at(rv, u32::MAX), s0.row_sort_at(rv, u32::MAX))
            &&& finer(s.row_sort_at(rv, u32::MAX), ks)
            &&& (s.row_sort_at(rv, u32::MAX) == s0.row_sort_at(rv, u32::MAX) || s.row_sort_at(
                rv,
                u32::MAX,
            ) == ks)
            &&& forall|v: u32|
                #![trigger s.row_sort_at(v, u32::MAX)]
                v != rv ==> s.row_sort_at(v, u32::MAX) == s0.row_sort_at(v, u32::MAX)
        },
        _ => forall|v: u32|
            #![trigger s.row_sort_at(v, u32::MAX)]
            s.row_sort_at(v, u32::MAX) == s0.row_sort_at(v, u32::MAX),
    }
}

/// What walking the fields `fs` of a record leaves when `x` is the variable the record is bound
/// to: sorts only got finer, a variable other than `x` has the sort `ks` only if it is
/// the head of one of the fields (or kept its sort), and every field is a variable or constructor
/// with no parts that satisfies `ks`, and is not `x`.
pub open spec fn pushed(s0: &Store, s: &Store, ks: Sort, x: u32, fs: Seq<Typ>) -> bool {
    &&& forall|v: u32|
        #![trigger s.sort_at(v, u32::MAX)]
        v != x ==> finer(s.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX))
    &&& forall|v: u32|
        #![trigger s.sort_at(v, u32::MAX)]
        v != x ==> (s.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX) || (s.sort_at(
            v,
            u32::MAX,
        ) == ks && exists|j: int|
            0 <= j < fs.len() && res(s, #[trigger] fs[j]) == Some(Typ::Var(v))))
    &&& forall|j: int|
        0 <= j < fs.len() ==> field_ok(s, ks, #[trigger] fs[j]) && res(s, fs[j]) != Some(
            Typ::Var(x),
        )
}

proof fn lemma_same_tables(s: &Store, s2: &Store)
    requires
        s.subst == s2.subst,
        s.row_subst == s2.row_subst,
    ensures
        extends(s, s2),
        forall|v: u32| #[trigger] bound(s, v) == bound(s2, v),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s2, v),
{
    s.lemma_typ_at_follows_subst(s2);
    s.lemma_row_at_follows_row_subst(s2);
}

proof fn lemma_res_same(s: &Store, s2: &Store, t: Typ)
    requires
        extends(s, s2),
        forall|v: u32| #[trigger] bound(s, v) == bound(s2, v),
    ensures
        res(s, t) == res(s2, t),
{
    match res(s, t) {
        Some(h) => {
            lemma_res_ext(s, s2, t, h);
            lemma_res_stuck(s, t, h);
            lemma_res_of_stuck(s2, h);
        },
        None => lemma_res_none_ext(s, s2, t),
    }
}

proof fn lemma_rres_same(s: &Store, s2: &Store, r: Rw)
    requires
        extends(s, s2),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s2, v),
    ensures
        rres(s, r) == rres(s2, r),
{
    match rres(s, r) {
        Some(h) => {
            lemma_rres_ext(s, s2, r, h);
            lemma_rres_stuck(s, r, h);
            lemma_rres_of_stuck(s2, h);
        },
        None => lemma_rres_none_ext(s, s2, r),
    }
}

proof fn lemma_entries_same(s: &Store, s2: &Store, r: Rw, fs: Seq<Typ>, e: Rw)
    requires
        extends(s, s2),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s2, v),
        entries(s, r, fs, e),
    ensures
        entries(s2, r, fs, e),
    decreases fs.len(),
{
    lemma_rres_same(s, s2, r);
    if fs.len() > 0 {
        if let Some(Rw::Ext(_, _, _, rest)) = rres(s, r) {
            lemma_entries_same(s, s2, *rest, fs.drop_first(), e);
        }
    }
}

proof fn lemma_row_pushed_rebase(s0: &Store, s1: &Store, s2: &Store, ks: Sort, e: Rw)
    requires
        s1.row_kinds == s0.row_kinds,
        row_pushed(s1, s2, ks, e),
    ensures
        row_pushed(s0, s2, ks, e),
{
    assert forall|v: u32| #![trigger s1.row_sort_at(v, u32::MAX)]
        s1.row_sort_at(v, u32::MAX) == s0.row_sort_at(v, u32::MAX) by {
        s0.lemma_row_sorts_follow_row_kinds(s1, v, u32::MAX);
    }
}

/// A field step followed by a walk of the rest.
proof fn lemma_pushed_trans(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    ks: Sort,
    x: u32,
    f: Typ,
    fs: Seq<Typ>,
)
    requires
        s1.subst == s0.subst,
        s2.subst == s1.subst,
        s1.row_subst == s0.row_subst,
        s2.row_subst == s1.row_subst,
        pushed(s0, s1, ks, x, seq![f]),
        pushed(s1, s2, ks, x, fs),
    ensures
        pushed(s0, s2, ks, x, seq![f].add(fs)),
{
    lemma_same_tables(s0, s1);
    lemma_same_tables(s1, s2);
    lemma_res_same(s1, s2, f);
    lemma_res_same(s0, s1, f);
    let all = seq![f].add(fs);
    assert forall|v: u32|
        #![trigger s2.sort_at(v, u32::MAX)]
        v != x implies finer(s2.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)) by {
        lemma_finer_trans(
            s2.sort_at(v, u32::MAX),
            s1.sort_at(v, u32::MAX),
            s0.sort_at(v, u32::MAX),
        );
    }
    assert forall|v: u32|
        #![trigger s2.sort_at(v, u32::MAX)]
        v != x implies (s2.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX) || (s2.sort_at(
        v,
        u32::MAX,
    ) == ks && exists|j: int|
        0 <= j < all.len() && res(s2, #[trigger] all[j]) == Some(Typ::Var(v)))) by {
        if s2.sort_at(v, u32::MAX) != s1.sort_at(v, u32::MAX) {
            let j = choose|j: int|
                0 <= j < fs.len() && res(s2, #[trigger] fs[j]) == Some(Typ::Var(v));
            assert(all[j + 1] == fs[j]);
        } else if s1.sort_at(v, u32::MAX) != s0.sort_at(v, u32::MAX) {
            assert(res(s1, f) == Some(Typ::Var(v)));
            assert(all[0] == f);
            assert(res(s2, all[0]) == Some(Typ::Var(v)));
        }
    }
    assert forall|j: int| 0 <= j < all.len() implies field_ok(s2, ks, #[trigger] all[j]) && res(
        s2,
        all[j],
    ) != Some(Typ::Var(x)) by {
        if j == 0 {
            assert(all[0] == f);
            assert(field_ok(s1, ks, f));
            if let Some(Typ::Var(w)) = res(s2, f) {
                lemma_finer_trans(s2.sort_at(w, u32::MAX), s1.sort_at(w, u32::MAX), ks);
            }
        } else {
            assert(all[j] == fs[j - 1]);
        }
    }
}

proof fn lemma_entries_rssat(s: &Store, k: Sort, r: Rw, fs: Seq<Typ>, e: Rw)
    requires
        k != Sort::Any,
        tail_end(e),
        end_ok(s, k, e),
        entries(s, r, fs, e),
        forall|j: int| 0 <= j < fs.len() ==> field_ok(s, k, #[trigger] fs[j]),
    ensures
        rssat_n(s, k, r, fs.len()),
    decreases fs.len(),
{
    if let Some(Rw::Ext(_, f, _, rest)) = rres(s, r) {
        if fs.len() > 0 {
            assert(field_ok(s, k, fs[0]));
            assert forall|j: int| 0 <= j < fs.drop_first().len() implies field_ok(
                s,
                k,
                #[trigger] fs.drop_first()[j],
            ) by {
                assert(fs.drop_first()[j] == fs[j + 1]);
            }
            lemma_entries_rssat(s, k, *rest, fs.drop_first(), e);
            assert(ssat_n(s, k, *f, (fs.len() - 1) as nat));
        }
    }
}

/// A record whose fields are the entries `fs` satisfies `ks` when each field does.
/// A record, or a variant when `variant` is set.
pub open spec fn row_typ(variant: bool, r: Rw) -> Typ {
    if variant {
        Typ::Variant(r)
    } else {
        Typ::Record(r)
    }
}

proof fn lemma_ssat_record(s: &Store, ks: Sort, variant: bool, r: Rw, fs: Seq<Typ>, e: Rw)
    requires
        ks != Sort::Literal,
        variant ==> ks == Sort::Any || ks == Sort::Eq,
        tail_end(e),
        end_ok(s, ks, e),
        entries(s, r, fs, e),
        forall|j: int| 0 <= j < fs.len() ==> field_ok(s, ks, #[trigger] fs[j]),
    ensures
        ssat(s, ks, row_typ(variant, r)),
{
    reveal(ssat);
    let t = row_typ(variant, r);
    if ks == Sort::Any {
        assert(ssat_n(s, ks, t, 0nat));
    } else {
        lemma_res_of_stuck(s, t);
        lemma_entries_rssat(s, ks, r, fs, e);
        assert(ssat_n(s, ks, t, fs.len() + 1));
    }
}

proof fn lemma_rsat_find(sg: Subst, k: Sort, rb: Rw, l: Seq<char>, bv: Seq<u32>)
    requires
        rsat_b(sg, k, rb, bv),
        rfind_t(rb, l) is Some,
    ensures
        sat_b(sg, k, rfind_t(rb, l)->Some_0.0, bv),
        rsat_b(sg, k, rfind_t(rb, l)->Some_0.2, bv),
    decreases rb,
{
    match rb {
        Rw::Ext(l2, t, m, rest) => if l2 != l {
            lemma_rsat_find(sg, k, *rest, l, bv);
        },
        Rw::Maybe(l2, p, t, m, rest) => if l2 != l {
            lemma_rsat_find(sg, k, *rest, l, bv);
        },
        _ => {},
    }
}

/// The fields of a row that is, up to `req`, a row whose entries satisfy `ks`, satisfy it up to
/// `req` too.
proof fn lemma_entries_sat(
    sg: Subst,
    s0: &Store,
    ks: Sort,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
    rb: Rw,
)
    requires
        respects(sg, s0),
        entries(s0, rw, fs, e),
        kr_all(apply_rw(sg, rw), rb),
        rsat_b(sg, ks, rb, Seq::empty()),
    ensures
        forall|j: int|
            0 <= j < fs.len() ==> exists|t: Typ|
                kall(apply(sg, #[trigger] fs[j]), t) && sat_b(sg, ks, t, Seq::empty()),
        e is Var ==> exists|r: Rw|
            kr_all(apply_rw(sg, e), r) && rsat_b(sg, ks, r, Seq::empty()),
    decreases fs.len(),
{
    if fs.len() == 0 {
        lemma_apply_rres(sg, s0, rw, e);
        lemma_kr_all_sym(apply_rw(sg, rw), apply_rw(sg, e));
        lemma_kr_all_trans(apply_rw(sg, e), apply_rw(sg, rw), rb);
    } else {
        if let Some(Rw::Ext(l, f, m, rest)) = rres(s0, rw) {
            let h = Rw::Ext(l, f, m, rest);
            lemma_apply_rres(sg, s0, rw, h);
            lemma_kr_all_sym(apply_rw(sg, rw), apply_rw(sg, h));
            lemma_kr_all_trans(apply_rw(sg, h), apply_rw(sg, rw), rb);
            lemma_kr_all_find(l, apply(sg, *f), apply(sg, *m), apply_rw(sg, *rest), rb);
            lemma_rsat_find(sg, ks, rb, l, Seq::empty());
            let fr = rfind_t(rb, l)->Some_0.2;
            lemma_entries_sat(sg, s0, ks, *rest, fs.drop_first(), e, fr);
            assert forall|j: int|
                0 <= j < fs.len() implies exists|t: Typ|
                kall(apply(sg, #[trigger] fs[j]), t) && sat_b(sg, ks, t, Seq::empty()) by {
                if j == 0 {
                    assert(kall(apply(sg, fs[0]), rfind_t(rb, l)->Some_0.0));
                } else {
                    assert(fs.drop_first()[j - 1] == fs[j]);
                }
            }
        }
    }
}

/// A substitution that satisfies the old sorts, and gives the record's row an image `rb` that
/// satisfies `ks`, satisfies the sorts after the walk of the fields of the record: a variable
/// whose sort became `ks` stands for one of the fields (or ends the row), and those satisfy it.
proof fn lemma_sorted_pushed_core(
    sg: Subst,
    s0: &Store,
    s: &Store,
    x: u32,
    ks: Sort,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
    rb: Rw,
)
    requires
        respects(sg, s0),
        tail_end(e),
        s.subst == s0.subst,
        s.row_subst == s0.row_subst,
        entries(s0, rw, fs, e),
        pushed(s0, s, ks, x, fs),
        row_pushed(s0, s, ks, e),
        ks != Sort::Any ==> kr_all(apply_rw(sg, rw), rb) && rsat_b(sg, ks, rb, Seq::empty()),
    ensures
        forall|v: u32|
            #![trigger s.sort_at(v, u32::MAX)]
            v != x ==> exists|t: Typ|
                kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()),
        forall|v: u32|
            #![trigger s.row_sort_at(v, u32::MAX)]
            exists|r: Rw|
                kr_all((sg.row)(v), r) && rsat_b(sg, s.row_sort_at(v, u32::MAX), r, Seq::empty()),
{
    lemma_same_tables(s0, s);
    if ks != Sort::Any {
        lemma_entries_sat(sg, s0, ks, rw, fs, e, rb);
    }
    assert forall|v: u32|
        #![trigger s.sort_at(v, u32::MAX)]
        v != x implies exists|t: Typ|
        kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()) by {
        let t0 = choose|t: Typ|
            kall((sg.ty)(v), t) && sat_b(sg, s0.sort_at(v, u32::MAX), t, Seq::empty());
        if s.sort_at(v, u32::MAX) != s0.sort_at(v, u32::MAX) {
            if ks == Sort::Any {
                lemma_kall_refl((sg.ty)(v));
                lemma_sat_any(sg, (sg.ty)(v), Seq::empty());
            } else {
                let j = choose|j: int|
                    0 <= j < fs.len() && res(s, #[trigger] fs[j]) == Some(Typ::Var(v));
                lemma_res_same(s0, s, fs[j]);
                lemma_apply_res(sg, s0, fs[j], Typ::Var(v));
                let t = choose|t: Typ| kall(apply(sg, fs[j]), t) && sat_b(sg, ks, t, Seq::empty());
                lemma_kall_sym(apply(sg, fs[j]), (sg.ty)(v));
                lemma_kall_trans((sg.ty)(v), apply(sg, fs[j]), t);
            }
        }
    }
    assert forall|v: u32|
        #![trigger s.row_sort_at(v, u32::MAX)]
        exists|r: Rw|
            kr_all((sg.row)(v), r) && rsat_b(sg, s.row_sort_at(v, u32::MAX), r, Seq::empty()) by {
        let r0 = choose|r: Rw|
            kr_all((sg.row)(v), r) && rsat_b(sg, s0.row_sort_at(v, u32::MAX), r, Seq::empty());
        if s.row_sort_at(v, u32::MAX) == s0.row_sort_at(v, u32::MAX) {
            assert(kr_all((sg.row)(v), r0) && rsat_b(
                sg,
                s.row_sort_at(v, u32::MAX),
                r0,
                Seq::empty(),
            ));
        } else if let Rw::Var(rv) = e {
            if v == rv {
                if ks == Sort::Any {
                    lemma_kr_all_refl((sg.row)(v));
                    lemma_rsat_any(sg, (sg.row)(v), Seq::empty());
                }
            }
        }
    }
}

/// `lemma_sorted_pushed_core` for the variable `x` the record or variant is bound to: `x`'s image
/// satisfies its sort and is, up to `req`, the record or variant.
#[allow(clippy::too_many_arguments)]
proof fn lemma_sorted_pushed(
    sg: Subst,
    s0: &Store,
    s: &Store,
    x: u32,
    variant: bool,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
)
    requires
        respects(sg, s0),
        tail_end(e),
        s.subst == s0.subst,
        s.row_subst == s0.row_subst,
        entries(s0, rw, fs, e),
        pushed(s0, s, s0.sort_at(x, u32::MAX), x, fs),
        row_pushed(s0, s, s0.sort_at(x, u32::MAX), e),
        kall((sg.ty)(x), row_typ(variant, apply_rw(sg, rw))),
    ensures
        forall|v: u32|
            #![trigger s.sort_at(v, u32::MAX)]
            v != x ==> exists|t: Typ|
                kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()),
        forall|v: u32|
            #![trigger s.row_sort_at(v, u32::MAX)]
            exists|r: Rw|
                kr_all((sg.row)(v), r) && rsat_b(sg, s.row_sort_at(v, u32::MAX), r, Seq::empty()),
{
    let ks = s0.sort_at(x, u32::MAX);
    if ks == Sort::Any {
        lemma_sorted_pushed_core(sg, s0, s, x, ks, rw, fs, e, rw);
    } else {
        let tx = choose|t: Typ| kall((sg.ty)(x), t) && sat_b(sg, ks, t, Seq::empty());
        let tr = row_typ(variant, apply_rw(sg, rw));
        lemma_kall_sym((sg.ty)(x), tr);
        lemma_kall_trans(tr, (sg.ty)(x), tx);
        if variant && !(tx is Variant) || !variant && !(tx is Record) {
            lemma_kall_clash(tr, tx);
        }
        match tx {
            Typ::Record(rb) | Typ::Variant(rb) => {
                lemma_kall_rows(apply_rw(sg, rw), rb);
                lemma_sorted_pushed_core(sg, s0, s, x, ks, rw, fs, e, rb);
            },
            _ => {},
        }
    }
}

proof fn lemma_fields_after(sp: &Store, s: &Store, ks: Sort, x: u32, fs: Seq<Typ>)
    requires
        extends(sp, s),
        forall|v: u32| v != x ==> #[trigger] bound(s, v) == bound(sp, v),
        forall|v: u32| v != x ==> #[trigger] s.sort_at(v, u32::MAX) == sp.sort_at(v, u32::MAX),
        forall|j: int|
            0 <= j < fs.len() ==> field_ok(sp, ks, #[trigger] fs[j]) && res(sp, fs[j]) != Some(
                Typ::Var(x),
            ),
    ensures
        forall|j: int| 0 <= j < fs.len() ==> field_ok(s, ks, #[trigger] fs[j]),
{
    assert forall|j: int| 0 <= j < fs.len() implies field_ok(s, ks, #[trigger] fs[j]) by {
        let h = res(sp, fs[j])->Some_0;
        lemma_res_ext(sp, s, fs[j], h);
        lemma_res_stuck(sp, fs[j], h);
        lemma_res_of_stuck(s, h);
    }
}

/// Binding `x` to a record, after the walk of its fields, leaves a `good` store.
proof fn lemma_good_of_rec(s0: &Store, s: &Store, x: u32, tt: Typ)
    requires
        extends(s0, s),
        lacks_grow(s0, s),
        s.limit() == s0.limit(),
        rsorts_ok(s0, s),
        bound(s0, x) is None,
        forall|v: u32| v != x ==> #[trigger] bound(s, v) == bound(s0, v),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s0, v),
        bound(s, x) == Some(tt),
        forall|v: u32|
            v != x ==> finer(#[trigger] s.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)),
        ssat(s, s0.sort_at(x, u32::MAX), tt),
    ensures
        good(s0, s),
{
    assert forall|v: u32| #![trigger bound(s, v)]
        bound(s, v) is None implies finer(s.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)) by {
        assert(v != x);
    }
    assert forall|v: u32| #![trigger bound(s, v)]
        bound(s0, v) is None && bound(s, v) is Some implies ssat(
        s,
        s0.sort_at(v, u32::MAX),
        bound(s, v)->Some_0,
    ) by {
        if v != x {
            assert(bound(s, v) == bound(s0, v));
        }
    }
    assert forall|v: u32| #![trigger rbound(s, v)]
        rbound(s0, v) is None && rbound(s, v) is Some implies rssat(
        s,
        s0.row_sort_at(v, u32::MAX),
        rbound(s, v)->Some_0,
    ) by {
        assert(rbound(s, v) == rbound(s0, v));
    }
}

/// The kinds step of binding the kinded variable `x` to a field of a record, as
/// `Unifier::constrain` does it: a variable takes on the kinds (and is not `x`, and not a receiver
/// variable), a constructor with no parts must accept them, and anything else gives up.
fn push_field(s: &mut Store, k: Kinds, x: TypeVar, f: &Ty) -> (go: bool)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*f), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).subst == old(s).subst,
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        final(s).row_kinds == old(s).row_kinds,
        final(s).sort_at(x, u32::MAX) == old(s).sort_at(x, u32::MAX),
        go ==> pushed(&*old(s), &*final(s), k.sort(), x, seq![typ_of(*f)]),
        final(s).self_defs == old(s).self_defs,
        frag_store(&*old(s)) && k.fragment() && go ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    let h = head(s, f);
    let hr: &Ty = match &h {
        Head::Shared(rc) => rc,
        Head::Itself => f,
        Head::Lost => {
            return false;
        },
    };
    proof {
        assert(res(&s0, typ_of(*f)) == Some(typ_of(*hr)));
        assert(typ_below(typ_of(*hr), s0.limit()));
    }
    match hr {
        Ty::Var(w) => {
            if *w == x || s.is_receiver(w) {
                return false;
            }
            let ko = s.kinds_of(w);
            let merged = k.merge(ko);
            proof {
                assert(typ_of(*hr) == Typ::Var(*w));
            }
            match merged {
                Some(m) => {
                    s.set_kinds(*w, m);
                    proof {
                        if frag_store(&s0) && k.fragment() {
                            lemma_frag_kinds(&s0, s);
                        }
                    }
                    proof {
                        lemma_same_tables(&s0, s);
                        lemma_res_same(&s0, s, typ_of(*f));
                        let sq = seq![typ_of(*f)];
                        assert(sq[0] == typ_of(*f));
                        assert(typ_of(*hr) == Typ::Var(*w));
                        assert forall|v: u32|
                            #![trigger s.sort_at(v, u32::MAX)]
                            v != x implies (s.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX)
                            || (s.sort_at(v, u32::MAX) == k.sort() && exists|j: int|
                            0 <= j < sq.len() && res(s, #[trigger] sq[j]) == Some(
                                Typ::Var(v),
                            ))) by {
                            if v == *w && s.sort_at(v, u32::MAX) != s0.sort_at(v, u32::MAX) {
                                assert(res(s, sq[0]) == Some(Typ::Var(v)));
                            }
                        }
                    }
                    true
                },
                None => false,
            }
        },
        _ => {
            if allows_head(k, hr) != Some(true) {
                return false;
            }
            proof {
                let sq = seq![typ_of(*f)];
                assert(sq[0] == typ_of(*f));
                assert(field_ok(&s0, k.sort(), typ_of(*f)));
            }
            true
        },
    }
}

/// Whether `push_field` would take the kinds `k` on the field `f`, which it decides without
/// writing, or with `float` set, whether `float_fields` would bind it to `Float` first. Only the
/// answer matters: the proof is in `push_field`.
fn check_field(s: &Store, k: Kinds, x: TypeVar, f: &Ty, float: bool) -> (go: bool)
    requires
        s.wf(),
        s.now(),
        typ_below(typ_of(*f), s.limit()),
{
    let h = head(s, f);
    let hr: &Ty = match &h {
        Head::Shared(rc) => rc,
        Head::Itself => f,
        Head::Lost => {
            return false;
        },
    };
    match hr {
        Ty::Var(w) => *w != x && !s.is_receiver(w) && (k.merge(s.kinds_of(w)).is_some() || float
            && k.meet_at_float(s.kinds_of(w))),
        _ => allows_head(k, hr) == Some(true),
    }
}

/// A row that reads as an extension, and is the same as a row `rb` whose entries satisfy `ks`
/// (up to `req`), has a field that satisfies it up to `req`, and the rest of it is the same as a
/// row that satisfies it too.
proof fn lemma_row_cons_sat(
    sg: Subst,
    s0: &Store,
    ks: Sort,
    rw: Rw,
    l: Seq<char>,
    f: Typ,
    m: Typ,
    rest: Rw,
    rb: Rw,
)
    requires
        respects(sg, s0),
        rres(s0, rw) == Some(Rw::Ext(l, Box::new(f), Box::new(m), Box::new(rest))),
        kr_all(apply_rw(sg, rw), rb),
        rsat_b(sg, ks, rb, Seq::empty()),
    ensures
        exists|t: Typ| kall(apply(sg, f), t) && sat_b(sg, ks, t, Seq::empty()),
        exists|fr: Rw| kr_all(apply_rw(sg, rest), fr) && rsat_b(sg, ks, fr, Seq::empty()),
{
    let h = Rw::Ext(l, Box::new(f), Box::new(m), Box::new(rest));
    lemma_apply_rres(sg, s0, rw, h);
    lemma_kr_all_sym(apply_rw(sg, rw), apply_rw(sg, h));
    lemma_kr_all_trans(apply_rw(sg, h), apply_rw(sg, rw), rb);
    lemma_kr_all_find(l, apply(sg, f), apply(sg, m), apply_rw(sg, rest), rb);
    lemma_rsat_find(sg, ks, rb, l, Seq::empty());
    let found = rfind_t(rb, l)->Some_0;
    assert(kall(apply(sg, f), found.0) && sat_b(sg, ks, found.0, Seq::empty()));
    assert(kr_all(apply_rw(sg, rest), found.2) && rsat_b(sg, ks, found.2, Seq::empty()));
}

/// A variable of sort `ks` that meets a record or variant whose row no row that satisfies `ks` is
/// the same as, up to `req`, cannot be made the same as it.
proof fn lemma_row_blocks_false(
    sg: Subst,
    s0: &Store,
    ta: Typ,
    tb: Typ,
    x: u32,
    variant: bool,
    row: Rw,
)
    requires
        respects(sg, s0),
        unifies(sg, ta, tb),
        res(s0, ta) == Some(Typ::Var(x)) && res(s0, tb) == Some(row_typ(variant, row)) || res(
            s0,
            tb,
        ) == Some(Typ::Var(x)) && res(s0, ta) == Some(row_typ(variant, row)),
        forall|sg2: Subst, rb: Rw|
            #![trigger kr_all(apply_rw(sg2, row), rb)]
            respects(sg2, s0) && kr_all(apply_rw(sg2, row), rb) && rsat_b(
                sg2,
                s0.sort_at(x, u32::MAX),
                rb,
                Seq::empty(),
            ) ==> false,
    ensures
        false,
{
    let var_first = res(s0, ta) == Some(Typ::Var(x));
    let (tx, tt) = if var_first {
        (ta, tb)
    } else {
        (tb, ta)
    };
    let tr = row_typ(variant, row);
    lemma_unify_var(sg, s0, ta, tb, tx, tt, x, tr, var_first);
    let k = s0.sort_at(x, u32::MAX);
    let tx0 = choose|u: Typ| kall((sg.ty)(x), u) && sat_b(sg, k, u, Seq::empty());
    lemma_kall_sym((sg.ty)(x), tx0);
    lemma_kall_trans(tx0, (sg.ty)(x), apply(sg, tr));
    let arow = apply_rw(sg, row);
    assert(apply(sg, tr) == row_typ(variant, arow));
    if variant && !(tx0 is Variant) || !variant && !(tx0 is Record) {
        lemma_kall_clash(tx0, row_typ(variant, arow));
    }
    match tx0 {
        Typ::Record(rb) | Typ::Variant(rb) => {
            lemma_kall_rows(rb, arow);
            lemma_kr_all_sym(rb, arow);
            if k == Sort::Any {
                lemma_rsat_any(sg, rb, Seq::empty());
            }
            assert(kr_all(arow, rb) && rsat_b(sg, k, rb, Seq::empty()));
        },
        _ => {},
    }
}

/// Whether a field of the record's row is a constructor the kinds `k` rule out, which `check_row`
/// refuses. Then no row that satisfies the sort of `k` is the same as the record's row.
fn row_blocks(s: &Store, k: Kinds, row: &Row, spine: u32) -> (r: bool)
    requires
        s.wf(),
        s.now(),
        rw_below(rw_of(*row), s.limit()),
    ensures
        r ==> forall|sg: Subst, rb: Rw|
            #![trigger kr_all(apply_rw(sg, rw_of(*row)), rb)]
            respects(sg, s) && kr_all(apply_rw(sg, rw_of(*row)), rb) && rsat_b(
                sg,
                k.sort(),
                rb,
                Seq::empty(),
            ) ==> false,
    decreases spine,
{
    if spine == 0 {
        return false;
    }
    let hd = row_head(s, row);
    let r: &Row = match &hd {
        RHead::Shared(rc) => rc,
        RHead::Itself => row,
        RHead::Lost => {
            return false;
        },
    };
    match r {
        Row::Extend { label: _label, field, method: _method, rest, .. } => {
            let f: &Ty = field;
            let next: &Row = rest;
            proof {
                assert(rw_of(*r) == Rw::Ext(
                    _label@,
                    Box::new(typ_of(**field)),
                    Box::new(typ_of(**_method)),
                    Box::new(rw_of(*next)),
                ));
                assert(typ_below(typ_of(*f), s.limit())) by {
                    reveal_with_fuel(rw_below, 2);
                }
            }
            let h = head(s, f);
            let hr: &Ty = match &h {
                Head::Shared(rc) => rc,
                Head::Itself => f,
                Head::Lost => {
                    return false;
                },
            };
            proof {
                assert(res(s, typ_of(*f)) == Some(typ_of(*hr)));
            }
            let here = match hr {
                Ty::Func(..) => k.refutes_func(),
                Ty::Foreign(_) | Ty::Variant(_) => k.refutes_eq_types(),
                _ => match leaf_of(hr) {
                    Some(l) => {
                        let b = k.refutes_leaf(l);
                        proof {
                            match l {
                                Leaf::Int => {},
                                Leaf::Float => {},
                                Leaf::Str => {},
                                Leaf::Bool => {},
                                Leaf::Unit => {},
                            }
                        }
                        b
                    },
                    None => false,
                },
            };
            if here {
                proof {
                    assert(sort_blocks(k.sort(), typ_of(*hr)));
                    assert forall|sg: Subst, rb: Rw|
                        respects(sg, s) && #[trigger] kr_all(
                            apply_rw(sg, rw_of(*row)),
                            rb,
                        ) && rsat_b(sg, k.sort(), rb, Seq::empty()) implies false by {
                        lemma_row_cons_sat(
                            sg,
                            s,
                            k.sort(),
                            rw_of(*row),
                            _label@,
                            typ_of(*f),
                            typ_of(**_method),
                            rw_of(*next),
                            rb,
                        );
                        let t = choose|t: Typ|
                            kall(apply(sg, typ_of(*f)), t) && sat_b(
                                sg,
                                k.sort(),
                                t,
                                Seq::empty(),
                            );
                        lemma_apply_res(sg, s, typ_of(*f), typ_of(*hr));
                        lemma_kall_sym(apply(sg, typ_of(*f)), t);
                        lemma_kall_trans(t, apply(sg, typ_of(*f)), apply(sg, typ_of(*hr)));
                        lemma_sort_clash(sg, k.sort(), t, typ_of(*hr));
                    }
                }
                return true;
            }
            let found = row_blocks(s, k, next, spine - 1);
            proof {
                if found {
                    assert forall|sg: Subst, rb: Rw|
                        respects(sg, s) && #[trigger] kr_all(
                            apply_rw(sg, rw_of(*row)),
                            rb,
                        ) && rsat_b(sg, k.sort(), rb, Seq::empty()) implies false by {
                        lemma_row_cons_sat(
                            sg,
                            s,
                            k.sort(),
                            rw_of(*row),
                            _label@,
                            typ_of(*f),
                            typ_of(**_method),
                            rw_of(*next),
                            rb,
                        );
                        let fr = choose|fr: Rw|
                            kr_all(apply_rw(sg, rw_of(*next)), fr) && rsat_b(
                                sg,
                                k.sort(),
                                fr,
                                Seq::empty(),
                            );
                        assert(kr_all(apply_rw(sg, rw_of(*next)), fr));
                    }
                }
            }
            found
        },
        _ => false,
    }
}

/// Whether `push_row` would take the kinds `k` on every field of the record and on the row
/// variable it ends in, which it decides without writing, so that a record that takes some
/// fields and not others writes none.
fn check_row(s: &Store, k: Kinds, x: TypeVar, row: &Row, spine: u32, float: bool) -> (go: bool)
    requires
        s.wf(),
        s.now(),
        rw_below(rw_of(*row), s.limit()),
    decreases spine,
{
    if spine == 0 {
        return false;
    }
    let hd = row_head(s, row);
    let r: &Row = match &hd {
        RHead::Shared(rc) => rc,
        RHead::Itself => row,
        RHead::Lost => {
            return false;
        },
    };
    match r {
        Row::Empty => true,
        Row::Extend { label: _label, field, method: _method, rest, .. } => {
            let f: &Ty = field;
            let next: &Row = rest;
            proof {
                assert(rw_of(*r) == Rw::Ext(
                    _label@,
                    Box::new(typ_of(**field)),
                    Box::new(typ_of(**_method)),
                    Box::new(rw_of(*next)),
                ));
            }
            check_field(s, k, x, f, float) && check_row(s, k, x, next, spine - 1, float)
        },
        Row::Var(rv) => k.merge(s.row_kinds_of(rv)).is_some(),
        _ => false,
    }
}

/// The kinds step for the entries of a record: each field takes on the kinds `k`, and so does the
/// row variable the row ends in. An entry of uncertain presence, or a field that is not a variable
/// or a constructor with no parts, gives up, after the fields before it took theirs (`check_row`
/// rules that out beforehand).
fn push_row(s: &mut Store, k: Kinds, x: TypeVar, row: &Row, spine: u32) -> (go: bool)
    requires
        old(s).wf(),
        old(s).now(),
        rw_below(rw_of(*row), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).subst == old(s).subst,
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        final(s).sort_at(x, u32::MAX) == old(s).sort_at(x, u32::MAX),
        go ==> exists|fs: Seq<Typ>, e: Rw|
            tail_end(e) && entries(&*final(s), rw_of(*row), fs, e) && pushed(
                &*old(s),
                &*final(s),
                k.sort(),
                x,
                fs,
            ) && row_pushed(&*old(s), &*final(s), k.sort(), e),
        final(s).self_defs == old(s).self_defs,
        frag_store(&*old(s)) && k.fits() && go ==> frag_store(&*final(s)),
    decreases spine,
{
    if spine == 0 {
        return false;
    }
    let ghost s0 = *s;
    let hd = row_head(s, row);
    let r: &Row = match &hd {
        RHead::Shared(rc) => rc,
        RHead::Itself => row,
        RHead::Lost => {
            return false;
        },
    };
    proof {
        assert(rres(&s0, rw_of(*row)) == Some(rw_of(*r)));
        assert(rw_below(rw_of(*r), s0.limit()));
    }
    match r {
        Row::Empty => {
            proof {
                let fs: Seq<Typ> = Seq::empty();
                assert(entries(&s0, rw_of(*row), fs, Rw::Empty));
                assert(pushed(&s0, &s0, k.sort(), x, fs));
                assert(row_pushed(&s0, &s0, k.sort(), Rw::Empty));
            }
            true
        },
        Row::Var(rv) => {
            let ko = s.row_kinds_of(rv);
            match k.merge(ko) {
                Some(m) => {
                    s.set_row_kinds(*rv, m);
                    proof {
                        if frag_store(&s0) && k.fits() {
                            lemma_frag_row_kinds(&s0, s);
                        }
                    }
                    proof {
                        let fs: Seq<Typ> = Seq::empty();
                        lemma_same_tables(&s0, s);
                        lemma_rres_same(&s0, s, rw_of(*row));
                        s0.lemma_sorts_follow_kinds(s, x, u32::MAX);
                        assert forall|v: u32|
                            #![trigger s.sort_at(v, u32::MAX)]
                            s.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX) by {
                            s0.lemma_sorts_follow_kinds(s, v, u32::MAX);
                        }
                        assert(entries(&*s, rw_of(*row), fs, Rw::Var(*rv)));
                        assert(pushed(&s0, &*s, k.sort(), x, fs));
                        assert(row_pushed(&s0, &*s, k.sort(), Rw::Var(*rv)));
                    }
                    true
                },
                None => false,
            }
        },
        Row::Extend { label: _label, field, method: _method, rest, .. } => {
            let f: &Ty = field;
            let next: &Row = rest;
            proof {
                assert(rw_of(*r) == Rw::Ext(
                    _label@,
                    Box::new(typ_of(**field)),
                    Box::new(typ_of(**_method)),
                    Box::new(rw_of(*next)),
                ));
            }
            proof {
                if k.fits() {
                    k.lemma_fits_fragment();
                }
            }
            if !push_field(s, k, x, f) {
                return false;
            }
            let ghost s1 = *s;
            if !push_row(s, k, x, next, spine - 1) {
                return false;
            }
            proof {
                let (fs, e) = choose|fs: Seq<Typ>, e: Rw|
                    tail_end(e) && entries(&*s, rw_of(*next), fs, e) && pushed(
                        &s1,
                        &*s,
                        k.sort(),
                        x,
                        fs,
                    ) && row_pushed(&s1, &*s, k.sort(), e);
                lemma_pushed_trans(&s0, &s1, &*s, k.sort(), x, typ_of(*f), fs);
                let all = seq![typ_of(*f)].add(fs);
                lemma_same_tables(&s0, &*s);
                lemma_rres_same(&s0, &*s, rw_of(*row));
                assert(all[0] == typ_of(*f));
                assert(all.drop_first() =~= fs);
                assert(entries(&*s, rw_of(*row), all, e));
                lemma_row_pushed_rebase(&s0, &s1, &*s, k.sort(), e);
            }
            true
        },
        _ => false,
    }
}

proof fn lemma_entries_end_unbound(s: &Store, r: Rw, fs: Seq<Typ>, e: Rw)
    requires
        entries(s, r, fs, e),
        e is Var,
    ensures
        rbound(s, e->Var_0) is None,
    decreases fs.len(),
{
    if fs.len() == 0 {
        lemma_rres_stuck(s, r, e);
    } else if let Some(Rw::Ext(_, _, _, rest)) = rres(s, r) {
        lemma_entries_end_unbound(s, *rest, fs.drop_first(), e);
    }
}

/// A bind of the row variable `x` whose kinds the walk of the row then satisfied is `good`.
proof fn lemma_good_rowbind(s0: &Store, sp: &Store, sf: &Store, x: u32, rw: Rw)
    requires
        extends(s0, sp),
        lacks_grow(s0, sp),
        sp.limit() >= s0.limit(),
        sp.kinds == s0.kinds,
        sp.row_kinds == s0.row_kinds,
        forall|v: u32| #[trigger] bound(sp, v) == bound(s0, v),
        forall|v: u32| v != x ==> #[trigger] rbound(sp, v) == rbound(s0, v),
        rbound(s0, x) is None,
        rbound(sp, x) == Some(rw),
        rows_pushed(sp, sf, x, rw),
    ensures
        good(s0, sf),
{
    assert(good(sp, sf));
    assert forall|v: u32| #![trigger bound(sf, v)]
        bound(sf, v) is None implies finer(sf.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)) by {
        s0.lemma_sorts_follow_kinds(sp, v, u32::MAX);
    }
    assert forall|v: u32| #![trigger rbound(sf, v)]
        rbound(sf, v) is None implies finer(sf.row_sort_at(v, u32::MAX), s0.row_sort_at(v, u32::MAX))
        by {
        s0.lemma_row_sorts_follow_row_kinds(sp, v, u32::MAX);
        lemma_finer_trans(
            sf.row_sort_at(v, u32::MAX),
            sp.row_sort_at(v, u32::MAX),
            s0.row_sort_at(v, u32::MAX),
        );
    }
    assert forall|v: u32| #![trigger bound(sf, v)]
        bound(s0, v) is None && bound(sf, v) is Some implies ssat(
        sf,
        s0.sort_at(v, u32::MAX),
        bound(sf, v)->Some_0,
    ) by {
        assert(bound(sp, v) is None);
        s0.lemma_sorts_follow_kinds(sp, v, u32::MAX);
    }
    assert forall|v: u32| #![trigger rbound(sf, v)]
        rbound(s0, v) is None && rbound(sf, v) is Some implies rssat(
        sf,
        s0.row_sort_at(v, u32::MAX),
        rbound(sf, v)->Some_0,
    ) by {
        s0.lemma_row_sorts_follow_row_kinds(sp, v, u32::MAX);
        if v == x {
            assert(rbound(sf, x) == Some(rw));
        } else {
            assert(rbound(sp, v) is None);
        }
    }
}

/// What the kinds step on the row a row variable `x` is bound to leaves: the tables are the
/// same, sorts only got finer, the row satisfies the sort `x` had, and a substitution that
/// respects the store before respects it after.
pub open spec fn rows_pushed(s0: &Store, s: &Store, x: u32, rw: Rw) -> bool {
    &&& s.subst == s0.subst
    &&& s.row_subst == s0.row_subst
    &&& s.lacks == s0.lacks
    &&& good(s0, s)
    &&& rssat(s, s0.row_sort_at(x, u32::MAX), rw)
    &&& forall|sg: Subst| #![trigger respects(sg, s0)] respects(sg, s0) ==> respects(sg, s)
}

/// The kinds of the row variable `x`, already bound to `other`, go into the fields of `other` and
/// into the row variable it ends in, and `x` loses them: what `Unifier::unify_row` does after the
/// bind. A row the walk gives up on leaves the store changed, and `check_row` rules it out.
#[verifier::rlimit(100)]
fn push_bound_row(s: &mut Store, k: Kinds, x: TypeVar, other: &Row) -> (go: bool)
    requires
        old(s).wf(),
        old(s).now(),
        rw_below(rw_of(*other), old(s).limit()),
        rbound(&*old(s), x) == Some(rw_of(*other)),
        old(s).row_sort_at(x, u32::MAX) == k.sort(),
        x < old(s).limit(),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).subst == old(s).subst,
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        go ==> rows_pushed(&*old(s), &*final(s), x, rw_of(*other)),
        go && fin(&*old(s)) ==> fin(&*final(s)),
        frag_store(&*old(s)) && k.fits() && go ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    if !push_row(s, k, u32::MAX, other, OCCURS_DEPTH) {
        return false;
    }
    let ghost s_p = *s;
    let _t = s.take_row_kinds(&x);
    proof {
        if frag_store(&s0) && k.fits() {
            lemma_frag_row_kinds(&s_p, s);
        }
    }
    proof {
        let ks = s0.row_sort_at(x, u32::MAX);
        let rw = rw_of(*other);
        let (fs, e) = choose|fs: Seq<Typ>, e: Rw|
            tail_end(e) && entries(&s_p, rw, fs, e) && pushed(&s0, &s_p, ks, u32::MAX, fs)
                && row_pushed(&s0, &s_p, ks, e);
        lemma_same_tables(&s0, &s_p);
        lemma_same_tables(&s_p, &*s);
        lemma_entries_same(&s_p, &*s, rw, fs, e);
        lemma_entries_same(&s_p, &s0, rw, fs, e);
        assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
            v != x implies s.row_sort_at(v, u32::MAX) == s_p.row_sort_at(v, u32::MAX) by {}
        assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
            s.sort_at(v, u32::MAX) == s_p.sort_at(v, u32::MAX) by {
            s_p.lemma_sorts_follow_kinds(&*s, v, u32::MAX);
        }
        if e is Var {
            lemma_entries_end_unbound(&s_p, rw, fs, e);
            assert(e->Var_0 != x);
        }
        assert(row_pushed(&s0, &s_p, ks, e));
        assert(s_p.row_sort_at(x, u32::MAX) == ks);
        assert forall|v: u32| #![trigger rbound(&*s, v)]
            rbound(&*s, v) is None implies finer(
            s.row_sort_at(v, u32::MAX),
            s0.row_sort_at(v, u32::MAX),
        ) by {
            assert(v != x);
        }
        assert forall|v: u32| #![trigger bound(&*s, v)]
            bound(&*s, v) is None implies finer(
            s.sort_at(v, u32::MAX),
            s0.sort_at(v, u32::MAX),
        ) by {
            assert(finer(s_p.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)) || v == u32::MAX);
        }
        assert(extends(&s0, &*s));
        s0.lemma_lacks_at_follows_lacks(&*s);
        lemma_lacks_same_grow(&s0, &*s);
        assert forall|v: u32| rbound(&s0, v) is None && #[trigger] rbound(&*s, v) is Some implies false
            by {}
        assert forall|v: u32| #![trigger bound(&*s, v)]
            bound(&s0, v) is None && bound(&*s, v) is Some implies false by {}
        if ks == Sort::Any {
            lemma_rssat_any(&*s, rw);
        } else {
            assert forall|j: int| 0 <= j < fs.len() implies field_ok(&*s, ks, #[trigger] fs[j]) by {
                assert(field_ok(&s_p, ks, fs[j]));
                lemma_res_same(&s_p, &*s, fs[j]);
            }
            lemma_entries_rssat(&*s, ks, rw, fs, e);
            reveal(rssat);
            assert(rssat_n(&*s, ks, rw, fs.len()));
        }
        assert(good(&s0, &*s)) by {
            assert forall|v: u32| #![trigger rbound(&*s, v)]
                rbound(&s0, v) is None && rbound(&*s, v) is Some implies rssat(
                &*s,
                s0.row_sort_at(v, u32::MAX),
                rbound(&*s, v)->Some_0,
            ) by {}
        }
        assert forall|sg: Subst| respects(sg, &s0) implies #[trigger] respects(sg, &*s) by {
            let rbx = choose|r: Rw|
                kr_all((sg.row)(x), r) && rsat_b(sg, ks, r, Seq::empty());
            assert(kr_all((sg.row)(x), apply_rw(sg, rw)));
            lemma_kr_all_sym((sg.row)(x), apply_rw(sg, rw));
            lemma_kr_all_trans(apply_rw(sg, rw), (sg.row)(x), rbx);
            lemma_sorted_pushed_core(sg, &s0, &s_p, u32::MAX, ks, rw, fs, e, rbx);
            assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
                exists|t: Typ|
                    kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()) by {
                if v == u32::MAX {
                    assert(s.sort_at(v, u32::MAX) == s_p.sort_at(v, u32::MAX));
                }
            }
            assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
                exists|r: Rw|
                    kr_all((sg.row)(v), r) && rsat_b(
                        sg,
                        s.row_sort_at(v, u32::MAX),
                        r,
                        Seq::empty(),
                    ) by {
                if v == x {
                    lemma_kr_all_refl((sg.row)(v));
                    lemma_rsat_any(sg, (sg.row)(v), Seq::empty());
                }
            }
            lemma_respects_rwf(sg, &s0, &*s);
            assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
                s.lacks_at(v, u32::MAX, l) implies rl(&*s, (sg.row)(v), l) by {
                lemma_rl_mono(&s0, &*s, (sg.row)(v), l);
            }
        }
        if fin(&s0) {
            lemma_fin_bind(&s0, &*s, Tgt::None, Typ::Unit, Rw::Empty);
        }
    }
    true
}

/// `x` carries no `Appendable`, so its kinds accept `Float`.
pub open spec fn float_ok(s: &Store, x: u32) -> bool {
    match s.kinds.reading_at(x, u32::MAX) {
        Some(k) => !k.is_app(),
        None => true,
    }
}

/// The kinds step of binding the kinded variable `x` to `t`, which `Unifier::constrain` does for
/// a type with no parts, a foreign type or a variable, and gives up on (`false`, nothing written)
/// for any other: `x` loses its kinds, and a variable it is bound to takes them on.
fn push_kinds(s: &mut Store, x: TypeVar, t: &Ty) -> (go: bool)
    requires
        old(s).wf(),
        old(s).now(),
        x < old(s).limit(),
        typ_below(typ_of(*t), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).subst == old(s).subst,
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        !go ==> *final(s) == *old(s),
        go ==> kind_step(&*old(s), &*final(s), x, ty_var(*t)),
        go && ty_var(*t) is None ==> old(s).sort_at(x, u32::MAX) == Sort::Any || leaf_ok(
            old(s).sort_at(x, u32::MAX),
            typ_of(*t),
        ),
        *t == Ty::Float && float_ok(&*old(s), x) ==> go,
        frag_store(&*old(s)) && go ==> frag_store(&*final(s)),
        !go && frag_kinds(&*old(s), x) && (ty_var(*t) is Some ==> frag_kinds(
            &*old(s),
            ty_var(*t)->Some_0,
        )) ==> push_refused(&*old(s), x, typ_of(*t)),
{
    let ghost s0 = *s;
    let kx = s.kinds_of(&x);
    let k = match kx {
        Some(k) => k,
        None => {
            return match t {
                Ty::Var(y) => *y != x,
                _ => true,
            };
        },
    };
    match t {
        Ty::Var(y) => {
            if *y == x {
                return false;
            }
            let merged = k.merge(s.kinds_of(y));
            match merged {
                Some(m) => {
                    s.take_kinds(&x);
                    let ghost s1 = *s;
                    s.set_kinds(*y, m);
                    proof {
                        if frag_store(&s0) {
                            lemma_frag_kinds(&s0, &s1);
                            lemma_frag_kinds(&s1, &*s);
                        }
                    }
                    true
                },
                None => false,
            }
        },
        Ty::Func(..) => {
            if !k.takes_func() {
                return false;
            }
            s.take_kinds(&x);
            proof {
                if frag_store(&s0) {
                    lemma_frag_kinds(&s0, &*s);
                }
            }
            true
        },
        _ => {
            let ah = allows_head(k, t);
            if ah != Some(true) {
                proof {
                    assert(kx == Some(k));
                    assert(s.kinds.reading_at(x, u32::MAX) == Some(k));
                    assert(frag_kinds(&s0, x) ==> k.fragment());
                    assert(!(typ_of(*t) is Var) && !(typ_of(*t) is Func));
                    assert(ah is None || ah == Some(false));
                }
                return false;
            }
            s.take_kinds(&x);
            proof {
                if frag_store(&s0) {
                    lemma_frag_kinds(&s0, &*s);
                }
            }
            true
        },
    }
}

fn is_receiver_head(s: &Store, t: &Ty) -> (r: bool)
    requires
        s.wf(),
    ensures
        r ==> t is Var,
        r ==> exists|v: u32| #![trigger s.self_defs.reading(v)] s.self_defs.reading(v) is Some,
{
    match t {
        Ty::Var(v) => s.is_receiver(v),
        _ => false,
    }
}

/// A type that is not a number and not a variable: a scalar kind cannot be asked of it.
fn violates_scalar(t: &Ty) -> (r: bool)
    ensures
        r == !(typ_of(*t) is Var || typ_of(*t) is Int || typ_of(*t) is Float),
{
    !matches!(t, Ty::Var(_) | Ty::Int | Ty::Float)
}

/// A type without a recursive type in it.
pub open spec fn no_rec(t: Typ) -> bool
    decreases t,
{
    match t {
        Typ::Func(us, r) => (forall|i: int| 0 <= i < us.len() ==> no_rec(#[trigger] us[i]))
            && no_rec(*r),
        Typ::Record(r) | Typ::Variant(r) => no_rec_rw(r),
        Typ::Rec(..) => false,
        _ => true,
    }
}

pub open spec fn no_rec_rw(r: Rw) -> bool
    decreases r,
{
    match r {
        Rw::Ext(_, t, m, rest) => no_rec(*t) && no_rec(*m) && no_rec_rw(*rest),
        Rw::Maybe(_, p, t, m, rest) => no_rec(*p) && no_rec(*t) && no_rec(*m) && no_rec_rw(*rest),
        _ => true,
    }
}

/// The store half of statement A's fragment: no variable carries `Appendable`
/// (`Kinds::fragment`), no row variable carries a kind a record cannot take
/// (`Kinds::fits`), no variable is a receiver, and no binding holds a recursive type.
pub open spec fn frag_store(s: &Store) -> bool {
    &&& forall|v: u32|
        #![trigger s.kinds.reading_at(v, u32::MAX)]
        s.kinds.reading_at(v, u32::MAX) is Some ==> s.kinds.reading_at(v, u32::MAX)->Some_0.fragment()
    &&& forall|v: u32|
        #![trigger s.row_kinds.reading_at(v, u32::MAX)]
        s.row_kinds.reading_at(v, u32::MAX) is Some ==> s.row_kinds.reading_at(v, u32::MAX)->Some_0.fits()
    &&& forall|v: u32| #![trigger s.self_defs.reading(v)] s.self_defs.reading(v) is None
    &&& forall|v: u32, u: Typ| #![trigger bound(s, v), no_rec(u)] bound(s, v) == Some(u) ==> no_rec(u)
    &&& forall|v: u32, u: Rw|
        #![trigger rbound(s, v), no_rec_rw(u)]
        rbound(s, v) == Some(u) ==> no_rec_rw(u)
}

/// Statement A's fragment for the pair `a`, `b`: the store meets `frag_store` and neither type has a
/// recursive type in it. The escapes it leaves out (receivers, recursive types, a row variable
/// whose kinds no record meets) are proved unreachable at their sites.
pub open spec fn in_fragment(s: &Store, a: Typ, b: Typ) -> bool {
    frag_store(s) && no_rec(a) && no_rec(b)
}

proof fn lemma_res_k_no_rec(s: &Store, t: Typ, k: nat)
    requires
        frag_store(s),
        no_rec(t),
    ensures
        no_rec(res_k(s, t, k)),
    decreases k,
{
    if k > 0 {
        if let Typ::Var(v) = t {
            if let Some(u) = bound(s, v) {
                lemma_res_k_no_rec(s, u, (k - 1) as nat);
            }
        }
    }
}

/// In a store of the fragment, a type with no recursive type resolves to one with none.
proof fn lemma_res_no_rec(s: &Store, t: Typ)
    requires
        frag_store(s),
        no_rec(t),
        res(s, t) is Some,
    ensures
        no_rec(res(s, t)->Some_0),
{
    lemma_res_k_no_rec(s, t, choose|k: nat| settles(s, t, k));
}

proof fn lemma_rres_k_no_rec(s: &Store, r: Rw, k: nat)
    requires
        frag_store(s),
        no_rec_rw(r),
    ensures
        no_rec_rw(rres_k(s, r, k)),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rres_k_no_rec(s, u, (k - 1) as nat);
            }
        }
    }
}

proof fn lemma_rres_no_rec(s: &Store, r: Rw)
    requires
        frag_store(s),
        no_rec_rw(r),
        rres(s, r) is Some,
    ensures
        no_rec_rw(rres(s, r)->Some_0),
{
    lemma_rres_k_no_rec(s, r, choose|k: nat| rsettles(s, r, k));
}

proof fn lemma_no_rec_arg(t: Typ, i: int)
    requires
        no_rec(t),
        t is Func,
        0 <= i < t->Func_0.len(),
    ensures
        no_rec(t->Func_0[i]),
        no_rec(*t->Func_1),
{
}

/// A write of type-variable kinds inside the fragment keeps `frag_store`.
proof fn lemma_frag_kinds(s0: &Store, s1: &Store)
    requires
        frag_store(s0),
        s1.subst == s0.subst,
        s1.row_subst == s0.row_subst,
        s1.row_kinds == s0.row_kinds,
        s1.self_defs == s0.self_defs,
        forall|v: u32|
            #![trigger s1.kinds.reading_at(v, u32::MAX)]
            s1.kinds.reading_at(v, u32::MAX) is Some ==> s1.kinds.reading_at(v, u32::MAX)
                == s0.kinds.reading_at(v, u32::MAX) || s1.kinds.reading_at(
                v,
                u32::MAX,
            )->Some_0.fragment(),
    ensures
        frag_store(s1),
{
    assert forall|v: u32, u: Typ| #![trigger bound(s1, v), no_rec(u)] bound(s1, v) == Some(u)
        implies no_rec(u) by {
        s1.lemma_typ_at_follows_subst(s0);
        assert(bound(s1, v) == bound(s0, v));
    }
    assert forall|v: u32, u: Rw| #![trigger rbound(s1, v), no_rec_rw(u)] rbound(s1, v) == Some(u)
        implies no_rec_rw(u) by {
        s1.lemma_row_at_follows_row_subst(s0);
        assert(rbound(s1, v) == rbound(s0, v));
    }
}

/// A write of row-variable kinds a record can take keeps `frag_store`.
proof fn lemma_frag_row_kinds(s0: &Store, s1: &Store)
    requires
        frag_store(s0),
        s1.subst == s0.subst,
        s1.row_subst == s0.row_subst,
        s1.kinds == s0.kinds,
        s1.self_defs == s0.self_defs,
        forall|v: u32|
            #![trigger s1.row_kinds.reading_at(v, u32::MAX)]
            s1.row_kinds.reading_at(v, u32::MAX) is Some ==> s1.row_kinds.reading_at(v, u32::MAX)
                == s0.row_kinds.reading_at(v, u32::MAX) || s1.row_kinds.reading_at(
                v,
                u32::MAX,
            )->Some_0.fits(),
    ensures
        frag_store(s1),
{
    assert forall|v: u32, u: Typ| #![trigger bound(s1, v), no_rec(u)] bound(s1, v) == Some(u)
        implies no_rec(u) by {
        s1.lemma_typ_at_follows_subst(s0);
        assert(bound(s1, v) == bound(s0, v));
    }
    assert forall|v: u32, u: Rw| #![trigger rbound(s1, v), no_rec_rw(u)] rbound(s1, v) == Some(u)
        implies no_rec_rw(u) by {
        s1.lemma_row_at_follows_row_subst(s0);
        assert(rbound(s1, v) == rbound(s0, v));
    }
}

/// A bind to a type with no recursive type in it keeps `frag_store`.
proof fn lemma_frag_bind(s0: &Store, s1: &Store, x: u32, t: Typ)
    requires
        frag_store(s0),
        no_rec(t),
        s1.row_subst == s0.row_subst,
        s1.kinds == s0.kinds,
        s1.row_kinds == s0.row_kinds,
        s1.self_defs == s0.self_defs,
        bound(s1, x) == Some(t),
        forall|v: u32| v != x ==> #[trigger] bound(s1, v) == bound(s0, v),
    ensures
        frag_store(s1),
{
    assert forall|v: u32, u: Rw| #![trigger rbound(s1, v), no_rec_rw(u)] rbound(s1, v) == Some(u)
        implies no_rec_rw(u) by {
        s1.lemma_row_at_follows_row_subst(s0);
        assert(rbound(s1, v) == rbound(s0, v));
    }
}

/// A bind of a row variable to a row with no recursive type in it keeps `frag_store`.
proof fn lemma_frag_bind_row(s0: &Store, s1: &Store, x: u32, r: Rw)
    requires
        frag_store(s0),
        no_rec_rw(r),
        s1.subst == s0.subst,
        s1.kinds == s0.kinds,
        s1.row_kinds == s0.row_kinds,
        s1.self_defs == s0.self_defs,
        rbound(s1, x) == Some(r),
        forall|v: u32| v != x ==> #[trigger] rbound(s1, v) == rbound(s0, v),
    ensures
        frag_store(s1),
{
    assert forall|v: u32, u: Typ| #![trigger bound(s1, v), no_rec(u)] bound(s1, v) == Some(u)
        implies no_rec(u) by {
        s1.lemma_typ_at_follows_subst(s0);
        assert(bound(s1, v) == bound(s0, v));
    }
}

/// A write of the lacks sets alone keeps `frag_store`.
proof fn lemma_frag_lacks(s0: &Store, s1: &Store)
    requires
        frag_store(s0),
        s1.subst == s0.subst,
        s1.row_subst == s0.row_subst,
        s1.kinds == s0.kinds,
        s1.row_kinds == s0.row_kinds,
        s1.self_defs == s0.self_defs,
    ensures
        frag_store(s1),
{
    lemma_frag_kinds(s0, s1);
}

/// The kinds of `v`, if it has any, are inside the fragment.
pub open spec fn frag_kinds(s: &Store, v: u32) -> bool {
    s.kinds.reading_at(v, u32::MAX) is Some ==> s.kinds.reading_at(v, u32::MAX)->Some_0.fragment()
}

/// The sort of the kinds `kx` rules out the head of `t`: what `kinds_block` decides.
pub open spec fn kind_blocks(kx: Option<Kinds>, t: Typ) -> bool {
    match kx {
        None => false,
        Some(k) => match t {
            Typ::Func(..) => k.rules_out_func(),
            Typ::Record(_) => k.rules_out_record(),
            Typ::Foreign(_) | Typ::Variant(_) => k.rules_out_eq_types(),
            Typ::Int => k.rules_out_leaf(Leaf::Int),
            Typ::Float => k.rules_out_leaf(Leaf::Float),
            Typ::Str => k.rules_out_leaf(Leaf::Str),
            Typ::Bool => k.rules_out_leaf(Leaf::Bool),
            Typ::Unit => k.rules_out_leaf(Leaf::Unit),
            _ => false,
        },
    }
}

/// Why `push_kinds` of `x` against `t` refuses: a variable against itself, two variables whose
/// kinds meet only at `Float`, a record, variant or recursive type against a kinded variable
/// (which `bind_record` takes), or a head the kinds rule out or `Ordered` refuses.
pub open spec fn push_refused(s: &Store, x: u32, t: Typ) -> bool {
    match s.kinds.reading_at(x, u32::MAX) {
        None => t == Typ::Var(x),
        Some(k) => match t {
            Typ::Var(y) => y == x || k.meet_at_float_spec(s.kinds.reading_at(y, u32::MAX)),
            Typ::Record(_) | Typ::Variant(_) | Typ::Rec(..) => true,
            _ => kind_blocks(Some(k), t) || ordered_refuses_ty(k, t),
        },
    }
}

/// Two variables whose kinds meet at `Float` are not the pair: `float_join` takes those.
pub open spec fn no_float_meet(s: &Store, x: u32, t: Typ) -> bool {
    match t {
        Typ::Var(y) => match s.kinds.reading_at(x, u32::MAX) {
            Some(k) => y == x || !k.meet_at_float_spec(s.kinds.reading_at(y, u32::MAX)),
            None => true,
        },
        _ => true,
    }
}

/// `float_join` and `bind_record` have taken the pairs `bind_var` cannot: two variables whose
/// kinds meet at `Float`, a record or a variant against a kinded variable.
pub open spec fn bind_only(s: &Store, x: u32, t: Typ) -> bool {
    no_float_meet(s, x, t) && ((t is Record || t is Variant) ==> s.kinds.reading_at(x, u32::MAX) is None)
}

/// `Ordered` refuses `t` where its reading as `Any` lets it through (D5): a string, a boolean or
/// unit, a function, a foreign type or a variant, or a record, which `Literal` with `Quot` refuses as well.
pub open spec fn ordered_refuses_ty(k: Kinds, t: Typ) -> bool {
    match t {
        Typ::Int => k.ordered_refuses(Leaf::Int),
        Typ::Float => k.ordered_refuses(Leaf::Float),
        Typ::Func(..) => k.ordered_refuses_func(),
        Typ::Str => k.ordered_refuses(Leaf::Str),
        Typ::Bool => k.ordered_refuses(Leaf::Bool),
        Typ::Unit => k.ordered_refuses(Leaf::Unit),
        Typ::Foreign(_) | Typ::Variant(_) => k.ordered_refuses_eq_types(),
        Typ::Record(_) => k.record_unseen_by_sort(),
        _ => false,
    }
}

/// The sort rules out the head of `t`: a constructor with no parts or a foreign type that does not
/// satisfy it, a function under any sort but `Any`, a record under `Literal`, or a variant under a
/// sort that asks more than `Eq`.
pub open spec fn sort_blocks(k: Sort, t: Typ) -> bool {
    match t {
        Typ::Int | Typ::Float | Typ::Str | Typ::Bool | Typ::Unit | Typ::Foreign(_) => !leaf_ok(k, t),
        Typ::Func(_, _) => k != Sort::Any,
        Typ::Record(_) => k == Sort::Literal,
        Typ::Variant(_) => k != Sort::Any && k != Sort::Eq,
        _ => false,
    }
}

proof fn lemma_sort_clash(sg: Subst, k: Sort, u: Typ, t: Typ)
    requires
        kall(u, apply(sg, t)),
        sat_b(sg, k, u, Seq::empty()),
        sort_blocks(k, t),
    ensures
        false,
{
    match t {
        Typ::Func(_, _) => {
            if !(u is Func) {
                lemma_kall_clash(u, apply(sg, t));
            }
        },
        Typ::Record(_) => {
            if !(u is Record) {
                lemma_kall_clash(u, apply(sg, t));
            }
        },
        Typ::Variant(_) => {
            if !(u is Variant) {
                lemma_kall_clash(u, apply(sg, t));
            }
        },
        _ => {
            assert(apply(sg, t) == t);
            if u != t {
                lemma_kall_clash(u, t);
            }
        },
    }
}

/// A variable whose sort rules out the head of what it meets cannot be made the same as it by a
/// substitution that respects the store.
proof fn lemma_sort_unify_false(sg: Subst, s0: &Store, ta: Typ, tb: Typ, x: u32, t: Typ)
    requires
        respects(sg, s0),
        unifies(sg, ta, tb),
        sort_blocks(s0.sort_at(x, u32::MAX), t),
        res(s0, ta) == Some(Typ::Var(x)) && res(s0, tb) == Some(t) || res(s0, tb) == Some(
            Typ::Var(x),
        ) && res(s0, ta) == Some(t),
    ensures
        false,
{
    let var_first = res(s0, ta) == Some(Typ::Var(x));
    let (tx, tt) = if var_first {
        (ta, tb)
    } else {
        (tb, ta)
    };
    lemma_unify_var(sg, s0, ta, tb, tx, tt, x, t, var_first);
    let k = s0.sort_at(x, u32::MAX);
    let tx0 = choose|u: Typ| kall((sg.ty)(x), u) && sat_b(sg, k, u, Seq::empty());
    lemma_kall_sym((sg.ty)(x), tx0);
    lemma_kall_trans(tx0, (sg.ty)(x), apply(sg, t));
    lemma_sort_clash(sg, k, tx0, t);
}

/// Whether the kinds of `x` rule out the head of `t`, which `push_kinds` and `bind_record` refuse.
fn kinds_block(s: &Store, x: &TypeVar, t: &Ty) -> (r: bool)
    requires
        s.wf(),
        s.now(),
    ensures
        r ==> sort_blocks(s.sort_at(*x, u32::MAX), typ_of(*t)),
        r == kind_blocks(s.kinds.reading_at(*x, u32::MAX), typ_of(*t)),
{
    match s.kinds_of(x) {
        None => false,
        Some(k) => match t {
            Ty::Func(..) => k.refutes_func(),
            Ty::Record(_) => k.refutes_record(),
            Ty::Foreign(_) | Ty::Variant(_) => k.refutes_eq_types(),
            _ => match leaf_of(t) {
                Some(l) => {
                    let r = k.refutes_leaf(l);
                    proof {
                        match l {
                            Leaf::Int => {},
                            Leaf::Float => {},
                            Leaf::Str => {},
                            Leaf::Bool => {},
                            Leaf::Unit => {},
                        }
                    }
                    r
                },
                None => false,
            },
        },
    }
}

/// A constructor that is not a number satisfies no `Literal`, up to `req`.
proof fn lemma_literal_refutes(sg: Subst, tx: Typ, v: Typ, bv: Seq<u32>)
    requires
        kall(tx, v),
        sat_b(sg, Sort::Literal, tx, bv),
        !(v is Var || v is Int || v is Float),
    ensures
        false,
{
    if tx != v && !(tx is Func && v is Func) && !(tx is Record && v is Record) && !(tx is Variant
        && v is Variant) {
        lemma_kall_clash(tx, v);
    }
}

proof fn lemma_literal_unify_false(
    sg: Subst,
    s0: &Store,
    ta: Typ,
    tb: Typ,
    tx: Typ,
    tt: Typ,
    x: u32,
    t: Typ,
    var_first: bool,
)
    requires
        respects(sg, s0),
        unifies(sg, ta, tb),
        var_first ==> tx == ta && tt == tb,
        !var_first ==> tx == tb && tt == ta,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt) == Some(t),
        s0.sort_at(x, u32::MAX) == Sort::Literal,
        !(t is Var || t is Int || t is Float),
    ensures
        false,
{
    lemma_unify_var(sg, s0, ta, tb, tx, tt, x, t, var_first);
    let tx0 = choose|u: Typ|
        kall((sg.ty)(x), u) && sat_b(sg, Sort::Literal, u, Seq::empty());
    lemma_kall_sym((sg.ty)(x), tx0);
    lemma_kall_trans(tx0, (sg.ty)(x), apply(sg, t));
    lemma_literal_refutes(sg, tx0, apply(sg, t), Seq::empty());
}

/// A variable with a scalar kind (`Literal` or `Ordered`) meets a type that is not a number: the
/// old code raises the failure and leaves the variable unbound with its kinds. With sort
/// `Literal` no substitution that respects the store makes the two the same.
#[verifier::rlimit(100)]
#[allow(unused_variables, clippy::too_many_arguments)]
fn refuse_scalar<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    x: TypeVar,
    t: &Ty,
    k: Kinds,
    x_first: bool,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        old(s).sort_at(x, u32::MAX) == k.sort(),
        k.sort() == Sort::Literal || k.sort() == Sort::Any,
        !(typ_of(*t) is Var || typ_of(*t) is Int || typ_of(*t) is Float),
        res(&*old(s), typ_of(*a)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*b)) == Some(
            typ_of(*t),
        ) || res(&*old(s), typ_of(*b)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*a)) == Some(
            typ_of(*t),
        ),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        !r.clean,
        excused(r),
        r.plain && *final(s) == *old(s),
        r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    proof {
        lemma_agree_self();
        lemma_good_refl(&s0);
    }
    out.not_number(s, t, x_first);
    let literal = k.has_literal_sort();
    proof {
        let ta = typ_of(*a);
        let tb = typ_of(*b);
        let var_first = res(&s0, ta) == Some(Typ::Var(x));
        let tx = if var_first { ta } else { tb };
        let tt = if var_first { tb } else { ta };
        assert forall|sg: Subst| respects(sg, &s0) && literal implies !unifies(sg, ta, tb) by {
            if unifies(sg, ta, tb) {
                lemma_literal_unify_false(sg, &s0, ta, tb, tx, tt, x, typ_of(*t), var_first);
            }
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies exists|sg2: Subst|
            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
            assert(respects(sg, &*s));
        }
    }
    Run { clean: false, plain: true, refuted: literal, unclaimed: false, gap: Ghost(Gap::None) }
}

/// Under `sg`, the row is, up to `req`, a row whose entries satisfy `Quot`.
pub open spec fn quot_row(sg: Subst, r: Rw) -> bool {
    exists|rb: Rw| #[trigger] kr_all(apply_rw(sg, r), rb) && rsat_b(sg, Sort::Quot, rb, Seq::empty())
}

/// Under `sg`, the field is, up to `req`, a type that satisfies `Quot`.
pub open spec fn quot_field(sg: Subst, f: Typ) -> bool {
    exists|u: Typ| #[trigger] kall(apply(sg, f), u) && sat_b(sg, Sort::Quot, u, Seq::empty())
}

/// What `float_field` and `float_fields` leave for the variable `x` they do not bind.
pub open spec fn floated(s0: &Store, s: &Store, x: u32) -> bool {
    &&& s.wf()
    &&& s.now()
    &&& s.limit() >= s0.limit()
    &&& good(s0, s)
    &&& bound(s, x) == bound(s0, x)
    &&& s.sort_at(x, u32::MAX) == s0.sort_at(x, u32::MAX)
    &&& lacks_kept(s0) ==> lacks_kept(s)
    &&& fin(s0) ==> fin(s) && xf_keeps(s0, s)
}

proof fn lemma_floated_refl(s: &Store, x: u32)
    requires
        s.wf(),
        s.now(),
    ensures
        floated(s, s, x),
{
    lemma_good_refl(s);
    lemma_xf_keeps_refl(s);
}

proof fn lemma_floated_trans(s0: &Store, s1: &Store, s2: &Store, x: u32)
    requires
        floated(s0, s1, x),
        floated(s1, s2, x),
    ensures
        floated(s0, s2, x),
{
    lemma_good_trans(s0, s1, s2);
    if fin(s0) {
        lemma_xf_keeps_trans(s0, s1, s2);
    }
}

/// A `sg` that respects `s0` and unifies `x`, of sort `Quot`, with a record gives the record's row
/// an image whose entries satisfy `Quot`.
proof fn lemma_quot_row(sg: Subst, s0: &Store, ta: Typ, tb: Typ, x: u32, rw: Rw)
    requires
        respects(sg, s0),
        unifies(sg, ta, tb),
        s0.sort_at(x, u32::MAX) == Sort::Quot,
        res(s0, ta) == Some(Typ::Var(x)) && res(s0, tb) == Some(Typ::Record(rw)) || res(s0, tb)
            == Some(Typ::Var(x)) && res(s0, ta) == Some(Typ::Record(rw)),
    ensures
        quot_row(sg, rw),
{
    let var_first = res(s0, ta) == Some(Typ::Var(x));
    let (tx, tt) = if var_first {
        (ta, tb)
    } else {
        (tb, ta)
    };
    lemma_unify_var(sg, s0, ta, tb, tx, tt, x, Typ::Record(rw), var_first);
    let tq = choose|t: Typ|
        kall((sg.ty)(x), t) && sat_b(sg, s0.sort_at(x, u32::MAX), t, Seq::empty());
    let tr = Typ::Record(apply_rw(sg, rw));
    lemma_kall_sym((sg.ty)(x), tr);
    lemma_kall_trans(tr, (sg.ty)(x), tq);
    if !(tq is Record) {
        lemma_kall_clash(tr, tq);
    }
    if let Typ::Record(rb) = tq {
        lemma_kall_rows(apply_rw(sg, rw), rb);
        assert(kr_all(apply_rw(sg, rw), rb) && rsat_b(sg, Sort::Quot, rb, Seq::empty()));
    }
}

/// Binds the field `f` to `Float` when it reads as a `Literal` variable, which meets the `Quot`
/// that `k` asks of it at `Float`, as `bind_join` binds two variables.
#[verifier::rlimit(400)]
#[verifier::spinoff_prover]
fn float_field<O: Outside>(s: &mut Store, out: &mut O, k: Kinds, x: TypeVar, f: &Ty)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*f), old(s).limit()),
        k.sort() == Sort::Quot,
    ensures
        floated(&*old(s), &*final(s), x),
        forall|sf: Store, n: nat|
            #![trigger hyp(&sf, old(out).assumed(), n)]
            extends(&*final(s), &sf) && hyp(&sf, old(out).assumed(), n) ==> hyp(
                &sf,
                final(out).assumed(),
                n,
            ),
        forall|sg: Subst|
            #![trigger respects(sg, &*final(s))]
            respects(sg, &*old(s)) && quot_field(sg, typ_of(*f)) ==> respects(sg, &*final(s)),
        forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(&*old(s), &*final(s), fs, fs, sg, sg, old(s).limit())]
            fin(&*old(s)) && respects(sg, &*old(s)) && quot_field(sg, typ_of(*f)) ==> carries(
                &*old(s),
                &*final(s),
                fs,
                fs,
                sg,
                sg,
                old(s).limit(),
            ),
        frag_store(&*old(s)) ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    proof {
        lemma_floated_refl(&s0, x);
        assert forall|fs: Set<u32>, sg: Subst| #![trigger carries(&s0, &s0, fs, fs, sg, sg, s0.limit())]
            fin(&s0) implies carries(&s0, &s0, fs, fs, sg, sg, s0.limit()) by {
            lemma_carries_refl(&s0, fs, sg, s0.limit());
        }
    }
    let h = head(s, f);
    let hr: &Ty = match &h {
        Head::Shared(rc) => rc,
        Head::Itself => f,
        Head::Lost => {
            return;
        },
    };
    proof {
        assert(res(&s0, typ_of(*f)) == Some(typ_of(*hr)));
        assert(typ_below(typ_of(*hr), s0.limit()));
    }
    match hr {
        Ty::Var(w) if *w != x && !s.is_receiver(w) && k.meet_at_float(s.kinds_of(w)) => {
            let w = *w;
            proof {
                assert(typ_of(*hr) == Typ::Var(w));
                lemma_res_stuck(&s0, typ_of(*f), Typ::Var(w));
                lemma_res_of_stuck(&s0, Typ::Var(w));
                lemma_res_of_stuck(&s0, Typ::Float);
                lemma_occ_free_const(&s0, Tgt::Ty(w), Typ::Float);
                assert(s0.sort_at(w, u32::MAX) == Sort::Literal);
                assert(float_ok(&s0, w));
            }
            let vw = Ty::Var(w);
            let _r = bind_var(s, out, &vw, &Ty::Float, w, &Ty::Float);
            proof {
                let s1 = *s;
                let ea1 = out.assumed();
                assert(bound(&s1, x) == bound(&s0, x));
                assert(s1.sort_at(x, u32::MAX) == s0.sort_at(x, u32::MAX));
                if fin(&s0) {
                    lemma_full_leaf(&s0, Typ::Float);
                    lemma_xf_keeps_bind(&s0, &s1, w, Typ::Float);
                }
                assert(floated(&s0, &s1, x));
                assert forall|sf: Store, n: nat|
                    #![trigger hyp(&sf, ea, n)]
                    extends(&s1, &sf) && hyp(&sf, ea, n) implies hyp(&sf, ea1, n) by {}
                assert forall|sg: Subst|
                    #![trigger respects(sg, &s1)]
                    respects(sg, &s0) && quot_field(sg, typ_of(*f)) implies respects(sg, &s1) by {
                    lemma_float_of_quot(sg, &s0, typ_of(*f), w);
                    assert(unifies(sg, typ_of(vw), Typ::Float));
                }
                assert forall|fs: Set<u32>, sg: Subst|
                    #![trigger carries(&s0, &s1, fs, fs, sg, sg, s0.limit())]
                    fin(&s0) && respects(sg, &s0) && quot_field(sg, typ_of(*f)) implies carries(
                    &s0,
                    &s1,
                    fs,
                    fs,
                    sg,
                    sg,
                    s0.limit(),
                ) by {
                    lemma_float_of_quot(sg, &s0, typ_of(*f), w);
                    assert(unifies(sg, typ_of(vw), Typ::Float));
                    assert(respects(sg, &s1));
                    lemma_full_leaf(&s0, Typ::Float);
                    lemma_carries_bind(&s0, &s1, fs, sg, s0.limit(), w, Typ::Float);
                }
            }
        },
        _ => {},
    }
}

/// A field that reads as the `Literal` variable `w`, and that `sg` makes a type satisfying `Quot`,
/// gives `w` an image related to `Float`.
proof fn lemma_float_of_quot(sg: Subst, s0: &Store, f: Typ, w: u32)
    requires
        respects(sg, s0),
        quot_field(sg, f),
        res(s0, f) == Some(Typ::Var(w)),
        s0.sort_at(w, u32::MAX) == Sort::Literal,
    ensures
        kall((sg.ty)(w), Typ::Float),
{
    let tq = choose|u: Typ| kall(apply(sg, f), u) && sat_b(sg, Sort::Quot, u, Seq::empty());
    lemma_apply_res(sg, s0, f, Typ::Var(w));
    assert(apply(sg, Typ::Var(w)) == (sg.ty)(w));
    lemma_kall_sym(apply(sg, f), (sg.ty)(w));
    lemma_kall_trans((sg.ty)(w), apply(sg, f), tq);
    let tl = choose|t: Typ|
        kall((sg.ty)(w), t) && sat_b(sg, s0.sort_at(w, u32::MAX), t, Seq::empty());
    lemma_literal_quot_float(sg, (sg.ty)(w), tl, tq);
}

/// `float_field` for each field of the record's row, in order.
#[verifier::rlimit(400)]
#[verifier::spinoff_prover]
fn float_fields<O: Outside>(s: &mut Store, out: &mut O, k: Kinds, x: TypeVar, row: &Row, spine: u32)
    requires
        old(s).wf(),
        old(s).now(),
        rw_below(rw_of(*row), old(s).limit()),
        k.sort() == Sort::Quot,
    ensures
        floated(&*old(s), &*final(s), x),
        forall|sf: Store, n: nat|
            #![trigger hyp(&sf, old(out).assumed(), n)]
            extends(&*final(s), &sf) && hyp(&sf, old(out).assumed(), n) ==> hyp(
                &sf,
                final(out).assumed(),
                n,
            ),
        forall|sg: Subst|
            #![trigger respects(sg, &*final(s))]
            respects(sg, &*old(s)) && quot_row(sg, rw_of(*row)) ==> respects(sg, &*final(s)),
        forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(&*old(s), &*final(s), fs, fs, sg, sg, old(s).limit())]
            fin(&*old(s)) && respects(sg, &*old(s)) && quot_row(sg, rw_of(*row)) ==> carries(
                &*old(s),
                &*final(s),
                fs,
                fs,
                sg,
                sg,
                old(s).limit(),
            ),
        frag_store(&*old(s)) ==> frag_store(&*final(s)),
    decreases spine,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    proof {
        lemma_floated_refl(&s0, x);
        assert forall|fs: Set<u32>, sg: Subst| #![trigger carries(&s0, &s0, fs, fs, sg, sg, s0.limit())]
            fin(&s0) implies carries(&s0, &s0, fs, fs, sg, sg, s0.limit()) by {
            lemma_carries_refl(&s0, fs, sg, s0.limit());
        }
    }
    if spine == 0 {
        return;
    }
    let hd = row_head(s, row);
    let r: &Row = match &hd {
        RHead::Shared(rc) => rc,
        RHead::Itself => row,
        RHead::Lost => {
            return;
        },
    };
    proof {
        assert(rres(&s0, rw_of(*row)) == Some(rw_of(*r)));
        assert(rw_below(rw_of(*r), s0.limit()));
    }
    if let Row::Extend { label: _label, field, method: _method, rest, .. } = r {
        let f: &Ty = field;
        let next: &Row = rest;
        proof {
            assert(rw_of(*r) == Rw::Ext(
                _label@,
                Box::new(typ_of(**field)),
                Box::new(typ_of(**_method)),
                Box::new(rw_of(*next)),
            ));
        }
        let ghost hrw = rw_of(*r);
        float_field(s, out, k, x, f);
        let ghost s1 = *s;
        let ghost ea1 = out.assumed();
        proof {
            lemma_rw_below_mono(rw_of(*next), s0.limit(), s1.limit());
        }
        float_fields(s, out, k, x, next, spine - 1);
        proof {
            let s2 = *s;
            let ea2 = out.assumed();
            lemma_floated_trans(&s0, &s1, &s2, x);
            assert forall|sf: Store, n: nat|
                #![trigger hyp(&sf, ea, n)]
                extends(&s2, &sf) && hyp(&sf, ea, n) implies hyp(&sf, ea2, n) by {
                lemma_extends_trans(&s1, &s2, &sf);
                assert(hyp(&sf, ea1, n));
            }
            assert forall|sg: Subst|
                #![trigger respects(sg, &s2)]
                respects(sg, &s0) && quot_row(sg, rw_of(*row)) implies respects(sg, &s2) by {
                let rb = choose|rb: Rw|
                    #[trigger] kr_all(apply_rw(sg, rw_of(*row)), rb) && rsat_b(
                        sg,
                        Sort::Quot,
                        rb,
                        Seq::empty(),
                    );
                lemma_row_cons_sat(
                    sg,
                    &s0,
                    Sort::Quot,
                    rw_of(*row),
                    hrw->Ext_0,
                    *hrw->Ext_1,
                    *hrw->Ext_2,
                    *hrw->Ext_3,
                    rb,
                );
                assert(respects(sg, &s1));
            }
            assert forall|fs: Set<u32>, sg: Subst|
                #![trigger carries(&s0, &s2, fs, fs, sg, sg, s0.limit())]
                fin(&s0) && respects(sg, &s0) && quot_row(sg, rw_of(*row)) implies carries(
                &s0,
                &s2,
                fs,
                fs,
                sg,
                sg,
                s0.limit(),
            ) by {
                let rb = choose|rb: Rw|
                    #[trigger] kr_all(apply_rw(sg, rw_of(*row)), rb) && rsat_b(
                        sg,
                        Sort::Quot,
                        rb,
                        Seq::empty(),
                    );
                lemma_row_cons_sat(
                    sg,
                    &s0,
                    Sort::Quot,
                    rw_of(*row),
                    hrw->Ext_0,
                    *hrw->Ext_1,
                    *hrw->Ext_2,
                    *hrw->Ext_3,
                    rb,
                );
                assert(respects(sg, &s1));
                assert(carries(&s0, &s1, fs, fs, sg, sg, s0.limit()));
                assert(carries(&s1, &s2, fs, fs, sg, sg, s1.limit()));
                lemma_carries_trans(&s0, &s1, &s2, fs, fs, fs, sg, sg, sg, s0.limit(), s1.limit());
            }
        }
    }
}

/// Step 2 for a record bind that `float_fields` ran before: `sg` is its own witness, and carries
/// across the binds of the fields and then the bind of `x` to the record `tt`.
#[verifier::rlimit(200)]
proof fn lemma_mg_float_bind(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    fs: Set<u32>,
    sg: Subst,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        s0.limit() <= s1.limit(),
        typ_below(tt, s0.limit()),
        carries(s0, s1, fs, fs, sg, sg, s0.limit()),
        res(s0, tt0) == Some(tt),
        res(s1, tx) == Some(Typ::Var(x)),
        res(s1, tt0) == Some(tt),
        bnd_ok(s1, s2, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s1, s2),
        respects(sg, s2),
        prem_one(s0, sg, tt0),
        fd_t(fs, full(s0, tx)),
        fd_t(fs, full(s0, tt0)),
        full(s0, tx) == Typ::Var(x),
    ensures
        mg_step(s0, s2, fs, sg, a, b),
{
    reveal(mg_step);
    lemma_res_stuck(s0, tt0, tt);
    lemma_res_of_stuck(s0, tt);
    lemma_full_res_eq(s0, tt0, tt);
    lemma_full_below(s0, tt, s0.limit());
    lemma_prem_carry(s0, s1, fs, fs, sg, sg, s0.limit(), tt);
    lemma_res_stuck(s1, tt0, tt);
    lemma_res_of_stuck(s1, tt);
    lemma_full_res_eq(s1, tt0, tt);
    lemma_fd_flags_leaf(fs, full(s1, tt));
    lemma_carries_bind(s1, s2, fs, sg, s1.limit(), x, tt);
    lemma_extends_trans(s0, s1, s2);
    lemma_carries_trans(s0, s1, s2, fs, fs, fs, sg, sg, sg, s0.limit(), s1.limit());
    lemma_re_choice_empty(s0, sg, a, b);
    lemma_agree_refl(sg, s0.limit());
    assert(re_choice(s0, sg, sg, a, b) && respects(sg, s2) && carries(
        s0,
        s2,
        fs,
        fs,
        sg,
        sg,
        s0.limit(),
    ));
}

/// Binds the kinded variable `x` to a record or variant, as `bind_fields` does. A record whose
/// fields include a `Literal` variable when `x` reads as `Quot` (`check_row` refuses it, and takes
/// it with `float` set) first has those fields bound to `Float` (`float_fields`); the occurs check
/// is then run again on the store the binds left.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn bind_record<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    x: TypeVar,
    t: &Ty,
    row: &Row,
    k: Kinds,
    variant: bool,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
        typ_below(typ_of(*t), old(s).limit()),
        x < old(s).limit(),
        typ_of(*t) == row_typ(variant, rw_of(*row)),
        old(s).sort_at(x, u32::MAX) == k.sort(),
        occ_free(&*old(s), Tgt::Ty(x), typ_of(*t)),
        res(&*old(s), typ_of(*a)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*b)) == Some(
            typ_of(*t),
        ) || res(&*old(s), typ_of(*b)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*a)) == Some(
            typ_of(*t),
        ),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean ==> mg_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        k.fragment() ==> excused(r),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && r.plain ==> frag_store(&*final(s)),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> r.gap@ != Gap::Left,
{
    if variant || !k.fits_record() || !k.has_quot_sort() || check_row(
        s,
        k,
        x,
        row,
        OCCURS_DEPTH,
        false,
    ) || !check_row(
        s,
        k,
        x,
        row,
        OCCURS_DEPTH,
        true,
    ) {
        return bind_fields(s, out, a, b, x, t, row, k, variant);
    }
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (ta, tb) = (typ_of(*a), typ_of(*b));
    let ghost rw = rw_of(*row);
    proof {
        assert(k.sort() == Sort::Quot);
        assert(typ_of(*t) == Typ::Record(rw));
        assert(rw_below(rw, s0.limit()));
    }
    float_fields(s, out, k, x, row, OCCURS_DEPTH);
    let ghost s1 = *s;
    let ghost ea1 = out.assumed();
    proof {
        lemma_typ_below_mono(ta, s0.limit(), s1.limit());
        lemma_typ_below_mono(tb, s0.limit(), s1.limit());
        lemma_typ_below_mono(typ_of(*t), s0.limit(), s1.limit());
    }
    let mut work = OCCURS_WORK;
    if occurs_plain(s, x, false, t, OCCURS_DEPTH, &mut work) {
        out.escape(s, a, b);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Cycle) };
    }
    proof {
        assert(occ_free(&s1, Tgt::Ty(x), typ_of(*t)));
        let tx = if res(&s0, ta) == Some(Typ::Var(x)) { ta } else { tb };
        let tt = if res(&s0, ta) == Some(Typ::Var(x)) { tb } else { ta };
        lemma_res_ext(&s0, &s1, tx, Typ::Var(x));
        lemma_res_ext(&s0, &s1, tt, typ_of(*t));
        lemma_res_of_stuck(&s1, Typ::Var(x));
        lemma_res_of_stuck(&s1, typ_of(*t));
    }
    let r = bind_fields(s, out, a, b, x, t, row, k, variant);
    proof {
        let s2 = *s;
        let tx = if res(&s0, ta) == Some(Typ::Var(x)) { ta } else { tb };
        let tt = if res(&s0, ta) == Some(Typ::Var(x)) { tb } else { ta };
        assert forall|sg: Subst|
            #![trigger respects(sg, &s1)]
            respects(sg, &s0) && unifies(sg, ta, tb) implies respects(sg, &s1) by {
            lemma_quot_row(sg, &s0, ta, tb, x, rw);
        }
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(&s0, &s1, fs, fs, sg, sg, s0.limit())]
            fin(&s0) && respects(sg, &s0) && unifies(sg, ta, tb) implies carries(
            &s0,
            &s1,
            fs,
            fs,
            sg,
            sg,
            s0.limit(),
        ) by {
            lemma_quot_row(sg, &s0, ta, tb, x, rw);
        }
        if r.plain {
            lemma_good_trans(&s0, &s1, &s2);
        }
        if r.plain && r.clean {
            assert forall|sf: Store, n: nat|
                #![trigger hyp(&sf, ea, n)]
                extends(&s2, &sf) && hyp(&sf, ea, n) implies eqv(&sf, ta, tb, n) && hyp(
                &sf,
                out.assumed(),
                n,
            ) by {
                lemma_extends_trans(&s1, &s2, &sf);
                assert(hyp(&sf, ea1, n));
            }
        }
        if r.plain && !r.unclaimed {
            assert forall|sg: Subst|
                #![trigger respects(sg, &s0)]
                respects(sg, &s0) && unifies(sg, ta, tb) implies exists|sg2: Subst|
                #[trigger] respects(sg2, &s2) && agree(sg, sg2, s0.limit()) by {
                assert(respects(sg, &s1));
                let sg2 = choose|sg2: Subst|
                    #[trigger] respects(sg2, &s2) && agree(sg, sg2, s1.limit());
                lemma_agree_trans(sg, sg2, sg2, s1.limit(), s1.limit(), s0.limit());
                lemma_agree_refl(sg2, s1.limit());
            }
        }
        if !r.unclaimed && r.refuted {
            assert forall|sg: Subst|
                #![trigger respects(sg, &s0)]
                respects(sg, &s0) implies !unifies(sg, ta, tb) by {
                if unifies(sg, ta, tb) {
                    assert(respects(sg, &s1));
                }
            }
        }
        if r.plain && r.clean {
            assert forall|sg: Subst|
                #![trigger respects(sg, &s2)]
                respects(sg, &s0) && unifies(sg, ta, tb) implies respects(sg, &s2) by {
                assert(respects(sg, &s1));
            }
            lemma_mg_float_out(&s0, &s1, &s2, ta, tb, tx, tt, x, typ_of(*t));
        }
    }
    r
}

/// `lemma_mg_float_bind` for every `fs` and `sg` that `bind_record`'s claim covers.
#[verifier::rlimit(200)]
proof fn lemma_mg_float_out(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        s0.wf(),
        s1.wf(),
        floated(s0, s1, x),
        tx == a && tt0 == b || tx == b && tt0 == a,
        typ_below(tt, s0.limit()),
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        res(s1, tx) == Some(Typ::Var(x)),
        res(s1, tt0) == Some(tt),
        bnd_ok(s1, s2, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s1, s2),
        fin(s1) ==> fin(s2),
        forall|sg: Subst|
            #![trigger respects(sg, s2)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s2),
        forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(s0, s1, fs, fs, sg, sg, s0.limit())]
            fin(s0) && respects(sg, s0) && unifies(sg, a, b) ==> carries(
                s0,
                s1,
                fs,
                fs,
                sg,
                sg,
                s0.limit(),
            ),
    ensures
        mg_out(s0, s2, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s2, fs, sg, a, b) by {
        reveal(mg_pre);
        lemma_res_stuck(s0, tx, Typ::Var(x));
        lemma_res_of_stuck(s0, Typ::Var(x));
        lemma_full_res_eq(s0, tx, Typ::Var(x));
        lemma_full_leaf(s0, Typ::Var(x));
        assert(carries(s0, s1, fs, fs, sg, sg, s0.limit()));
        lemma_mg_float_bind(s0, s1, s2, fs, sg, a, b, tx, tt0, x, tt);
    }
    if xf_in(s0, a, b) {
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, a, b)]
            mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s2, fs, sg, a, b) by {
            reveal(mg_pre_xf);
            lemma_res_stuck(s0, tx, Typ::Var(x));
            lemma_res_of_stuck(s0, Typ::Var(x));
            lemma_full_res_eq(s0, tx, Typ::Var(x));
            lemma_full_leaf(s0, Typ::Var(x));
            assert(carries(s0, s1, fs, fs, sg, sg, s0.limit()));
            lemma_mg_float_bind(s0, s1, s2, fs, sg, a, b, tx, tt0, x, tt);
        }
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_full_free(s0, tt);
        lemma_full_below(s0, tt, s0.limit());
        lemma_full_full(s0, s1, tt);
        lemma_xf_carry(s0, s1, full(s0, tt));
        lemma_res_stuck(s1, tt0, tt);
        lemma_res_of_stuck(s1, tt);
        lemma_full_res_eq(s1, tt0, tt);
        lemma_xf_keeps_bind(s1, s2, x, tt);
        lemma_xf_keeps_trans(s0, s1, s2);
    }
}

/// Binds the kinded variable `x` to a record, or to a variant when `variant` is set: each field
/// takes on the kinds of `x`, and `x` loses them. One the walk of its fields gives up on goes to
/// the old code.
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
fn bind_fields<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    x: TypeVar,
    t: &Ty,
    row: &Row,
    k: Kinds,
    variant: bool,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
        typ_below(typ_of(*t), old(s).limit()),
        x < old(s).limit(),
        typ_of(*t) == row_typ(variant, rw_of(*row)),
        old(s).sort_at(x, u32::MAX) == k.sort(),
        occ_free(&*old(s), Tgt::Ty(x), typ_of(*t)),
        res(&*old(s), typ_of(*a)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*b)) == Some(
            typ_of(*t),
        ) || res(&*old(s), typ_of(*b)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*a)) == Some(
            typ_of(*t),
        ),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean ==> mg_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        r.plain && r.clean ==> bnd_ok(&*old(s), &*final(s), Tgt::Ty(x), typ_of(*t), Rw::Empty)
            && lacks_grow(&*old(s), &*final(s)),
        r.plain && r.clean ==> forall|sg: Subst|
            #![trigger respects(sg, &*final(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> respects(
                sg,
                &*final(s),
            ),
        k.fragment() ==> excused(r),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && r.plain ==> frag_store(&*final(s)),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    proof {
        lemma_agree_self();
    }
    let fits = if variant {
        k.asks_only_eq()
    } else {
        k.fits_record()
    };
    if !fits {
        let blocked = if variant {
            k.refutes_eq_types()
        } else {
            k.refutes_record()
        };
        proof {
            lemma_good_refl(&s0);
            if lacks_kept(&s0) {
                lemma_kept_same_rows(&s0, &*s);
            }
            if blocked {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(
                    sg,
                    typ_of(*a),
                    typ_of(*b),
                ) by {
                    if unifies(sg, typ_of(*a), typ_of(*b)) {
                        lemma_sort_unify_false(
                            sg,
                            &s0,
                            typ_of(*a),
                            typ_of(*b),
                            x,
                            typ_of(*t),
                        );
                    }
                }
            }
        }
        out.escape(s, a, b);
        let ghost gap = if blocked || !k.fragment() {
            Gap::None
        } else {
            Gap::Ordered
        };
        return Run { clean: false, plain: false, refuted: blocked, unclaimed: false, gap: Ghost(gap) };
    }
    if !check_row(s, k, x, row, OCCURS_DEPTH, false) {
        let held = row_blocks(s, k, row, OCCURS_DEPTH);
        proof {
            lemma_good_refl(&s0);
            if lacks_kept(&s0) {
                lemma_kept_same_rows(&s0, &*s);
            }
            if held {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(
                    sg,
                    typ_of(*a),
                    typ_of(*b),
                ) by {
                    if unifies(sg, typ_of(*a), typ_of(*b)) {
                        lemma_row_blocks_false(
                            sg,
                            &s0,
                            typ_of(*a),
                            typ_of(*b),
                            x,
                            variant,
                            rw_of(*row),
                        );
                    }
                }
            }
        }
        out.escape(s, a, b);
        let ghost gap = if held {
            Gap::None
        } else {
            Gap::Open
        };
        return Run { clean: false, plain: false, refuted: held, unclaimed: false, gap: Ghost(gap) };
    }
    if !push_row(
        s,
        k,
        x,
        row,
        OCCURS_DEPTH,
    ) {
        proof {
            lemma_same_tables(&s0, &*s);
            if lacks_kept(&s0) {
                lemma_kept_same_rows(&s0, &*s);
            }
        }
        out.escape(s, a, b);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
    }
    let ghost s_p = *s;
    let _kx = s.kinds_of(&x);
    let _taken = s.take_kinds(&x);
    let ghost s_k = *s;
    let bound_ty = Rc::new(copy_ty(t));
    out.binding(s, x, &bound_ty);
    s.bind_ty(x, bound_ty);
    out.note_bound(x);
    proof {
        if in_fragment(&s0, typ_of(*a), typ_of(*b)) {
            let tt = if res(&s0, typ_of(*a)) == Some(Typ::Var(x)) {
                typ_of(*b)
            } else {
                typ_of(*a)
            };
            lemma_res_no_rec(&s0, tt);
            lemma_frag_kinds(&s_p, &s_k);
            s.lemma_row_at_follows_row_subst(&s_k);
            lemma_frag_bind(&s_k, s, x, typ_of(*t));
        }
    }
    proof {
        let ta = typ_of(*a);
        let tb = typ_of(*b);
        let var_first = res(&s0, ta) == Some(Typ::Var(x));
        let tx = if var_first { ta } else { tb };
        let tt = if var_first { tb } else { ta };
        let rw = rw_of(*row);
        let ks = s0.sort_at(x, u32::MAX);
        assert(ks == k.sort());
        assert(typ_of(*t) == row_typ(variant, rw));
        let (fs, e) = choose|fs: Seq<Typ>, e: Rw|
            tail_end(e) && entries(&s_p, rw, fs, e) && pushed(&s0, &s_p, ks, x, fs) && row_pushed(
                &s0,
                &s_p,
                ks,
                e,
            );
        lemma_same_tables(&s0, &s_p);
        lemma_entries_same(&s_p, &s0, rw, fs, e);
        assert(s_k.sort_at(x, u32::MAX) == Sort::Any) by {
            if _taken is None {
                assert(_kx is None);
            }
        }
        s_k.lemma_typ_at_follows_subst(&s0);
        s.lemma_row_at_follows_row_subst(&s0);
        assert(s.row_kinds == s_p.row_kinds);
        assert forall|v: u32| #![trigger rbound(s, v)] rbound(&s0, v) is Some implies rbound(
            s,
            v,
        ) == rbound(&s0, v) by {}
        lemma_res_stuck(&s0, tx, Typ::Var(x));
        lemma_bind_sound(&s0, s, tx, tt, x, typ_of(*t));
        if !var_first {
            lemma_sound_sym(s, tx, tt);
        }
        lemma_gives_of_sound(s, ea, ta, tb);
        assert forall|v: u32| #[trigger] rbound(s, v) == rbound(&s0, v) by {}
        assert(rebinds(&s0, s, x));
        lemma_rebinds_grows(&s0, s, x);
        lemma_lacks_same_grow(&s0, s);
        s0.lemma_lacks_at_follows_lacks(s);
        if lacks_kept(&s0) {
            lemma_kept_same_rows(&s0, &*s);
        }
        lemma_res_stuck(&s0, tt, typ_of(*t));
        assert forall|v: u32| v != x implies #[trigger] s.sort_at(v, u32::MAX) == s_p.sort_at(
            v,
            u32::MAX,
        ) by {
            s_k.lemma_sorts_follow_kinds(s, v, u32::MAX);
        }
        s_k.lemma_sorts_follow_kinds(s, x, u32::MAX);
        assert forall|v: u32| #[trigger] bound(&s_p, v) == bound(&s0, v) by {}
        lemma_fields_after(&s_p, s, ks, x, fs);
        lemma_entries_same(&s_p, s, rw, fs, e);
        assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
            s.row_sort_at(v, u32::MAX) == s_p.row_sort_at(v, u32::MAX) by {
            s_p.lemma_row_sorts_follow_row_kinds(s, v, u32::MAX);
        }
        assert forall|v: u32| #![trigger rbound(s, v)]
            rbound(s, v) is None implies finer(
            s.row_sort_at(v, u32::MAX),
            s0.row_sort_at(v, u32::MAX),
        ) by {
        }
        lemma_ssat_record(s, ks, variant, rw, fs, e);
        lemma_good_of_rec(&s0, s, x, typ_of(*t));
        if fin(&s0) {
            lemma_fin_bind(&s0, s, Tgt::Ty(x), typ_of(*t), Rw::Empty);
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies #[trigger] respects(sg, s) by {
            lemma_unify_var(sg, &s0, ta, tb, tx, tt, x, typ_of(*t), var_first);
            assert(apply(sg, typ_of(*t)) == row_typ(variant, apply_rw(sg, rw)));
            lemma_sorted_pushed(sg, &s0, &s_p, x, variant, rw, fs, e);
            assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
                exists|t: Typ|
                    kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()) by {
                if v == x {
                    lemma_kall_refl((sg.ty)(v));
                    lemma_sat_any(sg, (sg.ty)(v), Seq::empty());
                } else {
                    assert(s.sort_at(v, u32::MAX) == s_p.sort_at(v, u32::MAX));
                }
            }
            assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
                exists|r: Rw|
                    kr_all((sg.row)(v), r) && rsat_b(
                        sg,
                        s.row_sort_at(v, u32::MAX),
                        r,
                        Seq::empty(),
                    ) by {
                s_p.lemma_row_sorts_follow_row_kinds(s, v, u32::MAX);
            }
            lemma_respects_rwf(sg, &s0, s);
            assert forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
                bound(s, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
                if v != x {
                    assert(bound(s, v) == bound(&s0, v));
                }
            }
            assert forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
                rbound(s, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
                assert(rbound(s, v) == rbound(&s0, v));
            }
            assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
                s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
                lemma_rl_mono(&s0, s, (sg.row)(v), l);
            }
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies exists|sg2: Subst|
            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
            assert(respects(sg, &*s));
        }
        lemma_mg_bind_arm(&s0, s, ta, tb, tx, tt, x, typ_of(*t));
    }
    Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
}

/// `unify_plain` on `a` and `b`, which resolve to the functions `p` and `q`: the arguments pair
/// by pair, then the results.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
// `xs` and `ys` are `&Vec` because the requires equate them with the vectors inside `p` and `q`.
#[allow(unused_variables, clippy::too_many_arguments, clippy::ptr_arg)]
fn unify_funcs<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    p: &Ty,
    q: &Ty,
    xs: &Vec<Ty>,
    r: &std::sync::Arc<Ty>,
    ys: &Vec<Ty>,
    q2: &std::sync::Arc<Ty>,
    fuel: u32,
) -> (done: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        res(&*old(s), typ_of(*a)) == Some(typ_of(*p)),
        res(&*old(s), typ_of(*b)) == Some(typ_of(*q)),
        typ_below(typ_of(*p), old(s).limit()),
        typ_below(typ_of(*q), old(s).limit()),
        *p == Ty::Func(*xs, *r),
        *q == Ty::Func(*ys, *q2),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        done.plain ==> good(&*old(s), &*final(s)),
        done.plain && done.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        done.plain && !done.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !done.unclaimed && done.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && done.plain ==> fin(&*final(s)),
        done.plain && done.clean && xf_in(&*old(s), typ_of(*a), typ_of(*b)) ==> mg_out(
            &*old(s),
            &*final(s),
            typ_of(*a),
            typ_of(*b),
        ),
        excused(done),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> done.gap@ != Gap::Left,
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && done.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (tp, tq) = (typ_of(*a), typ_of(*b));
    proof {
        lemma_agree_self();
        lemma_good_refl(&s0);
        assert forall|sg: Subst| respects(sg, &s0) implies kall(
            apply(sg, tp),
            apply(sg, typ_of(*p)),
        ) && kall(apply(sg, tq), apply(sg, typ_of(*q))) by {
            lemma_apply_res(sg, &s0, tp, typ_of(*p));
            lemma_apply_res(sg, &s0, tq, typ_of(*q));
        }
    }
    if xs.len() != ys.len() {
        out.arity(s, p, q);
        proof {
            lemma_func_parts(*p, s0.limit());
            lemma_func_parts(*q, s0.limit());
            assert forall|sg: Subst| respects(sg, &s0) implies !unifies(sg, tp, tq) by {
                lemma_func_apply_len(sg, typ_of(*p), typ_of(*q));
                lemma_kall_via(
                    apply(sg, tp),
                    apply(sg, tq),
                    apply(sg, typ_of(*p)),
                    apply(sg, typ_of(*q)),
                );
            }
        }
        return Run { clean: false, plain: true, refuted: true, unclaimed: false, gap: Ghost(Gap::None) };
    }
    let n = xs.len();
    let mut i: usize = 0;
    let mut run = Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
    proof {
        lemma_func_parts(*p, s0.limit());
        lemma_func_parts(*q, s0.limit());
        assert(*p == Ty::Func(*xs, *r));
        assert(*q == Ty::Func(*ys, *q2));
        lemma_mg_mid_start(&s0, tp, tq);
        if in_fragment(&s0, tp, tq) {
            lemma_res_no_rec(&s0, tp);
            lemma_res_no_rec(&s0, tq);
        }
    }
    while i < n
        invariant
            fuel > 0,
            n == xs@.len(),
            n == ys@.len(),
            i <= n,
            s.wf(),
            s.now(),
            s.limit() >= s0.limit(),
            lacks_kept(&s0) ==> lacks_kept(s),
            run.plain ==> good(&s0, s),
            fin(&s0) && run.plain ==> fin(s),
            s0.wf(),
            excused(run),
            in_fragment(&s0, tp, tq) ==> no_rec(typ_of(*p)) && no_rec(typ_of(*q)),
            in_fragment(&s0, tp, tq) && run.plain ==> frag_store(s),
            in_fragment(&s0, tp, tq) ==> run.gap@ != Gap::Left,
            run.plain && run.clean && xf_in(&s0, tp, tq) ==> mg_mid(&s0, s, tp, tq) && xf_keeps(
                &s0,
                s,
            ),
            res(&s0, tp) == Some(typ_of(*p)),
            res(&s0, tq) == Some(typ_of(*q)),
            run.plain && !run.unclaimed ==> forall|sg: Subst|
                #![trigger respects(sg, &s0)]
                respects(sg, &s0) && unifies(sg, tp, tq) ==> exists|sg2: Subst|
                    #[trigger] respects(sg2, s) && agree(sg, sg2, s0.limit()),
            !run.unclaimed && run.refuted ==> forall|sg: Subst|
                #![trigger respects(sg, &s0)]
                respects(sg, &s0) ==> !unifies(sg, tp, tq),
            run.plain && run.clean ==> forall|sf: Store, n: nat|
                #![trigger hyp(&sf, ea, n)]
                extends(s, &sf) && hyp(&sf, ea, n) ==> (forall|j: int|
                    0 <= j < i ==> #[trigger] eqv(
                        &sf,
                        typ_of(ys@[j]),
                        typ_of(xs@[j]),
                        n,
                    )) && hyp(&sf, out.assumed(), n),
            *p == Ty::Func(*xs, *r),
            *q == Ty::Func(*ys, *q2),
            typ_below(typ_of(*p), s0.limit()),
            typ_below(typ_of(*q), s0.limit()),
        decreases n - i,
    {
        let ghost s_prev = *s;
        proof {
            lemma_func_parts(*p, s0.limit());
            lemma_func_parts(*q, s0.limit());
            assert(p->Func_0@ == xs@);
            assert(q->Func_0@ == ys@);
            let ii = i as int;
            assert(args_of(*p, n as nat)[ii] == typ_of(p->Func_0@[ii]));
            assert(args_of(*q, n as nat)[ii] == typ_of(q->Func_0@[ii]));
            assert(typ_below(typ_of(ys@[ii]), s0.limit()));
            assert(typ_below(typ_of(xs@[ii]), s0.limit()));
            lemma_typ_below_mono(typ_of(ys@[i as int]), s0.limit(), s.limit());
            lemma_typ_below_mono(typ_of(xs@[i as int]), s0.limit(), s.limit());
            if run.plain && run.clean && xf_in(&s0, tp, tq) {
                lemma_mg_func_sub(&s0, s, tp, tq, *p, *q, ii);
            }
        }
        let ghost e_prev = out.assumed();
        proof {
            if in_fragment(&s0, tp, tq) {
                let ii = i as int;
                lemma_func_parts(*p, s0.limit());
                lemma_func_parts(*q, s0.limit());
                let pa = args_of(*p, p->Func_0@.len());
                let qa = args_of(*q, q->Func_0@.len());
                assert(0 <= ii < pa.len() && 0 <= ii < qa.len());
                lemma_no_rec_arg(typ_of(*p), ii);
                lemma_no_rec_arg(typ_of(*q), ii);
                assert(pa[ii] == typ_of(xs@[ii]));
                assert(qa[ii] == typ_of(ys@[ii]));
            }
        }
        let c = unify_plain(s, out, &ys[i], &xs[i], fuel - 1);
        proof {
            if run.plain && run.clean && c.plain && c.clean && xf_in(&s0, tp, tq) {
                lemma_good_trans(&s0, &s_prev, s);
                lemma_mg_func_step(&s0, &s_prev, s, tp, tq, *p, *q, i as int);
            }
        }
        proof {
            if run.plain && c.plain {
                lemma_good_trans(&s0, &s_prev, s);
                if run.clean && c.clean {
                    assert forall|sf: Store, n: nat|
                        extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies (forall|
                            j: int,
                        |
                            0 <= j < i + 1 ==> #[trigger] eqv(
                                &sf,
                                typ_of(ys@[j]),
                                typ_of(xs@[j]),
                                n,
                            )) && hyp(&sf, out.assumed(), n) by {
                        lemma_extends_trans(&s_prev, s, &sf);
                        lemma_gives_use(
                            s,
                            &sf,
                            e_prev,
                            out.assumed(),
                            typ_of(ys@[i as int]),
                            typ_of(xs@[i as int]),
                            n,
                        );
                    }
                }
            }
        }
        proof {
            if run.plain && !run.unclaimed && !c.unclaimed {
                if c.plain {
                assert forall|sg: Subst|
                    respects(sg, &s0) && unifies(sg, tp, tq) implies exists|sg2: Subst|
                    #[trigger] respects(sg2, s) && agree(sg, sg2, s0.limit()) by {
                    lemma_func_unifies(sg, &s0, tp, tq, *p, *q);
                    assert(unifies(sg, typ_of(ys@[i as int]), typ_of(xs@[i as int])));
                    let sg1 = choose|sg1: Subst|
                        respects(sg1, &s_prev) && agree(sg, sg1, s0.limit());
                    lemma_apply_agree(sg, sg1, s0.limit(), typ_of(ys@[i as int]));
                    lemma_apply_agree(sg, sg1, s0.limit(), typ_of(xs@[i as int]));
                    assert(unifies(sg1, typ_of(ys@[i as int]), typ_of(xs@[i as int])));
                    let sg3 = choose|sg3: Subst|
                        respects(sg3, s) && agree(sg1, sg3, s_prev.limit());
                    lemma_agree_trans(
                        sg,
                        sg1,
                        sg3,
                        s0.limit(),
                        s_prev.limit(),
                        s0.limit(),
                    );
                }
                }
                if c.refuted {
                    assert forall|sg: Subst| respects(sg, &s0) implies !unifies(
                        sg,
                        tp,
                        tq,
                    ) by {
                        if unifies(sg, tp, tq) {
                            lemma_func_unifies(sg, &s0, tp, tq, *p, *q);
                            assert(unifies(
                                sg,
                                typ_of(ys@[i as int]),
                                typ_of(xs@[i as int]),
                            ));
                            let sg1 = choose|sg1: Subst|
                                respects(sg1, &s_prev) && agree(sg, sg1, s0.limit());
                            lemma_apply_agree(
                                sg,
                                sg1,
                                s0.limit(),
                                typ_of(ys@[i as int]),
                            );
                            lemma_apply_agree(
                                sg,
                                sg1,
                                s0.limit(),
                                typ_of(xs@[i as int]),
                            );
                            assert(unifies(
                                sg1,
                                typ_of(ys@[i as int]),
                                typ_of(xs@[i as int]),
                            ));
                        }
                    }
                }
            }
        }
        run = Run {
            clean: run.clean && c.clean,
            plain: run.plain && c.plain,
            refuted: run.refuted || (run.plain && c.refuted),
            unclaimed: run.unclaimed || (run.plain && c.unclaimed),
            gap: Ghost(
                if !run.plain {
                    run.gap@
                } else {
                    gap_after(run.unclaimed, c)
                },
            ),
        };
        i += 1;
    }
    let ghost s_prev = *s;
    proof {
        lemma_func_parts(*p, s0.limit());
        lemma_func_parts(*q, s0.limit());
        lemma_typ_below_mono(ret_typ(*p), s0.limit(), s.limit());
        lemma_typ_below_mono(ret_typ(*q), s0.limit(), s.limit());
        if run.plain && run.clean && xf_in(&s0, tp, tq) {
            lemma_mg_func_sub(&s0, s, tp, tq, *p, *q, n as int);
        }
    }
    let ghost e_prev = out.assumed();
    proof {
        if in_fragment(&s0, tp, tq) {
            assert(no_rec(ret_typ(*p)));
            assert(no_rec(ret_typ(*q)));
        }
    }
    let c = unify_plain(s, out, r, q2, fuel - 1);
    proof {
        if run.plain && run.clean && c.plain && c.clean && xf_in(&s0, tp, tq) {
            lemma_good_trans(&s0, &s_prev, s);
            lemma_mg_func_step(&s0, &s_prev, s, tp, tq, *p, *q, n as int);
            lemma_mg_mid_done(&s0, s, tp, tq);
        }
    }
    proof {
        if run.plain && c.plain {
            lemma_good_trans(&s0, &s_prev, s);
            if run.clean && c.clean {
                let xt = args_of(*p, n as nat);
                let yt = args_of(*q, n as nat);
                assert(typ_of(*p) == Typ::Func(xt, Box::new(ret_typ(*p))));
                assert(typ_of(*q) == Typ::Func(yt, Box::new(ret_typ(*q))));
                assert forall|sf: Store, m: nat|
                    extends(s, &sf) && #[trigger] hyp(&sf, ea, m) implies eqv(
                    &sf,
                    typ_of(*a),
                    typ_of(*b),
                    m,
                ) && hyp(&sf, out.assumed(), m) by {
                    lemma_extends_trans(&s_prev, s, &sf);
                    lemma_extends_trans(&s0, s, &sf);
                    lemma_gives_use(
                        s,
                        &sf,
                        e_prev,
                        out.assumed(),
                        ret_typ(*p),
                        ret_typ(*q),
                        m,
                    );
                    if m > 0 {
                        let k = (m - 1) as nat;
                        lemma_hyp_mono(&sf, ea, k);
                        lemma_gives_use(
                            s,
                            &sf,
                            e_prev,
                            out.assumed(),
                            ret_typ(*p),
                            ret_typ(*q),
                            k,
                        );
                        lemma_res_ext(&s0, &sf, tp, typ_of(*p));
                        lemma_res_ext(&s0, &sf, tq, typ_of(*q));
                        lemma_res_of_stuck(&sf, typ_of(*p));
                        lemma_res_of_stuck(&sf, typ_of(*q));
                        assert forall|j: int|
                            0 <= j < xt.len() implies #[trigger] eqv(
                            &sf,
                            yt[j],
                            xt[j],
                            k,
                        ) by {
                            assert(yt[j] == typ_of(ys@[j]));
                            assert(xt[j] == typ_of(xs@[j]));
                        }
                        lemma_eqv_func_at(
                            &sf,
                            tp,
                            tq,
                            xt,
                            Box::new(ret_typ(*p)),
                            yt,
                            Box::new(ret_typ(*q)),
                            m,
                        );
                    }
                }
            }
        }
    }
    proof {
        if run.plain && !run.unclaimed && !c.unclaimed {
            if c.plain {
            assert forall|sg: Subst|
                respects(sg, &s0) && unifies(sg, tp, tq) implies exists|sg2: Subst|
                #[trigger] respects(sg2, s) && agree(sg, sg2, s0.limit()) by {
                lemma_func_unifies(sg, &s0, tp, tq, *p, *q);
                let sg1 = choose|sg1: Subst|
                    respects(sg1, &s_prev) && agree(sg, sg1, s0.limit());
                lemma_apply_agree(sg, sg1, s0.limit(), ret_typ(*p));
                lemma_apply_agree(sg, sg1, s0.limit(), ret_typ(*q));
                assert(unifies(sg1, ret_typ(*p), ret_typ(*q)));
                let sg3 = choose|sg3: Subst|
                    respects(sg3, s) && agree(sg1, sg3, s_prev.limit());
                lemma_agree_trans(
                    sg,
                    sg1,
                    sg3,
                    s0.limit(),
                    s_prev.limit(),
                    s0.limit(),
                );
            }
            }
            if c.refuted {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(
                    sg,
                    tp,
                    tq,
                ) by {
                    if unifies(sg, tp, tq) {
                        lemma_func_unifies(sg, &s0, tp, tq, *p, *q);
                        let sg1 = choose|sg1: Subst|
                            respects(sg1, &s_prev) && agree(sg, sg1, s0.limit());
                        lemma_apply_agree(sg, sg1, s0.limit(), ret_typ(*p));
                        lemma_apply_agree(sg, sg1, s0.limit(), ret_typ(*q));
                        assert(unifies(sg1, ret_typ(*p), ret_typ(*q)));
                    }
                }
            }
        }
    }
    Run {
        clean: run.clean && c.clean,
        plain: run.plain && c.plain,
        refuted: run.refuted || (run.plain && c.refuted),
        unclaimed: run.unclaimed || (run.plain && c.unclaimed),
        gap: Ghost(
            if !run.plain {
                run.gap@
            } else {
                gap_after(run.unclaimed, c)
            },
        ),
    }
}

/// `unify_plain` on `a` and `b`, which resolve to `p` and `q`, at least one of them recursive:
/// the pair is assumed equal while their unfoldings are unified.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
#[allow(unused_variables, clippy::too_many_arguments)]
fn unify_rec<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    p: &Ty,
    q: &Ty,
    fuel: u32,
) -> (done: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        res(&*old(s), typ_of(*a)) == Some(typ_of(*p)),
        res(&*old(s), typ_of(*b)) == Some(typ_of(*q)),
        typ_below(typ_of(*p), old(s).limit()),
        typ_below(typ_of(*q), old(s).limit()),
        *p is Rec || *q is Rec,
        !(*p is Var) && !(*q is Var),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        done.plain ==> good(&*old(s), &*final(s)),
        done.plain && done.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        done.plain && !done.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !done.unclaimed && done.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && done.plain ==> fin(&*final(s)),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> excused(done),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> done.gap@ != Gap::Left,
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && done.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (tp, tq) = (typ_of(*a), typ_of(*b));
    proof {
        if in_fragment(&s0, tp, tq) {
            lemma_res_no_rec(&s0, tp);
            lemma_res_no_rec(&s0, tq);
        }
        assert(!in_fragment(&s0, tp, tq));
    }
    proof {
        lemma_agree_self();
        lemma_good_refl(&s0);
        assert forall|sg: Subst| respects(sg, &s0) implies kall(
            apply(sg, tp),
            apply(sg, typ_of(*p)),
        ) && kall(apply(sg, tq), apply(sg, typ_of(*q))) by {
            lemma_apply_res(sg, &s0, tp, typ_of(*p));
            lemma_apply_res(sg, &s0, tq, typ_of(*q));
        }
    }
    match out.assume(p, q) {
        Assume::Same => {
            proof {
                assert(typ_of(*p) == typ_of(*q));
                lemma_sound_of_res_eq(&s0, tp, tq);
                lemma_gives_of_sound(&s0, ea, tp, tq);
                lemma_good_refl(&s0);
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) }
        },
        Assume::TooMany => {
            out.too_complex(s);
            proof {
                lemma_good_refl(&s0);
            }
            Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) }
        },
        Assume::Hit => {
            proof {
                lemma_good_refl(&s0);
                let pair = (typ_of(*p), typ_of(*q));
                assert(ea.contains(pair));
                assert forall|sf: Store, n: nat|
                    extends(&s0, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv(
                    &sf,
                    tp,
                    tq,
                    n,
                ) && hyp(&sf, ea, n) by {
                    reveal_with_fuel(eqv, 2);
                    assert(eqv(&sf, pair.0, pair.1, n));
                    if n > 0 {
                        lemma_res_ext(&s0, &sf, tp, typ_of(*p));
                        lemma_res_ext(&s0, &sf, tq, typ_of(*q));
                        lemma_res_stuck(&s0, tp, typ_of(*p));
                        lemma_res_stuck(&s0, tq, typ_of(*q));
                        lemma_res_of_stuck(&sf, typ_of(*p));
                        lemma_res_of_stuck(&sf, typ_of(*q));
                    }
                }
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) }
        },
        Assume::New => {
            if !out.within_budget(s, p) || !out.within_budget(s, q) {
                out.too_complex(s);
                proof {
                    lemma_good_refl(&s0);
                }
                return Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) };
            }
            let pu = unfold_head(p);
            let qu = unfold_head(q);
            proof {
                lemma_open_head_below(typ_of(*p), s0.limit());
                lemma_open_head_below(typ_of(*q), s0.limit());
                assert(*s == s0);
            }
            let c = unify_plain(s, out, &pu, &qu, fuel - 1);
            proof {
                if c.plain && c.clean {
                    let hp = typ_of(*p);
                    let hq = typ_of(*q);
                    lemma_res_stuck(&s0, tp, hp);
                    lemma_res_stuck(&s0, tq, hq);
                    assert forall|sf: Store, n: nat|
                        extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv(
                        &sf,
                        tp,
                        tq,
                        n,
                    ) && hyp(&sf, out.assumed(), n) by {
                        lemma_extends_trans(&s0, s, &sf);
                        lemma_res_ext(&s0, &sf, tp, hp);
                        lemma_res_ext(&s0, &sf, tq, hq);
                        lemma_res_of_stuck(&sf, hp);
                        lemma_res_of_stuck(&sf, hq);
                        assert forall|m: nat|
                            #![trigger hyp(&sf, ea.insert((hp, hq)), m)]
                            hyp(&sf, ea.insert((hp, hq)), m) implies eqv(
                            &sf,
                            open_head(hp),
                            open_head(hq),
                            m,
                        ) && hyp(&sf, out.assumed(), m) by {
                            lemma_gives_use(
                                s,
                                &sf,
                                ea.insert((hp, hq)),
                                out.assumed(),
                                typ_of(pu),
                                typ_of(qu),
                                m,
                            );
                        }
                        lemma_rec_levels(&sf, ea, out.assumed(), hp, hq, n);
                        assert(hyp(&sf, ea.insert((hp, hq)), n)) by {
                            assert forall|pr: (Typ, Typ)|
                                #[trigger] ea.insert((hp, hq)).contains(pr) implies eqv(
                                &sf,
                                pr.0,
                                pr.1,
                                n,
                            ) by {
                                if pr != (hp, hq) {
                                    assert(ea.contains(pr));
                                }
                            }
                        }
                        lemma_gives_use(
                            s,
                            &sf,
                            ea.insert((hp, hq)),
                            out.assumed(),
                            typ_of(pu),
                            typ_of(qu),
                            n,
                        );
                        reveal_with_fuel(eqv, 2);
                    }
                }
            }
            Run { clean: c.clean, plain: c.plain, refuted: c.refuted, unclaimed: true, gap: Ghost(Gap::None) }
        },
    }
}

/// Binds `x` to `t`, which carries no kinds a record would need, once `x` is known not to occur
/// in `t`: `x`'s kinds pass to `t`, or the pair goes to the old code when they cannot.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
fn bind_var<O: Outside>(s: &mut Store, out: &mut O, a: &Ty, b: &Ty, x: TypeVar, t: &Ty) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
        typ_below(typ_of(*t), old(s).limit()),
        x < old(s).limit(),
        occ_free(&*old(s), Tgt::Ty(x), typ_of(*t)),
        res(&*old(s), typ_of(*a)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*b)) == Some(
            typ_of(*t),
        ) || res(&*old(s), typ_of(*b)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*a)) == Some(
            typ_of(*t),
        ),
        bind_only(&*old(s), x, typ_of(*t)),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean ==> mg_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        *t == Ty::Float && float_ok(&*old(s), x) ==> r.plain && r.clean && !r.unclaimed,
        r.plain && r.clean ==> bnd_ok(&*old(s), &*final(s), Tgt::Ty(x), typ_of(*t), Rw::Empty)
            && lacks_grow(&*old(s), &*final(s)) && kind_step(
            &*old(s),
            &*final(s),
            x,
            ty_var(*t),
        ),
        r.plain && r.clean ==> forall|sg: Subst|
            #![trigger respects(sg, &*final(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> respects(
                sg,
                &*final(s),
            ),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> excused(r),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && r.plain ==> frag_store(&*final(s)),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (ta, tb) = (typ_of(*a), typ_of(*b));
    let ghost x_first = res(&s0, ta) == Some(Typ::Var(x)) && res(&s0, tb) == Some(typ_of(*t));
    let ghost (tx, tt) = if x_first { (ta, tb) } else { (tb, ta) };
    proof {
        lemma_agree_self();
    }
    if !push_kinds(s, x, t) {
        let blocked = kinds_block(s, &x, t);
        proof {
            assert(res(&s0, tx) == Some(Typ::Var(x)));
            assert(res(&s0, tt) == Some(typ_of(*t)));
            assert(tx == typ_of(*a) || tx == typ_of(*b));
            assert(tt == typ_of(*a) || tt == typ_of(*b));
            assert(*s == s0);
            if blocked {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(
                    sg,
                    typ_of(*a),
                    typ_of(*b),
                ) by {
                    if unifies(sg, typ_of(*a), typ_of(*b)) {
                        lemma_sort_unify_false(
                            sg,
                            &s0,
                            typ_of(*a),
                            typ_of(*b),
                            x,
                            typ_of(*t),
                        );
                    }
                }
            }
        }
        out.escape(s, a, b);
        let ghost kx = s0.kinds.reading_at(x, u32::MAX);
        let ghost outside = !frag_kinds(&s0, x) || (ty_var(*t) is Some && !frag_kinds(
            &s0,
            ty_var(*t)->Some_0,
        ));
        let ghost gap = if blocked || outside {
            Gap::None
        } else if kx is Some && ordered_refuses_ty(kx->Some_0, typ_of(*t)) {
            Gap::Ordered
        } else {
            Gap::Left
        };
        proof {
            if gap == Gap::Left && in_fragment(&s0, ta, tb) {
                lemma_res_no_rec(&s0, tt);
                lemma_res_stuck(&s0, tx, Typ::Var(x));
                lemma_res_of_stuck(&s0, Typ::Var(x));
                assert(reads(&s0, typ_of(*t), typ_of(*t), 0nat));
                if typ_of(*t) == Typ::Var(x) {
                    assert(leaf_free(typ_of(*t), Tgt::Ty(x)));
                }
                assert(push_refused(&s0, x, typ_of(*t)));
                assert(false);
            }
        }
        return Run { clean: false, plain: false, refuted: blocked, unclaimed: false, gap: Ghost(gap) };
    }
    let ghost ytgt: Option<u32> = ty_var(*t);
    proof {
        assert(s.subst == s0.subst);
        assert(s.row_subst == s0.row_subst);
        assert(s.lacks == s0.lacks);
    }
    let ghost s_k = *s;
    let bound_ty = Rc::new(copy_ty(t));
    out.binding(s, x, &bound_ty);
    s.bind_ty(x, bound_ty);
    out.note_bound(x);
    proof {
        if in_fragment(&s0, ta, tb) {
            lemma_res_no_rec(&s0, tt);
            s.lemma_row_at_follows_row_subst(&s_k);
            lemma_frag_bind(&s_k, s, x, typ_of(*t));
        }
    }
    proof {
        s_k.lemma_typ_at_follows_subst(&s0);
        s.lemma_row_at_follows_row_subst(&s0);
        assert forall|v: u32| #![trigger rbound(s, v)] rbound(&s0, v) is Some implies rbound(
            s,
            v,
        ) == rbound(&s0, v) by {}
        lemma_bind_sound(&s0, s, tx, tt, x, typ_of(*t));
        if !x_first {
            lemma_sound_sym(s, tx, tt);
        }
        lemma_gives_of_sound(s, ea, typ_of(*a), typ_of(*b));
        s.lemma_row_at_follows_row_subst(&s0);
        assert forall|v: u32| #[trigger] rbound(s, v) == rbound(&s0, v) by {}
        assert(rebinds(&s0, s, x));
        lemma_rebinds_grows(&s0, s, x);
        lemma_lacks_same_grow(&s0, s);
        s0.lemma_lacks_at_follows_lacks(s);
        if lacks_kept(&s0) {
            lemma_kept_same_rows(&s0, &*s);
        }
        lemma_kind_step_keeps(&s0, &s_k, s, x, ytgt);
        lemma_res_stuck(&s0, tt, typ_of(*t));
        lemma_ssat_step(&s0, s, x, ytgt, typ_of(*t));
        lemma_good_of_step(&s0, s, x, ytgt, typ_of(*t));
        if fin(&s0) {
            lemma_fin_bind(&s0, s, Tgt::Ty(x), typ_of(*t), Rw::Empty);
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, typ_of(*a), typ_of(*b)) implies #[trigger] respects(
            sg,
            s,
        ) by {
            lemma_unify_var(
                sg,
                &s0,
                typ_of(*a),
                typ_of(*b),
                tx,
                tt,
                x,
                typ_of(*t),
                x_first,
            );
            if let Some(w) = ytgt {
                assert(typ_of(*t) == Typ::Var(w));
                assert(apply(sg, Typ::Var(w)) == (sg.ty)(w));
                lemma_kall_sym((sg.ty)(x), (sg.ty)(w));
            }
            lemma_sorted_step(sg, &s0, s, x, ytgt);
            lemma_respects_rwf(sg, &s0, s);
            assert forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
                bound(s, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
                if v != x {
                    assert(bound(s, v) == bound(&s0, v));
                }
            }
            assert forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
                rbound(s, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
                assert(rbound(s, v) == rbound(&s0, v));
            }
            assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
                s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
                lemma_rl_mono(&s0, s, (sg.row)(v), l);
            }
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, typ_of(*a), typ_of(*b)) implies exists|
            sg2: Subst,
        | #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
            assert(respects(sg, &*s));
        }
        lemma_mg_bind_arm(&s0, s, ta, tb, tx, tt, x, typ_of(*t));
    }
    Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
}

/// `Literal` and `Quot` are satisfied together only by `Float`: an image related to a type of
/// each sort is related to `Float`.
proof fn lemma_literal_quot_float(sg: Subst, u: Typ, tl: Typ, tq: Typ)
    requires
        kall(u, tl),
        kall(u, tq),
        sat_b(sg, Sort::Literal, tl, Seq::empty()),
        sat_b(sg, Sort::Quot, tq, Seq::empty()),
    ensures
        kall(u, Typ::Float),
{
    lemma_kall_sym(u, tl);
    lemma_kall_trans(tl, u, tq);
    if tl != tq {
        lemma_kall_clash(tl, tq);
    }
}

/// A substitution that respects the store and unifies a `Quot` variable `q` with a `Literal`
/// variable `l` gives both an image related to `Float`.
proof fn lemma_join_float(sg: Subst, s0: &Store, a: Typ, b: Typ, q: u32, l: u32)
    requires
        respects(sg, s0),
        unifies(sg, a, b),
        res(s0, a) == Some(Typ::Var(q)) && res(s0, b) == Some(Typ::Var(l)) || res(s0, a) == Some(
            Typ::Var(l),
        ) && res(s0, b) == Some(Typ::Var(q)),
        s0.sort_at(q, u32::MAX) == Sort::Quot,
        s0.sort_at(l, u32::MAX) == Sort::Literal,
    ensures
        kall((sg.ty)(q), Typ::Float),
        kall((sg.ty)(l), Typ::Float),
{
    let (tq0, tl0) = if res(s0, a) == Some(Typ::Var(q)) && res(s0, b) == Some(Typ::Var(l)) {
        (a, b)
    } else {
        (b, a)
    };
    lemma_apply_res(sg, s0, tq0, Typ::Var(q));
    lemma_apply_res(sg, s0, tl0, Typ::Var(l));
    assert(kall(apply(sg, tq0), apply(sg, tl0))) by {
        if tq0 != a {
            lemma_kall_sym(apply(sg, a), apply(sg, b));
        }
    }
    lemma_kall_sym(apply(sg, tq0), (sg.ty)(q));
    lemma_kall_trans((sg.ty)(q), apply(sg, tq0), apply(sg, tl0));
    lemma_kall_trans((sg.ty)(q), apply(sg, tl0), (sg.ty)(l));
    assert(s0.sort_at(q, u32::MAX) == Sort::Quot);
    assert(s0.sort_at(l, u32::MAX) == Sort::Literal);
    let tq = choose|t: Typ|
        kall((sg.ty)(q), t) && sat_b(sg, s0.sort_at(q, u32::MAX), t, Seq::empty());
    let tl = choose|t: Typ|
        kall((sg.ty)(l), t) && sat_b(sg, s0.sort_at(l, u32::MAX), t, Seq::empty());
    lemma_kall_trans((sg.ty)(q), (sg.ty)(l), tl);
    lemma_literal_quot_float(sg, (sg.ty)(q), tl, tq);
    lemma_kall_sym((sg.ty)(q), (sg.ty)(l));
    lemma_kall_trans((sg.ty)(l), (sg.ty)(q), Typ::Float);
}

/// Step 2 of `bind_join`: `sg` is its own witness, and carries across both binds.
proof fn lemma_mg_join_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    fs: Set<u32>,
    sg: Subst,
    a: Typ,
    b: Typ,
    q: u32,
    l: u32,
)
    requires
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        s0.limit() <= s1.limit(),
        res(s0, a) == Some(Typ::Var(q)) && res(s0, b) == Some(Typ::Var(l)) || res(s0, a) == Some(
            Typ::Var(l),
        ) && res(s0, b) == Some(Typ::Var(q)),
        flag_disc(s0, fs, a, b),
        bnd_ok(s0, s1, Tgt::Ty(q), Typ::Float, Rw::Empty),
        bnd_ok(s1, s2, Tgt::Ty(l), Typ::Float, Rw::Empty),
        lacks_grow(s0, s1),
        lacks_grow(s1, s2),
        respects(sg, s1),
        respects(sg, s2),
    ensures
        mg_step(s0, s2, fs, sg, a, b),
{
    reveal(mg_step);
    lemma_res_stuck(s0, a, res(s0, a)->Some_0);
    lemma_res_stuck(s0, b, res(s0, b)->Some_0);
    lemma_res_of_stuck(s0, Typ::Var(q));
    lemma_res_of_stuck(s0, Typ::Var(l));
    lemma_full_res_eq(s0, a, res(s0, a)->Some_0);
    lemma_full_res_eq(s0, b, res(s0, b)->Some_0);
    lemma_full_leaf(s0, Typ::Var(q));
    lemma_full_leaf(s0, Typ::Var(l));
    assert(!fs.contains(q) && !fs.contains(l));
    lemma_full_leaf(s0, Typ::Float);
    lemma_full_leaf(s1, Typ::Float);
    lemma_carries_bind(s0, s1, fs, sg, s0.limit(), q, Typ::Float);
    lemma_carries_bind(s1, s2, fs, sg, s1.limit(), l, Typ::Float);
    lemma_carries_trans(s0, s1, s2, fs, fs, fs, sg, sg, sg, s0.limit(), s1.limit());
    lemma_re_choice_empty(s0, sg, a, b);
    lemma_agree_refl(sg, s0.limit());
    assert(re_choice(s0, sg, sg, a, b) && respects(sg, s2) && carries(
        s0,
        s2,
        fs,
        fs,
        sg,
        sg,
        s0.limit(),
    ));
}

/// The `Quot` and the `Literal` variable, in that order, when `x` and the variable `t` meet at
/// `Float`.
fn float_join(s: &Store, x: TypeVar, t: &Ty) -> (r: Option<(TypeVar, TypeVar)>)
    requires
        s.wf(),
        s.now(),
    ensures
        match r {
            Some((q, l)) => {
                &&& q != l
                &&& q == x && *t == Ty::Var(l) || l == x && *t == Ty::Var(q)
                &&& float_ok(s, q)
                &&& s.sort_at(q, u32::MAX) == Sort::Quot
                &&& s.sort_at(l, u32::MAX) == Sort::Literal
            },
            None => no_float_meet(s, x, typ_of(*t)),
        },
{
    match (t, s.kinds_of(&x)) {
        (Ty::Var(y), Some(k)) if *y != x && k.meet_at_float(s.kinds_of(y)) => {
            if k.has_literal_sort() {
                Some((*y, x))
            } else {
                Some((x, *y))
            }
        },
        _ => None,
    }
}

/// Binds a `Quot` variable `q` and a `Literal` variable `l`, which `a` and `b` read as, to
/// `Float`, the one type that satisfies both sorts. `q` goes first: the sort `Literal` that `l`
/// still has afterwards is what shows its kinds accept `Float`.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
#[allow(unused_variables)]
fn bind_join<O: Outside>(s: &mut Store, out: &mut O, a: &Ty, b: &Ty, q: TypeVar, l: TypeVar) -> (r:
    Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
        q < old(s).limit(),
        l < old(s).limit(),
        q != l,
        res(&*old(s), typ_of(*a)) == Some(Typ::Var(q)) && res(&*old(s), typ_of(*b)) == Some(
            Typ::Var(l),
        ) || res(&*old(s), typ_of(*a)) == Some(Typ::Var(l)) && res(&*old(s), typ_of(*b)) == Some(
            Typ::Var(q),
        ),
        float_ok(&*old(s), q),
        old(s).sort_at(q, u32::MAX) == Sort::Quot,
        old(s).sort_at(l, u32::MAX) == Sort::Literal,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain && r.clean && !r.unclaimed && !r.refuted,
        good(&*old(s), &*final(s)),
        gives(&*final(s), old(out).assumed(), final(out).assumed(), typ_of(*a), typ_of(*b)),
        forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) ==> fin(&*final(s)),
        mg_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        excused(r),
        frag_store(&*old(s)) && r.plain ==> frag_store(&*final(s)),
        r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (ta, tb) = (typ_of(*a), typ_of(*b));
    proof {
        lemma_agree_self();
        lemma_res_stuck(&s0, ta, res(&s0, ta)->Some_0);
        lemma_res_stuck(&s0, tb, res(&s0, tb)->Some_0);
        lemma_res_of_stuck(&s0, Typ::Var(q));
        lemma_res_of_stuck(&s0, Typ::Float);
        lemma_occ_free_const(&s0, Tgt::Ty(q), Typ::Float);
    }
    let vq = Ty::Var(q);
    let vl = Ty::Var(l);
    let r1 = bind_var(s, out, &vq, &Ty::Float, q, &Ty::Float);
    let ghost s1 = *s;
    let ghost ea1 = out.assumed();
    proof {
        assert(bound(&s1, l) is None);
        assert(finer(s1.sort_at(l, u32::MAX), s0.sort_at(l, u32::MAX)));
        s1.lemma_literal_not_app(l);
        lemma_res_of_stuck(&s1, Typ::Var(l));
        lemma_res_of_stuck(&s1, Typ::Float);
        lemma_occ_free_const(&s1, Tgt::Ty(l), Typ::Float);
    }
    let r2 = bind_var(s, out, &vl, &Ty::Float, l, &Ty::Float);
    proof {
        let s2 = *s;
        let ea2 = out.assumed();
        lemma_good_trans(&s0, &s1, &s2);
        lemma_extends_trans(&s0, &s1, &s2);
        assert(bound(&s2, q) == Some(Typ::Float));
        assert(bound(&s2, l) == Some(Typ::Float));
        lemma_res_of_stuck(&s2, Typ::Float);
        lemma_res_step(&s2, q, Typ::Float);
        lemma_res_step(&s2, l, Typ::Float);
        lemma_res_ext(&s0, &s2, ta, res(&s0, ta)->Some_0);
        lemma_res_ext(&s0, &s2, tb, res(&s0, tb)->Some_0);
        lemma_sound_of_res_eq(&s2, ta, tb);
        assert forall|sf: Store, n: nat|
            #![trigger hyp(&sf, ea, n)]
            extends(&s2, &sf) && hyp(&sf, ea, n) implies eqv(&sf, ta, tb, n) && hyp(
            &sf,
            ea2,
            n,
        ) by {
            lemma_eqv_ext(&s2, &sf, ta, tb, n);
            lemma_extends_trans(&s1, &s2, &sf);
            assert(hyp(&sf, ea1, n));
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies #[trigger] respects(sg, &s2) by {
            lemma_join_float(sg, &s0, ta, tb, q, l);
            assert(respects(sg, &s1));
        }
        assert forall|sg: Subst|
            #![trigger respects(sg, &s0)]
            respects(sg, &s0) && unifies(sg, ta, tb) implies exists|sg2: Subst|
                #[trigger] respects(sg2, &s2) && agree(sg, sg2, s0.limit()) by {
            assert(respects(sg, &s2));
        }
        reveal(mg_out);
        reveal(mg_call);
        reveal(mg_call_xf);
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre(&s0, fs, sg, ta, tb)]
            mg_pre(&s0, fs, sg, ta, tb) implies mg_step(&s0, &s2, fs, sg, ta, tb) by {
            reveal(mg_pre);
            assert(respects(sg, &s2));
            lemma_join_float(sg, &s0, ta, tb, q, l);
            assert(respects(sg, &s1));
            lemma_mg_join_step(&s0, &s1, &s2, fs, sg, ta, tb, q, l);
        }
        if xf_in(&s0, ta, tb) {
            assert forall|fs: Set<u32>, sg: Subst|
                #![trigger mg_pre_xf(&s0, fs, sg, ta, tb)]
                mg_pre_xf(&s0, fs, sg, ta, tb) implies mg_step(&s0, &s2, fs, sg, ta, tb) by {
                reveal(mg_pre_xf);
                assert(respects(sg, &s2));
                lemma_join_float(sg, &s0, ta, tb, q, l);
                assert(respects(sg, &s1));
                lemma_mg_join_step(&s0, &s1, &s2, fs, sg, ta, tb, q, l);
            }
            lemma_full_leaf(&s0, Typ::Float);
            lemma_full_leaf(&s1, Typ::Float);
            lemma_xf_keeps_bind(&s0, &s1, q, Typ::Float);
            lemma_xf_keeps_bind(&s1, &s2, l, Typ::Float);
            lemma_xf_keeps_trans(&s0, &s1, &s2);
        }
    }
    Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
}

/// The record and variant arms of `unify_plain`: `p` and `q` are both records, or both variants,
/// of `ra` and `rb`.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
#[allow(unused_variables, clippy::too_many_arguments)]
fn unify_row_arm<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    p: &Ty,
    q: &Ty,
    ra: &Row,
    rb: &Row,
    variant: bool,
    fuel: u32,
) -> (done: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        res(&*old(s), typ_of(*a)) == Some(typ_of(*p)),
        res(&*old(s), typ_of(*b)) == Some(typ_of(*q)),
        typ_below(typ_of(*p), old(s).limit()),
        typ_below(typ_of(*q), old(s).limit()),
        variant ==> *p == Ty::Variant(*ra) && *q == Ty::Variant(*rb),
        !variant ==> *p == Ty::Record(*ra) && *q == Ty::Record(*rb),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        done.plain ==> good(&*old(s), &*final(s)),
        done.plain && done.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        done.plain && !done.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !done.unclaimed && done.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && done.plain ==> fin(&*final(s)),
        done.plain && done.clean && xf_in(&*old(s), typ_of(*a), typ_of(*b)) ==> mg_out(
            &*old(s),
            &*final(s),
            typ_of(*a),
            typ_of(*b),
        ),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> excused(done),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> done.gap@ != Gap::Left,
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && done.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, ROW_SPINE + 1, 0nat,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (tp, tq) = (typ_of(*a), typ_of(*b));
    proof {
        lemma_agree_self();
        lemma_good_refl(&s0);
        if variant {
            assert(typ_of(*p) == Typ::Variant(rw_of(*ra)));
            assert(typ_of(*q) == Typ::Variant(rw_of(*rb)));
        } else {
            assert(typ_of(*p) == Typ::Record(rw_of(*ra)));
            assert(typ_of(*q) == Typ::Record(rw_of(*rb)));
        }
        lemma_res_of_stuck(&s0, typ_of(*p));
        lemma_res_of_stuck(&s0, typ_of(*q));
        if fin(&s0) {
            lemma_full_res_eq(&s0, tp, typ_of(*p));
            lemma_full_res_eq(&s0, tq, typ_of(*q));
        }
        if in_fragment(&s0, tp, tq) {
            lemma_res_no_rec(&s0, tp);
            lemma_res_no_rec(&s0, tq);
        }
    }
    let c = unify_rows(s, out, ra, rb, variant, fuel, ROW_SPINE);
    out.note_rows(c.plain);
    proof {
        if c.plain && c.clean && xf_in(&s0, tp, tq) {
            if variant {
                lemma_mg_out_variant(&s0, s, rw_of(*ra), rw_of(*rb));
            }
            lemma_mg_out_res(&s0, s, tp, tq, typ_of(*p), typ_of(*q));
        }
    }
    proof {
        if c.plain {
            lemma_res_ext(&s0, s, tp, typ_of(*p));
            lemma_res_ext(&s0, s, tq, typ_of(*q));
            lemma_res_of_stuck(s, typ_of(*p));
            lemma_res_of_stuck(s, typ_of(*q));
            if c.clean {
                lemma_gives_of_rows(
                    &s0,
                    s,
                    ea,
                    out.assumed(),
                    tp,
                    tq,
                    typ_of(*p),
                    typ_of(*q),
                    rw_of(*ra),
                    rw_of(*rb),
                );
            }
        }
        if !c.unclaimed {
            assert forall|sg: Subst| respects(sg, &s0) && unifies(sg, tp, tq) implies unifies_rw(
                sg,
                rw_of(*ra),
                rw_of(*rb),
            ) by {
                lemma_apply_res(sg, &s0, tp, typ_of(*p));
                lemma_apply_res(sg, &s0, tq, typ_of(*q));
                lemma_kall_via(
                    apply(sg, tp),
                    apply(sg, tq),
                    apply(sg, typ_of(*p)),
                    apply(sg, typ_of(*q)),
                );
                lemma_kall_rows(apply_rw(sg, rw_of(*ra)), apply_rw(sg, rw_of(*rb)));
            }
        }
    }
    Run { clean: c.clean, plain: c.plain, refuted: c.refuted, unclaimed: c.unclaimed, gap: c.gap }
}

/// Statement A on its fragment (premise 6 of `UnifierMostGeneral`): when a substitution that
/// respects the store unifies the pair, the pair and the store are in the fragment, and the run
/// hit none of the limits and gaps below, the run is plain. `Gap::Left` is not a hypothesis:
/// every plain step keeps the fragment, so a run that starts inside it never leaves it.
pub open spec fn plain_on_fragment(s0: &Store, a: Typ, b: Typ, r: Run) -> bool {
    forall|sg: Subst|
        #![trigger respects(sg, s0)]
        respects(sg, s0) && unifies(sg, a, b) && in_fragment(s0, a, b) && r.gap@ != Gap::Limit
            && r.gap@ != Gap::Cycle && r.gap@ != Gap::Ordered && r.gap@ != Gap::Maybe && r.gap@
            != Gap::Mirror && r.gap@ != Gap::Open ==> r.plain
}

#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
pub fn unify_plain<O: Outside>(s: &mut Store, out: &mut O, a: &Ty, b: &Ty, fuel: u32) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && mg_arm(&*old(s), typ_of(*a), typ_of(*b)) ==> mg_out(
            &*old(s),
            &*final(s),
            typ_of(*a),
            typ_of(*b),
        ),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> excused(r),
        plain_on_fragment(&*old(s), typ_of(*a), typ_of(*b), r),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 2nat,
{
    let ghost s0 = *s;
    proof {
        lemma_agree_self();
    }
    let ghost ea = out.assumed();
    if fuel == 0 {
        out.escape(s, a, b);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Limit) };
    }
    let ha = head(s, a);
    let hb = head(s, b);
    if matches!(ha, Head::Lost) || matches!(hb, Head::Lost) {
        out.escape(s, a, b);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Limit) };
    }
    let a_ref: &Ty = match &ha {
        Head::Shared(rc) => rc,
        _ => a,
    };
    let b_ref: &Ty = match &hb {
        Head::Shared(rc) => rc,
        _ => b,
    };
    proof {
        assert(res(&s0, typ_of(*a)) == Some(typ_of(*a_ref)));
        assert(res(&s0, typ_of(*b)) == Some(typ_of(*b_ref)));
        assert(typ_below(typ_of(*a_ref), s0.limit()));
        assert(typ_below(typ_of(*b_ref), s0.limit()));
    }
    let recv_a = is_receiver_head(s, a_ref);
    let recv_b = is_receiver_head(s, b_ref);
    if recv_a || recv_b {
        proof {
            assert(!frag_store(&s0));
        }
        out.escape(s, a, b);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
    }
    let swap = match (a_ref, b_ref) {
        (Ty::Var(x), Ty::Var(y)) => *x < *y,
        _ => false,
    };
    let p: &Ty = if swap { b_ref } else { a_ref };
    let q: &Ty = if swap { a_ref } else { b_ref };
    let ghost (tp, tq) = if swap { (typ_of(*b), typ_of(*a)) } else { (typ_of(*a), typ_of(*b)) };
    proof {
        assert(res(&s0, tp) == Some(typ_of(*p)));
        assert(res(&s0, tq) == Some(typ_of(*q)));
        assert(typ_below(typ_of(*p), s0.limit()));
        assert(typ_below(typ_of(*q), s0.limit()));
        lemma_good_refl(&s0);
        assert forall|sg: Subst| respects(sg, &s0) implies kall(
            apply(sg, tp),
            apply(sg, typ_of(*p)),
        ) && kall(apply(sg, tq), apply(sg, typ_of(*q))) by {
            lemma_apply_res(sg, &s0, tp, typ_of(*p));
            lemma_apply_res(sg, &s0, tq, typ_of(*q));
        }
    }
    match (p, q) {
        (Ty::Var(x), Ty::Var(y)) if *x == *y => {
            proof {
                assert(typ_of(*p) == typ_of(*q));
                lemma_sound_of_res_eq(&s0, tp, tq);
                if swap {
                    lemma_sound_sym(&s0, tp, tq);
                }
                lemma_gives_of_sound(&s0, ea, typ_of(*a), typ_of(*b));
                lemma_mg_refl(&s0, typ_of(*a), typ_of(*b));
            }
            return Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
        },
        _ => {},
    }
    let (x, t): (TypeVar, &Ty) = match p {
        Ty::Var(x) => (*x, q),
        _ => match q {
            Ty::Var(x) => (*x, p),
            _ => (0, p),
        },
    };
    let ghost var_first = *p is Var;
    let has_var = matches!(p, Ty::Var(_)) || matches!(q, Ty::Var(_));
    if has_var {
        proof {
            let tx = if var_first { tp } else { tq };
            let tt = if var_first { tq } else { tp };
            assert(res(&s0, tx) == Some(Typ::Var(x)));
            assert(res(&s0, tt) == Some(typ_of(*t)));
            lemma_res_stuck(&s0, tx, Typ::Var(x));
        }
        if !out.within_budget(s, t) {
            out.too_complex(s);
            return Run { clean: false, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
        }
        let mut work = OCCURS_WORK;
        if occurs_plain(s, x, false, t, OCCURS_DEPTH, &mut work) {
            out.escape(s, a, b);
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Cycle) };
        }
        proof {
            assert(occ_free(&s0, Tgt::Ty(x), typ_of(*t)));
            assert(*s == s0);
        }
        match s.kinds_of(&x) {
            Some(k) if k.scalar_only() && violates_scalar(t) => {
                proof {
                    let tx = if var_first { tp } else { tq };
                    let tt = if var_first { tq } else { tp };
                    assert(res(&s0, tx) == Some(Typ::Var(x)));
                    assert(res(&s0, tt) == Some(typ_of(*t)));
                    assert(tx == typ_of(*a) || tx == typ_of(*b));
                    assert(tt == typ_of(*a) || tt == typ_of(*b));
                }
                return refuse_scalar(s, out, a, b, x, t, k, matches!(p, Ty::Var(_)));
            },
            _ => {},
        }
        if let Ty::Record(row) | Ty::Variant(row) = t {
            let ko = s.kinds_of(&x);
            if let Some(k) = ko {
                let variant = matches!(t, Ty::Variant(_));
                proof {
                    let tx = if var_first { tp } else { tq };
                    let tt = if var_first { tq } else { tp };
                    assert(res(&s0, tx) == Some(Typ::Var(x)));
                    assert(res(&s0, tt) == Some(typ_of(*t)));
                    assert(typ_of(*t) == row_typ(variant, rw_of(*row)));
                    assert(tx == typ_of(*a) || tx == typ_of(*b));
                    assert(tt == typ_of(*a) || tt == typ_of(*b));
                    assert(frag_store(&s0) ==> k.fragment());
                }
                return bind_record(s, out, a, b, x, t, row, k, variant);
            }
        }
        proof {
            let tx = if var_first { tp } else { tq };
            let tt = if var_first { tq } else { tp };
            assert(res(&s0, tx) == Some(Typ::Var(x)));
            assert(res(&s0, tt) == Some(typ_of(*t)));
            assert(tx == typ_of(*a) || tx == typ_of(*b));
            assert(tt == typ_of(*a) || tt == typ_of(*b));
        }
        if let Some((q, l)) = float_join(s, x, t) {
            return bind_join(s, out, a, b, q, l);
        }
        proof {
            assert(bind_only(&s0, x, typ_of(*t)));
        }
        return bind_var(s, out, a, b, x, t);
    }
    match (p, q) {
        (Ty::Int, Ty::Int) | (Ty::Float, Ty::Float) | (Ty::Str, Ty::Str) | (Ty::Bool, Ty::Bool) | (
            Ty::Unit,
            Ty::Unit,
        ) => {
            proof {
                assert(typ_of(*p) == typ_of(*q));
                lemma_sound_of_res_eq(&s0, tp, tq);
                lemma_gives_of_sound(&s0, ea, typ_of(*a), typ_of(*b));
                lemma_mg_refl(&s0, typ_of(*a), typ_of(*b));
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
        (Ty::Foreign(x), Ty::Foreign(y)) if x == y => {
            proof {
                assert(typ_of(*p) == typ_of(*q));
                lemma_sound_of_res_eq(&s0, tp, tq);
                lemma_gives_of_sound(&s0, ea, typ_of(*a), typ_of(*b));
                lemma_mg_refl(&s0, typ_of(*a), typ_of(*b));
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
        (Ty::Func(xs, r), Ty::Func(ys, q2)) => {
            proof {
                assert(!swap);
            }
            unify_funcs(s, out, a, b, p, q, xs, r, ys, q2, fuel)
        },
        (Ty::Record(ra), Ty::Record(rb)) => {
            proof {
                assert(!swap);
            }
            unify_row_arm(s, out, a, b, p, q, ra, rb, false, fuel)
        },
        (Ty::Variant(ra), Ty::Variant(rb)) => {
            proof {
                assert(!swap);
            }
            unify_row_arm(s, out, a, b, p, q, ra, rb, true, fuel)
        },
        (Ty::Rec(..), _) | (_, Ty::Rec(..)) => {
            proof {
                assert(!swap);
                if fin(&s0) {
                    if p is Rec {
                        lemma_xf_head(&s0, tp, typ_of(*p));
                    } else {
                        lemma_xf_head(&s0, tq, typ_of(*q));
                    }
                }
            }
            unify_rec(s, out, a, b, p, q, fuel)
        },
        _ => {
            proof {
                assert(!(p is Record && q is Record));
                assert(!(p is Variant && q is Variant));
                assert(!outside(*p) && !outside(*q));
            }
            out.clash(s, p, q);
            proof {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(sg, tp, tq) by {
                    lemma_clash(sg, *p, *q);
                    lemma_kall_via(
                        apply(sg, tp),
                        apply(sg, tq),
                        apply(sg, typ_of(*p)),
                        apply(sg, typ_of(*q)),
                    );
                }
            }
            Run { clean: false, plain: true, refuted: true, unclaimed: false, gap: Ghost(Gap::None) }
        },
    }
}


/// Rocq's `typ_Arrow` takes one argument; a function of several arguments reads as the arrows
/// folded right, and one with none as an arrow from `Unit`.
pub open spec fn curry(args: Seq<Typ>, r: Typ) -> Typ
    decreases args.len(),
{
    if args.len() == 0 {
        Typ::Func(seq![Typ::Unit], Box::new(r))
    } else if args.len() == 1 {
        Typ::Func(seq![args[0]], Box::new(r))
    } else {
        Typ::Func(seq![args[0]], Box::new(curry(args.drop_first(), r)))
    }
}

/// Rocq's `teq` on the plain fragment. Without `mu`, rows and `teq_swap`, its syntax-directed
/// rules (`teq_int`, `teq_float`, `teq_bool`, `teq_string`, `teq_arrow`, and reflexivity on
/// variables) hold exactly between types that are the same, once functions are curried (`curry`).
pub open spec fn teq(u: Typ, v: Typ) -> bool {
    u == v
}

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
proof fn lemma_full_is(s: &Store, t: Typ, u: Typ, n: nat)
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

proof fn lemma_full_rw_is(s: &Store, r: Rw, u: Rw, n: nat)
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
proof fn lemma_full_reads(s: &Store, t: Typ)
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

/// Two rows that start with entries of one label and one presence are related when their rests
/// are, and, unless the presence is `Bool`, their fields and flags.
proof fn lemma_kr_all_cons_maybe(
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
        kr_all(r1, r2),
        p == Typ::Bool || (kall(t1, t2) && kall(m1, m2)),
    ensures
        kr_all(
            Rw::Maybe(l, Box::new(p), Box::new(t1), Box::new(m1), Box::new(r1)),
            Rw::Maybe(l, Box::new(p), Box::new(t2), Box::new(m2), Box::new(r2)),
        ),
{
    assert forall|n: nat|
        #[trigger] rperm(
            kt_eq(n),
            Rw::Maybe(l, Box::new(p), Box::new(t1), Box::new(m1), Box::new(r1)),
            Rw::Maybe(l, Box::new(p), Box::new(t2), Box::new(m2), Box::new(r2)),
        ) by {
        assert(rperm(kt_eq(n), r1, r2));
        if p != Typ::Bool {
            assert(kt(n, t1, t2));
            assert(kt(n, m1, m2));
        }
        lemma_rperm_cons_maybe(kt_eq(n), l, p, t1, m1, r1, t2, m2, r2);
    }
}

/// Under a substitution that respects the store, a type and its reading have images equal up to
/// `req`, when the reading's presences are `Unit` or `Bool` under it and its flags are leaves: a
/// presence `kall`-equal to `Unit` or `Bool` is that presence, which `rcols` compares by `==`.
proof fn lemma_apply_reads(sg: Subst, s: &Store, t: Typ, u: Typ, n: nat)
    requires
        respects(sg, s),
        reads(s, t, u, n),
        ps_a(sg, u),
        flags_leaf(u),
    ensures
        kall(apply(sg, t), apply(sg, u)),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let h = res(s, t)->Some_0;
    lemma_apply_res(sg, s, t, h);
    match (h, u) {
        (Typ::Func(xs, r), Typ::Func(us, ur)) => {
            lemma_ps_func(sg, us, *ur);
            let (ah, au) = (apply(sg, h), apply(sg, u));
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kall(
                ah->Func_0[i],
                au->Func_0[i],
            ) by {
                lemma_reads_args_apply(sg, s, xs, us, (n - 1) as nat, i);
            }
            lemma_reads_args_apply(sg, s, xs, us, (n - 1) as nat, 0);
            lemma_apply_reads(sg, s, *r, *ur, (n - 1) as nat);
            lemma_kall_func(ah->Func_0, *ah->Func_1, au->Func_0, *au->Func_1);
            lemma_kall_trans(apply(sg, t), ah, au);
        },
        (Typ::Record(ra), Typ::Record(ua)) => {
            lemma_apply_reads_rw(sg, s, ra, ua, (n - 1) as nat);
            lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, ua));
            lemma_kall_trans(apply(sg, t), apply(sg, h), apply(sg, u));
        },
        (Typ::Variant(ra), Typ::Variant(ua)) => {
            lemma_apply_reads_rw(sg, s, ra, ua, (n - 1) as nat);
            lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, ua));
            lemma_kall_trans(apply(sg, t), apply(sg, h), apply(sg, u));
        },
        _ => {},
    }
}

proof fn lemma_reads_args_apply(sg: Subst, s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, i: int)
    requires
        respects(sg, s),
        reads_args(s, xs, us, n),
        forall|j: int| 0 <= j < us.len() ==> ps_a(sg, #[trigger] us[j]),
        forall|j: int| 0 <= j < us.len() ==> flags_leaf(#[trigger] us[j]),
        0 <= i,
    ensures
        xs.len() == us.len(),
        i < xs.len() ==> kall(apply(sg, xs[i]), apply(sg, us[i])),
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        assert(ps_a(sg, us[0]) && flags_leaf(us[0]));
        if i == 0 {
            lemma_apply_reads(sg, s, xs[0], us[0], n);
        } else if i < xs.len() {
            assert forall|j: int| 0 <= j < us.drop_first().len() implies ps_a(
                sg,
                #[trigger] us.drop_first()[j],
            ) && flags_leaf(us.drop_first()[j]) by {
                assert(us.drop_first()[j] == us[j + 1]);
            }
            lemma_reads_args_apply(sg, s, xs.drop_first(), us.drop_first(), n, i - 1);
        } else {
            lemma_reads_args_apply(sg, s, xs.drop_first(), us.drop_first(), n, 0);
        }
    }
}

proof fn lemma_apply_reads_rw(sg: Subst, s: &Store, r: Rw, u: Rw, n: nat)
    requires
        respects(sg, s),
        reads_rw(s, r, u, n),
        psr_a(sg, u),
        flags_leaf_rw(u),
    ensures
        kr_all(apply_rw(sg, r), apply_rw(sg, u)),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, r)->Some_0;
    lemma_apply_rres(sg, s, r, h);
    match (h, u) {
        (Rw::Ext(l, t, f, r1), Rw::Ext(_, ut, uf, ur)) => {
            lemma_apply_reads(sg, s, *t, *ut, (n - 1) as nat);
            lemma_apply_reads(sg, s, *f, *uf, (n - 1) as nat);
            lemma_apply_reads_rw(sg, s, *r1, *ur, (n - 1) as nat);
            lemma_kr_all_cons(
                l,
                apply(sg, *t),
                apply(sg, *f),
                apply_rw(sg, *r1),
                apply(sg, *ut),
                apply(sg, *uf),
                apply_rw(sg, *ur),
            );
            lemma_kr_all_trans(apply_rw(sg, r), apply_rw(sg, h), apply_rw(sg, u));
        },
        (Rw::Maybe(l, p, t, f, r1), Rw::Maybe(_, up, ut, uf, ur)) => {
            lemma_apply_reads(sg, s, *p, *up, (n - 1) as nat);
            lemma_kall_sym(apply(sg, *p), apply(sg, *up));
            lemma_kall_pres(apply(sg, *up), apply(sg, *p));
            let pp = apply(sg, *up);
            if pp != Typ::Bool {
                lemma_apply_reads(sg, s, *t, *ut, (n - 1) as nat);
                lemma_apply_reads(sg, s, *f, *uf, (n - 1) as nat);
            }
            lemma_apply_reads_rw(sg, s, *r1, *ur, (n - 1) as nat);
            lemma_kr_all_cons_maybe(
                l,
                pp,
                apply(sg, *t),
                apply(sg, *f),
                apply_rw(sg, *r1),
                apply(sg, *ut),
                apply(sg, *uf),
                apply_rw(sg, *ur),
            );
            lemma_kr_all_trans(apply_rw(sg, r), apply_rw(sg, h), apply_rw(sg, u));
        },
        _ => {},
    }
}

/// `apply(sg, t)` and `apply(sg, full(s, t))` are equal up to `req` when `sg` respects the store,
/// under the presence and flag conditions of `lemma_apply_reads`.
pub proof fn lemma_apply_full(sg: Subst, s: &Store, t: Typ)
    requires
        fin(s),
        respects(sg, s),
        ps_a(sg, full(s, t)),
        flags_leaf(full(s, t)),
    ensures
        kall(apply(sg, t), apply(sg, full(s, t))),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    lemma_apply_reads(sg, s, t, full(s, t), n);
}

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

/// A call can give an old type a flag that is not a leaf, so `flags_leaf(full(s0, x))` does not
/// carry to `full(s, x)`. Nothing keeps a variable that stands in a flag position out of a type
/// position: `unify_plain` on `f ~ () -> Int` takes its bind arm (no kinds, the occurs check
/// passes) and binds `f` to the function, and the record `{l^f: Int}`, flag `f`, then reads with
/// the function as its flag. `ps_a`, `ld_t`, `af_t`, `rows_agree` and `rows_nodup` do not read a
/// flag, so none of them rules this out; the flag discipline does (`fd_t`): `f` cannot be both a
/// flag variable and a variable at a type. `bind_record` binds a variable to a record the same
/// way; `unify_flag`, `unify_pres` and `absent_pres` bind only to a leaf, and a row binding binds
/// no type variable.
proof fn example_flag_bound_off_leaf(s0: &Store, s: &Store, f: u32)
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
proof fn lemma_ld_mono(s: &Store, s2: &Store, sg: Subst, t: Typ)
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

proof fn lemma_ldr_mono(s: &Store, s2: &Store, sg: Subst, r: Rw)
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
proof fn lemma_row_fin(s: &Store, t: Typ)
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
proof fn lemma_rest_fin(s: &Store, r: Rw)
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
proof fn lemma_full_leaf(s: &Store, t: Typ)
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
proof fn lemma_full_rw_leaf(s: &Store, r: Rw)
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

/// `kall` relates `Unit` and `Bool` only to themselves.
proof fn lemma_kall_pres(u: Typ, w: Typ)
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

proof fn lemma_fd_flags_leaf_rw(fs: Set<u32>, r: Rw)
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
proof fn lemma_fd_carry_t(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int, t: Typ)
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

/// `full_rw` through two stores is `full_rw` through the second, as `lemma_full_full` is for a
/// type.
proof fn lemma_full_rw_full(s: &Store, s2: &Store, r: Rw)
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

/// Step 2 of `UnifierMostGeneral` for a call from `s0` to `s` on `a` and `b`, under a `sg` that
/// unifies them: a re-choice `sg1` of `sg` on the inputs, and a `sg2` that respects `s`, agrees
/// with `sg1` on the old variables, and with it carries the premises and the flag discipline from
/// `s0` to `s`.
#[verifier::opaque]
pub open spec fn mg_step(s0: &Store, s: &Store, fs: Set<u32>, sg: Subst, a: Typ, b: Typ) -> bool {
    exists|sg1: Subst, sg2: Subst, fs2: Set<u32>|
        #![trigger re_choice(s0, sg, sg1, a, b), respects(sg2, s), carries(
            s0,
            s,
            fs,
            fs2,
            sg1,
            sg2,
            s0.limit(),
        )]
        {
            &&& re_choice(s0, sg, sg1, a, b)
            &&& respects(sg2, s)
            &&& agree(sg1, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
        }
}

/// Step 2 in `unify_plain`'s bind arm: `tx` reads as the free variable `x` and `tt0` as `tt`, and
/// the bind of `x` to `tt` makes `s`. The re-choice is empty and `sg` itself is the witness; the
/// discipline on `tx` keeps `x` out of `fs`.
pub proof fn lemma_mg_bind(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    sg: Subst,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        fin(s0),
        fin(s),
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        respects(sg, s),
        prem_one(s0, sg, tt0),
        fd_t(fs, full(s0, tx)),
        fd_t(fs, full(s0, tt0)),
    ensures
        mg_step(s0, s, fs, sg, a, b),
{
    reveal(mg_step);
    lemma_res_stuck(s0, tx, Typ::Var(x));
    lemma_res_of_stuck(s0, Typ::Var(x));
    lemma_full_res_eq(s0, tx, Typ::Var(x));
    lemma_full_leaf(s0, Typ::Var(x));
    lemma_res_stuck(s0, tt0, tt);
    lemma_res_of_stuck(s0, tt);
    lemma_full_res_eq(s0, tt0, tt);
    lemma_fd_flags_leaf(fs, full(s0, tt));
    lemma_carries_bind(s0, s, fs, sg, s0.limit(), x, tt);
    lemma_re_choice_empty(s0, sg, a, b);
    lemma_agree_refl(sg, s0.limit());
    assert(re_choice(s0, sg, sg, a, b) && respects(sg, s) && carries(
        s0,
        s,
        fs,
        fs,
        sg,
        sg,
        s0.limit(),
    ));
}

/// What step 2 asks of a call's inputs: `sg` respects the store and unifies them, the store is
/// finite, and the flag discipline, premises 2 to 5, `meets_agree` and `rows_nodup` hold of their
/// readings.
#[verifier::opaque]
pub open spec fn mg_pre(s0: &Store, fs: Set<u32>, sg: Subst, a: Typ, b: Typ) -> bool {
    &&& respects(sg, s0)
    &&& unifies(sg, a, b)
    &&& fin(s0)
    &&& flag_disc(s0, fs, a, b)
    &&& prem_pair(s0, sg, a, b)
    &&& meets_agree(s0, sg, full(s0, a), full(s0, b))
    &&& rows_nodup(full(s0, a))
    &&& rows_nodup(full(s0, b))
}

/// Step 2 for a call from `s0` to `s` on `a` and `b`, under every `fs` and `sg` its premises admit.
/// Opaque so that `unify_plain` and `bind_var`, which state it, do not unfold it.
#[verifier::opaque]
pub open spec fn mg_call(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) ==> mg_step(s0, s, fs, sg, a, b)
}

/// `lemma_mg_bind` for every `fs` and `sg` that `unify_plain`'s claim covers.
pub proof fn lemma_mg_bind_arm(
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        tx == a && tt0 == b || tx == b && tt0 == a,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s),
    ensures
        mg_out(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        lemma_mg_bind(s0, s, fs, sg, a, b, tx, tt0, x, tt);
    }
    if xf_in(s0, a, b) {
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, a, b)]
            mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
            reveal(mg_pre_xf);
            lemma_mg_bind(s0, s, fs, sg, a, b, tx, tt0, x, tt);
        }
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_xf_keeps_bind(s0, s, x, tt);
    }
}

/// The pairs whose step 2 `unify_plain` states: one side reads as a variable and the other as
/// neither that variable nor a record, so a clean run on them is `bind_var`'s; or both inputs
/// read with only closed records and variants of entries of certain presence (`xf_in`), so a
/// clean run on them takes only the bind, function, row and constant arms.
pub open spec fn mg_arm(s: &Store, a: Typ, b: Typ) -> bool {
    ||| match (res(s, a), res(s, b)) {
        (Some(Typ::Var(x)), Some(t)) => t != Typ::Var(x) && !(t is Record),
        (Some(t), Some(Typ::Var(x))) => t != Typ::Var(x) && !(t is Record),
        _ => false,
    }
    ||| xf_in(s, a, b)
}

/// `t` has no recursive type in it, and every record and variant in it has only entries of
/// certain presence (`xf_rw`), ending in the empty row or a row variable. A flag is not asked
/// about.
pub open spec fn xf_t(t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => (forall|i: int| 0 <= i < xs.len() ==> xf_t(#[trigger] xs[i])) && xf_t(
            *r,
        ),
        Typ::Record(r) | Typ::Variant(r) => xf_rw(r),
        Typ::Rec(..) => false,
        _ => true,
    }
}

pub open spec fn xf_rw(r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => xf_t(*t) && xf_rw(*rest),
        Rw::Maybe(..) => false,
        _ => true,
    }
}

/// The inputs of a call, read through a finite store, are in the class `xf_t`.
pub open spec fn xf_in(s: &Store, a: Typ, b: Typ) -> bool {
    &&& fin(s)
    &&& xf_t(full(s, a))
    &&& xf_t(full(s, b))
}

/// Every old variable that `s` leaves free reads in `s2` as a type in the class `xf_t`, and every
/// old row variable as a row in it.
pub open spec fn xf_keeps(s: &Store, s2: &Store) -> bool {
    &&& forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < s.limit() && bound(s, v) is None ==> xf_t(full(s2, Typ::Var(v)))
    &&& forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < s.limit() && rbound(s, w) is None ==> xf_rw(full_rw(s2, Rw::Var(w)))
}

/// `mg_pre` without `rows_agree` and `rows_nodup`. The parts of a call do not inherit
/// `rows_agree` (`example_rows_agree_not_through_binding`), and on inputs in the class `xf_t` no
/// arm asks either: every entry is present, so `unifies` alone pairs the fields.
#[verifier::opaque]
pub open spec fn mg_pre_xf(s0: &Store, fs: Set<u32>, sg: Subst, a: Typ, b: Typ) -> bool {
    &&& respects(sg, s0)
    &&& unifies(sg, a, b)
    &&& fin(s0)
    &&& flag_disc(s0, fs, a, b)
    &&& prem_one(s0, sg, a)
    &&& prem_one(s0, sg, b)
}

/// `mg_call` under `mg_pre_xf`.
#[verifier::opaque]
pub open spec fn mg_call_xf(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> mg_step(s0, s, fs, sg, a, b)
}

/// What `unify_plain` states of a clean run on a pair `mg_arm` admits: step 2, and, when the
/// inputs are in the class `xf_t`, step 2 under `mg_pre_xf` and the class kept by what the old
/// variables read as. The second part is what lets the function and record arms hand their
/// premises to each sub-pair.
#[verifier::opaque]
pub open spec fn mg_out(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& mg_call(s0, s, a, b)
    &&& xf_in(s0, a, b) ==> mg_call_xf(s0, s, a, b) && xf_keeps(s0, s)
}

/// The most-general claim of V3 (#1021) with nothing opaque: what `unify_plain`'s `mg_out` says
/// of a clean plain run from `s0` to `s` on a pair `mg_arm` admits. Every `fs` and `sg` that meet
/// the premises of `UnifierMostGeneral`, as Verus states them on the inputs' readings, have a
/// re-choice `sg1` and an extension `sg2` of it that respects the final store and carries the
/// premises to the next call.
pub open spec fn most_general(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger respects(sg, s0), flag_disc(s0, fs, a, b)]
        {
            &&& respects(sg, s0)
            &&& unifies(sg, a, b)
            &&& fin(s0)
            &&& flag_disc(s0, fs, a, b)
            &&& prem_pair(s0, sg, a, b)
            &&& meets_agree(s0, sg, full(s0, a), full(s0, b))
            &&& rows_nodup(full(s0, a))
            &&& rows_nodup(full(s0, b))
        } ==> exists|sg1: Subst, sg2: Subst, fs2: Set<u32>|
            #![trigger re_choice(s0, sg, sg1, a, b), respects(sg2, s), carries(
                s0,
                s,
                fs,
                fs2,
                sg1,
                sg2,
                s0.limit(),
            )]
            {
                &&& re_choice(s0, sg, sg1, a, b)
                &&& respects(sg2, s)
                &&& agree(sg1, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
            }
}

pub proof fn lemma_most_general(s0: &Store, s: &Store, a: Typ, b: Typ)
    requires
        mg_out(s0, s, a, b),
    ensures
        most_general(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger respects(sg, s0), flag_disc(s0, fs, a, b)]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && flag_disc(s0, fs, a, b) && prem_pair(
            s0,
            sg,
            a,
            b,
        ) && meets_agree(s0, sg, full(s0, a), full(s0, b)) && rows_nodup(full(s0, a))
            && rows_nodup(full(s0, b)) implies exists|sg1: Subst, sg2: Subst, fs2: Set<u32>|
        #![trigger re_choice(s0, sg, sg1, a, b), respects(sg2, s), carries(
            s0,
            s,
            fs,
            fs2,
            sg1,
            sg2,
            s0.limit(),
        )]
        {
            &&& re_choice(s0, sg, sg1, a, b)
            &&& respects(sg2, s)
            &&& agree(sg1, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
        } by {
        reveal(mg_pre);
        assert(mg_pre(s0, fs, sg, a, b));
        reveal(mg_step);
    }
}

/// `sg2` respects `s`, agrees with `sg` below the old limit, and with it carries from `s0`.
pub open spec fn grow_wit(s0: &Store, s: &Store, fs: Set<u32>, sg: Subst) -> bool {
    exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s, fs, fs2, sg, sg2, s0.limit())]
        {
            &&& respects(sg2, s)
            &&& agree(sg, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
        }
}

/// What `surface` hands on from a row in the class `xf_t` in which it finds `l`, growing the row's
/// variable if it must: the old variables keep the class, and every `sg` that respects `s0` and
/// has `l` in the row's image has a witness in `s`.
#[verifier::opaque]
pub open spec fn grow_out(s0: &Store, s: &Store, row: Rw, l: Seq<char>) -> bool {
    &&& xf_keeps(s0, s)
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some ==> grow_wit(s0, s, fs, sg)
}

/// `surface` past an entry of another label: what it hands on from the rest it hands on from the
/// row, since a row whose image has `l` has a rest whose image has it.
proof fn lemma_grow_out_past(
    s0: &Store,
    s: &Store,
    row: Rw,
    l2: Seq<char>,
    f: Typ,
    m: Typ,
    rr: Rw,
    l: Seq<char>,
)
    requires
        rres(s0, row) == Some(Rw::Ext(l2, Box::new(f), Box::new(m), Box::new(rr))),
        l2 != l,
        grow_out(s0, s, rr, l),
    ensures
        grow_out(s0, s, row, l),
{
    reveal(grow_out);
    let cur = Rw::Ext(l2, Box::new(f), Box::new(m), Box::new(rr));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some implies grow_wit(
        s0,
        s,
        fs,
        sg,
    ) by {
        lemma_apply_rres(sg, s0, row, cur);
        lemma_rfind_some_kr(apply_rw(sg, row), apply_rw(sg, cur), l);
        assert(rfind_t(apply_rw(sg, rr), l) is Some);
    }
}

/// `surface`'s growth of the unkinded row variable `v`, which the row resolves to, by an entry of
/// `l` on the fresh ids `first`, `first + 1` and `first + 2`. The witness gives the fresh field, flag
/// and rest what the image of `v` has at `l`; the fresh flag variable joins the flag variables.
proof fn lemma_grow_out_grown(s0: &Store, s: &Store, row: Rw, v: u32, first: u32, l: Seq<char>)
    requires
        s0.wf(),
        fin(s0),
        fin(s),
        first as int == s0.limit(),
        first + 3 < u32::MAX,
        v < s0.limit(),
        rres(s0, row) == Some(Rw::Var(v)),
        !s0.lacks_at(v, u32::MAX, l),
        forall|w: u32| #[trigger] bound(s, w) == bound(s0, w),
        forall|w: u32| w != v ==> #[trigger] rbound(s, w) == rbound(s0, w),
        bnd_ok(
            s0,
            s,
            Tgt::Row(v),
            Typ::Unit,
            Rw::Ext(
                l,
                Box::new(Typ::Var(first)),
                Box::new(Typ::Var((first + 2) as u32)),
                Box::new(Rw::Var((first + 1) as u32)),
            ),
        ),
        forall|w: u32, l2: Seq<char>|
            #[trigger] s.lacks_at(w, u32::MAX, l2) == (s0.lacks_at(w, u32::MAX, l2) || (w == first
                + 1 && (s0.lacks_at(v, u32::MAX, l2) || l2 == l))),
        s.kinds == s0.kinds,
        s.row_kinds == s0.row_kinds,
    ensures
        grow_out(s0, s, row, l),
{
    reveal(grow_out);
    let lim = s0.limit();
    let g = Rw::Ext(
        l,
        Box::new(Typ::Var(first)),
        Box::new(Typ::Var((first + 2) as u32)),
        Box::new(Rw::Var((first + 1) as u32)),
    );
    s0.lemma_unbound_above(first);
    s0.lemma_unbound_above((first + 1) as u32);
    s0.lemma_unbound_above((first + 2) as u32);
    lemma_fd_grown(s0, s, Set::empty(), lim, v, first, l);
    assert(full_rw(s, Rw::Var(v)) == g);
    assert forall|x: u32|
        #![trigger full(s, Typ::Var(x))]
        x < lim && bound(s0, x) is None implies full(s, Typ::Var(x)) == Typ::Var(x) by {
        lemma_full_leaf(s, Typ::Var(x));
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < lim && rbound(s0, w) is None && w != v implies full_rw(s, Rw::Var(w)) == Rw::Var(w) by {
        lemma_full_rw_leaf(s, Rw::Var(w));
    }
    assert(xf_rw(g)) by {
        reveal_with_fuel(xf_rw, 2);
    }
    assert(xf_keeps(s0, s));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some implies grow_wit(
        s0,
        s,
        fs,
        sg,
    ) by {
        lemma_apply_rres(sg, s0, row, Rw::Var(v));
        lemma_rfind_some_kr(apply_rw(sg, row), (sg.row)(v), l);
        let (ft, fm, fr) = rfind_t((sg.row)(v), l)->Some_0;
        let sg2 = Sub {
            ty: |w: u32|
                if w == first {
                    ft
                } else if w == first + 2 {
                    fm
                } else {
                    (sg.ty)(w)
                },
            row: |w: u32|
                if w == first + 1 {
                    fr
                } else {
                    (sg.row)(w)
                },
            tsort: sg.tsort,
            rsort: sg.rsort,
        };
        assert forall|w: u32|
            #[trigger] sub_ty(sg2, w) == if w == first {
                ft
            } else if w == first + 2 {
                fm
            } else {
                sub_ty(sg, w)
            } by {}
        assert forall|w: u32|
            #[trigger] sub_row(sg2, w) == if w == first + 1 {
                fr
            } else {
                sub_row(sg, w)
            } by {}
        assert(rbound(s, v) == Some(g));
        lemma_grow_respects(sg, sg2, s0, s, v, first, l, ft, fm, fr);
        assert(agree(sg, sg2, lim));
        let fs2 = fs.remove(first).insert((first + 2) as u32);
        lemma_fd_grown(s0, s, fs, lim, v, first, l);
        assert forall|x: u32|
            #![trigger full(s, Typ::Var(x))]
            x < lim && bound(s0, x) is None implies {
            &&& kall((sg.ty)(x), apply(sg2, full(s, Typ::Var(x))))
            &&& ps_a(sg2, full(s, Typ::Var(x)))
            &&& ld_t(s, sg2, full(s, Typ::Var(x)))
            &&& af_t(sg2, full(s, Typ::Var(x)))
        } by {
            assert(sub_ty(sg2, x) == sub_ty(sg, x));
            lemma_kall_refl((sg.ty)(x));
        }
        assert forall|w: u32|
            #![trigger full_rw(s, Rw::Var(w))]
            w < lim && rbound(s0, w) is None implies {
            &&& kr_all((sg.row)(w), apply_rw(sg2, full_rw(s, Rw::Var(w))))
            &&& psr_a(sg2, full_rw(s, Rw::Var(w)))
            &&& ldr_d(s, sg2, full_rw(s, Rw::Var(w)))
            &&& afr_t(sg2, full_rw(s, Rw::Var(w)))
        } by {
            assert(sub_row(sg2, w) == sub_row(sg, w));
            if w == v {
                assert(kr_all((sg2.row)(v), apply_rw(sg2, g)));
                reveal_with_fuel(psr_a, 2);
                reveal_with_fuel(ldr_d, 2);
                reveal_with_fuel(afr_t, 2);
            } else {
                lemma_kr_all_refl((sg.row)(w));
            }
        }
        assert forall|w: u32, l2: Seq<char>|
            #![trigger s0.lacks_at(w, u32::MAX, l2)]
            w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l2) implies rl_d(
            s,
            full_rw(s, Rw::Var(w)),
            l2,
        ) by {
            assert(s.lacks_at(w, u32::MAX, l2));
            if w == v {
                assert(l2 != l);
                assert(s.lacks_at((first + 1) as u32, u32::MAX, l2));
                reveal_with_fuel(rl_d, 2);
            }
        }
        assert(carries(s0, s, fs, fs2, sg, sg2, lim));
    }
}

/// A `surface` that leaves the store as it was.
proof fn lemma_grow_out_refl(s0: &Store, row: Rw, l: Seq<char>)
    ensures
        grow_out(s0, s0, row, l),
{
    reveal(grow_out);
    lemma_xf_keeps_refl(s0);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s0, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some implies grow_wit(
        s0,
        s0,
        fs,
        sg,
    ) by {
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
    }
}

/// The function or record arm part way through: under every `fs` and `sg` that `mg_pre_xf` admits
/// for the whole pair, some `sg2` respects `s`, agrees with `sg` below the old limit, and carries
/// the premises from `s0`. The re-choice is empty, since a type in the class `xf_t` has no dead
/// place (`lemma_re_choice_xf`).
#[verifier::opaque]
pub open spec fn mg_mid(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> exists|sg2: Subst, fs2: Set<u32>|
            #![trigger carries(s0, s, fs, fs2, sg, sg2, s0.limit())]
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            }
}

/// The `k`-th pair `unify_funcs` hands to `unify_plain`: an argument of `q` against the same
/// argument of `p`, or, at `k` equal to the arity, the results.
pub open spec fn fn_sub(p: Ty, q: Ty, k: int) -> (Typ, Typ) {
    if k < p->Func_0@.len() {
        (typ_of(q->Func_0@[k]), typ_of(p->Func_0@[k]))
    } else {
        (ret_typ(p), ret_typ(q))
    }
}

/// A call that changes nothing carries everything, with `sg` as its own witness.
proof fn lemma_carries_refl(s0: &Store, fs: Set<u32>, sg: Subst, lim: int)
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

proof fn lemma_xf_keeps_refl(s0: &Store)
    ensures
        xf_keeps(s0, s0),
{
    assert forall|v: u32|
        #![trigger full(s0, Typ::Var(v))]
        v < s0.limit() && bound(s0, v) is None implies xf_t(full(s0, Typ::Var(v))) by {
        lemma_full_leaf(s0, Typ::Var(v));
    }
    assert forall|w: u32|
        #![trigger full_rw(s0, Rw::Var(w))]
        w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s0, Rw::Var(w))) by {
        lemma_full_rw_leaf(s0, Rw::Var(w));
    }
}

/// `mg_step` with the empty re-choice.
proof fn lemma_mg_step_empty(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    a: Typ,
    b: Typ,
)
    requires
        respects(sg2, s),
        agree(sg, sg2, s0.limit()),
        carries(s0, s, fs, fs2, sg, sg2, s0.limit()),
    ensures
        mg_step(s0, s, fs, sg, a, b),
{
    reveal(mg_step);
    lemma_re_choice_empty(s0, sg, a, b);
    assert(re_choice(s0, sg, sg, a, b) && respects(sg2, s) && carries(
        s0,
        s,
        fs,
        fs2,
        sg,
        sg2,
        s0.limit(),
    ));
}

/// A clean run that leaves the store as it was: `unify_plain`'s constant arms and a variable
/// against itself.
pub proof fn lemma_mg_refl(s0: &Store, a: Typ, b: Typ)
    ensures
        mg_out(s0, s0, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s0, fs, sg, a, b) by {
        reveal(mg_pre);
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
        lemma_mg_step_empty(s0, s0, fs, fs, sg, sg, a, b);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s0, fs, sg, a, b) by {
        reveal(mg_pre_xf);
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
        lemma_mg_step_empty(s0, s0, fs, fs, sg, sg, a, b);
    }
    lemma_xf_keeps_refl(s0);
}

/// `t` in the class `xf_t`, and what its variables read as in `s2` too: `full(s2, t)` is.
proof fn lemma_xf_carry(s: &Store, s2: &Store, t: Typ)
    requires
        fin(s2),
        xf_keeps(s, s2),
        xf_t(t),
        free_t(s, t),
        typ_below(t, s.limit()),
    ensures
        xf_t(full(s2, t)),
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
            assert forall|i: int| #![trigger us[i]] 0 <= i < us.len() implies xf_t(us[i]) by {
                assert(typ_below(xs[i], s.limit()));
                assert(free_t(s, xs[i]));
                assert(xf_t(xs[i]));
                lemma_xf_carry(s, s2, xs[i]);
            }
            lemma_xf_carry(s, s2, *r);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_xf_carry_rw(s, s2, r);
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_xf_carry_rw(s, s2, r);
        },
        _ => {
            lemma_full_leaf(s2, t);
        },
    }
}

proof fn lemma_xf_carry_rw(s: &Store, s2: &Store, r: Rw)
    requires
        fin(s2),
        xf_keeps(s, s2),
        xf_rw(r),
        free_rw(s, r),
        rw_below(r, s.limit()),
        rw_fin(s2, r),
    ensures
        xf_rw(full_rw(s2, r)),
    decreases r, 0nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_xf_carry(s, s2, *t);
            lemma_xf_carry_rw(s, s2, *rest);
        },
        Rw::Var(w) => {},
        _ => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// A type that resolves to a recursive type is not in the class `xf_t`.
pub proof fn lemma_xf_head(s: &Store, t: Typ, h: Typ)
    requires
        fin(s),
        res(s, t) == Some(h),
        h is Rec,
    ensures
        !xf_t(full(s, t)),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    assert(full(s, t) == h);
}

/// The bind of `x` to `tt`, in the class `xf_t`: every old variable reads in the class after it.
proof fn lemma_xf_keeps_bind(s0: &Store, s: &Store, x: u32, tt: Typ)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        xf_t(full(s0, tt)),
    ensures
        xf_keeps(s0, s),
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
        v < s0.limit() && bound(s0, v) is None implies xf_t(full(s, Typ::Var(v))) by {
        if v != x {
            assert(bound(s, v) == bound(s0, v));
            lemma_full_leaf(s, Typ::Var(v));
        }
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s, Rw::Var(w))) by {
        assert(leaf_free_rw(Rw::Var(w), Tgt::Ty(x)));
        assert(rbound(s, w) == rbound(s0, w));
        lemma_full_rw_leaf(s, Rw::Var(w));
    }
}

/// The function arm starts with the store as it was.
proof fn lemma_mg_mid_start(s0: &Store, a: Typ, b: Typ)
    ensures
        mg_mid(s0, s0, a, b),
        xf_keeps(s0, s0),
{
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s0, fs, fs2, sg, sg2, s0.limit())]
        {
            &&& respects(sg2, s0)
            &&& agree(sg, sg2, s0.limit())
            &&& carries(s0, s0, fs, fs2, sg, sg2, s0.limit())
        } by {
        reveal(mg_pre_xf);
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
    }
    lemma_xf_keeps_refl(s0);
}

/// The `k`-th sub-pair of a function pair with no rows, read in a later store whose old
/// variables read with no rows: below the old limit, and with no rows itself.
proof fn lemma_mg_func_sub(s0: &Store, s1: &Store, tp: Typ, tq: Typ, p: Ty, q: Ty, k: int)
    requires
        s0.wf(),
        fin(s1),
        extends(s0, s1),
        p is Func,
        q is Func,
        p->Func_0@.len() == q->Func_0@.len(),
        0 <= k <= p->Func_0@.len(),
        res(s0, tp) == Some(typ_of(p)),
        res(s0, tq) == Some(typ_of(q)),
        typ_below(typ_of(p), s0.limit()),
        typ_below(typ_of(q), s0.limit()),
        xf_in(s0, tp, tq),
        xf_keeps(s0, s1),
    ensures
        typ_below(fn_sub(p, q, k).0, s0.limit()),
        typ_below(fn_sub(p, q, k).1, s0.limit()),
        xf_t(full(s0, fn_sub(p, q, k).0)),
        xf_t(full(s0, fn_sub(p, q, k).1)),
        xf_in(s1, fn_sub(p, q, k).0, fn_sub(p, q, k).1),
{
    let (u, v) = fn_sub(p, q, k);
    let n = p->Func_0@.len();
    lemma_func_parts(p, s0.limit());
    lemma_func_parts(q, s0.limit());
    let (xt, yt) = (args_of(p, n), args_of(q, n));
    lemma_full_func(s0, tp, xt, ret_typ(p));
    lemma_full_func(s0, tq, yt, ret_typ(q));
    let (fp, fq) = (full(s0, tp), full(s0, tq));
    assert(fp == Typ::Func(fp->Func_0, fp->Func_1));
    assert(fq == Typ::Func(fq->Func_0, fq->Func_1));
    if k < n {
        assert(xf_t(fq->Func_0[k]));
        assert(xf_t(fp->Func_0[k]));
    }
    lemma_full_free(s0, u);
    lemma_full_free(s0, v);
    lemma_full_below(s0, u, s0.limit());
    lemma_full_below(s0, v, s0.limit());
    lemma_full_full(s0, s1, u);
    lemma_full_full(s0, s1, v);
    lemma_xf_carry(s0, s1, full(s0, u));
    lemma_xf_carry(s0, s1, full(s0, v));
}

/// One sub-call of the function arm: `mg_mid` and `xf_keeps` pass from `s1` to `s2`.
proof fn lemma_mg_func_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    tp: Typ,
    tq: Typ,
    p: Ty,
    q: Ty,
    k: int,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        p is Func,
        q is Func,
        p->Func_0@.len() == q->Func_0@.len(),
        0 <= k <= p->Func_0@.len(),
        res(s0, tp) == Some(typ_of(p)),
        res(s0, tq) == Some(typ_of(q)),
        typ_below(typ_of(p), s0.limit()),
        typ_below(typ_of(q), s0.limit()),
        xf_in(s0, tp, tq),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, tp, tq),
        mg_out(s1, s2, fn_sub(p, q, k).0, fn_sub(p, q, k).1),
    ensures
        mg_mid(s0, s2, tp, tq),
        xf_keeps(s0, s2),
{
    let (u, v) = fn_sub(p, q, k);
    let n = p->Func_0@.len();
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    lemma_mg_func_sub(s0, s1, tp, tq, p, q, k);
    reveal(mg_out);
    assert(mg_call_xf(s1, s2, u, v) && xf_keeps(s1, s2));
    lemma_func_parts(p, lim0);
    lemma_func_parts(q, lim0);
    let (xt, yt) = (args_of(p, n), args_of(q, n));
    lemma_xf_keeps_trans(s0, s1, s2);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, tp, tq)]
        mg_pre_xf(s0, fs, sg, tp, tq) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s2, fs, fs2, sg, sg2, lim0)]
        {
            &&& respects(sg2, s2)
            &&& agree(sg, sg2, lim0)
            &&& carries(s0, s2, fs, fs2, sg, sg2, lim0)
        } by {
        reveal(mg_pre_xf);
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_func_unifies(sg, s0, tp, tq, p, q);
        assert(unifies(sg, u, v));
        lemma_apply_agree(sg, sg1, lim0, u);
        lemma_apply_agree(sg, sg1, lim0, v);
        lemma_full_func(s0, tp, xt, ret_typ(p));
        lemma_full_func(s0, tq, yt, ret_typ(q));
        lemma_prem_one_func(s0, sg, tp, xt, ret_typ(p));
        lemma_prem_one_func(s0, sg, tq, yt, ret_typ(q));
        let (fp, fq) = (full(s0, tp), full(s0, tq));
        assert(fp == Typ::Func(fp->Func_0, fp->Func_1));
        assert(fq == Typ::Func(fq->Func_0, fq->Func_1));
        if k < n {
            assert(fd_t(fs, fq->Func_0[k]));
            assert(fd_t(fs, fp->Func_0[k]));
            assert(prem_one(s0, sg, yt[k]));
            assert(prem_one(s0, sg, xt[k]));
        }
        assert(fd_t(fs, full(s0, u)) && fd_t(fs, full(s0, v)));
        assert(prem_one(s0, sg, u) && prem_one(s0, sg, v));
        lemma_full_below(s0, u, lim0);
        lemma_full_below(s0, v, lim0);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, u);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, v);
        assert(mg_pre_xf(s1, fs1, sg1, u, v));
        reveal(mg_call_xf);
        assert(mg_step(s1, s2, fs1, sg1, u, v));
        reveal(mg_step);
        let (sg1r, sg2, fs2) = choose|sg1r: Subst, sg2: Subst, fs2: Set<u32>|
            {
                &&& re_choice(s1, sg1, sg1r, u, v)
                &&& respects(sg2, s2)
                &&& agree(sg1r, sg2, lim1)
                &&& carries(s1, s2, fs1, fs2, sg1r, sg2, lim1)
            };
        reveal(mg_pre_xf);
        lemma_fd_flags_leaf(fs1, full(s1, u));
        lemma_fd_flags_leaf(fs1, full(s1, v));
        lemma_re_choice_xf(s1, sg1, sg1r, u, v);
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs2, sg, sg1, sg2, lim0, lim1);
        lemma_agree_trans(sg, sg1, sg2, lim0, lim1, lim0);
        assert(respects(sg2, s2) && agree(sg, sg2, lim0) && carries(
            s0,
            s2,
            fs,
            fs2,
            sg,
            sg2,
            lim0,
        ));
    }
}

/// The function or record arm at its end: `mg_mid` gives step 2 with the empty re-choice.
proof fn lemma_mg_mid_done(s0: &Store, s: &Store, a: Typ, b: Typ)
    requires
        xf_in(s0, a, b),
        mg_mid(s0, s, a, b),
        xf_keeps(s0, s),
    ensures
        mg_out(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        let (sg2, fs2) = choose|sg2: Subst, fs2: Set<u32>|
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            };
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, a, b);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, a, b));
    }
}

/// What two stores in sequence keep of the class `xf_t` composes.
proof fn lemma_xf_keeps_trans(s0: &Store, s1: &Store, s2: &Store)
    requires
        s1.wf(),
        fin(s1),
        fin(s2),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        xf_keeps(s0, s1),
        xf_keeps(s1, s2),
    ensures
        xf_keeps(s0, s2),
{
    lemma_full_vars_below(s0, s1, s0.limit(), s1.limit());
    assert forall|w: u32|
        #![trigger full(s2, Typ::Var(w))]
        w < s0.limit() && bound(s0, w) is None implies xf_t(full(s2, Typ::Var(w))) by {
        let x = Typ::Var(w);
        assert(xf_t(full(s1, x)));
        lemma_full_free(s1, x);
        lemma_full_full(s1, s2, x);
        lemma_xf_carry(s1, s2, full(s1, x));
    }
    assert forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s2, Rw::Var(w))) by {
        let x = Rw::Var(w);
        assert(xf_rw(full_rw(s1, x)));
        lemma_full_rw_full(s1, s2, x);
        lemma_xf_carry_rw(s1, s2, full_rw(s1, x));
    }
}

/// `u` and `v` are a part of the pair `a`, `b`, as the field or the rest of a record's entry is:
/// below the limit, in the class `xf_t`, and, under every `fs` and `sg` that `mg_pre_xf` admits for
/// the pair, made the same and meeting the premises and the discipline.
pub open spec fn xf_part(s0: &Store, a: Typ, b: Typ, u: Typ, v: Typ) -> bool {
    &&& typ_below(u, s0.limit())
    &&& typ_below(v, s0.limit())
    &&& xf_t(full(s0, u))
    &&& xf_t(full(s0, v))
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> {
            &&& unifies(sg, u, v)
            &&& prem_one(s0, sg, u)
            &&& prem_one(s0, sg, v)
            &&& fd_t(fs, full(s0, u))
            &&& fd_t(fs, full(s0, v))
        }
}

/// The same for the method flags of an entry: below the limit and, under every `fs` and `sg` that
/// `mg_pre_xf` admits for the pair, made the same and flags under `fs`.
pub open spec fn flag_part(s0: &Store, a: Typ, b: Typ, m1: Typ, m2: Typ) -> bool {
    &&& typ_below(m1, s0.limit())
    &&& typ_below(m2, s0.limit())
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> {
            &&& unifies(sg, m1, m2)
            &&& fd_flag(fs, full(s0, m1))
            &&& fd_flag(fs, full(s0, m2))
        }
}

/// A part of the pair, read in a later store whose old variables keep the class, is in the class.
proof fn lemma_mg_part_sub(s0: &Store, s1: &Store, a: Typ, b: Typ, u: Typ, v: Typ)
    requires
        s0.wf(),
        fin(s0),
        fin(s1),
        extends(s0, s1),
        xf_part(s0, a, b, u, v),
        xf_keeps(s0, s1),
    ensures
        xf_in(s1, u, v),
{
    lemma_full_free(s0, u);
    lemma_full_free(s0, v);
    lemma_full_below(s0, u, s0.limit());
    lemma_full_below(s0, v, s0.limit());
    lemma_full_full(s0, s1, u);
    lemma_full_full(s0, s1, v);
    lemma_xf_carry(s0, s1, full(s0, u));
    lemma_xf_carry(s0, s1, full(s0, v));
}

/// One sub-call on a part of the pair: `mg_mid` and `xf_keeps` pass from `s1` to `s2`.
proof fn lemma_mg_part_step(s0: &Store, s1: &Store, s2: &Store, a: Typ, b: Typ, u: Typ, v: Typ)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        xf_part(s0, a, b, u, v),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, a, b),
        mg_out(s1, s2, u, v),
    ensures
        mg_mid(s0, s2, a, b),
        xf_keeps(s0, s2),
{
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    lemma_mg_part_sub(s0, s1, a, b, u, v);
    reveal(mg_out);
    assert(mg_call_xf(s1, s2, u, v) && xf_keeps(s1, s2));
    lemma_xf_keeps_trans(s0, s1, s2);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s2, fs, fs2, sg, sg2, lim0)]
        {
            &&& respects(sg2, s2)
            &&& agree(sg, sg2, lim0)
            &&& carries(s0, s2, fs, fs2, sg, sg2, lim0)
        } by {
        assert(unifies(sg, u, v) && prem_one(s0, sg, u) && prem_one(s0, sg, v));
        assert(fd_t(fs, full(s0, u)) && fd_t(fs, full(s0, v)));
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_apply_agree(sg, sg1, lim0, u);
        lemma_apply_agree(sg, sg1, lim0, v);
        lemma_full_below(s0, u, lim0);
        lemma_full_below(s0, v, lim0);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, u);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, v);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s1, fs1, sg1, u, v));
        reveal(mg_call_xf);
        assert(mg_step(s1, s2, fs1, sg1, u, v));
        reveal(mg_step);
        let (sg1r, sg2, fs2) = choose|sg1r: Subst, sg2: Subst, fs2: Set<u32>|
            {
                &&& re_choice(s1, sg1, sg1r, u, v)
                &&& respects(sg2, s2)
                &&& agree(sg1r, sg2, lim1)
                &&& carries(s1, s2, fs1, fs2, sg1r, sg2, lim1)
            };
        reveal(mg_pre_xf);
        lemma_fd_flags_leaf(fs1, full(s1, u));
        lemma_fd_flags_leaf(fs1, full(s1, v));
        lemma_re_choice_xf(s1, sg1, sg1r, u, v);
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs2, sg, sg1, sg2, lim0, lim1);
        lemma_agree_trans(sg, sg1, sg2, lim0, lim1, lim0);
        assert(respects(sg2, s2) && agree(sg, sg2, lim0) && carries(
            s0,
            s2,
            fs,
            fs2,
            sg,
            sg2,
            lim0,
        ));
    }
}

/// Step 2 for `unify_flag` from `s0` to `s` on the flags `a` and `b`: every `sg` that respects
/// `s0`, makes the flags the same and reads them as flags under `fs` respects `s` and is its own
/// witness for what the call carries; and the old variables keep the class `xf_t`.
#[verifier::opaque]
pub open spec fn flag_out(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_flag(fs, full(s0, a)) && fd_flag(
            fs,
            full(s0, b),
        ) ==> respects(sg, s) && carries(s0, s, fs, fs, sg, sg, s0.limit())
    &&& fin(s0) ==> xf_keeps(s0, s)
}

/// A flag run that leaves the store as it was.
proof fn lemma_flag_out_refl(s0: &Store, a: Typ, b: Typ)
    ensures
        flag_out(s0, s0, a, b),
{
    reveal(flag_out);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s0, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_flag(fs, full(s0, a)) && fd_flag(
            fs,
            full(s0, b),
        ) implies respects(sg, s0) && carries(s0, s0, fs, fs, sg, sg, s0.limit()) by {
        lemma_carries_refl(s0, fs, sg, s0.limit());
    }
    lemma_xf_keeps_refl(s0);
}

/// `unify_flag`'s bind of the flag variable `x` to the leaf `tt`: the discipline puts `x` in `fs`
/// and makes `tt` a flag, which has no premise to meet.
proof fn lemma_mg_flag_bind(
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        tx == a && tt0 == b || tx == b && tt0 == a,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        leaf_t(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s),
    ensures
        flag_out(s0, s, a, b),
{
    reveal(flag_out);
    if fin(s0) {
        lemma_res_stuck(s0, tx, Typ::Var(x));
        lemma_res_of_stuck(s0, Typ::Var(x));
        lemma_full_res_eq(s0, tx, Typ::Var(x));
        lemma_full_leaf(s0, Typ::Var(x));
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_full_leaf(s0, tt);
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
            respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_flag(fs, full(s0, a))
                && fd_flag(fs, full(s0, b)) implies respects(sg, s) && carries(
            s0,
            s,
            fs,
            fs,
            sg,
            sg,
            s0.limit(),
        ) by {
            assert(respects(sg, s));
            assert(fd_var(fs, fs, x, full(s0, tt)));
            assert(prem_one(s0, sg, tt));
            lemma_carries_bind(s0, s, fs, sg, s0.limit(), x, tt);
        }
        lemma_xf_keeps_bind(s0, s, x, tt);
    }
}

/// A flag of a part, read in a later store, is a flag under the later set.
proof fn lemma_fd_flag_carry(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int, m: Typ)
    requires
        fin(s),
        fin(s2),
        extends(s, s2),
        fd_carries(s, s2, fs, fs2, lim),
        typ_below(full(s, m), lim),
        fd_flag(fs, full(s, m)),
    ensures
        fd_flag(fs2, full(s2, m)),
{
    let u = full(s, m);
    lemma_full_free(s, m);
    lemma_full_full(s, s2, m);
    if let Typ::Var(v) = u {
        assert(fd_var(fs, fs2, v, full(s2, Typ::Var(v))));
    } else {
        lemma_full_leaf(s2, u);
    }
}

/// One `unify_flag` call on the flags of the pair: `mg_mid` and `xf_keeps` pass from `s1` to `s2`,
/// each `sg1` its own witness.
proof fn lemma_mg_flag_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    a: Typ,
    b: Typ,
    m1: Typ,
    m2: Typ,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        flag_part(s0, a, b, m1, m2),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, a, b),
        flag_out(s1, s2, m1, m2),
    ensures
        mg_mid(s0, s2, a, b),
        xf_keeps(s0, s2),
{
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    reveal(flag_out);
    lemma_xf_keeps_trans(s0, s1, s2);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s2, fs, fs2, sg, sg2, lim0)]
        {
            &&& respects(sg2, s2)
            &&& agree(sg, sg2, lim0)
            &&& carries(s0, s2, fs, fs2, sg, sg2, lim0)
        } by {
        assert(unifies(sg, m1, m2) && fd_flag(fs, full(s0, m1)) && fd_flag(fs, full(s0, m2)));
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_apply_agree(sg, sg1, lim0, m1);
        lemma_apply_agree(sg, sg1, lim0, m2);
        lemma_full_below(s0, m1, lim0);
        lemma_full_below(s0, m2, lim0);
        lemma_fd_flag_carry(s0, s1, fs, fs1, lim0, m1);
        lemma_fd_flag_carry(s0, s1, fs, fs1, lim0, m2);
        assert(respects(sg1, s1) && unifies(sg1, m1, m2) && fin(s1));
        assert(fd_flag(fs1, full(s1, m1)) && fd_flag(fs1, full(s1, m2)));
        assert(carries(s1, s2, fs1, fs1, sg1, sg1, lim1));
        assert(respects(sg1, s2));
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs1, sg, sg1, sg1, lim0, lim1);
        lemma_agree_refl(sg1, lim1);
        lemma_agree_trans(sg, sg1, sg1, lim0, lim1, lim0);
        assert(respects(sg1, s2) && agree(sg, sg1, lim0) && carries(
            s0,
            s2,
            fs,
            fs1,
            sg,
            sg1,
            lim0,
        ));
    }
}

/// Step 2 for a presence bind from `s0` to `s` on the presences `a` and `b`: every `sg` that
/// respects `s0`, makes them the same and reads them as types under `fs` respects `s` and is its
/// own witness; and the old variables keep the class `xf_t`.
#[verifier::opaque]
pub open spec fn pres_out(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_t(fs, full(s0, a)) && fd_t(
            fs,
            full(s0, b),
        ) ==> respects(sg, s) && carries(s0, s, fs, fs, sg, sg, s0.limit())
    &&& fin(s0) ==> xf_keeps(s0, s)
}

/// A presence run that leaves the store as it was.
proof fn lemma_pres_out_refl(s0: &Store, a: Typ, b: Typ)
    ensures
        pres_out(s0, s0, a, b),
{
    reveal(pres_out);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s0, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_t(fs, full(s0, a)) && fd_t(
            fs,
            full(s0, b),
        ) implies respects(sg, s0) && carries(s0, s0, fs, fs, sg, sg, s0.limit()) by {
        lemma_carries_refl(s0, fs, sg, s0.limit());
    }
    lemma_xf_keeps_refl(s0);
}

/// A bind of the presence variable `x` to the leaf `tt`: the discipline keeps `x` out of `fs`, and
/// a leaf has no premise to meet.
proof fn lemma_mg_pres_bind(
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        tx == a && tt0 == b || tx == b && tt0 == a,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        leaf_t(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s),
    ensures
        pres_out(s0, s, a, b),
{
    reveal(pres_out);
    if fin(s0) {
        lemma_res_stuck(s0, tx, Typ::Var(x));
        lemma_res_of_stuck(s0, Typ::Var(x));
        lemma_full_res_eq(s0, tx, Typ::Var(x));
        lemma_full_leaf(s0, Typ::Var(x));
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_full_leaf(s0, tt);
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
            respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_t(fs, full(s0, a)) && fd_t(
                fs,
                full(s0, b),
            ) implies respects(sg, s) && carries(s0, s, fs, fs, sg, sg, s0.limit()) by {
            assert(respects(sg, s));
            assert(fd_var(fs, fs, x, full(s0, tt)));
            assert(prem_one(s0, sg, tt));
            lemma_carries_bind(s0, s, fs, sg, s0.limit(), x, tt);
        }
        lemma_xf_keeps_bind(s0, s, x, tt);
    }
}

/// The presences of an entry, as a part of the pair: below the limit and, under every `fs` and
/// `sg` that `mg_pre_xf` admits for the pair, made the same and types under `fs`.
pub open spec fn pres_part(s0: &Store, a: Typ, b: Typ, p: Typ, q: Typ) -> bool {
    &&& typ_below(p, s0.limit())
    &&& typ_below(q, s0.limit())
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> {
            &&& unifies(sg, p, q)
            &&& fd_t(fs, full(s0, p))
            &&& fd_t(fs, full(s0, q))
        }
}

/// One presence bind on the presences of the pair: `mg_mid` and `xf_keeps` pass from `s1` to
/// `s2`, each `sg1` its own witness.
proof fn lemma_mg_pres_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    a: Typ,
    b: Typ,
    p: Typ,
    q: Typ,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        pres_part(s0, a, b, p, q),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, a, b),
        pres_out(s1, s2, p, q),
    ensures
        mg_mid(s0, s2, a, b),
        xf_keeps(s0, s2),
{
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    reveal(pres_out);
    lemma_xf_keeps_trans(s0, s1, s2);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s2, fs, fs2, sg, sg2, lim0)]
        {
            &&& respects(sg2, s2)
            &&& agree(sg, sg2, lim0)
            &&& carries(s0, s2, fs, fs2, sg, sg2, lim0)
        } by {
        assert(unifies(sg, p, q) && fd_t(fs, full(s0, p)) && fd_t(fs, full(s0, q)));
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_apply_agree(sg, sg1, lim0, p);
        lemma_apply_agree(sg, sg1, lim0, q);
        lemma_full_below(s0, p, lim0);
        lemma_full_below(s0, q, lim0);
        lemma_full_free(s0, p);
        lemma_full_free(s0, q);
        lemma_fd_carry_t(s0, s1, fs, fs1, lim0, full(s0, p));
        lemma_fd_carry_t(s0, s1, fs, fs1, lim0, full(s0, q));
        lemma_full_full(s0, s1, p);
        lemma_full_full(s0, s1, q);
        assert(respects(sg1, s1) && unifies(sg1, p, q) && fin(s1));
        assert(fd_t(fs1, full(s1, p)) && fd_t(fs1, full(s1, q)));
        assert(carries(s1, s2, fs1, fs1, sg1, sg1, lim1));
        assert(respects(sg1, s2));
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs1, sg, sg1, sg1, lim0, lim1);
        lemma_agree_refl(sg1, lim1);
        lemma_agree_trans(sg, sg1, sg1, lim0, lim1, lim0);
        assert(respects(sg1, s2) && agree(sg, sg1, lim0) && carries(
            s0,
            s2,
            fs,
            fs1,
            sg,
            sg1,
            lim0,
        ));
    }
}

/// Step 2 for a call whose inputs need not be in the class `xf_t`: `mg_call`, `mg_call_xf`, and the
/// class kept by what the old variables read as.
#[verifier::opaque]
pub open spec fn mg_res(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& mg_call(s0, s, a, b)
    &&& mg_call_xf(s0, s, a, b)
    &&& xf_keeps(s0, s)
}

/// An arm at its end: `mg_mid` gives step 2 with the empty re-choice, whatever class the inputs
/// are in.
proof fn lemma_mg_mid_res(s0: &Store, s: &Store, a: Typ, b: Typ)
    requires
        mg_mid(s0, s, a, b),
        xf_keeps(s0, s),
    ensures
        mg_res(s0, s, a, b),
{
    reveal(mg_res);
    reveal(mg_call);
    reveal(mg_call_xf);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        let (sg2, fs2) = choose|sg2: Subst, fs2: Set<u32>|
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            };
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, a, b);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, a, b));
    }
}

/// The parts of a pair of records one of which resolves to an entry of uncertain presence and the
/// other to the empty row (`left` when the entry is in the first): every `sg` that makes the records
/// the same reads the presence as absent, and the record of the row behind the entry, against the
/// record of the empty side, is a part of the pair.
proof fn lemma_absent_parts(s0: &Store, ra: Rw, rb: Rw, h: Rw, left: bool)
    requires
        fin(s0),
        h is Maybe,
        left ==> rres(s0, ra) == Some(h) && rres(s0, rb) == Some(Rw::Empty),
        !left ==> rres(s0, rb) == Some(h) && rres(s0, ra) == Some(Rw::Empty),
        rw_below(ra, s0.limit()),
        rw_below(rb, s0.limit()),
        rw_below(h, s0.limit()),
        xf_t(full(s0, Typ::Record(*h->Maybe_4))),
    ensures
        pres_part(s0, Typ::Record(ra), Typ::Record(rb), *h->Maybe_1, Typ::Bool),
        left ==> xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(*h->Maybe_4),
            Typ::Record(rb),
        ),
        !left ==> xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(ra),
            Typ::Record(*h->Maybe_4),
        ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let (re, rc) = if left {
        (ra, rb)
    } else {
        (rb, ra)
    };
    let (te, tc) = (Typ::Record(re), Typ::Record(rc));
    let (l, p, f, m, n) = (h->Maybe_0, *h->Maybe_1, *h->Maybe_2, *h->Maybe_3, *h->Maybe_4);
    let tn = Typ::Record(n);
    reveal_with_fuel(rw_below, 2);
    lemma_res_of_stuck(s0, te);
    lemma_full_record(s0, te, re);
    lemma_row_fin(s0, te);
    lemma_full_rw_maybe(s0, re, l, p, f, m, n);
    lemma_rest_fin(s0, re);
    lemma_res_of_stuck(s0, tn);
    lemma_full_record(s0, tn, n);
    lemma_res_of_stuck(s0, tc);
    lemma_full_record(s0, tc, rc);
    lemma_row_fin(s0, tc);
    lemma_rres_stuck(s0, rc, Rw::Empty);
    lemma_rres_of_stuck(s0, Rw::Empty);
    lemma_full_rw_res_eq(s0, Rw::Empty, rc);
    lemma_full_rw_leaf(s0, Rw::Empty);
    assert(full(s0, tc) == Typ::Record(Rw::Empty));
    lemma_res_of_stuck(s0, Typ::Bool);
    lemma_full_leaf(s0, Typ::Bool);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& unifies(sg, p, Typ::Bool)
        &&& unifies(sg, tn, tc)
        &&& unifies(sg, tc, tn)
        &&& prem_one(s0, sg, tn)
        &&& prem_one(s0, sg, tc)
        &&& fd_t(fs, full(s0, p))
        &&& fd_t(fs, full(s0, Typ::Bool))
        &&& fd_t(fs, full(s0, tn))
        &&& fd_t(fs, full(s0, tc))
    } by {
        reveal(mg_pre_xf);
        let (ae, ac, ah) = (apply_rw(sg, re), apply_rw(sg, rc), apply_rw(sg, h));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        assert(kr_all(apply_rw(sg, ra), apply_rw(sg, rb)));
        if !left {
            lemma_kr_all_sym(apply_rw(sg, ra), apply_rw(sg, rb));
        }
        assert(kr_all(ae, ac));
        lemma_apply_rres(sg, s0, re, h);
        lemma_apply_rres(sg, s0, rc, Rw::Empty);
        lemma_kr_all_sym(ae, ah);
        lemma_kr_all_trans(ah, ae, ac);
        lemma_kr_all_trans(ah, ac, Rw::Empty);
        lemma_kr_all_sym(ah, Rw::Empty);
        lemma_kr_all_end(Rw::Empty, ah);
        let (pp, ff, mm, nn) = (apply(sg, p), apply(sg, f), apply(sg, m), apply_rw(sg, n));
        assert(ah == Rw::Maybe(l, Box::new(pp), Box::new(ff), Box::new(mm), Box::new(nn)));
        assert(rcols(ah, l).len() == 0);
        assert(pp == Typ::Bool && rcols(nn, l).len() == 0 && rtail(nn) == Rw::Empty);
        lemma_kall_refl(Typ::Bool);
        lemma_kr_all_abs(l, ff, mm, nn);
        lemma_kr_all_sym(ah, nn);
        lemma_kr_all_trans(nn, ah, Rw::Empty);
        lemma_kr_all_sym(ac, Rw::Empty);
        lemma_kr_all_trans(nn, Rw::Empty, ac);
        lemma_kr_all_sym(nn, ac);
        lemma_kall_rows(nn, ac);
        lemma_kall_rows(ac, nn);
        lemma_prem_one_record(s0, sg, te, re);
        lemma_prem_rw_maybe(s0, sg, re, l, p, f, m, n);
        lemma_prem_one_record(s0, sg, tn, n);
        assert(prem_one(s0, sg, te) && prem_one(s0, sg, tc));
        assert(fd_t(fs, full(s0, te)));
        assert(fd_rw(fs, full_rw(s0, re)));
    }
    assert(typ_below(p, s0.limit()));
    assert(typ_below(Typ::Bool, s0.limit()));
    assert(typ_below(tn, s0.limit()));
    assert(typ_below(tc, s0.limit()));
    assert(xf_rw(Rw::Empty));
    assert(xf_t(full(s0, tc)));
}

/// The presence of an entry: `Unit` for an extension.
pub open spec fn pres_of(h: Rw) -> Typ {
    match h {
        Rw::Maybe(_, p, _, _, _) => *p,
        _ => Typ::Unit,
    }
}

/// The extension with the parts of an entry.
pub open spec fn as_ext(h: Rw) -> Rw {
    match h {
        Rw::Maybe(l, _, t, m, rest) => Rw::Ext(l, t, m, rest),
        _ => h,
    }
}

/// The field of the entry `h`, and the record of the row behind it, read through a finite store,
/// are in the class `xf_t`.
pub open spec fn ent_xf(s: &Store, h: Rw) -> bool {
    &&& xf_t(full(s, *as_ext(h)->Ext_1))
    &&& xf_t(full(s, Typ::Record(*as_ext(h)->Ext_3)))
}

/// Two entries of uncertain presence for which `unify_entries` claims step 2: the field and rest of
/// each are in the class `xf_t`, and one field reads as an open variable, so the fields are
/// unified and not settled absent.
pub open spec fn mm_ok(s: &Store, ha: Rw, hb: Rw) -> bool {
    &&& ha is Maybe
    &&& hb is Maybe
    &&& ent_xf(s, ha)
    &&& ent_xf(s, hb)
    &&& open_t(s, *ha->Maybe_2) || open_t(s, *hb->Maybe_2)
}

/// An entry of uncertain presence related to an extension of its label is present.
proof fn lemma_kr_maybe_ext(l: Seq<char>, p: Typ, t: Typ, m: Typ, r: Rw, u: Typ, m2: Typ, r2: Rw)
    requires
        kr_all(
            Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r)),
            Rw::Ext(l, Box::new(u), Box::new(m2), Box::new(r2)),
        ),
    ensures
        p == Typ::Unit,
{
    let ra = Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r));
    let rb = Rw::Ext(l, Box::new(u), Box::new(m2), Box::new(r2));
    assert(rperm(kt_eq(0), ra, rb));
    assert(cols_rel(kt_eq(0), rcols(ra, l), rcols(rb, l)));
    let q = rcols(rb, l);
    assert(q == seq![(Typ::Unit, u, m2)].add(rcols(r2, l)));
    assert(q[0] == (Typ::Unit, u, m2));
    let pz = rcols(ra, l);
    assert(pz.len() == q.len());
    assert(pz == seq![(p, t, m)].add(rcols(r, l)));
    assert(pz[0] == (p, t, m));
    assert(erel(kt_eq(0), pz[0], q[0]));
}

/// The parts of the entry `h` that the record of `r` resolves to: its premises and its discipline
/// are on the field, the flag, the presence and the record of the row behind it.
proof fn lemma_entry_side(s0: &Store, sg: Subst, fs: Set<u32>, r: Rw, h: Rw)
    requires
        fin(s0),
        rres(s0, r) == Some(h),
        h is Ext || h is Maybe,
    ensures
        prem_one(s0, sg, Typ::Record(r)) ==> prem_one(s0, sg, *as_ext(h)->Ext_1) && prem_one(
            s0,
            sg,
            Typ::Record(*as_ext(h)->Ext_3),
        ),
        fd_t(fs, full(s0, Typ::Record(r))) ==> {
            &&& fd_t(fs, full(s0, *as_ext(h)->Ext_1))
            &&& fd_flag(fs, full(s0, *as_ext(h)->Ext_2))
            &&& fd_t(fs, full(s0, Typ::Record(*as_ext(h)->Ext_3)))
            &&& fd_t(fs, full(s0, pres_of(h)))
        },
{
    let t = Typ::Record(r);
    let e = as_ext(h);
    let (l, f, m, n) = (e->Ext_0, *e->Ext_1, *e->Ext_2, *e->Ext_3);
    let tn = Typ::Record(n);
    lemma_res_of_stuck(s0, t);
    lemma_full_record(s0, t, r);
    lemma_row_fin(s0, t);
    lemma_prem_one_record(s0, sg, t, r);
    lemma_rest_fin(s0, r);
    lemma_res_of_stuck(s0, tn);
    lemma_full_record(s0, tn, n);
    lemma_prem_one_record(s0, sg, tn, n);
    lemma_res_of_stuck(s0, Typ::Unit);
    lemma_full_leaf(s0, Typ::Unit);
    if h is Maybe {
        let p = *h->Maybe_1;
        lemma_full_rw_maybe(s0, r, l, p, f, m, n);
        lemma_prem_rw_maybe(s0, sg, r, l, p, f, m, n);
    } else {
        lemma_full_rw_ext(s0, r, l, f, m, n);
        lemma_prem_rw_ext(s0, sg, r, l, f, m, n);
    }
    if fd_t(fs, full(s0, t)) {
        assert(fd_rw(fs, full_rw(s0, r)));
    }
}

/// The parts of a pair of records that resolve to entries of one label, at most one of them of
/// uncertain presence: every `sg` that makes the records the same reads that entry as present, and
/// the presences, the flags, the fields and the records of the rows behind the entries are parts.
proof fn lemma_entries_parts(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        ha is Ext || ha is Maybe,
        hb is Ext || hb is Maybe,
        !(ha is Maybe && hb is Maybe),
        as_ext(ha)->Ext_0 == as_ext(hb)->Ext_0,
        rw_below(ha, s0.limit()),
        rw_below(hb, s0.limit()),
        ent_xf(s0, ha),
        ent_xf(s0, hb),
    ensures
        pres_part(s0, Typ::Record(ra), Typ::Record(rb), pres_of(ha), pres_of(hb)),
        flag_part(s0, Typ::Record(ra), Typ::Record(rb), *as_ext(ha)->Ext_2, *as_ext(hb)->Ext_2),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), *as_ext(ha)->Ext_1, *as_ext(hb)->Ext_1),
        xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(*as_ext(ha)->Ext_3),
            Typ::Record(*as_ext(hb)->Ext_3),
        ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let (ea, eb) = (as_ext(ha), as_ext(hb));
    let l = ea->Ext_0;
    reveal_with_fuel(rw_below, 2);
    assert(typ_below(pres_of(ha), s0.limit()));
    assert(typ_below(pres_of(hb), s0.limit()));
    assert(rw_below(*ea->Ext_3, s0.limit()));
    assert(rw_below(*eb->Ext_3, s0.limit()));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& unifies(sg, pres_of(ha), pres_of(hb))
        &&& unifies(sg, *ea->Ext_1, *eb->Ext_1)
        &&& unifies(sg, *ea->Ext_2, *eb->Ext_2)
        &&& unifies(sg, Typ::Record(*ea->Ext_3), Typ::Record(*eb->Ext_3))
        &&& prem_one(s0, sg, *ea->Ext_1)
        &&& prem_one(s0, sg, *eb->Ext_1)
        &&& prem_one(s0, sg, Typ::Record(*ea->Ext_3))
        &&& prem_one(s0, sg, Typ::Record(*eb->Ext_3))
        &&& fd_t(fs, full(s0, pres_of(ha)))
        &&& fd_t(fs, full(s0, pres_of(hb)))
        &&& fd_t(fs, full(s0, *ea->Ext_1))
        &&& fd_t(fs, full(s0, *eb->Ext_1))
        &&& fd_flag(fs, full(s0, *ea->Ext_2))
        &&& fd_flag(fs, full(s0, *eb->Ext_2))
        &&& fd_t(fs, full(s0, Typ::Record(*ea->Ext_3)))
        &&& fd_t(fs, full(s0, Typ::Record(*eb->Ext_3)))
    } by {
        reveal(mg_pre_xf);
        lemma_entry_side(s0, sg, fs, ra, ha);
        lemma_entry_side(s0, sg, fs, rb, hb);
        let (aa, ab) = (apply_rw(sg, ra), apply_rw(sg, rb));
        let (ah, bh) = (apply_rw(sg, ha), apply_rw(sg, hb));
        let (ae, be) = (apply_rw(sg, ea), apply_rw(sg, eb));
        lemma_kall_rows(aa, ab);
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_apply_rres(sg, s0, rb, hb);
        lemma_kr_all_sym(aa, ah);
        lemma_kr_all_trans(ah, aa, ab);
        lemma_kr_all_trans(ah, ab, bh);
        if ha is Maybe {
            lemma_kr_maybe_ext(
                l,
                apply(sg, *ha->Maybe_1),
                apply(sg, *ha->Maybe_2),
                apply(sg, *ha->Maybe_3),
                apply_rw(sg, *ha->Maybe_4),
                apply(sg, *hb->Ext_1),
                apply(sg, *hb->Ext_2),
                apply_rw(sg, *hb->Ext_3),
            );
            lemma_kr_all_pre(
                l,
                apply(sg, *ha->Maybe_2),
                apply(sg, *ha->Maybe_3),
                apply_rw(sg, *ha->Maybe_4),
            );
        } else {
            lemma_kr_all_refl(ah);
        }
        assert(kr_all(ah, ae));
        lemma_kr_all_sym(ah, bh);
        if hb is Maybe {
            lemma_kr_maybe_ext(
                l,
                apply(sg, *hb->Maybe_1),
                apply(sg, *hb->Maybe_2),
                apply(sg, *hb->Maybe_3),
                apply_rw(sg, *hb->Maybe_4),
                apply(sg, *ha->Ext_1),
                apply(sg, *ha->Ext_2),
                apply_rw(sg, *ha->Ext_3),
            );
            lemma_kr_all_pre(
                l,
                apply(sg, *hb->Maybe_2),
                apply(sg, *hb->Maybe_3),
                apply_rw(sg, *hb->Maybe_4),
            );
        } else {
            lemma_kr_all_refl(bh);
        }
        assert(kr_all(bh, be));
        lemma_kr_all_sym(ah, ae);
        lemma_kr_all_trans(ae, ah, bh);
        lemma_kr_all_trans(ae, bh, be);
        lemma_kr_all_cons(
            l,
            apply(sg, *ea->Ext_1),
            apply(sg, *ea->Ext_2),
            apply_rw(sg, *ea->Ext_3),
            apply(sg, *eb->Ext_1),
            apply(sg, *eb->Ext_2),
            apply_rw(sg, *eb->Ext_3),
        );
        lemma_kall_rows(apply_rw(sg, *ea->Ext_3), apply_rw(sg, *eb->Ext_3));
        assert(apply(sg, pres_of(ha)) == Typ::Unit);
        assert(apply(sg, pres_of(hb)) == Typ::Unit);
        lemma_kall_refl(Typ::Unit);
        assert(prem_one(s0, sg, ta) && prem_one(s0, sg, tb));
        assert(fd_t(fs, full(s0, ta)) && fd_t(fs, full(s0, tb)));
    }
}

/// Two entries of uncertain presence of one label heading rows that `eq` relates: the presences
/// are the same, the rows behind them are related, and so are the fields and flags unless the
/// presence is `Bool`.
proof fn lemma_rperm_maybes(
    eq: spec_fn(Typ, Typ) -> bool,
    l: Seq<char>,
    p: Typ,
    t: Typ,
    m: Typ,
    r: Rw,
    q: Typ,
    u: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        rperm(
            eq,
            Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r)),
            Rw::Maybe(l, Box::new(q), Box::new(u), Box::new(m2), Box::new(r2)),
        ),
    ensures
        p == q,
        p != Typ::Bool ==> eq(t, u) && eq(m, m2),
        rperm(eq, r, r2),
{
    let ra = Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r));
    let rb = Rw::Maybe(l, Box::new(q), Box::new(u), Box::new(m2), Box::new(r2));
    let (x, y) = (rcols(ra, l), rcols(rb, l));
    assert(cols_rel(eq, x, y));
    let da = p == Typ::Bool && rcols(r, l).len() == 0 && rtail(r) == Rw::Empty;
    let db = q == Typ::Bool && rcols(r2, l).len() == 0 && rtail(r2) == Rw::Empty;
    if !da {
        assert(x == seq![(p, t, m)].add(rcols(r, l)));
        assert(x[0] == (p, t, m));
    }
    if !db {
        assert(y == seq![(q, u, m2)].add(rcols(r2, l)));
        assert(y[0] == (q, u, m2));
    }
    assert(da == db);
    if !da {
        assert(erel(eq, x[0], y[0]));
    }
    assert(rtail(ra) == rtail(r) && rtail(rb) == rtail(r2));
    assert forall|l2: Seq<char>| #[trigger] cols_rel(eq, rcols(r, l2), rcols(r2, l2)) by {
        assert(cols_rel(eq, rcols(ra, l2), rcols(rb, l2)));
        if l2 == l && !da {
            let (xr, yr) = (rcols(r, l), rcols(r2, l));
            assert(xr =~= x.drop_first());
            assert(yr =~= y.drop_first());
            assert forall|i: int| #![trigger xr[i], yr[i]] 0 <= i < xr.len() implies erel(
                eq,
                xr[i],
                yr[i],
            ) by {
                assert(xr[i] == x[i + 1] && yr[i] == y[i + 1]);
            }
        }
    }
}

/// `lemma_rperm_maybes` at every depth.
proof fn lemma_kr_maybes(
    l: Seq<char>,
    p: Typ,
    t: Typ,
    m: Typ,
    r: Rw,
    q: Typ,
    u: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        kr_all(
            Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r)),
            Rw::Maybe(l, Box::new(q), Box::new(u), Box::new(m2), Box::new(r2)),
        ),
    ensures
        p == q,
        p != Typ::Bool ==> kall(t, u) && kall(m, m2),
        kr_all(r, r2),
{
    let ra = Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r));
    let rb = Rw::Maybe(l, Box::new(q), Box::new(u), Box::new(m2), Box::new(r2));
    assert(rperm(kt_eq(0), ra, rb));
    lemma_rperm_maybes(kt_eq(0), l, p, t, m, r, q, u, m2, r2);
    assert forall|n: nat| #[trigger] rperm(kt_eq(n), r, r2) by {
        assert(rperm(kt_eq(n), ra, rb));
        lemma_rperm_maybes(kt_eq(n), l, p, t, m, r, q, u, m2, r2);
    }
    if p != Typ::Bool {
        assert forall|n: nat| #[trigger] kt(n, t, u) by {
            assert(rperm(kt_eq(n), ra, rb));
            lemma_rperm_maybes(kt_eq(n), l, p, t, m, r, q, u, m2, r2);
        }
        assert forall|n: nat| #[trigger] kt(n, m, m2) by {
            assert(rperm(kt_eq(n), ra, rb));
            lemma_rperm_maybes(kt_eq(n), l, p, t, m, r, q, u, m2, r2);
        }
    }
}

/// Two records that agree and start with entries of one label, one of which reads absent: the
/// fields are the same, and so are the flags (`AgDead`).
proof fn lemma_ag_dead_head(
    n: nat,
    l: Seq<char>,
    p1: Typ,
    t1: Typ,
    m1: Typ,
    r1: Rw,
    p2: Typ,
    t2: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        ag_n(
            n,
            Typ::Record(Rw::Maybe(l, Box::new(p1), Box::new(t1), Box::new(m1), Box::new(r1))),
            Typ::Record(Rw::Maybe(l, Box::new(p2), Box::new(t2), Box::new(m2), Box::new(r2))),
        ),
        p1 == Typ::Bool || p2 == Typ::Bool,
    ensures
        kall(t1, t2),
        kall(m1, m2),
{
    let ra = Rw::Maybe(l, Box::new(p1), Box::new(t1), Box::new(m1), Box::new(r1));
    let rb = Rw::Maybe(l, Box::new(p2), Box::new(t2), Box::new(m2), Box::new(r2));
    reveal_with_fuel(ag_n, 2);
    assert(n > 0);
    let k = (n - 1) as nat;
    lemma_ag_record(k, ra, rb);
    assert(k + 1 == n);
    lemma_ag_rows_at(k, ra, rb, l);
    let (xs, ys) = (rents(ra, l), rents(rb, l));
    assert(xs == seq![(p1 == Typ::Bool, t1, m1)].add(rents(r1, l)));
    assert(ys == seq![(p2 == Typ::Bool, t2, m2)].add(rents(r2, l)));
    assert(xs[0] == (p1 == Typ::Bool, t1, m1));
    assert(ys[0] == (p2 == Typ::Bool, t2, m2));
    assert(ag_l(k, xs, ys));
}

/// A presence whose image under `sg`, read through the store, is `Unit` or `Bool` reads as a
/// leaf, meets the premises, and has that image itself.
proof fn lemma_pres_leaf(s0: &Store, sg: Subst, p: Typ)
    requires
        fin(s0),
        respects(sg, s0),
        apply(sg, full(s0, p)) == Typ::Unit || apply(sg, full(s0, p)) == Typ::Bool,
    ensures
        leaf_t(full(s0, p)),
        prem_one(s0, sg, p),
        apply(sg, p) == apply(sg, full(s0, p)),
{
    let fp = full(s0, p);
    assert(leaf_t(fp));
    assert(ps_a(sg, fp) && ld_t(s0, sg, fp) && af_t(sg, fp) && flags_leaf(fp));
    lemma_apply_full(sg, s0, p);
    lemma_kall_sym(apply(sg, p), apply(sg, fp));
    lemma_kall_pres(apply(sg, fp), apply(sg, p));
}

/// The function from `xs` to `Unit`. A pair of these reads several parts of a call as one pair
/// for `mg_mid` when the call's own inputs are not in the class `xf_t`.
pub open spec fn vpair(xs: Seq<Typ>) -> Typ {
    Typ::Func(xs, Box::new(Typ::Unit))
}

/// `sg` makes `u` and `v` the same, and they meet the premises and the discipline.
pub open spec fn part_ok(s0: &Store, fs: Set<u32>, sg: Subst, u: Typ, v: Typ) -> bool {
    &&& unifies(sg, u, v)
    &&& prem_one(s0, sg, u)
    &&& prem_one(s0, sg, v)
    &&& fd_t(fs, full(s0, u))
    &&& fd_t(fs, full(s0, v))
}

/// `mg_pre_xf` of two `vpair`s is `part_ok` of each pair of arguments.
proof fn lemma_vpair(s0: &Store, fs: Set<u32>, sg: Subst, us: Seq<Typ>, vs: Seq<Typ>)
    requires
        fin(s0),
        us.len() == vs.len(),
    ensures
        mg_pre_xf(s0, fs, sg, vpair(us), vpair(vs)) <==> (respects(sg, s0) && forall|i: int|
            0 <= i < us.len() ==> #[trigger] part_ok(s0, fs, sg, us[i], vs[i])),
{
    reveal(mg_pre_xf);
    let (a, b) = (vpair(us), vpair(vs));
    lemma_res_of_stuck(s0, a);
    lemma_res_of_stuck(s0, b);
    lemma_full_func(s0, a, us, Typ::Unit);
    lemma_full_func(s0, b, vs, Typ::Unit);
    lemma_res_of_stuck(s0, Typ::Unit);
    lemma_full_leaf(s0, Typ::Unit);
    lemma_prem_one_func(s0, sg, a, us, Typ::Unit);
    lemma_prem_one_func(s0, sg, b, vs, Typ::Unit);
    let (fa, fb) = (full(s0, a), full(s0, b));
    let (aa, ab) = (apply(sg, a), apply(sg, b));
    reveal_with_fuel(apply, 2);
    reveal_with_fuel(fd_t, 2);
    assert(aa->Func_0.len() == us.len() && *aa->Func_1 == Typ::Unit);
    assert(ab->Func_0.len() == vs.len() && *ab->Func_1 == Typ::Unit);
    assert(aa == Typ::Func(aa->Func_0, aa->Func_1) && ab == Typ::Func(ab->Func_0, ab->Func_1));
    assert(fa == Typ::Func(fa->Func_0, fa->Func_1) && fb == Typ::Func(fb->Func_0, fb->Func_1));
    assert(*fa->Func_1 == Typ::Unit && *fb->Func_1 == Typ::Unit);
    lemma_kall_func(aa->Func_0, *aa->Func_1, ab->Func_0, *ab->Func_1);
    lemma_kall_refl(Typ::Unit);
    assert(prem_one(s0, sg, Typ::Unit));
    if mg_pre_xf(s0, fs, sg, a, b) {
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] part_ok(
            s0,
            fs,
            sg,
            us[i],
            vs[i],
        ) by {
            assert(aa->Func_0[i] == apply(sg, us[i]));
            assert(ab->Func_0[i] == apply(sg, vs[i]));
            assert(kall(aa->Func_0[i], ab->Func_0[i]));
            assert(prem_one(s0, sg, us[i]) && prem_one(s0, sg, vs[i]));
            assert(fd_t(fs, fa->Func_0[i]) && fd_t(fs, fb->Func_0[i]));
        }
    }
    if respects(sg, s0) && forall|i: int|
        0 <= i < us.len() ==> #[trigger] part_ok(s0, fs, sg, us[i], vs[i]) {
        assert forall|i: int| 0 <= i < aa->Func_0.len() implies #[trigger] kall(
            aa->Func_0[i],
            ab->Func_0[i],
        ) by {
            assert(part_ok(s0, fs, sg, us[i], vs[i]));
        }
        assert(kall(aa, ab));
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] prem_one(s0, sg, us[i]) by {
            assert(part_ok(s0, fs, sg, us[i], vs[i]));
        }
        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] prem_one(s0, sg, vs[i]) by {
            assert(part_ok(s0, fs, sg, us[i], vs[i]));
        }
        assert forall|i: int| 0 <= i < fa->Func_0.len() implies fd_t(
            fs,
            #[trigger] fa->Func_0[i],
        ) by {
            assert(part_ok(s0, fs, sg, us[i], vs[i]));
        }
        assert forall|i: int| 0 <= i < fb->Func_0.len() implies fd_t(
            fs,
            #[trigger] fb->Func_0[i],
        ) by {
            assert(part_ok(s0, fs, sg, us[i], vs[i]));
        }
        assert(fd_t(fs, fa) && fd_t(fs, fb));
    }
}

/// The `i`-th arguments of two `vpair`s are a part of the pair, and the pair's premises give
/// theirs.
proof fn lemma_vpair_part(s0: &Store, us: Seq<Typ>, vs: Seq<Typ>, i: int)
    requires
        fin(s0),
        us.len() == vs.len(),
        0 <= i < us.len(),
        typ_below(us[i], s0.limit()),
        typ_below(vs[i], s0.limit()),
    ensures
        pres_part(s0, vpair(us), vpair(vs), us[i], vs[i]),
        xf_t(full(s0, us[i])) && xf_t(full(s0, vs[i])) ==> xf_part(
            s0,
            vpair(us),
            vpair(vs),
            us[i],
            vs[i],
        ),
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, vpair(us), vpair(vs))]
            mg_pre_xf(s0, fs, sg, vpair(us), vpair(vs)) ==> mg_pre_xf(s0, fs, sg, us[i], vs[i]),
{
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, vpair(us), vpair(vs))]
        mg_pre_xf(s0, fs, sg, vpair(us), vpair(vs)) implies part_ok(s0, fs, sg, us[i], vs[i])
        && mg_pre_xf(s0, fs, sg, us[i], vs[i]) by {
        lemma_vpair(s0, fs, sg, us, vs);
        assert(part_ok(s0, fs, sg, us[i], vs[i]));
        reveal(mg_pre_xf);
    }
}

/// A part of one pair is a part of any pair whose premises give the first pair's.
proof fn lemma_part_weaken(s0: &Store, a: Typ, b: Typ, a2: Typ, b2: Typ, u: Typ, v: Typ)
    requires
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, a2, b2)]
            mg_pre_xf(s0, fs, sg, a2, b2) ==> mg_pre_xf(s0, fs, sg, a, b),
    ensures
        xf_part(s0, a, b, u, v) ==> xf_part(s0, a2, b2, u, v),
        flag_part(s0, a, b, u, v) ==> flag_part(s0, a2, b2, u, v),
        pres_part(s0, a, b, u, v) ==> pres_part(s0, a2, b2, u, v),
{
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a2, b2)]
        mg_pre_xf(s0, fs, sg, a2, b2) implies mg_pre_xf(s0, fs, sg, a, b) by {}
}

/// The parts `unify_entries` unifies for two entries of uncertain presence, as one function: the
/// entry read as an extension, and its presence.
pub open spec fn mm_v(h: Rw) -> Typ {
    vpair(seq![Typ::Record(as_ext(h)), pres_of(h)])
}

/// The presences, flags, fields and rests of two entries of uncertain presence are parts of
/// `mm_v`.
proof fn lemma_mm_parts(s0: &Store, ha: Rw, hb: Rw)
    requires
        fin(s0),
        ha is Maybe,
        hb is Maybe,
        ha->Maybe_0 == hb->Maybe_0,
        rw_below(ha, s0.limit()),
        rw_below(hb, s0.limit()),
        ent_xf(s0, ha),
        ent_xf(s0, hb),
    ensures
        pres_part(s0, mm_v(ha), mm_v(hb), *ha->Maybe_1, *hb->Maybe_1),
        flag_part(s0, mm_v(ha), mm_v(hb), *ha->Maybe_3, *hb->Maybe_3),
        xf_part(s0, mm_v(ha), mm_v(hb), *ha->Maybe_2, *hb->Maybe_2),
        xf_part(
            s0,
            mm_v(ha),
            mm_v(hb),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(*hb->Maybe_4),
        ),
{
    let (ea, eb) = (as_ext(ha), as_ext(hb));
    let (us, vs) = (seq![Typ::Record(ea), pres_of(ha)], seq![Typ::Record(eb), pres_of(hb)]);
    reveal_with_fuel(rw_below, 2);
    lemma_rres_of_stuck(s0, ea);
    lemma_rres_of_stuck(s0, eb);
    assert(ea == Rw::Ext(ha->Maybe_0, ha->Maybe_2, ha->Maybe_3, ha->Maybe_4));
    assert(eb == Rw::Ext(hb->Maybe_0, hb->Maybe_2, hb->Maybe_3, hb->Maybe_4));
    assert(as_ext(ea) == ea && as_ext(eb) == eb);
    assert(ent_xf(s0, ea) && ent_xf(s0, eb));
    assert(rw_below(ea, s0.limit()) && rw_below(eb, s0.limit()));
    assert(typ_below(Typ::Record(ea), s0.limit()) && typ_below(Typ::Record(eb), s0.limit()));
    lemma_entries_parts(s0, ea, eb, ea, eb);
    assert(us[0] == Typ::Record(ea) && vs[0] == Typ::Record(eb));
    assert(us[1] == *ha->Maybe_1 && vs[1] == *hb->Maybe_1);
    lemma_vpair_part(s0, us, vs, 0);
    lemma_vpair_part(s0, us, vs, 1);
    let (ta, tb) = (Typ::Record(ea), Typ::Record(eb));
    lemma_part_weaken(s0, ta, tb, mm_v(ha), mm_v(hb), *ha->Maybe_3, *hb->Maybe_3);
    lemma_part_weaken(s0, ta, tb, mm_v(ha), mm_v(hb), *ha->Maybe_2, *hb->Maybe_2);
    lemma_part_weaken(
        s0,
        ta,
        tb,
        mm_v(ha),
        mm_v(hb),
        Typ::Record(*ha->Maybe_4),
        Typ::Record(*hb->Maybe_4),
    );
}

/// One side of `lemma_mm_pre`: the record read as an extension and the presence meet the
/// premises and the discipline, and the presence's image is `Unit` or `Bool`.
proof fn lemma_mm_side(s0: &Store, fs: Set<u32>, sg: Subst, r: Rw, h: Rw)
    requires
        fin(s0),
        respects(sg, s0),
        rres(s0, r) == Some(h),
        h is Maybe,
        prem_one(s0, sg, Typ::Record(r)),
        fd_t(fs, full(s0, Typ::Record(r))),
    ensures
        prem_one(s0, sg, Typ::Record(as_ext(h))),
        prem_one(s0, sg, *h->Maybe_1),
        prem_one(s0, sg, *h->Maybe_2),
        fd_t(fs, full(s0, Typ::Record(as_ext(h)))),
        fd_t(fs, full(s0, *h->Maybe_1)),
        fd_t(fs, full(s0, *h->Maybe_2)),
        fd_flag(fs, full(s0, *h->Maybe_3)),
        apply(sg, *h->Maybe_1) == Typ::Unit || apply(sg, *h->Maybe_1) == Typ::Bool,
        apply(sg, *h->Maybe_1) == apply(sg, full(s0, *h->Maybe_1)),
{
    let (l, p, f, m, n) = (h->Maybe_0, *h->Maybe_1, *h->Maybe_2, *h->Maybe_3, *h->Maybe_4);
    let e = as_ext(h);
    let (t, te, tn) = (Typ::Record(r), Typ::Record(e), Typ::Record(n));
    lemma_entry_side(s0, sg, fs, r, h);
    lemma_res_of_stuck(s0, t);
    lemma_row_fin(s0, t);
    lemma_prem_one_record(s0, sg, t, r);
    lemma_prem_rw_maybe(s0, sg, r, l, p, f, m, n);
    lemma_pres_leaf(s0, sg, p);
    lemma_rres_of_stuck(s0, e);
    lemma_res_of_stuck(s0, te);
    lemma_row_fin(s0, te);
    lemma_prem_one_record(s0, sg, te, e);
    lemma_prem_rw_ext(s0, sg, e, l, f, m, n);
    lemma_res_of_stuck(s0, tn);
    lemma_prem_one_record(s0, sg, tn, n);
    lemma_full_record(s0, te, e);
    lemma_full_rw_ext(s0, e, l, f, m, n);
    lemma_full_record(s0, tn, n);
    assert(fd_rw(fs, full_rw(s0, n)));
    assert(fd_rw(fs, full_rw(s0, e)));
}

/// The `unifies` half of `lemma_mm_pre`: the presences are the same under `sg`, and so are the
/// entries read as extensions. The rests are by `unifies`; the fields and flags by `unifies` when
/// present and by `rows_agree` when absent.
proof fn lemma_mm_unifies(s0: &Store, fs: Set<u32>, sg: Subst, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        ha is Maybe,
        hb is Maybe,
        ha->Maybe_0 == hb->Maybe_0,
        mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb)),
        prem_one(s0, sg, *ha->Maybe_2),
        prem_one(s0, sg, *hb->Maybe_2),
        fd_t(fs, full(s0, *ha->Maybe_2)),
        fd_t(fs, full(s0, *hb->Maybe_2)),
        fd_flag(fs, full(s0, *ha->Maybe_3)),
        fd_flag(fs, full(s0, *hb->Maybe_3)),
        apply(sg, *ha->Maybe_1) == apply(sg, full(s0, *ha->Maybe_1)),
        apply(sg, *hb->Maybe_1) == apply(sg, full(s0, *hb->Maybe_1)),
    ensures
        unifies(sg, Typ::Record(as_ext(ha)), Typ::Record(as_ext(hb))),
        unifies(sg, *ha->Maybe_1, *hb->Maybe_1),
{
    reveal(mg_pre);
    let l = ha->Maybe_0;
    let (pa, fa, ma, na) = (*ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let (pb, fb, mb, nb) = (*hb->Maybe_1, *hb->Maybe_2, *hb->Maybe_3, *hb->Maybe_4);
    let (aa, ab) = (apply_rw(sg, ra), apply_rw(sg, rb));
    let (ah, bh) = (apply_rw(sg, ha), apply_rw(sg, hb));
    lemma_kall_rows(aa, ab);
    lemma_apply_rres(sg, s0, ra, ha);
    lemma_apply_rres(sg, s0, rb, hb);
    lemma_kr_all_sym(aa, ah);
    lemma_kr_all_trans(ah, aa, ab);
    lemma_kr_all_trans(ah, ab, bh);
    let (pp, ff, mm, nn) = (apply(sg, pa), apply(sg, fa), apply(sg, ma), apply_rw(sg, na));
    let (qq, gg, m2, n2) = (apply(sg, pb), apply(sg, fb), apply(sg, mb), apply_rw(sg, nb));
    lemma_kr_maybes(l, pp, ff, mm, nn, qq, gg, m2, n2);
    lemma_kall_refl(pp);
    if pp == Typ::Bool {
        let (xa, xb) = (full(s0, Typ::Record(ra)), full(s0, Typ::Record(rb)));
        lemma_res_of_stuck(s0, Typ::Record(ra));
        lemma_res_of_stuck(s0, Typ::Record(rb));
        lemma_full_record(s0, Typ::Record(ra), ra);
        lemma_full_record(s0, Typ::Record(rb), rb);
        lemma_row_fin(s0, Typ::Record(ra));
        lemma_row_fin(s0, Typ::Record(rb));
        lemma_full_rw_maybe(s0, ra, l, pa, fa, ma, na);
        lemma_full_rw_maybe(s0, rb, l, pb, fb, mb, nb);
        assert(rows_agree(sg, xa, xb));
        reveal_with_fuel(apply, 3);
        assert(full_rw(s0, ra) == Rw::Maybe(
            l,
            Box::new(full(s0, pa)),
            Box::new(full(s0, fa)),
            Box::new(full(s0, ma)),
            Box::new(full_rw(s0, na)),
        ));
        assert(full_rw(s0, rb) == Rw::Maybe(
            l,
            Box::new(full(s0, pb)),
            Box::new(full(s0, fb)),
            Box::new(full(s0, mb)),
            Box::new(full_rw(s0, nb)),
        ));
        assert(apply(sg, xa) == Typ::Record(
            Rw::Maybe(
                l,
                Box::new(apply(sg, full(s0, pa))),
                Box::new(apply(sg, full(s0, fa))),
                Box::new(apply(sg, full(s0, ma))),
                Box::new(apply_rw(sg, full_rw(s0, na))),
            ),
        ));
        assert(apply(sg, xb) == Typ::Record(
            Rw::Maybe(
                l,
                Box::new(apply(sg, full(s0, pb))),
                Box::new(apply(sg, full(s0, fb))),
                Box::new(apply(sg, full(s0, mb))),
                Box::new(apply_rw(sg, full_rw(s0, nb))),
            ),
        ));
        let n = choose|n: nat| ag_n(n, apply(sg, xa), apply(sg, xb));
        let (ffa, ffb) = (apply(sg, full(s0, fa)), apply(sg, full(s0, fb)));
        lemma_ag_dead_head(
            n,
            l,
            apply(sg, full(s0, pa)),
            ffa,
            apply(sg, full(s0, ma)),
            apply_rw(sg, full_rw(s0, na)),
            apply(sg, full(s0, pb)),
            ffb,
            apply(sg, full(s0, mb)),
            apply_rw(sg, full_rw(s0, nb)),
        );
        lemma_fd_flags_leaf(fs, full(s0, fa));
        lemma_fd_flags_leaf(fs, full(s0, fb));
        lemma_apply_full(sg, s0, fa);
        lemma_apply_full(sg, s0, fb);
        lemma_kall_trans(ff, ffa, ffb);
        lemma_kall_sym(gg, ffb);
        lemma_kall_trans(ff, ffb, gg);
        let (fma, fmb) = (full(s0, ma), full(s0, mb));
        assert(ps_a(sg, fma) && flags_leaf(fma));
        assert(ps_a(sg, fmb) && flags_leaf(fmb));
        lemma_apply_full(sg, s0, ma);
        lemma_apply_full(sg, s0, mb);
        lemma_kall_trans(mm, apply(sg, fma), apply(sg, fmb));
        lemma_kall_sym(m2, apply(sg, fmb));
        lemma_kall_trans(mm, apply(sg, fmb), m2);
    }
    lemma_kr_all_cons(l, ff, mm, nn, gg, m2, n2);
    lemma_kall_rows(apply_rw(sg, as_ext(ha)), apply_rw(sg, as_ext(hb)));
}

/// What `mm_v` asks of the parts, from what `mg_pre` gives of the records.
proof fn lemma_mm_pre(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        ha is Maybe,
        hb is Maybe,
        ha->Maybe_0 == hb->Maybe_0,
    ensures
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb))]
            mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb)) ==> mg_pre_xf(
                s0,
                fs,
                sg,
                mm_v(ha),
                mm_v(hb),
            ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, ta, tb)]
        mg_pre(s0, fs, sg, ta, tb) implies mg_pre_xf(s0, fs, sg, mm_v(ha), mm_v(hb)) by {
        reveal(mg_pre);
        lemma_mm_side(s0, fs, sg, ra, ha);
        lemma_mm_side(s0, fs, sg, rb, hb);
        lemma_mm_unifies(s0, fs, sg, ra, rb, ha, hb);
        let us = seq![Typ::Record(as_ext(ha)), pres_of(ha)];
        let vs = seq![Typ::Record(as_ext(hb)), pres_of(hb)];
        assert(us[0] == Typ::Record(as_ext(ha)) && us[1] == pres_of(ha));
        assert(vs[0] == Typ::Record(as_ext(hb)) && vs[1] == pres_of(hb));
        assert(part_ok(s0, fs, sg, us[0], vs[0]));
        assert(part_ok(s0, fs, sg, us[1], vs[1]));
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] part_ok(
            s0,
            fs,
            sg,
            us[i],
            vs[i],
        ) by {
            assert(i == 0 || i == 1);
        }
        lemma_vpair(s0, fs, sg, us, vs);
    }
}

/// Step 2 under `mg_pre`, and the class kept by the old variables: what a call whose inputs have
/// an entry of uncertain presence at each head claims. `mg_call_xf` is not claimed: without
/// `rows_agree` two absent entries need not have the same fields, and the unifier unifies them.
#[verifier::opaque]
pub open spec fn mg_res_ag(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& mg_call(s0, s, a, b)
    &&& xf_keeps(s0, s)
}

/// An arm that threaded `mg_mid` through a pair `va`, `vb` whose premises `mg_pre` of the inputs
/// gives: step 2 with the empty re-choice.
proof fn lemma_mm_res(s0: &Store, s: &Store, a: Typ, b: Typ, va: Typ, vb: Typ)
    requires
        mg_mid(s0, s, va, vb),
        xf_keeps(s0, s),
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre(s0, fs, sg, a, b)]
            mg_pre(s0, fs, sg, a, b) ==> mg_pre_xf(s0, fs, sg, va, vb),
    ensures
        mg_res_ag(s0, s, a, b),
{
    reveal(mg_res_ag);
    reveal(mg_call);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        assert(mg_pre_xf(s0, fs, sg, va, vb));
        let (sg2, fs2) = choose|sg2: Subst, fs2: Set<u32>|
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            };
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, a, b);
    }
}

/// The record of an entry read as an extension is in the class `xf_t` when its field and rest are.
proof fn lemma_ent_xf_ext(s0: &Store, h: Rw)
    requires
        fin(s0),
        h is Maybe,
        ent_xf(s0, h),
    ensures
        xf_t(full(s0, Typ::Record(as_ext(h)))),
{
    let e = as_ext(h);
    let (l, f, m, n) = (h->Maybe_0, *h->Maybe_2, *h->Maybe_3, *h->Maybe_4);
    let (te, tn) = (Typ::Record(e), Typ::Record(n));
    lemma_rres_of_stuck(s0, e);
    lemma_res_of_stuck(s0, te);
    lemma_full_record(s0, te, e);
    lemma_row_fin(s0, te);
    lemma_full_rw_ext(s0, e, l, f, m, n);
    lemma_res_of_stuck(s0, tn);
    lemma_full_record(s0, tn, n);
    assert(e == Rw::Ext(l, Box::new(f), Box::new(m), Box::new(n)));
    assert(xf_t(full(s0, f)));
    assert(xf_t(full(s0, tn)));
    assert(xf_rw(full_rw(s0, n)));
    assert(full_rw(s0, e) == Rw::Ext(
        l,
        Box::new(full(s0, f)),
        Box::new(full(s0, m)),
        Box::new(full_rw(s0, n)),
    ));
    assert(xf_rw(full_rw(s0, e)));
}

/// The image of a row in the class `xf_t` that lacks `l`, as `rl_d` reads it, lacks `l` under a
/// substitution that respects the store.
proof fn lemma_rl_apply(sg: Subst, s: &Store, r: Rw, l: Seq<char>)
    requires
        respects(sg, s),
        xf_rw(r),
        rl_d(s, r, l),
    ensures
        rl(s, apply_rw(sg, r), l),
    decreases r,
{
    if let Rw::Ext(_, _, _, rest) = r {
        lemma_rl_apply(sg, s, *rest, l);
    }
}

/// The parts of a pair of records, the first resolving to an entry of uncertain presence and the
/// second to a row in the class `xf_t` that lacks its label: every `sg` that makes the records the
/// same reads the entry absent, and the record of the row behind it, against the second record,
/// is a part of the pair.
proof fn lemma_mirror_absent_parts(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        ha is Maybe,
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        rl_ex(s0, hb, ha->Maybe_0),
        rw_below(ha, s0.limit()),
        rw_below(rb, s0.limit()),
        xf_t(full(s0, Typ::Record(*ha->Maybe_4))),
        xf_t(full(s0, Typ::Record(rb))),
    ensures
        pres_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_1, Typ::Bool),
        xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(rb),
        ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let (l, p, f, m, n) = (ha->Maybe_0, *ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let tn = Typ::Record(n);
    reveal_with_fuel(rw_below, 2);
    lemma_xf_rows_head(s0, rb, hb);
    let th = Typ::Record(hb);
    lemma_rres_stuck(s0, rb, hb);
    lemma_rres_of_stuck(s0, hb);
    lemma_res_of_stuck(s0, th);
    lemma_full_record(s0, th, hb);
    lemma_row_fin(s0, th);
    let k = choose|k: nat| rl_rd(s0, hb, l, k);
    lemma_rl_full(s0, hb, l, k);
    lemma_res_of_stuck(s0, tb);
    lemma_full_record(s0, tb, rb);
    lemma_row_fin(s0, tb);
    lemma_full_rw_res_eq(s0, hb, rb);
    let fr = full_rw(s0, rb);
    assert(xf_rw(fr) && rl_d(s0, fr, l));
    lemma_res_of_stuck(s0, Typ::Bool);
    lemma_full_leaf(s0, Typ::Bool);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& unifies(sg, p, Typ::Bool)
        &&& unifies(sg, tn, tb)
        &&& prem_one(s0, sg, tn)
        &&& prem_one(s0, sg, tb)
        &&& fd_t(fs, full(s0, p))
        &&& fd_t(fs, full(s0, Typ::Bool))
        &&& fd_t(fs, full(s0, tn))
        &&& fd_t(fs, full(s0, tb))
    } by {
        reveal(mg_pre_xf);
        lemma_entry_side(s0, sg, fs, ra, ha);
        let (aa, ab, ah) = (apply_rw(sg, ra), apply_rw(sg, rb), apply_rw(sg, ha));
        lemma_kall_rows(aa, ab);
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_kr_all_sym(aa, ah);
        lemma_kr_all_trans(ah, aa, ab);
        lemma_rl_apply(sg, s0, fr, l);
        lemma_fd_flags_leaf(fs, full(s0, tb));
        lemma_apply_full(sg, s0, tb);
        assert(apply(sg, tb) == Typ::Record(ab));
        assert(apply(sg, full(s0, tb)) == Typ::Record(apply_rw(sg, fr)));
        lemma_kall_rows(ab, apply_rw(sg, fr));
        lemma_rl_kr(s0, ab, apply_rw(sg, fr), l);
        lemma_rl_kr(s0, ah, ab, l);
        let (pp, ff, mm, nn) = (apply(sg, p), apply(sg, f), apply(sg, m), apply_rw(sg, n));
        assert(ah == Rw::Maybe(l, Box::new(pp), Box::new(ff), Box::new(mm), Box::new(nn)));
        assert(pp == Typ::Bool && rlacks_t(nn, l));
        lemma_kall_refl(Typ::Bool);
        lemma_kr_all_abs(l, ff, mm, nn);
        lemma_kr_all_sym(ah, nn);
        lemma_kr_all_trans(nn, ah, ab);
        assert(apply(sg, tn) == Typ::Record(nn));
        lemma_kall_rows(nn, ab);
        assert(prem_one(s0, sg, ta) && fd_t(fs, full(s0, ta)));
    }
    assert(typ_below(p, s0.limit()));
    assert(typ_below(Typ::Bool, s0.limit()));
    assert(typ_below(tn, s0.limit()));
    assert(typ_below(tb, s0.limit()));
}

/// The parts of a pair of records, the first resolving to an entry of uncertain presence and the
/// second to a row in the class `xf_t` in which `rfind_k` finds an entry of its label: every `sg`
/// that makes the records the same reads the entry present, so the presence against `Unit`, the
/// flags, the fields and the records of the rows without the entries are parts of the pair.
proof fn lemma_mirror_found_parts(
    s0: &Store,
    ra: Rw,
    rb: Rw,
    ha: Rw,
    hb: Rw,
    k: nat,
    fb: Typ,
    mb: Typ,
    nb: Rw,
)
    requires
        fin(s0),
        ha is Maybe,
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        rfind_k(s0, hb, ha->Maybe_0, k) == Some((fb, mb, nb)),
        rw_below(ha, s0.limit()),
        typ_below(fb, s0.limit()),
        typ_below(mb, s0.limit()),
        rw_below(nb, s0.limit()),
        ent_xf(s0, ha),
        xf_t(full(s0, Typ::Record(rb))),
    ensures
        pres_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_1, Typ::Unit),
        flag_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_3, mb),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_2, fb),
        xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(nb),
        ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let (l, p, f, m, n) = (ha->Maybe_0, *ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let e = as_ext(ha);
    let te = Typ::Record(e);
    reveal_with_fuel(rw_below, 2);
    lemma_rres_of_stuck(s0, e);
    lemma_ent_xf_ext(s0, ha);
    assert(xf_in(s0, te, tb));
    lemma_rres_stuck(s0, rb, hb);
    lemma_rres_of_stuck(s0, hb);
    lemma_res_of_stuck(s0, Typ::Unit);
    lemma_full_leaf(s0, Typ::Unit);
    lemma_xf_rows_parts(s0, e, rb, l, f, m, n, hb, k, fb, mb, nb);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& mg_pre_xf(s0, fs, sg, te, tb)
        &&& unifies(sg, p, Typ::Unit)
        &&& fd_t(fs, full(s0, p))
        &&& fd_t(fs, full(s0, Typ::Unit))
    } by {
        reveal(mg_pre_xf);
        lemma_mm_side(s0, fs, sg, ra, ha);
        let (aa, ab) = (apply_rw(sg, ra), apply_rw(sg, rb));
        let (ah, bh, ae) = (apply_rw(sg, ha), apply_rw(sg, hb), apply_rw(sg, e));
        lemma_kall_rows(aa, ab);
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_apply_rres(sg, s0, rb, hb);
        lemma_rfind_apply(sg, s0, hb, l, k);
        let hf = Rw::Ext(
            l,
            Box::new(apply(sg, fb)),
            Box::new(apply(sg, mb)),
            Box::new(apply_rw(sg, nb)),
        );
        lemma_kr_all_sym(aa, ah);
        lemma_kr_all_trans(ah, aa, ab);
        lemma_kr_all_trans(ah, ab, bh);
        lemma_kr_all_trans(ah, bh, hf);
        let (pp, ff, mm, nn) = (apply(sg, p), apply(sg, f), apply(sg, m), apply_rw(sg, n));
        assert(ah == Rw::Maybe(l, Box::new(pp), Box::new(ff), Box::new(mm), Box::new(nn)));
        lemma_kr_maybe_ext(l, pp, ff, mm, nn, apply(sg, fb), apply(sg, mb), apply_rw(sg, nb));
        lemma_kr_all_pre(l, ff, mm, nn);
        assert(ae == Rw::Ext(l, Box::new(ff), Box::new(mm), Box::new(nn)));
        lemma_kr_all_sym(ah, ae);
        lemma_kr_all_trans(ae, ah, ab);
        lemma_kall_rows(ae, ab);
        lemma_kall_refl(Typ::Unit);
    }
    lemma_part_weaken(s0, te, tb, ta, tb, m, mb);
    lemma_part_weaken(s0, te, tb, ta, tb, f, fb);
    lemma_part_weaken(s0, te, tb, ta, tb, Typ::Record(n), Typ::Record(nb));
    assert(typ_below(p, s0.limit()));
    assert(typ_below(Typ::Unit, s0.limit()));
}

/// Two heads that no substitution makes the same: constructors that differ, or two `Foreign`
/// types of different names (`heads_clash`). A variable, a variant and a recursive type never
/// clash by head.
pub open spec fn clash_t(x: Typ, y: Typ) -> bool {
    &&& !(x is Var || x is Variant || x is Rec)
    &&& !(y is Var || y is Variant || y is Rec)
    &&& !(x is Func && y is Func)
    &&& !(x is Record && y is Record)
    &&& x != y
}

/// `fields_clash` by heads is sound: no substitution that respects the store makes two types whose
/// heads clash the same.
proof fn lemma_clash_sound(sg: Subst, s0: &Store, a: Typ, b: Typ)
    requires
        respects(sg, s0),
        res(s0, a) matches Some(x) && res(s0, b) matches Some(y) && clash_t(x, y),
    ensures
        !unifies(sg, a, b),
{
    let (x, y) = (res(s0, a)->Some_0, res(s0, b)->Some_0);
    lemma_apply_res(sg, s0, a, x);
    lemma_apply_res(sg, s0, b, y);
    let (ux, uy) = (apply(sg, x), apply(sg, y));
    assert(ux is Func <==> x is Func);
    assert(ux is Record <==> x is Record);
    assert(uy is Func <==> y is Func);
    assert(uy is Record <==> y is Record);
    assert(!(ux is Variant) && !(uy is Variant));
    if !(x is Func || x is Record) {
        assert(ux == x);
    }
    if !(y is Func || y is Record) {
        assert(uy == y);
    }
    assert(ux != uy);
    lemma_kall_clash(ux, uy);
    if unifies(sg, a, b) {
        lemma_kall_sym(apply(sg, a), ux);
        lemma_kall_trans(ux, apply(sg, a), apply(sg, b));
        lemma_kall_trans(ux, apply(sg, b), uy);
    }
}

/// Two entries of uncertain presence that `settle_absent` claims step 2 for: their fields' heads
/// clash, and the record of the row behind each is in the class `xf_t`. A clash `fields_clash`
/// finds through a variable's kinds is left out: the sorts of `req.rs` do not model `Appendable`
/// or `Ordered`, so a unifier in this model may read such entries present.
pub open spec fn settle_ok(s: &Store, ha: Rw, hb: Rw) -> bool {
    &&& ha is Maybe
    &&& hb is Maybe
    &&& ha->Maybe_0 == hb->Maybe_0
    &&& res(s, *ha->Maybe_2) matches Some(x) && res(s, *hb->Maybe_2) matches Some(y) && clash_t(
        x,
        y,
    )
    &&& xf_t(full(s, Typ::Record(*ha->Maybe_4)))
    &&& xf_t(full(s, Typ::Record(*hb->Maybe_4)))
}

/// The parts `settle_absent` unifies, as one function: the two presences, each against `Bool`
/// for the first, and the records of the rows behind the entries.
pub open spec fn settle_v(h: Rw, absent: bool) -> Typ {
    vpair(
        seq![
            *h->Maybe_1,
            if absent {
                Typ::Bool
            } else {
                *h->Maybe_1
            },
            Typ::Record(*h->Maybe_4),
        ],
    )
}

proof fn lemma_settle_parts(s0: &Store, ha: Rw, hb: Rw)
    requires
        fin(s0),
        ha is Maybe,
        hb is Maybe,
        rw_below(ha, s0.limit()),
        rw_below(hb, s0.limit()),
        xf_t(full(s0, Typ::Record(*ha->Maybe_4))),
        xf_t(full(s0, Typ::Record(*hb->Maybe_4))),
    ensures
        pres_part(s0, settle_v(ha, false), settle_v(hb, true), *ha->Maybe_1, *hb->Maybe_1),
        pres_part(s0, settle_v(ha, false), settle_v(hb, true), *ha->Maybe_1, Typ::Bool),
        xf_part(
            s0,
            settle_v(ha, false),
            settle_v(hb, true),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(*hb->Maybe_4),
        ),
{
    reveal_with_fuel(rw_below, 2);
    let pa = *ha->Maybe_1;
    let us = seq![pa, pa, Typ::Record(*ha->Maybe_4)];
    let vs = seq![*hb->Maybe_1, Typ::Bool, Typ::Record(*hb->Maybe_4)];
    assert(settle_v(ha, false) == vpair(us));
    assert(settle_v(hb, true) == vpair(vs));
    assert(us[0] == pa && us[1] == pa && us[2] == Typ::Record(*ha->Maybe_4));
    assert(vs[0] == *hb->Maybe_1 && vs[1] == Typ::Bool && vs[2] == Typ::Record(*hb->Maybe_4));
    lemma_vpair_part(s0, us, vs, 0);
    lemma_vpair_part(s0, us, vs, 1);
    lemma_vpair_part(s0, us, vs, 2);
}

/// What `settle_v` asks of the parts, from what `mg_pre` gives of the records when the fields'
/// heads clash: `unifies` makes the presences the same and, since the fields cannot be the same,
/// `Bool`, and makes the rests the same.
proof fn lemma_settle_pre(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        settle_ok(s0, ha, hb),
    ensures
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb))]
            mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb)) ==> mg_pre_xf(
                s0,
                fs,
                sg,
                settle_v(ha, false),
                settle_v(hb, true),
            ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, ta, tb)]
        mg_pre(s0, fs, sg, ta, tb) implies mg_pre_xf(
            s0,
            fs,
            sg,
            settle_v(ha, false),
            settle_v(hb, true),
        ) by {
        lemma_settle_one(s0, fs, sg, ra, rb, ha, hb);
    }
}

proof fn lemma_settle_one(s0: &Store, fs: Set<u32>, sg: Subst, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        settle_ok(s0, ha, hb),
        mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb)),
    ensures
        mg_pre_xf(s0, fs, sg, settle_v(ha, false), settle_v(hb, true)),
{
    reveal(mg_pre);
    let l = ha->Maybe_0;
    let (pa, fa, ma, na) = (*ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let (pb, fb, mb, nb) = (*hb->Maybe_1, *hb->Maybe_2, *hb->Maybe_3, *hb->Maybe_4);
    lemma_mm_side(s0, fs, sg, ra, ha);
    lemma_mm_side(s0, fs, sg, rb, hb);
    lemma_entry_side(s0, sg, fs, ra, ha);
    lemma_entry_side(s0, sg, fs, rb, hb);
    let (aa, ab) = (apply_rw(sg, ra), apply_rw(sg, rb));
    let (ah, bh) = (apply_rw(sg, ha), apply_rw(sg, hb));
    lemma_kall_rows(aa, ab);
    lemma_apply_rres(sg, s0, ra, ha);
    lemma_apply_rres(sg, s0, rb, hb);
    lemma_kr_all_sym(aa, ah);
    lemma_kr_all_trans(ah, aa, ab);
    lemma_kr_all_trans(ah, ab, bh);
    let (pp, ff, mm, nn) = (apply(sg, pa), apply(sg, fa), apply(sg, ma), apply_rw(sg, na));
    let (qq, gg, m2, n2) = (apply(sg, pb), apply(sg, fb), apply(sg, mb), apply_rw(sg, nb));
    lemma_kr_maybes(l, pp, ff, mm, nn, qq, gg, m2, n2);
    lemma_clash_sound(sg, s0, fa, fb);
    assert(pp == Typ::Bool);
    lemma_kall_refl(Typ::Bool);
    lemma_kall_rows(nn, n2);
    lemma_res_of_stuck(s0, Typ::Bool);
    lemma_full_leaf(s0, Typ::Bool);
    assert(prem_one(s0, sg, Typ::Bool) && fd_t(fs, full(s0, Typ::Bool)));
    let us = seq![pa, pa, Typ::Record(na)];
    let vs = seq![pb, Typ::Bool, Typ::Record(nb)];
    assert(settle_v(ha, false) == vpair(us));
    assert(settle_v(hb, true) == vpair(vs));
    assert(as_ext(ha)->Ext_3 == ha->Maybe_4 && as_ext(hb)->Ext_3 == hb->Maybe_4);
    assert(part_ok(s0, fs, sg, us[0], vs[0]));
    assert(part_ok(s0, fs, sg, us[1], vs[1]));
    assert(part_ok(s0, fs, sg, us[2], vs[2]));
    assert forall|i: int| 0 <= i < us.len() implies #[trigger] part_ok(
        s0,
        fs,
        sg,
        us[i],
        vs[i],
    ) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    lemma_vpair(s0, fs, sg, us, vs);
}

/// Two rows that resolve alike have one `full_rw`.
proof fn lemma_full_rw_res_eq(s: &Store, r: Rw, r2: Rw)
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

/// The rest of the first entry of a record in the class `xf_t` makes a record in the class.
proof fn lemma_xf_rest(s: &Store, r: Rw)
    requires
        fin(s),
        xf_t(full(s, Typ::Record(r))),
        r is Ext,
    ensures
        xf_t(full(s, Typ::Record(*r->Ext_3))),
{
    let t = Typ::Record(r);
    lemma_res_of_stuck(s, t);
    lemma_full_record(s, t, r);
    lemma_row_fin(s, t);
    lemma_rres_of_stuck(s, r);
    if let Rw::Ext(l, f, m, rest) = r {
        lemma_full_rw_ext(s, r, l, *f, *m, *rest);
        let tr = Typ::Record(*rest);
        lemma_res_of_stuck(s, tr);
        lemma_full_record(s, tr, *rest);
        let fr = Rw::Ext(l, Box::new(full(s, *f)), Box::new(full(s, *m)), Box::new(full_rw(s, *rest)));
        assert(full_rw(s, r) == fr);
        assert(xf_rw(fr));
        assert(full(s, tr) == Typ::Record(full_rw(s, *rest)));
    }
}

/// A record in the class `xf_t`, read through a finite store, has a row that resolves to an entry
/// of certain presence, the empty row or a row variable, and that head is in the class too.
proof fn lemma_xf_rows_head(s: &Store, r: Rw, h: Rw)
    requires
        fin(s),
        xf_t(full(s, Typ::Record(r))),
        rres(s, r) == Some(h),
    ensures
        !(h is Maybe),
        xf_t(full(s, Typ::Record(h))),
{
    let t = Typ::Record(r);
    lemma_res_of_stuck(s, t);
    lemma_full_record(s, t, r);
    lemma_row_fin(s, t);
    let u0 = choose|u: Rw| is_full_rw(s, r, u);
    let n = choose|n: nat| reads_rw(s, r, u0, n);
    lemma_full_rw_is(s, r, u0, n);
    assert(reads_rw(s, r, u0, n));
    assert(xf_rw(u0));
    if h is Maybe {
        assert(u0 is Maybe);
    }
    lemma_rres_stuck(s, r, h);
    lemma_rres_of_stuck(s, h);
    let th = Typ::Record(h);
    lemma_res_of_stuck(s, th);
    lemma_full_record(s, th, h);
    lemma_full_rw_res_eq(s, h, r);
}

/// What `rfind_k` finds in a record's row in the class `xf_t`, read through a finite store, is in
/// the class too, and the premises and the discipline on the record are those on the entry and on
/// the record of the row without it.
proof fn lemma_rfind_xf(
    s: &Store,
    sg: Subst,
    fs: Set<u32>,
    r: Rw,
    l: Seq<char>,
    k: nat,
    f: Typ,
    m: Typ,
    n: Rw,
)
    requires
        fin(s),
        xf_t(full(s, Typ::Record(r))),
        rfind_k(s, r, l, k) == Some((f, m, n)),
    ensures
        xf_t(full(s, f)),
        xf_t(full(s, Typ::Record(n))),
        prem_one(s, sg, Typ::Record(r)) ==> prem_one(s, sg, f) && prem_one(s, sg, Typ::Record(n)),
        fd_t(fs, full(s, Typ::Record(r))) ==> fd_t(fs, full(s, f)) && fd_flag(fs, full(s, m))
            && fd_t(fs, full(s, Typ::Record(n))),
    decreases k,
{
    let t = Typ::Record(r);
    lemma_res_of_stuck(s, t);
    lemma_full_record(s, t, r);
    lemma_row_fin(s, t);
    let tn = Typ::Record(n);
    lemma_res_of_stuck(s, tn);
    lemma_full_record(s, tn, n);
    lemma_row_fin(s, tn);
    lemma_prem_one_record(s, sg, t, r);
    lemma_prem_one_record(s, sg, tn, n);
    if let Some(Rw::Ext(l2, t1, m1, rest)) = rres(s, r) {
        lemma_full_rw_ext(s, r, l2, *t1, *m1, *rest);
        lemma_rest_fin(s, r);
        lemma_prem_rw_ext(s, sg, r, l2, *t1, *m1, *rest);
        let tr = Typ::Record(*rest);
        lemma_res_of_stuck(s, tr);
        lemma_full_record(s, tr, *rest);
        lemma_prem_one_record(s, sg, tr, *rest);
        let fr = Rw::Ext(
            l2,
            Box::new(full(s, *t1)),
            Box::new(full(s, *m1)),
            Box::new(full_rw(s, *rest)),
        );
        assert(full_rw(s, r) == fr);
        assert(full(s, t) == Typ::Record(fr));
        assert(full(s, tr) == Typ::Record(full_rw(s, *rest)));
        assert(xf_rw(fr));
        assert(xf_t(full(s, tr)));
        if fd_t(fs, full(s, t)) {
            assert(fd_rw(fs, fr));
            assert(fd_t(fs, full(s, tr)));
        }
        if l2 == l {
            assert(f == *t1 && m == *m1 && n == *rest);
        } else {
            let n1 = rfind_k(s, *rest, l, (k - 1) as nat)->Some_0.2;
            assert(n == Rw::Ext(l2, t1, m1, Box::new(n1)));
            lemma_rfind_xf(s, sg, fs, *rest, l, (k - 1) as nat, f, m, n1);
            lemma_rres_of_stuck(s, n);
            lemma_full_rw_ext(s, n, l2, *t1, *m1, n1);
            lemma_prem_rw_ext(s, sg, n, l2, *t1, *m1, n1);
            let tn1 = Typ::Record(n1);
            lemma_res_of_stuck(s, tn1);
            lemma_full_record(s, tn1, n1);
            lemma_prem_one_record(s, sg, tn1, n1);
            let fnr = Rw::Ext(
                l2,
                Box::new(full(s, *t1)),
                Box::new(full(s, *m1)),
                Box::new(full_rw(s, n1)),
            );
            assert(full_rw(s, n) == fnr);
            assert(full(s, tn) == Typ::Record(fnr));
            assert(full(s, tn1) == Typ::Record(full_rw(s, n1)));
            assert(xf_rw(full_rw(s, n1)));
            assert(xf_rw(fnr));
            if fd_t(fs, full(s, t)) {
                assert(fd_t(fs, full(s, tn1)));
                assert(fd_rw(fs, full_rw(s, n1)));
                assert(fd_rw(fs, fnr));
            }
        }
    } else {
        assert(false);
    }
}

/// The parts of a pair of records in the class `xf_t`: the first resolves to an entry labeled `l`,
/// and `rfind_k` finds an entry of `l` in what the second resolves to. The fields, the flags, and
/// the records of the rows without the entries are parts of the pair.
proof fn lemma_xf_rows_parts(
    s0: &Store,
    ra: Rw,
    rb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    hb: Rw,
    k: nat,
    fb: Typ,
    mb: Typ,
    nb: Rw,
)
    requires
        xf_in(s0, Typ::Record(ra), Typ::Record(rb)),
        rres(s0, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s0, rb) == Some(hb),
        rfind_k(s0, hb, l, k) == Some((fb, mb, nb)),
        typ_below(fa, s0.limit()),
        typ_below(ma, s0.limit()),
        rw_below(na, s0.limit()),
        typ_below(fb, s0.limit()),
        typ_below(mb, s0.limit()),
        rw_below(nb, s0.limit()),
    ensures
        flag_part(s0, Typ::Record(ra), Typ::Record(rb), ma, mb),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), fa, fb),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), Typ::Record(na), Typ::Record(nb)),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    reveal_with_fuel(rfind_k, 2);
    assert(rfind_k(s0, ra, l, 1) == Some((fa, ma, na)));
    let sg0 = Sub {
        ty: |v: u32| Typ::Var(v),
        row: |v: u32| Rw::Var(v),
        tsort: |v: u32| Sort::Any,
        rsort: |v: u32| Sort::Any,
    };
    lemma_rfind_xf(s0, sg0, Set::empty(), ra, l, 1, fa, ma, na);
    lemma_rres_stuck(s0, rb, hb);
    lemma_rres_of_stuck(s0, hb);
    lemma_rfind_of_res_eq(s0, rb, hb, l, k);
    lemma_rfind_xf(s0, sg0, Set::empty(), rb, l, k, fb, mb, nb);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& unifies(sg, fa, fb)
        &&& unifies(sg, ma, mb)
        &&& unifies(sg, Typ::Record(na), Typ::Record(nb))
        &&& prem_one(s0, sg, fa)
        &&& prem_one(s0, sg, fb)
        &&& prem_one(s0, sg, Typ::Record(na))
        &&& prem_one(s0, sg, Typ::Record(nb))
        &&& fd_t(fs, full(s0, fa))
        &&& fd_t(fs, full(s0, fb))
        &&& fd_flag(fs, full(s0, ma))
        &&& fd_flag(fs, full(s0, mb))
        &&& fd_t(fs, full(s0, Typ::Record(na)))
        &&& fd_t(fs, full(s0, Typ::Record(nb)))
    } by {
        reveal(mg_pre_xf);
        lemma_rfind_xf(s0, sg, fs, ra, l, 1, fa, ma, na);
        lemma_rfind_xf(s0, sg, fs, rb, l, k, fb, mb, nb);
        assert(apply(sg, ta) == Typ::Record(apply_rw(sg, ra)));
        assert(apply(sg, tb) == Typ::Record(apply_rw(sg, rb)));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        assert(unifies_rw(sg, ra, rb));
        lemma_unify_rows_swap(sg, s0, ra, rb, hb, l, fa, ma, na, fb, mb, nb, k);
        assert(apply(sg, Typ::Record(na)) == Typ::Record(apply_rw(sg, na)));
        assert(apply(sg, Typ::Record(nb)) == Typ::Record(apply_rw(sg, nb)));
        lemma_kall_rows(apply_rw(sg, na), apply_rw(sg, nb));
        assert(prem_one(s0, sg, ta) && prem_one(s0, sg, tb));
        assert(prem_one(s0, sg, Typ::Record(na)));
        assert(prem_one(s0, sg, Typ::Record(nb)));
        assert(fd_t(fs, full(s0, ta)) && fd_t(fs, full(s0, tb)));
        assert(fd_t(fs, full(s0, Typ::Record(na))));
        assert(fd_t(fs, full(s0, Typ::Record(nb))));
    }
}

/// An entry at the head of a row is the one `rfind_k` finds there for its label.
proof fn lemma_rfind_one(s: &Store, h: Rw)
    requires
        h is Ext,
    ensures
        exists|k: nat| rfind_k(s, h, h->Ext_0, k) == Some((*h->Ext_1, *h->Ext_2, *h->Ext_3)),
{
    lemma_rres_of_stuck(s, h);
    reveal_with_fuel(rfind_k, 2);
    assert(rfind_k(s, h, h->Ext_0, 1) == Some((*h->Ext_1, *h->Ext_2, *h->Ext_3)));
}

/// The record arm, after the flags: the parts of the pair, and `mg_mid` and `xf_keeps` from `s0`
/// to `s1`, with the fields in the class in `s1`.
proof fn lemma_xf_rows_flag(
    s0: &Store,
    s1: &Store,
    ra: Rw,
    rb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    hb: Rw,
    fb: Typ,
    mb: Typ,
    nb: Rw,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s1),
        extends(s0, s1),
        s0.limit() <= s1.limit(),
        xf_in(s0, Typ::Record(ra), Typ::Record(rb)),
        rres(s0, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s0, rb) == Some(hb),
        exists|k: nat| rfind_k(s0, hb, l, k) == Some((fb, mb, nb)),
        typ_below(fa, s0.limit()),
        typ_below(ma, s0.limit()),
        rw_below(na, s0.limit()),
        typ_below(fb, s0.limit()),
        typ_below(mb, s0.limit()),
        rw_below(nb, s0.limit()),
        flag_out(s0, s1, ma, mb),
    ensures
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), fa, fb),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), Typ::Record(na), Typ::Record(nb)),
        mg_mid(s0, s1, Typ::Record(ra), Typ::Record(rb)),
        xf_keeps(s0, s1),
        xf_in(s1, fa, fb),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let k = choose|k: nat| rfind_k(s0, hb, l, k) == Some((fb, mb, nb));
    lemma_xf_rows_parts(s0, ra, rb, l, fa, ma, na, hb, k, fb, mb, nb);
    lemma_mg_mid_start(s0, ta, tb);
    lemma_extends_refl(s0);
    lemma_mg_flag_step(s0, s0, s1, ta, tb, ma, mb);
    lemma_mg_part_sub(s0, s1, ta, tb, fa, fb);
}

/// The record arm, after the fields: `mg_mid` and `xf_keeps` from `s0` to `s2`, with the records
/// of the rests in the class in `s2`.
proof fn lemma_xf_rows_field(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    ta: Typ,
    tb: Typ,
    fa: Typ,
    fb: Typ,
    na: Typ,
    nb: Typ,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        xf_part(s0, ta, tb, fa, fb),
        xf_part(s0, ta, tb, na, nb),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, ta, tb),
        mg_out(s1, s2, fa, fb),
    ensures
        mg_mid(s0, s2, ta, tb),
        xf_keeps(s0, s2),
        xf_in(s2, na, nb),
{
    lemma_mg_part_step(s0, s1, s2, ta, tb, fa, fb);
    lemma_extends_trans(s0, s1, s2);
    lemma_mg_part_sub(s0, s2, ta, tb, na, nb);
}

/// A bind of the row variable `w` to `rr`: `w` now reads as `rr` read before, and so does `rr`, since
/// the occurs check keeps `w` out of that reading.
proof fn lemma_full_rw_bind(s0: &Store, s: &Store, w: u32, rr: Rw)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Row(w), Typ::Unit, rr),
    ensures
        full_rw(s, Rw::Var(w)) == full_rw(s0, rr),
        full_rw(s, rr) == full_rw(s0, rr),
{
    let ur = full_rw(s0, rr);
    lemma_res_of_stuck(s0, Typ::Record(rr));
    lemma_row_fin(s0, Typ::Record(rr));
    let n = choose|n: nat| reads_rw(s0, rr, ur, n);
    assert(leaf_free_rw(ur, Tgt::Row(w)));
    lemma_reads_rw_bind(s0, s, Tgt::Row(w), rr, ur, n);
    lemma_full_rw_is(s, rr, ur, n);
    lemma_rres_step(s, w, rr);
    assert(reads_rw(s, Rw::Var(w), ur, n));
    lemma_full_rw_is(s, Rw::Var(w), ur, n);
}

/// A row that lacks `l` through the bindings, read in the class `xf_t`, lacks it as `rl_d` reads
/// its reading.
proof fn lemma_rl_full(s: &Store, r: Rw, l: Seq<char>, n: nat)
    requires
        fin(s),
        rl_rd(s, r, l, n),
        xf_rw(full_rw(s, r)),
    ensures
        rl_d(s, full_rw(s, r), l),
    decreases n, r,
{
    lemma_res_of_stuck(s, Typ::Record(r));
    lemma_row_fin(s, Typ::Record(r));
    match r {
        Rw::Var(w) => {
            match rbound(s, w) {
                Some(b) => {
                    lemma_rres_step(s, w, b);
                    lemma_res_of_stuck(s, Typ::Record(b));
                    lemma_row_fin(s, Typ::Record(b));
                    lemma_full_rw_res_eq(s, r, b);
                    lemma_rl_full(s, b, l, (n - 1) as nat);
                },
                None => lemma_full_rw_leaf(s, r),
            }
        },
        Rw::Ext(l2, t, m, rest) => {
            lemma_rres_of_stuck(s, r);
            lemma_full_rw_ext(s, r, l2, *t, *m, *rest);
            lemma_rl_full(s, *rest, l, n);
        },
        Rw::Maybe(l2, p, t, m, rest) => {
            lemma_rres_of_stuck(s, r);
            lemma_full_rw_maybe(s, r, l2, *p, *t, *m, *rest);
        },
        Rw::Empty => lemma_full_rw_leaf(s, r),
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

/// Step 2 in `unify_row_var`'s bind of `x` to the row `h` the other side resolves to, for inputs in
/// the class `xf_t`: the re-choice is empty and `sg` is its own witness.
proof fn lemma_mg_bind_row_arm(
    s0: &Store,
    s: &Store,
    ra: Rw,
    rb: Rw,
    rx: Rw,
    ro: Rw,
    x: u32,
    h: Rw,
    var_first: bool,
)
    requires
        var_first ==> rx == ra && ro == rb,
        !var_first ==> rx == rb && ro == ra,
        rres(s0, rx) == Some(Rw::Var(x)),
        rres(s0, ro) == Some(h),
        bnd_ok(s0, s, Tgt::Row(x), Typ::Unit, h),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        xf_in(s0, Typ::Record(ra), Typ::Record(rb)),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies_rw(sg, ra, rb) ==> respects(sg, s),
        forall|l: Seq<char>|
            #![trigger s0.lacks_at(x, u32::MAX, l)]
            s0.lacks_at(x, u32::MAX, l) ==> rl_ex(s, h, l),
    ensures
        mg_out(s0, s, Typ::Record(ra), Typ::Record(rb)),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let to = Typ::Record(ro);
    lemma_rres_stuck(s0, ro, h);
    lemma_rres_of_stuck(s0, h);
    lemma_res_of_stuck(s0, to);
    lemma_row_fin(s0, to);
    lemma_res_of_stuck(s0, Typ::Record(h));
    lemma_row_fin(s0, Typ::Record(h));
    lemma_full_rw_res_eq(s0, ro, h);
    lemma_full_record(s0, to, ro);
    let uh = full_rw(s0, h);
    assert(xf_t(full(s0, to)));
    assert(xf_rw(uh));
    lemma_full_rw_bind(s0, s, x, h);
    assert forall|l: Seq<char>|
        #![trigger s0.lacks_at(x, u32::MAX, l)]
        s0.lacks_at(x, u32::MAX, l) implies rl_d(s, uh, l) by {
        let n = choose|n: nat| rl_rd(s, h, l, n);
        lemma_rl_full(s, h, l, n);
    }
    assert(xf_keeps(s0, s)) by {
        assert forall|v: u32|
            #![trigger full(s, Typ::Var(v))]
            v < s0.limit() && bound(s0, v) is None implies xf_t(full(s, Typ::Var(v))) by {
            assert(leaf_free(Typ::Var(v), Tgt::Row(x)));
            assert(bound(s, v) == bound(s0, v));
            lemma_full_leaf(s, Typ::Var(v));
        }
        assert forall|w: u32|
            #![trigger full_rw(s, Rw::Var(w))]
            w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s, Rw::Var(w))) by {
            if w != x {
                assert(leaf_free_rw(Rw::Var(w), Tgt::Row(x)));
                assert(rbound(s, w) == rbound(s0, w));
                lemma_full_rw_leaf(s, Rw::Var(w));
            }
        }
    }
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies mg_step(s0, s, fs, sg, ta, tb) by {
        reveal(mg_pre_xf);
        assert(apply(sg, ta) == Typ::Record(apply_rw(sg, ra)));
        assert(apply(sg, tb) == Typ::Record(apply_rw(sg, rb)));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        lemma_unify_rvar(sg, s0, ra, rb, rx, ro, x, h, var_first);
        assert(respects(sg, s));
        lemma_prem_one_record(s0, sg, to, ro);
        assert(prem_one(s0, sg, to));
        assert(prem_rw(s0, sg, h));
        assert(fd_t(fs, full(s0, to)));
        assert(fd_rw(fs, uh));
        lemma_carries_bind_row(s0, s, fs, sg, s0.limit(), x, h);
        lemma_agree_refl(sg, s0.limit());
        lemma_mg_step_empty(s0, s, fs, fs, sg, sg, ta, tb);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, ta, tb)]
        mg_pre(s0, fs, sg, ta, tb) implies mg_step(s0, s, fs, sg, ta, tb) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, ta, tb));
    }
}

/// A pair in the class is a part of itself.
proof fn lemma_xf_part_self(s0: &Store, a: Typ, b: Typ)
    requires
        typ_below(a, s0.limit()),
        typ_below(b, s0.limit()),
        xf_in(s0, a, b),
    ensures
        xf_part(s0, a, b, a, b),
{
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies {
        &&& unifies(sg, a, b)
        &&& prem_one(s0, sg, a)
        &&& prem_one(s0, sg, b)
        &&& fd_t(fs, full(s0, a))
        &&& fd_t(fs, full(s0, b))
    } by {
        reveal(mg_pre_xf);
    }
}

/// The swap arm's `surface` on the second row, from `s0` to `ss`: every `sg` that `mg_pre_xf`
/// admits for the pair has `l` in the second row's image, since the first row's head has it, so
/// `surface`'s witness carries the pair part way.
proof fn lemma_mg_mid_grow(
    s0: &Store,
    ss: &Store,
    ra: Rw,
    rb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    hb: Rw,
)
    requires
        rres(s0, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s0, rb) == Some(hb),
        grow_out(s0, ss, hb, l),
    ensures
        mg_mid(s0, ss, Typ::Record(ra), Typ::Record(rb)),
        xf_keeps(s0, ss),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let ha = Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na));
    reveal(grow_out);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies grow_wit(s0, ss, fs, sg) by {
        reveal(mg_pre_xf);
        assert(apply(sg, ta) == Typ::Record(apply_rw(sg, ra)));
        assert(apply(sg, tb) == Typ::Record(apply_rw(sg, rb)));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_apply_rres(sg, s0, rb, hb);
        lemma_kr_all_via(
            apply_rw(sg, ra),
            apply_rw(sg, rb),
            apply_rw(sg, ha),
            apply_rw(sg, hb),
        );
        lemma_kr_all_find(l, apply(sg, fa), apply(sg, ma), apply_rw(sg, na), apply_rw(sg, hb));
    }
}

/// A call that runs part way on the pair and then runs on the pair again from where it stopped:
/// step 2 for the whole.
proof fn lemma_mg_out_seq(s0: &Store, ss: &Store, s: &Store, a: Typ, b: Typ)
    requires
        s0.wf(),
        ss.wf(),
        fin(s0),
        fin(ss),
        fin(s),
        extends(s0, ss),
        extends(ss, s),
        s0.limit() <= ss.limit(),
        typ_below(a, s0.limit()),
        typ_below(b, s0.limit()),
        xf_in(s0, a, b),
        mg_mid(s0, ss, a, b),
        xf_keeps(s0, ss),
        mg_out(ss, s, a, b),
    ensures
        mg_out(s0, s, a, b),
{
    lemma_xf_part_self(s0, a, b);
    lemma_mg_part_step(s0, ss, s, a, b, a, b);
    lemma_mg_mid_done(s0, s, a, b);
}

/// The record arm at its end: step 2 for the pair.
proof fn lemma_xf_rows_rest(
    s0: &Store,
    s2: &Store,
    s: &Store,
    ta: Typ,
    tb: Typ,
    na: Typ,
    nb: Typ,
)
    requires
        s0.wf(),
        s2.wf(),
        fin(s2),
        fin(s),
        extends(s0, s2),
        extends(s2, s),
        s0.limit() <= s2.limit(),
        xf_in(s0, ta, tb),
        xf_part(s0, ta, tb, na, nb),
        xf_keeps(s0, s2),
        mg_mid(s0, s2, ta, tb),
        mg_out(s2, s, na, nb),
    ensures
        mg_out(s0, s, ta, tb),
{
    lemma_mg_part_step(s0, s2, s, ta, tb, na, nb);
    lemma_mg_mid_done(s0, s, ta, tb);
}

/// `mg_out` reads its inputs through the store: pairs that resolve alike have one `mg_out`.
pub proof fn lemma_mg_out_res(s0: &Store, s: &Store, a: Typ, b: Typ, a2: Typ, b2: Typ)
    requires
        res(s0, a) is Some,
        res(s0, b) is Some,
        res(s0, a) == res(s0, a2),
        res(s0, b) == res(s0, b2),
        mg_out(s0, s, a2, b2),
    ensures
        mg_out(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    let (ha, hb) = (res(s0, a)->Some_0, res(s0, b)->Some_0);
    if fin(s0) {
        lemma_full_res_eq(s0, a, a2);
        lemma_full_res_eq(s0, b, b2);
    }
    assert forall|sg: Subst| respects(sg, s0) implies (unifies(sg, a, b) <==> unifies(
        sg,
        a2,
        b2,
    )) by {
        lemma_apply_res(sg, s0, a, ha);
        lemma_apply_res(sg, s0, a2, ha);
        lemma_apply_res(sg, s0, b, hb);
        lemma_apply_res(sg, s0, b2, hb);
        lemma_kall_via(apply(sg, a), apply(sg, b), apply(sg, ha), apply(sg, hb));
        lemma_kall_via(apply(sg, a2), apply(sg, b2), apply(sg, ha), apply(sg, hb));
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        assert(mg_pre(s0, fs, sg, a2, b2));
        lemma_mg_step_res(s0, s, fs, sg, a, b, a2, b2);
    }
    if xf_in(s0, a, b) {
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, a, b)]
            mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
            reveal(mg_pre_xf);
            assert(mg_pre_xf(s0, fs, sg, a2, b2));
            lemma_mg_step_res(s0, s, fs, sg, a, b, a2, b2);
        }
    }
}

/// A pair of variants has step 2 when the pair of records of the same rows has it: every premise,
/// `unifies` and the class read a variant's row as a record's, and the re-choice is empty.
proof fn lemma_mg_out_variant(s0: &Store, s: &Store, ra: Rw, rb: Rw)
    requires
        xf_in(s0, Typ::Variant(ra), Typ::Variant(rb)),
        xf_in(s0, Typ::Record(ra), Typ::Record(rb)) ==> mg_out(
            s0,
            s,
            Typ::Record(ra),
            Typ::Record(rb),
        ),
    ensures
        mg_out(s0, s, Typ::Variant(ra), Typ::Variant(rb)),
{
    let (va, vb, ta, tb) = (
        Typ::Variant(ra),
        Typ::Variant(rb),
        Typ::Record(ra),
        Typ::Record(rb),
    );
    lemma_res_of_stuck(s0, va);
    lemma_res_of_stuck(s0, vb);
    lemma_res_of_stuck(s0, ta);
    lemma_res_of_stuck(s0, tb);
    lemma_full_variant(s0, va, ra);
    lemma_full_variant(s0, vb, rb);
    lemma_full_record(s0, ta, ra);
    lemma_full_record(s0, tb, rb);
    let (fa, fb) = (full_rw(s0, ra), full_rw(s0, rb));
    assert(full(s0, va) == Typ::Variant(fa) && full(s0, ta) == Typ::Record(fa));
    assert(full(s0, vb) == Typ::Variant(fb) && full(s0, tb) == Typ::Record(fb));
    assert(xf_in(s0, ta, tb));
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, va, vb)]
        mg_pre_xf(s0, fs, sg, va, vb) implies mg_step(s0, s, fs, sg, va, vb) by {
        reveal(mg_pre_xf);
        assert(apply(sg, va) == Typ::Variant(apply_rw(sg, ra)));
        assert(apply(sg, vb) == Typ::Variant(apply_rw(sg, rb)));
        assert(apply(sg, ta) == Typ::Record(apply_rw(sg, ra)));
        assert(apply(sg, tb) == Typ::Record(apply_rw(sg, rb)));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        assert(ps_a(sg, full(s0, ta)) == ps_a(sg, full(s0, va)));
        assert(ps_a(sg, full(s0, tb)) == ps_a(sg, full(s0, vb)));
        assert(ld_t(s0, sg, full(s0, ta)) == ld_t(s0, sg, full(s0, va)));
        assert(ld_t(s0, sg, full(s0, tb)) == ld_t(s0, sg, full(s0, vb)));
        assert(af_t(sg, full(s0, ta)) == af_t(sg, full(s0, va)));
        assert(af_t(sg, full(s0, tb)) == af_t(sg, full(s0, vb)));
        assert(fd_t(fs, full(s0, ta)) == fd_t(fs, full(s0, va)));
        assert(fd_t(fs, full(s0, tb)) == fd_t(fs, full(s0, vb)));
        assert(mg_pre_xf(s0, fs, sg, ta, tb));
        assert(mg_step(s0, s, fs, sg, ta, tb));
        reveal(mg_step);
        let (sg1, sg2, fs2) = choose|sg1: Subst, sg2: Subst, fs2: Set<u32>|
            {
                &&& re_choice(s0, sg, sg1, ta, tb)
                &&& respects(sg2, s)
                &&& agree(sg1, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
            };
        lemma_fd_flags_leaf(fs, full(s0, ta));
        lemma_fd_flags_leaf(fs, full(s0, tb));
        lemma_re_choice_xf(s0, sg, sg1, ta, tb);
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, va, vb);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, va, vb)]
        mg_pre(s0, fs, sg, va, vb) implies mg_step(s0, s, fs, sg, va, vb) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, va, vb));
    }
}

proof fn lemma_mg_step_res(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    sg: Subst,
    a: Typ,
    b: Typ,
    a2: Typ,
    b2: Typ,
)
    requires
        full(s0, a) == full(s0, a2),
        full(s0, b) == full(s0, b2),
        mg_step(s0, s, fs, sg, a2, b2),
    ensures
        mg_step(s0, s, fs, sg, a, b),
{
    reveal(mg_step);
    let (sg1, sg2, fs2) = choose|sg1: Subst, sg2: Subst, fs2: Set<u32>|
        {
            &&& re_choice(s0, sg, sg1, a2, b2)
            &&& respects(sg2, s)
            &&& agree(sg1, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
        };
    assert(re_choice(s0, sg, sg1, a, b));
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

/// `p` is the presence variable of an entry of uncertain presence of `t`, at any depth through
/// functions and rows (a variant's row is read as a record's).
/// `example_presence_rechoice_misses_dead_field` shows that a re-choice of these atoms alone does
/// not make step 2 hold.
pub open spec fn pres_t(p: u32, t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(_, r) => pres_args(p, t, 0) || pres_t(p, *r),
        Typ::Record(r) => pres_r(p, r),
        Typ::Variant(r) => pres_r(p, r),
        _ => false,
    }
}

/// `pres_t` of some argument of the function `t` from the `i`-th on, read by a recursion on the
/// index as `ps_args` is: an `exists` triggered on a call of `pres_t` inside its own body never
/// fires from outside.
pub open spec fn pres_args(p: u32, t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            pres_t(p, xs[i as int]) || pres_args(p, t, i + 1)
        } else {
            false
        },
        _ => false,
    }
}

pub open spec fn pres_r(p: u32, r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => pres_t(p, *t) || pres_r(p, *rest),
        Rw::Maybe(_, q, t, _, rest) => *q == Typ::Var(p) || pres_t(p, *t) || pres_r(p, *rest),
        _ => false,
    }
}

/// `p` stands in `t` as a type or a row variable, a flag included, where `apply` reads `t`
/// (`occT` of `GoatUnifySpec.v`). A function's arguments are read by a recursion on the index, as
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

/// Every occurrence of `p` in `t`, as a type or a row variable, is where `sg` reads it dead
/// (`deadT` of `GoatUnifySpec.v`): inside a field of an entry whose presence `sg` reads `Bool`.
/// `d` says the walk is already inside such a place. The walk is over `t` itself, not
/// `apply(sg, t)`: a re-choice changes the atoms that stand in `t`, not those inside the images
/// `sg` gives its variables.
pub open spec fn dead_t(sg: Subst, p: u32, d: bool, t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => v == p ==> d,
        Typ::Func(xs, r) => {
            &&& forall|i: int| 0 <= i < xs.len() ==> dead_t(sg, p, d, #[trigger] xs[i])
            &&& dead_t(sg, p, d, *r)
        },
        Typ::Record(r) => dead_rw(sg, p, d, r),
        Typ::Variant(r) => dead_rw(sg, p, d, r),
        _ => true,
    }
}

pub open spec fn dead_rw(sg: Subst, p: u32, d: bool, r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            dead_t(sg, p, d, *t) && dead_t(sg, p, d, *m) && dead_rw(sg, p, d, *rest)
        },
        Rw::Maybe(_, q, t, m, rest) => {
            &&& dead_t(sg, p, d, *q)
            &&& dead_t(sg, p, d || apply(sg, *q) == Typ::Bool, *t)
            &&& dead_t(sg, p, d, *m)
            &&& dead_rw(sg, p, d, *rest)
        },
        Rw::Var(w) => w == p ==> d,
        Rw::Empty => true,
    }
}

pub open spec fn dead_only(sg: Subst, p: u32, t: Typ) -> bool {
    dead_t(sg, p, false, t)
}

/// `sg1` gives `p` the images `sg` gives it, as a type and as a row variable.
pub open spec fn same_at(sg: Subst, sg1: Subst, p: u32) -> bool {
    sub_ty(sg1, p) == sub_ty(sg, p) && sub_row(sg1, p) == sub_row(sg, p)
}

/// `sg1` is `sg` with any images at atoms that stand in `a` or `b`, each only where `sg` reads it
/// dead in both (`ReChoice` of `GoatUnifySpec.v`), and with the sorts of `sg`.
pub open spec fn re_at(sg: Subst, sg1: Subst, a: Typ, b: Typ) -> bool {
    &&& sg1.tsort == sg.tsort
    &&& sg1.rsort == sg.rsort
    &&& forall|p: u32|
        #![trigger same_at(sg, sg1, p)]
        same_at(sg, sg1, p) || ((occ_t(p, a) || occ_t(p, b)) && dead_only(sg, p, a) && dead_only(
            sg,
            p,
            b,
        ))
}

/// `p` stands in `a` or `b` and `sg` reads it dead in both: a re-choice may give it any image.
pub open spec fn re_free(sg: Subst, p: u32, a: Typ, b: Typ) -> bool {
    (occ_t(p, a) || occ_t(p, b)) && dead_only(sg, p, a) && dead_only(sg, p, b)
}

/// `p` is bound in `s` to a type whose reading has an atom `re_free` on `a` and `b`, and `sg1`
/// reads `p` as that reading: a bound copy follows the re-choice. Without it `agree`, which
/// covers bound old variables, would pin `p` to `sg`'s image while the re-choice moves what `p`
/// is bound to (`example_rechoice_reaches_bound_copy`).
pub open spec fn re_bound(s: &Store, sg: Subst, sg1: Subst, a: Typ, b: Typ, p: u32) -> bool {
    ||| {
        &&& bound(s, p) is Some
        &&& sub_row(sg1, p) == sub_row(sg, p)
        &&& sub_ty(sg1, p) == apply(sg1, full(s, Typ::Var(p)))
        &&& exists|q: u32| #[trigger] occ_t(q, full(s, Typ::Var(p))) && re_free(sg, q, a, b)
    }
    ||| {
        &&& rbound(s, p) is Some
        &&& sub_ty(sg1, p) == sub_ty(sg, p)
        &&& sub_row(sg1, p) == apply_rw(sg1, full_rw(s, Rw::Var(p)))
        &&& exists|q: u32| #[trigger] occ_rw(q, full_rw(s, Rw::Var(p))) && re_free(sg, q, a, b)
    }
}

/// `re_at` on the readings `a` and `b` through `s`, with the bound variables of `s` free to
/// follow (`re_bound`).
pub open spec fn re_at_s(s: &Store, sg: Subst, sg1: Subst, a: Typ, b: Typ) -> bool {
    &&& sg1.tsort == sg.tsort
    &&& sg1.rsort == sg.rsort
    &&& forall|p: u32|
        #![trigger same_at(sg, sg1, p)]
        same_at(sg, sg1, p) || re_free(sg, p, a, b) || re_bound(s, sg, sg1, a, b, p)
}

/// Conclusion 1 of `UnifierMostGeneral` for the two inputs of a call, with the store's bindings
/// applied: `sg1` is a re-choice of `sg` on them, and makes each the same type as `sg` does.
/// Equality is up to the re-choice: `sg` itself need not agree with the result of the call.
pub open spec fn re_choice(s: &Store, sg: Subst, sg1: Subst, a: Typ, b: Typ) -> bool {
    &&& re_at_s(s, sg, sg1, full(s, a), full(s, b))
    &&& kall(apply(sg1, full(s, a)), apply(sg, full(s, a)))
    &&& kall(apply(sg1, full(s, b)), apply(sg, full(s, b)))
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
proof fn example_presence_rechoice_misses_dead_field(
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
proof fn example_rechoice_reaches_bound_copy(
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

/// `sg` is a re-choice of itself on any pair.
proof fn lemma_re_choice_empty(s: &Store, sg: Subst, a: Typ, b: Typ)
    ensures
        re_choice(s, sg, sg, a, b),
{
    lemma_kall_refl(apply(sg, full(s, a)));
    lemma_kall_refl(apply(sg, full(s, b)));
}

/// A re-choice on two types of the class `xf_t` whose flags are leaves is `sg` itself: such a type
/// has no dead place, so an atom that stands in it is not dead-only.
pub proof fn lemma_re_choice_xf(s: &Store, sg: Subst, sg1: Subst, a: Typ, b: Typ)
    requires
        re_choice(s, sg, sg1, a, b),
        xf_t(full(s, a)),
        xf_t(full(s, b)),
        flags_leaf(full(s, a)),
        flags_leaf(full(s, b)),
    ensures
        sg1 == sg,
{
    let (fa, fb) = (full(s, a), full(s, b));
    assert forall|p: u32| !#[trigger] re_free(sg, p, fa, fb) by {
        if dead_only(sg, p, fa) && dead_only(sg, p, fb) {
            lemma_xf_dead_no_occ(sg, p, fa);
            lemma_xf_dead_no_occ(sg, p, fb);
        }
    }
    assert forall|p: u32| #[trigger] same_at(sg, sg1, p) by {
        if !same_at(sg, sg1, p) {
            assert(!re_free(sg, p, fa, fb));
        }
    }
    assert forall|p: u32| #[trigger] (sg1.ty)(p) == (sg.ty)(p) by {
        assert(same_at(sg, sg1, p));
    }
    assert forall|p: u32| #[trigger] (sg1.row)(p) == (sg.row)(p) by {
        assert(same_at(sg, sg1, p));
    }
    assert(sg1.ty =~= sg.ty);
    assert(sg1.row =~= sg.row);
}

/// In a type of the class `xf_t` whose flags are leaves, an atom read dead from the top does not
/// stand at all.
proof fn lemma_xf_dead_no_occ(sg: Subst, p: u32, t: Typ)
    requires
        xf_t(t),
        flags_leaf(t),
        dead_t(sg, p, false, t),
    ensures
        !occ_t(p, t),
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(_, r) => {
            lemma_xf_dead_no_occ_args(sg, p, t, 0);
            lemma_xf_dead_no_occ(sg, p, *r);
        },
        Typ::Record(r) | Typ::Variant(r) => lemma_xf_dead_no_occ_rw(sg, p, r),
        _ => {},
    }
}

proof fn lemma_xf_dead_no_occ_rw(sg: Subst, p: u32, r: Rw)
    requires
        xf_rw(r),
        flags_leaf_rw(r),
        dead_rw(sg, p, false, r),
    ensures
        !occ_rw(p, r),
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            lemma_xf_dead_no_occ(sg, p, *t);
            assert(leaf_t(*m) && dead_t(sg, p, false, *m));
            if let Typ::Var(w) = *m {
                assert(w != p);
            }
            assert(!occ_t(p, *m));
            lemma_xf_dead_no_occ_rw(sg, p, *rest);
        },
        Rw::Var(w) => {
            assert(w != p);
        },
        _ => {},
    }
}

proof fn lemma_xf_dead_no_occ_args(sg: Subst, p: u32, t: Typ, i: nat)
    requires
        xf_t(t),
        flags_leaf(t),
        dead_t(sg, p, false, t),
        t is Func,
    ensures
        !occ_args(p, t, i),
    decreases t, 1nat, (t->Func_0.len() - i) as nat,
{
    if i < t->Func_0.len() {
        let x = t->Func_0[i as int];
        assert(xf_t(x) && flags_leaf(x) && dead_t(sg, p, false, x));
        lemma_xf_dead_no_occ(sg, p, x);
        lemma_xf_dead_no_occ_args(sg, p, t, i + 1);
    }
}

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

/// `sg1` leaves the type `t` the same type as `sg` makes it: one input's half of `re_choice`.
pub open spec fn re_keeps(sg: Subst, sg1: Subst, t: Typ) -> bool {
    kall(apply(sg1, t), apply(sg, t))
}

/// Not a function, record, variant or recursive type: a variable or a constant.
pub open spec fn leaf_t(t: Typ) -> bool {
    !(t is Func || t is Record || t is Variant || t is Rec)
}

/// Every method flag of `t` is a leaf (`METHOD`, `PLAIN` or a flag variable). The calculus has no
/// flags; this is what lets a flag be compared by `==` where `dead_t` keeps a re-chosen atom out.
pub open spec fn flags_leaf(t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => (forall|i: int| 0 <= i < xs.len() ==> flags_leaf(#[trigger] xs[i]))
            && flags_leaf(*r),
        Typ::Record(r) | Typ::Variant(r) => flags_leaf_rw(r),
        _ => true,
    }
}

pub open spec fn flags_leaf_rw(r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => leaf_t(*m) && flags_leaf(*t) && flags_leaf_rw(*rest),
        Rw::Maybe(_, _, t, m, rest) => leaf_t(*m) && flags_leaf(*t) && flags_leaf_rw(*rest),
        _ => true,
    }
}

/// `sg1` differs from `sg` only at atoms that `sg` reads dead in `t` from the top.
pub open spec fn off_dead(sg: Subst, sg1: Subst, t: Typ) -> bool {
    forall|p: u32| #![trigger same_at(sg, sg1, p)] same_at(sg, sg1, p) || dead_t(sg, p, false, t)
}

pub open spec fn off_dead_rw(sg: Subst, sg1: Subst, r: Rw) -> bool {
    forall|p: u32| #![trigger same_at(sg, sg1, p)] same_at(sg, sg1, p) || dead_rw(sg, p, false, r)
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
proof fn lemma_rperm_cons_maybe(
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

/// The re-choices of two parts of a call, joined atom by atom: an atom `sg1` re-chooses takes
/// `sg1`'s images, any other `sg2`'s.
pub open spec fn re_join(sg: Subst, sg1: Subst, sg2: Subst) -> Subst {
    Sub {
        ty: |p: u32|
            if same_at(sg, sg1, p) {
                (sg2.ty)(p)
            } else {
                (sg1.ty)(p)
            },
        row: |p: u32|
            if same_at(sg, sg1, p) {
                (sg2.row)(p)
            } else {
                (sg1.row)(p)
            },
        ..sg
    }
}

/// Two re-choices on the inputs of a call, each made for one part: their join is a re-choice on
/// the inputs and keeps both. An atom may be re-chosen by both parts.
pub proof fn lemma_re_keeps_parts_dead(sg: Subst, sg1: Subst, sg2: Subst, t1: Typ, t2: Typ)
    requires
        re_at(sg, sg1, t1, t2),
        re_at(sg, sg2, t1, t2),
        ps_a(sg, t1),
        ps_a(sg, t2),
        flags_leaf(t1),
        flags_leaf(t2),
    ensures
        re_at(sg, re_join(sg, sg1, sg2), t1, t2),
        re_keeps(sg, re_join(sg, sg1, sg2), t1),
        re_keeps(sg, re_join(sg, sg1, sg2), t2),
{
    let j = re_join(sg, sg1, sg2);
    assert forall|p: u32| #![trigger same_at(sg, j, p)]
        same_at(sg, j, p) || ((occ_t(p, t1) || occ_t(p, t2)) && dead_only(sg, p, t1)
            && dead_only(sg, p, t2)) by {
        if same_at(sg, sg1, p) {
            assert(same_at(sg, sg2, p) ==> same_at(sg, j, p));
        } else {
            assert(sub_ty(j, p) == sub_ty(sg1, p));
        }
    }
    lemma_dead_frame(sg, j, t1);
    lemma_dead_frame(sg, j, t2);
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
proof fn lemma_dead_re(sg: Subst, sg1: Subst, p: u32, d: bool, t: Typ)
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

/// A re-choice made against a re-choice `sg1` of `sg` is a re-choice of `sg`, and keeps the inputs.
pub proof fn lemma_re_keeps_seq(sg: Subst, sg1: Subst, sg2: Subst, a: Typ, b: Typ)
    requires
        re_at(sg, sg1, a, b),
        re_at(sg1, sg2, a, b),
        ps_a(sg, a),
        ps_a(sg, b),
        flags_leaf(a),
        flags_leaf(b),
    ensures
        re_at(sg, sg2, a, b),
        re_keeps(sg, sg2, a),
        re_keeps(sg, sg2, b),
{
    assert forall|c: u32| #[trigger] same_at(sg, sg1, c) || dead_t(sg, c, false, a) by {
        assert(same_at(sg, sg1, c) || dead_only(sg, c, a));
    }
    assert forall|c: u32| #[trigger] same_at(sg, sg1, c) || dead_t(sg, c, false, b) by {
        assert(same_at(sg, sg1, c) || dead_only(sg, c, b));
    }
    assert forall|p: u32| #![trigger same_at(sg, sg2, p)]
        same_at(sg, sg2, p) || ((occ_t(p, a) || occ_t(p, b)) && dead_only(sg, p, a)
            && dead_only(sg, p, b)) by {
        if same_at(sg, sg1, p) && !same_at(sg1, sg2, p) {
            lemma_dead_re(sg, sg1, p, false, a);
            lemma_dead_re(sg, sg1, p, false, b);
        }
    }
    lemma_dead_frame(sg, sg2, a);
    lemma_dead_frame(sg, sg2, b);
}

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

proof fn lemma_reads_args_at_len(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat)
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
