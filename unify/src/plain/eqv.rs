//! `eqv`: when two types read as the same type under the store, the equi-recursive unfolding
//! it rests on, and its lemmas.

use super::*;
use vstd::prelude::*;

verus! {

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
/// `proofs/Calculus/Defs.v` (`req_head` and `req_swap`, with the symmetry and transitivity they close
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

pub(super) proof fn lemma_args_at(s: &Store, xs: Seq<Typ>, ys: Seq<Typ>, n: nat, i: int)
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

pub(super) proof fn lemma_args_all(s: &Store, xs: Seq<Typ>, ys: Seq<Typ>, n: nat)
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

pub(super) proof fn lemma_hyp_mono(s: &Store, e: Set<(Typ, Typ)>, n: nat)
    requires
        hyp(s, e, n + 1),
    ensures
        hyp(s, e, n),
{
    assert forall|p: (Typ, Typ)| #[trigger] e.contains(p) implies eqv(s, p.0, p.1, n) by {
        lemma_eqv_mono(s, p.0, p.1, n);
    }
}

pub(super) proof fn lemma_gives_use(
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

pub(super) proof fn lemma_gives_rw_use(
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

pub(super) proof fn lemma_gives_of_sound(s: &Store, e: Set<(Typ, Typ)>, a: Typ, b: Typ)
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

pub(super) proof fn lemma_gives_rw_of_all(s: &Store, e: Set<(Typ, Typ)>, ra: Rw, rb: Rw)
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

pub(super) proof fn lemma_eqv_refl(s: &Store, a: Typ, n: nat)
    ensures
        eqv(s, a, a, n),
    decreases n, 1nat,
{
    lemma_eqv_of_res_eq(s, a, a, n);
}

pub(super) proof fn lemma_eqv_of_res_eq(s: &Store, a: Typ, b: Typ, n: nat)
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

pub(super) proof fn lemma_eqv_rw_refl(s: &Store, r: Rw, n: nat)
    ensures
        eqv_rw(s, r, r, n),
    decreases n, 3nat,
{
    lemma_eqv_rw_of_res_eq(s, r, r, n);
}

/// Two rows that read to the same head are equal.
pub(super) proof fn lemma_eqv_rw_of_res_eq(s: &Store, ra: Rw, rb: Rw, n: nat)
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
pub(super) proof fn lemma_drop_right(s: &Store, ra: Rw, rb: Rw, n: nat)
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

pub(super) proof fn lemma_args_sym(s: &Store, xs: Seq<Typ>, ys: Seq<Typ>, n: nat)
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
pub(super) proof fn lemma_swap_head_l(s: &Store, ra: Rw, rb: Rw, l: Seq<char>, t: Typ, m: Typ, r: Rw, n: nat)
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
pub(super) proof fn lemma_swap_head_r(s: &Store, ra: Rw, rb: Rw, l: Seq<char>, t: Typ, m: Typ, r: Rw, n: nat)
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

pub(super) proof fn lemma_eqv_rw_sym(s: &Store, ra: Rw, rb: Rw, n: nat)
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

pub(super) proof fn lemma_eqv_sym(s: &Store, a: Typ, b: Typ, n: nat)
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
pub(super) proof fn lemma_eqv_mono(s: &Store, a: Typ, b: Typ, n: nat)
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

pub(super) proof fn lemma_eqv_swap_mono(s: &Store, l: Seq<char>, t: Typ, m: Typ, r: Rw, other: Rw, n: nat)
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

pub(super) proof fn lemma_eqv_rw_mono(s: &Store, ra: Rw, rb: Rw, n: nat)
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
pub(super) proof fn lemma_rfind_m_ext(s: &Store, s2: &Store, r: Rw, l: Seq<char>, k: nat)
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
pub(super) proof fn lemma_rfind_ext(s: &Store, s2: &Store, r: Rw, l: Seq<char>, k: nat)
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
pub(super) proof fn lemma_rfind_k_m(s: &Store, r: Rw, l: Seq<char>, k: nat)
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

pub(super) proof fn lemma_eqv_swap_ext(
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
pub(super) proof fn lemma_pres_in_ext(s: &Store, s2: &Store, p: Typ)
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
pub(super) proof fn lemma_pres_same_ext(s: &Store, s2: &Store, p1: Typ, p2: Typ)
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
pub(super) proof fn lemma_gone_ext(s: &Store, s2: &Store, h: Rw)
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

pub(super) proof fn lemma_eqv_rw_ext(s: &Store, s2: &Store, ra: Rw, rb: Rw, n: nat)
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

pub(super) proof fn lemma_eqv_ext(s: &Store, s2: &Store, a: Typ, b: Typ, n: nat)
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

pub(super) proof fn lemma_sound_sym(s: &Store, a: Typ, b: Typ)
    requires
        sound(s, a, b),
    ensures
        sound(s, b, a),
{
    assert forall|n: nat| #[trigger] eqv(s, b, a, n) by {
        lemma_eqv_sym(s, a, b, n);
    }
}

pub(super) proof fn lemma_sound_ext(s: &Store, s2: &Store, a: Typ, b: Typ)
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

pub(super) proof fn lemma_sound_of_res_eq(s: &Store, a: Typ, b: Typ)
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
pub(super) proof fn lemma_bind_sound(s: &Store, s2: &Store, a: Typ, b: Typ, x: u32, rb: Typ)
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
pub(super) proof fn lemma_func_sound(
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

} // verus!
