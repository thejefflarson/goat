//! Unification of the plain fragment (type variables, constructors, functions) over the checker's
//! store, with its soundness proof. A node outside the fragment, or any constraint on a variable,
//! is handed to the rest of the unifier through [`Outside::escape`].
//!
//! `eqv` below says when two types read as the same type under the store's substitution; see
//! `proofs/verus/README.md` for how it restates `teq` of `goat.ott`.

use crate::store::Store;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use crate::store::Typ;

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

/// `new` keeps every binding of `old`.
pub open spec fn extends(old: &Store, new: &Store) -> bool {
    forall|v: u32| #![trigger bound(new, v)]
        bound(old, v) is Some ==> bound(new, v) == bound(old, v)
}

/// `a` and `b` read as the same type, to `n` levels of constructors. Variables read as what
/// their chain of bindings ends at (a chain that never ends reads as anything); an unbound
/// variable equals only itself; two functions are equal when their arguments and results are
/// (`teq_arrow`); any other pair is equal when it is the same type.
pub open spec fn eqv(s: &Store, a: Typ, b: Typ, n: nat) -> bool
    decreases n, 1nat,
{
    if n == 0 {
        true
    } else {
        match (res(s, a), res(s, b)) {
            (Some(Typ::Func(xs, r)), Some(Typ::Func(ys, q))) => {
                eqv_args(s, xs, ys, (n - 1) as nat) && eqv(s, *r, *q, (n - 1) as nat)
            },
            (Some(ra), Some(rb)) => ra == rb,
            _ => true,
        }
    }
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
        if let Some(Typ::Func(xs, q)) = res(s, a) {
            assert forall|i: int|
                0 <= i < xs.len() implies #[trigger] eqv(s, xs[i], xs[i], (n - 1) as nat) by {
                lemma_eqv_refl(s, xs[i], (n - 1) as nat);
            }
            lemma_args_all(s, xs, xs, (n - 1) as nat);
            lemma_eqv_refl(s, *q, (n - 1) as nat);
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

proof fn lemma_eqv_sym(s: &Store, a: Typ, b: Typ, n: nat)
    requires
        eqv(s, a, b, n),
    ensures
        eqv(s, b, a, n),
    decreases n,
{
    reveal_with_fuel(eqv, 2);
    if n > 0 {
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
    }
}

proof fn lemma_eqv_ext(s: &Store, s2: &Store, a: Typ, b: Typ, n: nat)
    requires
        extends(s, s2),
        eqv(s, a, b, n),
    ensures
        eqv(s2, a, b, n),
    decreases n,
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

} // verus!
