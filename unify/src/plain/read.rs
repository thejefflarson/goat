//! Reading a variable through the store: what a type or row variable is bound to, and the type or
//! row a chain of bindings settles on.

use super::*;
use vstd::prelude::*;

verus! {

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

pub(super) proof fn lemma_res_stable(s: &Store, t: Typ, k: nat, j: nat)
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

pub(super) proof fn lemma_res_is(s: &Store, t: Typ, k: nat)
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

pub(super) proof fn lemma_res_stuck(s: &Store, t: Typ, r: Typ)
    requires
        res(s, t) == Some(r),
    ensures
        is_stuck(s, r),
{
    assert(exists|k: nat| settles(s, t, k));
}

pub(super) proof fn lemma_res_of_stuck(s: &Store, t: Typ)
    requires
        is_stuck(s, t),
    ensures
        res(s, t) == Some(t),
{
    assert(settles(s, t, 0));
    lemma_res_is(s, t, 0);
}

pub(super) proof fn lemma_res_step(s: &Store, v: u32, u: Typ)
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

pub(super) proof fn lemma_res_ext(s: &Store, s2: &Store, t: Typ, r: Typ)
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

pub(super) proof fn lemma_res_ext_k(s: &Store, s2: &Store, t: Typ, k: nat)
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

pub(super) proof fn lemma_res_none_ext(s: &Store, s2: &Store, t: Typ)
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

pub(super) proof fn lemma_none_ext_k(s: &Store, s2: &Store, t: Typ, k: nat)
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

pub(super) proof fn lemma_rres_stable(s: &Store, r: Rw, k: nat, j: nat)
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

pub(super) proof fn lemma_rres_is(s: &Store, r: Rw, k: nat)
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

pub(super) proof fn lemma_rres_stuck(s: &Store, r: Rw, h: Rw)
    requires
        rres(s, r) == Some(h),
    ensures
        is_rstuck(s, h),
{
    assert(exists|k: nat| rsettles(s, r, k));
}

pub(super) proof fn lemma_rres_of_stuck(s: &Store, r: Rw)
    requires
        is_rstuck(s, r),
    ensures
        rres(s, r) == Some(r),
{
    assert(rsettles(s, r, 0));
    lemma_rres_is(s, r, 0);
}

pub(super) proof fn lemma_rres_step(s: &Store, v: u32, u: Rw)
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

pub(super) proof fn lemma_rres_ext(s: &Store, s2: &Store, r: Rw, h: Rw)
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

pub(super) proof fn lemma_rres_ext_k(s: &Store, s2: &Store, r: Rw, k: nat)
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

pub(super) proof fn lemma_rres_none_ext(s: &Store, s2: &Store, r: Rw)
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

pub(super) proof fn lemma_rnone_ext_k(s: &Store, s2: &Store, r: Rw, k: nat)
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

pub(super) proof fn lemma_res_k_step(s: &Store, t: Typ, j: nat)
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

pub(super) proof fn lemma_rres_k_step(s: &Store, r: Rw, j: nat)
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

pub(super) proof fn lemma_extends_trans(a: &Store, b: &Store, c: &Store)
    requires
        extends(a, b),
        extends(b, c),
    ensures
        extends(a, c),
{
}

pub(super) proof fn lemma_extends_refl(a: &Store)
    ensures
        extends(a, a),
{
}

} // verus!
