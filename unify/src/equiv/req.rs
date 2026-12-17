//! The four specifications of type equality, side by side. Each answers a different question, so
//! none is a copy of another:
//!
//! - `teq` is syntactic: two types are equal when they are the same value. It restates Rocq's
//!   `teq` on the plain fragment, where there is no `mu`, no rows and no `teq_swap`.
//! - `teq_to` and `req_to` (with `teq_args_to` and `req_swap_to`) are equality of finished
//!   types and rows to a given number of levels, with each row matched up to reordering. Their
//!   swap rule spends a level on every entry, which keeps them structurally recursive.
//! - `teq_req` is `teq_to` at every depth. It is the notion the most-general proof concludes
//!   with, and it is not `teq`: two records with the same entries in a different order are
//!   `teq_req` and different values.
//!
//! `crate::equiv::kt` defines `kt` and `kall`, which match rows by `rperm` and are an equivalence at
//! each depth. `teq_to` is not (its swap rule spends a level on every entry), so the two stay
//! apart; on types free of `mu` and uncertain entries `lemma_kall_teq_req` and
//! `lemma_teq_req_kall` show `kall` and `teq_req` agree.

use crate::equiv::kt::rfind_t;
use crate::subst::model::{Rw, Typ};
use vstd::prelude::*;

verus! {

/// Rocq's `teq` on the plain fragment. Without `mu`, rows and `teq_swap`, its syntax-directed
/// rules (`teq_int`, `teq_float`, `teq_bool`, `teq_string`, `teq_arrow`, and reflexivity on
/// variables) hold exactly between types that are the same, once functions are curried (`curry`).
pub open spec fn teq(u: Typ, v: Typ) -> bool {
    u == v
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

pub proof fn lemma_teq_args_refl(xs: Seq<Typ>, n: nat)
    ensures
        teq_args_to(xs, xs, n),
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(teq_args_to, 2);
    if xs.len() > 0 {
        lemma_teq_to_refl(xs[0], n);
        lemma_teq_args_refl(xs.drop_first(), n);
    }
}

pub proof fn lemma_teq_to_refl(u: Typ, n: nat)
    ensures
        teq_to(u, u, n),
    decreases n, 1nat,
{
    reveal_with_fuel(teq_to, 2);
    if n > 0 {
        match u {
            Typ::Func(xs, r) => {
                lemma_teq_args_refl(xs, (n - 1) as nat);
                lemma_teq_to_refl(*r, (n - 1) as nat);
            },
            Typ::Record(r) | Typ::Variant(r) => lemma_req_to_refl(r, (n - 1) as nat),
            _ => {},
        }
    }
}

pub proof fn lemma_req_to_refl(r: Rw, n: nat)
    ensures
        req_to(r, r, n),
    decreases n, 2nat,
{
    reveal_with_fuel(req_to, 2);
    if n > 0 {
        if let Rw::Ext(_, t, m, rest) = r {
            lemma_teq_to_refl(*t, (n - 1) as nat);
            lemma_teq_to_refl(*m, (n - 1) as nat);
            lemma_req_to_refl(*rest, (n - 1) as nat);
        }
    }
}

/// `teq` implies `teq_req`: the syntactic relation is the smaller one.
pub proof fn lemma_teq_implies_teq_req(u: Typ, v: Typ)
    requires
        teq(u, v),
    ensures
        teq_req(u, v),
{
    assert forall|n: nat| #[trigger] teq_to(u, v, n) by {
        lemma_teq_to_refl(u, n);
    }
}

} // verus!
