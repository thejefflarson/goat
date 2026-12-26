//! The variables a type still mentions once the substitution is followed: `free_vars` of
//! `Unifier::resolve`, without building the resolved type. Inside the `verus!` block, verified by
//! `proofs/verus/run.sh`.
//!
//! Following a binding costs one unit of fuel; a type that runs out of fuel, or that holds a
//! construct this module does not read yet (an entry of uncertain presence), is reported as not
//! done and the caller uses the old path.
//!
//! A recursive type's binder is in two sets while its body is read: `sh`, the binders the
//! substitution must leave alone (it is emptied inside a binding's own type), and `bd`, the
//! binders `free_vars` removes (never emptied).

use crate::scheme::inst::{same_body, share};
use crate::scheme::quantify::{copy_binders, same_binders};
use crate::subst::store::Store;
use crate::types::ty::{Row, Ty};
use std::collections::BTreeSet;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use crate::subst::model::{args_of, ranks, rw_of, typ_of, Rw, Typ};
#[cfg(verus_keep_ghost)]
use crate::plain::{bound, lemma_args_of, rbound};

/// `v` as a leaf: itself, unless a binder in scope binds it.
pub open spec fn leaf(v: u32, bd: Set<u32>) -> Set<u32> {
    if bd.contains(v) {
        Set::empty()
    } else {
        set![v]
    }
}

/// What the presence variable of an entry of uncertain presence resolves to.
pub enum End {
    /// The constant that makes the entry present.
    Present,
    /// The constant that makes it absent.
    Absent,
    /// A variable nothing binds (or that a binder shields).
    Var(u32),
    /// Any other type, which a presence variable is never bound to.
    Other,
    /// More than the fuel allows.
    Short,
}

/// Where the variable `v` ends, following bindings `k` levels deep; `shit` says a binder shields
/// it from the substitution.
pub open spec fn head_v(s: &Store, v: u32, shit: bool, k: nat) -> End
    decreases k, 0nat,
{
    if shit {
        End::Var(v)
    } else {
        match bound(s, v) {
            None => End::Var(v),
            Some(u) => if k == 0 {
                End::Short
            } else {
                head_t(s, u, (k - 1) as nat)
            },
        }
    }
}

/// Where the type `u`, a binding's type, ends.
pub open spec fn head_t(s: &Store, u: Typ, k: nat) -> End
    decreases k, 1nat,
{
    match u {
        Typ::Var(x) => head_v(s, x, false, k),
        Typ::Unit => End::Present,
        Typ::Bool => End::Absent,
        _ => End::Other,
    }
}

/// The variables `t` ends in when bindings are followed, `k` levels deep: an unbound variable
/// ends in itself, a bound one in what its binding ends in. A part that needs more than `k`
/// levels, or that this module does not read, contributes nothing (and `short` is then true).
pub open spec fn fvr(s: &Store, t: Typ, sh: Set<u32>, bd: Set<u32>, k: nat) -> Set<u32>
    decreases k, t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => if sh.contains(v) {
            leaf(v, bd)
        } else {
            match bound(s, v) {
                Some(u) => if k == 0 {
                    Set::empty()
                } else {
                    fvr(s, u, Set::empty(), bd, (k - 1) as nat)
                },
                None => leaf(v, bd),
            }
        },
        Typ::Func(xs, r) => fvr_args(s, t, sh, bd, k, xs.len()).union(fvr(s, *r, sh, bd, k)),
        Typ::Record(r) => fvr_r(s, r, sh, bd, k),
        Typ::Variant(r) => fvr_r(s, r, sh, bd, k),
        Typ::Rec(b, body) => fvr(s, *body, sh.insert(b), bd.insert(b), k),
        _ => Set::empty(),
    }
}

pub open spec fn fvr_args(s: &Store, t: Typ, sh: Set<u32>, bd: Set<u32>, k: nat, n: nat) -> Set<u32>
    decreases k, t, 0nat, n,
{
    match t {
        Typ::Func(xs, _) => if n == 0 || n > xs.len() {
            Set::empty()
        } else {
            fvr_args(s, t, sh, bd, k, (n - 1) as nat).union(
                fvr(s, xs[(n - 1) as int], sh, bd, k),
            )
        },
        _ => Set::empty(),
    }
}

pub open spec fn fvr_r(s: &Store, r: Rw, sh: Set<u32>, bd: Set<u32>, k: nat) -> Set<u32>
    decreases k, r, 1nat, 0nat,
{
    match r {
        Rw::Empty => Set::empty(),
        Rw::Var(v) => match rbound(s, v) {
            Some(u) => if k == 0 {
                Set::empty()
            } else {
                fvr_r(s, u, Set::empty(), bd, (k - 1) as nat)
            },
            None => leaf(v, bd),
        },
        Rw::Ext(_, t, m, rest) => fvr(s, *t, sh, bd, k).union(fvr(s, *m, sh, bd, k)).union(
            fvr_r(s, *rest, sh, bd, k),
        ),
        Rw::Maybe(_, p, t, m, rest) => match *p {
            Typ::Var(pv) => match head_v(s, pv, sh.contains(pv), k) {
                End::Present => fvr(s, *t, sh, bd, k).union(fvr(s, *m, sh, bd, k)).union(
                    fvr_r(s, *rest, sh, bd, k),
                ),
                End::Absent => fvr_r(s, *rest, sh, bd, k),
                End::Var(w) => leaf(w, bd).union(fvr(s, *t, sh, bd, k)).union(
                    fvr(s, *m, sh, bd, k),
                ).union(fvr_r(s, *rest, sh, bd, k)),
                _ => Set::empty(),
            },
            _ => Set::empty(),
        },
    }
}

/// Whether some part of `t` needs more than `k` levels, or is not read.
pub open spec fn short(s: &Store, t: Typ, sh: Set<u32>, k: nat) -> bool
    decreases k, t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => if sh.contains(v) {
            false
        } else {
            match bound(s, v) {
                Some(u) => k == 0 || short(s, u, Set::empty(), (k - 1) as nat),
                None => false,
            }
        },
        Typ::Func(xs, r) => short_args(s, t, sh, k, xs.len()) || short(s, *r, sh, k),
        Typ::Record(r) => short_r(s, r, sh, k),
        Typ::Variant(r) => short_r(s, r, sh, k),
        Typ::Rec(b, body) => short(s, *body, sh.insert(b), k),
        _ => false,
    }
}

pub open spec fn short_args(s: &Store, t: Typ, sh: Set<u32>, k: nat, n: nat) -> bool
    decreases k, t, 0nat, n,
{
    match t {
        Typ::Func(xs, _) => if n == 0 || n > xs.len() {
            false
        } else {
            short_args(s, t, sh, k, (n - 1) as nat) || short(s, xs[(n - 1) as int], sh, k)
        },
        _ => false,
    }
}

pub open spec fn short_r(s: &Store, r: Rw, sh: Set<u32>, k: nat) -> bool
    decreases k, r, 1nat, 0nat,
{
    match r {
        Rw::Empty => false,
        Rw::Var(v) => match rbound(s, v) {
            Some(u) => k == 0 || short_r(s, u, Set::empty(), (k - 1) as nat),
            None => false,
        },
        Rw::Ext(_, t, m, rest) => short(s, *t, sh, k) || short(s, *m, sh, k) || short_r(
            s,
            *rest,
            sh,
            k,
        ),
        Rw::Maybe(_, p, t, m, rest) => match *p {
            Typ::Var(pv) => match head_v(s, pv, sh.contains(pv), k) {
                End::Present => short(s, *t, sh, k) || short(s, *m, sh, k) || short_r(
                    s,
                    *rest,
                    sh,
                    k,
                ),
                End::Absent => short_r(s, *rest, sh, k),
                End::Var(_) => short(s, *t, sh, k) || short(s, *m, sh, k) || short_r(
                    s,
                    *rest,
                    sh,
                    k,
                ),
                _ => true,
            },
            _ => true,
        },
    }
}

/// What a shared type reads as.
pub open spec fn tof(t: &Ty) -> Typ {
    typ_of(*t)
}

/// What a shared row reads as.
pub open spec fn rwo(r: &Row) -> Rw {
    rw_of(*r)
}

/// The binders of the stack from `from` on.
pub open spec fn inner(stack: Seq<u32>, from: int) -> Set<u32> {
    stack.skip(from).to_set()
}

/// Counts a node of the depth walk in the debug stats.
#[verifier::external_body]
fn visit() {
    crate::stats::walked_one();
}

/// Adds `v` to the set.
#[verifier::external_body]
fn add(out: &mut BTreeSet<u32>, v: u32)
    ensures
        final(out)@ == old(out)@.insert(v),
{
    out.insert(v);
}

proof fn lemma_to_set_push(s: Seq<u32>, b: u32)
    ensures
        s.push(b).to_set() =~= s.to_set().insert(b),
{
    assert forall|x: u32| s.push(b).to_set().contains(x) <==> s.to_set().insert(b).contains(x) by {
        if x == b {
            assert(s.push(b)[s.len() as int] == b);
        } else {
            if s.push(b).contains(x) {
                let t = s.push(b);
                let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
                assert(s[i] == x);
            }
            if s.contains(x) {
                let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
                assert(s.push(b)[i] == x);
            }
        }
    }
}

proof fn lemma_inner_push(s: Seq<u32>, from: int, b: u32)
    requires
        0 <= from <= s.len(),
    ensures
        inner(s.push(b), from) =~= inner(s, from).insert(b),
{
    assert(s.push(b).skip(from) =~= s.skip(from).push(b));
    lemma_to_set_push(s.skip(from), b);
}

/// Whether `v` is on the stack, and whether from `from` on.
fn on_stack(stack: &[u32], from: usize, v: u32) -> (r: bool)
    requires
        from <= stack@.len(),
    ensures
        r == inner(stack@, from as int).contains(v),
{
    let mut i: usize = from;
    while i < stack.len()
        invariant
            from <= i <= stack@.len(),
            forall|j: int| from <= j < i ==> stack@[j] != v,
        decreases stack.len() - i,
    {
        if stack[i] == v {
            proof {
                assert(stack@.skip(from as int)[(i - from) as int] == v);
            }
            return true;
        }
        i += 1;
    }
    proof {
        assert(!stack@.skip(from as int).contains(v)) by {
            if stack@.skip(from as int).contains(v) {
                let j = choose|j: int| 0 <= j < stack@.skip(from as int).len() && stack@.skip(
                    from as int,
                )[j] == v;
                assert(stack@[from as int + j] == v);
            }
        }
    }
    false
}

proof fn lemma_short_args_step(s: &Store, t: Typ, sh: Set<u32>, k: nat, n: nat)
    requires
        t is Func,
        0 < n <= t->Func_0.len(),
    ensures
        short_args(s, t, sh, k, n) == (short_args(s, t, sh, k, (n - 1) as nat) || short(
            s,
            t->Func_0[(n - 1) as int],
            sh,
            k,
        )),
{
}

proof fn lemma_short_args_mono(s: &Store, t: Typ, sh: Set<u32>, k: nat, i: nat, n: nat)
    requires
        t is Func,
        i <= n <= t->Func_0.len(),
        short_args(s, t, sh, k, i),
    ensures
        short_args(s, t, sh, k, n),
    decreases n - i,
{
    if i < n {
        lemma_short_args_step(s, t, sh, k, (i + 1) as nat);
        lemma_short_args_mono(s, t, sh, k, (i + 1) as nat, n);
    }
}

/// Where the variable `v` ends: see `head_v`.
fn end_of(store: &Store, v: u32, shit: bool, k: u32) -> (r: End)
    requires
        store.wf(),
        store.now(),
    ensures
        r == head_v(store, v, shit, k as nat),
    decreases k, 0nat,
{
    proof {
        reveal_with_fuel(head_v, 2);
    }
    if shit {
        End::Var(v)
    } else {
        match store.bound_ty(&v) {
            None => End::Var(v),
            Some(rc) => if k == 0 {
                End::Short
            } else {
                end_of_ty(store, rc, k - 1)
            },
        }
    }
}

/// Where the type `u`, a binding's type, ends: see `head_t`.
fn end_of_ty(store: &Store, u: &Ty, k: u32) -> (r: End)
    requires
        store.wf(),
        store.now(),
    ensures
        r == head_t(store, typ_of(*u), k as nat),
    decreases k, 1nat,
{
    proof {
        reveal_with_fuel(head_t, 2);
    }
    match u {
        Ty::Var(x) => end_of(store, *x, false, k),
        Ty::Unit => End::Present,
        Ty::Bool => End::Absent,
        _ => End::Other,
    }
}

/// Two stores bind every variable alike.
pub open spec fn same_bindings(a: &Store, b: &Store) -> bool {
    forall|v: u32| #[trigger] bound(a, v) == bound(b, v) && rbound(a, v) == rbound(b, v)
}

proof fn lemma_head_congr(a: &Store, b: &Store, v: u32, shit: bool, k: nat)
    requires
        same_bindings(a, b),
    ensures
        head_v(a, v, shit, k) == head_v(b, v, shit, k),
    decreases k, 0nat,
{
    reveal_with_fuel(head_v, 2);
    if !shit {
        if let Some(u) = bound(a, v) {
            if k > 0 {
                lemma_head_t_congr(a, b, u, (k - 1) as nat);
            }
        }
    }
}

proof fn lemma_head_t_congr(a: &Store, b: &Store, u: Typ, k: nat)
    requires
        same_bindings(a, b),
    ensures
        head_t(a, u, k) == head_t(b, u, k),
    decreases k, 1nat,
{
    reveal_with_fuel(head_t, 2);
    if let Typ::Var(x) = u {
        lemma_head_congr(a, b, x, false, k);
    }
}

/// What `t` ends in depends only on how the store binds.
pub proof fn lemma_fvr_congr(a: &Store, b: &Store, t: Typ, sh: Set<u32>, bd: Set<u32>, k: nat)
    requires
        same_bindings(a, b),
    ensures
        fvr(a, t, sh, bd, k) == fvr(b, t, sh, bd, k),
        short(a, t, sh, k) == short(b, t, sh, k),
    decreases k, t, 1nat, 0nat,
{
    reveal_with_fuel(fvr, 2);
    reveal_with_fuel(short, 2);
    match t {
        Typ::Var(v) => {
            if !sh.contains(v) {
                if let Some(u) = bound(a, v) {
                    if k > 0 {
                        lemma_fvr_congr(a, b, u, Set::empty(), bd, (k - 1) as nat);
                    }
                }
            }
        },
        Typ::Func(xs, r) => {
            lemma_fvr_args_congr(a, b, t, sh, bd, k, xs.len());
            lemma_fvr_congr(a, b, *r, sh, bd, k);
        },
        Typ::Record(r) => lemma_fvr_r_congr(a, b, r, sh, bd, k),
        Typ::Variant(r) => lemma_fvr_r_congr(a, b, r, sh, bd, k),
        Typ::Rec(c, body) => lemma_fvr_congr(a, b, *body, sh.insert(c), bd.insert(c), k),
        _ => {},
    }
}

proof fn lemma_fvr_args_congr(
    a: &Store,
    b: &Store,
    t: Typ,
    sh: Set<u32>,
    bd: Set<u32>,
    k: nat,
    n: nat,
)
    requires
        same_bindings(a, b),
    ensures
        fvr_args(a, t, sh, bd, k, n) == fvr_args(b, t, sh, bd, k, n),
        short_args(a, t, sh, k, n) == short_args(b, t, sh, k, n),
    decreases k, t, 0nat, n,
{
    reveal_with_fuel(fvr_args, 2);
    reveal_with_fuel(short_args, 2);
    if let Typ::Func(xs, _) = t {
        if n > 0 && n <= xs.len() {
            lemma_fvr_args_congr(a, b, t, sh, bd, k, (n - 1) as nat);
            lemma_fvr_congr(a, b, xs[(n - 1) as int], sh, bd, k);
        }
    }
}

proof fn lemma_fvr_r_congr(a: &Store, b: &Store, r: Rw, sh: Set<u32>, bd: Set<u32>, k: nat)
    requires
        same_bindings(a, b),
    ensures
        fvr_r(a, r, sh, bd, k) == fvr_r(b, r, sh, bd, k),
        short_r(a, r, sh, k) == short_r(b, r, sh, k),
    decreases k, r, 1nat, 0nat,
{
    reveal_with_fuel(fvr_r, 2);
    reveal_with_fuel(short_r, 2);
    match r {
        Rw::Empty => {},
        Rw::Var(v) => {
            assert(bound(a, v) == bound(b, v));
            if let Some(u) = rbound(a, v) {
                if k > 0 {
                    lemma_fvr_r_congr(a, b, u, Set::empty(), bd, (k - 1) as nat);
                }
            }
        },
        Rw::Ext(_, t, m, rest) => {
            lemma_fvr_congr(a, b, *t, sh, bd, k);
            lemma_fvr_congr(a, b, *m, sh, bd, k);
            lemma_fvr_r_congr(a, b, *rest, sh, bd, k);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            if let Typ::Var(pv) = *p {
                lemma_head_congr(a, b, pv, sh.contains(pv), k);
            }
            lemma_fvr_congr(a, b, *t, sh, bd, k);
            lemma_fvr_congr(a, b, *m, sh, bd, k);
            lemma_fvr_r_congr(a, b, *rest, sh, bd, k);
        },
    }
}

proof fn lemma_head_succ(s: &Store, v: u32, shit: bool, k: nat)
    requires
        !(head_v(s, v, shit, k) is Short),
    ensures
        head_v(s, v, shit, k + 1) == head_v(s, v, shit, k),
    decreases k, 0nat,
{
    reveal_with_fuel(head_v, 2);
    if !shit {
        if let Some(u) = bound(s, v) {
            lemma_head_t_succ(s, u, (k - 1) as nat);
        }
    }
}

proof fn lemma_head_t_succ(s: &Store, u: Typ, k: nat)
    requires
        !(head_t(s, u, k) is Short),
    ensures
        head_t(s, u, k + 1) == head_t(s, u, k),
    decreases k, 1nat,
{
    reveal_with_fuel(head_t, 2);
    if let Typ::Var(x) = u {
        lemma_head_succ(s, x, false, k);
    }
}

/// A type that is not cut short at `k` levels reads the same at one more.
proof fn lemma_fvr_succ(s: &Store, t: Typ, sh: Set<u32>, bd: Set<u32>, k: nat)
    requires
        !short(s, t, sh, k),
    ensures
        !short(s, t, sh, k + 1),
        fvr(s, t, sh, bd, k + 1) == fvr(s, t, sh, bd, k),
    decreases k, t, 1nat, 0nat,
{
    reveal_with_fuel(fvr, 2);
    reveal_with_fuel(short, 2);
    match t {
        Typ::Var(v) => {
            if !sh.contains(v) {
                if let Some(u) = bound(s, v) {
                    lemma_fvr_succ(s, u, Set::empty(), bd, (k - 1) as nat);
                }
            }
        },
        Typ::Func(xs, r) => {
            lemma_fvr_args_succ(s, t, sh, bd, k, xs.len());
            lemma_fvr_succ(s, *r, sh, bd, k);
        },
        Typ::Record(r) => lemma_fvr_r_succ(s, r, sh, bd, k),
        Typ::Variant(r) => lemma_fvr_r_succ(s, r, sh, bd, k),
        Typ::Rec(c, body) => lemma_fvr_succ(s, *body, sh.insert(c), bd.insert(c), k),
        _ => {},
    }
}

proof fn lemma_fvr_args_succ(s: &Store, t: Typ, sh: Set<u32>, bd: Set<u32>, k: nat, n: nat)
    requires
        !short_args(s, t, sh, k, n),
    ensures
        !short_args(s, t, sh, k + 1, n),
        fvr_args(s, t, sh, bd, k + 1, n) == fvr_args(s, t, sh, bd, k, n),
    decreases k, t, 0nat, n,
{
    reveal_with_fuel(fvr_args, 2);
    reveal_with_fuel(short_args, 2);
    if let Typ::Func(xs, _) = t {
        if n > 0 && n <= xs.len() {
            lemma_fvr_args_succ(s, t, sh, bd, k, (n - 1) as nat);
            lemma_fvr_succ(s, xs[(n - 1) as int], sh, bd, k);
        }
    }
}

proof fn lemma_fvr_r_succ(s: &Store, r: Rw, sh: Set<u32>, bd: Set<u32>, k: nat)
    requires
        !short_r(s, r, sh, k),
    ensures
        !short_r(s, r, sh, k + 1),
        fvr_r(s, r, sh, bd, k + 1) == fvr_r(s, r, sh, bd, k),
    decreases k, r, 1nat, 0nat,
{
    reveal_with_fuel(fvr_r, 2);
    reveal_with_fuel(short_r, 2);
    match r {
        Rw::Empty => {},
        Rw::Var(v) => {
            if let Some(u) = rbound(s, v) {
                lemma_fvr_r_succ(s, u, Set::empty(), bd, (k - 1) as nat);
            }
        },
        Rw::Ext(_, t, m, rest) => {
            lemma_fvr_succ(s, *t, sh, bd, k);
            lemma_fvr_succ(s, *m, sh, bd, k);
            lemma_fvr_r_succ(s, *rest, sh, bd, k);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            if let Typ::Var(pv) = *p {
                lemma_head_succ(s, pv, sh.contains(pv), k);
                match head_v(s, pv, sh.contains(pv), k) {
                    End::Absent => {
                        lemma_fvr_r_succ(s, *rest, sh, bd, k);
                    },
                    _ => {
                        lemma_fvr_succ(s, *t, sh, bd, k);
                        lemma_fvr_succ(s, *m, sh, bd, k);
                        lemma_fvr_r_succ(s, *rest, sh, bd, k);
                    },
                }
            }
        },
    }
}

/// A type that is not cut short at `k` levels reads the same at any depth beyond.
pub proof fn lemma_fvr_stable(s: &Store, t: Typ, k: nat, j: nat)
    requires
        !short(s, t, Set::empty(), k),
        k <= j,
    ensures
        !short(s, t, Set::empty(), j),
        fvr(s, t, Set::empty(), Set::empty(), j) == fvr(s, t, Set::empty(), Set::empty(), k),
    decreases j - k,
{
    if k < j {
        lemma_fvr_succ(s, t, Set::empty(), Set::empty(), k);
        lemma_fvr_stable(s, t, k + 1, j);
    }
}

/// The binder variables `t` looks up as free while `fvr` follows it: unbound variables that a
/// binder in scope removes, which a substitution that bound one would change. Empty while no
/// type mentions a binder outside the recursive type that introduces it.
pub open spec fn bnd(s: &Store, t: Typ, sh: Set<u32>, bd: Set<u32>, k: nat) -> Set<u32>
    decreases k, t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => if sh.contains(v) {
            Set::empty()
        } else {
            match bound(s, v) {
                Some(u) => if k == 0 {
                    Set::empty()
                } else {
                    bnd(s, u, Set::empty(), bd, (k - 1) as nat)
                },
                None => if bd.contains(v) {
                    set![v]
                } else {
                    Set::empty()
                },
            }
        },
        Typ::Func(xs, r) => bnd_args(s, t, sh, bd, k, xs.len()).union(bnd(s, *r, sh, bd, k)),
        Typ::Record(r) => bnd_r(s, r, sh, bd, k),
        Typ::Variant(r) => bnd_r(s, r, sh, bd, k),
        Typ::Rec(b, body) => bnd(s, *body, sh.insert(b), bd.insert(b), k),
        _ => Set::empty(),
    }
}

pub open spec fn bnd_args(s: &Store, t: Typ, sh: Set<u32>, bd: Set<u32>, k: nat, n: nat) -> Set<u32>
    decreases k, t, 0nat, n,
{
    match t {
        Typ::Func(xs, _) => if n == 0 || n > xs.len() {
            Set::empty()
        } else {
            bnd_args(s, t, sh, bd, k, (n - 1) as nat).union(bnd(s, xs[(n - 1) as int], sh, bd, k))
        },
        _ => Set::empty(),
    }
}

pub open spec fn bnd_r(s: &Store, r: Rw, sh: Set<u32>, bd: Set<u32>, k: nat) -> Set<u32>
    decreases k, r, 1nat, 0nat,
{
    match r {
        Rw::Empty => Set::empty(),
        Rw::Var(v) => match rbound(s, v) {
            Some(u) => if k == 0 {
                Set::empty()
            } else {
                bnd_r(s, u, Set::empty(), bd, (k - 1) as nat)
            },
            None => if bd.contains(v) {
                set![v]
            } else {
                Set::empty()
            },
        },
        Rw::Ext(_, t, m, rest) => bnd(s, *t, sh, bd, k).union(bnd(s, *m, sh, bd, k)).union(
            bnd_r(s, *rest, sh, bd, k),
        ),
        Rw::Maybe(_, p, t, m, rest) => match *p {
            Typ::Var(pv) => match head_v(s, pv, sh.contains(pv), k) {
                End::Present => bnd(s, *t, sh, bd, k).union(bnd(s, *m, sh, bd, k)).union(
                    bnd_r(s, *rest, sh, bd, k),
                ),
                End::Absent => bnd_r(s, *rest, sh, bd, k),
                End::Var(w) => (if bd.contains(w) {
                    set![w]
                } else {
                    Set::empty()
                }).union(bnd(s, *t, sh, bd, k)).union(bnd(s, *m, sh, bd, k)).union(
                    bnd_r(s, *rest, sh, bd, k),
                ),
                _ => Set::empty(),
            },
            _ => Set::empty(),
        },
    }
}

/// `x` is bound in `b` and was not in `a`.
pub open spec fn nb(a: &Store, b: &Store, x: u32) -> bool {
    (bound(a, x) is None && bound(b, x) is Some) || (rbound(a, x) is None && rbound(b, x) is Some)
}

/// What `a` binds, `b` binds the same way.
pub open spec fn mono(a: &Store, b: &Store) -> bool {
    forall|v: u32|
        (bound(a, v) is Some ==> #[trigger] bound(b, v) == bound(a, v)) && (rbound(a, v) is Some
            ==> rbound(b, v) == rbound(a, v))
}

/// No variable bound since `a` is among `fv` or `bn`.
pub open spec fn unhit(a: &Store, b: &Store, fv: Set<u32>, bn: Set<u32>) -> bool {
    forall|x: u32| nb(a, b, x) ==> !fv.contains(x) && !bn.contains(x)
}

proof fn lemma_head_stable(a: &Store, b: &Store, v: u32, shit: bool, k: nat)
    requires
        mono(a, b),
        !(head_v(a, v, shit, k) is Short),
        match head_v(a, v, shit, k) {
            End::Var(w) => !nb(a, b, w),
            _ => true,
        },
    ensures
        head_v(b, v, shit, k) == head_v(a, v, shit, k),
    decreases k, 0nat,
{
    reveal_with_fuel(head_v, 2);
    if !shit {
        if let Some(u) = bound(a, v) {
            assert(bound(b, v) == bound(a, v));
            lemma_head_t_stable(a, b, u, (k - 1) as nat);
        } else {
            assert(bound(b, v) is None || nb(a, b, v));
        }
    }
}

proof fn lemma_head_t_stable(a: &Store, b: &Store, u: Typ, k: nat)
    requires
        mono(a, b),
        !(head_t(a, u, k) is Short),
        match head_t(a, u, k) {
            End::Var(w) => !nb(a, b, w),
            _ => true,
        },
    ensures
        head_t(b, u, k) == head_t(a, u, k),
    decreases k, 1nat,
{
    reveal_with_fuel(head_t, 2);
    if let Typ::Var(x) = u {
        lemma_head_stable(a, b, x, false, k);
    }
}

/// What a type ends in does not change when nothing it ends in, and no binder it meets, is
/// bound afterwards.
pub proof fn lemma_stable(a: &Store, b: &Store, t: Typ, sh: Set<u32>, bd: Set<u32>, k: nat)
    requires
        mono(a, b),
        !short(a, t, sh, k),
        unhit(a, b, fvr(a, t, sh, bd, k), bnd(a, t, sh, bd, k)),
    ensures
        !short(b, t, sh, k),
        fvr(b, t, sh, bd, k) == fvr(a, t, sh, bd, k),
    decreases k, t, 1nat, 0nat,
{
    reveal_with_fuel(fvr, 2);
    reveal_with_fuel(short, 2);
    reveal_with_fuel(bnd, 2);
    match t {
        Typ::Var(v) => {
            if !sh.contains(v) {
                if let Some(u) = bound(a, v) {
                    assert(bound(b, v) == bound(a, v));
                    lemma_stable(a, b, u, Set::empty(), bd, (k - 1) as nat);
                } else {
                    assert(!nb(a, b, v)) by {
                        if nb(a, b, v) {
                            if bd.contains(v) {
                                assert(bnd(a, t, sh, bd, k).contains(v));
                            } else {
                                assert(fvr(a, t, sh, bd, k).contains(v));
                            }
                        }
                    }
                    assert(bound(b, v) is None);
                }
            }
        },
        Typ::Func(xs, r) => {
            lemma_stable_args(a, b, t, sh, bd, k, xs.len());
            lemma_stable(a, b, *r, sh, bd, k);
        },
        Typ::Record(r) => lemma_stable_r(a, b, r, sh, bd, k),
        Typ::Variant(r) => lemma_stable_r(a, b, r, sh, bd, k),
        Typ::Rec(c, body) => lemma_stable(a, b, *body, sh.insert(c), bd.insert(c), k),
        _ => {},
    }
}

proof fn lemma_stable_args(a: &Store, b: &Store, t: Typ, sh: Set<u32>, bd: Set<u32>, k: nat, n: nat)
    requires
        mono(a, b),
        !short_args(a, t, sh, k, n),
        unhit(a, b, fvr_args(a, t, sh, bd, k, n), bnd_args(a, t, sh, bd, k, n)),
    ensures
        !short_args(b, t, sh, k, n),
        fvr_args(b, t, sh, bd, k, n) == fvr_args(a, t, sh, bd, k, n),
    decreases k, t, 0nat, n,
{
    reveal_with_fuel(fvr_args, 2);
    reveal_with_fuel(short_args, 2);
    reveal_with_fuel(bnd_args, 2);
    if let Typ::Func(xs, _) = t {
        if n > 0 && n <= xs.len() {
            lemma_stable_args(a, b, t, sh, bd, k, (n - 1) as nat);
            lemma_stable(a, b, xs[(n - 1) as int], sh, bd, k);
        }
    }
}

proof fn lemma_stable_r(a: &Store, b: &Store, r: Rw, sh: Set<u32>, bd: Set<u32>, k: nat)
    requires
        mono(a, b),
        !short_r(a, r, sh, k),
        unhit(a, b, fvr_r(a, r, sh, bd, k), bnd_r(a, r, sh, bd, k)),
    ensures
        !short_r(b, r, sh, k),
        fvr_r(b, r, sh, bd, k) == fvr_r(a, r, sh, bd, k),
    decreases k, r, 1nat, 0nat,
{
    reveal_with_fuel(fvr_r, 2);
    reveal_with_fuel(short_r, 2);
    reveal_with_fuel(bnd_r, 2);
    match r {
        Rw::Empty => {},
        Rw::Var(v) => {
            assert(bound(b, v) == bound(a, v) || bound(a, v) is None);
            if let Some(u) = rbound(a, v) {
                assert(rbound(b, v) == rbound(a, v));
                lemma_stable_r(a, b, u, Set::empty(), bd, (k - 1) as nat);
            } else {
                assert(!nb(a, b, v)) by {
                    if nb(a, b, v) {
                        if bd.contains(v) {
                            assert(bnd_r(a, r, sh, bd, k).contains(v));
                        } else {
                            assert(fvr_r(a, r, sh, bd, k).contains(v));
                        }
                    }
                }
                assert(rbound(b, v) is None);
            }
        },
        Rw::Ext(_, t, m, rest) => {
            lemma_stable(a, b, *t, sh, bd, k);
            lemma_stable(a, b, *m, sh, bd, k);
            lemma_stable_r(a, b, *rest, sh, bd, k);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            if let Typ::Var(pv) = *p {
                match head_v(a, pv, sh.contains(pv), k) {
                    End::Absent => {
                        lemma_head_stable(a, b, pv, sh.contains(pv), k);
                        lemma_stable_r(a, b, *rest, sh, bd, k);
                    },
                    End::Present => {
                        lemma_head_stable(a, b, pv, sh.contains(pv), k);
                        lemma_stable(a, b, *t, sh, bd, k);
                        lemma_stable(a, b, *m, sh, bd, k);
                        lemma_stable_r(a, b, *rest, sh, bd, k);
                    },
                    End::Var(w) => {
                        assert(!nb(a, b, w)) by {
                            if nb(a, b, w) {
                                if bd.contains(w) {
                                    assert(bnd_r(a, r, sh, bd, k).contains(w));
                                } else {
                                    assert(fvr_r(a, r, sh, bd, k).contains(w));
                                }
                            }
                        }
                        lemma_head_stable(a, b, pv, sh.contains(pv), k);
                        lemma_stable(a, b, *t, sh, bd, k);
                        lemma_stable(a, b, *m, sh, bd, k);
                        lemma_stable_r(a, b, *rest, sh, bd, k);
                    },
                    _ => {},
                }
            }
        },
    }
}

/// `x` is bound since `a` to a constant a presence variable is decided to, and to nothing else:
/// `PRESENT` is `Unit` and `ABSENT` is `Bool`.
pub open spec fn decided(a: &Store, b: &Store, x: u32) -> bool {
    &&& rbound(b, x) == rbound(a, x)
    &&& bound(b, x) == Some(Typ::Unit) || bound(b, x) == Some(Typ::Bool)
}

/// `x` is bound since `a`, as `decided` says or to a variable of `q` that `a` left unbound.
pub open spec fn settled(a: &Store, b: &Store, x: u32, q: Set<u32>) -> bool {
    &&& rbound(b, x) == rbound(a, x)
    &&& match bound(b, x) {
        Some(Typ::Unit) | Some(Typ::Bool) => true,
        Some(Typ::Var(r)) => q.contains(r) && bound(a, r) is None,
        _ => false,
    }
}

/// Every variable of `q` bound since `a` is settled.
pub open spec fn settled_in(a: &Store, b: &Store, q: Set<u32>) -> bool {
    forall|x: u32| q.contains(x) && nb(a, b, x) ==> #[trigger] settled(a, b, x, q)
}

pub proof fn lemma_decided_settled(a: &Store, b: &Store, x: u32, q: Set<u32>)
    requires
        decided(a, b, x),
    ensures
        settled(a, b, x, q),
{
}

/// A variable `a` left unbound and `b` binds, settled, ends in a constant or a variable of `q`,
/// within any depth above its rank: the chain from it falls in rank at each step.
proof fn lemma_chain(
    a: &Store,
    b: &Store,
    x: u32,
    bd: Set<u32>,
    j: nat,
    q: Set<u32>,
    rho: spec_fn(u32) -> nat,
    nn: nat,
)
    requires
        mono(a, b),
        ranks(&b.subst, rho, nn),
        settled_in(a, b, q),
        bound(a, x) is None,
        bound(b, x) is Some,
        settled(a, b, x, q),
        j > rho(x),
    ensures
        !short(b, Typ::Var(x), Set::empty(), j),
        fvr(b, Typ::Var(x), Set::empty(), bd, j).subset_of(q),
        match head_v(b, x, false, j) {
            End::Present | End::Absent => true,
            End::Var(r) => q.contains(r),
            _ => false,
        },
    decreases j,
{
    reveal_with_fuel(fvr, 2);
    reveal_with_fuel(short, 2);
    reveal_with_fuel(head_v, 2);
    reveal_with_fuel(head_t, 2);
    if let Some(Typ::Var(r)) = bound(b, x) {
        b.lemma_rank_edge(rho, nn, x, r);
        if bound(b, r) is Some {
            assert(nb(a, b, r));
            lemma_chain(a, b, r, bd, (j - 1) as nat, q, rho, nn);
        }
    }
}

/// Deciding the variables bound since `a` makes a head end in a constant, or leaves it alone
/// or ends it in a variable of `q`.
proof fn lemma_head_shrink(
    a: &Store,
    b: &Store,
    v: u32,
    shit: bool,
    k: nat,
    q: Set<u32>,
    rho: spec_fn(u32) -> nat,
    nn: nat,
)
    requires
        mono(a, b),
        ranks(&b.subst, rho, nn),
        settled_in(a, b, q),
        !(head_v(a, v, shit, k) is Short),
        match head_v(a, v, shit, k) {
            End::Var(w) => nb(a, b, w) ==> settled(a, b, w, q),
            _ => true,
        },
    ensures
        match head_v(a, v, shit, k) {
            End::Present => head_v(b, v, shit, (k + nn + 1) as nat) == End::Present,
            End::Absent => head_v(b, v, shit, (k + nn + 1) as nat) == End::Absent,
            End::Var(w) => match head_v(b, v, shit, (k + nn + 1) as nat) {
                End::Present | End::Absent => true,
                End::Var(w2) => w2 == w || q.contains(w2),
                _ => false,
            },
            _ => true,
        },
    decreases k, 0nat,
{
    reveal_with_fuel(head_v, 2);
    if !shit {
        if let Some(u) = bound(a, v) {
            assert(bound(b, v) == bound(a, v));
            lemma_head_t_shrink(a, b, u, (k - 1) as nat, q, rho, nn);
        } else {
            if nb(a, b, v) {
                assert(bound(b, v) is Some);
                b.lemma_rank_bound(rho, nn, v);
                lemma_chain(a, b, v, Set::empty(), (k + nn + 1) as nat, q, rho, nn);
            }
        }
    }
}

proof fn lemma_head_t_shrink(
    a: &Store,
    b: &Store,
    u: Typ,
    k: nat,
    q: Set<u32>,
    rho: spec_fn(u32) -> nat,
    nn: nat,
)
    requires
        mono(a, b),
        ranks(&b.subst, rho, nn),
        settled_in(a, b, q),
        !(head_t(a, u, k) is Short),
        match head_t(a, u, k) {
            End::Var(w) => nb(a, b, w) ==> settled(a, b, w, q),
            _ => true,
        },
    ensures
        match head_t(a, u, k) {
            End::Present => head_t(b, u, (k + nn + 1) as nat) == End::Present,
            End::Absent => head_t(b, u, (k + nn + 1) as nat) == End::Absent,
            End::Var(w) => match head_t(b, u, (k + nn + 1) as nat) {
                End::Present | End::Absent => true,
                End::Var(w2) => w2 == w || q.contains(w2),
                _ => false,
            },
            _ => true,
        },
    decreases k, 1nat,
{
    reveal_with_fuel(head_t, 2);
    if let Typ::Var(x) = u {
        lemma_head_shrink(a, b, x, false, k, q, rho, nn);
    }
}

/// Settling variables only shrinks what a type ends in, up to `q`: with `nn + 1` more levels of
/// depth, the type is still not cut short, and it ends in some of what it ended in or in a
/// variable of `q`. `rho` ranks the bindings from variable to variable in `b`, by at most `nn`,
/// so a chain of them from a variable bound since `a` ends within that depth. Nothing a type's
/// binders look up as free is bound, and each variable it ends in that was bound since is
/// settled.
pub proof fn lemma_shrink(
    a: &Store,
    b: &Store,
    t: Typ,
    sh: Set<u32>,
    bd: Set<u32>,
    k: nat,
    q: Set<u32>,
    rho: spec_fn(u32) -> nat,
    nn: nat,
)
    requires
        mono(a, b),
        ranks(&b.subst, rho, nn),
        settled_in(a, b, q),
        !short(a, t, sh, k),
        forall|x: u32|
            nb(a, b, x) ==> !bnd(a, t, sh, bd, k).contains(x) && (fvr(a, t, sh, bd, k).contains(x)
                ==> settled(a, b, x, q)),
    ensures
        !short(b, t, sh, (k + nn + 1) as nat),
        fvr(b, t, sh, bd, (k + nn + 1) as nat).subset_of(fvr(a, t, sh, bd, k).union(q)),
    decreases k, t, 1nat, 0nat,
{
    reveal_with_fuel(fvr, 2);
    reveal_with_fuel(short, 2);
    reveal_with_fuel(bnd, 2);
    match t {
        Typ::Var(v) => {
            if !sh.contains(v) {
                if let Some(u) = bound(a, v) {
                    assert(bound(b, v) == bound(a, v));
                    lemma_shrink(a, b, u, Set::empty(), bd, (k - 1) as nat, q, rho, nn);
                } else if nb(a, b, v) {
                    assert(!bd.contains(v)) by {
                        if bd.contains(v) {
                            assert(bnd(a, t, sh, bd, k).contains(v));
                        }
                    }
                    assert(fvr(a, t, sh, bd, k).contains(v));
                    assert(bound(b, v) is Some);
                    b.lemma_rank_bound(rho, nn, v);
                    lemma_chain(a, b, v, bd, (k + nn + 1) as nat, q, rho, nn);
                }
            }
        },
        Typ::Func(xs, r) => {
            lemma_shrink_args(a, b, t, sh, bd, k, xs.len(), q, rho, nn);
            lemma_shrink(a, b, *r, sh, bd, k, q, rho, nn);
        },
        Typ::Record(r) => lemma_shrink_r(a, b, r, sh, bd, k, q, rho, nn),
        Typ::Variant(r) => lemma_shrink_r(a, b, r, sh, bd, k, q, rho, nn),
        Typ::Rec(c, body) => lemma_shrink(a, b, *body, sh.insert(c), bd.insert(c), k, q, rho, nn),
        _ => {},
    }
}

proof fn lemma_shrink_args(
    a: &Store,
    b: &Store,
    t: Typ,
    sh: Set<u32>,
    bd: Set<u32>,
    k: nat,
    n: nat,
    q: Set<u32>,
    rho: spec_fn(u32) -> nat,
    nn: nat,
)
    requires
        mono(a, b),
        ranks(&b.subst, rho, nn),
        settled_in(a, b, q),
        !short_args(a, t, sh, k, n),
        forall|x: u32|
            nb(a, b, x) ==> !bnd_args(a, t, sh, bd, k, n).contains(x) && (fvr_args(
                a,
                t,
                sh,
                bd,
                k,
                n,
            ).contains(x) ==> settled(a, b, x, q)),
    ensures
        !short_args(b, t, sh, (k + nn + 1) as nat, n),
        fvr_args(b, t, sh, bd, (k + nn + 1) as nat, n).subset_of(
            fvr_args(a, t, sh, bd, k, n).union(q),
        ),
    decreases k, t, 0nat, n,
{
    reveal_with_fuel(fvr_args, 2);
    reveal_with_fuel(short_args, 2);
    reveal_with_fuel(bnd_args, 2);
    if let Typ::Func(xs, _) = t {
        if n > 0 && n <= xs.len() {
            lemma_shrink_args(a, b, t, sh, bd, k, (n - 1) as nat, q, rho, nn);
            lemma_shrink(a, b, xs[(n - 1) as int], sh, bd, k, q, rho, nn);
        }
    }
}

proof fn lemma_shrink_r(
    a: &Store,
    b: &Store,
    r: Rw,
    sh: Set<u32>,
    bd: Set<u32>,
    k: nat,
    q: Set<u32>,
    rho: spec_fn(u32) -> nat,
    nn: nat,
)
    requires
        mono(a, b),
        ranks(&b.subst, rho, nn),
        settled_in(a, b, q),
        !short_r(a, r, sh, k),
        forall|x: u32|
            nb(a, b, x) ==> !bnd_r(a, r, sh, bd, k).contains(x) && (fvr_r(
                a,
                r,
                sh,
                bd,
                k,
            ).contains(x) ==> settled(a, b, x, q)),
    ensures
        !short_r(b, r, sh, (k + nn + 1) as nat),
        fvr_r(b, r, sh, bd, (k + nn + 1) as nat).subset_of(fvr_r(a, r, sh, bd, k).union(q)),
    decreases k, r, 1nat, 0nat,
{
    reveal_with_fuel(fvr_r, 2);
    reveal_with_fuel(short_r, 2);
    reveal_with_fuel(bnd_r, 2);
    match r {
        Rw::Empty => {},
        Rw::Var(v) => {
            assert(bound(b, v) == bound(a, v) || bound(a, v) is None);
            if let Some(u) = rbound(a, v) {
                assert(rbound(b, v) == rbound(a, v));
                lemma_shrink_r(a, b, u, Set::empty(), bd, (k - 1) as nat, q, rho, nn);
            } else if nb(a, b, v) {
                assert(!bd.contains(v)) by {
                    if bd.contains(v) {
                        assert(bnd_r(a, r, sh, bd, k).contains(v));
                    }
                }
                assert(fvr_r(a, r, sh, bd, k).contains(v));
                assert(rbound(b, v) is None);
            }
        },
        Rw::Ext(_, t, m, rest) => {
            lemma_shrink(a, b, *t, sh, bd, k, q, rho, nn);
            lemma_shrink(a, b, *m, sh, bd, k, q, rho, nn);
            lemma_shrink_r(a, b, *rest, sh, bd, k, q, rho, nn);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            if let Typ::Var(pv) = *p {
                match head_v(a, pv, sh.contains(pv), k) {
                    End::Absent => {
                        lemma_head_shrink(a, b, pv, sh.contains(pv), k, q, rho, nn);
                        lemma_shrink_r(a, b, *rest, sh, bd, k, q, rho, nn);
                    },
                    End::Present => {
                        lemma_head_shrink(a, b, pv, sh.contains(pv), k, q, rho, nn);
                        lemma_shrink(a, b, *t, sh, bd, k, q, rho, nn);
                        lemma_shrink(a, b, *m, sh, bd, k, q, rho, nn);
                        lemma_shrink_r(a, b, *rest, sh, bd, k, q, rho, nn);
                    },
                    End::Var(w) => {
                        assert(nb(a, b, w) ==> settled(a, b, w, q)) by {
                            if nb(a, b, w) {
                                if bd.contains(w) {
                                    assert(bnd_r(a, r, sh, bd, k).contains(w));
                                } else {
                                    assert(fvr_r(a, r, sh, bd, k).contains(w));
                                }
                            }
                        }
                        lemma_head_shrink(a, b, pv, sh.contains(pv), k, q, rho, nn);
                        lemma_shrink(a, b, *t, sh, bd, k, q, rho, nn);
                        lemma_shrink(a, b, *m, sh, bd, k, q, rho, nn);
                        lemma_shrink_r(a, b, *rest, sh, bd, k, q, rho, nn);
                    },
                    _ => {},
                }
            }
        },
    }
}

proof fn lemma_inner_zero(s: Seq<u32>)
    ensures
        inner(s, 0) =~= s.to_set(),
{
    assert(s.skip(0) =~= s);
}

proof fn lemma_inner_end(s: Seq<u32>)
    ensures
        inner(s, s.len() as int) =~= Set::<u32>::empty(),
{
    assert(s.skip(s.len() as int) =~= Seq::<u32>::empty());
}

proof fn lemma_inner_subset(s: Seq<u32>, from: int, v: u32)
    requires
        0 <= from <= s.len(),
        inner(s, from).contains(v),
    ensures
        s.to_set().contains(v),
{
    let t = s.skip(from);
    let j = choose|j: int| 0 <= j < t.len() && t[j] == v;
    assert(s[from + j] == v);
}

/// The variables `t` ends in, added to `out`, when bindings are followed `k` levels deep, with
/// the binders in scope on `stack` (those from `from` on shield their variable from the
/// substitution). Reports whether it could: not when a part needs more levels, or is an entry of
/// uncertain presence.
pub fn free_through(
    store: &Store,
    t: &Ty,
    k: u32,
    stack: &mut Vec<u32>,
    from: usize,
    out: &mut BTreeSet<u32>,
) -> (ok: bool)
    requires
        store.wf(),
        store.now(),
        from <= old(stack)@.len(),
    ensures
        final(stack)@ == old(stack)@,
        ok == !short(store, typ_of(*t), inner(old(stack)@, from as int), k as nat),
        ok ==> final(out)@ == old(out)@.union(
            fvr(
                store,
                typ_of(*t),
                inner(old(stack)@, from as int),
                old(stack)@.to_set(),
                k as nat,
            ),
        ),
{
    let mut done: Vec<Walked> = Vec::new();
    free_in(store, t, k, stack, from, out, &mut done)
}

/// A recursive body whose variables are in the set, and how it was read.
struct Walked {
    body: Arc<Ty>,
    stack: Vec<u32>,
    from: usize,
    k: u32,
}

/// Whether the body of `w` was read through, and `out` holds what it ends in.
spec fn walked(store: &Store, w: Walked, out: Set<u32>) -> bool {
    let sh = inner(w.stack@, w.from as int);
    &&& !short(store, typ_of(*w.body), sh, w.k as nat)
    &&& fvr(store, typ_of(*w.body), sh, w.stack@.to_set(), w.k as nat).subset_of(out)
}

spec fn walked_all(store: &Store, done: Seq<Walked>, out: Set<u32>) -> bool {
    forall|i: int| 0 <= i < done.len() ==> walked(store, #[trigger] done[i], out)
}

/// Whether `body`, read like this, is in `done`.
fn is_walked(
    Ghost(store): Ghost<&Store>,
    done: &[Walked],
    body: &Arc<Ty>,
    k: u32,
    stack: &[u32],
    from: usize,
    Ghost(out): Ghost<Set<u32>>,
) -> (r: bool)
    requires
        walked_all(store, done@, out),
    ensures
        r ==> {
            let sh = inner(stack@, from as int);
            &&& !short(store, typ_of(**body), sh, k as nat)
            &&& fvr(store, typ_of(**body), sh, stack@.to_set(), k as nat).subset_of(out)
        },
{
    let mut i: usize = 0;
    while i < done.len()
        invariant
            i <= done@.len(),
            walked_all(store, done@, out),
        decreases done.len() - i,
    {
        let w = &done[i];
        if same_body(&w.body, body) && w.k == k && w.from == from && same_binders(&w.stack, stack) {
            assert(walked(store, done@[i as int], out));
            return true;
        }
        i += 1;
    }
    false
}

/// [`free_through`], reading a recursive body once however often it is mentioned.
fn free_in(
    store: &Store,
    t: &Ty,
    k: u32,
    stack: &mut Vec<u32>,
    from: usize,
    out: &mut BTreeSet<u32>,
    done: &mut Vec<Walked>,
) -> (ok: bool)
    requires
        store.wf(),
        store.now(),
        from <= old(stack)@.len(),
        walked_all(store, old(done)@, old(out)@),
    ensures
        ok ==> walked_all(store, final(done)@, final(out)@),
        final(stack)@ == old(stack)@,
        ok == !short(store, typ_of(*t), inner(old(stack)@, from as int), k as nat),
        ok ==> final(out)@ == old(out)@.union(
            fvr(
                store,
                typ_of(*t),
                inner(old(stack)@, from as int),
                old(stack)@.to_set(),
                k as nat,
            ),
        ),
    decreases k, *t,
{
    visit();
    match t {
        Ty::Var(v) => {
            proof {
                reveal_with_fuel(fvr, 2);
                reveal_with_fuel(short, 2);
            }
            if on_stack(stack, from, *v) {
                proof {
                    lemma_inner_subset(stack@, from as int, *v);
                    assert(out@ =~= old(out)@.union(Set::empty()));
                }
                true
            } else {
                match store.bound_ty(v) {
                    None => {
                        if !on_stack(stack, 0, *v) {
                            add(out, *v);
                        }
                        proof {
                            lemma_inner_zero(stack@);
                            assert(out@ =~= old(out)@.union(leaf(*v, stack@.to_set())));
                        }
                        true
                    },
                    Some(rc) => {
                        if k == 0 {
                            false
                        } else {
                            let end = stack.len();
                            proof {
                                lemma_inner_end(stack@);
                            }
                            free_in(store, rc, k - 1, stack, end, out, done)
                        }
                    },
                }
            }
        },
        Ty::Func(args, ret) => {
            let ghost tt = typ_of(*t);
            let ghost out0 = out@;
            let ghost sh = inner(stack@, from as int);
            let ghost bd = stack@.to_set();
            proof {
                lemma_args_of(*t, args@.len());
                assert(tt == Typ::Func(args_of(*t, args@.len()), Box::new(tof(&**ret))));
            }
            let mut i: usize = 0;
            assert forall|j: int| 0 <= j < args@.len() implies decreases_to!(*t => args@[j]) by {}
            while i < args.len()
                invariant
                    i <= args.len(),
                    store.wf(),
                    store.now(),
                    from <= stack@.len(),
                    stack@ == old(stack)@,
                    sh == inner(stack@, from as int),
                    bd == stack@.to_set(),
                    out0 == old(out)@,
                    tt == typ_of(*t),
                    t is Func,
                    args == t->Func_0,
                    args_of(*t, args@.len()).len() == args@.len(),
                    tt == Typ::Func(args_of(*t, args@.len()), Box::new(tof(&**ret))),
                    forall|j: int|
                        0 <= j < args@.len() ==> #[trigger] args_of(*t, args@.len())[j] == typ_of(
                            args@[j],
                        ),
                    forall|j: int| 0 <= j < args@.len() ==> decreases_to!(*t => args@[j]),
                    !short_args(store, tt, sh, k as nat, i as nat),
                    out@ == out0.union(fvr_args(store, tt, sh, bd, k as nat, i as nat)),
                    walked_all(store, done@, out@),
                decreases args.len() - i,
            {
                proof {
                    assert(tt->Func_0 == args_of(*t, args@.len()));
                    assert(i + 1 <= tt->Func_0.len());
                    reveal_with_fuel(fvr_args, 2);
                    reveal_with_fuel(short_args, 2);
                }
                let r = free_in(store, &args[i], k, stack, from, out, done);
                if !r {
                    proof {
                        reveal_with_fuel(short, 2);
                        lemma_short_args_step(store, tt, sh, k as nat, (i + 1) as nat);
                        lemma_short_args_mono(store, tt, sh, k as nat, (i + 1) as nat, args@.len());
                    }
                    return false;
                }
                proof {
                    assert(fvr_args(store, tt, sh, bd, k as nat, (i + 1) as nat) == fvr_args(
                        store,
                        tt,
                        sh,
                        bd,
                        k as nat,
                        i as nat,
                    ).union(fvr(store, typ_of(args@[i as int]), sh, bd, k as nat)));
                    assert(out@ =~= out0.union(
                        fvr_args(store, tt, sh, bd, k as nat, (i + 1) as nat),
                    ));
                }
                i += 1;
            }
            let r = free_in(store, ret, k, stack, from, out, done);
            proof {
                reveal_with_fuel(fvr, 2);
                reveal_with_fuel(short, 2);
                assert(fvr(store, tt, sh, bd, k as nat) == fvr_args(
                    store,
                    tt,
                    sh,
                    bd,
                    k as nat,
                    args@.len(),
                ).union(fvr(store, tof(&**ret), sh, bd, k as nat)));
                if r {
                    assert(out@ =~= out0.union(fvr(store, tt, sh, bd, k as nat)));
                }
            }
            r
        },
        Ty::Record(row) => {
            let r = free_in_row(store, row, k, stack, from, out, done);
            proof {
                reveal_with_fuel(fvr, 2);
                reveal_with_fuel(short, 2);
            }
            r
        },
        Ty::Variant(row) => {
            let r = free_in_row(store, row, k, stack, from, out, done);
            proof {
                reveal_with_fuel(fvr, 2);
                reveal_with_fuel(short, 2);
            }
            r
        },
        Ty::Rec(b, body) => {
            let ghost st0 = stack@;
            stack.push(*b);
            proof {
                lemma_inner_push(st0, from as int, *b);
                lemma_to_set_push(st0, *b);
            }
            let r = if is_walked(Ghost(store), done, body, k, stack, from, Ghost(out@)) {
                proof {
                    assert(out@ =~= out@.union(
                        fvr(store, tof(&**body), inner(stack@, from as int), stack@.to_set(), k as nat),
                    ));
                }
                true
            } else {
                let r = free_in(store, body, k, stack, from, out, done);
                if r {
                    let ghost before = done@;
                    done.push(Walked { body: share(body), stack: copy_binders(stack), from, k });
                    proof {
                        assert forall|i: int| 0 <= i < done@.len() implies walked(
                            store,
                            #[trigger] done@[i],
                            out@,
                        ) by {
                            if i < before.len() {
                                assert(done@[i] == before[i]);
                            }
                        }
                    }
                }
                r
            };
            let _ = stack.pop();
            proof {
                reveal_with_fuel(fvr, 2);
                reveal_with_fuel(short, 2);
                assert(stack@ == st0);
            }
            r
        },
        _ => {
            proof {
                reveal_with_fuel(fvr, 2);
                reveal_with_fuel(short, 2);
                assert(out@ =~= old(out)@.union(Set::empty()));
            }
            true
        },
    }
}

/// [`free_in`] for a row.
fn free_in_row(
    store: &Store,
    r: &Row,
    k: u32,
    stack: &mut Vec<u32>,
    from: usize,
    out: &mut BTreeSet<u32>,
    done: &mut Vec<Walked>,
) -> (ok: bool)
    requires
        store.wf(),
        store.now(),
        from <= old(stack)@.len(),
        walked_all(store, old(done)@, old(out)@),
    ensures
        ok ==> walked_all(store, final(done)@, final(out)@),
        final(stack)@ == old(stack)@,
        ok == !short_r(store, rw_of(*r), inner(old(stack)@, from as int), k as nat),
        ok ==> final(out)@ == old(out)@.union(
            fvr_r(
                store,
                rw_of(*r),
                inner(old(stack)@, from as int),
                old(stack)@.to_set(),
                k as nat,
            ),
        ),
    decreases k, *r,
{
    visit();
    match r {
        Row::Empty => {
            proof {
                reveal_with_fuel(fvr_r, 2);
                reveal_with_fuel(short_r, 2);
                assert(out@ =~= old(out)@.union(Set::empty()));
            }
            true
        },
        Row::Var(v) => match store.bound_row(v) {
            None => {
                if !on_stack(stack, 0, *v) {
                    add(out, *v);
                }
                proof {
                    lemma_inner_zero(stack@);
                    reveal_with_fuel(fvr_r, 2);
                    reveal_with_fuel(short_r, 2);
                    assert(out@ =~= old(out)@.union(leaf(*v, stack@.to_set())));
                }
                true
            },
            Some(rc) => {
                if k == 0 {
                    proof {
                        reveal_with_fuel(short_r, 2);
                    }
                    false
                } else {
                    let end = stack.len();
                    proof {
                        lemma_inner_end(stack@);
                    }
                    let ok = free_in_row(store, rc, k - 1, stack, end, out, done);
                    proof {
                        reveal_with_fuel(fvr_r, 2);
                        reveal_with_fuel(short_r, 2);
                    }
                    ok
                }
            },
        },
        Row::Extend { field, method, rest, .. } => {
            let ghost out0 = out@;
            if !free_in(store, field, k, stack, from, out, done) {
                proof {
                    reveal_with_fuel(short_r, 2);
                }
                return false;
            }
            if !free_in(store, method, k, stack, from, out, done) {
                proof {
                    reveal_with_fuel(short_r, 2);
                }
                return false;
            }
            let ok = free_in_row(store, rest, k, stack, from, out, done);
            proof {
                reveal_with_fuel(fvr_r, 2);
                reveal_with_fuel(short_r, 2);
                if ok {
                    assert(out@ =~= out0.union(
                        fvr_r(
                            store,
                            rw_of(*r),
                            inner(stack@, from as int),
                            stack@.to_set(),
                            k as nat,
                        ),
                    ));
                }
            }
            ok
        },
        Row::Maybe { pres, field, method, rest, .. } => {
            let ghost out0 = out@;
            let hit = on_stack(stack, from, *pres);
            let e = end_of(store, *pres, hit, k);
            proof {
                reveal_with_fuel(fvr_r, 2);
                reveal_with_fuel(short_r, 2);
            }
            match e {
                End::Present => {
                    if !free_in(store, field, k, stack, from, out, done) {
                        return false;
                    }
                    if !free_in(store, method, k, stack, from, out, done) {
                        return false;
                    }
                    let ok = free_in_row(store, rest, k, stack, from, out, done);
                    proof {
                        if ok {
                            assert(out@ =~= out0.union(
                                fvr_r(
                                    store,
                                    rw_of(*r),
                                    inner(stack@, from as int),
                                    stack@.to_set(),
                                    k as nat,
                                ),
                            ));
                        }
                    }
                    ok
                },
                End::Absent => {
                    let ok = free_in_row(store, rest, k, stack, from, out, done);
                    proof {
                        if ok {
                            assert(out@ =~= out0.union(
                                fvr_r(
                                    store,
                                    rw_of(*r),
                                    inner(stack@, from as int),
                                    stack@.to_set(),
                                    k as nat,
                                ),
                            ));
                        }
                    }
                    ok
                },
                End::Var(w) => {
                    proof {
                        lemma_inner_zero(stack@);
                    }
                    if !on_stack(stack, 0, w) {
                        add(out, w);
                    }
                    let ghost out1 = out@;
                    proof {
                        assert(out1 =~= out0.union(leaf(w, stack@.to_set())));
                    }
                    if !free_in(store, field, k, stack, from, out, done) {
                        return false;
                    }
                    if !free_in(store, method, k, stack, from, out, done) {
                        return false;
                    }
                    let ok = free_in_row(store, rest, k, stack, from, out, done);
                    proof {
                        if ok {
                            assert(out@ =~= out0.union(
                                fvr_r(
                                    store,
                                    rw_of(*r),
                                    inner(stack@, from as int),
                                    stack@.to_set(),
                                    k as nat,
                                ),
                            ));
                        }
                    }
                    ok
                },
                _ => false,
            }
        },
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::Span;
    use crate::testing::entry;
    use crate::types::ty::PLAIN;
    use crate::unifier::Unifier;
    use std::sync::Arc;

    const SPAN: Span = Span::new(0, 1);

    fn unifier() -> Unifier {
        let mut u = Unifier::default();
        u.store.next = 1000;
        u
    }

    fn through(u: &Unifier, ty: &Ty, depth: u32) -> Option<BTreeSet<u32>> {
        let mut out = BTreeSet::new();
        free_through(&u.store, ty, depth, &mut Vec::new(), 0, &mut out).then_some(out)
    }

    fn by_resolving(u: &Unifier, ty: &Ty) -> BTreeSet<u32> {
        let mut out = BTreeSet::new();
        u.resolve(ty).free_vars(&mut out);
        out
    }

    #[test]
    fn following_bindings_agrees_with_resolving_then_collecting() {
        let mut u = unifier();
        u.unify(
            &Ty::Var(1),
            &Ty::Func(vec![Ty::Var(2)], Arc::new(Ty::Var(3))),
            SPAN,
        );
        u.unify(&Ty::Var(3), &Ty::Var(4), SPAN);
        u.unify(&Ty::Var(2), &Ty::Int, SPAN);
        let row = Row::Var(7);
        u.unify(
            &Ty::Record(entry("a", Ty::Var(5), row.clone())),
            &Ty::Record(entry("a", Ty::Var(1), Row::Var(8))),
            SPAN,
        );
        for ty in [
            Ty::Var(1),
            Ty::Var(5),
            Ty::Func(vec![Ty::Var(1), Ty::Var(9)], Arc::new(Ty::Var(3))),
            Ty::Record(entry("a", Ty::Var(5), row)),
        ] {
            assert_eq!(through(&u, &ty, 100), Some(by_resolving(&u, &ty)), "{ty:?}");
        }
    }

    #[test]
    fn a_chain_deeper_than_the_depth_is_not_done() {
        let mut u = unifier();
        for v in 1..20 {
            u.store.bind_ty(v, std::rc::Rc::new(Ty::Var(v + 1)));
        }
        assert_eq!(through(&u, &Ty::Var(1), 100), Some(BTreeSet::from([20])));
        assert_eq!(through(&u, &Ty::Var(1), 3), None);
    }

    #[test]
    fn a_recursive_type_is_read_with_its_binder_shielded_and_removed() {
        let mut u = unifier();
        u.unify(
            &Ty::Var(2),
            &Ty::Func(vec![Ty::Var(3)], Arc::new(Ty::Var(4))),
            SPAN,
        );
        let body = Ty::Variant(entry(
            "node",
            Ty::Func(vec![Ty::Var(1), Ty::Var(2)], Arc::new(Ty::Var(5))),
            Row::Empty,
        ));
        let ty = Ty::Rec(1, Arc::new(body));
        let got = through(&u, &ty, 100).expect("a recursive type is read");
        assert_eq!(got, by_resolving(&u, &ty));
        assert!(!got.contains(&1) && got.contains(&3) && got.contains(&5));
    }

    fn maybe(pres: u32, rest: Row) -> Ty {
        Ty::Record(Row::Maybe {
            label: "a".to_string(),
            pres,
            field: Arc::new(Ty::Var(2)),
            method: Arc::new(PLAIN),
            rest: Arc::new(rest),
        })
    }

    #[test]
    fn an_entry_of_uncertain_presence_reads_by_what_its_presence_resolves_to() {
        let mut u = unifier();
        u.store.bind_ty(10, std::rc::Rc::new(Ty::Unit));
        u.store.bind_ty(11, std::rc::Rc::new(Ty::Bool));
        u.store.bind_ty(12, std::rc::Rc::new(Ty::Var(13)));
        for pres in [10, 11, 12, 14] {
            let ty = maybe(pres, Row::Var(7));
            let got = through(&u, &ty, 100).expect("an entry of uncertain presence is read");
            assert_eq!(got, by_resolving(&u, &ty), "presence {pres}");
        }
        assert!(
            !through(&u, &maybe(11, Row::Var(7)), 100)
                .unwrap()
                .contains(&2)
        );
        assert!(
            through(&u, &maybe(12, Row::Var(7)), 100)
                .unwrap()
                .contains(&13)
        );
    }

    #[test]
    fn an_entry_whose_presence_is_a_constructor_other_than_the_two_is_not_done() {
        let mut u = unifier();
        u.store.bind_ty(10, std::rc::Rc::new(Ty::Int));
        assert_eq!(through(&u, &maybe(10, Row::Empty), 100), None);
    }
}
