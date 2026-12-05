//! The variables a type still mentions once the substitution is followed: `free_vars` of
//! `Unifier::resolve`, without building the resolved type. Inside the `verus!` block, verified by
//! `proofs/verus/run.sh`.
//!
//! Following a binding costs one unit of fuel; a type that runs out of fuel, or that holds a
//! construct this module does not read yet (a recursive type, an entry of uncertain presence), is
//! reported as not done and the caller uses the old path.

use crate::store::Store;
use crate::ty::{Row, Ty};
use std::collections::BTreeSet;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use crate::store::{args_of, rw_of, typ_of, Rw, Typ};
#[cfg(verus_keep_ghost)]
use crate::plain::{bound, lemma_args_of, rbound};

/// The variables `t` ends in when bindings are followed, `k` levels deep: an unbound variable
/// ends in itself, a bound one in what its binding ends in. A part that needs more than `k`
/// levels, or that this module does not read, contributes nothing (and `short` is then true).
pub open spec fn fvr(s: &Store, t: Typ, k: nat) -> Set<u32>
    decreases k, t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => match bound(s, v) {
            Some(u) => if k == 0 {
                Set::empty()
            } else {
                fvr(s, u, (k - 1) as nat)
            },
            None => set![v],
        },
        Typ::Func(xs, r) => fvr_args(s, t, k, xs.len()).union(fvr(s, *r, k)),
        Typ::Record(r) => fvr_r(s, r, k),
        Typ::Variant(r) => fvr_r(s, r, k),
        Typ::Rec(_, _) => Set::empty(),
        _ => Set::empty(),
    }
}

pub open spec fn fvr_args(s: &Store, t: Typ, k: nat, n: nat) -> Set<u32>
    decreases k, t, 0nat, n,
{
    match t {
        Typ::Func(xs, _) => if n == 0 || n > xs.len() {
            Set::empty()
        } else {
            fvr_args(s, t, k, (n - 1) as nat).union(fvr(s, xs[(n - 1) as int], k))
        },
        _ => Set::empty(),
    }
}

pub open spec fn fvr_r(s: &Store, r: Rw, k: nat) -> Set<u32>
    decreases k, r, 1nat, 0nat,
{
    match r {
        Rw::Empty => Set::empty(),
        Rw::Var(v) => match rbound(s, v) {
            Some(u) => if k == 0 {
                Set::empty()
            } else {
                fvr_r(s, u, (k - 1) as nat)
            },
            None => set![v],
        },
        Rw::Ext(_, t, m, rest) => fvr(s, *t, k).union(fvr(s, *m, k)).union(fvr_r(s, *rest, k)),
        Rw::Maybe(_, _, _, _, _) => Set::empty(),
    }
}

/// Whether some part of `t` needs more than `k` levels, or is not read.
pub open spec fn short(s: &Store, t: Typ, k: nat) -> bool
    decreases k, t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => match bound(s, v) {
            Some(u) => k == 0 || short(s, u, (k - 1) as nat),
            None => false,
        },
        Typ::Func(xs, r) => short_args(s, t, k, xs.len()) || short(s, *r, k),
        Typ::Record(r) => short_r(s, r, k),
        Typ::Variant(r) => short_r(s, r, k),
        Typ::Rec(_, _) => true,
        _ => false,
    }
}

pub open spec fn short_args(s: &Store, t: Typ, k: nat, n: nat) -> bool
    decreases k, t, 0nat, n,
{
    match t {
        Typ::Func(xs, _) => if n == 0 || n > xs.len() {
            false
        } else {
            short_args(s, t, k, (n - 1) as nat) || short(s, xs[(n - 1) as int], k)
        },
        _ => false,
    }
}

pub open spec fn short_r(s: &Store, r: Rw, k: nat) -> bool
    decreases k, r, 1nat, 0nat,
{
    match r {
        Rw::Empty => false,
        Rw::Var(v) => match rbound(s, v) {
            Some(u) => k == 0 || short_r(s, u, (k - 1) as nat),
            None => false,
        },
        Rw::Ext(_, t, m, rest) => short(s, *t, k) || short(s, *m, k) || short_r(s, *rest, k),
        Rw::Maybe(_, _, _, _, _) => true,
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

/// Adds `v` to the set.
#[verifier::external_body]
fn add(out: &mut BTreeSet<u32>, v: u32)
    ensures
        final(out)@ == old(out)@.insert(v),
{
    out.insert(v);
}


proof fn lemma_short_args_step(s: &Store, t: Typ, k: nat, n: nat)
    requires
        t is Func,
        0 < n <= t->Func_0.len(),
    ensures
        short_args(s, t, k, n) == (short_args(s, t, k, (n - 1) as nat) || short(
            s,
            t->Func_0[(n - 1) as int],
            k,
        )),
{
}

/// The variables `t` ends in, added to `out`, when bindings are followed `k` levels deep. Reports
/// whether it could: not when a part needs more levels, or is a recursive type or an entry of
/// uncertain presence.
pub fn free_through(store: &Store, t: &Ty, k: u32, out: &mut BTreeSet<u32>) -> (ok: bool)
    requires
        store.wf(),
        store.now(),
    ensures
        ok == !short(store, typ_of(*t), k as nat),
        ok ==> final(out)@ == old(out)@.union(fvr(store, typ_of(*t), k as nat)),
    decreases k, *t,
{
    match t {
        Ty::Var(v) => match store.bound_ty(v) {
            None => {
                add(out, *v);
                proof {
                    reveal_with_fuel(fvr, 2);
                    reveal_with_fuel(short, 2);
                    assert(out@ =~= old(out)@.union(set![*v]));
                }
                true
            },
            Some(rc) => {
                if k == 0 {
                    proof {
                        reveal_with_fuel(short, 2);
                    }
                    false
                } else {
                    let r = free_through(store, rc, k - 1, out);
                    proof {
                        reveal_with_fuel(fvr, 2);
                        reveal_with_fuel(short, 2);
                    }
                    r
                }
            },
        },
        Ty::Func(args, ret) => {
            let ghost tt = typ_of(*t);
            let ghost out0 = out@;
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
                    !short_args(store, tt, k as nat, i as nat),
                    out@ == out0.union(fvr_args(store, tt, k as nat, i as nat)),
                decreases args.len() - i,
            {
                proof {
                    assert(tt->Func_0 == args_of(*t, args@.len()));
                    assert(i + 1 <= tt->Func_0.len());
                    reveal_with_fuel(fvr_args, 2);
                    reveal_with_fuel(short_args, 2);
                }
                let r = free_through(store, &args[i], k, out);
                if !r {
                    proof {
                        reveal_with_fuel(short, 2);
                        lemma_short_args_step(store, tt, k as nat, (i + 1) as nat);
                        lemma_short_args_mono(store, tt, k as nat, (i + 1) as nat, args@.len());
                    }
                    return false;
                }
                proof {
                    assert(fvr_args(store, tt, k as nat, (i + 1) as nat) == fvr_args(
                        store,
                        tt,
                        k as nat,
                        i as nat,
                    ).union(fvr(store, typ_of(args@[i as int]), k as nat)));
                    assert(out@ =~= out0.union(fvr_args(store, tt, k as nat, (i + 1) as nat)));
                }
                i += 1;
            }
            let r = free_through(store, ret, k, out);
            proof {
                reveal_with_fuel(fvr, 2);
                reveal_with_fuel(short, 2);
                assert(fvr(store, tt, k as nat) == fvr_args(store, tt, k as nat, args@.len()).union(
                    fvr(store, tof(&**ret), k as nat),
                ));
                if r {
                    assert(out@ =~= out0.union(fvr(store, tt, k as nat)));
                }
            }
            r
        },
        Ty::Record(row) => {
            let r = free_through_row(store, row, k, out);
            proof {
                reveal_with_fuel(fvr, 2);
                reveal_with_fuel(short, 2);
            }
            r
        },
        Ty::Variant(row) => {
            let r = free_through_row(store, row, k, out);
            proof {
                reveal_with_fuel(fvr, 2);
                reveal_with_fuel(short, 2);
            }
            r
        },
        Ty::Rec(_, _) => {
            proof {
                reveal_with_fuel(short, 2);
            }
            false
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

/// [`free_through`] for a row.
pub fn free_through_row(store: &Store, r: &Row, k: u32, out: &mut BTreeSet<u32>) -> (ok: bool)
    requires
        store.wf(),
        store.now(),
    ensures
        ok == !short_r(store, rw_of(*r), k as nat),
        ok ==> final(out)@ == old(out)@.union(fvr_r(store, rw_of(*r), k as nat)),
    decreases k, *r,
{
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
                add(out, *v);
                proof {
                    reveal_with_fuel(fvr_r, 2);
                    reveal_with_fuel(short_r, 2);
                    assert(out@ =~= old(out)@.union(set![*v]));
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
                    let ok = free_through_row(store, rc, k - 1, out);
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
            if !free_through(store, field, k, out) {
                proof {
                    reveal_with_fuel(short_r, 2);
                }
                return false;
            }
            let ghost out1 = out@;
            if !free_through(store, method, k, out) {
                proof {
                    reveal_with_fuel(short_r, 2);
                }
                return false;
            }
            let ok = free_through_row(store, rest, k, out);
            proof {
                reveal_with_fuel(fvr_r, 2);
                reveal_with_fuel(short_r, 2);
                if ok {
                    assert(out@ =~= out0.union(fvr_r(store, rw_of(*r), k as nat)));
                }
            }
            ok
        },
        Row::Maybe { .. } => {
            proof {
                reveal_with_fuel(short_r, 2);
            }
            false
        },
    }
}

proof fn lemma_short_args_mono(s: &Store, t: Typ, k: nat, i: nat, n: nat)
    requires
        t is Func,
        i <= n <= t->Func_0.len(),
        short_args(s, t, k, i),
    ensures
        short_args(s, t, k, n),
    decreases n - i,
{
    if i < n {
        lemma_short_args_step(s, t, k, (i + 1) as nat);
        lemma_short_args_mono(s, t, k, (i + 1) as nat, n);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::Span;
    use crate::ty::{Origin, PLAIN};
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
        free_through(&u.store, ty, depth, &mut out).then_some(out)
    }

    fn by_resolving(u: &Unifier, ty: &Ty) -> BTreeSet<u32> {
        let mut out = BTreeSet::new();
        u.resolve(ty).free_vars(&mut out);
        out
    }

    fn entry(label: &str, field: Ty, rest: Row) -> Row {
        Row::Extend {
            label: label.to_string(),
            field: Arc::new(field),
            method: Arc::new(PLAIN),
            at: Origin::default(),
            rest: Arc::new(rest),
        }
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
    fn a_recursive_type_is_not_done() {
        let u = unifier();
        let ty = Ty::Rec(1, Arc::new(Ty::Var(1)));
        assert_eq!(through(&u, &ty, 100), None);
    }
}
