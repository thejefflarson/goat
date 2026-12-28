//! Keeping the environment index up to date: the part of `Inferer::sync_env_vars` that decides
//! which symbols to look at again and indexes them. Inside the `verus!` block, verified by
//! `proofs/verus/run.sh`.
//!
//! What a symbol's type ends in changes only when a variable it ends in is bound, and the
//! substitution lists every variable it binds (`Table::pending`), so a sync re-reads the symbols
//! the checker marked open and the ones that mention a variable bound since the last sync. The
//! checker owns two obligations the proof takes as given (`consistent`): it marks a symbol open
//! when it binds one, and it unindexes one it removes; and a symbol left alone is still right,
//! which holds while bindings are never undone and no variable a scheme quantifies is bound
//! (see the trusted assumptions in `proofs/verus/README.md`).

use crate::env::index::{Env, EnvIndex};
use crate::free_vars::free_through;
#[cfg(verus_keep_ghost)]
use crate::free_vars::{
    bnd, decided, lemma_decided_settled, lemma_fvr_congr, lemma_fvr_stable, lemma_shrink,
    lemma_stable, mono, nb, same_bindings, settled, settled_in, unhit,
};
#[cfg(verus_keep_ghost)]
use crate::plain::{bound, rbound};
#[cfg(verus_keep_ghost)]
use crate::subst::model::ranks;
use crate::subst::store::Store;
use crate::types::ty::{Ty, TypeVar};
use std::collections::BTreeSet;
use std::rc::Rc;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use crate::subst::model::{typ_of, Typ};
#[cfg(verus_keep_ghost)]
use crate::free_vars::{fvr, short};

/// The environment as the tracker reads it: which symbols have a scheme, its type and the
/// variables it quantifies.
pub trait Schemes {
    spec fn has(&self, s: u32) -> bool;

    spec fn sty(&self, s: u32) -> Typ;

    spec fn sq(&self, s: u32) -> Seq<u32>;

    fn ty_of(&self, s: u32) -> (r: Option<&Ty>)
        ensures
            r is Some <==> self.has(s),
            r is Some ==> typ_of(*r->Some_0) == self.sty(s),
    ;

    fn vars_of(&self, s: u32) -> (r: Vec<u32>)
        ensures
            self.has(s) ==> r@ == self.sq(s),
    ;
}

/// `set` is what `t` ends in once the substitution is followed, however deep that is.
pub open spec fn reads_free(s: &Store, t: Typ, set: Set<u32>) -> bool {
    exists|k: nat|
        !short(s, t, Set::empty(), k) && set == fvr(s, t, Set::empty(), Set::empty(), k)
}

/// What the index lists for a symbol whose type ends in `set` and that quantifies `q`: nothing
/// when all of it is quantified (the symbol is closed), the whole set otherwise.
pub open spec fn entry(set: Set<u32>, q: Seq<u32>) -> Set<u32> {
    if set.subset_of(q.to_set()) {
        Set::empty()
    } else {
        set
    }
}

/// The index lists symbol `s` as it should against the store.
pub open spec fn fresh<E: Schemes>(store: &Store, env: &E, index: &EnvIndex, s: u32) -> bool {
    if env.has(s) {
        exists|set: Set<u32>|
            reads_free(store, env.sty(s), set) && index.vars_of(s).to_set() == entry(
                set,
                env.sq(s),
            )
    } else {
        index.vars_of(s).len() == 0
    }
}

/// What the checker owes a sync: the index is well formed, and every symbol that is not marked
/// open and mentions no variable bound since the last sync is listed as it should be.
pub open spec fn consistent<E: Schemes>(
    store: &Store,
    env: &E,
    index: &EnvIndex,
    open: Seq<u32>,
) -> bool {
    &&& index.wf()
    &&& forall|s: u32|
        !open.contains(s) && (forall|x: u32|
            index.vars_of(s).contains(x) ==> !store.subst.pending().contains(x)
                && !store.row_subst.pending().contains(x)) ==> #[trigger] fresh(store, env, index, s)
}

/// An empty list of binders, as a stack.
#[verifier::external_body]
fn no_stack() -> (r: Vec<u32>)
    ensures
        r@ == Seq::<u32>::empty(),
{
    Vec::new()
}

/// An empty set.
#[verifier::external_body]
fn empty_set() -> (r: BTreeSet<u32>)
    ensures
        r@ == Set::<u32>::empty(),
{
    BTreeSet::new()
}

/// The members of a set.
#[verifier::external_body]
pub(crate) fn members(set: &BTreeSet<u32>) -> (r: Vec<u32>)
    ensures
        r@.to_set() == set@,
{
    set.iter().copied().collect()
}

/// The members of a list once each.
#[verifier::external_body]
fn once_each(list: Vec<u32>) -> (r: Vec<u32>)
    ensures
        r@.to_set() == list@.to_set(),
{
    let mut list = list;
    list.sort_unstable();
    list.dedup();
    list
}

/// What `ty` ends in, retrying at each of `depths` in turn.
pub fn ends_in(store: &Store, ty: &Ty, depths: &[u32]) -> (r: Option<BTreeSet<u32>>)
    requires
        store.wf(),
        store.now(),
    ensures
        r is Some ==> reads_free(store, typ_of(*ty), r->Some_0@),
{
    let mut i: usize = 0;
    while i < depths.len()
        invariant
            store.wf(),
            store.now(),
        decreases depths.len() - i,
    {
        let mut out = empty_set();
        let mut stack = no_stack();
        if free_through(store, ty, depths[i], &mut stack, 0, &mut out) {
            proof {
                let k = depths[i as int] as nat;
                assert(stack@.to_set() =~= Set::<u32>::empty());
                assert(stack@.skip(0) =~= stack@);
                assert(Set::<u32>::empty().union(
                    fvr(store, typ_of(*ty), Set::empty(), Set::empty(), k),
                ) =~= fvr(store, typ_of(*ty), Set::empty(), Set::empty(), k));
            }
            return Some(out);
        }
        i += 1;
    }
    None
}

/// Two stores that bind alike say the same about what a type ends in.
proof fn lemma_fresh_congr<E: Schemes>(a: &Store, b: &Store, env: &E, index: &EnvIndex, s: u32)
    requires
        same_bindings(a, b),
        fresh(a, env, index, s),
    ensures
        fresh(b, env, index, s),
{
    if env.has(s) {
        let set = choose|set: Set<u32>|
            reads_free(a, env.sty(s), set) && index.vars_of(s).to_set() == entry(set, env.sq(s));
        let k = choose|k: nat|
            !short(a, env.sty(s), Set::empty(), k) && set == fvr(
                a,
                env.sty(s),
                Set::empty(),
                Set::empty(),
                k,
            );
        lemma_fvr_congr(a, b, env.sty(s), Set::empty(), Set::empty(), k);
        assert(reads_free(b, env.sty(s), set));
    }
}

/// Whether every member of `list` is in `q`.
fn all_in(list: &[u32], q: &[u32]) -> (r: bool)
    ensures
        r == list@.to_set().subset_of(q@.to_set()),
{
    let mut i: usize = 0;
    while i < list.len()
        invariant
            i <= list@.len(),
            forall|j: int| 0 <= j < i ==> q@.contains(list@[j]),
        decreases list.len() - i,
    {
        let mut found = false;
        let mut j: usize = 0;
        while j < q.len()
            invariant
                i < list@.len(),
                j <= q@.len(),
                !found ==> forall|k: int| 0 <= k < j ==> q@[k] != list@[i as int],
                found ==> q@.contains(list@[i as int]),
            decreases q.len() - j,
        {
            if q[j] == list[i] {
                found = true;
                proof {
                    assert(q@[j as int] == list@[i as int]);
                }
            }
            j += 1;
        }
        if !found {
            proof {
                let x = list@[i as int];
                assert(!q@.contains(x));
                assert(list@.to_set().contains(x));
                assert(!q@.to_set().contains(x));
                assert(!list@.to_set().subset_of(q@.to_set()));
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert(list@.to_set().subset_of(q@.to_set()));
    }
    true
}

/// Adds to `stale` the symbols listed for each variable of `xs`.
fn gather(index: &EnvIndex, xs: &[u32], stale: &mut Vec<u32>)
    requires
        index.wf(),
    ensures
        forall|y: u32| old(stale)@.contains(y) ==> final(stale)@.contains(y),
        forall|j: int, y: u32|
            0 <= j < xs@.len() && index.users_of(xs@[j]).contains(y) ==> final(stale)@.contains(y),
{
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            index.wf(),
            forall|y: u32| old(stale)@.contains(y) ==> stale@.contains(y),
            forall|j: int, y: u32|
                0 <= j < i && index.users_of(xs@[j]).contains(y) ==> stale@.contains(y),
        decreases xs.len() - i,
    {
        let mut users = index.users_list(xs[i]);
        let ghost before = stale@;
        let ghost listed = users@;
        stale.append(&mut users);
        proof {
            assert(stale@ == before + listed);
            assert forall|y: u32| index.users_of(xs@[i as int]).contains(y) implies stale@.contains(
                y,
            ) by {
                assert(listed.to_set().contains(y));
                assert(listed.contains(y));
                let k = choose|k: int| 0 <= k < listed.len() && listed[k] == y;
                assert(stale@[before.len() + k] == y);
            }
            assert forall|y: u32| before.contains(y) implies stale@.contains(y) by {
                let k = choose|k: int| 0 <= k < before.len() && before[k] == y;
                assert(stale@[k] == y);
            }
        }
        i += 1;
    }
}

/// What a type ends in is one set, however deep it is read.
proof fn lemma_reads_free_unique(s: &Store, t: Typ, a: Set<u32>, b: Set<u32>)
    requires
        reads_free(s, t, a),
        reads_free(s, t, b),
    ensures
        a == b,
{
    let k1 = choose|k: nat|
        !short(s, t, Set::empty(), k) && a == fvr(s, t, Set::empty(), Set::empty(), k);
    let k2 = choose|k: nat|
        !short(s, t, Set::empty(), k) && b == fvr(s, t, Set::empty(), Set::empty(), k);
    if k1 <= k2 {
        lemma_fvr_stable(s, t, k1, k2);
    } else {
        lemma_fvr_stable(s, t, k2, k1);
    }
}

/// Some symbol's type ends in `v` without the symbol quantifying it.
pub open spec fn env_mentions_spec<E: Schemes>(store: &Store, env: &E, v: u32) -> bool {
    exists|s: u32, set: Set<u32>|
        env.has(s) && reads_free(store, env.sty(s), set) && set.contains(v) && !env.sq(s).contains(
            v,
        )
}

impl EnvTracker {
    /// Whether some symbol's type ends in `v` without the symbol quantifying it, after a sync.
    /// The store is there for the specification.
    #[allow(unused_variables)]
    pub fn mentioned<E: Schemes + Env>(&self, store: &Store, env: &E, v: u32) -> (r: bool)
        requires
            self.index.wf(),
            forall|s: u32| #[trigger] fresh(store, env, &self.index, s),
            forall|s: u32, x: u32|
                #[trigger] env.counts(s, x) == (env.has(s) && !env.sq(s).contains(x)),
        ensures
            r == env_mentions_spec(store, env, v),
    {
        let r = self.index.mentions(v, env);
        proof {
            if r {
                let s = choose|s: u32| self.index.users_of(v).contains(s) && env.counts(s, v);
                assert(self.index.vars_of(s).contains(v));
                assert(fresh(store, env, &self.index, s));
                assert(env.has(s));
                let set = choose|set: Set<u32>|
                    reads_free(store, env.sty(s), set) && self.index.vars_of(s).to_set() == entry(
                        set,
                        env.sq(s),
                    );
                assert(self.index.vars_of(s).to_set().contains(v));
                assert(entry(set, env.sq(s)).contains(v));
                assert(set.contains(v));
                assert(env_mentions_spec(store, env, v));
            }
            if env_mentions_spec(store, env, v) {
                let (s, set) = choose|s: u32, set: Set<u32>|
                    env.has(s) && reads_free(store, env.sty(s), set) && set.contains(v)
                        && !env.sq(s).contains(v);
                assert(fresh(store, env, &self.index, s));
                let set2 = choose|set2: Set<u32>|
                    reads_free(store, env.sty(s), set2) && self.index.vars_of(s).to_set() == entry(
                        set2,
                        env.sq(s),
                    );
                lemma_reads_free_unique(store, env.sty(s), set, set2);
                assert(!set.subset_of(env.sq(s).to_set())) by {
                    assert(set.contains(v));
                    assert(!env.sq(s).to_set().contains(v));
                }
                assert(self.index.vars_of(s).to_set().contains(v));
                assert(self.index.users_of(v).contains(s));
                assert(env.counts(s, v));
            }
        }
        r
    }
}

/// Adds the members of `other` to `out`.
#[verifier::external_body]
fn union_into(out: &mut BTreeSet<u32>, other: &BTreeSet<u32>)
    ensures
        final(out)@ == old(out)@.union(other@),
{
    out.extend(other.iter().copied());
}

/// Adds `v` to the set.
#[verifier::external_body]
fn add_one(out: &mut BTreeSet<u32>, v: u32)
    ensures
        final(out)@ == old(out)@.insert(v),
{
    out.insert(v);
}

/// What the receiver variable `v` keeps from being quantified: itself, and what its record ends
/// in, when it has a record.
pub open spec fn sel_part(store: &Store, v: u32, x: u32) -> bool {
    (store.self_defs.reading_at(v, u32::MAX) is Some) && (x == v || exists|set: Set<u32>|
        reads_free(store, typ_of(*store.self_defs.reading_at(v, u32::MAX)->Some_0), set)
            && set.contains(x))
}

/// `x` is a receiver variable, or a variable a receiver's record ends in.
pub open spec fn selves_spec(store: &Store, x: u32) -> bool {
    exists|v: u32| sel_part(store, v, x)
}

/// The variables a receiver's record keeps from being quantified: each receiver variable, and
/// what each record ends in. Not done when a record is bound too deep or holds a presence that
/// is not one.
pub fn receiver_vars(store: &Store, depths: &[u32]) -> (r: Option<BTreeSet<u32>>)
    requires
        store.wf(),
        store.now(),
    ensures
        r is Some ==> forall|x: u32| r->Some_0@.contains(x) <==> selves_spec(store, x),
{
    let mut out = empty_set();
    let mut i: usize = 0;
    while i < store.receivers.len()
        invariant
            store.wf(),
            store.now(),
            i <= store.receivers@.len(),
            forall|x: u32|
                out@.contains(x) <==> exists|j: int|
                    0 <= j < i && #[trigger] sel_part(store, store.receivers@[j], x),
        decreases store.receivers.len() - i,
    {
        let v = store.receivers[i];
        let ghost before = out@;
        match store.get_self(&v) {
            None => {
                proof {
                    assert forall|x: u32| !sel_part(store, v, x) by {}
                }
            },
            Some(def) => {
                add_one(&mut out, v);
                let ghost mid = out@;
                match ends_in(store, def, depths) {
                    None => {
                        return None;
                    },
                    Some(set) => {
                        union_into(&mut out, &set);
                        proof {
                            assert forall|x: u32| out@.contains(x) <==> exists|j: int|
                                0 <= j < i + 1 && #[trigger] sel_part(
                                    store,
                                    store.receivers@[j],
                                    x,
                                ) by {
                                if out@.contains(x) {
                                    if before.contains(x) {
                                        let j = choose|j: int|
                                            0 <= j < i && sel_part(store, store.receivers@[j], x);
                                        assert(sel_part(store, store.receivers@[j], x));
                                    } else if x == v {
                                        assert(sel_part(store, store.receivers@[i as int], x));
                                    } else {
                                        assert(set@.contains(x));
                                        assert(sel_part(store, store.receivers@[i as int], x));
                                    }
                                }
                                if exists|j: int|
                                    0 <= j < i + 1 && sel_part(store, store.receivers@[j], x) {
                                    let j = choose|j: int|
                                        0 <= j < i + 1 && sel_part(store, store.receivers@[j], x);
                                    if j < i {
                                        assert(before.contains(x));
                                    } else {
                                        assert(j == i);
                                        if x != v {
                                            let set2 = choose|set2: Set<u32>|
                                                reads_free(
                                                    store,
                                                    typ_of(
                                                        *store.self_defs.reading_at(v, u32::MAX)->Some_0,
                                                    ),
                                                    set2,
                                                ) && set2.contains(x);
                                            lemma_reads_free_unique(
                                                store,
                                                typ_of(*store.self_defs.reading_at(v, u32::MAX)->Some_0),
                                                set@,
                                                set2,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    },
                }
            },
        }
        proof {
            if store.self_defs.reading_at(v, u32::MAX) is None {
                assert forall|x: u32| out@.contains(x) <==> exists|j: int|
                    0 <= j < i + 1 && #[trigger] sel_part(store, store.receivers@[j], x) by {
                    assert(out@ == before);
                    if exists|j: int| 0 <= j < i + 1 && sel_part(store, store.receivers@[j], x) {
                        let j = choose|j: int|
                            0 <= j < i + 1 && sel_part(store, store.receivers@[j], x);
                        assert(j != i);
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|x: u32| out@.contains(x) <==> selves_spec(store, x) by {
            if selves_spec(store, x) {
                let v = choose|v: u32| sel_part(store, v, x);
                assert(store.self_defs.reading_at(v, u32::MAX) is Some);
                store.lemma_receivers_cover(v);
                let j = choose|j: int| 0 <= j < store.receivers@.len() && store.receivers@[j] == v;
                assert(sel_part(store, store.receivers@[j], x));
            }
            if out@.contains(x) {
                let j = choose|j: int| 0 <= j < i && sel_part(store, store.receivers@[j], x);
                assert(selves_spec(store, x));
            }
        }
    }
    Some(out)
}

/// What the sync keeps true by itself: the index is well formed, and the substitution's last take
/// was the last sync (it holds, as of the snapshot, what the snapshot holds).
pub open spec fn tracked_inv(store: &Store, tr: &EnvTracker) -> bool {
    &&& tr.index.wf()
    &&& tr.snap@.wf()
    &&& forall|v: u32| #[trigger] store.subst.taken_val(v) == tr.snap@.subst.reading_at(v, u32::MAX)
    &&& forall|v: u32|
        #[trigger] store.row_subst.taken_val(v) == tr.snap@.row_subst.reading_at(v, u32::MAX)
}

/// What the checker owes a sync beyond that: a symbol not marked open still has the scheme the
/// last sync read, so the index lists it as it should; a variable a scheme quantifies has been
/// bound since only to a constant a presence is decided to (`decide_absent`), or to another
/// variable the scheme quantifies that the last sync left unbound (two presences made one,
/// `settle_present`), which only shrinks what the scheme's type ends in, up to its quantified
/// variables; and no binder variable a scheme's type looks up as free has been bound (none is,
/// while no type mentions a binder outside the recursive type that introduces it).
pub open spec fn owed<E: Schemes>(store: &Store, env: &E, tr: &EnvTracker) -> bool {
    &&& forall|s: u32| !tr.open@.contains(s) ==> #[trigger] fresh(&tr.snap@, env, &tr.index, s)
    &&& forall|s: u32, x: u32|
        env.has(s) && env.sq(s).contains(x) && nb(&tr.snap@, store, x) ==> settled(
            &tr.snap@,
            store,
            x,
            env.sq(s).to_set(),
        )
    &&& forall|s: u32, k: nat, x: u32|
        env.has(s) && !short(&tr.snap@, env.sty(s), Set::empty(), k) && bnd(
            &tr.snap@,
            env.sty(s),
            Set::empty(),
            Set::empty(),
            k,
        ).contains(x) ==> !nb(&tr.snap@, store, x)
}

/// A variable bound since the snapshot is among the substitution's pending writes.
proof fn lemma_nb_pending(store: &Store, snap: &Store, x: u32)
    requires
        store.wf(),
        forall|v: u32| #[trigger] store.subst.taken_val(v) == snap.subst.reading_at(v, u32::MAX),
        forall|v: u32|
            #[trigger] store.row_subst.taken_val(v) == snap.row_subst.reading_at(v, u32::MAX),
        nb(snap, store, x),
    ensures
        store.subst.pending().contains(x) || store.row_subst.pending().contains(x),
{
    snap.lemma_typ_at_some(x);
    store.lemma_typ_at_some(x);
    if bound(snap, x) is None && bound(store, x) is Some {
        assert(snap.subst.reading_at(x, u32::MAX) is None);
        assert(store.subst.reading_at(x, u32::MAX) is Some);
        store.lemma_bound_since_take(x);
    } else {
        assert(snap.row_subst.reading_at(x, u32::MAX) is None);
        assert(store.row_subst.reading_at(x, u32::MAX) is Some);
        store.lemma_row_bound_since_take(x);
    }
}

/// What the snapshot binds, the store binds the same way.
proof fn lemma_mono_of_taken(store: &Store, snap: &Store)
    requires
        store.wf(),
        forall|v: u32| #[trigger] store.subst.taken_val(v) == snap.subst.reading_at(v, u32::MAX),
        forall|v: u32|
            #[trigger] store.row_subst.taken_val(v) == snap.row_subst.reading_at(v, u32::MAX),
    ensures
        mono(snap, store),
{
    assert forall|v: u32|
        (bound(snap, v) is Some ==> #[trigger] bound(store, v) == bound(snap, v)) && (rbound(
            snap,
            v,
        ) is Some ==> rbound(store, v) == rbound(snap, v)) by {
        snap.lemma_typ_at_some(v);
        store.lemma_typ_at_some(v);
        store.lemma_monotone(v);
        store.lemma_bound_alike(snap, v);
        if bound(snap, v) is Some {
            assert(store.subst.reading_at(v, u32::MAX) == snap.subst.reading_at(v, u32::MAX));
        }
        if rbound(snap, v) is Some {
            assert(store.row_subst.reading_at(v, u32::MAX) == snap.row_subst.reading_at(
                v,
                u32::MAX,
            ));
        }
    }
}

/// A symbol left alone by the next sync is still listed as it should be.
proof fn lemma_tracked_consistent<E: Schemes>(store: &Store, env: &E, tr: &EnvTracker)
    requires
        store.wf(),
        tracked_inv(store, tr),
        owed(store, env, tr),
    ensures
        consistent(store, env, &tr.index, tr.open@),
{
    let snap = &tr.snap@;
    lemma_mono_of_taken(store, snap);
    assert forall|s: u32|
        !tr.open@.contains(s) && (forall|x: u32|
            tr.index.vars_of(s).contains(x) ==> !store.subst.pending().contains(x)
                && !store.row_subst.pending().contains(x)) implies #[trigger] fresh(
        store,
        env,
        &tr.index,
        s,
    ) by {
        assert(fresh(snap, env, &tr.index, s));
        if env.has(s) {
            let set = choose|set: Set<u32>|
                reads_free(snap, env.sty(s), set) && tr.index.vars_of(s).to_set() == entry(
                    set,
                    env.sq(s),
                );
            let k = choose|k: nat|
                !short(snap, env.sty(s), Set::empty(), k) && set == fvr(
                    snap,
                    env.sty(s),
                    Set::empty(),
                    Set::empty(),
                    k,
                );
            if set.subset_of(env.sq(s).to_set()) {
                assert forall|x: u32| nb(snap, store, x) implies !bnd(
                    snap,
                    env.sty(s),
                    Set::empty(),
                    Set::empty(),
                    k,
                ).contains(x) && (set.contains(x) ==> settled(
                    snap,
                    store,
                    x,
                    env.sq(s).to_set(),
                )) by {
                    if set.contains(x) {
                        assert(env.sq(s).contains(x));
                    }
                }
                assert(settled_in(snap, store, env.sq(s).to_set())) by {
                    assert forall|x: u32| env.sq(s).to_set().contains(x) && nb(
                        snap,
                        store,
                        x,
                    ) implies #[trigger] settled(snap, store, x, env.sq(s).to_set()) by {
                        assert(env.sq(s).contains(x));
                    }
                }
                store.lemma_wf_ranks();
                let (rho, nn) = choose|rho: spec_fn(u32) -> nat, nn: nat|
                    ranks(&store.subst, rho, nn);
                lemma_shrink(
                    snap,
                    store,
                    env.sty(s),
                    Set::empty(),
                    Set::empty(),
                    k,
                    env.sq(s).to_set(),
                    rho,
                    nn,
                );
                let shrunk = fvr(
                    store,
                    env.sty(s),
                    Set::empty(),
                    Set::empty(),
                    (k + nn + 1) as nat,
                );
                assert(reads_free(store, env.sty(s), shrunk));
                assert(shrunk.subset_of(env.sq(s).to_set()));
                assert(entry(shrunk, env.sq(s)) == Set::<u32>::empty());
                assert(entry(set, env.sq(s)) == Set::<u32>::empty());
            } else {
                assert(unhit(snap, store, set, bnd(snap, env.sty(s), Set::empty(), Set::empty(), k))) by {
                    assert forall|x: u32| nb(snap, store, x) implies !set.contains(x) && !bnd(
                        snap,
                        env.sty(s),
                        Set::empty(),
                        Set::empty(),
                        k,
                    ).contains(x) by {
                        lemma_nb_pending(store, snap, x);
                        if set.subset_of(env.sq(s).to_set()) {
                            assert(!env.sq(s).contains(x));
                        } else {
                            assert(entry(set, env.sq(s)) == set);
                            assert(!tr.index.vars_of(s).to_set().contains(x));
                        }
                    }
                }
                lemma_stable(snap, store, env.sty(s), Set::empty(), Set::empty(), k);
                assert(reads_free(store, env.sty(s), set));
            }
        }
    }
}

/// The environment index and the symbols marked open for the next sync.
pub struct EnvTracker {
    pub index: EnvIndex,
    pub open: Vec<u32>,
    /// The store as the last sync left it.
    pub snap: Ghost<Store>,
}

impl EnvTracker {
    /// Reads each of `stale` again and lists it.
    fn reindex<E: Schemes>(&mut self, store: &Store, env: &E, depths: &[u32], stale: &[u32]) -> (ok: bool)
        requires
            store.wf(),
            store.now(),
            old(self).index.wf(),
        ensures
            final(self).index.wf(),
            final(self).open@ == old(self).open@,
            forall|s: u32| !stale@.contains(s) ==> final(self).index.vars_of(s) == old(self).index.vars_of(s),
            ok ==> forall|j: int| 0 <= j < stale@.len() ==> fresh(store, env, &final(self).index, stale@[j]),
    {
        let mut i: usize = 0;
        while i < stale.len()
            invariant
                i <= stale@.len(),
                store.wf(),
                store.now(),
                self.index.wf(),
                forall|s: u32| !stale@.take(i as int).contains(s) ==> self.index.vars_of(s) == old(self).index.vars_of(s),
                forall|j: int| 0 <= j < i ==> fresh(store, env, &self.index, stale@[j]),
            decreases stale.len() - i,
        {
            let s = stale[i];
            let ghost before = self.index;
            self.index.unindex(s);
            let ghost cleared = self.index;
            match env.ty_of(s) {
                None => {
                    proof {
                        assert(self.index.vars_of(s) == Seq::<u32>::empty());
                    }
                },
                Some(ty) => {
                    let found = ends_in(store, ty, depths);
                    match found {
                        None => {
                            proof {
                                assert(stale@.take(i as int + 1)[i as int] == s);
                                assert(stale@.take(i as int + 1).contains(s));
                                assert forall|t: u32| !stale@.contains(t) implies self.index.vars_of(t)
                                    == old(self).index.vars_of(t) by {
                                    assert(!stale@.take(i as int).contains(t));
                                    assert(t != s);
                                    assert(self.index.vars_of(t) == before.vars_of(t));
                                }
                            }
                            return false;
                        },
                        Some(set) => {
                            let free = members(&set);
                            let q = env.vars_of(s);
                            if !all_in(&free, &q) {
                                self.index.index(s, free);
                            }
                            proof {
                                assert(self.index.vars_of(s).to_set() == entry(set@, env.sq(s)));
                            }
                        },
                    }
                },
            }
            proof {
                assert forall|j: int| 0 <= j < i + 1 implies fresh(store, env, &self.index, stale@[j]) by {
                    if j < i {
                        if stale@[j] != s {
                            assert(self.index.vars_of(stale@[j]) == before.vars_of(stale@[j]));
                        }
                    }
                }
                assert(stale@.take(i as int + 1)[i as int] == s);
                                assert(stale@.take(i as int + 1).contains(s));
                assert forall|t: u32| !stale@.take(i as int + 1).contains(t) implies self.index.vars_of(t)
                    == old(self).index.vars_of(t) by {
                    assert(t != s);
                    assert(!stale@.take(i as int).contains(t));
                }
            }
            i += 1;
        }
        proof {
            assert(stale@.take(stale@.len() as int) =~= stale@);
        }
        true
    }

    /// Brings the index up to date with the substitution and takes a snapshot of the store: see
    /// `sync_from` for what is read again. Reports whether it could.
    pub fn sync<E: Schemes>(&mut self, store: &mut Store, env: &E, depths: &[u32]) -> (ok: bool)
        requires
            old(store).wf(),
            old(store).now(),
            tracked_inv(old(store), old(self)),
            owed(old(store), env, old(self)),
        ensures
            final(store).wf(),
            ok ==> tracked_inv(final(store), final(self)),
            ok ==> final(self).open@.len() == 0,
            ok ==> forall|s: u32| #[trigger] fresh(final(store), env, &final(self).index, s),
    {
        proof {
            lemma_tracked_consistent(old(store), env, old(self));
        }
        let ok = self.sync_from(store, env, depths);
        if ok {
            let ghost now = *store;
            proof {
                self.snap = Ghost(now);
                assert forall|v: u32| #[trigger] store.subst.taken_val(v) == self.snap@.subst.reading_at(
                    v,
                    u32::MAX,
                ) by {}
                assert forall|v: u32|
                    #[trigger] store.row_subst.taken_val(v) == self.snap@.row_subst.reading_at(
                    v,
                    u32::MAX,
                ) by {}
            }
        }
        ok
    }

    /// Brings the index up to date with the substitution: reads again every symbol marked open
    /// and every symbol that mentions a variable bound since the last sync. Reports whether it
    /// could (a type bound deeper than the deepest of `depths`, or a presence that is not one,
    /// is not read).
    fn sync_from<E: Schemes>(&mut self, store: &mut Store, env: &E, depths: &[u32]) -> (ok: bool)
        requires
            old(store).wf(),
            old(store).now(),
            consistent(old(store), env, &old(self).index, old(self).open@),
        ensures
            final(store).wf(),
            ok ==> final(self).index.wf(),
            ok ==> final(self).open@.len() == 0,
            ok ==> forall|s: u32| #[trigger] fresh(final(store), env, &final(self).index, s),
            ok ==> forall|v: u32| #[trigger] final(store).subst.taken_val(v) == final(store).subst.reading_at(v, u32::MAX),
            ok ==> forall|v: u32|
                #[trigger] final(store).row_subst.taken_val(v) == final(store).row_subst.reading_at(v, u32::MAX),
    {
        let ghost s0 = *store;
        let ghost open0 = old(self).open@;
        let open = self.open.split_off(0);
        let tys = store.take_bound_tys();
        let rows = store.take_bound_rows();
        store.forget_new_kinds();
        let ghost s1 = *store;
        proof {
            s0.lemma_bindings_by_readings(&s1);
            assert forall|v: u32| #[trigger] bound(&s0, v) == bound(&s1, v) && rbound(&s0, v)
                == rbound(&s1, v) by {
                assert(s0.typ_at(v, u32::MAX) == s1.typ_at(v, u32::MAX));
                assert(s0.row_at(v, u32::MAX) == s1.row_at(v, u32::MAX));
            }
        }
        proof {
            assert(open@ == open0);
            assert(tys@ == s0.subst.pending());
            assert(rows@ == s0.row_subst.pending());
        }
        let mut stale: Vec<u32> = open;
        gather(&self.index, &tys, &mut stale);
        let ghost mid = stale@;
        gather(&self.index, &rows, &mut stale);
        let ghost all = stale@;
        let stale = once_each(stale);
        proof {
            assert forall|y: u32| open0.contains(y) implies stale@.contains(y) by {
                assert(mid.contains(y));
                assert(all.contains(y));
                assert(all.to_set().contains(y));
                assert(stale@.to_set().contains(y));
            }
            assert forall|x: u32, y: u32| (tys@.contains(x) && old(self).index.users_of(x).contains(y))
                || (rows@.contains(x) && old(self).index.users_of(x).contains(y)) implies stale@.contains(y) by {
                if tys@.contains(x) {
                    let j = choose|j: int| 0 <= j < tys@.len() && tys@[j] == x;
                    assert(mid.contains(y));
                    assert(all.contains(y));
                    assert(all.to_set().contains(y));
                }
                if rows@.contains(x) {
                    let j = choose|j: int| 0 <= j < rows@.len() && rows@[j] == x;
                    assert(all.contains(y));
                    assert(all.to_set().contains(y));
                }
            }
        }
        let ok = self.reindex(store, env, depths, &stale);
        if !ok {
            return false;
        }
        proof {
            assert(*store == s1);
            assert forall|s: u32| #[trigger] fresh(store, env, &self.index, s) by {
                if stale@.contains(s) {
                    let j = choose|j: int| 0 <= j < stale@.len() && stale@[j] == s;
                    assert(fresh(store, env, &self.index, stale@[j]));
                } else {
                    assert(self.index.vars_of(s) == old(self).index.vars_of(s));
                    assert(!open0.contains(s));
                    assert forall|x: u32| old(self).index.vars_of(s).contains(x) implies !s0.subst.pending().contains(
                        x,
                    ) && !s0.row_subst.pending().contains(x) by {
                        if s0.subst.pending().contains(x) {
                            assert(tys@.contains(x));
                            assert(old(self).index.users_of(x).contains(s));
                        }
                        if s0.row_subst.pending().contains(x) {
                            assert(rows@.contains(x));
                            assert(old(self).index.users_of(x).contains(s));
                        }
                    }
                    assert(fresh(&s0, env, &old(self).index, s));
                    lemma_fresh_congr(&s0, &s1, env, &old(self).index, s);
                }
            }
        }
        true
    }
}

/// Decides the presence variable `q` absent, which binds it to the constant that makes an entry
/// absent and nothing else. The checker's held-equation sweep calls this when the equations on
/// `q` can never hold together; which `q` it picks, and the unification that settles a presence
/// present, stay outside. Nothing else is bound, and `q` is bound to a constant, so what a type
/// ends in only shrinks (`lemma_shrink`).
pub fn decide_absent(store: &mut Store, q: TypeVar)
    requires
        old(store).wf(),
        old(store).now(),
        q < old(store).limit(),
    ensures
        final(store).wf(),
        final(store).now(),
        bound(old(store), q) is None,
        bound(final(store), q) == Some(Typ::Bool),
        mono(old(store), final(store)),
        forall|x: u32|
            nb(old(store), final(store), x) ==> x == q && decided(old(store), final(store), x),
{
    decide(store, q, Ty::Bool)
}

/// Decides the presence variable `q` present: [`decide_absent`] with the other constant.
pub fn decide_present(store: &mut Store, q: TypeVar)
    requires
        old(store).wf(),
        old(store).now(),
        q < old(store).limit(),
    ensures
        final(store).wf(),
        final(store).now(),
        bound(old(store), q) is None,
        bound(final(store), q) == Some(Typ::Unit),
        mono(old(store), final(store)),
        forall|x: u32|
            nb(old(store), final(store), x) ==> x == q && decided(old(store), final(store), x),
{
    decide(store, q, Ty::Unit)
}

fn decide(store: &mut Store, q: TypeVar, c: Ty)
    requires
        old(store).wf(),
        old(store).now(),
        q < old(store).limit(),
        c is Unit || c is Bool,
    ensures
        final(store).wf(),
        final(store).now(),
        bound(old(store), q) is None,
        bound(final(store), q) == Some(typ_of(c)),
        mono(old(store), final(store)),
        forall|x: u32|
            nb(old(store), final(store), x) ==> x == q && decided(old(store), final(store), x),
{
    let ghost s0 = *store;
    store.bind_ty(q, Rc::new(c));
    proof {
        store.lemma_row_at_follows_row_subst(&s0);
        s0.lemma_typ_at_some(q);
        assert forall|v: u32| #![trigger bound(store, v)]
            (bound(&s0, v) is Some ==> bound(store, v) == bound(&s0, v)) && (rbound(&s0, v) is Some
                ==> rbound(store, v) == rbound(&s0, v)) by {
            s0.lemma_typ_at_some(v);
            if bound(&s0, v) is Some {
                assert(v != q);
            }
        }
        assert forall|x: u32| nb(&s0, store, x) implies x == q && decided(&s0, store, x) by {
            if x != q {
                assert(bound(store, x) == bound(&s0, x));
            }
            assert(rbound(store, x) == rbound(&s0, x));
        }
    }
}

/// Makes the presence variable `q` another presence variable `r` of the same quantified set,
/// which binds `q` to `r` and nothing else. The checker's unification of two presences (the
/// sweep's `keep_field_type` and the settling of a held equation present) is this step when both
/// ends are variables a scheme quantifies; which pair it unifies stays outside. `snap` is the
/// store at the last sync and `qset` the variables the scheme quantifies: when every variable of
/// `qset` bound since `snap` was already settled, it still is after this binding, so the clause of
/// `owed` that `settled_in` states is kept (`r` is unbound in `snap` because it is unbound now and
/// bindings are never replaced). Binding `q` back to itself or round a circle stops in `bind_ty`.
#[allow(unused_variables)]
pub fn settle_present(
    store: &mut Store,
    q: TypeVar,
    r: TypeVar,
    snap: Ghost<Store>,
    qset: Ghost<Set<u32>>,
)
    requires
        old(store).wf(),
        old(store).now(),
        q < old(store).limit(),
        r < old(store).limit(),
        mono(&snap@, old(store)),
        qset@.contains(q),
        qset@.contains(r),
        bound(old(store), r) is None,
        rbound(old(store), q) is None,
    ensures
        final(store).wf(),
        final(store).now(),
        bound(old(store), q) is None,
        bound(final(store), q) == Some(Typ::Var(r)),
        mono(old(store), final(store)),
        mono(&snap@, final(store)),
        forall|x: u32|
            nb(old(store), final(store), x) ==> x == q && settled(
                old(store),
                final(store),
                x,
                qset@,
            ),
        settled_in(&snap@, old(store), qset@) ==> settled_in(&snap@, final(store), qset@),
{
    let ghost s0 = *store;
    store.bind_ty(q, Rc::new(Ty::Var(r)));
    proof {
        store.lemma_row_at_follows_row_subst(&s0);
        s0.lemma_typ_at_some(q);
        assert forall|v: u32| #![trigger bound(store, v)]
            (bound(&s0, v) is Some ==> bound(store, v) == bound(&s0, v)) && (rbound(&s0, v) is Some
                ==> rbound(store, v) == rbound(&s0, v)) by {
            s0.lemma_typ_at_some(v);
            if bound(&s0, v) is Some {
                assert(v != q);
            }
        }
        assert forall|x: u32| nb(&s0, store, x) implies x == q && settled(&s0, store, x, qset@) by {
            if x != q {
                assert(bound(store, x) == bound(&s0, x));
            }
            assert(rbound(store, x) == rbound(&s0, x));
        }
        assert(mono(&s0, store));
        assert(mono(&snap@, store)) by {
            assert forall|v: u32| (bound(&snap@, v) is Some ==> #[trigger] bound(store, v)
                == bound(&snap@, v)) && (rbound(&snap@, v) is Some ==> rbound(store, v)
                == rbound(&snap@, v)) by {
                assert(bound(&snap@, v) is Some ==> bound(&s0, v) == bound(&snap@, v));
                assert(rbound(&snap@, v) is Some ==> rbound(&s0, v) == rbound(&snap@, v));
            }
        }
        if settled_in(&snap@, &s0, qset@) {
            assert forall|x: u32| qset@.contains(x) && nb(&snap@, store, x) implies #[trigger] settled(
                &snap@,
                store,
                x,
                qset@,
            ) by {
                if x == q {
                    assert(bound(&snap@, q) is None);
                    assert(rbound(&snap@, q) is None);
                    assert(bound(&snap@, r) is None) by {
                        if bound(&snap@, r) is Some {
                            assert(bound(&s0, r) == bound(&snap@, r));
                        }
                    }
                } else {
                    assert(bound(store, x) == bound(&s0, x));
                    assert(rbound(store, x) == rbound(&s0, x));
                    assert(nb(&snap@, &s0, x));
                    assert(settled(&snap@, &s0, x, qset@));
                    if let Some(Typ::Var(w)) = bound(&s0, x) {
                        assert(bound(&snap@, w) is None);
                    }
                }
            }
        }
    }
}

} // verus!

#[allow(clippy::derivable_impls)]
impl Default for EnvTracker {
    fn default() -> Self {
        EnvTracker {
            index: EnvIndex::new(),
            open: Vec::new(),
            snap: Ghost::assume_new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::ty::{ABSENT, PLAIN, Row};
    use crate::unifier::Unifier;
    use std::sync::Arc;

    #[test]
    fn deciding_a_presence_absent_binds_it_to_the_absent_constant_and_nothing_else() {
        let mut store = Store::new();
        let q = store.take_id();
        let other = store.take_id();
        decide_absent(&mut store, q);
        assert_eq!(store.bound_ty(&q).map(|t| (**t).clone()), Some(ABSENT));
        assert!(store.bound_ty(&other).is_none());
        assert!(store.bound_row(&q).is_none());
    }

    #[test]
    fn settling_a_presence_binds_it_to_the_other_and_nothing_else() {
        let mut store = Store::new();
        let q = store.take_id();
        let r = store.take_id();
        let other = store.take_id();
        settle_present(&mut store, q, r, Ghost::assume_new(), Ghost::assume_new());
        assert_eq!(store.bound_ty(&q).map(|t| (**t).clone()), Some(Ty::Var(r)));
        assert!(store.bound_ty(&r).is_none());
        assert!(store.bound_ty(&other).is_none());
        assert!(store.bound_row(&q).is_none());
    }

    #[test]
    #[should_panic]
    fn settling_a_presence_onto_itself_is_refused() {
        let mut store = Store::new();
        let q = store.take_id();
        settle_present(&mut store, q, q, Ghost::assume_new(), Ghost::assume_new());
    }

    #[test]
    #[should_panic]
    fn settling_a_presence_round_a_circle_is_refused() {
        let mut store = Store::new();
        let q = store.take_id();
        let r = store.take_id();
        settle_present(&mut store, q, r, Ghost::assume_new(), Ghost::assume_new());
        settle_present(&mut store, r, q, Ghost::assume_new(), Ghost::assume_new());
    }

    #[test]
    fn a_quantified_variable_is_bound_to_a_constant_or_an_unbound_quantified_one() {
        let mut u = Unifier::default();
        let (q, r, s, t) = (u.fresh_id(), u.fresh_id(), u.fresh_id(), u.fresh_id());
        u.quantify(&[q, r, s, t]);
        u.bind_var(q, Ty::Var(r));
        u.bind_var(s, crate::types::ty::ABSENT);
        u.bind_var(t, crate::types::ty::PRESENT);
        assert_eq!(
            u.store.bound_ty(&q).map(|x| (**x).clone()),
            Some(Ty::Var(r))
        );
        assert!(u.store.bound_ty(&r).is_none());
    }

    #[test]
    #[should_panic(expected = "quantified")]
    fn a_quantified_variable_is_not_bound_to_a_variable_outside_the_scheme() {
        let mut u = Unifier::default();
        let (q, outside) = (u.fresh_id(), u.fresh_id());
        u.quantify(&[q]);
        u.bind_var(q, Ty::Var(outside));
    }

    #[test]
    #[should_panic(expected = "quantified")]
    fn a_quantified_variable_is_not_bound_to_a_type() {
        let mut u = Unifier::default();
        let q = u.fresh_id();
        u.quantify(&[q]);
        u.bind_var(q, Ty::Int);
    }

    #[test]
    fn a_variable_no_scheme_quantifies_any_more_binds_freely() {
        let mut u = Unifier::default();
        let q = u.fresh_id();
        u.quantify(&[q]);
        u.quantify(&[q]);
        u.unquantify(&[q]);
        u.unquantify(&[q]);
        u.bind_var(q, Ty::Int);
        assert_eq!(u.store.bound_ty(&q).map(|x| (**x).clone()), Some(Ty::Int));
    }

    #[test]
    fn a_type_that_ends_in_a_decided_presence_ends_in_less() {
        let mut u = Unifier::default();
        let q = u.fresh_id();
        let field = u.fresh_id();
        let rest = u.fresh_id();
        let ty = Ty::Record(Row::Maybe {
            label: "a".to_string(),
            pres: q,
            field: Arc::new(Ty::Var(field)),
            method: Arc::new(PLAIN),
            rest: Arc::new(Row::Var(rest)),
        });
        let mut before = BTreeSet::new();
        u.resolve(&ty).free_vars(&mut before);
        decide_absent(&mut u.store, q);
        let mut after = BTreeSet::new();
        u.resolve(&ty).free_vars(&mut after);
        assert_eq!(before, BTreeSet::from([q, field, rest]));
        assert_eq!(after, BTreeSet::from([rest]));
    }

    #[test]
    fn a_type_that_ends_in_a_presence_made_one_with_another_ends_in_the_other() {
        let mut u = Unifier::default();
        let q = u.fresh_id();
        let r = u.fresh_id();
        let first = u.fresh_id();
        let second = u.fresh_id();
        let present = |pres: TypeVar, field: TypeVar| Row::Maybe {
            label: "a".to_string(),
            pres,
            field: Arc::new(Ty::Var(field)),
            method: Arc::new(PLAIN),
            rest: Arc::new(Row::Empty),
        };
        let ty = Ty::Record(present(q, first));
        let mut before = BTreeSet::new();
        u.resolve(&ty).free_vars(&mut before);
        u.store.bind_ty(q, Rc::new(Ty::Var(r)));
        u.store.bind_ty(r, Rc::new(Ty::Var(second)));
        let mut after = BTreeSet::new();
        u.resolve(&ty).free_vars(&mut after);
        assert_eq!(before, BTreeSet::from([q, first]));
        assert_eq!(after, BTreeSet::from([second, first]));
    }
}
