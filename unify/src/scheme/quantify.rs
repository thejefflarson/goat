//! Generalization: the variables of a type that a scheme quantifies. Inside the `verus!` block,
//! verified by `proofs/verus/run.sh`.
//!
//! The checker decides which variables a type may not quantify (`Withheld`); this module collects
//! the free variables of the type, in the sense of `ftv` of the calculus, and proves that the
//! ones it returns are exactly those that the checker did not hold.

use crate::env::track::members;
use crate::free_vars::{BODIES_COMPARED, add_unbound};
use crate::scheme::inst::{same_body, share};
use crate::types::ty::{Row, Ty};
use std::collections::BTreeSet;
use std::sync::Arc;
use vstd::hash_map::HashMapWithView;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use crate::subst::model::{rw_of, typ_of, Rw, Typ};
#[cfg(verus_keep_ghost)]
use crate::plain::lemma_args_of;
#[cfg(verus_keep_ghost)]
use crate::subst::model::args_of;

/// The variables of `t` that no binder in `bound` binds: `ftv` of the calculus, with a recursive
/// type's binder bound in its body.
pub open spec fn fv_t(t: Typ, bound: Set<u32>) -> Set<u32>
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => if bound.contains(v) {
            Set::empty()
        } else {
            set![v]
        },
        Typ::Func(xs, r) => fv_args(t, bound, xs.len()).union(fv_t(*r, bound)),
        Typ::Record(r) => fv_r(r, bound),
        Typ::Variant(r) => fv_r(r, bound),
        Typ::Rec(b, body) => fv_t(*body, bound.insert(b)),
        _ => Set::empty(),
    }
}

/// The free variables of the first `n` arguments of the function type `t`.
pub open spec fn fv_args(t: Typ, bound: Set<u32>, n: nat) -> Set<u32>
    decreases t, 0nat, n,
{
    match t {
        Typ::Func(xs, _) => if n == 0 || n > xs.len() {
            Set::empty()
        } else {
            fv_args(t, bound, (n - 1) as nat).union(fv_t(xs[(n - 1) as int], bound))
        },
        _ => Set::empty(),
    }
}

pub open spec fn fv_r(r: Rw, bound: Set<u32>) -> Set<u32>
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Empty => Set::empty(),
        Rw::Var(v) => if bound.contains(v) {
            Set::empty()
        } else {
            set![v]
        },
        Rw::Ext(_, t, m, rest) => fv_t(*t, bound).union(fv_t(*m, bound)).union(
            fv_r(*rest, bound),
        ),
        Rw::Maybe(_, p, t, m, rest) => fv_t(*p, bound).union(fv_t(*t, bound)).union(
            fv_t(*m, bound),
        ).union(fv_r(*rest, bound)),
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

/// Binding more variables takes just those out of the free ones.
proof fn lemma_fv_t_without(t: Typ, bound: Set<u32>, more: Set<u32>)
    ensures
        fv_t(t, bound.union(more)) =~= fv_t(t, bound).difference(more),
    decreases t, 1nat, 0nat,
{
    reveal_with_fuel(fv_t, 2);
    match t {
        Typ::Func(xs, r) => {
            lemma_fv_args_without(t, bound, more, xs.len());
            lemma_fv_t_without(*r, bound, more);
        },
        Typ::Record(r) => lemma_fv_r_without(r, bound, more),
        Typ::Variant(r) => lemma_fv_r_without(r, bound, more),
        Typ::Rec(b, body) => {
            assert(bound.union(more).insert(b) =~= bound.insert(b).union(more.remove(b)));
            assert(bound.insert(b).insert(b) =~= bound.insert(b));
            lemma_fv_t_without(*body, bound.insert(b), more.remove(b));
            lemma_fv_t_binds(*body, bound.insert(b), b);
        },
        _ => {},
    }
}

proof fn lemma_fv_args_without(t: Typ, bound: Set<u32>, more: Set<u32>, n: nat)
    ensures
        fv_args(t, bound.union(more), n) =~= fv_args(t, bound, n).difference(more),
    decreases t, 0nat, n,
{
    reveal_with_fuel(fv_args, 2);
    match t {
        Typ::Func(xs, _) => if 0 < n <= xs.len() {
            lemma_fv_args_without(t, bound, more, (n - 1) as nat);
            lemma_fv_t_without(xs[(n - 1) as int], bound, more);
        },
        _ => {},
    }
}

proof fn lemma_fv_r_without(r: Rw, bound: Set<u32>, more: Set<u32>)
    ensures
        fv_r(r, bound.union(more)) =~= fv_r(r, bound).difference(more),
    decreases r, 1nat, 0nat,
{
    reveal_with_fuel(fv_r, 2);
    match r {
        Rw::Var(v) => {},
        Rw::Ext(_, t, m, rest) => {
            lemma_fv_t_without(*t, bound, more);
            lemma_fv_t_without(*m, bound, more);
            lemma_fv_r_without(*rest, bound, more);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            lemma_fv_t_without(*p, bound, more);
            lemma_fv_t_without(*t, bound, more);
            lemma_fv_t_without(*m, bound, more);
            lemma_fv_r_without(*rest, bound, more);
        },
        _ => {},
    }
}

/// A bound variable is never free.
proof fn lemma_fv_t_binds(t: Typ, bound: Set<u32>, v: u32)
    requires
        bound.contains(v),
    ensures
        !fv_t(t, bound).contains(v),
    decreases t, 1nat, 0nat,
{
    reveal_with_fuel(fv_t, 2);
    match t {
        Typ::Func(xs, r) => {
            lemma_fv_args_binds(t, bound, v, xs.len());
            lemma_fv_t_binds(*r, bound, v);
        },
        Typ::Record(r) => lemma_fv_r_binds(r, bound, v),
        Typ::Variant(r) => lemma_fv_r_binds(r, bound, v),
        Typ::Rec(b, body) => lemma_fv_t_binds(*body, bound.insert(b), v),
        _ => {},
    }
}

proof fn lemma_fv_args_binds(t: Typ, bound: Set<u32>, v: u32, n: nat)
    requires
        bound.contains(v),
    ensures
        !fv_args(t, bound, n).contains(v),
    decreases t, 0nat, n,
{
    reveal_with_fuel(fv_args, 2);
    match t {
        Typ::Func(xs, _) => if 0 < n <= xs.len() {
            lemma_fv_args_binds(t, bound, v, (n - 1) as nat);
            lemma_fv_t_binds(xs[(n - 1) as int], bound, v);
        },
        _ => {},
    }
}

proof fn lemma_fv_r_binds(r: Rw, bound: Set<u32>, v: u32)
    requires
        bound.contains(v),
    ensures
        !fv_r(r, bound).contains(v),
    decreases r, 1nat, 0nat,
{
    reveal_with_fuel(fv_r, 2);
    match r {
        Rw::Ext(_, t, m, rest) => {
            lemma_fv_t_binds(*t, bound, v);
            lemma_fv_t_binds(*m, bound, v);
            lemma_fv_r_binds(*rest, bound, v);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            lemma_fv_t_binds(*p, bound, v);
            lemma_fv_t_binds(*t, bound, v);
            lemma_fv_t_binds(*m, bound, v);
            lemma_fv_r_binds(*rest, bound, v);
        },
        _ => {},
    }
}

/// The variables of `s` that the checker does not hold.
pub open spec fn unheld<H: Withheld>(h: &H, s: Set<u32>) -> Set<u32> {
    s.filter(|v: u32| !h.holds(v))
}

/// The checker's reasons for not quantifying a variable: it stands for a literal, the
/// environment or a receiver mentions it, and so on. An answer never changes.
pub trait Withheld {
    spec fn holds(&self, v: u32) -> bool;

    fn is_withheld(&mut self, v: u32) -> (r: bool)
        ensures
            r == old(self).holds(v),
            forall|w: u32| #[trigger] final(self).holds(w) == old(self).holds(w),
    ;
}

/// An empty set.
#[verifier::external_body]
fn new_set() -> (s: BTreeSet<u32>)
    ensures
        s@ == Set::<u32>::empty(),
{
    BTreeSet::new()
}

/// Adds `v` to the set.
#[verifier::external_body]
fn add(out: &mut BTreeSet<u32>, v: u32)
    ensures
        final(out)@ == old(out)@.insert(v),
{
    out.insert(v);
}

fn is_bound(bound: &[u32], v: u32) -> (r: bool)
    ensures
        r == bound@.to_set().contains(v),
{
    let mut i: usize = 0;
    while i < bound.len()
        invariant
            i <= bound@.len(),
            forall|j: int| 0 <= j < i ==> bound@[j] != v,
        decreases bound.len() - i,
    {
        if bound[i] == v {
            proof {
                assert(bound@.contains(v));
            }
            return true;
        }
        i += 1;
    }
    proof {
        assert(!bound@.contains(v));
    }
    false
}

proof fn lemma_push_to_set(s: Seq<u32>, b: u32)
    ensures
        s.push(b).to_set() =~= s.to_set().insert(b),
{
    assert forall|x: u32| s.push(b).to_set().contains(x) <==> s.to_set().insert(b).contains(x) by {
        if x == b {
            assert(s.push(b)[s.len() as int] == b);
        } else {
            if s.push(b).contains(x) {
                let i = choose|i: int| 0 <= i < s.push(b).len() && s.push(b)[i] == x;
                assert(i < s.len());
                assert(s[i] == x);
            }
            if s.contains(x) {
                let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
                assert(s.push(b)[i] == x);
            }
        }
    }
}

proof fn lemma_unheld_union<H: Withheld>(h: &H, a: Set<u32>, b: Set<u32>)
    ensures
        unheld(h, a.union(b)) =~= unheld(h, a).union(unheld(h, b)),
{
}

proof fn lemma_unheld_same<H: Withheld>(h: &H, g: &H, s: Set<u32>)
    requires
        forall|w: u32| #[trigger] h.holds(w) == g.holds(w),
    ensures
        unheld(h, s) =~= unheld(g, s),
{
}

/// Whether `a` and `b` list the same binders.
pub(crate) fn same_binders(a: &[u32], b: &[u32]) -> (r: bool)
    ensures
        r ==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

pub(crate) fn copy_binders(bound: &[u32]) -> (r: Vec<u32>)
    ensures
        r@ == bound@,
{
    let mut r: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < bound.len()
        invariant
            i <= bound@.len(),
            r@ == bound@.take(i as int),
        decreases bound.len() - i,
    {
        r.push(bound[i]);
        i += 1;
        assert(bound@.take(i as int) =~= bound@.take(i - 1).push(bound@[i - 1]));
    }
    assert(bound@.take(i as int) =~= bound@);
    r
}

/// Adds to `out` the variables of `t` that no binder of `bound` binds and the checker does not
/// hold.
pub fn quantify_ty<H: Withheld>(t: &Ty, bound: &mut Vec<u32>, h: &mut H, out: &mut BTreeSet<u32>)
    ensures
        final(bound)@ == old(bound)@,
        forall|w: u32| #[trigger] final(h).holds(w) == old(h).holds(w),
        final(out)@ == old(out)@.union(unheld(old(h), fv_t(typ_of(*t), old(bound)@.to_set()))),
{
    let mut read = Read::new();
    let mut free = new_set();
    free_vars_of(t, bound, &mut free, &mut read);
    proof {
        assert(free@ =~= fv_t(typ_of(*t), old(bound)@.to_set()));
    }
    add_unheld(&free, h, out);
}

/// Adds to `out` the members of `vars` that the checker does not hold.
fn add_unheld<H: Withheld>(vars: &BTreeSet<u32>, h: &mut H, out: &mut BTreeSet<u32>)
    ensures
        forall|w: u32| #[trigger] final(h).holds(w) == old(h).holds(w),
        final(out)@ == old(out)@.union(unheld(old(h), vars@)),
{
    let list = members(vars);
    let ghost h0 = *h;
    let mut i: usize = 0;
    assert(out@ =~= old(out)@.union(unheld(&h0, list@.take(0).to_set())));
    while i < list.len()
        invariant
            i <= list@.len(),
            h0 == *old(h),
            forall|w: u32| #[trigger] h.holds(w) == h0.holds(w),
            out@ == old(out)@.union(unheld(&h0, list@.take(i as int).to_set())),
        decreases list.len() - i,
    {
        let v = list[i];
        proof {
            assert(list@.take(i + 1) =~= list@.take(i as int).push(v));
            lemma_push_to_set(list@.take(i as int), v);
        }
        if !h.is_withheld(v) {
            add(out, v);
        }
        i += 1;
        proof {
            assert(out@ =~= old(out)@.union(unheld(&h0, list@.take(i as int).to_set())));
        }
    }
    proof {
        assert(list@.take(list@.len() as int) =~= list@);
    }
}

/// A recursive body and the variables free in it.
struct Body {
    body: Arc<Ty>,
    free: Vec<u32>,
    older: Option<usize>,
}

/// The bodies read so far. `latest` only says where in `done` to look for one.
struct Read {
    latest: HashMapWithView<u32, usize>,
    done: Vec<Body>,
}

impl Read {
    spec fn wf(&self) -> bool {
        &&& self.latest.well_formed()
        &&& forall|i: int|
            0 <= i < self.done@.len() ==> (#[trigger] self.done@[i]).free@.to_set() == fv_t(
                typ_of(*self.done@[i].body),
                Set::empty(),
            )
    }

    fn new() -> (r: Self)
        ensures
            r.wf(),
    {
        broadcast use vstd::std_specs::hash::group_hash_axioms;

        Read { latest: HashMapWithView::new(), done: Vec::new() }
    }

    /// Where `body` is in `done`, among the latest bodies of its binder.
    fn find(&self, binder: u32, body: &Arc<Ty>) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            r is Some ==> r->Some_0 < self.done@.len() && typ_of(
                *self.done@[r->Some_0 as int].body,
            ) == tof(&**body),
    {
        broadcast use vstd::std_specs::hash::group_hash_axioms;

        let mut at: Option<usize> = self.latest.get(&binder).copied();
        let mut below = self.done.len();
        let mut left = BODIES_COMPARED;
        while let Some(i) = at
            invariant
                below <= self.done@.len(),
            decreases below,
        {
            if i >= below || left == 0 {
                return None;
            }
            let w = &self.done[i];
            if same_body(&w.body, body) {
                return Some(i);
            }
            below = i;
            left -= 1;
            at = w.older;
        }
        None
    }
}

/// Adds to `out` the variables of `t` that no binder of `bound` binds. A recursive body is read
/// with nothing bound, so that one reading of it serves under every order of binders.
fn free_vars_of(t: &Ty, bound: &mut Vec<u32>, out: &mut BTreeSet<u32>, read: &mut Read)
    requires
        old(read).wf(),
    ensures
        final(read).wf(),
        final(bound)@ == old(bound)@,
        final(out)@ == old(out)@.union(fv_t(typ_of(*t), old(bound)@.to_set())),
    decreases *t,
{
    proof {
        reveal_with_fuel(fv_t, 2);
    }
    match t {
        Ty::Var(v) => {
            if !is_bound(bound, *v) {
                add(out, *v);
            }
            proof {
                assert(out@ =~= old(out)@.union(fv_t(typ_of(*t), bound@.to_set())));
            }
        },
        Ty::Func(args, ret) => {
            let ghost tt = typ_of(*t);
            let ghost set0 = bound@.to_set();
            proof {
                lemma_args_of(*t, args@.len());
                assert(tt == Typ::Func(args_of(*t, args@.len()), Box::new(tof(&**ret))));
            }
            let mut i: usize = 0;
            assert forall|j: int| 0 <= j < args@.len() implies decreases_to!(*t => args@[j]) by {}
            while i < args.len()
                invariant
                    i <= args.len(),
                    read.wf(),
                    bound@ == old(bound)@,
                    set0 == old(bound)@.to_set(),
                    tt == typ_of(*t),
                    out@ == old(out)@.union(fv_args(tt, set0, i as nat)),
                    forall|j: int| 0 <= j < args@.len() ==> decreases_to!(*t => args@[j]),
                    t is Func,
                    args_of(*t, args@.len()).len() == args@.len(),
                    args == t->Func_0,
                    tt == Typ::Func(args_of(*t, args@.len()), Box::new(tof(&**ret))),
                    forall|j: int|
                        0 <= j < args@.len() ==> #[trigger] args_of(*t, args@.len())[j] == typ_of(
                            args@[j],
                        ),
                decreases args.len() - i,
            {
                proof {
                    assert(tt->Func_0 == args_of(*t, args@.len()));
                    assert(i + 1 <= tt->Func_0.len());
                    assert(fv_args(tt, set0, (i + 1) as nat) == fv_args(tt, set0, i as nat).union(
                        fv_t(typ_of(args@[i as int]), set0),
                    ));
                }
                free_vars_of(&args[i], bound, out, read);
                i += 1;
                proof {
                    assert(out@ =~= old(out)@.union(fv_args(tt, set0, i as nat)));
                }
            }
            free_vars_of(ret, bound, out, read);
            proof {
                assert(fv_t(tt, set0) == fv_args(tt, set0, args@.len() as nat).union(
                    fv_t(tof(&**ret), set0),
                ));
                assert(out@ =~= old(out)@.union(fv_t(tt, set0)));
            }
        },
        Ty::Record(row) => {
            free_vars_of_row(row, bound, out, read);
        },
        Ty::Variant(row) => {
            free_vars_of_row(row, bound, out, read);
        },
        Ty::Rec(b, body) => {
            broadcast use vstd::std_specs::hash::group_hash_axioms;

            let ghost set0 = bound@.to_set();
            bound.push(*b);
            proof {
                lemma_push_to_set(old(bound)@, *b);
                lemma_fv_t_without(tof(&**body), Set::empty(), bound@.to_set());
                assert(Set::<u32>::empty().union(bound@.to_set()) =~= bound@.to_set());
            }
            match read.find(*b, body) {
                Some(i) => {
                    add_unbound(&read.done[i].free, bound, out);
                },
                None => {
                    let mut none: Vec<u32> = Vec::new();
                    let mut own = new_set();
                    assert(none@.to_set() =~= Set::<u32>::empty());
                    free_vars_of(body, &mut none, &mut own, read);
                    let free = members(&own);
                    proof {
                        assert(free@.to_set() =~= fv_t(tof(&**body), Set::empty()));
                    }
                    add_unbound(&free, bound, out);
                    let older = read.latest.get(b).copied();
                    let at = read.done.len();
                    let ghost before = read.done@;
                    read.done.push(Body { body: share(body), free, older });
                    read.latest.insert(*b, at);
                    proof {
                        assert forall|i: int| 0 <= i < read.done@.len() implies (
                        #[trigger] read.done@[i]).free@.to_set() == fv_t(
                            typ_of(*read.done@[i].body),
                            Set::empty(),
                        ) by {
                            if i < before.len() {
                                assert(read.done@[i] == before[i]);
                            }
                        }
                    }
                },
            }
            proof {
                assert(out@ =~= old(out)@.union(fv_t(tof(&**body), bound@.to_set())));
            }
            bound.pop();
            proof {
                assert(bound@ =~= old(bound)@);
            }
        },
        _ => {
            proof {
                assert(out@ =~= old(out)@.union(fv_t(typ_of(*t), bound@.to_set())));
            }
        },
    }
}

/// [`free_vars_of`] for a row.
fn free_vars_of_row(r: &Row, bound: &mut Vec<u32>, out: &mut BTreeSet<u32>, read: &mut Read)
    requires
        old(read).wf(),
    ensures
        final(read).wf(),
        final(bound)@ == old(bound)@,
        final(out)@ == old(out)@.union(fv_r(rw_of(*r), old(bound)@.to_set())),
    decreases *r,
{
    proof {
        reveal_with_fuel(fv_r, 2);
        reveal_with_fuel(fv_t, 2);
    }
    match r {
        Row::Empty => {
            proof {
                assert(out@ =~= old(out)@.union(fv_r(rw_of(*r), bound@.to_set())));
            }
        },
        Row::Var(v) => {
            if !is_bound(bound, *v) {
                add(out, *v);
            }
            proof {
                assert(out@ =~= old(out)@.union(fv_r(rw_of(*r), bound@.to_set())));
            }
        },
        Row::Extend { field, method, rest, .. } => {
            free_vars_of(field, bound, out, read);
            free_vars_of(method, bound, out, read);
            free_vars_of_row(rest, bound, out, read);
            proof {
                assert(out@ =~= old(out)@.union(fv_r(rw_of(*r), bound@.to_set())));
            }
        },
        Row::Maybe { pres, field, method, rest, .. } => {
            if !is_bound(bound, *pres) {
                add(out, *pres);
            }
            free_vars_of(field, bound, out, read);
            free_vars_of(method, bound, out, read);
            free_vars_of_row(rest, bound, out, read);
            proof {
                assert(out@ =~= old(out)@.union(fv_r(rw_of(*r), bound@.to_set())));
            }
        },
    }
}

/// The free variables of the first `n` of the member types `ts`.
pub open spec fn fv_members(ts: Seq<Typ>, n: nat) -> Set<u32>
    decreases n,
{
    if n == 0 || n > ts.len() {
        Set::empty()
    } else {
        fv_members(ts, (n - 1) as nat).union(fv_t(ts[(n - 1) as int], Set::empty()))
    }
}

/// The record of a recursive group's members, as `group_row` of the calculus builds it: each member
/// under its label, with a plain flag.
pub open spec fn members_row(ls: Seq<Seq<char>>, ts: Seq<Typ>) -> Rw
    decreases ts.len(),
{
    if ts.len() == 0 || ls.len() != ts.len() {
        Rw::Empty
    } else {
        Rw::Ext(ls[0], Box::new(ts[0]), Box::new(Typ::Str), Box::new(members_row(ls.skip(1), ts.skip(1))))
    }
}

/// Quantifying the group's record quantifies what quantifying each member does: the free variables
/// of `members_row` are those of the members.
pub proof fn lemma_members_row(ls: Seq<Seq<char>>, ts: Seq<Typ>)
    requires
        ls.len() == ts.len(),
    ensures
        fv_r(members_row(ls, ts), Set::empty()) =~= fv_members(ts, ts.len()),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let rest_l = ls.skip(1);
        let rest_t = ts.skip(1);
        lemma_members_row(rest_l, rest_t);
        reveal_with_fuel(fv_r, 2);
        reveal_with_fuel(fv_t, 2);
        lemma_members_split(ts, ts.len());
    }
}

/// The first member's variables, then the rest's.
proof fn lemma_members_split(ts: Seq<Typ>, n: nat)
    requires
        0 < n <= ts.len(),
    ensures
        fv_members(ts, n) =~= fv_t(ts[0], Set::empty()).union(fv_members(ts.skip(1), (n - 1) as nat)),
    decreases n,
{
    if n > 1 {
        lemma_members_split(ts, (n - 1) as nat);
        assert(ts.skip(1)[(n - 2) as int] == ts[(n - 1) as int]);
    } else {
        assert(fv_members(ts, 0) == Set::<u32>::empty());
        assert(fv_members(ts, 1) =~= fv_t(ts[0], Set::empty()));
    }
}

/// [`quantify_ty`] for each member of a group against one answer to `Withheld`: member `i`'s set is
/// the variables of its type that the checker does not hold, the same predicate for every member,
/// so no member's generalization depends on the order the members are taken in.
pub fn quantify_group<H: Withheld>(tys: &[Ty], h: &mut H) -> (out: Vec<BTreeSet<u32>>)
    ensures
        out@.len() == tys@.len(),
        forall|w: u32| #[trigger] final(h).holds(w) == old(h).holds(w),
        forall|i: int|
            0 <= i < tys@.len() ==> #[trigger] out@[i]@ =~= unheld(
                old(h),
                fv_t(typ_of(tys@[i]), Set::empty()),
            ),
{
    let ghost h0 = *h;
    let mut out: Vec<BTreeSet<u32>> = Vec::new();
    let mut i: usize = 0;
    while i < tys.len()
        invariant
            i <= tys.len(),
            out@.len() == i,
            h0 == *old(h),
            forall|w: u32| #[trigger] h.holds(w) == h0.holds(w),
            forall|j: int|
                0 <= j < i ==> #[trigger] out@[j]@ =~= unheld(
                    &h0,
                    fv_t(typ_of(tys@[j]), Set::empty()),
                ),
        decreases tys.len() - i,
    {
        let mut vars = new_set();
        let ghost before = *h;
        let ghost v0 = vars@;
        let mut bound: Vec<u32> = Vec::new();
        assert(bound@.to_set() =~= Set::<u32>::empty());
        quantify_ty(&tys[i], &mut bound, h, &mut vars);
        proof {
            lemma_unheld_same(&before, &h0, fv_t(typ_of(tys@[i as int]), Set::empty()));
            assert(vars@ == v0.union(unheld(&before, fv_t(typ_of(tys@[i as int]), Set::empty()))));
            assert(unheld(&before, fv_t(typ_of(tys@[i as int]), Set::empty())) =~= unheld(&h0, fv_t(typ_of(tys@[i as int]), Set::empty())));
            assert(vars@ =~= unheld(&h0, fv_t(typ_of(tys@[i as int]), Set::empty())));
        }
        out.push(vars);
        i += 1;
    }
    out
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::entry;
    use crate::types::ty::PLAIN;
    use std::collections::HashSet;

    struct Hold(HashSet<u32>);

    impl Withheld for Hold {
        fn is_withheld(&mut self, v: u32) -> bool {
            self.0.contains(&v)
        }
    }

    fn quantified(ty: &Ty, held: &[u32]) -> BTreeSet<u32> {
        let mut out = BTreeSet::new();
        quantify_ty(
            ty,
            &mut Vec::new(),
            &mut Hold(held.iter().copied().collect()),
            &mut out,
        );
        out
    }

    fn sample() -> Ty {
        Ty::Func(
            vec![
                Ty::Var(1),
                Ty::Record(entry(
                    "a",
                    Ty::Var(2),
                    Row::Maybe {
                        label: "b".to_string(),
                        pres: 3,
                        field: Arc::new(Ty::Var(4)),
                        method: Arc::new(PLAIN),
                        rest: Arc::new(Row::Var(5)),
                    },
                )),
            ],
            Arc::new(Ty::Rec(
                6,
                Arc::new(Ty::Variant(entry("n", Ty::Var(6), Row::Var(7)))),
            )),
        )
    }

    #[test]
    fn with_nothing_withheld_the_free_variables_are_quantified() {
        let ty = sample();
        let mut free = BTreeSet::new();
        ty.free_vars(&mut free);
        assert_eq!(quantified(&ty, &[]), free);
        assert_eq!(free, BTreeSet::from([1, 2, 3, 4, 5, 7]));
    }

    #[test]
    fn a_withheld_variable_is_left_out_and_a_binder_is_never_free() {
        assert_eq!(
            quantified(&sample(), &[2, 5, 6]),
            BTreeSet::from([1, 3, 4, 7])
        );
    }

    #[test]
    fn a_binder_shadows_only_inside_its_body() {
        let ty = Ty::Func(vec![Ty::Var(6)], Arc::new(Ty::Rec(6, Arc::new(Ty::Var(6)))));
        assert_eq!(quantified(&ty, &[]), BTreeSet::from([6]));
    }

    #[test]
    fn a_shared_body_is_read_again_under_another_binder() {
        let body = Arc::new(Ty::Func(vec![Ty::Var(1)], Arc::new(Ty::Var(2))));
        let under_one = Ty::Rec(1, body.clone());
        let ty = Ty::Func(vec![under_one], Arc::new(Ty::Rec(2, body)));
        assert_eq!(quantified(&ty, &[]), BTreeSet::from([1, 2]));
    }

    #[test]
    fn a_group_quantifies_each_member_against_the_same_held_set() {
        let members = [
            Ty::Func(vec![Ty::Var(1)], Arc::new(Ty::Var(2))),
            Ty::Func(vec![Ty::Var(2)], Arc::new(Ty::Var(3))),
        ];
        let out = quantify_group(&members, &mut Hold(HashSet::from([2])));
        assert_eq!(out, [BTreeSet::from([1]), BTreeSet::from([3])]);
    }
}
