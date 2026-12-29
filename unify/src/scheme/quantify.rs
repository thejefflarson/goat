//! Generalization: the variables of a type that a scheme quantifies. Inside the `verus!` block,
//! verified by `proofs/verus/run.sh`.
//!
//! The checker decides which variables a type may not quantify (`Withheld`); this module collects
//! the free variables of the type, in the sense of `ftv` of the calculus, and proves that the
//! ones it returns are exactly those that the checker did not hold.

use crate::scheme::inst::{same_body, share};
use crate::types::ty::{Row, Ty};
use std::collections::BTreeSet;
use std::sync::Arc;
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

/// More binders leave no more variables free.
proof fn lemma_fv_t_antitone(t: Typ, few: Set<u32>, many: Set<u32>)
    requires
        few.subset_of(many),
    ensures
        fv_t(t, many).subset_of(fv_t(t, few)),
    decreases t, 1nat, 0nat,
{
    reveal_with_fuel(fv_t, 2);
    match t {
        Typ::Func(xs, r) => {
            lemma_fv_args_antitone(t, few, many, xs.len());
            lemma_fv_t_antitone(*r, few, many);
        },
        Typ::Record(r) => lemma_fv_r_antitone(r, few, many),
        Typ::Variant(r) => lemma_fv_r_antitone(r, few, many),
        Typ::Rec(b, body) => lemma_fv_t_antitone(*body, few.insert(b), many.insert(b)),
        _ => {},
    }
}

proof fn lemma_fv_args_antitone(t: Typ, few: Set<u32>, many: Set<u32>, n: nat)
    requires
        few.subset_of(many),
    ensures
        fv_args(t, many, n).subset_of(fv_args(t, few, n)),
    decreases t, 0nat, n,
{
    reveal_with_fuel(fv_args, 2);
    match t {
        Typ::Func(xs, _) => if 0 < n <= xs.len() {
            lemma_fv_args_antitone(t, few, many, (n - 1) as nat);
            lemma_fv_t_antitone(xs[(n - 1) as int], few, many);
        },
        _ => {},
    }
}

proof fn lemma_fv_r_antitone(r: Rw, few: Set<u32>, many: Set<u32>)
    requires
        few.subset_of(many),
    ensures
        fv_r(r, many).subset_of(fv_r(r, few)),
    decreases r, 1nat, 0nat,
{
    reveal_with_fuel(fv_r, 2);
    match r {
        Rw::Ext(_, t, m, rest) => {
            lemma_fv_t_antitone(*t, few, many);
            lemma_fv_t_antitone(*m, few, many);
            lemma_fv_r_antitone(*rest, few, many);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            lemma_fv_t_antitone(*p, few, many);
            lemma_fv_t_antitone(*t, few, many);
            lemma_fv_t_antitone(*m, few, many);
            lemma_fv_r_antitone(*rest, few, many);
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

proof fn lemma_var_case<H: Withheld>(
    h: &H,
    bound: Set<u32>,
    v: u32,
    out0: Set<u32>,
    out1: Set<u32>,
    held: bool,
)
    requires
        !bound.contains(v) ==> held == h.holds(v),
        out1 == if !bound.contains(v) && !held {
            out0.insert(v)
        } else {
            out0
        },
    ensures
        out1 =~= out0.union(unheld(h, if bound.contains(v) {
            Set::empty()
        } else {
            set![v]
        })),
{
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

/// Adds to `out` the variables of `t` that no binder of `bound` binds and the checker does not
/// hold.
pub fn quantify_ty<H: Withheld>(t: &Ty, bound: &mut Vec<u32>, h: &mut H, out: &mut BTreeSet<u32>)
    ensures
        final(bound)@ == old(bound)@,
        forall|w: u32| #[trigger] final(h).holds(w) == old(h).holds(w),
        final(out)@ == old(out)@.union(unheld(old(h), fv_t(typ_of(*t), old(bound)@.to_set()))),
{
    let mut done: Vec<(Arc<Ty>, Vec<u32>)> = Vec::new();
    quantify_ty_in(t, bound, h, out, &mut done)
}

/// Whether `out` holds what each body of `done` adds under the binders beside it.
pub open spec fn added_all<H: Withheld>(h: &H, done: Seq<(Arc<Ty>, Vec<u32>)>, out: Set<u32>) -> bool {
    forall|i: int|
        0 <= i < done.len() ==> unheld(
            h,
            fv_t(typ_of(*(#[trigger] done[i]).0), done[i].1@.to_set()),
        ).subset_of(out)
}

/// `added_all` holds of a larger set, and of a checker that holds the same variables.
proof fn lemma_added_all_mono<H: Withheld>(
    h: &H,
    g: &H,
    done: Seq<(Arc<Ty>, Vec<u32>)>,
    a: Set<u32>,
    b: Set<u32>,
)
    requires
        added_all(h, done, a),
        a.subset_of(b),
        forall|w: u32| #[trigger] h.holds(w) == g.holds(w),
    ensures
        added_all(g, done, b),
{
    assert forall|i: int| 0 <= i < done.len() implies unheld(
        g,
        fv_t(typ_of(*(#[trigger] done[i]).0), done[i].1@.to_set()),
    ).subset_of(b) by {
        lemma_unheld_same(h, g, fv_t(typ_of(*done[i].0), done[i].1@.to_set()));
    }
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

/// Whether every binder of `few` is one of `many`.
fn all_within(few: &[u32], many: &[u32]) -> (r: bool)
    ensures
        r ==> few@.to_set().subset_of(many@.to_set()),
{
    let mut i: usize = 0;
    while i < few.len()
        invariant
            i <= few@.len(),
            forall|j: int| 0 <= j < i ==> many@.to_set().contains(#[trigger] few@[j]),
        decreases few.len() - i,
    {
        if !is_bound(many, few[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `body` has been added to `out` under binders that are all in `bound`, which adds
/// everything it would add under `bound`. Bodies that mention one another are reached through
/// factorially many orders of binders, so matching the order would not do.
fn is_added<H: Withheld>(
    done: &[(Arc<Ty>, Vec<u32>)],
    body: &Arc<Ty>,
    bound: &[u32],
    Ghost(h): Ghost<&H>,
    Ghost(out): Ghost<Set<u32>>,
) -> (r: bool)
    requires
        added_all(h, done@, out),
    ensures
        r ==> unheld(h, fv_t(typ_of(**body), bound@.to_set())).subset_of(out),
{
    let mut i: usize = 0;
    while i < done.len()
        invariant
            i <= done@.len(),
            added_all(h, done@, out),
        decreases done.len() - i,
    {
        if same_body(&done[i].0, body) && all_within(&done[i].1, bound) {
            proof {
                let under = done@[i as int].1@.to_set();
                let t = tof(&*done@[i as int].0);
                lemma_fv_t_antitone(t, under, bound@.to_set());
                assert(unheld(h, fv_t(t, bound@.to_set())).subset_of(unheld(h, fv_t(t, under))));
            }
            return true;
        }
        i += 1;
    }
    false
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

/// [`quantify_ty`], adding a recursive body once however often it is mentioned.
fn quantify_ty_in<H: Withheld>(
    t: &Ty,
    bound: &mut Vec<u32>,
    h: &mut H,
    out: &mut BTreeSet<u32>,
    done: &mut Vec<(Arc<Ty>, Vec<u32>)>,
)
    requires
        added_all(old(h), old(done)@, old(out)@),
    ensures
        added_all(final(h), final(done)@, final(out)@),
        final(bound)@ == old(bound)@,
        forall|w: u32| #[trigger] final(h).holds(w) == old(h).holds(w),
        final(out)@ == old(out)@.union(unheld(old(h), fv_t(typ_of(*t), old(bound)@.to_set()))),
    decreases *t,
{
    match t {
        Ty::Var(v) => {
            let ghost out0 = out@;
            let ghost h0 = *h;
            let b = is_bound(bound, *v);
            let held = !b && h.is_withheld(*v);
            if !b && !held {
                add(out, *v);
            }
            proof {
                reveal_with_fuel(fv_t, 2);
                assert(!bound@.to_set().contains(*v) ==> held == h0.holds(*v));
                assert(!b && !held ==> out@ == out0.insert(*v));
                assert(b || held ==> out@ == out0);
                lemma_var_case(&h0, bound@.to_set(), *v, out0, out@, held);
                lemma_added_all_mono(&h0, h, done@, out0, out@);
            }
        },
        Ty::Func(args, ret) => {
            let ghost tt = typ_of(*t);
            let ghost set0 = bound@.to_set();
            let ghost h0 = *h;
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
                    bound@ == old(bound)@,
                    added_all(h, done@, out@),
                    set0 == old(bound)@.to_set(),
                    tt == typ_of(*t),
                    h0 == *old(h),
                    forall|w: u32| #[trigger] h.holds(w) == h0.holds(w),
                    out@ == old(out)@.union(unheld(&h0, fv_args(tt, set0, i as nat))),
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
                    lemma_unheld_union(&h0, fv_args(tt, set0, i as nat), fv_t(typ_of(args@[i as int]), set0));
                }
                quantify_ty_in(&args[i], bound, h, out, done);
                i += 1;
            }
            quantify_ty_in(ret, bound, h, out, done);
            proof {
                lemma_unheld_union(&h0, fv_args(tt, set0, args@.len() as nat), fv_t(tof(&**ret), set0));
                assert(fv_t(tt, set0) == fv_args(tt, set0, args@.len() as nat).union(
                    fv_t(tof(&**ret), set0),
                ));
            }
        },
        Ty::Record(row) => {
            quantify_row(row, bound, h, out, done);
            proof {
                reveal_with_fuel(fv_t, 2);
            }
        },
        Ty::Variant(row) => {
            quantify_row(row, bound, h, out, done);
            proof {
                reveal_with_fuel(fv_t, 2);
            }
        },
        Ty::Rec(b, body) => {
            let ghost set0 = bound@.to_set();
            bound.push(*b);
            proof {
                lemma_push_to_set(old(bound)@, *b);
            }
            if !is_added::<H>(done, body, bound, Ghost(&*h), Ghost(out@)) {
                quantify_ty_in(body, bound, h, out, done);
                let ghost before = done@;
                done.push((share(body), copy_binders(bound)));
                proof {
                    lemma_unheld_same(old(h), h, fv_t(tof(&**body), bound@.to_set()));
                    assert forall|i: int| 0 <= i < done@.len() implies unheld(
                        h,
                        fv_t(typ_of(*(#[trigger] done@[i]).0), done@[i].1@.to_set()),
                    ).subset_of(out@) by {
                        if i < before.len() {
                            assert(done@[i] == before[i]);
                        }
                    }
                }
            } else {
                assert(out@ =~= out@.union(unheld(h, fv_t(tof(&**body), bound@.to_set()))));
            }
            bound.pop();
            proof {
                reveal_with_fuel(fv_t, 2);
            }
        },
        _ => {
            proof {
                reveal_with_fuel(fv_t, 2);
            }
        },
    }
}

/// [`quantify_ty`] for a row.
fn quantify_row<H: Withheld>(
    r: &Row,
    bound: &mut Vec<u32>,
    h: &mut H,
    out: &mut BTreeSet<u32>,
    done: &mut Vec<(Arc<Ty>, Vec<u32>)>,
)
    requires
        added_all(old(h), old(done)@, old(out)@),
    ensures
        added_all(final(h), final(done)@, final(out)@),
        final(bound)@ == old(bound)@,
        forall|w: u32| #[trigger] final(h).holds(w) == old(h).holds(w),
        final(out)@ == old(out)@.union(unheld(old(h), fv_r(rw_of(*r), old(bound)@.to_set()))),
    decreases *r,
{
    match r {
        Row::Empty => {
            proof {
                reveal_with_fuel(fv_r, 2);
            }
        },
        Row::Var(v) => {
            let ghost out0 = out@;
            let ghost h0 = *h;
            let b = is_bound(bound, *v);
            let held = !b && h.is_withheld(*v);
            if !b && !held {
                add(out, *v);
            }
            proof {
                reveal_with_fuel(fv_r, 2);
                lemma_var_case(&h0, bound@.to_set(), *v, out0, out@, held);
                lemma_added_all_mono(&h0, h, done@, out0, out@);
            }
        },
        Row::Extend { field, method, rest, .. } => {
            let ghost h0 = *h;
            let ghost set0 = bound@.to_set();
            quantify_ty_in(field, bound, h, out, done);
            quantify_ty_in(method, bound, h, out, done);
            quantify_row(rest, bound, h, out, done);
            proof {
                reveal_with_fuel(fv_r, 2);
                lemma_unheld_union(&h0, fv_t(tof(&**field), set0), fv_t(tof(&**method), set0));
                lemma_unheld_union(
                    &h0,
                    fv_t(tof(&**field), set0).union(fv_t(tof(&**method), set0)),
                    fv_r(rwo(&**rest), set0),
                );
            }
        },
        Row::Maybe { pres, field, method, rest, .. } => {
            let ghost h0 = *h;
            let ghost set0 = bound@.to_set();
            let ghost out0 = out@;
            let b = is_bound(bound, *pres);
            let held = !b && h.is_withheld(*pres);
            if !b && !held {
                add(out, *pres);
            }
            let ghost out1 = out@;
            proof {
                lemma_added_all_mono(&h0, h, done@, out0, out@);
            }
            quantify_ty_in(field, bound, h, out, done);
            quantify_ty_in(method, bound, h, out, done);
            quantify_row(rest, bound, h, out, done);
            proof {
                reveal_with_fuel(fv_r, 2);
                reveal_with_fuel(fv_t, 2);
                lemma_var_case(&h0, set0, *pres, out0, out1, held);
                lemma_unheld_union(&h0, fv_t(tof(&**field), set0), fv_t(tof(&**method), set0));
                lemma_unheld_union(
                    &h0,
                    fv_t(Typ::Var(*pres), set0),
                    fv_t(tof(&**field), set0),
                );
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
    fn a_group_quantifies_each_member_against_the_same_held_set() {
        let members = [
            Ty::Func(vec![Ty::Var(1)], Arc::new(Ty::Var(2))),
            Ty::Func(vec![Ty::Var(2)], Arc::new(Ty::Var(3))),
        ];
        let out = quantify_group(&members, &mut Hold(HashSet::from([2])));
        assert_eq!(out, [BTreeSet::from([1]), BTreeSet::from([3])]);
    }
}
