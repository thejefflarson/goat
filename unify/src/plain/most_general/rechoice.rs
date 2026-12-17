//! Conclusion 1 of `UnifierMostGeneral`: re-choosing the images of atoms that `sg` reads dead,
//! and joining and sequencing re-choices.

use super::*;
use vstd::prelude::*;

verus! {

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

/// `sg` is a re-choice of itself on any pair.
pub(in crate::plain) proof fn lemma_re_choice_empty(s: &Store, sg: Subst, a: Typ, b: Typ)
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

} // verus!
