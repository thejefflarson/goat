//! Step 2 of `UnifierMostGeneral` for a call (`mg_step`, `mg_pre`, `mg_call`), and the bind arm
//! that proves it for a variable.

use super::*;
use vstd::prelude::*;

verus! {

/// Step 2 of `UnifierMostGeneral` for a call from `s0` to `s` on `a` and `b`, under a `sg` that
/// unifies them: a re-choice `sg1` of `sg` on the inputs, and a `sg2` that respects `s`, agrees
/// with `sg1` on the old variables, and with it carries the premises and the flag discipline from
/// `s0` to `s`.
#[verifier::opaque]
pub open spec fn mg_step(s0: &Store, s: &Store, fs: Set<u32>, sg: Subst, a: Typ, b: Typ) -> bool {
    exists|sg1: Subst, sg2: Subst, fs2: Set<u32>|
        #![trigger re_choice(s0, sg, sg1, a, b), respects(sg2, s), carries(
            s0,
            s,
            fs,
            fs2,
            sg1,
            sg2,
            s0.limit(),
        )]
        {
            &&& re_choice(s0, sg, sg1, a, b)
            &&& respects(sg2, s)
            &&& agree(sg1, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
        }
}

/// Step 2 in `unify_plain`'s bind arm: `tx` reads as the free variable `x` and `tt0` as `tt`, and
/// the bind of `x` to `tt` makes `s`. The re-choice is empty and `sg` itself is the witness; the
/// discipline on `tx` keeps `x` out of `fs`.
pub proof fn lemma_mg_bind(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    sg: Subst,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        fin(s0),
        fin(s),
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        respects(sg, s),
        prem_one(s0, sg, tt0),
        fd_t(fs, full(s0, tx)),
        fd_t(fs, full(s0, tt0)),
    ensures
        mg_step(s0, s, fs, sg, a, b),
{
    reveal(mg_step);
    lemma_res_stuck(s0, tx, Typ::Var(x));
    lemma_res_of_stuck(s0, Typ::Var(x));
    lemma_full_res_eq(s0, tx, Typ::Var(x));
    lemma_full_leaf(s0, Typ::Var(x));
    lemma_res_stuck(s0, tt0, tt);
    lemma_res_of_stuck(s0, tt);
    lemma_full_res_eq(s0, tt0, tt);
    lemma_fd_flags_leaf(fs, full(s0, tt));
    lemma_carries_bind(s0, s, fs, sg, s0.limit(), x, tt);
    lemma_re_choice_empty(s0, sg, a, b);
    lemma_agree_refl(sg, s0.limit());
    assert(re_choice(s0, sg, sg, a, b) && respects(sg, s) && carries(
        s0,
        s,
        fs,
        fs,
        sg,
        sg,
        s0.limit(),
    ));
}

/// What step 2 asks of a call's inputs: `sg` respects the store and unifies them, the store is
/// finite, and the flag discipline, premises 2 to 5, `meets_agree` and `rows_nodup` hold of their
/// readings.
#[verifier::opaque]
pub open spec fn mg_pre(s0: &Store, fs: Set<u32>, sg: Subst, a: Typ, b: Typ) -> bool {
    &&& respects(sg, s0)
    &&& unifies(sg, a, b)
    &&& fin(s0)
    &&& flag_disc(s0, fs, a, b)
    &&& prem_pair(s0, sg, a, b)
    &&& meets_agree(s0, sg, full(s0, a), full(s0, b))
    &&& rows_nodup(full(s0, a))
    &&& rows_nodup(full(s0, b))
}

/// Step 2 for a call from `s0` to `s` on `a` and `b`, under every `fs` and `sg` its premises admit.
/// Opaque so that `unify_plain` and `bind_var`, which state it, do not unfold it.
#[verifier::opaque]
pub open spec fn mg_call(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) ==> mg_step(s0, s, fs, sg, a, b)
}

/// `lemma_mg_bind` for every `fs` and `sg` that `unify_plain`'s claim covers.
pub proof fn lemma_mg_bind_arm(
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        tx == a && tt0 == b || tx == b && tt0 == a,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s),
    ensures
        mg_out(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        lemma_mg_bind(s0, s, fs, sg, a, b, tx, tt0, x, tt);
    }
    if xf_in(s0, a, b) {
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, a, b)]
            mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
            reveal(mg_pre_xf);
            lemma_mg_bind(s0, s, fs, sg, a, b, tx, tt0, x, tt);
        }
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_xf_keeps_bind(s0, s, x, tt);
    }
}

/// The pairs whose step 2 `unify_plain` states: one side reads as a variable and the other as
/// neither that variable nor a record, so a clean run on them is `bind_var`'s; or both inputs
/// read with only closed records and variants of entries of certain presence (`xf_in`), so a
/// clean run on them takes only the bind, function, row and constant arms.
pub open spec fn mg_arm(s: &Store, a: Typ, b: Typ) -> bool {
    ||| match (res(s, a), res(s, b)) {
        (Some(Typ::Var(x)), Some(t)) => t != Typ::Var(x) && !(t is Record),
        (Some(t), Some(Typ::Var(x))) => t != Typ::Var(x) && !(t is Record),
        _ => false,
    }
    ||| xf_in(s, a, b)
}

/// `mg_pre` without `rows_agree` and `rows_nodup`. The parts of a call do not inherit
/// `rows_agree` (`example_rows_agree_not_through_binding`), and on inputs in the class `xf_t` no
/// arm asks either: every entry is present, so `unifies` alone pairs the fields.
#[verifier::opaque]
pub open spec fn mg_pre_xf(s0: &Store, fs: Set<u32>, sg: Subst, a: Typ, b: Typ) -> bool {
    &&& respects(sg, s0)
    &&& unifies(sg, a, b)
    &&& fin(s0)
    &&& flag_disc(s0, fs, a, b)
    &&& prem_one(s0, sg, a)
    &&& prem_one(s0, sg, b)
}

/// `mg_call` under `mg_pre_xf`.
#[verifier::opaque]
pub open spec fn mg_call_xf(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> mg_step(s0, s, fs, sg, a, b)
}

/// `mg_step` with the empty re-choice.
pub(in crate::plain) proof fn lemma_mg_step_empty(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    a: Typ,
    b: Typ,
)
    requires
        respects(sg2, s),
        agree(sg, sg2, s0.limit()),
        carries(s0, s, fs, fs2, sg, sg2, s0.limit()),
    ensures
        mg_step(s0, s, fs, sg, a, b),
{
    reveal(mg_step);
    lemma_re_choice_empty(s0, sg, a, b);
    assert(re_choice(s0, sg, sg, a, b) && respects(sg2, s) && carries(
        s0,
        s,
        fs,
        fs2,
        sg,
        sg2,
        s0.limit(),
    ));
}

/// A clean run that leaves the store as it was: `unify_plain`'s constant arms and a variable
/// against itself.
pub proof fn lemma_mg_refl(s0: &Store, a: Typ, b: Typ)
    ensures
        mg_out(s0, s0, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s0, fs, sg, a, b) by {
        reveal(mg_pre);
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
        lemma_mg_step_empty(s0, s0, fs, fs, sg, sg, a, b);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s0, fs, sg, a, b) by {
        reveal(mg_pre_xf);
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
        lemma_mg_step_empty(s0, s0, fs, fs, sg, sg, a, b);
    }
    lemma_xf_keeps_refl(s0);
}

} // verus!
