//! The most-general claim of `unify_plain` (`mg_out`) and its statement as `lemma_most_general`.

use super::*;
use vstd::prelude::*;

verus! {

/// What `unify_plain` states of a clean run on a pair `mg_arm` admits: step 2, and, when the
/// inputs are in the class `xf_t`, step 2 under `mg_pre_xf` and the class kept by what the old
/// variables read as. The second part is what lets the function and record arms hand their
/// premises to each sub-pair.
#[verifier::opaque]
pub open spec fn mg_out(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& mg_call(s0, s, a, b)
    &&& xf_in(s0, a, b) ==> mg_call_xf(s0, s, a, b) && xf_keeps(s0, s)
}

/// The most-general claim of V3 (#1021) with nothing opaque: what `unify_plain`'s `mg_out` says
/// of a clean plain run from `s0` to `s` on a pair `mg_arm` admits. Every `fs` and `sg` that meet
/// the premises of `UnifierMostGeneral`, as Verus states them on the inputs' readings, have a
/// re-choice `sg1` and an extension `sg2` of it that respects the final store and carries the
/// premises to the next call.
pub open spec fn most_general(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger respects(sg, s0), flag_disc(s0, fs, a, b)]
        {
            &&& respects(sg, s0)
            &&& unifies(sg, a, b)
            &&& fin(s0)
            &&& flag_disc(s0, fs, a, b)
            &&& prem_pair(s0, sg, a, b)
            &&& meets_agree(s0, sg, full(s0, a), full(s0, b))
            &&& rows_nodup(full(s0, a))
            &&& rows_nodup(full(s0, b))
        } ==> exists|sg1: Subst, sg2: Subst, fs2: Set<u32>|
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

pub proof fn lemma_most_general(s0: &Store, s: &Store, a: Typ, b: Typ)
    requires
        mg_out(s0, s, a, b),
    ensures
        most_general(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger respects(sg, s0), flag_disc(s0, fs, a, b)]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && flag_disc(s0, fs, a, b) && prem_pair(
            s0,
            sg,
            a,
            b,
        ) && meets_agree(s0, sg, full(s0, a), full(s0, b)) && rows_nodup(full(s0, a))
            && rows_nodup(full(s0, b)) implies exists|sg1: Subst, sg2: Subst, fs2: Set<u32>|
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
        } by {
        reveal(mg_pre);
        assert(mg_pre(s0, fs, sg, a, b));
        reveal(mg_step);
    }
}

} // verus!
