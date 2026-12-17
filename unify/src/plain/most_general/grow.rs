//! What `surface` hands on when it grows a row: the witness substitution and the lemmas for each
//! way the growth goes.

use super::*;
use vstd::prelude::*;

verus! {

/// `sg2` respects `s`, agrees with `sg` below the old limit, and with it carries from `s0`.
pub open spec fn grow_wit(s0: &Store, s: &Store, fs: Set<u32>, sg: Subst) -> bool {
    exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s, fs, fs2, sg, sg2, s0.limit())]
        {
            &&& respects(sg2, s)
            &&& agree(sg, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
        }
}

/// What `surface` hands on from a row in the class `xf_t` in which it finds `l`, growing the row's
/// variable if it must: the old variables keep the class, and every `sg` that respects `s0` and
/// has `l` in the row's image has a witness in `s`.
#[verifier::opaque]
pub open spec fn grow_out(s0: &Store, s: &Store, row: Rw, l: Seq<char>) -> bool {
    &&& xf_keeps(s0, s)
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some ==> grow_wit(s0, s, fs, sg)
}

/// `surface` past an entry of another label: what it hands on from the rest it hands on from the
/// row, since a row whose image has `l` has a rest whose image has it.
pub(in crate::plain) proof fn lemma_grow_out_past(
    s0: &Store,
    s: &Store,
    row: Rw,
    l2: Seq<char>,
    f: Typ,
    m: Typ,
    rr: Rw,
    l: Seq<char>,
)
    requires
        rres(s0, row) == Some(Rw::Ext(l2, Box::new(f), Box::new(m), Box::new(rr))),
        l2 != l,
        grow_out(s0, s, rr, l),
    ensures
        grow_out(s0, s, row, l),
{
    reveal(grow_out);
    let cur = Rw::Ext(l2, Box::new(f), Box::new(m), Box::new(rr));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some implies grow_wit(
        s0,
        s,
        fs,
        sg,
    ) by {
        lemma_apply_rres(sg, s0, row, cur);
        lemma_rfind_some_kr(apply_rw(sg, row), apply_rw(sg, cur), l);
        assert(rfind_t(apply_rw(sg, rr), l) is Some);
    }
}

/// `surface`'s growth of the unkinded row variable `v`, which the row resolves to, by an entry of
/// `l` on the fresh ids `first`, `first + 1` and `first + 2`. The witness gives the fresh field, flag
/// and rest what the image of `v` has at `l`; the fresh flag variable joins the flag variables.
pub(in crate::plain) proof fn lemma_grow_out_grown(s0: &Store, s: &Store, row: Rw, v: u32, first: u32, l: Seq<char>)
    requires
        s0.wf(),
        fin(s0),
        fin(s),
        first as int == s0.limit(),
        first + 3 < u32::MAX,
        v < s0.limit(),
        rres(s0, row) == Some(Rw::Var(v)),
        !s0.lacks_at(v, u32::MAX, l),
        forall|w: u32| #[trigger] bound(s, w) == bound(s0, w),
        forall|w: u32| w != v ==> #[trigger] rbound(s, w) == rbound(s0, w),
        bnd_ok(
            s0,
            s,
            Tgt::Row(v),
            Typ::Unit,
            Rw::Ext(
                l,
                Box::new(Typ::Var(first)),
                Box::new(Typ::Var((first + 2) as u32)),
                Box::new(Rw::Var((first + 1) as u32)),
            ),
        ),
        forall|w: u32, l2: Seq<char>|
            #[trigger] s.lacks_at(w, u32::MAX, l2) == (s0.lacks_at(w, u32::MAX, l2) || (w == first
                + 1 && (s0.lacks_at(v, u32::MAX, l2) || l2 == l))),
        s.kinds == s0.kinds,
        s.row_kinds == s0.row_kinds,
    ensures
        grow_out(s0, s, row, l),
{
    reveal(grow_out);
    let lim = s0.limit();
    let g = Rw::Ext(
        l,
        Box::new(Typ::Var(first)),
        Box::new(Typ::Var((first + 2) as u32)),
        Box::new(Rw::Var((first + 1) as u32)),
    );
    s0.lemma_unbound_above(first);
    s0.lemma_unbound_above((first + 1) as u32);
    s0.lemma_unbound_above((first + 2) as u32);
    lemma_fd_grown(s0, s, Set::empty(), lim, v, first, l);
    assert(full_rw(s, Rw::Var(v)) == g);
    assert forall|x: u32|
        #![trigger full(s, Typ::Var(x))]
        x < lim && bound(s0, x) is None implies full(s, Typ::Var(x)) == Typ::Var(x) by {
        lemma_full_leaf(s, Typ::Var(x));
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < lim && rbound(s0, w) is None && w != v implies full_rw(s, Rw::Var(w)) == Rw::Var(w) by {
        lemma_full_rw_leaf(s, Rw::Var(w));
    }
    assert(xf_rw(g)) by {
        reveal_with_fuel(xf_rw, 2);
    }
    assert(xf_keeps(s0, s));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some implies grow_wit(
        s0,
        s,
        fs,
        sg,
    ) by {
        lemma_apply_rres(sg, s0, row, Rw::Var(v));
        lemma_rfind_some_kr(apply_rw(sg, row), (sg.row)(v), l);
        let (ft, fm, fr) = rfind_t((sg.row)(v), l)->Some_0;
        let sg2 = Sub {
            ty: |w: u32|
                if w == first {
                    ft
                } else if w == first + 2 {
                    fm
                } else {
                    (sg.ty)(w)
                },
            row: |w: u32|
                if w == first + 1 {
                    fr
                } else {
                    (sg.row)(w)
                },
            tsort: sg.tsort,
            rsort: sg.rsort,
        };
        assert forall|w: u32|
            #[trigger] sub_ty(sg2, w) == if w == first {
                ft
            } else if w == first + 2 {
                fm
            } else {
                sub_ty(sg, w)
            } by {}
        assert forall|w: u32|
            #[trigger] sub_row(sg2, w) == if w == first + 1 {
                fr
            } else {
                sub_row(sg, w)
            } by {}
        assert(rbound(s, v) == Some(g));
        lemma_grow_respects(sg, sg2, s0, s, v, first, l, ft, fm, fr);
        assert(agree(sg, sg2, lim));
        let fs2 = fs.remove(first).insert((first + 2) as u32);
        lemma_fd_grown(s0, s, fs, lim, v, first, l);
        assert forall|x: u32|
            #![trigger full(s, Typ::Var(x))]
            x < lim && bound(s0, x) is None implies {
            &&& kall((sg.ty)(x), apply(sg2, full(s, Typ::Var(x))))
            &&& ps_a(sg2, full(s, Typ::Var(x)))
            &&& ld_t(s, sg2, full(s, Typ::Var(x)))
            &&& af_t(sg2, full(s, Typ::Var(x)))
        } by {
            assert(sub_ty(sg2, x) == sub_ty(sg, x));
            lemma_kall_refl((sg.ty)(x));
        }
        assert forall|w: u32|
            #![trigger full_rw(s, Rw::Var(w))]
            w < lim && rbound(s0, w) is None implies {
            &&& kr_all((sg.row)(w), apply_rw(sg2, full_rw(s, Rw::Var(w))))
            &&& psr_a(sg2, full_rw(s, Rw::Var(w)))
            &&& ldr_d(s, sg2, full_rw(s, Rw::Var(w)))
            &&& afr_t(sg2, full_rw(s, Rw::Var(w)))
        } by {
            assert(sub_row(sg2, w) == sub_row(sg, w));
            if w == v {
                assert(kr_all((sg2.row)(v), apply_rw(sg2, g)));
                reveal_with_fuel(psr_a, 2);
                reveal_with_fuel(ldr_d, 2);
                reveal_with_fuel(afr_t, 2);
            } else {
                lemma_kr_all_refl((sg.row)(w));
            }
        }
        assert forall|w: u32, l2: Seq<char>|
            #![trigger s0.lacks_at(w, u32::MAX, l2)]
            w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l2) implies rl_d(
            s,
            full_rw(s, Rw::Var(w)),
            l2,
        ) by {
            assert(s.lacks_at(w, u32::MAX, l2));
            if w == v {
                assert(l2 != l);
                assert(s.lacks_at((first + 1) as u32, u32::MAX, l2));
                reveal_with_fuel(rl_d, 2);
            }
        }
        assert(carries(s0, s, fs, fs2, sg, sg2, lim));
    }
}

/// A `surface` that leaves the store as it was.
pub(in crate::plain) proof fn lemma_grow_out_refl(s0: &Store, row: Rw, l: Seq<char>)
    ensures
        grow_out(s0, s0, row, l),
{
    reveal(grow_out);
    lemma_xf_keeps_refl(s0);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s0, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some implies grow_wit(
        s0,
        s0,
        fs,
        sg,
    ) by {
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
    }
}

} // verus!
