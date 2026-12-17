//! Two entries of uncertain presence settled absent: heads that clash, and the parts
//! `settle_absent` unifies.

use super::*;
use vstd::prelude::*;

verus! {

/// Two heads that no substitution makes the same: constructors that differ, or two `Foreign`
/// types of different names (`heads_clash`). A variable, a variant and a recursive type never
/// clash by head.
pub open spec fn clash_t(x: Typ, y: Typ) -> bool {
    &&& !(x is Var || x is Variant || x is Rec)
    &&& !(y is Var || y is Variant || y is Rec)
    &&& !(x is Func && y is Func)
    &&& !(x is Record && y is Record)
    &&& x != y
}

/// `fields_clash` by heads is sound: no substitution that respects the store makes two types whose
/// heads clash the same.
proof fn lemma_clash_sound(sg: Subst, s0: &Store, a: Typ, b: Typ)
    requires
        respects(sg, s0),
        res(s0, a) matches Some(x) && res(s0, b) matches Some(y) && clash_t(x, y),
    ensures
        !unifies(sg, a, b),
{
    let (x, y) = (res(s0, a)->Some_0, res(s0, b)->Some_0);
    lemma_apply_res(sg, s0, a, x);
    lemma_apply_res(sg, s0, b, y);
    let (ux, uy) = (apply(sg, x), apply(sg, y));
    assert(ux is Func <==> x is Func);
    assert(ux is Record <==> x is Record);
    assert(uy is Func <==> y is Func);
    assert(uy is Record <==> y is Record);
    assert(!(ux is Variant) && !(uy is Variant));
    if !(x is Func || x is Record) {
        assert(ux == x);
    }
    if !(y is Func || y is Record) {
        assert(uy == y);
    }
    assert(ux != uy);
    lemma_kall_clash(ux, uy);
    if unifies(sg, a, b) {
        lemma_kall_sym(apply(sg, a), ux);
        lemma_kall_trans(ux, apply(sg, a), apply(sg, b));
        lemma_kall_trans(ux, apply(sg, b), uy);
    }
}

/// Two entries of uncertain presence that `settle_absent` claims step 2 for: their fields' heads
/// clash, and the record of the row behind each is in the class `xf_t`. A clash `fields_clash`
/// finds through a variable's kinds is left out: the sorts of `req.rs` do not model `Appendable`
/// or `Ordered`, so a unifier in this model may read such entries present.
pub open spec fn settle_ok(s: &Store, ha: Rw, hb: Rw) -> bool {
    &&& ha is Maybe
    &&& hb is Maybe
    &&& ha->Maybe_0 == hb->Maybe_0
    &&& res(s, *ha->Maybe_2) matches Some(x) && res(s, *hb->Maybe_2) matches Some(y) && clash_t(
        x,
        y,
    )
    &&& xf_t(full(s, Typ::Record(*ha->Maybe_4)))
    &&& xf_t(full(s, Typ::Record(*hb->Maybe_4)))
}

/// The parts `settle_absent` unifies, as one function: the two presences, each against `Bool`
/// for the first, and the records of the rows behind the entries.
pub open spec fn settle_v(h: Rw, absent: bool) -> Typ {
    vpair(
        seq![
            *h->Maybe_1,
            if absent {
                Typ::Bool
            } else {
                *h->Maybe_1
            },
            Typ::Record(*h->Maybe_4),
        ],
    )
}

pub(in crate::plain) proof fn lemma_settle_parts(s0: &Store, ha: Rw, hb: Rw)
    requires
        fin(s0),
        ha is Maybe,
        hb is Maybe,
        rw_below(ha, s0.limit()),
        rw_below(hb, s0.limit()),
        xf_t(full(s0, Typ::Record(*ha->Maybe_4))),
        xf_t(full(s0, Typ::Record(*hb->Maybe_4))),
    ensures
        pres_part(s0, settle_v(ha, false), settle_v(hb, true), *ha->Maybe_1, *hb->Maybe_1),
        pres_part(s0, settle_v(ha, false), settle_v(hb, true), *ha->Maybe_1, Typ::Bool),
        xf_part(
            s0,
            settle_v(ha, false),
            settle_v(hb, true),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(*hb->Maybe_4),
        ),
{
    reveal_with_fuel(rw_below, 2);
    let pa = *ha->Maybe_1;
    let us = seq![pa, pa, Typ::Record(*ha->Maybe_4)];
    let vs = seq![*hb->Maybe_1, Typ::Bool, Typ::Record(*hb->Maybe_4)];
    assert(settle_v(ha, false) == vpair(us));
    assert(settle_v(hb, true) == vpair(vs));
    assert(us[0] == pa && us[1] == pa && us[2] == Typ::Record(*ha->Maybe_4));
    assert(vs[0] == *hb->Maybe_1 && vs[1] == Typ::Bool && vs[2] == Typ::Record(*hb->Maybe_4));
    lemma_vpair_part(s0, us, vs, 0);
    lemma_vpair_part(s0, us, vs, 1);
    lemma_vpair_part(s0, us, vs, 2);
}

/// What `settle_v` asks of the parts, from what `mg_pre` gives of the records when the fields'
/// heads clash: `unifies` makes the presences the same and, since the fields cannot be the same,
/// `Bool`, and makes the rests the same.
pub(in crate::plain) proof fn lemma_settle_pre(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        settle_ok(s0, ha, hb),
    ensures
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb))]
            mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb)) ==> mg_pre_xf(
                s0,
                fs,
                sg,
                settle_v(ha, false),
                settle_v(hb, true),
            ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, ta, tb)]
        mg_pre(s0, fs, sg, ta, tb) implies mg_pre_xf(
            s0,
            fs,
            sg,
            settle_v(ha, false),
            settle_v(hb, true),
        ) by {
        lemma_settle_one(s0, fs, sg, ra, rb, ha, hb);
    }
}

proof fn lemma_settle_one(s0: &Store, fs: Set<u32>, sg: Subst, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        settle_ok(s0, ha, hb),
        mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb)),
    ensures
        mg_pre_xf(s0, fs, sg, settle_v(ha, false), settle_v(hb, true)),
{
    reveal(mg_pre);
    let l = ha->Maybe_0;
    let (pa, fa, ma, na) = (*ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let (pb, fb, mb, nb) = (*hb->Maybe_1, *hb->Maybe_2, *hb->Maybe_3, *hb->Maybe_4);
    lemma_mm_side(s0, fs, sg, ra, ha);
    lemma_mm_side(s0, fs, sg, rb, hb);
    lemma_entry_side(s0, sg, fs, ra, ha);
    lemma_entry_side(s0, sg, fs, rb, hb);
    let (aa, ab) = (apply_rw(sg, ra), apply_rw(sg, rb));
    let (ah, bh) = (apply_rw(sg, ha), apply_rw(sg, hb));
    lemma_kall_rows(aa, ab);
    lemma_apply_rres(sg, s0, ra, ha);
    lemma_apply_rres(sg, s0, rb, hb);
    lemma_kr_all_sym(aa, ah);
    lemma_kr_all_trans(ah, aa, ab);
    lemma_kr_all_trans(ah, ab, bh);
    let (pp, ff, mm, nn) = (apply(sg, pa), apply(sg, fa), apply(sg, ma), apply_rw(sg, na));
    let (qq, gg, m2, n2) = (apply(sg, pb), apply(sg, fb), apply(sg, mb), apply_rw(sg, nb));
    lemma_kr_maybes(l, pp, ff, mm, nn, qq, gg, m2, n2);
    lemma_clash_sound(sg, s0, fa, fb);
    assert(pp == Typ::Bool);
    lemma_kall_refl(Typ::Bool);
    lemma_kall_rows(nn, n2);
    lemma_res_of_stuck(s0, Typ::Bool);
    lemma_full_leaf(s0, Typ::Bool);
    assert(prem_one(s0, sg, Typ::Bool) && fd_t(fs, full(s0, Typ::Bool)));
    let us = seq![pa, pa, Typ::Record(na)];
    let vs = seq![pb, Typ::Bool, Typ::Record(nb)];
    assert(settle_v(ha, false) == vpair(us));
    assert(settle_v(hb, true) == vpair(vs));
    assert(as_ext(ha)->Ext_3 == ha->Maybe_4 && as_ext(hb)->Ext_3 == hb->Maybe_4);
    assert(part_ok(s0, fs, sg, us[0], vs[0]));
    assert(part_ok(s0, fs, sg, us[1], vs[1]));
    assert(part_ok(s0, fs, sg, us[2], vs[2]));
    assert forall|i: int| 0 <= i < us.len() implies #[trigger] part_ok(
        s0,
        fs,
        sg,
        us[i],
        vs[i],
    ) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    lemma_vpair(s0, fs, sg, us, vs);
}

} // verus!
