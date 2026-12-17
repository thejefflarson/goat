//! The parts of a pair of records, the first resolving to an entry of uncertain presence and the
//! second to a row that has the label further on or not at all.

use super::*;
use vstd::prelude::*;

verus! {

/// The parts of a pair of records, the first resolving to an entry of uncertain presence and the
/// second to a row in the class `xf_t` that lacks its label: every `sg` that makes the records the
/// same reads the entry absent, and the record of the row behind it, against the second record,
/// is a part of the pair.
pub(in crate::plain) proof fn lemma_mirror_absent_parts(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        ha is Maybe,
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        rl_ex(s0, hb, ha->Maybe_0),
        rw_below(ha, s0.limit()),
        rw_below(rb, s0.limit()),
        xf_t(full(s0, Typ::Record(*ha->Maybe_4))),
        xf_t(full(s0, Typ::Record(rb))),
    ensures
        pres_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_1, Typ::Bool),
        xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(rb),
        ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let (l, p, f, m, n) = (ha->Maybe_0, *ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let tn = Typ::Record(n);
    reveal_with_fuel(rw_below, 2);
    lemma_xf_rows_head(s0, rb, hb);
    let th = Typ::Record(hb);
    lemma_rres_stuck(s0, rb, hb);
    lemma_rres_of_stuck(s0, hb);
    lemma_res_of_stuck(s0, th);
    lemma_full_record(s0, th, hb);
    lemma_row_fin(s0, th);
    let k = choose|k: nat| rl_rd(s0, hb, l, k);
    lemma_rl_full(s0, hb, l, k);
    lemma_res_of_stuck(s0, tb);
    lemma_full_record(s0, tb, rb);
    lemma_row_fin(s0, tb);
    lemma_full_rw_res_eq(s0, hb, rb);
    let fr = full_rw(s0, rb);
    assert(xf_rw(fr) && rl_d(s0, fr, l));
    lemma_res_of_stuck(s0, Typ::Bool);
    lemma_full_leaf(s0, Typ::Bool);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& unifies(sg, p, Typ::Bool)
        &&& unifies(sg, tn, tb)
        &&& prem_one(s0, sg, tn)
        &&& prem_one(s0, sg, tb)
        &&& fd_t(fs, full(s0, p))
        &&& fd_t(fs, full(s0, Typ::Bool))
        &&& fd_t(fs, full(s0, tn))
        &&& fd_t(fs, full(s0, tb))
    } by {
        reveal(mg_pre_xf);
        lemma_entry_side(s0, sg, fs, ra, ha);
        let (aa, ab, ah) = (apply_rw(sg, ra), apply_rw(sg, rb), apply_rw(sg, ha));
        lemma_kall_rows(aa, ab);
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_kr_all_sym(aa, ah);
        lemma_kr_all_trans(ah, aa, ab);
        lemma_rl_apply(sg, s0, fr, l);
        lemma_fd_flags_leaf(fs, full(s0, tb));
        lemma_apply_full(sg, s0, tb);
        assert(apply(sg, tb) == Typ::Record(ab));
        assert(apply(sg, full(s0, tb)) == Typ::Record(apply_rw(sg, fr)));
        lemma_kall_rows(ab, apply_rw(sg, fr));
        lemma_rl_kr(s0, ab, apply_rw(sg, fr), l);
        lemma_rl_kr(s0, ah, ab, l);
        let (pp, ff, mm, nn) = (apply(sg, p), apply(sg, f), apply(sg, m), apply_rw(sg, n));
        assert(ah == Rw::Maybe(l, Box::new(pp), Box::new(ff), Box::new(mm), Box::new(nn)));
        assert(pp == Typ::Bool && rlacks_t(nn, l));
        lemma_kall_refl(Typ::Bool);
        lemma_kr_all_abs(l, ff, mm, nn);
        lemma_kr_all_sym(ah, nn);
        lemma_kr_all_trans(nn, ah, ab);
        assert(apply(sg, tn) == Typ::Record(nn));
        lemma_kall_rows(nn, ab);
        assert(prem_one(s0, sg, ta) && fd_t(fs, full(s0, ta)));
    }
    assert(typ_below(p, s0.limit()));
    assert(typ_below(Typ::Bool, s0.limit()));
    assert(typ_below(tn, s0.limit()));
    assert(typ_below(tb, s0.limit()));
}

/// The parts of a pair of records, the first resolving to an entry of uncertain presence and the
/// second to a row in the class `xf_t` in which `rfind_k` finds an entry of its label: every `sg`
/// that makes the records the same reads the entry present, so the presence against `Unit`, the
/// flags, the fields and the records of the rows without the entries are parts of the pair.
pub(in crate::plain) proof fn lemma_mirror_found_parts(
    s0: &Store,
    ra: Rw,
    rb: Rw,
    ha: Rw,
    hb: Rw,
    k: nat,
    fb: Typ,
    mb: Typ,
    nb: Rw,
)
    requires
        fin(s0),
        ha is Maybe,
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        rfind_k(s0, hb, ha->Maybe_0, k) == Some((fb, mb, nb)),
        rw_below(ha, s0.limit()),
        typ_below(fb, s0.limit()),
        typ_below(mb, s0.limit()),
        rw_below(nb, s0.limit()),
        ent_xf(s0, ha),
        xf_t(full(s0, Typ::Record(rb))),
    ensures
        pres_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_1, Typ::Unit),
        flag_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_3, mb),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_2, fb),
        xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(nb),
        ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let (l, p, f, m, n) = (ha->Maybe_0, *ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let e = as_ext(ha);
    let te = Typ::Record(e);
    reveal_with_fuel(rw_below, 2);
    lemma_rres_of_stuck(s0, e);
    lemma_ent_xf_ext(s0, ha);
    assert(xf_in(s0, te, tb));
    lemma_rres_stuck(s0, rb, hb);
    lemma_rres_of_stuck(s0, hb);
    lemma_res_of_stuck(s0, Typ::Unit);
    lemma_full_leaf(s0, Typ::Unit);
    lemma_xf_rows_parts(s0, e, rb, l, f, m, n, hb, k, fb, mb, nb);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& mg_pre_xf(s0, fs, sg, te, tb)
        &&& unifies(sg, p, Typ::Unit)
        &&& fd_t(fs, full(s0, p))
        &&& fd_t(fs, full(s0, Typ::Unit))
    } by {
        reveal(mg_pre_xf);
        lemma_mm_side(s0, fs, sg, ra, ha);
        let (aa, ab) = (apply_rw(sg, ra), apply_rw(sg, rb));
        let (ah, bh, ae) = (apply_rw(sg, ha), apply_rw(sg, hb), apply_rw(sg, e));
        lemma_kall_rows(aa, ab);
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_apply_rres(sg, s0, rb, hb);
        lemma_rfind_apply(sg, s0, hb, l, k);
        let hf = Rw::Ext(
            l,
            Box::new(apply(sg, fb)),
            Box::new(apply(sg, mb)),
            Box::new(apply_rw(sg, nb)),
        );
        lemma_kr_all_sym(aa, ah);
        lemma_kr_all_trans(ah, aa, ab);
        lemma_kr_all_trans(ah, ab, bh);
        lemma_kr_all_trans(ah, bh, hf);
        let (pp, ff, mm, nn) = (apply(sg, p), apply(sg, f), apply(sg, m), apply_rw(sg, n));
        assert(ah == Rw::Maybe(l, Box::new(pp), Box::new(ff), Box::new(mm), Box::new(nn)));
        lemma_kr_maybe_ext(l, pp, ff, mm, nn, apply(sg, fb), apply(sg, mb), apply_rw(sg, nb));
        lemma_kr_all_pre(l, ff, mm, nn);
        assert(ae == Rw::Ext(l, Box::new(ff), Box::new(mm), Box::new(nn)));
        lemma_kr_all_sym(ah, ae);
        lemma_kr_all_trans(ae, ah, ab);
        lemma_kall_rows(ae, ab);
        lemma_kall_refl(Typ::Unit);
    }
    lemma_part_weaken(s0, te, tb, ta, tb, m, mb);
    lemma_part_weaken(s0, te, tb, ta, tb, f, fb);
    lemma_part_weaken(s0, te, tb, ta, tb, Typ::Record(n), Typ::Record(nb));
    assert(typ_below(p, s0.limit()));
    assert(typ_below(Typ::Unit, s0.limit()));
}

} // verus!
