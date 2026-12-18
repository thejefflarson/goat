//! Unifying the entries of two rows that are not both extensions of one label: an entry of
//! uncertain presence, an absent label, and the entry found further down the other row.

use super::*;
use vstd::prelude::*;

verus! {

/// The parts of an entry: its label, its presence (`Unit` for an extension), its field, its flag
/// and the row behind it.
pub(in crate::plain) fn entry_parts(r: &Row) -> (parts: (&String, Ty, &Ty, &Ty, &Row))
    requires
        r is Extend || r is Maybe,
    ensures
        r is Extend ==> rw_of(*r) == Rw::Ext(
            parts.0@,
            Box::new(typ_of(*parts.2)),
            Box::new(typ_of(*parts.3)),
            Box::new(rw_of(*parts.4)),
        ),
        r is Extend ==> typ_of(parts.1) == Typ::Unit,
        r is Maybe ==> rw_of(*r) == Rw::Maybe(
            parts.0@,
            Box::new(typ_of(parts.1)),
            Box::new(typ_of(*parts.2)),
            Box::new(typ_of(*parts.3)),
            Box::new(rw_of(*parts.4)),
        ),
        r is Maybe ==> parts.1 is Var,
{
    match r {
        Row::Extend { label, field, method, rest, .. } => {
            let (f, m, n): (&Ty, &Ty, &Row) = (field, method, rest);
            (label, Ty::Unit, f, m, n)
        },
        Row::Maybe { label, pres, field, method, rest } => {
            let (f, m, n): (&Ty, &Ty, &Row) = (field, method, rest);
            (label, Ty::Var(*pres), f, m, n)
        },
        _ => {
            proof {
                assert(false);
            }
            vstd::pervasive::unreached()
        },
    }
}

/// Whether the type reads as a variable with no kinds, which `Unifier::fields_clash` never
/// finds a clash against.
pub(in crate::plain) fn is_open_var(s: &Store, t: &Ty) -> (r: bool)
    requires
        s.wf(),
        s.now(),
    ensures
        r ==> res(s, typ_of(*t)) matches Some(Typ::Var(_)),
        open_t(s, typ_of(*t)) ==> r,
{
    match head(s, t) {
        Head::Lost => false,
        Head::Itself => match t {
            Ty::Var(v) => s.is_unkinded(v),
            _ => false,
        },
        Head::Shared(rc) => match &*rc {
            Ty::Var(v) => s.is_unkinded(v),
            _ => false,
        },
    }
}

/// `t` reads, within `u32::MAX` bindings, as a variable with no kinds (what `is_open_var` finds).
pub open spec fn open_t(s: &Store, t: Typ) -> bool {
    &&& settles(s, t, u32::MAX as nat)
    &&& res(s, t) matches Some(Typ::Var(v)) && s.kinds.reading_at(v, u32::MAX) is None
}

/// Unifies two entries of uncertain presence with one label whose fields clash and whose rows
/// behind them lack the label, as `Unifier::settle_absent` does: both entries are decided absent,
/// the clash is recorded for the diagnostics, and the rows behind them are unified. Any other
/// pair, or a presence that has kinds, is handed to `Unifier::unify_row`. The run is
/// `unclaimed`; step 2 (`mg_res_ag`) is claimed when the fields' heads clash (`settle_ok`).
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub(in crate::plain) fn settle_absent<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    kind: RowKind,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Maybe,
        b_ref is Maybe,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        (r.plain || r.refuted) ==> r.unclaimed,
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        lacks_kept(&*old(s)) && r.plain ==> {
            let (ha, hb) = (rw_of(*a_ref), rw_of(*b_ref));
            &&& gone(&*final(s), ha)
            &&& gone(&*final(s), hb)
            &&& rl_ex(&*final(s), rest_of(ha), ha->Maybe_0)
            &&& rl_ex(&*final(s), rest_of(hb), hb->Maybe_0)
        },
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && fin(&*old(s)) && settle_ok(&*old(s), rw_of(*a_ref), rw_of(*b_ref))
            ==> mg_res_ag(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 0nat,
{
    let ghost s0 = *s;
    proof {
        if in_fragment(&s0, Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) {
            lemma_rres_no_rec(&s0, rw_of(*ra));
            lemma_rres_no_rec(&s0, rw_of(*rb));
        }
    }
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
        reveal_with_fuel(rw_below, 2);
    }
    let (la, pa, fa, _, na) = entry_parts(a_ref);
    let (lb, pb, fb, _, nb) = entry_parts(b_ref);
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    let ghost (ha, hb) = (rw_of(*a_ref), rw_of(*b_ref));
    let ghost (va, vb) = (settle_v(ha, false), settle_v(hb, true));
    let ghost (rna, rnb) = (Typ::Record(rw_of(*na)), Typ::Record(rw_of(*nb)));
    let ghost sok = fin(&s0) && settle_ok(&s0, ha, hb);
    proof {
        if sok {
            lemma_settle_parts(&s0, ha, hb);
            lemma_settle_pre(&s0, rw_of(*ra), rw_of(*rb), ha, hb);
        }
    }
    if !same_label(la, lb) || !pres_is_var(s, &pa) || !pres_is_var(s, &pb) || !out.fields_clash(
        s,
        fa,
        fb,
    ) || !row_lacks(s, na, la, ROW_SPINE) || !row_lacks(s, nb, lb, ROW_SPINE) {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    if !unify_pres(s, out, &pa, &pb) {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    let ghost sp = *s;
    proof {
        lemma_rw_below_mono(rw_of(*ra), s0.limit(), sp.limit());
        lemma_rw_below_mono(rw_of(*rb), s0.limit(), sp.limit());
        if lacks_kept(&s0) {
            lemma_kept_same_rows(&s0, &sp);
        }
        if sok {
            lemma_mg_mid_start(&s0, va, vb);
            lemma_mg_pres_step(&s0, &s0, &sp, va, vb, typ_of(pa), typ_of(pb));
        }
    }
    if !absent_pres(s, out, &pa) {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    let ghost sq = *s;
    proof {
        if lacks_kept(&sp) {
            lemma_kept_same_rows(&sp, &sq);
        }
        if sok {
            lemma_mg_pres_step(&s0, &sp, &sq, va, vb, typ_of(pa), Typ::Bool);
            lemma_extends_trans(&s0, &sp, &sq);
            lemma_mg_part_sub(&s0, &sq, va, vb, rna, rnb);
        }
    }
    out.forced_absent(s, la.as_str(), fa, fb);
    let ghost ea = out.assumed();
    proof {
        lemma_rw_below_mono(rw_of(*ra), s0.limit(), sq.limit());
        lemma_rw_below_mono(rw_of(*rb), s0.limit(), sq.limit());
        lemma_rw_below_mono(rw_of(*na), s0.limit(), sq.limit());
        lemma_rw_below_mono(rw_of(*nb), s0.limit(), sq.limit());
        lemma_good_trans(&s0, &sp, &sq);
    }
    let d = unify_rows(s, out, na, nb, kind, fuel, spine - 1);
    proof {
        if sok && d.plain && d.clean {
            lemma_mg_part_step(&s0, &sq, s, va, vb, rna, rnb);
            lemma_mm_res(&s0, s, xa, xb, va, vb);
        }
    }
    proof {
        if d.plain {
            lemma_good_trans(&s0, &sq, s);
            if lacks_kept(&s0) {
                let (ha, hb) = (rw_of(*a_ref), rw_of(*b_ref));
                assert(rest_of(ha) == rw_of(*na));
                assert(rest_of(hb) == rw_of(*nb));
                assert(la@ == lb@);
                lemma_rl_stays(&s0, &*s, rw_of(*na), la@);
                lemma_rl_stays(&s0, &*s, rw_of(*nb), lb@);
                lemma_res_ext(&sq, &*s, typ_of(pa), Typ::Bool);
                lemma_res_ext(&sq, &*s, typ_of(pb), Typ::Bool);
                lemma_res_of_stuck(&*s, Typ::Bool);
            }
            if d.clean {
                let ed = out.assumed();
                let (ta, tb) = (typ_of(pa), typ_of(pb));
                assert forall|sf: Store, n: nat|
                    extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                    &sf,
                    rw_of(*ra),
                    rw_of(*rb),
                    n,
                ) && hyp(&sf, ed, n) by {
                    reveal_with_fuel(eqv_rw, 2);
                    lemma_extends_trans(&sq, s, &sf);
                    lemma_extends_trans(&s0, s, &sf);
                    lemma_gives_rw_use(s, &sf, ea, ed, rw_of(*na), rw_of(*nb), n);
                    if n > 0 {
                        let m = (n - 1) as nat;
                        lemma_hyp_mono(&sf, ea, m);
                        lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                        lemma_res_ext(&sq, &sf, ta, Typ::Bool);
                        lemma_res_ext(&sq, &sf, tb, Typ::Bool);
                        lemma_res_of_stuck(&sf, Typ::Bool);
                        if n > 1 {
                            let m2 = (n - 2) as nat;
                            lemma_hyp_mono(&sf, ea, m2);
                            lemma_gives_rw_use(s, &sf, ea, ed, rw_of(*na), rw_of(*nb), m2);
                            lemma_drop_right(&sf, rw_of(*na), rw_of(*rb), m);
                        }
                    }
                }
            }
            if fin(&s0) {
                assert(fin(&sp));
                assert(fin(&sq));
            }
        }
    }
    Run { clean: d.clean, plain: d.plain, refuted: d.refuted, unclaimed: true, gap: Ghost(gap_after(true, d)) }
}

/// Unifies two entries with one label, at least one of which has uncertain presence, as
/// `Unifier::unify_row` does: the presences, the flags, the fields, then the rows behind them.
/// `a_ref` and `b_ref` are what `ra` and `rb` read as. Two entries of uncertain presence whose
/// fields could clash (which would make both absent), a presence that is not a variable or `Unit`,
/// and a flag or presence variable with kinds, are handed to `Unifier::unify_row`. The run is
/// `unclaimed`; step 2 (`mg_res`) is claimed when one entry is an extension and the parts are in
/// the class `xf_t`, and `mg_res_ag` when both entries have uncertain presence (`mm_ok`,
/// `settle_ok`).
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub(in crate::plain) fn unify_entries<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    kind: RowKind,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Extend || a_ref is Maybe,
        b_ref is Extend || b_ref is Maybe,
        a_ref is Maybe || b_ref is Maybe,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        (r.plain || r.refuted) ==> r.unclaimed,
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && !(a_ref is Maybe && b_ref is Maybe) && fin(&*old(s)) && ent_xf(
            &*old(s),
            rw_of(*a_ref),
        ) && ent_xf(&*old(s), rw_of(*b_ref)) ==> mg_res(
            &*old(s),
            &*final(s),
            Typ::Record(rw_of(*ra)),
            Typ::Record(rw_of(*rb)),
        ),
        r.plain && r.clean && fin(&*old(s)) && (mm_ok(&*old(s), rw_of(*a_ref), rw_of(*b_ref))
            || settle_ok(&*old(s), rw_of(*a_ref), rw_of(*b_ref))) ==> mg_res_ag(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 1nat,
{
    let ghost s0 = *s;
    proof {
        if in_fragment(&s0, Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) {
            lemma_rres_no_rec(&s0, rw_of(*ra));
            lemma_rres_no_rec(&s0, rw_of(*rb));
        }
    }
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
    }
    let (la, pa, fa, ma, na) = entry_parts(a_ref);
    let (lb, pb, fb, mb, nb) = entry_parts(b_ref);
    if !same_label(la, lb) {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    let a_maybe = matches!(a_ref, Row::Maybe { .. });
    let b_maybe = matches!(b_ref, Row::Maybe { .. });
    if a_maybe && b_maybe && !(is_open_var(s, fa) || is_open_var(s, fb)) {
        assert(!mm_ok(&s0, rw_of(*a_ref), rw_of(*b_ref)));
        return settle_absent(s, out, ra, rb, a_ref, b_ref, kind, fuel, spine);
    }
    assert(!settle_ok(&s0, rw_of(*a_ref), rw_of(*b_ref)));
    let ghost (rna, rnb) = (Typ::Record(rw_of(*na)), Typ::Record(rw_of(*nb)));
    let ghost admitted = !(a_maybe && b_maybe) && fin(&s0) && ent_xf(&s0, rw_of(*a_ref)) && ent_xf(
        &s0,
        rw_of(*b_ref),
    );
    let ghost mm = fin(&s0) && mm_ok(&s0, rw_of(*a_ref), rw_of(*b_ref));
    let ghost (wa, wb) = if mm {
        (mm_v(rw_of(*a_ref)), mm_v(rw_of(*b_ref)))
    } else {
        (xa, xb)
    };
    let ghost go = admitted || mm;
    proof {
        if admitted {
            lemma_entries_parts(&s0, rw_of(*ra), rw_of(*rb), rw_of(*a_ref), rw_of(*b_ref));
            assert(pres_of(rw_of(*a_ref)) == typ_of(pa));
            assert(pres_of(rw_of(*b_ref)) == typ_of(pb));
        }
        if mm {
            lemma_mm_parts(&s0, rw_of(*a_ref), rw_of(*b_ref));
            lemma_mm_pre(&s0, rw_of(*ra), rw_of(*rb), rw_of(*a_ref), rw_of(*b_ref));
        }
    }
    proof {
        if a_ref is Maybe {
            reveal_with_fuel(rw_below, 2);
        }
        if b_ref is Maybe {
            reveal_with_fuel(rw_below, 2);
        }
    }
    if !unify_pres(s, out, &pa, &pb) {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    let ghost sp = *s;
    proof {
        lemma_typ_below_mono(typ_of(*ma), s0.limit(), sp.limit());
        lemma_typ_below_mono(typ_of(*mb), s0.limit(), sp.limit());
        if lacks_kept(&s0) {
            lemma_kept_same_rows(&s0, &sp);
        }
        if go {
            lemma_mg_mid_start(&s0, wa, wb);
            lemma_mg_pres_step(&s0, &s0, &sp, wa, wb, typ_of(pa), typ_of(pb));
        }
    }
    let dflt = Origin::default();
    let at_a: &Origin = match a_ref {
        Row::Extend { at, .. } => at,
        _ => &dflt,
    };
    let ghost ea = out.assumed();
    let first = out.entry_start();
    let e = unify_flag(s, out, la.as_str(), ma, mb);
    if !e.plain {
        proof {
            lemma_rw_below_mono(rw_of(*ra), s0.limit(), s.limit());
            lemma_rw_below_mono(rw_of(*rb), s0.limit(), s.limit());
        }
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(e.gap@) };
    }
    let ghost s1 = *s;
    proof {
        lemma_typ_below_mono(typ_of(*fa), s0.limit(), s1.limit());
        lemma_typ_below_mono(typ_of(*fb), s0.limit(), s1.limit());
        if lacks_kept(&sp) {
            lemma_kept_same_rows(&sp, &s1);
        }
        if go && e.clean {
            lemma_mg_flag_step(&s0, &sp, &s1, wa, wb, typ_of(*ma), typ_of(*mb));
            lemma_extends_trans(&s0, &sp, &s1);
            lemma_mg_part_sub(&s0, &s1, wa, wb, typ_of(*fa), typ_of(*fb));
        }
    }
    let c = unify_plain(s, out, fa, fb, fuel - 1);
    let ghost ec = out.assumed();
    if !a_maybe {
        out.entry_done(first, at_a, &dflt);
    }
    let ghost s2 = *s;
    proof {
        lemma_rw_below_mono(rw_of(*na), s0.limit(), s2.limit());
        lemma_rw_below_mono(rw_of(*nb), s0.limit(), s2.limit());
        if go && e.clean && c.plain && c.clean {
            lemma_xf_rows_field(
                &s0,
                &s1,
                &s2,
                wa,
                wb,
                typ_of(*fa),
                typ_of(*fb),
                rna,
                rnb,
            );
        }
    }
    let d = unify_rows(s, out, na, nb, kind, fuel, spine - 1);
    proof {
        if go && e.clean && c.plain && c.clean && d.plain && d.clean {
            lemma_extends_trans(&s0, &s1, &s2);
            lemma_mg_part_step(&s0, &s2, s, wa, wb, rna, rnb);
            if admitted {
                lemma_mg_mid_res(&s0, s, xa, xb);
            } else {
                lemma_mm_res(&s0, s, xa, xb, wa, wb);
            }
        }
    }
    proof {
        if c.plain && d.plain {
            lemma_good_trans(&s0, &sp, &s1);
            lemma_good_trans(&s0, &s1, &s2);
            lemma_good_trans(&s0, &s2, s);
            lemma_good_trans(&sp, &s1, &s2);
            lemma_good_trans(&sp, &s2, s);
            lemma_good_trans(&s1, &s2, s);
            if fin(&s0) {
                assert(fin(&sp));
                assert(fin(&s1));
                assert(fin(&s2));
            }
            if e.clean && c.clean && d.clean {
                let ed = out.assumed();
                let ta = typ_of(pa);
                let tb = typ_of(pb);
                assert forall|sf: Store, n: nat|
                    extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                    &sf,
                    rw_of(*ra),
                    rw_of(*rb),
                    n,
                ) && hyp(&sf, ed, n) by {
                    reveal_with_fuel(eqv_rw, 2);
                    lemma_extends_trans(&sp, &s1, &sf);
                    lemma_extends_trans(&s1, s, &sf);
                    lemma_extends_trans(&s2, s, &sf);
                    lemma_extends_trans(&sp, s, &sf);
                    lemma_extends_trans(&s0, s, &sf);
                    lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(*mb), n);
                    lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(*fb), n);
                    lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(*nb), n);
                    if n > 0 {
                        let m = (n - 1) as nat;
                        lemma_hyp_mono(&sf, ea, m);
                        lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(*mb), m);
                        lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(*fb), m);
                        lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(*nb), m);
                        lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                        let q = res(&sp, ta)->Some_0;
                        lemma_res_ext(&sp, &sf, ta, q);
                        lemma_res_ext(&sp, &sf, tb, q);
                        if a_ref is Extend {
                            lemma_res_of_stuck(&sf, Typ::Unit);
                        }
                        if b_ref is Extend {
                            lemma_res_of_stuck(&sf, Typ::Unit);
                        }
                        lemma_res_of_stuck(&sf, Typ::Bool);
                        if res(&sf, ta) == Some(Typ::Bool) {
                            if n > 1 {
                                let m2 = (n - 2) as nat;
                                lemma_hyp_mono(&sf, ea, m2);
                                lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(*mb), m2);
                                lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(*fb), m2);
                                lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(*nb), m2);
                                lemma_drop_right(&sf, rw_of(*na), rw_of(*rb), m);
                            }
                        }
                    }
                }
            }
        }
    }
    Run {
        clean: e.clean && c.clean && d.clean,
        plain: c.plain && d.plain,
        refuted: e.refuted || c.refuted || d.refuted,
        unclaimed: true,
        gap: Ghost(if !c.plain { gap_after(true, c) } else { gap_after(true, d) }),
    }
}

/// Unifies an extension with an entry of uncertain presence that has another label, as
/// `Unifier::unify_row` does for an extension: the label is found in the other row, past the entry
/// (`surface` grows the row variable the other row ends in when it is not there), the flags and
/// fields are unified, and so are the rows without the entry. No claim about substitutions is made
/// for a run that took this path: it is `unclaimed`.
#[verifier::rlimit(200)]
#[allow(clippy::too_many_arguments)]
pub(in crate::plain) fn unify_swap_maybe<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    kind: RowKind,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Extend,
        b_ref is Maybe,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        (r.plain || r.refuted) ==> r.unclaimed,
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 1nat,
{
    let ghost s0 = *s;
    proof {
        if in_fragment(&s0, Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) {
            lemma_rres_no_rec(&s0, rw_of(*ra));
            lemma_rres_no_rec(&s0, rw_of(*rb));
        }
    }
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
    }
    let (l1, _, fa, ma, na) = entry_parts(a_ref);
    if !out.within_row_budget(s, b_ref) {
        out.too_complex(s);
        return Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) };
    }
    let ghost ea = out.assumed();
    let (fb, mb, b_rest): (Ty, Ty, Row) = match surface(s, out, l1, b_ref, ROW_SPINE, true, true) {
        None => {
            out.escape_row(s, ra, rb, kind);
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
        },
        Some(found) => found,
    };
    let ghost ss = *s;
    proof {
        reveal_with_fuel(rw_below, 2);
        lemma_typ_below_mono(typ_of(*fa), s0.limit(), ss.limit());
        lemma_typ_below_mono(typ_of(*ma), s0.limit(), ss.limit());
        lemma_rw_below_mono(rw_of(*na), s0.limit(), ss.limit());
    }
    let first = out.entry_start();
    let e = unify_flag(s, out, l1.as_str(), ma, &mb);
    if !e.plain {
        proof {
            lemma_rw_below_mono(rw_of(*ra), s0.limit(), s.limit());
            lemma_rw_below_mono(rw_of(*rb), s0.limit(), s.limit());
        }
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(e.gap@) };
    }
    let ghost s1 = *s;
    proof {
        lemma_typ_below_mono(typ_of(*fa), ss.limit(), s1.limit());
        lemma_typ_below_mono(typ_of(fb), ss.limit(), s1.limit());
        if lacks_kept(&ss) {
            lemma_kept_same_rows(&ss, &s1);
        }
    }
    let c = unify_plain(s, out, fa, &fb, fuel - 1);
    let ghost ec = out.assumed();
    let dflt = Origin::default();
    let at_a: &Origin = match a_ref {
        Row::Extend { at, .. } => at,
        _ => &dflt,
    };
    out.entry_done(first, at_a, &dflt);
    let ghost s2 = *s;
    proof {
        lemma_rw_below_mono(rw_of(*na), ss.limit(), s2.limit());
        lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s2.limit());
    }
    let d = unify_rows(s, out, na, &b_rest, kind, fuel, spine - 1);
    proof {
        if c.plain && d.plain {
            lemma_good_trans(&s0, &ss, &s1);
            lemma_good_trans(&s0, &s1, &s2);
            lemma_good_trans(&s0, &s2, s);
            if fin(&s0) {
                assert(fin(&ss));
                assert(fin(&s1));
                assert(fin(&s2));
            }
            if e.clean && c.clean && d.clean {
                let ed = out.assumed();
                assert forall|sf: Store, n: nat|
                    extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                    &sf,
                    rw_of(*ra),
                    rw_of(*rb),
                    n,
                ) && hyp(&sf, ed, n) by {
                    reveal_with_fuel(eqv_rw, 2);
                    lemma_extends_trans(&ss, &s1, &sf);
                    lemma_extends_trans(&s1, s, &sf);
                    lemma_extends_trans(&s2, s, &sf);
                    lemma_extends_trans(&ss, s, &sf);
                    lemma_extends_trans(&s0, &ss, &sf);
                    lemma_extends_trans(&s0, s, &sf);
                    lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(mb), n);
                    lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(fb), n);
                    lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(b_rest), n);
                    if n > 0 {
                        let m = (n - 1) as nat;
                        lemma_hyp_mono(&sf, ea, m);
                        lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(mb), m);
                        lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(fb), m);
                        lemma_gives_rw_use(s, &sf, ec, ed, rw_of(*na), rw_of(b_rest), m);
                        lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                        let k = choose|k: nat|
                            rfind_m(&ss, rw_of(*b_ref), l1@, k) == Some(
                                (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                            );
                        lemma_rfind_m_ext(&ss, &sf, rw_of(*b_ref), l1@, k);
                        lemma_rfind_m_of_res_eq(&sf, rw_of(*rb), rw_of(*b_ref), l1@, k);
                        assert(eqv_swap(
                            &sf,
                            l1@,
                            typ_of(*fa),
                            typ_of(*ma),
                            rw_of(*na),
                            rw_of(*rb),
                            m,
                        ));
                        lemma_swap_head_l(
                            &sf,
                            rw_of(*ra),
                            rw_of(*rb),
                            l1@,
                            typ_of(*fa),
                            typ_of(*ma),
                            rw_of(*na),
                            n,
                        );
                    }
                }
            }
        }
    }
    Run {
        clean: e.clean && c.clean && d.clean,
        plain: c.plain && d.plain,
        refuted: e.refuted || c.refuted || d.refuted,
        unclaimed: true,
        gap: Ghost(if !c.plain { gap_after(true, c) } else { gap_after(true, d) }),
    }
}

/// An entry of uncertain presence met a row that lacks its label: once the entry is absent and
/// the row behind it meets the other row, the two rows are equal under every store that extends
/// the result.
proof fn lemma_mirror_absent_gives(
    s0: &Store,
    sp: &Store,
    s: &Store,
    ea: Set<(Typ, Typ)>,
    ed: Set<(Typ, Typ)>,
    ra: Rw,
    rb: Rw,
    a_ref: Rw,
    b_ref: Rw,
    l: Seq<char>,
    ta: Typ,
    rna: Rw,
)
    requires
        good(s0, sp),
        good(sp, s),
        gives_rw(s, ea, ed, rna, rb),
        rres(s0, ra) == Some(a_ref),
        rres(s0, rb) == Some(b_ref),
        a_ref is Maybe,
        b_ref is Ext,
        a_ref->Maybe_0 == l,
        *a_ref->Maybe_1 == ta,
        *a_ref->Maybe_4 == rna,
        rl_ex(s0, b_ref, l),
        res(sp, ta) == Some(Typ::Bool),
    ensures
        gives_rw(s, ea, ed, ra, rb),
{
    assert forall|sf: Store, n: nat|
        extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(&sf, ra, rb, n)
            && hyp(&sf, ed, n) by {
        reveal_with_fuel(eqv_rw, 2);
        lemma_extends_trans(sp, s, &sf);
        lemma_extends_trans(s0, s, &sf);
        lemma_gives_rw_use(s, &sf, ea, ed, rna, rb, n);
        if n > 0 {
            let m = (n - 1) as nat;
            lemma_hyp_mono(&sf, ea, m);
            lemma_gives_rw_use(s, &sf, ea, ed, rna, rb, m);
            lemma_rres_ext(s0, &sf, ra, a_ref);
            lemma_rres_ext(s0, &sf, rb, b_ref);
            lemma_rres_of_stuck(&sf, a_ref);
            lemma_rres_of_stuck(&sf, b_ref);
            lemma_res_ext(sp, &sf, ta, Typ::Bool);
            lemma_res_of_stuck(&sf, Typ::Bool);
        }
    }
}

/// An entry of uncertain presence met a row that has its label: once the entry is present, and
/// its flag, its field and the rows behind the entries are unified, the two rows are equal under
/// every store that extends the result.
proof fn lemma_mirror_found_gives(
    s0: &Store,
    sp: &Store,
    s1: &Store,
    s2: &Store,
    s: &Store,
    ea: Set<(Typ, Typ)>,
    ec: Set<(Typ, Typ)>,
    ed: Set<(Typ, Typ)>,
    ra: Rw,
    rb: Rw,
    a_ref: Rw,
    b_ref: Rw,
    l: Seq<char>,
    ta: Typ,
    (tfa, tma, rna): (Typ, Typ, Rw),
    (tfb, tmb, rb_rest): (Typ, Typ, Rw),
)
    requires
        good(s0, sp),
        good(sp, s1),
        good(s1, s2),
        good(s2, s),
        gives(s1, ea, ea, tma, tmb),
        gives(s2, ea, ec, tfa, tfb),
        gives_rw(s, ec, ed, rna, rb_rest),
        rres(s0, ra) == Some(a_ref),
        rres(s0, rb) == Some(b_ref),
        a_ref == Rw::Maybe(l, Box::new(ta), Box::new(tfa), Box::new(tma), Box::new(rna)),
        b_ref is Ext,
        res(sp, ta) == Some(Typ::Unit),
        exists|k: nat| rfind_m(s0, b_ref, l, k) == Some((tfb, tmb, rb_rest)),
    ensures
        gives_rw(s, ea, ed, ra, rb),
{
    assert forall|sf: Store, n: nat|
        extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(&sf, ra, rb, n)
            && hyp(&sf, ed, n) by {
        reveal_with_fuel(eqv_rw, 2);
        lemma_extends_trans(sp, s1, &sf);
        lemma_extends_trans(s1, s, &sf);
        lemma_extends_trans(s2, s, &sf);
        lemma_extends_trans(sp, s, &sf);
        lemma_extends_trans(s0, sp, &sf);
        lemma_extends_trans(s0, s, &sf);
        lemma_gives_use(s1, &sf, ea, ea, tma, tmb, n);
        lemma_gives_use(s2, &sf, ea, ec, tfa, tfb, n);
        lemma_gives_rw_use(s, &sf, ec, ed, rna, rb_rest, n);
        if n > 0 {
            let m = (n - 1) as nat;
            lemma_hyp_mono(&sf, ea, m);
            lemma_gives_use(s1, &sf, ea, ea, tma, tmb, m);
            lemma_gives_use(s2, &sf, ea, ec, tfa, tfb, m);
            lemma_gives_rw_use(s, &sf, ec, ed, rna, rb_rest, m);
            lemma_rres_ext(s0, &sf, ra, a_ref);
            lemma_rres_ext(s0, &sf, rb, b_ref);
            lemma_rres_of_stuck(&sf, a_ref);
            lemma_rres_of_stuck(&sf, b_ref);
            lemma_res_of_stuck(sp, Typ::Unit);
            lemma_res_ext(sp, &sf, ta, Typ::Unit);
            lemma_res_of_stuck(&sf, Typ::Unit);
            let k = choose|k: nat| rfind_m(s0, b_ref, l, k) == Some((tfb, tmb, rb_rest));
            lemma_rfind_m_ext(s0, &sf, b_ref, l, k);
            lemma_rfind_m_of_res_eq(&sf, rb, b_ref, l, k);
            assert(eqv_swap(&sf, l, tfa, tma, rna, rb, m));
            lemma_swap_head_l(&sf, ra, rb, l, tfa, tma, rna, n);
        }
    }
}

/// Unifies an entry of uncertain presence with an extension that has another label, as
/// `Unifier::unify_row` does for an entry: its label is looked for in the other row, past the
/// extension. A label found there makes the entry present, and the flags, the fields and the rows
/// without the entry are unified. A row that has no such label and ends in `Empty` or in a row
/// variable that lacks it makes the entry absent, and the rest of the entry meets the other row.
/// A row that would have to grow (the old code grows it with an entry of uncertain presence, which
/// `eqv_rw` cannot find again) goes to the rest of the unifier. No claim about substitutions is
/// made for a run that took this path: it is `unclaimed`.
#[verifier::rlimit(200)]
#[allow(clippy::too_many_arguments)]
pub(in crate::plain) fn unify_mirror<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    kind: RowKind,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Maybe,
        b_ref is Extend,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        (r.plain || r.refuted) ==> r.unclaimed,
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && fin(&*old(s)) && ent_xf(&*old(s), rw_of(*a_ref)) && xf_t(
            full(&*old(s), Typ::Record(rw_of(*rb))),
        ) ==> mg_res(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 1nat,
{
    let ghost s0 = *s;
    proof {
        if in_fragment(&s0, Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) {
            lemma_rres_no_rec(&s0, rw_of(*ra));
            lemma_rres_no_rec(&s0, rw_of(*rb));
        }
    }
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    let ghost admitted = fin(&s0) && ent_xf(&s0, rw_of(*a_ref)) && xf_t(full(&s0, xb));
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
        reveal_with_fuel(rw_below, 2);
        if admitted {
            lemma_xf_rows_head(&s0, rw_of(*rb), rw_of(*b_ref));
        }
    }
    let (l1, pa, fa, ma, na) = entry_parts(a_ref);
    let ghost rna = Typ::Record(rw_of(*na));
    if !out.within_row_budget(s, b_ref) {
        out.too_complex(s);
        return Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) };
    }
    let ghost ea = out.assumed();
    match surface(s, out, l1, b_ref, ROW_SPINE, true, false) {
        None => {
            if !row_lacks(s, b_ref, l1, ROW_SPINE) {
                out.escape_row(s, ra, rb, kind);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Mirror) };
            }
            if !absent_pres(s, out, &pa) {
                out.escape_row(s, ra, rb, kind);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
            }
            let ghost sp = *s;
            proof {
                if admitted {
                    lemma_mirror_absent_parts(
                        &s0,
                        rw_of(*ra),
                        rw_of(*rb),
                        rw_of(*a_ref),
                        rw_of(*b_ref),
                    );
                    lemma_mg_mid_start(&s0, xa, xb);
                    lemma_mg_pres_step(&s0, &s0, &sp, xa, xb, typ_of(pa), Typ::Bool);
                    lemma_mg_part_sub(&s0, &sp, xa, xb, rna, xb);
                }
                lemma_rw_below_mono(rw_of(*ra), s0.limit(), sp.limit());
                lemma_rw_below_mono(rw_of(*rb), s0.limit(), sp.limit());
                lemma_rw_below_mono(rw_of(*na), s0.limit(), sp.limit());
                if lacks_kept(&s0) {
                    lemma_kept_same_rows(&s0, &sp);
                }
                lemma_rres_ext(&s0, &sp, rw_of(*rb), rw_of(*b_ref));
                lemma_rres_of_stuck(&sp, rw_of(*b_ref));
            }
            let d = unify_rows(s, out, na, rb, kind, fuel, spine - 1);
            proof {
                if d.plain {
                    lemma_good_trans(&s0, &sp, s);
                    if d.clean && admitted {
                        lemma_mg_part_step(&s0, &sp, s, xa, xb, rna, xb);
                        lemma_mg_mid_res(&s0, s, xa, xb);
                    }
                    if d.clean {
                        let (a_rw, ta) = (rw_of(*a_ref), typ_of(pa));
                        lemma_mirror_absent_gives(
                            &s0,
                            &sp,
                            s,
                            ea,
                            out.assumed(),
                            rw_of(*ra),
                            rw_of(*rb),
                            a_rw,
                            rw_of(*b_ref),
                            l1@,
                            ta,
                            rw_of(*na),
                        );
                    }
                    if fin(&s0) {
                        assert(fin(&sp));
                    }
                }
            }
            Run { clean: d.clean, plain: d.plain, refuted: d.refuted, unclaimed: true, gap: Ghost(gap_after(true, d)) }
        },
        Some((fb, mb, b_rest)) => {
            let ghost ss = *s;
            let ghost rnb = Typ::Record(rw_of(b_rest));
            proof {
                assert(ss == s0);
                if admitted {
                    let k = choose|k: nat|
                        rfind_k(&s0, rw_of(*b_ref), l1@, k) == Some(
                            (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                        );
                    lemma_mirror_found_parts(
                        &s0,
                        rw_of(*ra),
                        rw_of(*rb),
                        rw_of(*a_ref),
                        rw_of(*b_ref),
                        k,
                        typ_of(fb),
                        typ_of(mb),
                        rw_of(b_rest),
                    );
                    lemma_mg_mid_start(&s0, xa, xb);
                }
                lemma_typ_below_mono(typ_of(*fa), s0.limit(), ss.limit());
                lemma_typ_below_mono(typ_of(*ma), s0.limit(), ss.limit());
                lemma_rw_below_mono(rw_of(*na), s0.limit(), ss.limit());
            }
            if !unify_pres(s, out, &pa, &Ty::Unit) {
                out.escape_row(s, ra, rb, kind);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
            }
            let ghost sp = *s;
            proof {
                if admitted {
                    lemma_mg_pres_step(&s0, &s0, &sp, xa, xb, typ_of(pa), Typ::Unit);
                }
                lemma_typ_below_mono(typ_of(*ma), ss.limit(), sp.limit());
                lemma_typ_below_mono(typ_of(mb), ss.limit(), sp.limit());
                if lacks_kept(&ss) {
                    lemma_kept_same_rows(&ss, &sp);
                }
            }
            let e = unify_flag(s, out, l1.as_str(), ma, &mb);
            if !e.plain {
                proof {
                    lemma_rw_below_mono(rw_of(*ra), s0.limit(), s.limit());
                    lemma_rw_below_mono(rw_of(*rb), s0.limit(), s.limit());
                }
                out.escape_row(s, ra, rb, kind);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(e.gap@) };
            }
            let ghost s1 = *s;
            proof {
                if admitted && e.clean {
                    lemma_mg_flag_step(&s0, &sp, &s1, xa, xb, typ_of(*ma), typ_of(mb));
                    lemma_extends_trans(&s0, &sp, &s1);
                    lemma_mg_part_sub(&s0, &s1, xa, xb, typ_of(*fa), typ_of(fb));
                }
                lemma_typ_below_mono(typ_of(*fa), sp.limit(), s1.limit());
                lemma_typ_below_mono(typ_of(fb), sp.limit(), s1.limit());
                if lacks_kept(&sp) {
                    lemma_kept_same_rows(&sp, &s1);
                }
            }
            let c = unify_plain(s, out, fa, &fb, fuel - 1);
            let ghost ec = out.assumed();
            let ghost s2 = *s;
            proof {
                lemma_rw_below_mono(rw_of(*na), ss.limit(), s2.limit());
                lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s2.limit());
                if admitted && e.clean && c.plain && c.clean {
                    lemma_xf_rows_field(
                        &s0,
                        &s1,
                        &s2,
                        xa,
                        xb,
                        typ_of(*fa),
                        typ_of(fb),
                        rna,
                        rnb,
                    );
                }
            }
            let d = unify_rows(s, out, na, &b_rest, kind, fuel, spine - 1);
            proof {
                if admitted && e.clean && c.plain && c.clean && d.plain && d.clean {
                    lemma_extends_trans(&s0, &s1, &s2);
                    lemma_mg_part_step(&s0, &s2, s, xa, xb, rna, rnb);
                    lemma_mg_mid_res(&s0, s, xa, xb);
                }
                if c.plain && d.plain {
                    lemma_good_trans(&s0, &sp, &s1);
                    lemma_good_trans(&s0, &s1, &s2);
                    lemma_good_trans(&s0, &s2, s);
                    if fin(&s0) {
                        assert(fin(&sp));
                        assert(fin(&s1));
                        assert(fin(&s2));
                    }
                    if e.clean && c.clean && d.clean {
                        lemma_mirror_found_gives(
                            &s0,
                            &sp,
                            &s1,
                            &s2,
                            s,
                            ea,
                            ec,
                            out.assumed(),
                            rw_of(*ra),
                            rw_of(*rb),
                            rw_of(*a_ref),
                            rw_of(*b_ref),
                            l1@,
                            typ_of(pa),
                            (typ_of(*fa), typ_of(*ma), rw_of(*na)),
                            (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                        );
                    }
                }
            }
            Run {
                clean: e.clean && c.clean && d.clean,
                plain: c.plain && d.plain,
                refuted: e.refuted || c.refuted || d.refuted,
                unclaimed: true,
                gap: Ghost(if !c.plain { gap_after(true, c) } else { gap_after(true, d) }),
            }
        },
    }
}

/// Unifies an entry of uncertain presence with the closed end of the other row, as
/// `Unifier::unify_row` does: the entry is absent, and the row behind it meets the closed end.
/// `a_ref` and `b_ref` are what `ra` and `rb` read as, one of them the entry and the other the
/// closed end. A presence that is not a variable with no kinds is handed to
/// `Unifier::unify_row`. The run is `unclaimed`; step 2 (`mg_res`) is claimed when the record of
/// the row behind the entry is in the class `xf_t`.
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub(in crate::plain) fn unify_absent<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    kind: RowKind,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        spine > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Maybe && b_ref is Empty || a_ref is Empty && b_ref is Maybe,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        (r.plain || r.refuted) ==> r.unclaimed,
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        r.plain && r.clean ==> closed_ex(&*final(s), rw_of(*ra)) && closed_ex(
            &*final(s),
            rw_of(*rb),
        ),
        r.plain && r.clean ==> {
            let h = if a_ref is Maybe {
                rw_of(*a_ref)
            } else {
                rw_of(*b_ref)
            };
            &&& gone(&*final(s), h)
            &&& rl_ex(&*final(s), rest_of(h), h->Maybe_0)
        },
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && fin(&*old(s)) && xf_t(
            full(
                &*old(s),
                Typ::Record(
                    rest_of(
                        if a_ref is Maybe {
                            rw_of(*a_ref)
                        } else {
                            rw_of(*b_ref)
                        },
                    ),
                ),
            ),
        ) ==> mg_res(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 0nat,
{
    let ghost s0 = *s;
    proof {
        if in_fragment(&s0, Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) {
            lemma_rres_no_rec(&s0, rw_of(*ra));
            lemma_rres_no_rec(&s0, rw_of(*rb));
        }
    }
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
        reveal_with_fuel(rw_below, 2);
    }
    let left = matches!(a_ref, Row::Maybe { .. });
    let entry: &Row = if left { a_ref } else { b_ref };
    let (_, pres, _, _, behind) = entry_parts(entry);
    let ghost (sub_a, sub_b) = if left {
        (Typ::Record(rw_of(*behind)), xb)
    } else {
        (xa, Typ::Record(rw_of(*behind)))
    };
    let ghost admitted = fin(&s0) && xf_t(full(&s0, Typ::Record(rw_of(*behind))));
    proof {
        if admitted {
            lemma_absent_parts(&s0, rw_of(*ra), rw_of(*rb), rw_of(*entry), left);
        }
    }
    if !absent_pres(s, out, &pres) {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    let ghost sp = *s;
    let ghost ea = out.assumed();
    proof {
        if admitted {
            lemma_mg_mid_start(&s0, xa, xb);
            lemma_mg_pres_step(&s0, &s0, &sp, xa, xb, typ_of(pres), Typ::Bool);
            lemma_mg_part_sub(&s0, &sp, xa, xb, sub_a, sub_b);
        }
    }
    proof {
        lemma_rw_below_mono(rw_of(*ra), s0.limit(), sp.limit());
        lemma_rw_below_mono(rw_of(*rb), s0.limit(), sp.limit());
        lemma_rw_below_mono(rw_of(*behind), s0.limit(), sp.limit());
        if lacks_kept(&s0) {
            lemma_kept_same_rows(&s0, &sp);
        }
        let (closed_ref, closed_row) = if left {
            (b_ref, rb)
        } else {
            (a_ref, ra)
        };
        lemma_rres_ext(&s0, &sp, rw_of(*closed_row), rw_of(*closed_ref));
        lemma_rres_of_stuck(&sp, rw_of(*closed_ref));
    }
    let d = if left {
        unify_rows(s, out, behind, rb, kind, fuel, spine - 1)
    } else {
        unify_rows(s, out, ra, behind, kind, fuel, spine - 1)
    };
    proof {
        if d.plain {
            lemma_good_trans(&s0, &sp, s);
            if d.clean && admitted {
                lemma_mg_part_step(&s0, &sp, s, xa, xb, sub_a, sub_b);
                lemma_mg_mid_res(&s0, s, xa, xb);
            }
            if d.clean {
                let h = if left {
                    rw_of(*a_ref)
                } else {
                    rw_of(*b_ref)
                };
                assert(rest_of(h) == rw_of(*behind));
                assert(gone(&sp, h));
                lemma_gone_ext(&sp, s, h);
                let m = choose|m: nat| closed_rd(&*s, rw_of(*behind), m);
                assert(closed_rd(&*s, h, m));
                lemma_closed_rl(&*s, rw_of(*behind), h->Maybe_0, m);
                lemma_closed_of_rres(&s0, &*s, if left { rw_of(*ra) } else { rw_of(*rb) }, h, m);
                lemma_closed_of_rres(
                    &s0,
                    &*s,
                    if left { rw_of(*rb) } else { rw_of(*ra) },
                    Rw::Empty,
                    0,
                );
                let ed = out.assumed();
                let (rest_a, rest_b) = if left {
                    (rw_of(*behind), rw_of(*rb))
                } else {
                    (rw_of(*ra), rw_of(*behind))
                };
                assert forall|sf: Store, n: nat|
                    extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv_rw(
                    &sf,
                    rw_of(*ra),
                    rw_of(*rb),
                    n,
                ) && hyp(&sf, ed, n) by {
                    reveal_with_fuel(eqv_rw, 2);
                    lemma_extends_trans(&sp, s, &sf);
                    lemma_extends_trans(&s0, s, &sf);
                    lemma_gives_rw_use(s, &sf, ea, ed, rest_a, rest_b, n);
                    if n > 0 {
                        let m = (n - 1) as nat;
                        lemma_hyp_mono(&sf, ea, m);
                        lemma_gives_rw_use(s, &sf, ea, ed, rest_a, rest_b, m);
                        lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                        lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                        let tp = typ_of(pres);
                        lemma_res_ext(&sp, &sf, tp, Typ::Bool);
                        lemma_res_of_stuck(&sf, Typ::Bool);
                    }
                }
            }
            if fin(&s0) {
                assert(fin(&sp));
            }
        }
    }
    Run { clean: d.clean, plain: d.plain, refuted: d.refuted, unclaimed: true, gap: Ghost(gap_after(true, d)) }
}

} // verus!
