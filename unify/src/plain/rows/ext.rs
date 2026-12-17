//! Unifying two rows that both start with an extension: of one label, or of two labels where
//! the second row's entry is found further down the first.

use super::*;
use vstd::prelude::*;

verus! {

/// `unify_rows` on two extensions whose labels differ: `surface` finds the first's label in the
/// second row, and the flags, the fields and the rows without the two entries are unified.
#[verifier::rlimit(500)]
#[verifier::spinoff_prover]
#[allow(unused_variables, clippy::too_many_arguments)]
pub(in crate::plain) fn unify_ext_swap<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    variant: bool,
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
        b_ref is Extend,
        rw_of(*a_ref)->Ext_0 != rw_of(*b_ref)->Ext_0,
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
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) ==> exists|
                sg2: Subst,
            |
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies_rw(sg, rw_of(*ra), rw_of(*rb)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && xf_in(
            &*old(s),
            Typ::Record(rw_of(*ra)),
            Typ::Record(rw_of(*rb)),
        ) ==> mg_out(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 1nat,
{
    let ghost s0 = *s;
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_agree_self();
        lemma_rres_stuck(&s0, rw_of(*ra), rw_of(*a_ref));
        lemma_rres_stuck(&s0, rw_of(*rb), rw_of(*b_ref));
        if xf_in(&s0, xa, xb) {
            lemma_xf_rows_head(&s0, rw_of(*ra), rw_of(*a_ref));
            lemma_xf_rows_head(&s0, rw_of(*rb), rw_of(*b_ref));
        }
    }
    match (a_ref, b_ref) {
        (
            Row::Extend { label: l1, field: f1, method: m1, at: at1, rest: r1 },
            Row::Extend { label: l2, field: f2, method: m2, at: at2, rest: r2 },
        ) => {
            let (fa, ma, na): (&Ty, &Ty, &Row) = (f1, m1, r1);
            proof {
                assert(rw_of(*a_ref) == Rw::Ext(
                    l1@,
                    Box::new(typ_of(*fa)),
                    Box::new(typ_of(*ma)),
                    Box::new(rw_of(*na)),
                ));
                assert(rw_of(*b_ref) == Rw::Ext(
                    l2@,
                    Box::new(typ_of(**f2)),
                    Box::new(typ_of(**m2)),
                    Box::new(rw_of(**r2)),
                ));
            }
            if !out.within_row_budget(s, b_ref) {
                out.too_complex(s);
                return Run { clean: false, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
            }
            let ghost ea = out.assumed();
            proof {
                if in_fragment(&s0, xa, xb) {
                    lemma_rres_no_rec(&s0, rw_of(*ra));
                    lemma_rres_no_rec(&s0, rw_of(*rb));
                }
            }
            let (fb, mb, b_rest): (Ty, Ty, Row) = match surface(
                s,
                out,
                l1,
                b_ref,
                ROW_SPINE,
                false,
                true,
            ) {
                None => {
                    if row_lacks(s, b_ref, l1, ROW_SPINE) {
                        out.unexpected_label(s, l1, a_ref, b_ref, variant);
                        return Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) };
                    }
                    out.escape_row(s, ra, rb, variant);
                    return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
                },
                Some(found) => found,
            };
            let ghost ss = *s;
            proof {
                lemma_typ_below_mono(typ_of(*fa), s0.limit(), ss.limit());
                lemma_typ_below_mono(typ_of(*ma), s0.limit(), ss.limit());
                lemma_rw_below_mono(rw_of(*na), s0.limit(), ss.limit());
                if xf_in(&s0, xa, xb) {
                    lemma_mg_mid_grow(
                        &s0,
                        &ss,
                        rw_of(*ra),
                        rw_of(*rb),
                        l1@,
                        typ_of(*fa),
                        typ_of(*ma),
                        rw_of(*na),
                        rw_of(*b_ref),
                    );
                    lemma_xf_part_self(&s0, xa, xb);
                    lemma_mg_part_sub(&s0, &ss, xa, xb, xa, xb);
                    lemma_rres_ext(&s0, &ss, rw_of(*ra), rw_of(*a_ref));
                    lemma_rres_ext(&s0, &ss, rw_of(*rb), rw_of(*b_ref));
                    lemma_rres_of_stuck(&ss, rw_of(*a_ref));
                    lemma_rres_of_stuck(&ss, rw_of(*b_ref));
                }
            }
            let first = out.entry_start();
            proof {
                if in_fragment(&s0, xa, xb) {
                    assert(frag_store(&ss) && no_rec(typ_of(*ma)) && no_rec(typ_of(mb)));
                }
            }
            let e = unify_flag(s, out, l1.as_str(), ma, &mb);
            if !e.plain {
                proof {
                    lemma_rw_below_mono(rw_of(*ra), s0.limit(), s.limit());
                    lemma_rw_below_mono(rw_of(*rb), s0.limit(), s.limit());
                }
                out.escape_row(s, ra, rb, variant);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(e.gap@) };
            }
            let ghost s1 = *s;
            proof {
                lemma_typ_below_mono(typ_of(*fa), ss.limit(), s1.limit());
                lemma_typ_below_mono(typ_of(fb), ss.limit(), s1.limit());
                if lacks_kept(&ss) {
                    lemma_kept_same_rows(&ss, &s1);
                }
                if e.clean && xf_in(&s0, xa, xb) {
                    lemma_xf_rows_flag(
                        &ss,
                        &s1,
                        rw_of(*ra),
                        rw_of(*rb),
                        l1@,
                        typ_of(*fa),
                        typ_of(*ma),
                        rw_of(*na),
                        rw_of(*b_ref),
                        typ_of(fb),
                        typ_of(mb),
                        rw_of(b_rest),
                    );
                }
            }
            proof {
                if in_fragment(&s0, xa, xb) {
                    assert(in_fragment(&s1, typ_of(*fa), typ_of(fb)));
                }
            }
            let c = unify_plain(s, out, fa, &fb, fuel - 1);
            let ghost ec = out.assumed();
            out.entry_done(first, at1, &Origin::default());
            let ghost s2 = *s;
            proof {
                lemma_rw_below_mono(rw_of(*na), ss.limit(), s2.limit());
                lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s2.limit());
                if e.clean && c.plain && c.clean && xf_in(&s0, xa, xb) {
                    lemma_xf_rows_field(
                        &ss,
                        &s1,
                        &s2,
                        xa,
                        xb,
                        typ_of(*fa),
                        typ_of(fb),
                        Typ::Record(rw_of(*na)),
                        Typ::Record(rw_of(b_rest)),
                    );
                }
            }
            proof {
                if in_fragment(&s0, xa, xb) && c.plain {
                    assert(in_fragment(&s2, Typ::Record(rw_of(*na)), Typ::Record(rw_of(b_rest))));
                }
            }
            let d = unify_rows(s, out, na, &b_rest, variant, fuel, spine - 1);
            proof {
                if e.clean && c.plain && c.clean && d.plain && d.clean && xf_in(&s0, xa, xb) {
                    lemma_extends_trans(&ss, &s1, &s2);
                    lemma_xf_rows_rest(
                        &ss,
                        &s2,
                        s,
                        xa,
                        xb,
                        Typ::Record(rw_of(*na)),
                        Typ::Record(rw_of(b_rest)),
                    );
                    lemma_extends_trans(&ss, &s2, s);
                    lemma_mg_out_seq(&s0, &ss, s, xa, xb);
                }
            }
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
                            lemma_gives_rw_use(
                                s,
                                &sf,
                                ec,
                                ed,
                                rw_of(*na),
                                rw_of(b_rest),
                                n,
                            );
                            if n > 0 {
                                let m = (n - 1) as nat;
                                lemma_hyp_mono(&sf, ea, m);
                                lemma_gives_use(&s1, &sf, ea, ea, typ_of(*ma), typ_of(mb), m);
                                lemma_gives_use(&s2, &sf, ea, ec, typ_of(*fa), typ_of(fb), m);
                                lemma_gives_rw_use(
                                    s,
                                    &sf,
                                    ec,
                                    ed,
                                    rw_of(*na),
                                    rw_of(b_rest),
                                    m,
                                );
                                lemma_rres_ext(&s0, &sf, rw_of(*ra), rw_of(*a_ref));
                                lemma_rres_ext(&s0, &sf, rw_of(*rb), rw_of(*b_ref));
                                lemma_rres_of_stuck(&sf, rw_of(*a_ref));
                                lemma_rres_of_stuck(&sf, rw_of(*b_ref));
                                let k = choose|k: nat|
                                    rfind_k(&ss, rw_of(*b_ref), l1@, k) == Some(
                                        (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                                    );
                                lemma_rfind_ext(&ss, &sf, rw_of(*b_ref), l1@, k);
                                lemma_rfind_of_res_eq(&sf, rw_of(*rb), rw_of(*b_ref), l1@, k);
                                lemma_rfind_k_m(&sf, rw_of(*rb), l1@, k);
                                assert(eqv_swap(
                                    &sf,
                                    l1@,
                                    typ_of(*fa),
                                    typ_of(*ma),
                                    rw_of(*na),
                                    rw_of(*rb),
                                    m,
                                ));
                            }
                        }
                    }
                    if !c.unclaimed && !d.unclaimed {
                        let k = choose|k: nat|
                            rfind_k(&ss, rw_of(*b_ref), l1@, k) == Some(
                                (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                            );
                        assert(extends(&s0, &ss));
                        lemma_rres_ext(&s0, &ss, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &ss, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&ss, rw_of(*a_ref));
                        lemma_rres_of_stuck(&ss, rw_of(*b_ref));
                        lemma_rw_below_mono(rw_of(*ra), s0.limit(), ss.limit());
                        lemma_rw_below_mono(rw_of(*rb), s0.limit(), ss.limit());
                        assert forall|sg: Subst|
                            respects(sg, &s0) && unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) implies exists|sg2: Subst|
                            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                            lemma_apply_rres(sg, &s0, rw_of(*ra), rw_of(*a_ref));
                            lemma_apply_rres(sg, &s0, rw_of(*rb), rw_of(*b_ref));
                            lemma_kr_all_via(
                                apply_rw(sg, rw_of(*ra)),
                                apply_rw(sg, rw_of(*rb)),
                                apply_rw(sg, rw_of(*a_ref)),
                                apply_rw(sg, rw_of(*b_ref)),
                            );
                            lemma_kr_all_find(
                                l1@,
                                apply(sg, typ_of(*fa)),
                                apply(sg, typ_of(*ma)),
                                apply_rw(sg, rw_of(*na)),
                                apply_rw(sg, rw_of(*b_ref)),
                            );
                            let sg_s = choose|sg_s: Subst|
                                respects(sg_s, &ss) && agree(sg, sg_s, s0.limit());
                            lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*ra));
                            lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*rb));
                            lemma_unify_rows_swap(
                                sg_s,
                                &ss,
                                rw_of(*ra),
                                rw_of(*rb),
                                rw_of(*b_ref),
                                l1@,
                                typ_of(*fa),
                                typ_of(*ma),
                                rw_of(*na),
                                typ_of(fb),
                                typ_of(mb),
                                rw_of(b_rest),
                                k,
                            );
                            assert(unifies(sg_s, typ_of(*ma), typ_of(mb)));
                            assert(respects(sg_s, &s1));
                            assert(unifies(sg_s, typ_of(*fa), typ_of(fb)));
                            let sg_c = choose|sg_c: Subst|
                                respects(sg_c, &s2) && agree(sg_s, sg_c, s1.limit());
                            lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                            lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s1.limit());
                            lemma_apply_rw_agree(sg_s, sg_c, s1.limit(), rw_of(*na));
                            lemma_apply_rw_agree(sg_s, sg_c, s1.limit(), rw_of(b_rest));
                            assert(unifies_rw(sg_c, rw_of(*na), rw_of(b_rest)));
                            let sg_d = choose|sg_d: Subst|
                                respects(sg_d, &*s) && agree(sg_c, sg_d, s2.limit());
                            lemma_agree_trans(
                                sg,
                                sg_s,
                                sg_c,
                                s0.limit(),
                                s1.limit(),
                                s0.limit(),
                            );
                            lemma_agree_trans(
                                sg,
                                sg_c,
                                sg_d,
                                s0.limit(),
                                s2.limit(),
                                s0.limit(),
                            );
                        }
                        if e.refuted || c.refuted || d.refuted {
                            assert forall|sg: Subst| respects(sg, &s0) implies !unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) by {
                                if unifies_rw(sg, rw_of(*ra), rw_of(*rb)) {
                                    lemma_apply_rres(sg, &s0, rw_of(*ra), rw_of(*a_ref));
                                    lemma_apply_rres(sg, &s0, rw_of(*rb), rw_of(*b_ref));
                                    lemma_kr_all_via(
                                        apply_rw(sg, rw_of(*ra)),
                                        apply_rw(sg, rw_of(*rb)),
                                        apply_rw(sg, rw_of(*a_ref)),
                                        apply_rw(sg, rw_of(*b_ref)),
                                    );
                                    lemma_kr_all_find(
                                        l1@,
                                        apply(sg, typ_of(*fa)),
                                        apply(sg, typ_of(*ma)),
                                        apply_rw(sg, rw_of(*na)),
                                        apply_rw(sg, rw_of(*b_ref)),
                                    );
                                    let sg_s = choose|sg_s: Subst|
                                        respects(sg_s, &ss) && agree(sg, sg_s, s0.limit());
                                    lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*ra));
                                    lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*rb));
                                    lemma_unify_rows_swap(
                                        sg_s,
                                        &ss,
                                        rw_of(*ra),
                                        rw_of(*rb),
                                        rw_of(*b_ref),
                                        l1@,
                                        typ_of(*fa),
                                        typ_of(*ma),
                                        rw_of(*na),
                                        typ_of(fb),
                                        typ_of(mb),
                                        rw_of(b_rest),
                                        k,
                                    );
                                    assert(unifies(sg_s, typ_of(*ma), typ_of(mb)));
                                    assert(respects(sg_s, &s1));
                                    assert(unifies(sg_s, typ_of(*fa), typ_of(fb)));
                                    let sg_c = choose|sg_c: Subst|
                                        respects(sg_c, &s2) && agree(sg_s, sg_c, s1.limit());
                                    lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                                    lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s1.limit());
                                    lemma_apply_rw_agree(sg_s, sg_c, s1.limit(), rw_of(*na));
                                    lemma_apply_rw_agree(
                                        sg_s,
                                        sg_c,
                                        s1.limit(),
                                        rw_of(b_rest),
                                    );
                                    assert(unifies_rw(sg_c, rw_of(*na), rw_of(b_rest)));
                                }
                            }
                        }
                    }
                }
            }
            proof {
if !(c.plain && d.plain) && !c.unclaimed && (!c.plain || !d.unclaimed) && (e.refuted || c.refuted
 || (c.plain && d.refuted)) {
                        let k = choose|k: nat|
                            rfind_k(&ss, rw_of(*b_ref), l1@, k) == Some(
                                (typ_of(fb), typ_of(mb), rw_of(b_rest)),
                            );
                        assert(extends(&s0, &ss));
                        lemma_rres_ext(&s0, &ss, rw_of(*ra), rw_of(*a_ref));
                        lemma_rres_ext(&s0, &ss, rw_of(*rb), rw_of(*b_ref));
                        lemma_rres_of_stuck(&ss, rw_of(*a_ref));
                        lemma_rres_of_stuck(&ss, rw_of(*b_ref));
                        lemma_rw_below_mono(rw_of(*ra), s0.limit(), ss.limit());
                        lemma_rw_below_mono(rw_of(*rb), s0.limit(), ss.limit());

                            assert forall|sg: Subst| respects(sg, &s0) implies !unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) by {
                                if unifies_rw(sg, rw_of(*ra), rw_of(*rb)) {
                                    lemma_apply_rres(sg, &s0, rw_of(*ra), rw_of(*a_ref));
                                    lemma_apply_rres(sg, &s0, rw_of(*rb), rw_of(*b_ref));
                                    lemma_kr_all_via(
                                        apply_rw(sg, rw_of(*ra)),
                                        apply_rw(sg, rw_of(*rb)),
                                        apply_rw(sg, rw_of(*a_ref)),
                                        apply_rw(sg, rw_of(*b_ref)),
                                    );
                                    lemma_kr_all_find(
                                        l1@,
                                        apply(sg, typ_of(*fa)),
                                        apply(sg, typ_of(*ma)),
                                        apply_rw(sg, rw_of(*na)),
                                        apply_rw(sg, rw_of(*b_ref)),
                                    );
                                    let sg_s = choose|sg_s: Subst|
                                        respects(sg_s, &ss) && agree(sg, sg_s, s0.limit());
                                    lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*ra));
                                    lemma_apply_rw_agree(sg, sg_s, s0.limit(), rw_of(*rb));
                                    lemma_unify_rows_swap(
                                        sg_s,
                                        &ss,
                                        rw_of(*ra),
                                        rw_of(*rb),
                                        rw_of(*b_ref),
                                        l1@,
                                        typ_of(*fa),
                                        typ_of(*ma),
                                        rw_of(*na),
                                        typ_of(fb),
                                        typ_of(mb),
                                        rw_of(b_rest),
                                        k,
                                    );
                                    assert(unifies(sg_s, typ_of(*ma), typ_of(mb)));
                                    assert(respects(sg_s, &s1));
                                    assert(unifies(sg_s, typ_of(*fa), typ_of(fb)));
                                    if c.plain {
let sg_c = choose|sg_c: Subst|
                                        respects(sg_c, &s2) && agree(sg_s, sg_c, s1.limit());
                                    lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                                    lemma_rw_below_mono(rw_of(b_rest), ss.limit(), s1.limit());
                                    lemma_apply_rw_agree(sg_s, sg_c, s1.limit(), rw_of(*na));
                                    lemma_apply_rw_agree(
                                        sg_s,
                                        sg_c,
                                        s1.limit(),
                                        rw_of(b_rest),
                                    );
                                    assert(unifies_rw(sg_c, rw_of(*na), rw_of(b_rest)));
}
                                }
                            }
                        }
}
            Run {
                clean: e.clean && c.clean && d.clean,
                plain: c.plain && d.plain,
                refuted: e.refuted || c.refuted || (c.plain && d.refuted),
                unclaimed: c.unclaimed || (c.plain && d.unclaimed),
                gap: Ghost(if !c.plain { gap_after(false, c) } else { gap_after(c.unclaimed, d) }),
            }
        },
        _ => {
            proof {
                assert(false);
            }
            Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
    }
}

/// `unify_rows` on two extensions of one label: the flags, the fields and the rests are unified.
#[verifier::rlimit(500)]
#[verifier::spinoff_prover]
#[allow(unused_variables, clippy::too_many_arguments)]
pub(in crate::plain) fn unify_ext_same<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    variant: bool,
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
        b_ref is Extend,
        rw_of(*a_ref)->Ext_0 == rw_of(*b_ref)->Ext_0,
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
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) ==> exists|
                sg2: Subst,
            |
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies_rw(sg, rw_of(*ra), rw_of(*rb)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && xf_in(
            &*old(s),
            Typ::Record(rw_of(*ra)),
            Typ::Record(rw_of(*rb)),
        ) ==> mg_out(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 1nat,
{
    let ghost s0 = *s;
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_agree_self();
        lemma_rres_stuck(&s0, rw_of(*ra), rw_of(*a_ref));
        lemma_rres_stuck(&s0, rw_of(*rb), rw_of(*b_ref));
        if xf_in(&s0, xa, xb) {
            lemma_xf_rows_head(&s0, rw_of(*ra), rw_of(*a_ref));
            lemma_xf_rows_head(&s0, rw_of(*rb), rw_of(*b_ref));
        }
    }
    match (a_ref, b_ref) {
        (
            Row::Extend { label: l1, field: f1, method: m1, at: at1, rest: r1 },
            Row::Extend { label: l2, field: f2, method: m2, at: at2, rest: r2 },
        ) => {
            let (fa, fb): (&Ty, &Ty) = (f1, f2);
            let (ma, mb): (&Ty, &Ty) = (m1, m2);
            let (na, nb): (&Row, &Row) = (r1, r2);
            proof {
                assert(rw_of(*a_ref) == Rw::Ext(
                    l1@,
                    Box::new(typ_of(*fa)),
                    Box::new(typ_of(*ma)),
                    Box::new(rw_of(*na)),
                ));
                assert(rw_of(*b_ref) == Rw::Ext(
                    l2@,
                    Box::new(typ_of(*fb)),
                    Box::new(typ_of(*mb)),
                    Box::new(rw_of(*nb)),
                ));
                assert(l1@ == l2@);
            }
            let ghost ea = out.assumed();
            let first = out.entry_start();
            proof {
                if in_fragment(&s0, xa, xb) {
                    lemma_rres_no_rec(&s0, rw_of(*ra));
                    lemma_rres_no_rec(&s0, rw_of(*rb));
                }
            }
            let e = unify_flag(s, out, l1.as_str(), ma, mb);
            if !e.plain {
                out.escape_row(s, ra, rb, variant);
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(e.gap@) };
            }
            let ghost s1 = *s;
            proof {
                lemma_typ_below_mono(typ_of(*fa), s0.limit(), s1.limit());
                lemma_typ_below_mono(typ_of(*fb), s0.limit(), s1.limit());
                if lacks_kept(&s0) {
                    lemma_kept_same_rows(&s0, &s1);
                }
                if e.clean && xf_in(&s0, xa, xb) {
                    lemma_rfind_one(&s0, rw_of(*b_ref));
                    lemma_xf_rows_flag(
                        &s0,
                        &s1,
                        rw_of(*ra),
                        rw_of(*rb),
                        l1@,
                        typ_of(*fa),
                        typ_of(*ma),
                        rw_of(*na),
                        rw_of(*b_ref),
                        typ_of(*fb),
                        typ_of(*mb),
                        rw_of(*nb),
                    );
                }
            }
            proof {
                if in_fragment(&s0, xa, xb) {
                    assert(in_fragment(&s1, typ_of(*fa), typ_of(*fb)));
                }
            }
            let c = unify_plain(s, out, fa, fb, fuel - 1);
            let ghost ec = out.assumed();
            out.entry_done(first, at1, at2);
            let ghost s2 = *s;
            proof {
                lemma_rw_below_mono(rw_of(*na), s0.limit(), s2.limit());
                lemma_rw_below_mono(rw_of(*nb), s0.limit(), s2.limit());
                if e.clean && c.plain && c.clean && xf_in(&s0, xa, xb) {
                    lemma_xf_rows_field(
                        &s0,
                        &s1,
                        &s2,
                        xa,
                        xb,
                        typ_of(*fa),
                        typ_of(*fb),
                        Typ::Record(rw_of(*na)),
                        Typ::Record(rw_of(*nb)),
                    );
                }
            }
            proof {
                if in_fragment(&s0, xa, xb) && c.plain {
                    assert(in_fragment(&s2, Typ::Record(rw_of(*na)), Typ::Record(rw_of(*nb))));
                }
            }
            let d = unify_rows(s, out, na, nb, variant, fuel, spine - 1);
            proof {
                if e.clean && c.plain && c.clean && d.plain && d.clean && xf_in(&s0, xa, xb) {
                    lemma_extends_trans(&s0, &s1, &s2);
                    lemma_xf_rows_rest(
                        &s0,
                        &s2,
                        s,
                        xa,
                        xb,
                        Typ::Record(rw_of(*na)),
                        Typ::Record(rw_of(*nb)),
                    );
                }
            }
            proof {
                if c.plain && d.plain {
                    lemma_good_trans(&s0, &s1, &s2);
                    lemma_good_trans(&s0, &s2, s);
                    lemma_good_trans(&s1, &s2, s);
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
                            lemma_extends_trans(&s1, s, &sf);
                            lemma_extends_trans(&s2, s, &sf);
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
                            }
                        }
                    }
                    if !c.unclaimed && !d.unclaimed {
                        assert forall|sg: Subst|
                            respects(sg, &s0) && unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) implies exists|sg2: Subst|
                            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                            lemma_unify_rows_cons(
                                sg,
                                &s0,
                                rw_of(*ra),
                                rw_of(*rb),
                                l1@,
                                typ_of(*fa),
                                typ_of(*ma),
                                rw_of(*na),
                                typ_of(*fb),
                                typ_of(*mb),
                                rw_of(*nb),
                            );
                            assert(unifies(sg, typ_of(*ma), typ_of(*mb)));
                            assert(respects(sg, &s1));
                            assert(unifies(sg, typ_of(*fa), typ_of(*fb)));
                            let sg_c = choose|sg_c: Subst|
                                respects(sg_c, &s2) && agree(sg, sg_c, s1.limit());
                            lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                            lemma_rw_below_mono(rw_of(*nb), s0.limit(), s1.limit());
                            lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*na));
                            lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*nb));
                            assert(unifies_rw(sg_c, rw_of(*na), rw_of(*nb)));
                            let sg_d = choose|sg_d: Subst|
                                respects(sg_d, &*s) && agree(sg_c, sg_d, s2.limit());
                            lemma_agree_trans(
                                sg,
                                sg_c,
                                sg_d,
                                s0.limit(),
                                s2.limit(),
                                s0.limit(),
                            );
                        }
                        if e.refuted || c.refuted || d.refuted {
                            assert forall|sg: Subst| respects(sg, &s0) implies !unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) by {
                                if unifies_rw(sg, rw_of(*ra), rw_of(*rb)) {
                                    lemma_unify_rows_cons(
                                        sg,
                                        &s0,
                                        rw_of(*ra),
                                        rw_of(*rb),
                                        l1@,
                                        typ_of(*fa),
                                        typ_of(*ma),
                                        rw_of(*na),
                                        typ_of(*fb),
                                        typ_of(*mb),
                                        rw_of(*nb),
                                    );
                                    assert(unifies(sg, typ_of(*ma), typ_of(*mb)));
                                    assert(respects(sg, &s1));
                                    assert(unifies(sg, typ_of(*fa), typ_of(*fb)));
                                    let sg_c = choose|sg_c: Subst|
                                        respects(sg_c, &s2) && agree(sg, sg_c, s1.limit());
                                    lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                                    lemma_rw_below_mono(rw_of(*nb), s0.limit(), s1.limit());
                                    lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*na));
                                    lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*nb));
                                    assert(unifies_rw(sg_c, rw_of(*na), rw_of(*nb)));
                                }
                            }
                        }
                    }
                    if fin(&s0) {
                        assert(fin(&s1));
                        assert(fin(&s2));
                    }
                }
            }
            proof {
if !(c.plain && d.plain) && !c.unclaimed && (!c.plain || !d.unclaimed) && (e.refuted || c.refuted
 || (c.plain && d.refuted)) {

                            assert forall|sg: Subst| respects(sg, &s0) implies !unifies_rw(
                                sg,
                                rw_of(*ra),
                                rw_of(*rb),
                            ) by {
                                if unifies_rw(sg, rw_of(*ra), rw_of(*rb)) {
                                    lemma_unify_rows_cons(
                                        sg,
                                        &s0,
                                        rw_of(*ra),
                                        rw_of(*rb),
                                        l1@,
                                        typ_of(*fa),
                                        typ_of(*ma),
                                        rw_of(*na),
                                        typ_of(*fb),
                                        typ_of(*mb),
                                        rw_of(*nb),
                                    );
                                    assert(unifies(sg, typ_of(*ma), typ_of(*mb)));
                                    assert(respects(sg, &s1));
                                    assert(unifies(sg, typ_of(*fa), typ_of(*fb)));
                                    if c.plain {
let sg_c = choose|sg_c: Subst|
                                        respects(sg_c, &s2) && agree(sg, sg_c, s1.limit());
                                    lemma_rw_below_mono(rw_of(*na), s0.limit(), s1.limit());
                                    lemma_rw_below_mono(rw_of(*nb), s0.limit(), s1.limit());
                                    lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*na));
                                    lemma_apply_rw_agree(sg, sg_c, s1.limit(), rw_of(*nb));
                                    assert(unifies_rw(sg_c, rw_of(*na), rw_of(*nb)));
}
                                }
                            }
                        }
}
Run {
                clean: e.clean && c.clean && d.clean,
                plain: c.plain && d.plain,
                refuted: e.refuted || c.refuted || (c.plain && d.refuted),
                unclaimed: c.unclaimed || (c.plain && d.unclaimed),
                gap: Ghost(if !c.plain { gap_after(false, c) } else { gap_after(c.unclaimed, d) }),
            }
        },
        _ => {
            proof {
                assert(false);
            }
            Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
    }
}

} // verus!
