//! Finding a field in a row, as `Unifier::surface` does, growing an unkinded row variable with
//! the entry when the field is known to be present.

use super::*;
use vstd::prelude::*;

verus! {

/// Finds `label` in the entries of `row`, as `Unifier::surface` does for a field known to be
/// present: the field's type, its method flag and the row without it, the entries ahead of it
/// kept. A row that ends in an unkinded row variable that does not lack `label` is grown there
/// with the entry, on three fresh ids (the field, what follows, the flag), and the variable
/// that follows lacks what the grown one lacks and `label`. Any other row, or one that is too
/// long or too near the end of the ids, leaves the store as it was and gives `None`. With `grow`
/// unset a row variable is never grown, so the store is always as it was.
#[verifier::spinoff_prover]
#[allow(clippy::question_mark)]
pub(in crate::plain) fn surface<O: Outside>(
    s: &mut Store,
    out: &mut O,
    label: &String,
    row: &Row,
    depth: u32,
    maybe_ok: bool,
    grow: bool,
) -> (r: Option<(Ty, Ty, Row)>)
    requires
        old(s).wf(),
        old(s).now(),
        rw_below(rw_of(*row), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        final(out).assumed() == old(out).assumed(),
        r is None ==> *final(s) == *old(s),
        !grow ==> *final(s) == *old(s),
        final(s).limit() == old(s).limit() ==> *final(s) == *old(s),
        r is Some && !maybe_ok && fin(&*old(s)) && xf_t(full(&*old(s), Typ::Record(rw_of(*row))))
            ==> grow_out(&*old(s), &*final(s), rw_of(*row), label@),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        r is Some ==> good(&*old(s), &*final(s)),
        r is Some ==> (fin(&*old(s)) ==> fin(&*final(s))),
        r is Some ==> typ_below(typ_of(r->Some_0.0), final(s).limit()),
        r is Some ==> typ_below(typ_of(r->Some_0.1), final(s).limit()),
        r is Some ==> rw_below(rw_of(r->Some_0.2), final(s).limit()),
        r is Some ==> exists|k: nat|
            rfind_m(&*final(s), rw_of(*row), label@, k) == Some(
                (typ_of(r->Some_0.0), typ_of(r->Some_0.1), rw_of(r->Some_0.2)),
            ),
        r is Some && (!maybe_ok || !grow && fin(&*old(s)) && xf_t(
            full(&*old(s), Typ::Record(rw_of(*row))),
        )) ==> exists|k: nat|
            rfind_k(&*final(s), rw_of(*row), label@, k) == Some(
                (typ_of(r->Some_0.0), typ_of(r->Some_0.1), rw_of(r->Some_0.2)),
            ),
        lacks_kept(&*old(s)) && binds_wf(&*old(s)) ==> binds_wf(&*final(s)),
        lacks_kept(&*old(s)) && r is Some ==> forall|l: Seq<char>|
            #![trigger rl_ex(&*final(s), rw_of(r->Some_0.2), l)]
            l != label@ && rl_ex(&*old(s), rw_of(*row), l) ==> rl_ex(
                &*final(s),
                rw_of(r->Some_0.2),
                l,
            ),
        lacks_kept(&*old(s)) && r is Some && rows_wf(&*old(s), rw_of(*row)) ==> rows_wf(
            &*final(s),
            rw_of(r->Some_0.2),
        ),
        r is Some && !maybe_ok ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && rfind_t(apply_rw(sg, rw_of(*row)), label@) is Some
                ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        frag_store(&*old(s)) && no_rec_rw(rw_of(*row)) && r is Some ==> frag_store(&*final(s)) && no_rec(typ_of(r->Some_0.0)) && no_rec(typ_of(r->Some_0.1)) && no_rec_rw(rw_of(r->Some_0.2)),
    decreases depth,
{
    let ghost s0 = *s;
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
        lemma_agree_self();
    }
    if depth == 0 {
        return None;
    }
    let h = row_head(s, row);
    if matches!(h, RHead::Lost) {
        return None;
    }
    let cur: &Row = match &h {
        RHead::Shared(rc) => rc,
        _ => row,
    };
    proof {
        if frag_store(&s0) && no_rec_rw(rw_of(*row)) {
            lemma_rres_no_rec(&s0, rw_of(*row));
        }
        assert(rres(&s0, rw_of(*row)) == Some(rw_of(*cur)));
        assert(rw_below(rw_of(*cur), s0.limit()));
        lemma_rres_stuck(&s0, rw_of(*row), rw_of(*cur));
        reveal_with_fuel(rfind_k, 2);
        reveal_with_fuel(rfind_m, 2);
    }
    match cur {
        Row::Extend { label: l2, field, method, at, rest } => {
            let fr: &Ty = field;
            let mr: &Ty = method;
            let rr: &Row = rest;
            proof {
                assert(rw_of(*cur) == Rw::Ext(
                    l2@,
                    Box::new(typ_of(*fr)),
                    Box::new(typ_of(*mr)),
                    Box::new(rw_of(*rr)),
                ));
            }
            if same_label(l2, label) {
                let f = copy_ty(fr);
                let m = copy_ty(mr);
                let r = copy_row(rr);
                proof {
                    lemma_grow_out_refl(&s0, rw_of(*row), label@);
                    assert(rfind_k(&s0, rw_of(*row), label@, 1) == Some(
                        (typ_of(f), typ_of(m), rw_of(r)),
                    ));
                    assert(rfind_m(&s0, rw_of(*row), label@, 1) == Some(
                        (typ_of(f), typ_of(m), rw_of(r)),
                    ));
                    assert forall|sg: Subst|
                        respects(sg, &s0) && rfind_t(apply_rw(sg, rw_of(*row)), label@) is Some
                            implies exists|sg2: Subst|
                        #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                        lemma_agree_refl(sg, s0.limit());
                    }
                    if lacks_kept(&s0) {
                        assert forall|l: Seq<char>|
                            l != label@ && rl_ex(&s0, rw_of(*row), l) implies #[trigger] rl_ex(
                            &*s,
                            rw_of(r),
                            l,
                        ) by {
                            lemma_rl_to_rres(&s0, rw_of(*row), rw_of(*cur), l);
                            let n = choose|n: nat| rl_rd(&s0, rw_of(*cur), l, n);
                            assert(rl_rd(&s0, rw_of(r), l, n));
                        }
                        if rows_wf(&s0, rw_of(*row)) {
                            lemma_rwf_to_rres(&s0, rw_of(*row), rw_of(*cur));
                            let n = choose|n: nat| rwf_rd(&s0, rw_of(*cur), n);
                            assert(rwf_rd(&s0, rw_of(r), n));
                        }
                    }
                }
                Some((f, m, r))
            } else {
                let ghost s_pre = *s;
                proof {
                    if fin(&s0) && xf_t(full(&s0, Typ::Record(rw_of(*row)))) {
                        lemma_xf_rows_head(&s0, rw_of(*row), rw_of(*cur));
                        lemma_xf_rest(&s0, rw_of(*cur));
                    }
                }
                match surface(s, out, label, rr, depth - 1, maybe_ok, grow) {
                    None => None,
                    Some((f, m, r)) => {
                        let ghost inner_row = rw_of(r);
                        let built = kept_entry(l2, fr, mr, at, r);
                        proof {
                            assert(s_pre == s0);
                            if !maybe_ok && fin(&s0) && xf_t(full(&s0, Typ::Record(rw_of(*row)))) {
                                lemma_grow_out_past(
                                    &s0,
                                    &*s,
                                    rw_of(*row),
                                    l2@,
                                    typ_of(*fr),
                                    typ_of(*mr),
                                    rw_of(*rr),
                                    label@,
                                );
                            }
                            assert forall|sg: Subst|
                                !maybe_ok && respects(sg, &s0) && rfind_t(
                                    apply_rw(sg, rw_of(*row)),
                                    label@,
                                ) is Some implies exists|sg2: Subst|
                                #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                                lemma_apply_rres(sg, &s0, rw_of(*row), rw_of(*cur));
                                lemma_rfind_some_kr(
                                    apply_rw(sg, rw_of(*row)),
                                    apply_rw(sg, rw_of(*cur)),
                                    label@,
                                );
                                assert(rfind_t(apply_rw(sg, rw_of(*rr)), label@) is Some);
                            }
                            lemma_rw_below_mono(rw_of(*cur), s0.limit(), s.limit());
                            lemma_rres_ext(&s0, &*s, rw_of(*row), rw_of(*cur));
                            lemma_rres_of_stuck(&*s, rw_of(*cur));
                            let km = choose|k: nat|
                                rfind_m(&*s, rw_of(*rr), label@, k) == Some(
                                    (typ_of(f), typ_of(m), inner_row),
                                );
                            assert(rfind_m(&*s, rw_of(*row), label@, km + 1) == Some(
                                (typ_of(f), typ_of(m), rw_of(built)),
                            ));
                            if !maybe_ok || !grow && fin(&s0) && xf_t(
                                full(&s0, Typ::Record(rw_of(*row))),
                            ) {
                                let k = choose|k: nat|
                                    rfind_k(&*s, rw_of(*rr), label@, k) == Some(
                                        (typ_of(f), typ_of(m), inner_row),
                                    );
                                assert(rfind_k(&*s, rw_of(*row), label@, k + 1) == Some(
                                    (typ_of(f), typ_of(m), rw_of(built)),
                                ));
                            }
                            if lacks_kept(&s0) {
                                assert forall|l: Seq<char>|
                                    l != label@ && rl_ex(&s0, rw_of(*row), l) implies #[trigger] rl_ex(
                                    &*s,
                                    rw_of(built),
                                    l,
                                ) by {
                                    lemma_rl_to_rres(&s0, rw_of(*row), rw_of(*cur), l);
                                    let n = choose|n: nat| rl_rd(&s0, rw_of(*cur), l, n);
                                    assert(l != l2@);
                                    assert(rl_rd(&s0, rw_of(*rr), l, n));
                                    assert(rl_ex(&s0, rw_of(*rr), l));
                                    assert(rl_ex(&*s, inner_row, l));
                                    let m2 = choose|m2: nat| rl_rd(&*s, inner_row, l, m2);
                                    assert(rl_rd(&*s, rw_of(built), l, m2));
                                }
                                if rows_wf(&s0, rw_of(*row)) {
                                    lemma_rwf_to_rres(&s0, rw_of(*row), rw_of(*cur));
                                    let n = choose|n: nat| rwf_rd(&s0, rw_of(*cur), n);
                                    reveal_with_fuel(rwf_rd, 2);
                                    assert(rl_ex(&s0, rw_of(*rr), l2@));
                                    assert(rwf_rd(&s0, rw_of(*rr), n));
                                    assert(rows_wf(&s0, rw_of(*rr)));
                                    assert(rl_ex(&*s, inner_row, l2@));
                                    assert(rows_wf(&*s, inner_row));
                                    let m3 = choose|m3: nat| rwf_rd(&*s, inner_row, m3);
                                    let m4 = choose|m4: nat| rl_rd(&*s, inner_row, l2@, m4);
                                    assert(rwf_rd(&*s, rw_of(built), m3));
                                }
                            }
                        }
                        Some((f, m, built))
                    },
                }
            }
        },
        Row::Var(v) => {
            proof {
                assert(rw_of(*cur) == Rw::Var(*v));
                assert(is_rstuck(&s0, Rw::Var(*v)));
                if fin(&s0) && xf_t(full(&s0, Typ::Record(rw_of(*row)))) {
                    lemma_xf_rows_head(&s0, rw_of(*row), rw_of(*cur));
                }
            }
            let ks = s.row_kinds_of(v);
            if !grow || s.lacks_has(v, label) {
                return None;
            }
            let refused = match ks {
                Some(k) => !maybe_ok || (k.appendable() && !list_tag(label.as_str())),
                None => false,
            };
            if refused {
                return None;
            }
            let first = match s.take_three_ids() {
                None => return None,
                Some(a) => a,
            };
            let ghost s1 = *s;
            s.inherit_lacks(v, first + 1);
            let ghost s2 = *s;
            s.ban_label(first + 1, label);
            let grown = Rc::new(grown_row(label, first));
            let ghost g = Rw::Ext(
                label@,
                Box::new(Typ::Var(first)),
                Box::new(Typ::Var((first + 2) as u32)),
                Box::new(Rw::Var((first + 1) as u32)),
            );
            let ghost s3 = *s;
            proof {
                assert(rw_of(*grown) == g);
                assert(s3.limit() == s0.limit() + 3);
                assert(first < s3.limit() && first + 1 < s3.limit() && first + 2 < s3.limit());
                reveal_with_fuel(rw_below, 3);
                reveal_with_fuel(typ_below, 2);
                assert(rw_below(g, s3.limit()));
            }
            out.row_binding(*v);
            s.bind_row(*v, grown);
            out.surfaced(*v, first);
            let ghost s4 = *s;
            proof {
                if frag_store(&s0) {
                    lemma_frag_lacks(&s0, &s1);
                    lemma_frag_lacks(&s1, &s2);
                    lemma_frag_lacks(&s2, &s3);
                    assert(no_rec_rw(g)) by {
                        reveal_with_fuel(no_rec_rw, 2);
                    }
                    lemma_frag_bind_row(&s3, &s4, *v, g);
                }
            }
            if let Some(k) = ks {
                s.set_kinds(first, k.for_fields());
                let ghost s5 = *s;
                s.set_row_kinds(first + 1, k);
                proof {
                    if frag_store(&s0) {
                        assert(s0.row_kinds.reading_at(*v, u32::MAX) == Some(k));
                        lemma_frag_kinds(&s4, &s5);
                        lemma_frag_row_kinds(&s5, &*s);
                    }
                }
                proof {
                    assert forall|w: u32| #![trigger s.sort_at(w, u32::MAX)]
                        w != first implies s.sort_at(w, u32::MAX) == s0.sort_at(w, u32::MAX) by {
                        s0.lemma_sorts_follow_kinds(&s4, w, u32::MAX);
                        s5.lemma_sorts_follow_kinds(&*s, w, u32::MAX);
                    }
                    s5.lemma_sorts_follow_kinds(&*s, first, u32::MAX);
                    assert forall|w: u32| #![trigger s.row_sort_at(w, u32::MAX)]
                        w != first + 1 implies s.row_sort_at(w, u32::MAX) == s0.row_sort_at(
                        w,
                        u32::MAX,
                    ) by {
                        s0.lemma_row_sorts_follow_row_kinds(&s5, w, u32::MAX);
                    }
                }
            }
            proof {
                s4.lemma_typ_at_follows_subst(&*s);
                s4.lemma_row_at_follows_row_subst(&*s);
                s0.lemma_unbound_above(first);
                s0.lemma_unbound_above((first + 1) as u32);
                s0.lemma_unbound_above((first + 2) as u32);
                s.lemma_typ_at_follows_subst(&s0);
                assert forall|w: u32| #[trigger] bound(&*s, w) == bound(&s0, w) by {}
                s3.lemma_row_at_follows_row_subst(&s0);
                assert forall|w: u32| w != *v implies #[trigger] rbound(&*s, w) == rbound(
                    &s0,
                    w,
                ) by {
                    assert(rbound(&s3, w) == rbound(&s0, w));
                }
                assert(rbound(&s0, *v) is None);
                assert(rrebinds(&s0, &*s, *v));
                lemma_rrebinds_grows(&s0, &*s, *v);
                assert(extends(&s0, &*s));
                s.lemma_lacks_at_follows_lacks(&s3);
                s1.lemma_lacks_at_follows_lacks(&s0);
                assert(lacks_grow(&s0, &*s)) by {
                    assert forall|w: u32, l: Seq<char>| #![trigger s.lacks_at(w, u32::MAX, l)]
                        s0.lacks_at(w, u32::MAX, l) implies s.lacks_at(w, u32::MAX, l) by {
                        assert(s1.lacks_at(w, u32::MAX, l));
                        assert(s2.lacks_at(w, u32::MAX, l));
                        assert(s3.lacks_at(w, u32::MAX, l));
                    }
                }
                if ks is None {
                    assert(s.kinds == s0.kinds);
                    assert(s.row_kinds == s0.row_kinds);
                    assert forall|w: u32| #![trigger rbound(&*s, w)]
                        rbound(&s0, w) is None && rbound(&*s, w) is Some implies s0.row_sort_at(
                        w,
                        u32::MAX,
                    ) == Sort::Any by {
                        assert(w == *v);
                    }
                    assert forall|w: u32| #![trigger bound(&*s, w)]
                        bound(&s0, w) is None && bound(&*s, w) is Some implies s0.sort_at(
                        w,
                        u32::MAX,
                    ) == Sort::Any by {}
                    lemma_good_of_plain(&s0, &*s);
                }
                if fin(&s0) {
                    assert(occ_free_rw(&s0, Tgt::Row(*v), g)) by {
                        assert forall|u: Rw, n: nat| #[trigger] reads_rw(&s0, g, u, n) implies
                            leaf_free_rw(u, Tgt::Row(*v)) by {
                            reveal_with_fuel(reads_rw, 2);
                            reveal_with_fuel(reads, 2);
                            lemma_rres_of_stuck(&s0, g);
                            lemma_res_of_stuck(&s0, Typ::Var(first));
                            lemma_res_of_stuck(&s0, Typ::Var((first + 2) as u32));
                            lemma_rres_of_stuck(&s0, Rw::Var((first + 1) as u32));
                            reveal_with_fuel(leaf_free_rw, 2);
                            reveal_with_fuel(leaf_free, 2);
                            if let Rw::Ext(l, tu, fu, ru) = u {
                                assert(*v < s0.limit());
                                assert(n > 0);
                                assert(*tu == Typ::Var(first));
                                assert(*fu == Typ::Var((first + 2) as u32));
                                assert(*ru == Rw::Var((first + 1) as u32));
                            }
                        }
                    }
                    lemma_fin_bind(&s0, &*s, Tgt::Row(*v), Typ::Unit, g);
                }
                lemma_rres_ext(&s0, &*s, rw_of(*row), rw_of(*cur));
                lemma_rres_step(&*s, *v, g);
                lemma_rres_of_stuck(&*s, g);
                assert(rfind_k(&*s, rw_of(*row), label@, 1) == Some(
                    (Typ::Var(first), Typ::Var((first + 2) as u32), Rw::Var((first + 1) as u32)),
                ));
                assert(rfind_m(&*s, rw_of(*row), label@, 1) == Some(
                    (Typ::Var(first), Typ::Var((first + 2) as u32), Rw::Var((first + 1) as u32)),
                ));
                assert(rbound(&*s, *v) == Some(g));
                assert(*v < s0.limit());
                if ks is Some {
                    lemma_good_kinded_grow(&s0, &*s, *v, first, label@, ks->Some_0);
                }
                assert forall|w: u32, l2: Seq<char>|
                    #[trigger] s.lacks_at(w, u32::MAX, l2) == (s0.lacks_at(w, u32::MAX, l2) || (w
                        == first + 1 && (s0.lacks_at(*v, u32::MAX, l2) || l2 == label@))) by {
                    s0.lemma_lacks_at_follows_lacks(&s1);
                    s3.lemma_lacks_at_follows_lacks(&*s);
                    assert(s1.lacks_at(*v, u32::MAX, l2) == s0.lacks_at(*v, u32::MAX, l2));
                    assert(s1.lacks_at(w, u32::MAX, l2) == s0.lacks_at(w, u32::MAX, l2));
                    assert(s3.lacks_at(w, u32::MAX, l2) == s.lacks_at(w, u32::MAX, l2));
                }
                assert forall|sg: Subst|
                    ks is None && respects(sg, &s0) && rfind_t(
                        apply_rw(sg, rw_of(*row)),
                        label@,
                    ) is Some implies exists|sg2: Subst|
                    #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                    lemma_apply_rres(sg, &s0, rw_of(*row), rw_of(*cur));
                    assert(apply_rw(sg, Rw::Var(*v)) == (sg.row)(*v));
                    lemma_rfind_some_kr(
                        apply_rw(sg, rw_of(*row)),
                        (sg.row)(*v),
                        label@,
                    );
                    let (ft, fm, fr) = rfind_t((sg.row)(*v), label@)->Some_0;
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
                    lemma_grow_respects(sg, sg2, &s0, &*s, *v, first, label@, ft, fm, fr);
                }
                if ks is None && fin(&s0) {
                    assert(!s0.lacks_at(*v, u32::MAX, label@));
                    lemma_grow_out_grown(&s0, &*s, rw_of(*row), *v, first, label@);
                }
            }
            proof {
                if lacks_kept(&s0) {
                    let t = (first + 1) as u32;
                    assert(rbound(&s0, t) is None);
                    assert(rbound(&*s, t) is None);
                    assert forall|l: Seq<char>| #[trigger] s.lacks_at(*v, u32::MAX, l) implies rl_ex(
                        &*s,
                        g,
                        l,
                    ) by {
                        assert(s0.lacks_at(*v, u32::MAX, l));
                        assert(l != label@);
                        assert(s.lacks_at(t, u32::MAX, l));
                        reveal_with_fuel(rl_rd, 3);
                        assert(rl_rd(&*s, g, l, 0));
                    }
                    lemma_kept_bind(&s0, &*s, *v);
                    assert forall|l: Seq<char>|
                        l != label@ && rl_ex(&s0, rw_of(*row), l) implies #[trigger] rl_ex(
                        &*s,
                        Rw::Var(t),
                        l,
                    ) by {
                        lemma_rl_to_rres(&s0, rw_of(*row), rw_of(*cur), l);
                        let n = choose|n: nat| rl_rd(&s0, rw_of(*cur), l, n);
                        assert(s0.lacks_at(*v, u32::MAX, l));
                        assert(s.lacks_at(t, u32::MAX, l));
                        assert(rl_rd(&*s, Rw::Var(t), l, 0));
                    }
                    assert(rl_ex(&*s, Rw::Var(t), label@)) by {
                        assert(rl_rd(&*s, Rw::Var(t), label@, 0));
                    }
                    assert(rwf_rd(&*s, Rw::Var(t), 0));
                    assert(rows_wf(&*s, Rw::Var(t)));
                    assert(rwf_rd(&*s, g, 0)) by {
                        reveal_with_fuel(rwf_rd, 3);
                    }
                    assert(rebind_wf(&s0, &*s)) by {
                        assert forall|w: u32| #![trigger rbound(&*s, w)]
                            rbound(&s0, w) is None && rbound(&*s, w) is Some implies rows_wf(
                            &*s,
                            rbound(&*s, w)->Some_0,
                        ) by {
                            assert(w == *v);
                            assert(rbound(&*s, *v) == Some(g));
                        }
                    }
                    lemma_rebind_keeps_of_kept(&s0, &*s);
                    if binds_wf(&s0) {
                        lemma_binds_wf_step(&s0, &*s);
                    }
                }
            }
            Some((var_ty(first), var_ty(first + 2), var_row(first + 1)))
        },
        Row::Maybe { label: l2, pres, field, method, rest } => {
            proof {
                if fin(&s0) && xf_t(full(&s0, Typ::Record(rw_of(*row)))) {
                    lemma_xf_rows_head(&s0, rw_of(*row), rw_of(*cur));
                }
            }
            if !maybe_ok || same_label(l2, label) {
                return None;
            }
            let fr: &Ty = field;
            let mr: &Ty = method;
            let rr: &Row = rest;
            proof {
                assert(rw_of(*cur) == Rw::Maybe(
                    l2@,
                    Box::new(Typ::Var(*pres)),
                    Box::new(typ_of(*fr)),
                    Box::new(typ_of(*mr)),
                    Box::new(rw_of(*rr)),
                ));
            }
            let ghost s_pre = *s;
            match surface(s, out, label, rr, depth - 1, maybe_ok, grow) {
                None => None,
                Some((f, m, r)) => {
                    let ghost inner_row = rw_of(r);
                    let built = kept_maybe(l2, *pres, fr, mr, r);
                    proof {
                        assert(s_pre == s0);
                        assert forall|sg: Subst|
                            !maybe_ok && respects(sg, &s0) && rfind_t(
                                apply_rw(sg, rw_of(*row)),
                                label@,
                            ) is Some implies exists|sg2: Subst|
                            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                            assert(false);
                        }
                        lemma_rw_below_mono(rw_of(*cur), s0.limit(), s.limit());
                        lemma_rres_ext(&s0, &*s, rw_of(*row), rw_of(*cur));
                        lemma_rres_of_stuck(&*s, rw_of(*cur));
                        let km = choose|k: nat|
                            rfind_m(&*s, rw_of(*rr), label@, k) == Some(
                                (typ_of(f), typ_of(m), inner_row),
                            );
                        assert(rfind_m(&*s, rw_of(*row), label@, km + 1) == Some(
                            (typ_of(f), typ_of(m), rw_of(built)),
                        ));
                        if lacks_kept(&s0) {
                            assert forall|l: Seq<char>|
                                l != label@ && rl_ex(&s0, rw_of(*row), l) implies #[trigger] rl_ex(
                                &*s,
                                rw_of(built),
                                l,
                            ) by {
                                lemma_rl_to_rres(&s0, rw_of(*row), rw_of(*cur), l);
                                let n = choose|n: nat| rl_rd(&s0, rw_of(*cur), l, n);
                                assert(rl_rd(&s0, rw_of(*rr), l, n));
                                assert(rl_ex(&s0, rw_of(*rr), l));
                                assert(rl_ex(&*s, inner_row, l));
                                let m2 = choose|m2: nat| rl_rd(&*s, inner_row, l, m2);
                                if l == l2@ {
                                    assert(gone(&s0, rw_of(*cur)));
                                    lemma_gone_ext(&s0, &*s, rw_of(*cur));
                                    assert(gone(&*s, rw_of(built)));
                                }
                                assert(rl_rd(&*s, rw_of(built), l, m2));
                            }
                            if rows_wf(&s0, rw_of(*row)) {
                                lemma_rwf_to_rres(&s0, rw_of(*row), rw_of(*cur));
                                let n = choose|n: nat| rwf_rd(&s0, rw_of(*cur), n);
                                reveal_with_fuel(rwf_rd, 2);
                                assert(rl_ex(&s0, rw_of(*rr), l2@));
                                assert(rwf_rd(&s0, rw_of(*rr), n));
                                assert(rows_wf(&s0, rw_of(*rr)));
                                assert(rl_ex(&*s, inner_row, l2@));
                                assert(rows_wf(&*s, inner_row));
                                let m3 = choose|m3: nat| rwf_rd(&*s, inner_row, m3);
                                let m4 = choose|m4: nat| rl_rd(&*s, inner_row, l2@, m4);
                                assert(rwf_rd(&*s, rw_of(built), m3));
                            }
                        }
                    }
                    Some((f, m, built))
                },
            }
        },
        _ => None,
    }
}

} // verus!
