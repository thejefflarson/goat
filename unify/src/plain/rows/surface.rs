//! Finding a field in a row, as `Unifier::surface` does, growing an unkinded row variable with
//! the entry when the field is known to be present.

use super::*;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use crate::subst::table::Trail;
#[cfg(verus_keep_ghost)]
use crate::types::kinds::opt_sort;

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
                                lemma_surface_past_respects(
                                    &s0,
                                    &*s,
                                    rw_of(*row),
                                    l2@,
                                    typ_of(*fr),
                                    typ_of(*mr),
                                    rw_of(*rr),
                                    label@,
                                    sg,
                                );
                            }
                            lemma_surface_past_finds(
                                &s0,
                                &*s,
                                rw_of(*row),
                                l2@,
                                typ_of(*fr),
                                typ_of(*mr),
                                rw_of(*rr),
                                label@,
                                (typ_of(f), typ_of(m), inner_row),
                                !maybe_ok || !grow && fin(&s0) && xf_t(
                                    full(&s0, Typ::Record(rw_of(*row))),
                                ),
                            );
                            if lacks_kept(&s0) {
                                lemma_surface_past_kept(
                                    &s0,
                                    &*s,
                                    rw_of(*row),
                                    l2@,
                                    typ_of(*fr),
                                    typ_of(*mr),
                                    rw_of(*rr),
                                    label@,
                                    inner_row,
                                );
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
            let ghost g = grown_rw(label@, first);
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
            let ghost mut s5 = s4;
            if let Some(k) = ks {
                s.set_kinds(first, k.for_fields());
                proof {
                    s5 = *s;
                }
                s.set_row_kinds(first + 1, k);
                proof {
                    if frag_store(&s0) {
                        assert(s0.row_kinds.reading_at(*v, u32::MAX) == Some(k));
                        lemma_frag_kinds(&s4, &s5);
                        lemma_frag_row_kinds(&s5, &*s);
                    }
                }
            }
            proof {
                assert(rres(&s0, rw_of(*row)) == Some(Rw::Var(*v)));
                assert(rbound(&s0, *v) is None);
                assert(!s0.lacks_at(*v, u32::MAX, label@));
                lemma_surface_grown_extends(&s0, &s1, &s2, &s3, &s4, &s5, &*s, *v, first, label@, ks);
                lemma_surface_grown_good(&s0, &s1, &s2, &s3, &s4, &s5, &*s, *v, first, label@, ks);
                if fin(&s0) {
                    lemma_surface_grown_fin(&s0, &s1, &s2, &s3, &s4, &s5, &*s, *v, first, label@, ks);
                }
                lemma_surface_grown_finds(&s0, &s1, &s2, &s3, &s4, &s5, &*s, *v, first, label@, ks, rw_of(*row));
                assert forall|sg: Subst|
                    ks is None && respects(sg, &s0) && rfind_t(
                        apply_rw(sg, rw_of(*row)),
                        label@,
                    ) is Some implies exists|sg2: Subst|
                    #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                    lemma_surface_grown_respects(&s0, &s1, &s2, &s3, &s4, &s5, &*s, *v, first, label@, ks, rw_of(*row), sg);
                }
                if ks is None && fin(&s0) {
                    lemma_surface_grown_out(&s0, &s1, &s2, &s3, &s4, &s5, &*s, *v, first, label@, ks, rw_of(*row));
                }
                if lacks_kept(&s0) {
                    lemma_surface_grown_kept(&s0, &s1, &s2, &s3, &s4, &s5, &*s, *v, first, label@, ks, rw_of(*row));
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
                        assert(extends(&s0, &*s));
                        assert(l2@ != label@);
                        lemma_surface_maybe_finds(
                            &s0,
                            &*s,
                            rw_of(*row),
                            l2@,
                            *pres,
                            typ_of(*fr),
                            typ_of(*mr),
                            rw_of(*rr),
                            label@,
                            (typ_of(f), typ_of(m), inner_row),
                        );
                        if lacks_kept(&s0) {
                            lemma_surface_maybe_kept(
                                &s0,
                                &*s,
                                rw_of(*row),
                                l2@,
                                *pres,
                                typ_of(*fr),
                                typ_of(*mr),
                                rw_of(*rr),
                                label@,
                                inner_row,
                            );
                        }
                    }
                    Some((f, m, built))
                },
            }
        },
        _ => None,
    }
}

/// The row `surface` grows an unkinded row variable to: an entry of `label` on the fresh ids
/// `first` (the field), `first + 1` (what follows) and `first + 2` (the flag).
pub(in crate::plain) open spec fn grown_rw(label: Seq<char>, first: u32) -> Rw {
    Rw::Ext(
        label,
        Box::new(Typ::Var(first)),
        Box::new(Typ::Var((first + 2) as u32)),
        Box::new(Rw::Var((first + 1) as u32)),
    )
}

/// `take_three_ids` took `first` and the two ids after it, and changed nothing else.
spec fn took_three(s0: &Store, s1: &Store, first: u32) -> bool {
    &&& s1.wf()
    &&& s1.now()
    &&& s1.subst == s0.subst
    &&& s1.row_subst == s0.row_subst
    &&& s1.kinds == s0.kinds
    &&& s1.row_kinds == s0.row_kinds
    &&& s1.lacks == s0.lacks
    &&& s1.self_defs == s0.self_defs
    &&& first as int == s0.limit()
    &&& s1.limit() == s0.limit() + 3
    &&& first + 3 < u32::MAX
}

/// `inherit_lacks` made `first + 1` lack what the row variable `v` lacks.
spec fn inherited_lacks(s1: &Store, s2: &Store, v: u32, first: u32) -> bool {
    &&& s2.wf()
    &&& s2.now()
    &&& s2.limit() == s1.limit()
    &&& s2.subst == s1.subst
    &&& s2.row_subst == s1.row_subst
    &&& s2.kinds == s1.kinds
    &&& s2.row_kinds == s1.row_kinds
    &&& forall|w: u32, l: Seq<char>|
        #[trigger] s2.lacks_at(w, u32::MAX, l) == (s1.lacks_at(w, u32::MAX, l) || (w == first + 1
            && s1.lacks_at(v, u32::MAX, l)))
}

/// `ban_label` made `first + 1` lack `label` too.
spec fn banned_label(s2: &Store, s3: &Store, first: u32, label: Seq<char>) -> bool {
    &&& s3.wf()
    &&& s3.now()
    &&& s3.limit() == s2.limit()
    &&& s3.subst == s2.subst
    &&& s3.row_subst == s2.row_subst
    &&& s3.kinds == s2.kinds
    &&& s3.row_kinds == s2.row_kinds
    &&& forall|w: u32, l: Seq<char>|
        #[trigger] s3.lacks_at(w, u32::MAX, l) == (s2.lacks_at(w, u32::MAX, l) || (w == first + 1
            && l == label))
}

/// `bind_row` bound the unbound row variable `v` to `g`.
spec fn bound_row(s3: &Store, s4: &Store, v: u32, g: Rw) -> bool {
    &&& s4.wf()
    &&& s3.row_subst.reading_at(v, u32::MAX) is None
    &&& s4.row_at(v, u32::MAX) == Some(g)
    &&& forall|w: u32, h: Trail|
        h <= s3.row_subst.trail_pos() || w != v ==> s4.row_at(w, h) == s3.row_at(w, h)
    &&& s4.limit() == s3.limit()
    &&& s4.subst == s3.subst
    &&& s4.kinds == s3.kinds
    &&& s4.row_kinds == s3.row_kinds
    &&& s4.lacks == s3.lacks
    &&& s4.now() == s3.now()
    &&& s4.self_defs == s3.self_defs
}

/// `set_kinds` and `set_row_kinds` gave the fresh field the sort of `k` (without `Appendable`,
/// which does not move the sort) and the fresh rest the kinds `k`, and changed nothing else.
spec fn kinded_fresh(s4: &Store, s5: &Store, s: &Store, first: u32, k: Kinds) -> bool {
    &&& s5.wf()
    &&& s5.sort_at(first, u32::MAX) == k.sort()
    &&& forall|w: u32, h: Trail| w != first ==> s5.kinds.reading_at(w, h) == s4.kinds.reading_at(w, h)
    &&& forall|w: u32, h: Trail|
        h <= s4.kinds.trail_pos() || w != first ==> s5.sort_at(w, h) == s4.sort_at(w, h)
    &&& s5.limit() == s4.limit()
    &&& s5.subst == s4.subst
    &&& s5.row_subst == s4.row_subst
    &&& s5.row_kinds == s4.row_kinds
    &&& s5.lacks == s4.lacks
    &&& s5.now() == s4.now()
    &&& s5.next_id() == s4.next_id()
    &&& s5.self_defs == s4.self_defs
    &&& s.wf()
    &&& s.row_sort_at((first + 1) as u32, u32::MAX) == k.sort()
    &&& s.row_kinds.reading_at((first + 1) as u32, u32::MAX) == Some(k)
    &&& forall|w: u32, h: Trail|
        w != first + 1 ==> s.row_kinds.reading_at(w, h) == s5.row_kinds.reading_at(w, h)
    &&& forall|w: u32, h: Trail|
        h <= s5.row_kinds.trail_pos() || w != first + 1 ==> s.row_sort_at(w, h) == s5.row_sort_at(w, h)
    &&& s.limit() == s5.limit()
    &&& s.subst == s5.subst
    &&& s.row_subst == s5.row_subst
    &&& s.kinds == s5.kinds
    &&& s.lacks == s5.lacks
    &&& s.now() == s5.now()
    &&& s.next_id() == s5.next_id()
    &&& s.self_defs == s5.self_defs
}

/// The chain of store calls `surface` makes to grow the unkinded row variable `v` (with kinds
/// `ks`) from `s0` to `s`: the ids, the lacks sets, the binding, and the kinds of the fresh ids.
spec fn grown_by(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    s3: &Store,
    s4: &Store,
    s5: &Store,
    s: &Store,
    v: u32,
    first: u32,
    label: Seq<char>,
    ks: Option<Kinds>,
) -> bool {
    &&& s0.wf()
    &&& s0.now()
    &&& v < s0.limit()
    &&& rbound(s0, v) is None
    &&& !s0.lacks_at(v, u32::MAX, label)
    &&& ks == s0.row_kinds.reading_at(v, u32::MAX)
    &&& s0.row_sort_at(v, u32::MAX) == opt_sort(ks)
    &&& took_three(s0, s1, first)
    &&& inherited_lacks(s1, s2, v, first)
    &&& banned_label(s2, s3, first, label)
    &&& bound_row(s3, s4, v, grown_rw(label, first))
    &&& match ks {
        None => *s == *s4,
        Some(k) => kinded_fresh(s4, s5, s, first, k),
    }
}

/// Growing `v` binds only `v`, so the new store extends the old one, and only `first + 1`
/// gains lacks: what `v` lacked and `label`.
proof fn lemma_surface_grown_extends(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    s3: &Store,
    s4: &Store,
    s5: &Store,
    s: &Store,
    v: u32,
    first: u32,
    label: Seq<char>,
    ks: Option<Kinds>,
)
    requires
        grown_by(s0, s1, s2, s3, s4, s5, s, v, first, label, ks),
    ensures
        s.wf(),
        extends(s0, s),
        lacks_grow(s0, s),
        s.limit() == s0.limit() + 3,
        forall|w: u32| #[trigger] bound(s, w) == bound(s0, w),
        forall|w: u32| w != v ==> #[trigger] rbound(s, w) == rbound(s0, w),
        rbound(s0, v) is None,
        rbound(s, v) == Some(grown_rw(label, first)),
        forall|w: u32, l2: Seq<char>|
            #[trigger] s.lacks_at(w, u32::MAX, l2) == (s0.lacks_at(w, u32::MAX, l2) || (w == first
                + 1 && (s0.lacks_at(v, u32::MAX, l2) || l2 == label))),
{
    s4.lemma_typ_at_follows_subst(s);
    s4.lemma_row_at_follows_row_subst(s);
    s0.lemma_unbound_above(first);
    s0.lemma_unbound_above((first + 1) as u32);
    s0.lemma_unbound_above((first + 2) as u32);
    s.lemma_typ_at_follows_subst(s0);
    assert forall|w: u32| #[trigger] bound(s, w) == bound(s0, w) by {}
    s3.lemma_row_at_follows_row_subst(s0);
    assert forall|w: u32| w != v implies #[trigger] rbound(s, w) == rbound(s0, w) by {
        assert(rbound(s3, w) == rbound(s0, w));
    }
    assert(rrebinds(s0, s, v));
    lemma_rrebinds_grows(s0, s, v);
    s.lemma_lacks_at_follows_lacks(s3);
    s1.lemma_lacks_at_follows_lacks(s0);
    assert(lacks_grow(s0, s)) by {
        assert forall|w: u32, l: Seq<char>| #![trigger s.lacks_at(w, u32::MAX, l)]
            s0.lacks_at(w, u32::MAX, l) implies s.lacks_at(w, u32::MAX, l) by {
            assert(s1.lacks_at(w, u32::MAX, l));
            assert(s2.lacks_at(w, u32::MAX, l));
            assert(s3.lacks_at(w, u32::MAX, l));
        }
    }
    assert forall|w: u32, l2: Seq<char>|
        #[trigger] s.lacks_at(w, u32::MAX, l2) == (s0.lacks_at(w, u32::MAX, l2) || (w == first + 1
            && (s0.lacks_at(v, u32::MAX, l2) || l2 == label))) by {
        s0.lemma_lacks_at_follows_lacks(s1);
        s3.lemma_lacks_at_follows_lacks(s);
        assert(s1.lacks_at(v, u32::MAX, l2) == s0.lacks_at(v, u32::MAX, l2));
        assert(s1.lacks_at(w, u32::MAX, l2) == s0.lacks_at(w, u32::MAX, l2));
        assert(s3.lacks_at(w, u32::MAX, l2) == s.lacks_at(w, u32::MAX, l2));
    }
}

/// With kinds `k`, the fresh field and rest take sorts from `k` and no other variable's sort
/// moves.
proof fn lemma_surface_kinded_sorts(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    s3: &Store,
    s4: &Store,
    s5: &Store,
    s: &Store,
    v: u32,
    first: u32,
    label: Seq<char>,
    ks: Option<Kinds>,
)
    requires
        grown_by(s0, s1, s2, s3, s4, s5, s, v, first, label, ks),
        ks is Some,
    ensures
        forall|w: u32| #![trigger s.sort_at(w, u32::MAX)]
            w != first ==> s.sort_at(w, u32::MAX) == s0.sort_at(w, u32::MAX),
        s.sort_at(first, u32::MAX) == s5.sort_at(first, u32::MAX),
        forall|w: u32| #![trigger s.row_sort_at(w, u32::MAX)]
            w != first + 1 ==> s.row_sort_at(w, u32::MAX) == s0.row_sort_at(w, u32::MAX),
{
    assert forall|w: u32| #![trigger s.sort_at(w, u32::MAX)]
        w != first implies s.sort_at(w, u32::MAX) == s0.sort_at(w, u32::MAX) by {
        s0.lemma_sorts_follow_kinds(s4, w, u32::MAX);
        s5.lemma_sorts_follow_kinds(s, w, u32::MAX);
    }
    s5.lemma_sorts_follow_kinds(s, first, u32::MAX);
    assert forall|w: u32| #![trigger s.row_sort_at(w, u32::MAX)]
        w != first + 1 implies s.row_sort_at(w, u32::MAX) == s0.row_sort_at(w, u32::MAX) by {
        s0.lemma_row_sorts_follow_row_kinds(s5, w, u32::MAX);
    }
}

/// Growing `v` is `good`: a run that bound only variables of sort `Any` and changed no kinds, or,
/// with kinds, one that bound `v` to an entry whose field and rest took `v`'s sort.
proof fn lemma_surface_grown_good(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    s3: &Store,
    s4: &Store,
    s5: &Store,
    s: &Store,
    v: u32,
    first: u32,
    label: Seq<char>,
    ks: Option<Kinds>,
)
    requires
        grown_by(s0, s1, s2, s3, s4, s5, s, v, first, label, ks),
    ensures
        good(s0, s),
{
    lemma_surface_grown_extends(s0, s1, s2, s3, s4, s5, s, v, first, label, ks);
    match ks {
        None => {
            assert(s.kinds == s0.kinds);
            assert(s.row_kinds == s0.row_kinds);
            assert forall|w: u32| #![trigger rbound(s, w)]
                rbound(s0, w) is None && rbound(s, w) is Some implies s0.row_sort_at(
                w,
                u32::MAX,
            ) == Sort::Any by {
                assert(w == v);
            }
            assert forall|w: u32| #![trigger bound(s, w)]
                bound(s0, w) is None && bound(s, w) is Some implies s0.sort_at(
                w,
                u32::MAX,
            ) == Sort::Any by {}
            lemma_good_of_plain(s0, s);
        },
        Some(k) => {
            lemma_surface_kinded_sorts(s0, s1, s2, s3, s4, s5, s, v, first, label, ks);
            lemma_good_kinded_grow(s0, s, v, first, label, k);
        },
    }
}

/// Growing `v` binds it to a row that reaches no leaf `v` is.
proof fn lemma_surface_grown_binds(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    s3: &Store,
    s4: &Store,
    s5: &Store,
    s: &Store,
    v: u32,
    first: u32,
    label: Seq<char>,
    ks: Option<Kinds>,
)
    requires
        grown_by(s0, s1, s2, s3, s4, s5, s, v, first, label, ks),
    ensures
        bnd_ok(s0, s, Tgt::Row(v), Typ::Unit, grown_rw(label, first)),
{
    lemma_surface_grown_extends(s0, s1, s2, s3, s4, s5, s, v, first, label, ks);
    let g = grown_rw(label, first);
    assert(occ_free_rw(s0, Tgt::Row(v), g)) by {
        assert forall|u: Rw, n: nat| #[trigger] reads_rw(s0, g, u, n) implies leaf_free_rw(
            u,
            Tgt::Row(v),
        ) by {
            reveal_with_fuel(reads_rw, 2);
            reveal_with_fuel(reads, 2);
            lemma_rres_of_stuck(s0, g);
            s0.lemma_unbound_above(first);
            s0.lemma_unbound_above((first + 1) as u32);
            s0.lemma_unbound_above((first + 2) as u32);
            lemma_res_of_stuck(s0, Typ::Var(first));
            lemma_res_of_stuck(s0, Typ::Var((first + 2) as u32));
            lemma_rres_of_stuck(s0, Rw::Var((first + 1) as u32));
            reveal_with_fuel(leaf_free_rw, 2);
            reveal_with_fuel(leaf_free, 2);
            if let Rw::Ext(l, tu, fu, ru) = u {
                assert(v < s0.limit());
                assert(n > 0);
                assert(*tu == Typ::Var(first));
                assert(*fu == Typ::Var((first + 2) as u32));
                assert(*ru == Rw::Var((first + 1) as u32));
            }
        }
    }
}

/// Growing `v` keeps every type finite.
proof fn lemma_surface_grown_fin(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    s3: &Store,
    s4: &Store,
    s5: &Store,
    s: &Store,
    v: u32,
    first: u32,
    label: Seq<char>,
    ks: Option<Kinds>,
)
    requires
        grown_by(s0, s1, s2, s3, s4, s5, s, v, first, label, ks),
        fin(s0),
    ensures
        fin(s),
{
    lemma_surface_grown_binds(s0, s1, s2, s3, s4, s5, s, v, first, label, ks);
    lemma_fin_bind(s0, s, Tgt::Row(v), Typ::Unit, grown_rw(label, first));
}

/// The row that resolves to `v` finds `label` in the grown row, at depth one, as the three fresh
/// ids.
proof fn lemma_surface_grown_finds(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    s3: &Store,
    s4: &Store,
    s5: &Store,
    s: &Store,
    v: u32,
    first: u32,
    label: Seq<char>,
    ks: Option<Kinds>,
    row_rw: Rw,
)
    requires
        grown_by(s0, s1, s2, s3, s4, s5, s, v, first, label, ks),
        rres(s0, row_rw) == Some(Rw::Var(v)),
        rw_below(Rw::Var(v), s0.limit()),
    ensures
        rfind_k(s, row_rw, label, 1) == Some(
            (Typ::Var(first), Typ::Var((first + 2) as u32), Rw::Var((first + 1) as u32)),
        ),
        rfind_m(s, row_rw, label, 1) == Some(
            (Typ::Var(first), Typ::Var((first + 2) as u32), Rw::Var((first + 1) as u32)),
        ),
{
    lemma_surface_grown_extends(s0, s1, s2, s3, s4, s5, s, v, first, label, ks);
    let g = grown_rw(label, first);
    reveal_with_fuel(rfind_k, 2);
    reveal_with_fuel(rfind_m, 2);
    lemma_rw_below_mono(Rw::Var(v), s0.limit(), s.limit());
    lemma_rres_ext(s0, s, row_rw, Rw::Var(v));
    lemma_rres_step(s, v, g);
    lemma_rres_of_stuck(s, g);
}

/// A substitution that respects the old store and gives `row_rw` an entry of `label` extends,
/// agreeing below the old limit, to one that respects the grown store.
proof fn lemma_surface_grown_respects(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    s3: &Store,
    s4: &Store,
    s5: &Store,
    s: &Store,
    v: u32,
    first: u32,
    label: Seq<char>,
    ks: Option<Kinds>,
    row_rw: Rw,
    sg: Subst,
)
    requires
        grown_by(s0, s1, s2, s3, s4, s5, s, v, first, label, ks),
        ks is None,
        rres(s0, row_rw) == Some(Rw::Var(v)),
        respects(sg, s0),
        rfind_t(apply_rw(sg, row_rw), label) is Some,
    ensures
        exists|sg2: Subst| #[trigger] respects(sg2, s) && agree(sg, sg2, s0.limit()),
{
    lemma_surface_grown_extends(s0, s1, s2, s3, s4, s5, s, v, first, label, ks);
    lemma_apply_rres(sg, s0, row_rw, Rw::Var(v));
    assert(apply_rw(sg, Rw::Var(v)) == (sg.row)(v));
    lemma_rfind_some_kr(apply_rw(sg, row_rw), (sg.row)(v), label);
    let (ft, fm, fr) = rfind_t((sg.row)(v), label)->Some_0;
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
    lemma_grow_respects(sg, sg2, s0, s, v, first, label, ft, fm, fr);
}

/// What the grown unkinded variable `v` hands on from `row_rw` it hands on from the row that
/// resolves to it, when `v` does not lack `label`.
proof fn lemma_surface_grown_out(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    s3: &Store,
    s4: &Store,
    s5: &Store,
    s: &Store,
    v: u32,
    first: u32,
    label: Seq<char>,
    ks: Option<Kinds>,
    row_rw: Rw,
)
    requires
        grown_by(s0, s1, s2, s3, s4, s5, s, v, first, label, ks),
        ks is None,
        fin(s0),
        rres(s0, row_rw) == Some(Rw::Var(v)),
    ensures
        grow_out(s0, s, row_rw, label),
{
    lemma_surface_grown_extends(s0, s1, s2, s3, s4, s5, s, v, first, label, ks);
    lemma_surface_grown_binds(s0, s1, s2, s3, s4, s5, s, v, first, label, ks);
    lemma_surface_grown_fin(s0, s1, s2, s3, s4, s5, s, v, first, label, ks);
    lemma_grow_out_grown(s0, s, row_rw, v, first, label);
}

/// Growing `v` keeps the rows well formed and every lacks set kept by its row: the fresh rest
/// `first + 1` lacks what `v` lacked and `label`, so the grown row keeps what `v` lacked.
proof fn lemma_surface_grown_kept(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    s3: &Store,
    s4: &Store,
    s5: &Store,
    s: &Store,
    v: u32,
    first: u32,
    label: Seq<char>,
    ks: Option<Kinds>,
    row_rw: Rw,
)
    requires
        grown_by(s0, s1, s2, s3, s4, s5, s, v, first, label, ks),
        lacks_kept(s0),
        rres(s0, row_rw) == Some(Rw::Var(v)),
    ensures
        lacks_kept(s),
        binds_wf(s0) ==> binds_wf(s),
        rows_wf(s, Rw::Var((first + 1) as u32)),
        forall|l: Seq<char>|
            #![trigger rl_ex(s, Rw::Var((first + 1) as u32), l)]
            l != label && rl_ex(s0, row_rw, l) ==> rl_ex(s, Rw::Var((first + 1) as u32), l),
{
    lemma_surface_grown_extends(s0, s1, s2, s3, s4, s5, s, v, first, label, ks);
    let g = grown_rw(label, first);
    let t = (first + 1) as u32;
    s0.lemma_unbound_above(t);
    assert(rbound(s0, t) is None);
    assert(rbound(s, t) is None);
    assert forall|l: Seq<char>| #[trigger] s.lacks_at(v, u32::MAX, l) implies rl_ex(s, g, l) by {
        assert(s0.lacks_at(v, u32::MAX, l));
        assert(l != label);
        assert(s.lacks_at(t, u32::MAX, l));
        reveal_with_fuel(rl_rd, 3);
        assert(rl_rd(s, g, l, 0));
    }
    lemma_kept_bind(s0, s, v);
    assert forall|l: Seq<char>|
        l != label && rl_ex(s0, row_rw, l) implies #[trigger] rl_ex(s, Rw::Var(t), l) by {
        lemma_rl_to_rres(s0, row_rw, Rw::Var(v), l);
        let n = choose|n: nat| rl_rd(s0, Rw::Var(v), l, n);
        assert(s0.lacks_at(v, u32::MAX, l));
        assert(s.lacks_at(t, u32::MAX, l));
        assert(rl_rd(s, Rw::Var(t), l, 0));
    }
    assert(rl_ex(s, Rw::Var(t), label)) by {
        assert(rl_rd(s, Rw::Var(t), label, 0));
    }
    assert(rwf_rd(s, Rw::Var(t), 0));
    assert(rows_wf(s, Rw::Var(t)));
    assert(rwf_rd(s, g, 0)) by {
        reveal_with_fuel(rwf_rd, 3);
    }
    assert(rebind_wf(s0, s)) by {
        assert forall|w: u32| #![trigger rbound(s, w)]
            rbound(s0, w) is None && rbound(s, w) is Some implies rows_wf(
            s,
            rbound(s, w)->Some_0,
        ) by {
            assert(w == v);
            assert(rbound(s, v) == Some(g));
        }
    }
    lemma_rebind_keeps_of_kept(s0, s);
    if binds_wf(s0) {
        lemma_binds_wf_step(s0, s);
    }
}

/// A substitution that respects the store and gives `row_rw` an entry of `label` gives its rest,
/// past the entry of another label, one too, so the substitution the recursive call found for the
/// rest serves the row.
proof fn lemma_surface_past_respects(
    s0: &Store,
    s: &Store,
    row_rw: Rw,
    l2: Seq<char>,
    ft: Typ,
    mt: Typ,
    rr_rw: Rw,
    label: Seq<char>,
    sg: Subst,
)
    requires
        rres(s0, row_rw) == Some(Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(rr_rw))),
        l2 != label,
        respects(sg, s0),
        rfind_t(apply_rw(sg, row_rw), label) is Some,
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && rfind_t(apply_rw(sg, rr_rw), label) is Some ==> exists|sg2: Subst|
                #[trigger] respects(sg2, s) && agree(sg, sg2, s0.limit()),
    ensures
        exists|sg2: Subst| #[trigger] respects(sg2, s) && agree(sg, sg2, s0.limit()),
{
    let cur = Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(rr_rw));
    lemma_apply_rres(sg, s0, row_rw, cur);
    lemma_rfind_some_kr(apply_rw(sg, row_rw), apply_rw(sg, cur), label);
    assert(rfind_t(apply_rw(sg, rr_rw), label) is Some);
}

/// The row past an entry of another label finds `label` where its rest does, one entry deeper,
/// with the entry kept ahead of what the rest left.
proof fn lemma_surface_past_finds(
    s0: &Store,
    s: &Store,
    row_rw: Rw,
    l2: Seq<char>,
    ft: Typ,
    mt: Typ,
    rr_rw: Rw,
    label: Seq<char>,
    found: (Typ, Typ, Rw),
    exact: bool,
)
    requires
        rres(s0, row_rw) == Some(Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(rr_rw))),
        rw_below(Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(rr_rw)), s0.limit()),
        l2 != label,
        good(s0, s),
        exists|k: nat| rfind_m(s, rr_rw, label, k) == Some(found),
        exact ==> exists|k: nat| rfind_k(s, rr_rw, label, k) == Some(found),
    ensures
        rw_below(Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(rr_rw)), s.limit()),
        exists|k: nat| rfind_m(s, row_rw, label, k) == Some(
            (found.0, found.1, Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(found.2))),
        ),
        exact ==> exists|k: nat| rfind_k(s, row_rw, label, k) == Some(
            (found.0, found.1, Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(found.2))),
        ),
{
    let cur = Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(rr_rw));
    lemma_rw_below_mono(cur, s0.limit(), s.limit());
    lemma_rres_ext(s0, s, row_rw, cur);
    lemma_rres_of_stuck(s, cur);
    reveal_with_fuel(rfind_k, 2);
    reveal_with_fuel(rfind_m, 2);
    let built = Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(found.2));
    reveal_with_fuel(rfind_m, 2);
    let km = choose|k: nat| rfind_m(s, rr_rw, label, k) == Some(found);
    assert(rfind_m(s, row_rw, label, km + 1) == Some((found.0, found.1, built)));
    if exact {
        let k = choose|k: nat| rfind_k(s, rr_rw, label, k) == Some(found);
        assert(rfind_k(s, row_rw, label, k + 1) == Some((found.0, found.1, built)));
    }
}

/// The row past an entry of another label keeps what its rest keeps: the labels the row has,
/// the rest has, so the grown rest has them, and so does the row with the entry ahead of it.
proof fn lemma_surface_past_kept(
    s0: &Store,
    s: &Store,
    row_rw: Rw,
    l2: Seq<char>,
    ft: Typ,
    mt: Typ,
    rr_rw: Rw,
    label: Seq<char>,
    inner: Rw,
)
    requires
        rres(s0, row_rw) == Some(Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(rr_rw))),
        l2 != label,
        forall|l: Seq<char>|
            #![trigger rl_ex(s, inner, l)]
            l != label && rl_ex(s0, rr_rw, l) ==> rl_ex(s, inner, l),
        rows_wf(s0, rr_rw) ==> rows_wf(s, inner),
    ensures
        forall|l: Seq<char>|
            #![trigger rl_ex(s, Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(inner)), l)]
            l != label && rl_ex(s0, row_rw, l) ==> rl_ex(
                s,
                Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(inner)),
                l,
            ),
        rows_wf(s0, row_rw) ==> rows_wf(
            s,
            Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(inner)),
        ),
{
    let cur = Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(rr_rw));
    let built = Rw::Ext(l2, Box::new(ft), Box::new(mt), Box::new(inner));
    assert forall|l: Seq<char>|
        l != label && rl_ex(s0, row_rw, l) implies #[trigger] rl_ex(s, built, l) by {
        lemma_rl_to_rres(s0, row_rw, cur, l);
        let n = choose|n: nat| rl_rd(s0, cur, l, n);
        assert(l != l2);
        assert(rl_rd(s0, rr_rw, l, n));
        assert(rl_ex(s0, rr_rw, l));
        assert(rl_ex(s, inner, l));
        let m2 = choose|m2: nat| rl_rd(s, inner, l, m2);
        assert(rl_rd(s, built, l, m2));
    }
    if rows_wf(s0, row_rw) {
        lemma_rwf_to_rres(s0, row_rw, cur);
        let n = choose|n: nat| rwf_rd(s0, cur, n);
        reveal_with_fuel(rwf_rd, 2);
        assert(rl_ex(s0, rr_rw, l2));
        assert(rwf_rd(s0, rr_rw, n));
        assert(rows_wf(s0, rr_rw));
        assert(rl_ex(s, inner, l2));
        assert(rows_wf(s, inner));
        let m3 = choose|m3: nat| rwf_rd(s, inner, m3);
        let m4 = choose|m4: nat| rl_rd(s, inner, l2, m4);
        assert(rwf_rd(s, built, m3));
    }
}

/// A row that reads as an entry of uncertain presence finds `label` behind it as its rest does:
/// the entry stays ahead of what the rest found.
proof fn lemma_surface_maybe_finds(
    s0: &Store,
    s: &Store,
    row_rw: Rw,
    l2: Seq<char>,
    pres: u32,
    ft: Typ,
    mt: Typ,
    rr_rw: Rw,
    label: Seq<char>,
    found: (Typ, Typ, Rw),
)
    requires
        extends(s0, s),
        s0.limit() <= s.limit(),
        l2 != label,
        rres(s0, row_rw) == Some(Rw::Maybe(
            l2,
            Box::new(Typ::Var(pres)),
            Box::new(ft),
            Box::new(mt),
            Box::new(rr_rw),
        )),
        rw_below(
            Rw::Maybe(l2, Box::new(Typ::Var(pres)), Box::new(ft), Box::new(mt), Box::new(rr_rw)),
            s0.limit(),
        ),
        rw_below(found.2, s.limit()),
        exists|k: nat| rfind_m(s, rr_rw, label, k) == Some(found),
    ensures
        rw_below(built_maybe(l2, pres, ft, mt, found.2), s.limit()),
        exists|k: nat|
            rfind_m(s, row_rw, label, k) == Some(
                (
                    found.0,
                    found.1,
                    Rw::Maybe(
                        l2,
                        Box::new(Typ::Var(pres)),
                        Box::new(ft),
                        Box::new(mt),
                        Box::new(found.2),
                    ),
                ),
            ),
{
    let cur = Rw::Maybe(l2, Box::new(Typ::Var(pres)), Box::new(ft), Box::new(mt), Box::new(rr_rw));
    lemma_rw_below_mono(cur, s0.limit(), s.limit());
    lemma_rres_ext(s0, s, row_rw, cur);
    lemma_rres_of_stuck(s, cur);
    reveal_with_fuel(rfind_m, 2);
    let km = choose|k: nat| rfind_m(s, rr_rw, label, k) == Some(found);
    assert(rfind_m(s, row_rw, label, km + 1) == Some(
        (
            found.0,
            found.1,
            Rw::Maybe(l2, Box::new(Typ::Var(pres)), Box::new(ft), Box::new(mt), Box::new(found.2)),
        ),
    ));
}

/// The row past an entry of uncertain presence keeps what its rest keeps. A label the row has is
/// the entry's own or the rest's; the entry's own is `gone` ahead of the rest, as it stays.
proof fn lemma_surface_maybe_kept(
    s0: &Store,
    s: &Store,
    row_rw: Rw,
    l2: Seq<char>,
    pres: u32,
    ft: Typ,
    mt: Typ,
    rr_rw: Rw,
    label: Seq<char>,
    inner: Rw,
)
    requires
        extends(s0, s),
        l2 != label,
        rres(s0, row_rw) == Some(Rw::Maybe(
            l2,
            Box::new(Typ::Var(pres)),
            Box::new(ft),
            Box::new(mt),
            Box::new(rr_rw),
        )),
        forall|l: Seq<char>|
            #![trigger rl_ex(s, inner, l)]
            l != label && rl_ex(s0, rr_rw, l) ==> rl_ex(s, inner, l),
        rows_wf(s0, rr_rw) ==> rows_wf(s, inner),
    ensures
        forall|l: Seq<char>|
            #![trigger rl_ex(s, built_maybe(l2, pres, ft, mt, inner), l)]
            l != label && rl_ex(s0, row_rw, l) ==> rl_ex(s, built_maybe(l2, pres, ft, mt, inner), l),
        rows_wf(s0, row_rw) ==> rows_wf(s, built_maybe(l2, pres, ft, mt, inner)),
{
    let cur = Rw::Maybe(l2, Box::new(Typ::Var(pres)), Box::new(ft), Box::new(mt), Box::new(rr_rw));
    let built = built_maybe(l2, pres, ft, mt, inner);
    assert forall|l: Seq<char>|
        l != label && rl_ex(s0, row_rw, l) implies #[trigger] rl_ex(s, built, l) by {
        lemma_rl_to_rres(s0, row_rw, cur, l);
        let n = choose|n: nat| rl_rd(s0, cur, l, n);
        assert(rl_rd(s0, rr_rw, l, n));
        assert(rl_ex(s0, rr_rw, l));
        assert(rl_ex(s, inner, l));
        let m2 = choose|m2: nat| rl_rd(s, inner, l, m2);
        if l == l2 {
            assert(gone(s0, cur));
            lemma_gone_ext(s0, s, cur);
            assert(gone(s, built));
        }
        assert(rl_rd(s, built, l, m2));
    }
    if rows_wf(s0, row_rw) {
        lemma_rwf_to_rres(s0, row_rw, cur);
        let n = choose|n: nat| rwf_rd(s0, cur, n);
        reveal_with_fuel(rwf_rd, 2);
        assert(rl_ex(s0, rr_rw, l2));
        assert(rwf_rd(s0, rr_rw, n));
        assert(rows_wf(s0, rr_rw));
        assert(rl_ex(s, inner, l2));
        assert(rows_wf(s, inner));
        let m3 = choose|m3: nat| rwf_rd(s, inner, m3);
        let m4 = choose|m4: nat| rl_rd(s, inner, l2, m4);
        assert(rwf_rd(s, built, m3));
    }
}

/// The row `kept_maybe` builds around `inner`.
spec fn built_maybe(l2: Seq<char>, pres: u32, ft: Typ, mt: Typ, inner: Rw) -> Rw {
    Rw::Maybe(l2, Box::new(Typ::Var(pres)), Box::new(ft), Box::new(mt), Box::new(inner))
}

} // verus!
