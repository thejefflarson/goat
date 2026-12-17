//! Two entries of uncertain presence: the parts `unify_entries` unifies (`mm_v`), read as one
//! pair of `vpair`s, and the premises they meet.

use super::*;
use vstd::prelude::*;

verus! {

/// The function from `xs` to `Unit`. A pair of these reads several parts of a call as one pair
/// for `mg_mid` when the call's own inputs are not in the class `xf_t`.
pub open spec fn vpair(xs: Seq<Typ>) -> Typ {
    Typ::Func(xs, Box::new(Typ::Unit))
}

/// `sg` makes `u` and `v` the same, and they meet the premises and the discipline.
pub open spec fn part_ok(s0: &Store, fs: Set<u32>, sg: Subst, u: Typ, v: Typ) -> bool {
    &&& unifies(sg, u, v)
    &&& prem_one(s0, sg, u)
    &&& prem_one(s0, sg, v)
    &&& fd_t(fs, full(s0, u))
    &&& fd_t(fs, full(s0, v))
}

/// `mg_pre_xf` of two `vpair`s is `part_ok` of each pair of arguments.
pub(in crate::plain) proof fn lemma_vpair(s0: &Store, fs: Set<u32>, sg: Subst, us: Seq<Typ>, vs: Seq<Typ>)
    requires
        fin(s0),
        us.len() == vs.len(),
    ensures
        mg_pre_xf(s0, fs, sg, vpair(us), vpair(vs)) <==> (respects(sg, s0) && forall|i: int|
            0 <= i < us.len() ==> #[trigger] part_ok(s0, fs, sg, us[i], vs[i])),
{
    reveal(mg_pre_xf);
    let (a, b) = (vpair(us), vpair(vs));
    lemma_res_of_stuck(s0, a);
    lemma_res_of_stuck(s0, b);
    lemma_full_func(s0, a, us, Typ::Unit);
    lemma_full_func(s0, b, vs, Typ::Unit);
    lemma_res_of_stuck(s0, Typ::Unit);
    lemma_full_leaf(s0, Typ::Unit);
    lemma_prem_one_func(s0, sg, a, us, Typ::Unit);
    lemma_prem_one_func(s0, sg, b, vs, Typ::Unit);
    let (fa, fb) = (full(s0, a), full(s0, b));
    let (aa, ab) = (apply(sg, a), apply(sg, b));
    reveal_with_fuel(apply, 2);
    reveal_with_fuel(fd_t, 2);
    assert(aa->Func_0.len() == us.len() && *aa->Func_1 == Typ::Unit);
    assert(ab->Func_0.len() == vs.len() && *ab->Func_1 == Typ::Unit);
    assert(aa == Typ::Func(aa->Func_0, aa->Func_1) && ab == Typ::Func(ab->Func_0, ab->Func_1));
    assert(fa == Typ::Func(fa->Func_0, fa->Func_1) && fb == Typ::Func(fb->Func_0, fb->Func_1));
    assert(*fa->Func_1 == Typ::Unit && *fb->Func_1 == Typ::Unit);
    lemma_kall_func(aa->Func_0, *aa->Func_1, ab->Func_0, *ab->Func_1);
    lemma_kall_refl(Typ::Unit);
    assert(prem_one(s0, sg, Typ::Unit));
    if mg_pre_xf(s0, fs, sg, a, b) {
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] part_ok(
            s0,
            fs,
            sg,
            us[i],
            vs[i],
        ) by {
            assert(aa->Func_0[i] == apply(sg, us[i]));
            assert(ab->Func_0[i] == apply(sg, vs[i]));
            assert(kall(aa->Func_0[i], ab->Func_0[i]));
            assert(prem_one(s0, sg, us[i]) && prem_one(s0, sg, vs[i]));
            assert(fd_t(fs, fa->Func_0[i]) && fd_t(fs, fb->Func_0[i]));
        }
    }
    if respects(sg, s0) && forall|i: int|
        0 <= i < us.len() ==> #[trigger] part_ok(s0, fs, sg, us[i], vs[i]) {
        assert forall|i: int| 0 <= i < aa->Func_0.len() implies #[trigger] kall(
            aa->Func_0[i],
            ab->Func_0[i],
        ) by {
            assert(part_ok(s0, fs, sg, us[i], vs[i]));
        }
        assert(kall(aa, ab));
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] prem_one(s0, sg, us[i]) by {
            assert(part_ok(s0, fs, sg, us[i], vs[i]));
        }
        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] prem_one(s0, sg, vs[i]) by {
            assert(part_ok(s0, fs, sg, us[i], vs[i]));
        }
        assert forall|i: int| 0 <= i < fa->Func_0.len() implies fd_t(
            fs,
            #[trigger] fa->Func_0[i],
        ) by {
            assert(part_ok(s0, fs, sg, us[i], vs[i]));
        }
        assert forall|i: int| 0 <= i < fb->Func_0.len() implies fd_t(
            fs,
            #[trigger] fb->Func_0[i],
        ) by {
            assert(part_ok(s0, fs, sg, us[i], vs[i]));
        }
        assert(fd_t(fs, fa) && fd_t(fs, fb));
    }
}

/// The `i`-th arguments of two `vpair`s are a part of the pair, and the pair's premises give
/// theirs.
pub(in crate::plain) proof fn lemma_vpair_part(s0: &Store, us: Seq<Typ>, vs: Seq<Typ>, i: int)
    requires
        fin(s0),
        us.len() == vs.len(),
        0 <= i < us.len(),
        typ_below(us[i], s0.limit()),
        typ_below(vs[i], s0.limit()),
    ensures
        pres_part(s0, vpair(us), vpair(vs), us[i], vs[i]),
        xf_t(full(s0, us[i])) && xf_t(full(s0, vs[i])) ==> xf_part(
            s0,
            vpair(us),
            vpair(vs),
            us[i],
            vs[i],
        ),
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, vpair(us), vpair(vs))]
            mg_pre_xf(s0, fs, sg, vpair(us), vpair(vs)) ==> mg_pre_xf(s0, fs, sg, us[i], vs[i]),
{
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, vpair(us), vpair(vs))]
        mg_pre_xf(s0, fs, sg, vpair(us), vpair(vs)) implies part_ok(s0, fs, sg, us[i], vs[i])
        && mg_pre_xf(s0, fs, sg, us[i], vs[i]) by {
        lemma_vpair(s0, fs, sg, us, vs);
        assert(part_ok(s0, fs, sg, us[i], vs[i]));
        reveal(mg_pre_xf);
    }
}

/// A part of one pair is a part of any pair whose premises give the first pair's.
pub(in crate::plain) proof fn lemma_part_weaken(s0: &Store, a: Typ, b: Typ, a2: Typ, b2: Typ, u: Typ, v: Typ)
    requires
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, a2, b2)]
            mg_pre_xf(s0, fs, sg, a2, b2) ==> mg_pre_xf(s0, fs, sg, a, b),
    ensures
        xf_part(s0, a, b, u, v) ==> xf_part(s0, a2, b2, u, v),
        flag_part(s0, a, b, u, v) ==> flag_part(s0, a2, b2, u, v),
        pres_part(s0, a, b, u, v) ==> pres_part(s0, a2, b2, u, v),
{
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a2, b2)]
        mg_pre_xf(s0, fs, sg, a2, b2) implies mg_pre_xf(s0, fs, sg, a, b) by {}
}

/// The parts `unify_entries` unifies for two entries of uncertain presence, as one function: the
/// entry read as an extension, and its presence.
pub open spec fn mm_v(h: Rw) -> Typ {
    vpair(seq![Typ::Record(as_ext(h)), pres_of(h)])
}

/// The presences, flags, fields and rests of two entries of uncertain presence are parts of
/// `mm_v`.
pub(in crate::plain) proof fn lemma_mm_parts(s0: &Store, ha: Rw, hb: Rw)
    requires
        fin(s0),
        ha is Maybe,
        hb is Maybe,
        ha->Maybe_0 == hb->Maybe_0,
        rw_below(ha, s0.limit()),
        rw_below(hb, s0.limit()),
        ent_xf(s0, ha),
        ent_xf(s0, hb),
    ensures
        pres_part(s0, mm_v(ha), mm_v(hb), *ha->Maybe_1, *hb->Maybe_1),
        flag_part(s0, mm_v(ha), mm_v(hb), *ha->Maybe_3, *hb->Maybe_3),
        xf_part(s0, mm_v(ha), mm_v(hb), *ha->Maybe_2, *hb->Maybe_2),
        xf_part(
            s0,
            mm_v(ha),
            mm_v(hb),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(*hb->Maybe_4),
        ),
{
    let (ea, eb) = (as_ext(ha), as_ext(hb));
    let (us, vs) = (seq![Typ::Record(ea), pres_of(ha)], seq![Typ::Record(eb), pres_of(hb)]);
    reveal_with_fuel(rw_below, 2);
    lemma_rres_of_stuck(s0, ea);
    lemma_rres_of_stuck(s0, eb);
    assert(ea == Rw::Ext(ha->Maybe_0, ha->Maybe_2, ha->Maybe_3, ha->Maybe_4));
    assert(eb == Rw::Ext(hb->Maybe_0, hb->Maybe_2, hb->Maybe_3, hb->Maybe_4));
    assert(as_ext(ea) == ea && as_ext(eb) == eb);
    assert(ent_xf(s0, ea) && ent_xf(s0, eb));
    assert(rw_below(ea, s0.limit()) && rw_below(eb, s0.limit()));
    assert(typ_below(Typ::Record(ea), s0.limit()) && typ_below(Typ::Record(eb), s0.limit()));
    lemma_entries_parts(s0, ea, eb, ea, eb);
    assert(us[0] == Typ::Record(ea) && vs[0] == Typ::Record(eb));
    assert(us[1] == *ha->Maybe_1 && vs[1] == *hb->Maybe_1);
    lemma_vpair_part(s0, us, vs, 0);
    lemma_vpair_part(s0, us, vs, 1);
    let (ta, tb) = (Typ::Record(ea), Typ::Record(eb));
    lemma_part_weaken(s0, ta, tb, mm_v(ha), mm_v(hb), *ha->Maybe_3, *hb->Maybe_3);
    lemma_part_weaken(s0, ta, tb, mm_v(ha), mm_v(hb), *ha->Maybe_2, *hb->Maybe_2);
    lemma_part_weaken(
        s0,
        ta,
        tb,
        mm_v(ha),
        mm_v(hb),
        Typ::Record(*ha->Maybe_4),
        Typ::Record(*hb->Maybe_4),
    );
}

/// One side of `lemma_mm_pre`: the record read as an extension and the presence meet the
/// premises and the discipline, and the presence's image is `Unit` or `Bool`.
pub(in crate::plain) proof fn lemma_mm_side(s0: &Store, fs: Set<u32>, sg: Subst, r: Rw, h: Rw)
    requires
        fin(s0),
        respects(sg, s0),
        rres(s0, r) == Some(h),
        h is Maybe,
        prem_one(s0, sg, Typ::Record(r)),
        fd_t(fs, full(s0, Typ::Record(r))),
    ensures
        prem_one(s0, sg, Typ::Record(as_ext(h))),
        prem_one(s0, sg, *h->Maybe_1),
        prem_one(s0, sg, *h->Maybe_2),
        fd_t(fs, full(s0, Typ::Record(as_ext(h)))),
        fd_t(fs, full(s0, *h->Maybe_1)),
        fd_t(fs, full(s0, *h->Maybe_2)),
        fd_flag(fs, full(s0, *h->Maybe_3)),
        apply(sg, *h->Maybe_1) == Typ::Unit || apply(sg, *h->Maybe_1) == Typ::Bool,
        apply(sg, *h->Maybe_1) == apply(sg, full(s0, *h->Maybe_1)),
{
    let (l, p, f, m, n) = (h->Maybe_0, *h->Maybe_1, *h->Maybe_2, *h->Maybe_3, *h->Maybe_4);
    let e = as_ext(h);
    let (t, te, tn) = (Typ::Record(r), Typ::Record(e), Typ::Record(n));
    lemma_entry_side(s0, sg, fs, r, h);
    lemma_res_of_stuck(s0, t);
    lemma_row_fin(s0, t);
    lemma_prem_one_record(s0, sg, t, r);
    lemma_prem_rw_maybe(s0, sg, r, l, p, f, m, n);
    lemma_pres_leaf(s0, sg, p);
    lemma_rres_of_stuck(s0, e);
    lemma_res_of_stuck(s0, te);
    lemma_row_fin(s0, te);
    lemma_prem_one_record(s0, sg, te, e);
    lemma_prem_rw_ext(s0, sg, e, l, f, m, n);
    lemma_res_of_stuck(s0, tn);
    lemma_prem_one_record(s0, sg, tn, n);
    lemma_full_record(s0, te, e);
    lemma_full_rw_ext(s0, e, l, f, m, n);
    lemma_full_record(s0, tn, n);
    assert(fd_rw(fs, full_rw(s0, n)));
    assert(fd_rw(fs, full_rw(s0, e)));
}

/// The `unifies` half of `lemma_mm_pre`: the presences are the same under `sg`, and so are the
/// entries read as extensions. The rests are by `unifies`; the fields and flags by `unifies` when
/// present and by `rows_agree` when absent.
proof fn lemma_mm_unifies(s0: &Store, fs: Set<u32>, sg: Subst, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        ha is Maybe,
        hb is Maybe,
        ha->Maybe_0 == hb->Maybe_0,
        mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb)),
        prem_one(s0, sg, *ha->Maybe_2),
        prem_one(s0, sg, *hb->Maybe_2),
        fd_t(fs, full(s0, *ha->Maybe_2)),
        fd_t(fs, full(s0, *hb->Maybe_2)),
        fd_flag(fs, full(s0, *ha->Maybe_3)),
        fd_flag(fs, full(s0, *hb->Maybe_3)),
        apply(sg, *ha->Maybe_1) == apply(sg, full(s0, *ha->Maybe_1)),
        apply(sg, *hb->Maybe_1) == apply(sg, full(s0, *hb->Maybe_1)),
    ensures
        unifies(sg, Typ::Record(as_ext(ha)), Typ::Record(as_ext(hb))),
        unifies(sg, *ha->Maybe_1, *hb->Maybe_1),
{
    reveal(mg_pre);
    let l = ha->Maybe_0;
    let (pa, fa, ma, na) = (*ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let (pb, fb, mb, nb) = (*hb->Maybe_1, *hb->Maybe_2, *hb->Maybe_3, *hb->Maybe_4);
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
    lemma_kall_refl(pp);
    if pp == Typ::Bool {
        let (xa, xb) = (full(s0, Typ::Record(ra)), full(s0, Typ::Record(rb)));
        lemma_res_of_stuck(s0, Typ::Record(ra));
        lemma_res_of_stuck(s0, Typ::Record(rb));
        lemma_full_record(s0, Typ::Record(ra), ra);
        lemma_full_record(s0, Typ::Record(rb), rb);
        lemma_row_fin(s0, Typ::Record(ra));
        lemma_row_fin(s0, Typ::Record(rb));
        lemma_full_rw_maybe(s0, ra, l, pa, fa, ma, na);
        lemma_full_rw_maybe(s0, rb, l, pb, fb, mb, nb);
        assert(rows_agree(sg, xa, xb));
        reveal_with_fuel(apply, 3);
        assert(full_rw(s0, ra) == Rw::Maybe(
            l,
            Box::new(full(s0, pa)),
            Box::new(full(s0, fa)),
            Box::new(full(s0, ma)),
            Box::new(full_rw(s0, na)),
        ));
        assert(full_rw(s0, rb) == Rw::Maybe(
            l,
            Box::new(full(s0, pb)),
            Box::new(full(s0, fb)),
            Box::new(full(s0, mb)),
            Box::new(full_rw(s0, nb)),
        ));
        assert(apply(sg, xa) == Typ::Record(
            Rw::Maybe(
                l,
                Box::new(apply(sg, full(s0, pa))),
                Box::new(apply(sg, full(s0, fa))),
                Box::new(apply(sg, full(s0, ma))),
                Box::new(apply_rw(sg, full_rw(s0, na))),
            ),
        ));
        assert(apply(sg, xb) == Typ::Record(
            Rw::Maybe(
                l,
                Box::new(apply(sg, full(s0, pb))),
                Box::new(apply(sg, full(s0, fb))),
                Box::new(apply(sg, full(s0, mb))),
                Box::new(apply_rw(sg, full_rw(s0, nb))),
            ),
        ));
        let n = choose|n: nat| ag_n(n, apply(sg, xa), apply(sg, xb));
        let (ffa, ffb) = (apply(sg, full(s0, fa)), apply(sg, full(s0, fb)));
        lemma_ag_dead_head(
            n,
            l,
            apply(sg, full(s0, pa)),
            ffa,
            apply(sg, full(s0, ma)),
            apply_rw(sg, full_rw(s0, na)),
            apply(sg, full(s0, pb)),
            ffb,
            apply(sg, full(s0, mb)),
            apply_rw(sg, full_rw(s0, nb)),
        );
        lemma_fd_flags_leaf(fs, full(s0, fa));
        lemma_fd_flags_leaf(fs, full(s0, fb));
        lemma_apply_full(sg, s0, fa);
        lemma_apply_full(sg, s0, fb);
        lemma_kall_trans(ff, ffa, ffb);
        lemma_kall_sym(gg, ffb);
        lemma_kall_trans(ff, ffb, gg);
        let (fma, fmb) = (full(s0, ma), full(s0, mb));
        assert(ps_a(sg, fma) && flags_leaf(fma));
        assert(ps_a(sg, fmb) && flags_leaf(fmb));
        lemma_apply_full(sg, s0, ma);
        lemma_apply_full(sg, s0, mb);
        lemma_kall_trans(mm, apply(sg, fma), apply(sg, fmb));
        lemma_kall_sym(m2, apply(sg, fmb));
        lemma_kall_trans(mm, apply(sg, fmb), m2);
    }
    lemma_kr_all_cons(l, ff, mm, nn, gg, m2, n2);
    lemma_kall_rows(apply_rw(sg, as_ext(ha)), apply_rw(sg, as_ext(hb)));
}

/// What `mm_v` asks of the parts, from what `mg_pre` gives of the records.
pub(in crate::plain) proof fn lemma_mm_pre(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        ha is Maybe,
        hb is Maybe,
        ha->Maybe_0 == hb->Maybe_0,
    ensures
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb))]
            mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb)) ==> mg_pre_xf(
                s0,
                fs,
                sg,
                mm_v(ha),
                mm_v(hb),
            ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, ta, tb)]
        mg_pre(s0, fs, sg, ta, tb) implies mg_pre_xf(s0, fs, sg, mm_v(ha), mm_v(hb)) by {
        reveal(mg_pre);
        lemma_mm_side(s0, fs, sg, ra, ha);
        lemma_mm_side(s0, fs, sg, rb, hb);
        lemma_mm_unifies(s0, fs, sg, ra, rb, ha, hb);
        let us = seq![Typ::Record(as_ext(ha)), pres_of(ha)];
        let vs = seq![Typ::Record(as_ext(hb)), pres_of(hb)];
        assert(us[0] == Typ::Record(as_ext(ha)) && us[1] == pres_of(ha));
        assert(vs[0] == Typ::Record(as_ext(hb)) && vs[1] == pres_of(hb));
        assert(part_ok(s0, fs, sg, us[0], vs[0]));
        assert(part_ok(s0, fs, sg, us[1], vs[1]));
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] part_ok(
            s0,
            fs,
            sg,
            us[i],
            vs[i],
        ) by {
            assert(i == 0 || i == 1);
        }
        lemma_vpair(s0, fs, sg, us, vs);
    }
}

/// Step 2 under `mg_pre`, and the class kept by the old variables: what a call whose inputs have
/// an entry of uncertain presence at each head claims. `mg_call_xf` is not claimed: without
/// `rows_agree` two absent entries need not have the same fields, and the unifier unifies them.
#[verifier::opaque]
pub open spec fn mg_res_ag(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& mg_call(s0, s, a, b)
    &&& xf_keeps(s0, s)
}

/// An arm that threaded `mg_mid` through a pair `va`, `vb` whose premises `mg_pre` of the inputs
/// gives: step 2 with the empty re-choice.
pub(in crate::plain) proof fn lemma_mm_res(s0: &Store, s: &Store, a: Typ, b: Typ, va: Typ, vb: Typ)
    requires
        mg_mid(s0, s, va, vb),
        xf_keeps(s0, s),
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre(s0, fs, sg, a, b)]
            mg_pre(s0, fs, sg, a, b) ==> mg_pre_xf(s0, fs, sg, va, vb),
    ensures
        mg_res_ag(s0, s, a, b),
{
    reveal(mg_res_ag);
    reveal(mg_call);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        assert(mg_pre_xf(s0, fs, sg, va, vb));
        let (sg2, fs2) = choose|sg2: Subst, fs2: Set<u32>|
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            };
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, a, b);
    }
}

/// The record of an entry read as an extension is in the class `xf_t` when its field and rest are.
pub(in crate::plain) proof fn lemma_ent_xf_ext(s0: &Store, h: Rw)
    requires
        fin(s0),
        h is Maybe,
        ent_xf(s0, h),
    ensures
        xf_t(full(s0, Typ::Record(as_ext(h)))),
{
    let e = as_ext(h);
    let (l, f, m, n) = (h->Maybe_0, *h->Maybe_2, *h->Maybe_3, *h->Maybe_4);
    let (te, tn) = (Typ::Record(e), Typ::Record(n));
    lemma_rres_of_stuck(s0, e);
    lemma_res_of_stuck(s0, te);
    lemma_full_record(s0, te, e);
    lemma_row_fin(s0, te);
    lemma_full_rw_ext(s0, e, l, f, m, n);
    lemma_res_of_stuck(s0, tn);
    lemma_full_record(s0, tn, n);
    assert(e == Rw::Ext(l, Box::new(f), Box::new(m), Box::new(n)));
    assert(xf_t(full(s0, f)));
    assert(xf_t(full(s0, tn)));
    assert(xf_rw(full_rw(s0, n)));
    assert(full_rw(s0, e) == Rw::Ext(
        l,
        Box::new(full(s0, f)),
        Box::new(full(s0, m)),
        Box::new(full_rw(s0, n)),
    ));
    assert(xf_rw(full_rw(s0, e)));
}

/// The image of a row in the class `xf_t` that lacks `l`, as `rl_d` reads it, lacks `l` under a
/// substitution that respects the store.
pub(in crate::plain) proof fn lemma_rl_apply(sg: Subst, s: &Store, r: Rw, l: Seq<char>)
    requires
        respects(sg, s),
        xf_rw(r),
        rl_d(s, r, l),
    ensures
        rl(s, apply_rw(sg, r), l),
    decreases r,
{
    if let Rw::Ext(_, _, _, rest) = r {
        lemma_rl_apply(sg, s, *rest, l);
    }
}

} // verus!
