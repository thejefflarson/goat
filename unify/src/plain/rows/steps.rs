//! Facts about one step of row unification: what a substitution that respects the store does
//! with the entries, heads and fresh variables the steps touch.

use super::*;
use vstd::prelude::*;

verus! {

/// The same for rows: a row variable `x` and a row `ro`.
pub(in crate::plain) proof fn lemma_unify_rvar(
    sg: Subst,
    s: &Store,
    ra: Rw,
    rb: Rw,
    rx: Rw,
    ro: Rw,
    x: u32,
    h: Rw,
    var_first: bool,
)
    requires
        respects(sg, s),
        unifies_rw(sg, ra, rb),
        var_first ==> rx == ra && ro == rb,
        !var_first ==> rx == rb && ro == ra,
        rres(s, rx) == Some(Rw::Var(x)),
        rres(s, ro) == Some(h),
    ensures
        kr_all((sg.row)(x), apply_rw(sg, h)),
{
    lemma_apply_rres(sg, s, rx, Rw::Var(x));
    lemma_apply_rres(sg, s, ro, h);
    if !var_first {
        lemma_kr_all_sym(apply_rw(sg, ra), apply_rw(sg, rb));
    }
    assert(apply_rw(sg, Rw::Var(x)) == (sg.row)(x));
    lemma_kr_all_sym(apply_rw(sg, rx), (sg.row)(x));
    lemma_kr_all_trans((sg.row)(x), apply_rw(sg, rx), apply_rw(sg, ro));
    lemma_kr_all_trans((sg.row)(x), apply_rw(sg, ro), apply_rw(sg, h));
}

/// A row that `rfind_k` finds an entry in reads, under a substitution that respects the store, as
/// that entry in front of the rest, up to `req`.
pub(in crate::plain) proof fn lemma_rfind_apply(sg: Subst, s: &Store, r: Rw, l: Seq<char>, k: nat)
    requires
        respects(sg, s),
        rfind_k(s, r, l, k) is Some,
    ensures
        match rfind_k(s, r, l, k) {
            Some((ft, fm, fr)) => kr_all(
                apply_rw(sg, r),
                Rw::Ext(
                    l,
                    Box::new(apply(sg, ft)),
                    Box::new(apply(sg, fm)),
                    Box::new(apply_rw(sg, fr)),
                ),
            ),
            None => true,
        },
    decreases k,
{
    reveal_with_fuel(rfind_k, 2);
    if let Some(Rw::Ext(l2, t, m, rest)) = rres(s, r) {
        let h = Rw::Ext(l2, t, m, rest);
        lemma_apply_rres(sg, s, r, h);
        if l2 != l {
            lemma_rfind_apply(sg, s, *rest, l, (k - 1) as nat);
            let (ft, fm, fr1) = rfind_k(s, *rest, l, (k - 1) as nat)->Some_0;
            let (at, am) = (apply(sg, *t), apply(sg, *m));
            let (aft, afm, f) = (apply(sg, ft), apply(sg, fm), apply_rw(sg, fr1));
            let inner = Rw::Ext(l, Box::new(aft), Box::new(afm), Box::new(f));
            let x1 = apply_rw(sg, h);
            let x2 = Rw::Ext(l2, Box::new(at), Box::new(am), Box::new(inner));
            let y = Rw::Ext(
                l,
                Box::new(aft),
                Box::new(afm),
                Box::new(Rw::Ext(l2, Box::new(at), Box::new(am), Box::new(f))),
            );
            lemma_kall_refl(at);
            lemma_kall_refl(am);
            lemma_kr_all_cons(l2, at, am, apply_rw(sg, *rest), at, am, inner);
            lemma_kr_all_trans(apply_rw(sg, r), x1, x2);
            reveal_with_fuel(rfind_t, 3);
            assert(rfind_t(y, l2) == Some((at, am, inner)));
            lemma_kr_all_refl(inner);
            lemma_kr_all_find(l2, at, am, inner, y);
            lemma_kr_all_trans(apply_rw(sg, r), x2, y);
        }
    }
}

/// Two rows that start with entries of one label, made the same by a substitution that respects
/// the store, have the same field, flag and rest.
pub(in crate::plain) proof fn lemma_unify_rows_cons(
    sg: Subst,
    s: &Store,
    ra: Rw,
    rb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    fb: Typ,
    mb: Typ,
    nb: Rw,
)
    requires
        respects(sg, s),
        unifies_rw(sg, ra, rb),
        rres(s, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s, rb) == Some(Rw::Ext(l, Box::new(fb), Box::new(mb), Box::new(nb))),
    ensures
        unifies(sg, fa, fb),
        unifies(sg, ma, mb),
        unifies_rw(sg, na, nb),
{
    let (ha, hb) = (
        Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na)),
        Rw::Ext(l, Box::new(fb), Box::new(mb), Box::new(nb)),
    );
    lemma_apply_rres(sg, s, ra, ha);
    lemma_apply_rres(sg, s, rb, hb);
    lemma_kr_all_via(apply_rw(sg, ra), apply_rw(sg, rb), apply_rw(sg, ha), apply_rw(sg, hb));
    lemma_kr_all_cons(
        l,
        apply(sg, fa),
        apply(sg, ma),
        apply_rw(sg, na),
        apply(sg, fb),
        apply(sg, mb),
        apply_rw(sg, nb),
    );
}

/// Two rows, the first starting with an entry and the second holding an entry of that label that
/// `rfind_k` finds, made the same by a substitution that respects the store: the entries and the
/// rows without them are made the same.
pub(in crate::plain) proof fn lemma_unify_rows_swap(
    sg: Subst,
    s: &Store,
    ra: Rw,
    rb: Rw,
    hb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    fb: Typ,
    mb: Typ,
    nb: Rw,
    k: nat,
)
    requires
        respects(sg, s),
        unifies_rw(sg, ra, rb),
        rres(s, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s, rb) == Some(hb),
        rfind_k(s, hb, l, k) == Some((fb, mb, nb)),
    ensures
        unifies(sg, fa, fb),
        unifies(sg, ma, mb),
        unifies_rw(sg, na, nb),
{
    let ha = Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na));
    lemma_apply_rres(sg, s, ra, ha);
    lemma_apply_rres(sg, s, rb, hb);
    lemma_rfind_apply(sg, s, hb, l, k);
    let hf = Rw::Ext(
        l,
        Box::new(apply(sg, fb)),
        Box::new(apply(sg, mb)),
        Box::new(apply_rw(sg, nb)),
    );
    lemma_kr_all_via(apply_rw(sg, ra), apply_rw(sg, rb), apply_rw(sg, ha), apply_rw(sg, hb));
    lemma_kr_all_refl(apply_rw(sg, ha));
    lemma_kr_all_via(apply_rw(sg, ha), apply_rw(sg, hb), apply_rw(sg, ha), hf);
    lemma_kr_all_cons(
        l,
        apply(sg, fa),
        apply(sg, ma),
        apply_rw(sg, na),
        apply(sg, fb),
        apply(sg, mb),
        apply_rw(sg, nb),
    );
}

/// Binding the unbound row variable `x`, which `ra` reads as, to the head `h` that `rb` reads
/// as makes the two read the same.
pub(in crate::plain) proof fn lemma_bind_row_sound(s: &Store, s2: &Store, ra: Rw, rb: Rw, x: u32, h: Rw)
    requires
        extends(s, s2),
        rres(s, ra) == Some(Rw::Var(x)),
        rres(s, rb) == Some(h),
        rbound(s2, x) == Some(h),
    ensures
        forall|n: nat| #[trigger] eqv_rw(s2, ra, rb, n),
{
    lemma_rres_ext(s, s2, ra, Rw::Var(x));
    lemma_rres_ext(s, s2, rb, h);
    lemma_rres_step(s2, x, h);
    assert forall|n: nat| #[trigger] eqv_rw(s2, ra, rb, n) by {
        lemma_eqv_rw_of_res_eq(s2, ra, rb, n);
    }
}

/// The same head gives the same entry.
pub(in crate::plain) proof fn lemma_rfind_of_res_eq(s: &Store, r1: Rw, r2: Rw, l: Seq<char>, k: nat)
    requires
        rres(s, r1) == rres(s, r2),
    ensures
        rfind_k(s, r1, l, k) == rfind_k(s, r2, l, k),
{
    reveal_with_fuel(rfind_k, 2);
}

pub(in crate::plain) proof fn lemma_rfind_m_of_res_eq(s: &Store, r1: Rw, r2: Rw, l: Seq<char>, k: nat)
    requires
        rres(s, r1) == rres(s, r2),
    ensures
        rfind_m(s, r1, l, k) == rfind_m(s, r2, l, k),
{
    reveal_with_fuel(rfind_m, 2);
}

/// Growing the row variable `v` with an entry `l` on the fresh ids `first` to `first + 2` (the field,
/// what follows, the flag) keeps a substitution that gives `v` a row with an entry `l` respecting
/// the store, once it gives the fresh ids what the entry and the rest of that row are.
pub(in crate::plain) proof fn lemma_grow_respects(
    sg: Subst,
    sg2: Subst,
    s0: &Store,
    s: &Store,
    v: u32,
    first: u32,
    l: Seq<char>,
    ft: Typ,
    fm: Typ,
    fr: Rw,
)
    requires
        s0.wf(),
        respects(sg, s0),
        first as int == s0.limit(),
        first + 3 < u32::MAX,
        v < s0.limit(),
        forall|w: u32| #[trigger] bound(s, w) == bound(s0, w),
        forall|w: u32| w != v ==> #[trigger] rbound(s, w) == rbound(s0, w),
        rbound(s, v) == Some(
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
        rfind_t((sg.row)(v), l) == Some((ft, fm, fr)),
        forall|w: u32|
            #[trigger] sub_ty(sg2, w) == if w == first {
                ft
            } else if w == first + 2 {
                fm
            } else {
                sub_ty(sg, w)
            },
        forall|w: u32|
            #[trigger] sub_row(sg2, w) == if w == first + 1 {
                fr
            } else {
                sub_row(sg, w)
            },
        sg2.tsort == sg.tsort,
        sg2.rsort == sg.rsort,
    ensures
        agree(sg, sg2, s0.limit()),
        respects(sg2, s),
{
    let x = (sg.row)(v);
    lemma_rwf_find(s0, x, l);
    assert(lacks_grow(s0, s)) by {
        assert forall|w: u32, l2: Seq<char>| #![trigger s.lacks_at(w, u32::MAX, l2)]
            s0.lacks_at(w, u32::MAX, l2) implies s.lacks_at(w, u32::MAX, l2) by {}
    }
    assert(agree(sg, sg2, s0.limit())) by {
        assert forall|w: u32| #![trigger sub_ty(sg2, w)] w < s0.limit() implies sub_ty(sg2, w)
            == sub_ty(sg, w) by {}
        assert forall|w: u32| #![trigger sub_row(sg2, w)] w < s0.limit() implies sub_row(sg2, w)
            == sub_row(sg, w) by {}
    }
    let g = Rw::Ext(
        l,
        Box::new(Typ::Var(first)),
        Box::new(Typ::Var((first + 2) as u32)),
        Box::new(Rw::Var((first + 1) as u32)),
    );
    let ext = Rw::Ext(l, Box::new(ft), Box::new(fm), Box::new(fr));
    lemma_kr_all_refl(fr);
    lemma_kall_refl(ft);
    lemma_kall_refl(fm);
    lemma_kr_all_find(l, ft, fm, fr, x);
    lemma_kr_all_sym(ext, x);
    assert(sub_ty(sg2, first) == ft);
    assert(sub_ty(sg2, (first + 2) as u32) == fm);
    assert(sub_row(sg2, (first + 1) as u32) == fr);
    assert(apply(sg2, Typ::Var(first)) == ft);
    assert(apply(sg2, Typ::Var((first + 2) as u32)) == fm);
    assert(apply_rw(sg2, Rw::Var((first + 1) as u32)) == fr);
    assert(apply_rw(sg2, g) == ext);
    assert forall|w: u32, u: Typ| #![trigger bound(s, w), apply(sg2, u)]
        bound(s, w) == Some(u) implies kall((sg2.ty)(w), apply(sg2, u)) by {
        assert(bound(s0, w) == Some(u));
        s0.lemma_bound_below(w);
        lemma_apply_agree(sg, sg2, s0.limit(), u);
        assert(sub_ty(sg2, w) == sub_ty(sg, w));
    }
    assert forall|w: u32, u: Rw| #![trigger rbound(s, w), apply_rw(sg2, u)]
        rbound(s, w) == Some(u) implies kr_all((sg2.row)(w), apply_rw(sg2, u)) by {
        if w == v {
            assert(sub_row(sg2, v) == sub_row(sg, v));
        } else {
            assert(rbound(s0, w) == Some(u));
            s0.lemma_bound_below(w);
            lemma_apply_rw_agree(sg, sg2, s0.limit(), u);
            assert(sub_row(sg2, w) == sub_row(sg, w));
        }
    }
    assert forall|w: u32, l2: Seq<char>| #![trigger s.lacks_at(w, u32::MAX, l2)]
        s.lacks_at(w, u32::MAX, l2) implies rl(s, (sg2.row)(w), l2) by {
        if s0.lacks_at(w, u32::MAX, l2) {
            if w >= s0.limit() {
                s0.lemma_unbound_above(w);
            }
            assert(sub_row(sg2, w) == sub_row(sg, w));
            lemma_rl_mono(s0, s, (sg.row)(w), l2);
        } else {
            assert(w == first + 1);
            assert(sub_row(sg2, w) == fr);
            if s0.lacks_at(v, u32::MAX, l2) {
                lemma_rl_kr(s0, ext, x, l2);
                lemma_rl_mono(s0, s, fr, l2);
            } else {
                lemma_rl_mono(s0, s, fr, l2);
            }
        }
    }
    assert forall|w: u32| #![trigger rwf(s, (sg2.row)(w))] rwf(s, (sg2.row)(w)) by {
        if w == first + 1 {
            lemma_rwf_mono(s0, s, fr);
        } else {
            assert(sub_row(sg2, w) == sub_row(sg, w));
            assert(rwf(s0, (sg.row)(w)));
            lemma_rwf_mono(s0, s, (sg.row)(w));
        }
    }
    assert(sorted_by(sg2, s)) by {
        assert forall|w: u32| #![trigger s.sort_at(w, u32::MAX)]
            exists|t: Typ| kall((sg2.ty)(w), t) && sat_b(
                sg2,
                s.sort_at(w, u32::MAX),
                t,
                Seq::empty(),
            ) by {
            s0.lemma_sorts_follow_kinds(s, w, u32::MAX);
            if w == first || w == first + 2 {
                s0.lemma_unbound_above(w);
                lemma_kall_refl((sg2.ty)(w));
                lemma_sat_any(sg2, (sg2.ty)(w), Seq::empty());
            } else {
                let t = choose|t: Typ|
                    kall((sg.ty)(w), t) && sat_b(
                        sg,
                        s0.sort_at(w, u32::MAX),
                        t,
                        Seq::empty(),
                    );
                assert(sub_ty(sg2, w) == sub_ty(sg, w));
                lemma_sat_agree(sg, sg2, s0.sort_at(w, u32::MAX), t, Seq::empty());
            }
        }
        assert forall|w: u32| #![trigger s.row_sort_at(w, u32::MAX)]
            exists|r: Rw| kr_all((sg2.row)(w), r) && rsat_b(
                sg2,
                s.row_sort_at(w, u32::MAX),
                r,
                Seq::empty(),
            ) by {
            s0.lemma_row_sorts_follow_row_kinds(s, w, u32::MAX);
            if w == first + 1 {
                s0.lemma_unbound_above(w);
                lemma_kr_all_refl((sg2.row)(w));
                lemma_rsat_any(sg2, (sg2.row)(w), Seq::empty());
            } else {
                let r = choose|r: Rw|
                    kr_all((sg.row)(w), r) && rsat_b(
                        sg,
                        s0.row_sort_at(w, u32::MAX),
                        r,
                        Seq::empty(),
                    );
                assert(sub_row(sg2, w) == sub_row(sg, w));
                lemma_rsat_agree(sg, sg2, s0.row_sort_at(w, u32::MAX), r, Seq::empty());
            }
        }
    }
}

/// Growing the row variable `v`, whose kinds `k` go to the fresh field (without `Appendable`) and
/// the fresh rest, is `good`: `v` is bound to an entry whose field and rest read as satisfying the
/// sort `v` had, and the two fresh variables took sorts of that sort over `Any`.
pub(in crate::plain) proof fn lemma_good_kinded_grow(s0: &Store, s: &Store, v: u32, first: u32, l: Seq<char>, k: Kinds)
    requires
        s0.wf(),
        s.wf(),
        extends(s0, s),
        lacks_grow(s0, s),
        first as int == s0.limit(),
        v < s0.limit(),
        s.limit() == s0.limit() + 3,
        first + 3 < u32::MAX,
        forall|w: u32| #[trigger] bound(s, w) == bound(s0, w),
        forall|w: u32| w != v ==> #[trigger] rbound(s, w) == rbound(s0, w),
        rbound(s0, v) is None,
        rbound(s, v) == Some(
            Rw::Ext(
                l,
                Box::new(Typ::Var(first)),
                Box::new(Typ::Var((first + 2) as u32)),
                Box::new(Rw::Var((first + 1) as u32)),
            ),
        ),
        s0.row_sort_at(v, u32::MAX) == k.sort(),
        s.sort_at(first, u32::MAX) == k.sort(),
        s.row_sort_at((first + 1) as u32, u32::MAX) == k.sort(),
        forall|w: u32| w != first ==> #[trigger] s.sort_at(w, u32::MAX) == s0.sort_at(w, u32::MAX),
        forall|w: u32|
            w != first + 1 ==> #[trigger] s.row_sort_at(w, u32::MAX) == s0.row_sort_at(
                w,
                u32::MAX,
            ),
    ensures
        good(s0, s),
{
    let ks = k.sort();
    let g = Rw::Ext(
        l,
        Box::new(Typ::Var(first)),
        Box::new(Typ::Var((first + 2) as u32)),
        Box::new(Rw::Var((first + 1) as u32)),
    );
    s0.lemma_unbound_above(first);
    s0.lemma_unbound_above((first + 1) as u32);
    assert forall|w: u32| #![trigger bound(s, w)]
        bound(s, w) is None implies finer(s.sort_at(w, u32::MAX), s0.sort_at(w, u32::MAX)) by {
        if w == first {
            assert(s0.sort_at(w, u32::MAX) == Sort::Any);
        }
    }
    assert forall|w: u32| #![trigger rbound(s, w)]
        rbound(s, w) is None implies finer(
        s.row_sort_at(w, u32::MAX),
        s0.row_sort_at(w, u32::MAX),
    ) by {
        if w == first + 1 {
            assert(s0.row_sort_at(w, u32::MAX) == Sort::Any);
        }
    }
    assert forall|w: u32| #![trigger rbound(s, w)]
        rbound(s0, w) is None && rbound(s, w) is Some implies rssat(
        s,
        s0.row_sort_at(w, u32::MAX),
        rbound(s, w)->Some_0,
    ) by {
        assert(w == v);
        reveal(rssat);
        reveal_with_fuel(ssat_n, 2);
        reveal_with_fuel(rssat_n, 3);
        assert(bound(s, first) is None);
        assert(rbound(s, (first + 1) as u32) is None);
        lemma_rres_of_stuck(s, g);
        lemma_res_of_stuck(s, Typ::Var(first));
        lemma_rres_of_stuck(s, Rw::Var((first + 1) as u32));
        assert(rssat_n(s, ks, g, 2));
    }
}

/// Two rows that `gives_rw` make the records (or variants) they close equal.
pub(in crate::plain) proof fn lemma_gives_of_rows(
    s0: &Store,
    s: &Store,
    e0: Set<(Typ, Typ)>,
    e1: Set<(Typ, Typ)>,
    tp: Typ,
    tq: Typ,
    hp: Typ,
    hq: Typ,
    pr: Rw,
    qr: Rw,
)
    requires
        extends(s0, s),
        res(s0, tp) == Some(hp),
        res(s0, tq) == Some(hq),
        (hp == Typ::Record(pr) && hq == Typ::Record(qr)) || (hp == Typ::Variant(pr) && hq
            == Typ::Variant(qr)),
        gives_rw(s, e0, e1, pr, qr),
    ensures
        gives(s, e0, e1, tp, tq),
{
    assert forall|sf: Store, n: nat| extends(s, &sf) && #[trigger] hyp(&sf, e0, n) implies eqv(
        &sf,
        tp,
        tq,
        n,
    ) && hyp(&sf, e1, n) by {
        reveal_with_fuel(eqv, 2);
        lemma_extends_trans(s0, s, &sf);
        lemma_gives_rw_use(s, &sf, e0, e1, pr, qr, n);
        if n > 0 {
            lemma_hyp_mono(&sf, e0, (n - 1) as nat);
            lemma_gives_rw_use(s, &sf, e0, e1, pr, qr, (n - 1) as nat);
            lemma_res_ext(s0, &sf, tp, hp);
            lemma_res_ext(s0, &sf, tq, hq);
            lemma_res_stuck(s0, tp, hp);
            lemma_res_stuck(s0, tq, hq);
            lemma_res_of_stuck(&sf, hp);
            lemma_res_of_stuck(&sf, hq);
        }
    }
}

/// `unify_ext_swap`, where the first row's entry sits at `b_ref`'s `k`-th position: a substitution
/// that respects the store before the step and makes the rows the same has a counterpart
/// respecting the store `ss` after `surface`, and that counterpart makes the entries and the
/// rows without them the same.
pub(in crate::plain) proof fn lemma_swap_counterpart(
    sg: Subst,
    s0: &Store,
    ss: &Store,
    ra: Rw,
    rb: Rw,
    a_ref: Rw,
    b_ref: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    fb: Typ,
    mb: Typ,
    nb: Rw,
    k: nat,
) -> (sg_s: Subst)
    requires
        respects(sg, s0),
        unifies_rw(sg, ra, rb),
        extends(s0, ss),
        rres(s0, ra) == Some(a_ref),
        rres(s0, rb) == Some(b_ref),
        a_ref == Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na)),
        is_rstuck(ss, a_ref),
        is_rstuck(ss, b_ref),
        rw_below(ra, s0.limit()),
        rw_below(rb, s0.limit()),
        s0.limit() <= ss.limit(),
        rfind_k(ss, b_ref, l, k) == Some((fb, mb, nb)),
        forall|sg2: Subst|
            #![trigger respects(sg2, s0)]
            respects(sg2, s0) && rfind_t(apply_rw(sg2, b_ref), l) is Some ==> exists|sg3: Subst|
                #[trigger] respects(sg3, ss) && agree(sg2, sg3, s0.limit()),
    ensures
        respects(sg_s, ss),
        agree(sg, sg_s, s0.limit()),
        unifies(sg_s, fa, fb),
        unifies(sg_s, ma, mb),
        unifies_rw(sg_s, na, nb),
{
    lemma_rres_ext(s0, ss, ra, a_ref);
    lemma_rres_ext(s0, ss, rb, b_ref);
    lemma_rres_of_stuck(ss, a_ref);
    lemma_rres_of_stuck(ss, b_ref);
    lemma_rw_below_mono(ra, s0.limit(), ss.limit());
    lemma_rw_below_mono(rb, s0.limit(), ss.limit());
    lemma_apply_rres(sg, s0, ra, a_ref);
    lemma_apply_rres(sg, s0, rb, b_ref);
    lemma_kr_all_via(
        apply_rw(sg, ra),
        apply_rw(sg, rb),
        apply_rw(sg, a_ref),
        apply_rw(sg, b_ref),
    );
    lemma_kr_all_find(l, apply(sg, fa), apply(sg, ma), apply_rw(sg, na), apply_rw(sg, b_ref));
    let sg_s = choose|sg_s: Subst| respects(sg_s, ss) && agree(sg, sg_s, s0.limit());
    lemma_apply_rw_agree(sg, sg_s, s0.limit(), ra);
    lemma_apply_rw_agree(sg, sg_s, s0.limit(), rb);
    lemma_unify_rows_swap(sg_s, ss, ra, rb, b_ref, l, fa, ma, na, fb, mb, nb, k);
    sg_s
}

/// The rest of that step: a counterpart `sg_s` that respects the store `s1` after the flags and
/// makes the fields the same has a counterpart `sg_c` respecting the store `s2` after the fields,
/// and that makes the rows without the entries the same.
pub(in crate::plain) proof fn lemma_swap_fields_counterpart(
    sg_s: Subst,
    s0: &Store,
    ss: &Store,
    s1: &Store,
    s2: &Store,
    na: Rw,
    nb: Rw,
    fa: Typ,
    fb: Typ,
) -> (sg_c: Subst)
    requires
        respects(sg_s, s1),
        unifies(sg_s, fa, fb),
        unifies_rw(sg_s, na, nb),
        rw_below(na, s0.limit()),
        rw_below(nb, ss.limit()),
        s0.limit() <= s1.limit(),
        ss.limit() <= s1.limit(),
        forall|sg: Subst|
            #![trigger respects(sg, s1)]
            respects(sg, s1) && unifies(sg, fa, fb) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, s2) && agree(sg, sg2, s1.limit()),
    ensures
        respects(sg_c, s2),
        agree(sg_s, sg_c, s1.limit()),
        unifies_rw(sg_c, na, nb),
{
    let sg_c = choose|sg_c: Subst| respects(sg_c, s2) && agree(sg_s, sg_c, s1.limit());
    lemma_rw_below_mono(na, s0.limit(), s1.limit());
    lemma_rw_below_mono(nb, ss.limit(), s1.limit());
    lemma_apply_rw_agree(sg_s, sg_c, s1.limit(), na);
    lemma_apply_rw_agree(sg_s, sg_c, s1.limit(), nb);
    sg_c
}

} // verus!
