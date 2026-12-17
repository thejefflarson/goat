//! The parts of a pair of records one of which resolves to an entry of uncertain presence and the
//! other to an entry that is absent, and the facts about presence they rest on.

use super::*;
use vstd::prelude::*;

verus! {

/// The parts of a pair of records one of which resolves to an entry of uncertain presence and the
/// other to the empty row (`left` when the entry is in the first): every `sg` that makes the records
/// the same reads the presence as absent, and the record of the row behind the entry, against the
/// record of the empty side, is a part of the pair.
pub(in crate::plain) proof fn lemma_absent_parts(s0: &Store, ra: Rw, rb: Rw, h: Rw, left: bool)
    requires
        fin(s0),
        h is Maybe,
        left ==> rres(s0, ra) == Some(h) && rres(s0, rb) == Some(Rw::Empty),
        !left ==> rres(s0, rb) == Some(h) && rres(s0, ra) == Some(Rw::Empty),
        rw_below(ra, s0.limit()),
        rw_below(rb, s0.limit()),
        rw_below(h, s0.limit()),
        xf_t(full(s0, Typ::Record(*h->Maybe_4))),
    ensures
        pres_part(s0, Typ::Record(ra), Typ::Record(rb), *h->Maybe_1, Typ::Bool),
        left ==> xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(*h->Maybe_4),
            Typ::Record(rb),
        ),
        !left ==> xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(ra),
            Typ::Record(*h->Maybe_4),
        ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let (re, rc) = if left {
        (ra, rb)
    } else {
        (rb, ra)
    };
    let (te, tc) = (Typ::Record(re), Typ::Record(rc));
    let (l, p, f, m, n) = (h->Maybe_0, *h->Maybe_1, *h->Maybe_2, *h->Maybe_3, *h->Maybe_4);
    let tn = Typ::Record(n);
    reveal_with_fuel(rw_below, 2);
    lemma_res_of_stuck(s0, te);
    lemma_full_record(s0, te, re);
    lemma_row_fin(s0, te);
    lemma_full_rw_maybe(s0, re, l, p, f, m, n);
    lemma_rest_fin(s0, re);
    lemma_res_of_stuck(s0, tn);
    lemma_full_record(s0, tn, n);
    lemma_res_of_stuck(s0, tc);
    lemma_full_record(s0, tc, rc);
    lemma_row_fin(s0, tc);
    lemma_rres_stuck(s0, rc, Rw::Empty);
    lemma_rres_of_stuck(s0, Rw::Empty);
    lemma_full_rw_res_eq(s0, Rw::Empty, rc);
    lemma_full_rw_leaf(s0, Rw::Empty);
    assert(full(s0, tc) == Typ::Record(Rw::Empty));
    lemma_res_of_stuck(s0, Typ::Bool);
    lemma_full_leaf(s0, Typ::Bool);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& unifies(sg, p, Typ::Bool)
        &&& unifies(sg, tn, tc)
        &&& unifies(sg, tc, tn)
        &&& prem_one(s0, sg, tn)
        &&& prem_one(s0, sg, tc)
        &&& fd_t(fs, full(s0, p))
        &&& fd_t(fs, full(s0, Typ::Bool))
        &&& fd_t(fs, full(s0, tn))
        &&& fd_t(fs, full(s0, tc))
    } by {
        reveal(mg_pre_xf);
        let (ae, ac, ah) = (apply_rw(sg, re), apply_rw(sg, rc), apply_rw(sg, h));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        assert(kr_all(apply_rw(sg, ra), apply_rw(sg, rb)));
        if !left {
            lemma_kr_all_sym(apply_rw(sg, ra), apply_rw(sg, rb));
        }
        assert(kr_all(ae, ac));
        lemma_apply_rres(sg, s0, re, h);
        lemma_apply_rres(sg, s0, rc, Rw::Empty);
        lemma_kr_all_sym(ae, ah);
        lemma_kr_all_trans(ah, ae, ac);
        lemma_kr_all_trans(ah, ac, Rw::Empty);
        lemma_kr_all_sym(ah, Rw::Empty);
        lemma_kr_all_end(Rw::Empty, ah);
        let (pp, ff, mm, nn) = (apply(sg, p), apply(sg, f), apply(sg, m), apply_rw(sg, n));
        assert(ah == Rw::Maybe(l, Box::new(pp), Box::new(ff), Box::new(mm), Box::new(nn)));
        assert(rcols(ah, l).len() == 0);
        assert(pp == Typ::Bool && rcols(nn, l).len() == 0 && rtail(nn) == Rw::Empty);
        lemma_kall_refl(Typ::Bool);
        lemma_kr_all_abs(l, ff, mm, nn);
        lemma_kr_all_sym(ah, nn);
        lemma_kr_all_trans(nn, ah, Rw::Empty);
        lemma_kr_all_sym(ac, Rw::Empty);
        lemma_kr_all_trans(nn, Rw::Empty, ac);
        lemma_kr_all_sym(nn, ac);
        lemma_kall_rows(nn, ac);
        lemma_kall_rows(ac, nn);
        lemma_prem_one_record(s0, sg, te, re);
        lemma_prem_rw_maybe(s0, sg, re, l, p, f, m, n);
        lemma_prem_one_record(s0, sg, tn, n);
        assert(prem_one(s0, sg, te) && prem_one(s0, sg, tc));
        assert(fd_t(fs, full(s0, te)));
        assert(fd_rw(fs, full_rw(s0, re)));
    }
    assert(typ_below(p, s0.limit()));
    assert(typ_below(Typ::Bool, s0.limit()));
    assert(typ_below(tn, s0.limit()));
    assert(typ_below(tc, s0.limit()));
    assert(xf_rw(Rw::Empty));
    assert(xf_t(full(s0, tc)));
}

/// The presence of an entry: `Unit` for an extension.
pub open spec fn pres_of(h: Rw) -> Typ {
    match h {
        Rw::Maybe(_, p, _, _, _) => *p,
        _ => Typ::Unit,
    }
}

/// The extension with the parts of an entry.
pub open spec fn as_ext(h: Rw) -> Rw {
    match h {
        Rw::Maybe(l, _, t, m, rest) => Rw::Ext(l, t, m, rest),
        _ => h,
    }
}

/// The field of the entry `h`, and the record of the row behind it, read through a finite store,
/// are in the class `xf_t`.
pub open spec fn ent_xf(s: &Store, h: Rw) -> bool {
    &&& xf_t(full(s, *as_ext(h)->Ext_1))
    &&& xf_t(full(s, Typ::Record(*as_ext(h)->Ext_3)))
}

/// Two entries of uncertain presence for which `unify_entries` claims step 2: the field and rest of
/// each are in the class `xf_t`, and one field reads as an open variable, so the fields are
/// unified and not settled absent.
pub open spec fn mm_ok(s: &Store, ha: Rw, hb: Rw) -> bool {
    &&& ha is Maybe
    &&& hb is Maybe
    &&& ent_xf(s, ha)
    &&& ent_xf(s, hb)
    &&& open_t(s, *ha->Maybe_2) || open_t(s, *hb->Maybe_2)
}

/// An entry of uncertain presence related to an extension of its label is present.
pub(in crate::plain) proof fn lemma_kr_maybe_ext(l: Seq<char>, p: Typ, t: Typ, m: Typ, r: Rw, u: Typ, m2: Typ, r2: Rw)
    requires
        kr_all(
            Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r)),
            Rw::Ext(l, Box::new(u), Box::new(m2), Box::new(r2)),
        ),
    ensures
        p == Typ::Unit,
{
    let ra = Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r));
    let rb = Rw::Ext(l, Box::new(u), Box::new(m2), Box::new(r2));
    assert(rperm(kt_eq(0), ra, rb));
    assert(cols_rel(kt_eq(0), rcols(ra, l), rcols(rb, l)));
    let q = rcols(rb, l);
    assert(q == seq![(Typ::Unit, u, m2)].add(rcols(r2, l)));
    assert(q[0] == (Typ::Unit, u, m2));
    let pz = rcols(ra, l);
    assert(pz.len() == q.len());
    assert(pz == seq![(p, t, m)].add(rcols(r, l)));
    assert(pz[0] == (p, t, m));
    assert(erel(kt_eq(0), pz[0], q[0]));
}

/// The parts of the entry `h` that the record of `r` resolves to: its premises and its discipline
/// are on the field, the flag, the presence and the record of the row behind it.
pub(in crate::plain) proof fn lemma_entry_side(s0: &Store, sg: Subst, fs: Set<u32>, r: Rw, h: Rw)
    requires
        fin(s0),
        rres(s0, r) == Some(h),
        h is Ext || h is Maybe,
    ensures
        prem_one(s0, sg, Typ::Record(r)) ==> prem_one(s0, sg, *as_ext(h)->Ext_1) && prem_one(
            s0,
            sg,
            Typ::Record(*as_ext(h)->Ext_3),
        ),
        fd_t(fs, full(s0, Typ::Record(r))) ==> {
            &&& fd_t(fs, full(s0, *as_ext(h)->Ext_1))
            &&& fd_flag(fs, full(s0, *as_ext(h)->Ext_2))
            &&& fd_t(fs, full(s0, Typ::Record(*as_ext(h)->Ext_3)))
            &&& fd_t(fs, full(s0, pres_of(h)))
        },
{
    let t = Typ::Record(r);
    let e = as_ext(h);
    let (l, f, m, n) = (e->Ext_0, *e->Ext_1, *e->Ext_2, *e->Ext_3);
    let tn = Typ::Record(n);
    lemma_res_of_stuck(s0, t);
    lemma_full_record(s0, t, r);
    lemma_row_fin(s0, t);
    lemma_prem_one_record(s0, sg, t, r);
    lemma_rest_fin(s0, r);
    lemma_res_of_stuck(s0, tn);
    lemma_full_record(s0, tn, n);
    lemma_prem_one_record(s0, sg, tn, n);
    lemma_res_of_stuck(s0, Typ::Unit);
    lemma_full_leaf(s0, Typ::Unit);
    if h is Maybe {
        let p = *h->Maybe_1;
        lemma_full_rw_maybe(s0, r, l, p, f, m, n);
        lemma_prem_rw_maybe(s0, sg, r, l, p, f, m, n);
    } else {
        lemma_full_rw_ext(s0, r, l, f, m, n);
        lemma_prem_rw_ext(s0, sg, r, l, f, m, n);
    }
    if fd_t(fs, full(s0, t)) {
        assert(fd_rw(fs, full_rw(s0, r)));
    }
}

/// The parts of a pair of records that resolve to entries of one label, at most one of them of
/// uncertain presence: every `sg` that makes the records the same reads that entry as present, and
/// the presences, the flags, the fields and the records of the rows behind the entries are parts.
pub(in crate::plain) proof fn lemma_entries_parts(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        ha is Ext || ha is Maybe,
        hb is Ext || hb is Maybe,
        !(ha is Maybe && hb is Maybe),
        as_ext(ha)->Ext_0 == as_ext(hb)->Ext_0,
        rw_below(ha, s0.limit()),
        rw_below(hb, s0.limit()),
        ent_xf(s0, ha),
        ent_xf(s0, hb),
    ensures
        pres_part(s0, Typ::Record(ra), Typ::Record(rb), pres_of(ha), pres_of(hb)),
        flag_part(s0, Typ::Record(ra), Typ::Record(rb), *as_ext(ha)->Ext_2, *as_ext(hb)->Ext_2),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), *as_ext(ha)->Ext_1, *as_ext(hb)->Ext_1),
        xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(*as_ext(ha)->Ext_3),
            Typ::Record(*as_ext(hb)->Ext_3),
        ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let (ea, eb) = (as_ext(ha), as_ext(hb));
    let l = ea->Ext_0;
    reveal_with_fuel(rw_below, 2);
    assert(typ_below(pres_of(ha), s0.limit()));
    assert(typ_below(pres_of(hb), s0.limit()));
    assert(rw_below(*ea->Ext_3, s0.limit()));
    assert(rw_below(*eb->Ext_3, s0.limit()));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& unifies(sg, pres_of(ha), pres_of(hb))
        &&& unifies(sg, *ea->Ext_1, *eb->Ext_1)
        &&& unifies(sg, *ea->Ext_2, *eb->Ext_2)
        &&& unifies(sg, Typ::Record(*ea->Ext_3), Typ::Record(*eb->Ext_3))
        &&& prem_one(s0, sg, *ea->Ext_1)
        &&& prem_one(s0, sg, *eb->Ext_1)
        &&& prem_one(s0, sg, Typ::Record(*ea->Ext_3))
        &&& prem_one(s0, sg, Typ::Record(*eb->Ext_3))
        &&& fd_t(fs, full(s0, pres_of(ha)))
        &&& fd_t(fs, full(s0, pres_of(hb)))
        &&& fd_t(fs, full(s0, *ea->Ext_1))
        &&& fd_t(fs, full(s0, *eb->Ext_1))
        &&& fd_flag(fs, full(s0, *ea->Ext_2))
        &&& fd_flag(fs, full(s0, *eb->Ext_2))
        &&& fd_t(fs, full(s0, Typ::Record(*ea->Ext_3)))
        &&& fd_t(fs, full(s0, Typ::Record(*eb->Ext_3)))
    } by {
        reveal(mg_pre_xf);
        lemma_entry_side(s0, sg, fs, ra, ha);
        lemma_entry_side(s0, sg, fs, rb, hb);
        let (aa, ab) = (apply_rw(sg, ra), apply_rw(sg, rb));
        let (ah, bh) = (apply_rw(sg, ha), apply_rw(sg, hb));
        let (ae, be) = (apply_rw(sg, ea), apply_rw(sg, eb));
        lemma_kall_rows(aa, ab);
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_apply_rres(sg, s0, rb, hb);
        lemma_kr_all_sym(aa, ah);
        lemma_kr_all_trans(ah, aa, ab);
        lemma_kr_all_trans(ah, ab, bh);
        if ha is Maybe {
            lemma_kr_maybe_ext(
                l,
                apply(sg, *ha->Maybe_1),
                apply(sg, *ha->Maybe_2),
                apply(sg, *ha->Maybe_3),
                apply_rw(sg, *ha->Maybe_4),
                apply(sg, *hb->Ext_1),
                apply(sg, *hb->Ext_2),
                apply_rw(sg, *hb->Ext_3),
            );
            lemma_kr_all_pre(
                l,
                apply(sg, *ha->Maybe_2),
                apply(sg, *ha->Maybe_3),
                apply_rw(sg, *ha->Maybe_4),
            );
        } else {
            lemma_kr_all_refl(ah);
        }
        assert(kr_all(ah, ae));
        lemma_kr_all_sym(ah, bh);
        if hb is Maybe {
            lemma_kr_maybe_ext(
                l,
                apply(sg, *hb->Maybe_1),
                apply(sg, *hb->Maybe_2),
                apply(sg, *hb->Maybe_3),
                apply_rw(sg, *hb->Maybe_4),
                apply(sg, *ha->Ext_1),
                apply(sg, *ha->Ext_2),
                apply_rw(sg, *ha->Ext_3),
            );
            lemma_kr_all_pre(
                l,
                apply(sg, *hb->Maybe_2),
                apply(sg, *hb->Maybe_3),
                apply_rw(sg, *hb->Maybe_4),
            );
        } else {
            lemma_kr_all_refl(bh);
        }
        assert(kr_all(bh, be));
        lemma_kr_all_sym(ah, ae);
        lemma_kr_all_trans(ae, ah, bh);
        lemma_kr_all_trans(ae, bh, be);
        lemma_kr_all_cons(
            l,
            apply(sg, *ea->Ext_1),
            apply(sg, *ea->Ext_2),
            apply_rw(sg, *ea->Ext_3),
            apply(sg, *eb->Ext_1),
            apply(sg, *eb->Ext_2),
            apply_rw(sg, *eb->Ext_3),
        );
        lemma_kall_rows(apply_rw(sg, *ea->Ext_3), apply_rw(sg, *eb->Ext_3));
        assert(apply(sg, pres_of(ha)) == Typ::Unit);
        assert(apply(sg, pres_of(hb)) == Typ::Unit);
        lemma_kall_refl(Typ::Unit);
        assert(prem_one(s0, sg, ta) && prem_one(s0, sg, tb));
        assert(fd_t(fs, full(s0, ta)) && fd_t(fs, full(s0, tb)));
    }
}

/// Two entries of uncertain presence of one label heading rows that `eq` relates: the presences
/// are the same, the rows behind them are related, and so are the fields and flags unless the
/// presence is `Bool`.
proof fn lemma_rperm_maybes(
    eq: spec_fn(Typ, Typ) -> bool,
    l: Seq<char>,
    p: Typ,
    t: Typ,
    m: Typ,
    r: Rw,
    q: Typ,
    u: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        rperm(
            eq,
            Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r)),
            Rw::Maybe(l, Box::new(q), Box::new(u), Box::new(m2), Box::new(r2)),
        ),
    ensures
        p == q,
        p != Typ::Bool ==> eq(t, u) && eq(m, m2),
        rperm(eq, r, r2),
{
    let ra = Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r));
    let rb = Rw::Maybe(l, Box::new(q), Box::new(u), Box::new(m2), Box::new(r2));
    let (x, y) = (rcols(ra, l), rcols(rb, l));
    assert(cols_rel(eq, x, y));
    let da = p == Typ::Bool && rcols(r, l).len() == 0 && rtail(r) == Rw::Empty;
    let db = q == Typ::Bool && rcols(r2, l).len() == 0 && rtail(r2) == Rw::Empty;
    if !da {
        assert(x == seq![(p, t, m)].add(rcols(r, l)));
        assert(x[0] == (p, t, m));
    }
    if !db {
        assert(y == seq![(q, u, m2)].add(rcols(r2, l)));
        assert(y[0] == (q, u, m2));
    }
    assert(da == db);
    if !da {
        assert(erel(eq, x[0], y[0]));
    }
    assert(rtail(ra) == rtail(r) && rtail(rb) == rtail(r2));
    assert forall|l2: Seq<char>| #[trigger] cols_rel(eq, rcols(r, l2), rcols(r2, l2)) by {
        assert(cols_rel(eq, rcols(ra, l2), rcols(rb, l2)));
        if l2 == l && !da {
            let (xr, yr) = (rcols(r, l), rcols(r2, l));
            assert(xr =~= x.drop_first());
            assert(yr =~= y.drop_first());
            assert forall|i: int| #![trigger xr[i], yr[i]] 0 <= i < xr.len() implies erel(
                eq,
                xr[i],
                yr[i],
            ) by {
                assert(xr[i] == x[i + 1] && yr[i] == y[i + 1]);
            }
        }
    }
}

/// `lemma_rperm_maybes` at every depth.
pub(in crate::plain) proof fn lemma_kr_maybes(
    l: Seq<char>,
    p: Typ,
    t: Typ,
    m: Typ,
    r: Rw,
    q: Typ,
    u: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        kr_all(
            Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r)),
            Rw::Maybe(l, Box::new(q), Box::new(u), Box::new(m2), Box::new(r2)),
        ),
    ensures
        p == q,
        p != Typ::Bool ==> kall(t, u) && kall(m, m2),
        kr_all(r, r2),
{
    let ra = Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(m), Box::new(r));
    let rb = Rw::Maybe(l, Box::new(q), Box::new(u), Box::new(m2), Box::new(r2));
    assert(rperm(kt_eq(0), ra, rb));
    lemma_rperm_maybes(kt_eq(0), l, p, t, m, r, q, u, m2, r2);
    assert forall|n: nat| #[trigger] rperm(kt_eq(n), r, r2) by {
        assert(rperm(kt_eq(n), ra, rb));
        lemma_rperm_maybes(kt_eq(n), l, p, t, m, r, q, u, m2, r2);
    }
    if p != Typ::Bool {
        assert forall|n: nat| #[trigger] kt(n, t, u) by {
            assert(rperm(kt_eq(n), ra, rb));
            lemma_rperm_maybes(kt_eq(n), l, p, t, m, r, q, u, m2, r2);
        }
        assert forall|n: nat| #[trigger] kt(n, m, m2) by {
            assert(rperm(kt_eq(n), ra, rb));
            lemma_rperm_maybes(kt_eq(n), l, p, t, m, r, q, u, m2, r2);
        }
    }
}

/// Two records that agree and start with entries of one label, one of which reads absent: the
/// fields are the same, and so are the flags (`AgDead`).
pub(in crate::plain) proof fn lemma_ag_dead_head(
    n: nat,
    l: Seq<char>,
    p1: Typ,
    t1: Typ,
    m1: Typ,
    r1: Rw,
    p2: Typ,
    t2: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        ag_n(
            n,
            Typ::Record(Rw::Maybe(l, Box::new(p1), Box::new(t1), Box::new(m1), Box::new(r1))),
            Typ::Record(Rw::Maybe(l, Box::new(p2), Box::new(t2), Box::new(m2), Box::new(r2))),
        ),
        p1 == Typ::Bool || p2 == Typ::Bool,
    ensures
        kall(t1, t2),
        kall(m1, m2),
{
    let ra = Rw::Maybe(l, Box::new(p1), Box::new(t1), Box::new(m1), Box::new(r1));
    let rb = Rw::Maybe(l, Box::new(p2), Box::new(t2), Box::new(m2), Box::new(r2));
    reveal_with_fuel(ag_n, 2);
    assert(n > 0);
    let k = (n - 1) as nat;
    lemma_ag_record(k, ra, rb);
    assert(k + 1 == n);
    lemma_ag_rows_at(k, ra, rb, l);
    let (xs, ys) = (rents(ra, l), rents(rb, l));
    assert(xs == seq![(p1 == Typ::Bool, t1, m1)].add(rents(r1, l)));
    assert(ys == seq![(p2 == Typ::Bool, t2, m2)].add(rents(r2, l)));
    assert(xs[0] == (p1 == Typ::Bool, t1, m1));
    assert(ys[0] == (p2 == Typ::Bool, t2, m2));
    assert(ag_l(k, xs, ys));
}

/// A presence whose image under `sg`, read through the store, is `Unit` or `Bool` reads as a
/// leaf, meets the premises, and has that image itself.
pub(in crate::plain) proof fn lemma_pres_leaf(s0: &Store, sg: Subst, p: Typ)
    requires
        fin(s0),
        respects(sg, s0),
        apply(sg, full(s0, p)) == Typ::Unit || apply(sg, full(s0, p)) == Typ::Bool,
    ensures
        leaf_t(full(s0, p)),
        prem_one(s0, sg, p),
        apply(sg, p) == apply(sg, full(s0, p)),
{
    let fp = full(s0, p);
    assert(leaf_t(fp));
    assert(ps_a(sg, fp) && ld_t(s0, sg, fp) && af_t(sg, fp) && flags_leaf(fp));
    lemma_apply_full(sg, s0, p);
    lemma_kall_sym(apply(sg, p), apply(sg, fp));
    lemma_kall_pres(apply(sg, fp), apply(sg, p));
}

} // verus!
