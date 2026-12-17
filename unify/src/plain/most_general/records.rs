//! The record arm: the parts of a pair of records, the bind of a row variable to a row, and the
//! arm at its end.

use super::*;
use vstd::prelude::*;

verus! {

/// A record in the class `xf_t`, read through a finite store, has a row that resolves to an entry
/// of certain presence, the empty row or a row variable, and that head is in the class too.
pub(in crate::plain) proof fn lemma_xf_rows_head(s: &Store, r: Rw, h: Rw)
    requires
        fin(s),
        xf_t(full(s, Typ::Record(r))),
        rres(s, r) == Some(h),
    ensures
        !(h is Maybe),
        xf_t(full(s, Typ::Record(h))),
{
    let t = Typ::Record(r);
    lemma_res_of_stuck(s, t);
    lemma_full_record(s, t, r);
    lemma_row_fin(s, t);
    let u0 = choose|u: Rw| is_full_rw(s, r, u);
    let n = choose|n: nat| reads_rw(s, r, u0, n);
    lemma_full_rw_is(s, r, u0, n);
    assert(reads_rw(s, r, u0, n));
    assert(xf_rw(u0));
    if h is Maybe {
        assert(u0 is Maybe);
    }
    lemma_rres_stuck(s, r, h);
    lemma_rres_of_stuck(s, h);
    let th = Typ::Record(h);
    lemma_res_of_stuck(s, th);
    lemma_full_record(s, th, h);
    lemma_full_rw_res_eq(s, h, r);
}

/// What `rfind_k` finds in a record's row in the class `xf_t`, read through a finite store, is in
/// the class too, and the premises and the discipline on the record are those on the entry and on
/// the record of the row without it.
proof fn lemma_rfind_xf(
    s: &Store,
    sg: Subst,
    fs: Set<u32>,
    r: Rw,
    l: Seq<char>,
    k: nat,
    f: Typ,
    m: Typ,
    n: Rw,
)
    requires
        fin(s),
        xf_t(full(s, Typ::Record(r))),
        rfind_k(s, r, l, k) == Some((f, m, n)),
    ensures
        xf_t(full(s, f)),
        xf_t(full(s, Typ::Record(n))),
        prem_one(s, sg, Typ::Record(r)) ==> prem_one(s, sg, f) && prem_one(s, sg, Typ::Record(n)),
        fd_t(fs, full(s, Typ::Record(r))) ==> fd_t(fs, full(s, f)) && fd_flag(fs, full(s, m))
            && fd_t(fs, full(s, Typ::Record(n))),
    decreases k,
{
    let t = Typ::Record(r);
    lemma_res_of_stuck(s, t);
    lemma_full_record(s, t, r);
    lemma_row_fin(s, t);
    let tn = Typ::Record(n);
    lemma_res_of_stuck(s, tn);
    lemma_full_record(s, tn, n);
    lemma_row_fin(s, tn);
    lemma_prem_one_record(s, sg, t, r);
    lemma_prem_one_record(s, sg, tn, n);
    if let Some(Rw::Ext(l2, t1, m1, rest)) = rres(s, r) {
        lemma_full_rw_ext(s, r, l2, *t1, *m1, *rest);
        lemma_rest_fin(s, r);
        lemma_prem_rw_ext(s, sg, r, l2, *t1, *m1, *rest);
        let tr = Typ::Record(*rest);
        lemma_res_of_stuck(s, tr);
        lemma_full_record(s, tr, *rest);
        lemma_prem_one_record(s, sg, tr, *rest);
        let fr = Rw::Ext(
            l2,
            Box::new(full(s, *t1)),
            Box::new(full(s, *m1)),
            Box::new(full_rw(s, *rest)),
        );
        assert(full_rw(s, r) == fr);
        assert(full(s, t) == Typ::Record(fr));
        assert(full(s, tr) == Typ::Record(full_rw(s, *rest)));
        assert(xf_rw(fr));
        assert(xf_t(full(s, tr)));
        if fd_t(fs, full(s, t)) {
            assert(fd_rw(fs, fr));
            assert(fd_t(fs, full(s, tr)));
        }
        if l2 == l {
            assert(f == *t1 && m == *m1 && n == *rest);
        } else {
            let n1 = rfind_k(s, *rest, l, (k - 1) as nat)->Some_0.2;
            assert(n == Rw::Ext(l2, t1, m1, Box::new(n1)));
            lemma_rfind_xf(s, sg, fs, *rest, l, (k - 1) as nat, f, m, n1);
            lemma_rres_of_stuck(s, n);
            lemma_full_rw_ext(s, n, l2, *t1, *m1, n1);
            lemma_prem_rw_ext(s, sg, n, l2, *t1, *m1, n1);
            let tn1 = Typ::Record(n1);
            lemma_res_of_stuck(s, tn1);
            lemma_full_record(s, tn1, n1);
            lemma_prem_one_record(s, sg, tn1, n1);
            let fnr = Rw::Ext(
                l2,
                Box::new(full(s, *t1)),
                Box::new(full(s, *m1)),
                Box::new(full_rw(s, n1)),
            );
            assert(full_rw(s, n) == fnr);
            assert(full(s, tn) == Typ::Record(fnr));
            assert(full(s, tn1) == Typ::Record(full_rw(s, n1)));
            assert(xf_rw(full_rw(s, n1)));
            assert(xf_rw(fnr));
            if fd_t(fs, full(s, t)) {
                assert(fd_t(fs, full(s, tn1)));
                assert(fd_rw(fs, full_rw(s, n1)));
                assert(fd_rw(fs, fnr));
            }
        }
    } else {
        assert(false);
    }
}

/// The parts of a pair of records in the class `xf_t`: the first resolves to an entry labeled `l`,
/// and `rfind_k` finds an entry of `l` in what the second resolves to. The fields, the flags, and
/// the records of the rows without the entries are parts of the pair.
pub(in crate::plain) proof fn lemma_xf_rows_parts(
    s0: &Store,
    ra: Rw,
    rb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    hb: Rw,
    k: nat,
    fb: Typ,
    mb: Typ,
    nb: Rw,
)
    requires
        xf_in(s0, Typ::Record(ra), Typ::Record(rb)),
        rres(s0, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s0, rb) == Some(hb),
        rfind_k(s0, hb, l, k) == Some((fb, mb, nb)),
        typ_below(fa, s0.limit()),
        typ_below(ma, s0.limit()),
        rw_below(na, s0.limit()),
        typ_below(fb, s0.limit()),
        typ_below(mb, s0.limit()),
        rw_below(nb, s0.limit()),
    ensures
        flag_part(s0, Typ::Record(ra), Typ::Record(rb), ma, mb),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), fa, fb),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), Typ::Record(na), Typ::Record(nb)),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    reveal_with_fuel(rfind_k, 2);
    assert(rfind_k(s0, ra, l, 1) == Some((fa, ma, na)));
    let sg0 = Sub {
        ty: |v: u32| Typ::Var(v),
        row: |v: u32| Rw::Var(v),
        tsort: |v: u32| Sort::Any,
        rsort: |v: u32| Sort::Any,
    };
    lemma_rfind_xf(s0, sg0, Set::empty(), ra, l, 1, fa, ma, na);
    lemma_rres_stuck(s0, rb, hb);
    lemma_rres_of_stuck(s0, hb);
    lemma_rfind_of_res_eq(s0, rb, hb, l, k);
    lemma_rfind_xf(s0, sg0, Set::empty(), rb, l, k, fb, mb, nb);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& unifies(sg, fa, fb)
        &&& unifies(sg, ma, mb)
        &&& unifies(sg, Typ::Record(na), Typ::Record(nb))
        &&& prem_one(s0, sg, fa)
        &&& prem_one(s0, sg, fb)
        &&& prem_one(s0, sg, Typ::Record(na))
        &&& prem_one(s0, sg, Typ::Record(nb))
        &&& fd_t(fs, full(s0, fa))
        &&& fd_t(fs, full(s0, fb))
        &&& fd_flag(fs, full(s0, ma))
        &&& fd_flag(fs, full(s0, mb))
        &&& fd_t(fs, full(s0, Typ::Record(na)))
        &&& fd_t(fs, full(s0, Typ::Record(nb)))
    } by {
        reveal(mg_pre_xf);
        lemma_rfind_xf(s0, sg, fs, ra, l, 1, fa, ma, na);
        lemma_rfind_xf(s0, sg, fs, rb, l, k, fb, mb, nb);
        assert(apply(sg, ta) == Typ::Record(apply_rw(sg, ra)));
        assert(apply(sg, tb) == Typ::Record(apply_rw(sg, rb)));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        assert(unifies_rw(sg, ra, rb));
        lemma_unify_rows_swap(sg, s0, ra, rb, hb, l, fa, ma, na, fb, mb, nb, k);
        assert(apply(sg, Typ::Record(na)) == Typ::Record(apply_rw(sg, na)));
        assert(apply(sg, Typ::Record(nb)) == Typ::Record(apply_rw(sg, nb)));
        lemma_kall_rows(apply_rw(sg, na), apply_rw(sg, nb));
        assert(prem_one(s0, sg, ta) && prem_one(s0, sg, tb));
        assert(prem_one(s0, sg, Typ::Record(na)));
        assert(prem_one(s0, sg, Typ::Record(nb)));
        assert(fd_t(fs, full(s0, ta)) && fd_t(fs, full(s0, tb)));
        assert(fd_t(fs, full(s0, Typ::Record(na))));
        assert(fd_t(fs, full(s0, Typ::Record(nb))));
    }
}

/// An entry at the head of a row is the one `rfind_k` finds there for its label.
pub(in crate::plain) proof fn lemma_rfind_one(s: &Store, h: Rw)
    requires
        h is Ext,
    ensures
        exists|k: nat| rfind_k(s, h, h->Ext_0, k) == Some((*h->Ext_1, *h->Ext_2, *h->Ext_3)),
{
    lemma_rres_of_stuck(s, h);
    reveal_with_fuel(rfind_k, 2);
    assert(rfind_k(s, h, h->Ext_0, 1) == Some((*h->Ext_1, *h->Ext_2, *h->Ext_3)));
}

/// The record arm, after the flags: the parts of the pair, and `mg_mid` and `xf_keeps` from `s0`
/// to `s1`, with the fields in the class in `s1`.
pub(in crate::plain) proof fn lemma_xf_rows_flag(
    s0: &Store,
    s1: &Store,
    ra: Rw,
    rb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    hb: Rw,
    fb: Typ,
    mb: Typ,
    nb: Rw,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s1),
        extends(s0, s1),
        s0.limit() <= s1.limit(),
        xf_in(s0, Typ::Record(ra), Typ::Record(rb)),
        rres(s0, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s0, rb) == Some(hb),
        exists|k: nat| rfind_k(s0, hb, l, k) == Some((fb, mb, nb)),
        typ_below(fa, s0.limit()),
        typ_below(ma, s0.limit()),
        rw_below(na, s0.limit()),
        typ_below(fb, s0.limit()),
        typ_below(mb, s0.limit()),
        rw_below(nb, s0.limit()),
        flag_out(s0, s1, ma, mb),
    ensures
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), fa, fb),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), Typ::Record(na), Typ::Record(nb)),
        mg_mid(s0, s1, Typ::Record(ra), Typ::Record(rb)),
        xf_keeps(s0, s1),
        xf_in(s1, fa, fb),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let k = choose|k: nat| rfind_k(s0, hb, l, k) == Some((fb, mb, nb));
    lemma_xf_rows_parts(s0, ra, rb, l, fa, ma, na, hb, k, fb, mb, nb);
    lemma_mg_mid_start(s0, ta, tb);
    lemma_extends_refl(s0);
    lemma_mg_flag_step(s0, s0, s1, ta, tb, ma, mb);
    lemma_mg_part_sub(s0, s1, ta, tb, fa, fb);
}

/// The record arm, after the fields: `mg_mid` and `xf_keeps` from `s0` to `s2`, with the records
/// of the rests in the class in `s2`.
pub(in crate::plain) proof fn lemma_xf_rows_field(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    ta: Typ,
    tb: Typ,
    fa: Typ,
    fb: Typ,
    na: Typ,
    nb: Typ,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        xf_part(s0, ta, tb, fa, fb),
        xf_part(s0, ta, tb, na, nb),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, ta, tb),
        mg_out(s1, s2, fa, fb),
    ensures
        mg_mid(s0, s2, ta, tb),
        xf_keeps(s0, s2),
        xf_in(s2, na, nb),
{
    lemma_mg_part_step(s0, s1, s2, ta, tb, fa, fb);
    lemma_extends_trans(s0, s1, s2);
    lemma_mg_part_sub(s0, s2, ta, tb, na, nb);
}

/// A bind of the row variable `w` to `rr`: `w` now reads as `rr` read before, and so does `rr`, since
/// the occurs check keeps `w` out of that reading.
proof fn lemma_full_rw_bind(s0: &Store, s: &Store, w: u32, rr: Rw)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Row(w), Typ::Unit, rr),
    ensures
        full_rw(s, Rw::Var(w)) == full_rw(s0, rr),
        full_rw(s, rr) == full_rw(s0, rr),
{
    let ur = full_rw(s0, rr);
    lemma_res_of_stuck(s0, Typ::Record(rr));
    lemma_row_fin(s0, Typ::Record(rr));
    let n = choose|n: nat| reads_rw(s0, rr, ur, n);
    assert(leaf_free_rw(ur, Tgt::Row(w)));
    lemma_reads_rw_bind(s0, s, Tgt::Row(w), rr, ur, n);
    lemma_full_rw_is(s, rr, ur, n);
    lemma_rres_step(s, w, rr);
    assert(reads_rw(s, Rw::Var(w), ur, n));
    lemma_full_rw_is(s, Rw::Var(w), ur, n);
}

/// A row that lacks `l` through the bindings, read in the class `xf_t`, lacks it as `rl_d` reads
/// its reading.
pub(in crate::plain) proof fn lemma_rl_full(s: &Store, r: Rw, l: Seq<char>, n: nat)
    requires
        fin(s),
        rl_rd(s, r, l, n),
        xf_rw(full_rw(s, r)),
    ensures
        rl_d(s, full_rw(s, r), l),
    decreases n, r,
{
    lemma_res_of_stuck(s, Typ::Record(r));
    lemma_row_fin(s, Typ::Record(r));
    match r {
        Rw::Var(w) => {
            match rbound(s, w) {
                Some(b) => {
                    lemma_rres_step(s, w, b);
                    lemma_res_of_stuck(s, Typ::Record(b));
                    lemma_row_fin(s, Typ::Record(b));
                    lemma_full_rw_res_eq(s, r, b);
                    lemma_rl_full(s, b, l, (n - 1) as nat);
                },
                None => lemma_full_rw_leaf(s, r),
            }
        },
        Rw::Ext(l2, t, m, rest) => {
            lemma_rres_of_stuck(s, r);
            lemma_full_rw_ext(s, r, l2, *t, *m, *rest);
            lemma_rl_full(s, *rest, l, n);
        },
        Rw::Maybe(l2, p, t, m, rest) => {
            lemma_rres_of_stuck(s, r);
            lemma_full_rw_maybe(s, r, l2, *p, *t, *m, *rest);
        },
        Rw::Empty => lemma_full_rw_leaf(s, r),
    }
}

/// Step 2 in `unify_row_var`'s bind of `x` to the row `h` the other side resolves to, for inputs in
/// the class `xf_t`: the re-choice is empty and `sg` is its own witness.
pub(in crate::plain) proof fn lemma_mg_bind_row_arm(
    s0: &Store,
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
        var_first ==> rx == ra && ro == rb,
        !var_first ==> rx == rb && ro == ra,
        rres(s0, rx) == Some(Rw::Var(x)),
        rres(s0, ro) == Some(h),
        bnd_ok(s0, s, Tgt::Row(x), Typ::Unit, h),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        xf_in(s0, Typ::Record(ra), Typ::Record(rb)),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies_rw(sg, ra, rb) ==> respects(sg, s),
        forall|l: Seq<char>|
            #![trigger s0.lacks_at(x, u32::MAX, l)]
            s0.lacks_at(x, u32::MAX, l) ==> rl_ex(s, h, l),
    ensures
        mg_out(s0, s, Typ::Record(ra), Typ::Record(rb)),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let to = Typ::Record(ro);
    lemma_rres_stuck(s0, ro, h);
    lemma_rres_of_stuck(s0, h);
    lemma_res_of_stuck(s0, to);
    lemma_row_fin(s0, to);
    lemma_res_of_stuck(s0, Typ::Record(h));
    lemma_row_fin(s0, Typ::Record(h));
    lemma_full_rw_res_eq(s0, ro, h);
    lemma_full_record(s0, to, ro);
    let uh = full_rw(s0, h);
    assert(xf_t(full(s0, to)));
    assert(xf_rw(uh));
    lemma_full_rw_bind(s0, s, x, h);
    assert forall|l: Seq<char>|
        #![trigger s0.lacks_at(x, u32::MAX, l)]
        s0.lacks_at(x, u32::MAX, l) implies rl_d(s, uh, l) by {
        let n = choose|n: nat| rl_rd(s, h, l, n);
        lemma_rl_full(s, h, l, n);
    }
    assert(xf_keeps(s0, s)) by {
        assert forall|v: u32|
            #![trigger full(s, Typ::Var(v))]
            v < s0.limit() && bound(s0, v) is None implies xf_t(full(s, Typ::Var(v))) by {
            assert(leaf_free(Typ::Var(v), Tgt::Row(x)));
            assert(bound(s, v) == bound(s0, v));
            lemma_full_leaf(s, Typ::Var(v));
        }
        assert forall|w: u32|
            #![trigger full_rw(s, Rw::Var(w))]
            w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s, Rw::Var(w))) by {
            if w != x {
                assert(leaf_free_rw(Rw::Var(w), Tgt::Row(x)));
                assert(rbound(s, w) == rbound(s0, w));
                lemma_full_rw_leaf(s, Rw::Var(w));
            }
        }
    }
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies mg_step(s0, s, fs, sg, ta, tb) by {
        reveal(mg_pre_xf);
        assert(apply(sg, ta) == Typ::Record(apply_rw(sg, ra)));
        assert(apply(sg, tb) == Typ::Record(apply_rw(sg, rb)));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        lemma_unify_rvar(sg, s0, ra, rb, rx, ro, x, h, var_first);
        assert(respects(sg, s));
        lemma_prem_one_record(s0, sg, to, ro);
        assert(prem_one(s0, sg, to));
        assert(prem_rw(s0, sg, h));
        assert(fd_t(fs, full(s0, to)));
        assert(fd_rw(fs, uh));
        lemma_carries_bind_row(s0, s, fs, sg, s0.limit(), x, h);
        lemma_agree_refl(sg, s0.limit());
        lemma_mg_step_empty(s0, s, fs, fs, sg, sg, ta, tb);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, ta, tb)]
        mg_pre(s0, fs, sg, ta, tb) implies mg_step(s0, s, fs, sg, ta, tb) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, ta, tb));
    }
}

/// The record arm at its end: step 2 for the pair.
pub(in crate::plain) proof fn lemma_xf_rows_rest(
    s0: &Store,
    s2: &Store,
    s: &Store,
    ta: Typ,
    tb: Typ,
    na: Typ,
    nb: Typ,
)
    requires
        s0.wf(),
        s2.wf(),
        fin(s2),
        fin(s),
        extends(s0, s2),
        extends(s2, s),
        s0.limit() <= s2.limit(),
        xf_in(s0, ta, tb),
        xf_part(s0, ta, tb, na, nb),
        xf_keeps(s0, s2),
        mg_mid(s0, s2, ta, tb),
        mg_out(s2, s, na, nb),
    ensures
        mg_out(s0, s, ta, tb),
{
    lemma_mg_part_step(s0, s2, s, ta, tb, na, nb);
    lemma_mg_mid_done(s0, s, ta, tb);
}

} // verus!
