//! Scalar and float constraints: refusing a literal where a record is needed, and floating a
//! field's constraint onto the variables of a record.

use super::*;
use vstd::prelude::*;

verus! {

/// A constructor that is not a number satisfies no `Literal`, up to `req`.
pub(super) proof fn lemma_literal_refutes(sg: Subst, tx: Typ, v: Typ, bv: Seq<u32>)
    requires
        kall(tx, v),
        sat_b(sg, Sort::Literal, tx, bv),
        !(v is Var || v is Int || v is Float),
    ensures
        false,
{
    if tx != v && !(tx is Func && v is Func) && !(tx is Record && v is Record) && !(tx is Variant
        && v is Variant) {
        lemma_kall_clash(tx, v);
    }
}

pub(super) proof fn lemma_literal_unify_false(
    sg: Subst,
    s0: &Store,
    ta: Typ,
    tb: Typ,
    tx: Typ,
    tt: Typ,
    x: u32,
    t: Typ,
    var_first: bool,
)
    requires
        respects(sg, s0),
        unifies(sg, ta, tb),
        var_first ==> tx == ta && tt == tb,
        !var_first ==> tx == tb && tt == ta,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt) == Some(t),
        s0.sort_at(x, u32::MAX) == Sort::Literal,
        !(t is Var || t is Int || t is Float),
    ensures
        false,
{
    lemma_unify_var(sg, s0, ta, tb, tx, tt, x, t, var_first);
    let tx0 = choose|u: Typ|
        kall((sg.ty)(x), u) && sat_b(sg, Sort::Literal, u, Seq::empty());
    lemma_kall_sym((sg.ty)(x), tx0);
    lemma_kall_trans(tx0, (sg.ty)(x), apply(sg, t));
    lemma_literal_refutes(sg, tx0, apply(sg, t), Seq::empty());
}

/// A variable with a scalar kind (`Literal` or `Ordered`) meets a type that is not a number: the
/// old code raises the failure and leaves the variable unbound with its kinds. With sort
/// `Literal` no substitution that respects the store makes the two the same.
#[verifier::rlimit(100)]
#[allow(unused_variables, clippy::too_many_arguments)]
pub(super) fn refuse_scalar<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    x: TypeVar,
    t: &Ty,
    k: Kinds,
    x_first: bool,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        old(s).sort_at(x, u32::MAX) == k.sort(),
        k.sort() == Sort::Literal || k.sort() == Sort::Any,
        !(typ_of(*t) is Var || typ_of(*t) is Int || typ_of(*t) is Float),
        res(&*old(s), typ_of(*a)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*b)) == Some(
            typ_of(*t),
        ) || res(&*old(s), typ_of(*b)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*a)) == Some(
            typ_of(*t),
        ),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        !r.clean,
        excused(r),
        r.plain && *final(s) == *old(s),
        r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    proof {
        lemma_agree_self();
        lemma_good_refl(&s0);
    }
    out.not_number(s, t, x_first);
    let literal = k.has_literal_sort();
    proof {
        let ta = typ_of(*a);
        let tb = typ_of(*b);
        let var_first = res(&s0, ta) == Some(Typ::Var(x));
        let tx = if var_first { ta } else { tb };
        let tt = if var_first { tb } else { ta };
        assert forall|sg: Subst| respects(sg, &s0) && literal implies !unifies(sg, ta, tb) by {
            if unifies(sg, ta, tb) {
                lemma_literal_unify_false(sg, &s0, ta, tb, tx, tt, x, typ_of(*t), var_first);
            }
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies exists|sg2: Subst|
            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
            assert(respects(sg, &*s));
        }
    }
    Run { clean: false, plain: true, refuted: literal, unclaimed: false, gap: Ghost(Gap::None) }
}

/// Under `sg`, the row is, up to `req`, a row whose entries satisfy `Quot`.
pub open spec fn quot_row(sg: Subst, r: Rw) -> bool {
    exists|rb: Rw| #[trigger] kr_all(apply_rw(sg, r), rb) && rsat_b(sg, Sort::Quot, rb, Seq::empty())
}

/// Under `sg`, the field is, up to `req`, a type that satisfies `Quot`.
pub open spec fn quot_field(sg: Subst, f: Typ) -> bool {
    exists|u: Typ| #[trigger] kall(apply(sg, f), u) && sat_b(sg, Sort::Quot, u, Seq::empty())
}

/// What `float_field` and `float_fields` leave for the variable `x` they do not bind.
pub open spec fn floated(s0: &Store, s: &Store, x: u32) -> bool {
    &&& s.wf()
    &&& s.now()
    &&& s.limit() >= s0.limit()
    &&& good(s0, s)
    &&& bound(s, x) == bound(s0, x)
    &&& s.sort_at(x, u32::MAX) == s0.sort_at(x, u32::MAX)
    &&& lacks_kept(s0) ==> lacks_kept(s)
    &&& fin(s0) ==> fin(s) && xf_keeps(s0, s)
}

pub(super) proof fn lemma_floated_refl(s: &Store, x: u32)
    requires
        s.wf(),
        s.now(),
    ensures
        floated(s, s, x),
{
    lemma_good_refl(s);
    lemma_xf_keeps_refl(s);
}

pub(super) proof fn lemma_floated_trans(s0: &Store, s1: &Store, s2: &Store, x: u32)
    requires
        floated(s0, s1, x),
        floated(s1, s2, x),
    ensures
        floated(s0, s2, x),
{
    lemma_good_trans(s0, s1, s2);
    if fin(s0) {
        lemma_xf_keeps_trans(s0, s1, s2);
    }
}

/// A `sg` that respects `s0` and unifies `x`, of sort `Quot`, with a record gives the record's row
/// an image whose entries satisfy `Quot`.
pub(super) proof fn lemma_quot_row(sg: Subst, s0: &Store, ta: Typ, tb: Typ, x: u32, rw: Rw)
    requires
        respects(sg, s0),
        unifies(sg, ta, tb),
        s0.sort_at(x, u32::MAX) == Sort::Quot,
        res(s0, ta) == Some(Typ::Var(x)) && res(s0, tb) == Some(Typ::Record(rw)) || res(s0, tb)
            == Some(Typ::Var(x)) && res(s0, ta) == Some(Typ::Record(rw)),
    ensures
        quot_row(sg, rw),
{
    let var_first = res(s0, ta) == Some(Typ::Var(x));
    let (tx, tt) = if var_first {
        (ta, tb)
    } else {
        (tb, ta)
    };
    lemma_unify_var(sg, s0, ta, tb, tx, tt, x, Typ::Record(rw), var_first);
    let tq = choose|t: Typ|
        kall((sg.ty)(x), t) && sat_b(sg, s0.sort_at(x, u32::MAX), t, Seq::empty());
    let tr = Typ::Record(apply_rw(sg, rw));
    lemma_kall_sym((sg.ty)(x), tr);
    lemma_kall_trans(tr, (sg.ty)(x), tq);
    if !(tq is Record) {
        lemma_kall_clash(tr, tq);
    }
    if let Typ::Record(rb) = tq {
        lemma_kall_rows(apply_rw(sg, rw), rb);
        assert(kr_all(apply_rw(sg, rw), rb) && rsat_b(sg, Sort::Quot, rb, Seq::empty()));
    }
}

/// Binds the field `f` to `Float` when it reads as a `Literal` variable, which meets the `Quot`
/// that `k` asks of it at `Float`, as `bind_join` binds two variables.
#[verifier::rlimit(400)]
#[verifier::spinoff_prover]
pub(super) fn float_field<O: Outside>(s: &mut Store, out: &mut O, k: Kinds, x: TypeVar, f: &Ty)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*f), old(s).limit()),
        k.sort() == Sort::Quot,
    ensures
        floated(&*old(s), &*final(s), x),
        forall|sf: Store, n: nat|
            #![trigger hyp(&sf, old(out).assumed(), n)]
            extends(&*final(s), &sf) && hyp(&sf, old(out).assumed(), n) ==> hyp(
                &sf,
                final(out).assumed(),
                n,
            ),
        forall|sg: Subst|
            #![trigger respects(sg, &*final(s))]
            respects(sg, &*old(s)) && quot_field(sg, typ_of(*f)) ==> respects(sg, &*final(s)),
        forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(&*old(s), &*final(s), fs, fs, sg, sg, old(s).limit())]
            fin(&*old(s)) && respects(sg, &*old(s)) && quot_field(sg, typ_of(*f)) ==> carries(
                &*old(s),
                &*final(s),
                fs,
                fs,
                sg,
                sg,
                old(s).limit(),
            ),
        frag_store(&*old(s)) ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    proof {
        lemma_floated_refl(&s0, x);
        assert forall|fs: Set<u32>, sg: Subst| #![trigger carries(&s0, &s0, fs, fs, sg, sg, s0.limit())]
            fin(&s0) implies carries(&s0, &s0, fs, fs, sg, sg, s0.limit()) by {
            lemma_carries_refl(&s0, fs, sg, s0.limit());
        }
    }
    let h = head(s, f);
    let hr: &Ty = match &h {
        Head::Shared(rc) => rc,
        Head::Itself => f,
        Head::Lost => {
            return;
        },
    };
    proof {
        assert(res(&s0, typ_of(*f)) == Some(typ_of(*hr)));
        assert(typ_below(typ_of(*hr), s0.limit()));
    }
    match hr {
        Ty::Var(w) if *w != x && !s.is_receiver(w) && k.meet_at_float(s.kinds_of(w)) => {
            let w = *w;
            proof {
                assert(typ_of(*hr) == Typ::Var(w));
                lemma_res_stuck(&s0, typ_of(*f), Typ::Var(w));
                lemma_res_of_stuck(&s0, Typ::Var(w));
                lemma_res_of_stuck(&s0, Typ::Float);
                lemma_occ_free_const(&s0, Tgt::Ty(w), Typ::Float);
                assert(s0.sort_at(w, u32::MAX) == Sort::Literal);
                assert(float_ok(&s0, w));
            }
            let vw = Ty::Var(w);
            let _r = bind_var(s, out, &vw, &Ty::Float, w, &Ty::Float);
            proof {
                let s1 = *s;
                let ea1 = out.assumed();
                assert(bound(&s1, x) == bound(&s0, x));
                assert(s1.sort_at(x, u32::MAX) == s0.sort_at(x, u32::MAX));
                if fin(&s0) {
                    lemma_full_leaf(&s0, Typ::Float);
                    lemma_xf_keeps_bind(&s0, &s1, w, Typ::Float);
                }
                assert(floated(&s0, &s1, x));
                assert forall|sf: Store, n: nat|
                    #![trigger hyp(&sf, ea, n)]
                    extends(&s1, &sf) && hyp(&sf, ea, n) implies hyp(&sf, ea1, n) by {}
                assert forall|sg: Subst|
                    #![trigger respects(sg, &s1)]
                    respects(sg, &s0) && quot_field(sg, typ_of(*f)) implies respects(sg, &s1) by {
                    lemma_float_of_quot(sg, &s0, typ_of(*f), w);
                    assert(unifies(sg, typ_of(vw), Typ::Float));
                }
                assert forall|fs: Set<u32>, sg: Subst|
                    #![trigger carries(&s0, &s1, fs, fs, sg, sg, s0.limit())]
                    fin(&s0) && respects(sg, &s0) && quot_field(sg, typ_of(*f)) implies carries(
                    &s0,
                    &s1,
                    fs,
                    fs,
                    sg,
                    sg,
                    s0.limit(),
                ) by {
                    lemma_float_of_quot(sg, &s0, typ_of(*f), w);
                    assert(unifies(sg, typ_of(vw), Typ::Float));
                    assert(respects(sg, &s1));
                    lemma_full_leaf(&s0, Typ::Float);
                    lemma_carries_bind(&s0, &s1, fs, sg, s0.limit(), w, Typ::Float);
                }
            }
        },
        _ => {},
    }
}

/// A field that reads as the `Literal` variable `w`, and that `sg` makes a type satisfying `Quot`,
/// gives `w` an image related to `Float`.
pub(super) proof fn lemma_float_of_quot(sg: Subst, s0: &Store, f: Typ, w: u32)
    requires
        respects(sg, s0),
        quot_field(sg, f),
        res(s0, f) == Some(Typ::Var(w)),
        s0.sort_at(w, u32::MAX) == Sort::Literal,
    ensures
        kall((sg.ty)(w), Typ::Float),
{
    let tq = choose|u: Typ| kall(apply(sg, f), u) && sat_b(sg, Sort::Quot, u, Seq::empty());
    lemma_apply_res(sg, s0, f, Typ::Var(w));
    assert(apply(sg, Typ::Var(w)) == (sg.ty)(w));
    lemma_kall_sym(apply(sg, f), (sg.ty)(w));
    lemma_kall_trans((sg.ty)(w), apply(sg, f), tq);
    let tl = choose|t: Typ|
        kall((sg.ty)(w), t) && sat_b(sg, s0.sort_at(w, u32::MAX), t, Seq::empty());
    lemma_literal_quot_float(sg, (sg.ty)(w), tl, tq);
}

/// `float_field` for each field of the record's row, in order.
#[verifier::rlimit(400)]
#[verifier::spinoff_prover]
pub(super) fn float_fields<O: Outside>(s: &mut Store, out: &mut O, k: Kinds, x: TypeVar, row: &Row, spine: u32)
    requires
        old(s).wf(),
        old(s).now(),
        rw_below(rw_of(*row), old(s).limit()),
        k.sort() == Sort::Quot,
    ensures
        floated(&*old(s), &*final(s), x),
        forall|sf: Store, n: nat|
            #![trigger hyp(&sf, old(out).assumed(), n)]
            extends(&*final(s), &sf) && hyp(&sf, old(out).assumed(), n) ==> hyp(
                &sf,
                final(out).assumed(),
                n,
            ),
        forall|sg: Subst|
            #![trigger respects(sg, &*final(s))]
            respects(sg, &*old(s)) && quot_row(sg, rw_of(*row)) ==> respects(sg, &*final(s)),
        forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(&*old(s), &*final(s), fs, fs, sg, sg, old(s).limit())]
            fin(&*old(s)) && respects(sg, &*old(s)) && quot_row(sg, rw_of(*row)) ==> carries(
                &*old(s),
                &*final(s),
                fs,
                fs,
                sg,
                sg,
                old(s).limit(),
            ),
        frag_store(&*old(s)) ==> frag_store(&*final(s)),
    decreases spine,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    proof {
        lemma_floated_refl(&s0, x);
        assert forall|fs: Set<u32>, sg: Subst| #![trigger carries(&s0, &s0, fs, fs, sg, sg, s0.limit())]
            fin(&s0) implies carries(&s0, &s0, fs, fs, sg, sg, s0.limit()) by {
            lemma_carries_refl(&s0, fs, sg, s0.limit());
        }
    }
    if spine == 0 {
        return;
    }
    let hd = row_head(s, row);
    let r: &Row = match &hd {
        RHead::Shared(rc) => rc,
        RHead::Itself => row,
        RHead::Lost => {
            return;
        },
    };
    proof {
        assert(rres(&s0, rw_of(*row)) == Some(rw_of(*r)));
        assert(rw_below(rw_of(*r), s0.limit()));
    }
    if let Row::Extend { label: _label, field, method: _method, rest, .. } = r {
        let f: &Ty = field;
        let next: &Row = rest;
        proof {
            assert(rw_of(*r) == Rw::Ext(
                _label@,
                Box::new(typ_of(**field)),
                Box::new(typ_of(**_method)),
                Box::new(rw_of(*next)),
            ));
        }
        let ghost hrw = rw_of(*r);
        float_field(s, out, k, x, f);
        let ghost s1 = *s;
        let ghost ea1 = out.assumed();
        proof {
            lemma_rw_below_mono(rw_of(*next), s0.limit(), s1.limit());
        }
        float_fields(s, out, k, x, next, spine - 1);
        proof {
            let s2 = *s;
            let ea2 = out.assumed();
            lemma_floated_trans(&s0, &s1, &s2, x);
            assert forall|sf: Store, n: nat|
                #![trigger hyp(&sf, ea, n)]
                extends(&s2, &sf) && hyp(&sf, ea, n) implies hyp(&sf, ea2, n) by {
                lemma_extends_trans(&s1, &s2, &sf);
                assert(hyp(&sf, ea1, n));
            }
            assert forall|sg: Subst|
                #![trigger respects(sg, &s2)]
                respects(sg, &s0) && quot_row(sg, rw_of(*row)) implies respects(sg, &s2) by {
                let rb = choose|rb: Rw|
                    #[trigger] kr_all(apply_rw(sg, rw_of(*row)), rb) && rsat_b(
                        sg,
                        Sort::Quot,
                        rb,
                        Seq::empty(),
                    );
                lemma_row_cons_sat(
                    sg,
                    &s0,
                    Sort::Quot,
                    rw_of(*row),
                    hrw->Ext_0,
                    *hrw->Ext_1,
                    *hrw->Ext_2,
                    *hrw->Ext_3,
                    rb,
                );
                assert(respects(sg, &s1));
            }
            assert forall|fs: Set<u32>, sg: Subst|
                #![trigger carries(&s0, &s2, fs, fs, sg, sg, s0.limit())]
                fin(&s0) && respects(sg, &s0) && quot_row(sg, rw_of(*row)) implies carries(
                &s0,
                &s2,
                fs,
                fs,
                sg,
                sg,
                s0.limit(),
            ) by {
                let rb = choose|rb: Rw|
                    #[trigger] kr_all(apply_rw(sg, rw_of(*row)), rb) && rsat_b(
                        sg,
                        Sort::Quot,
                        rb,
                        Seq::empty(),
                    );
                lemma_row_cons_sat(
                    sg,
                    &s0,
                    Sort::Quot,
                    rw_of(*row),
                    hrw->Ext_0,
                    *hrw->Ext_1,
                    *hrw->Ext_2,
                    *hrw->Ext_3,
                    rb,
                );
                assert(respects(sg, &s1));
                assert(carries(&s0, &s1, fs, fs, sg, sg, s0.limit()));
                assert(carries(&s1, &s2, fs, fs, sg, sg, s1.limit()));
                lemma_carries_trans(&s0, &s1, &s2, fs, fs, fs, sg, sg, sg, s0.limit(), s1.limit());
            }
        }
    }
}

/// Step 2 for a record bind that `float_fields` ran before: `sg` is its own witness, and carries
/// across the binds of the fields and then the bind of `x` to the record `tt`.
#[verifier::rlimit(200)]
pub(super) proof fn lemma_mg_float_bind(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    fs: Set<u32>,
    sg: Subst,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        s0.limit() <= s1.limit(),
        typ_below(tt, s0.limit()),
        carries(s0, s1, fs, fs, sg, sg, s0.limit()),
        res(s0, tt0) == Some(tt),
        res(s1, tx) == Some(Typ::Var(x)),
        res(s1, tt0) == Some(tt),
        bnd_ok(s1, s2, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s1, s2),
        respects(sg, s2),
        prem_one(s0, sg, tt0),
        fd_t(fs, full(s0, tx)),
        fd_t(fs, full(s0, tt0)),
        full(s0, tx) == Typ::Var(x),
    ensures
        mg_step(s0, s2, fs, sg, a, b),
{
    reveal(mg_step);
    lemma_res_stuck(s0, tt0, tt);
    lemma_res_of_stuck(s0, tt);
    lemma_full_res_eq(s0, tt0, tt);
    lemma_full_below(s0, tt, s0.limit());
    lemma_prem_carry(s0, s1, fs, fs, sg, sg, s0.limit(), tt);
    lemma_res_stuck(s1, tt0, tt);
    lemma_res_of_stuck(s1, tt);
    lemma_full_res_eq(s1, tt0, tt);
    lemma_fd_flags_leaf(fs, full(s1, tt));
    lemma_carries_bind(s1, s2, fs, sg, s1.limit(), x, tt);
    lemma_extends_trans(s0, s1, s2);
    lemma_carries_trans(s0, s1, s2, fs, fs, fs, sg, sg, sg, s0.limit(), s1.limit());
    lemma_re_choice_empty(s0, sg, a, b);
    lemma_agree_refl(sg, s0.limit());
    assert(re_choice(s0, sg, sg, a, b) && respects(sg, s2) && carries(
        s0,
        s2,
        fs,
        fs,
        sg,
        sg,
        s0.limit(),
    ));
}

} // verus!
