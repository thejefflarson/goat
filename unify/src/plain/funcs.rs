//! Unifying two function types: arguments pairwise, then results.

use super::*;
use vstd::prelude::*;

verus! {

/// Two functions that one substitution makes the same take the same number of arguments.
pub(super) proof fn lemma_func_apply_len(sg: Subst, t: Typ, u: Typ)
    requires
        t is Func,
        u is Func,
        t->Func_0.len() != u->Func_0.len(),
    ensures
        !kall(apply(sg, t), apply(sg, u)),
{
    assert(apply(sg, t)->Func_0.len() == t->Func_0.len());
    assert(apply(sg, u)->Func_0.len() == u->Func_0.len());
    if let (Typ::Func(xs, r), Typ::Func(ys, q)) = (apply(sg, t), apply(sg, u)) {
        lemma_kall_func(xs, *r, ys, *q);
    }
}

/// What a substitution that makes two functions the same makes of their parts. `p` and `q`
/// are the functions the types `tp` and `tq` read as.
pub(super) proof fn lemma_func_unifies(sg: Subst, s: &Store, tp: Typ, tq: Typ, p: Ty, q: Ty)
    requires
        respects(sg, s),
        p is Func,
        q is Func,
        res(s, tp) == Some(typ_of(p)),
        res(s, tq) == Some(typ_of(q)),
        unifies(sg, tp, tq),
        typ_below(typ_of(p), s.limit()),
        typ_below(typ_of(q), s.limit()),
    ensures
        p->Func_0@.len() == q->Func_0@.len() ==> {
            &&& forall|j: int|
                0 <= j < p->Func_0@.len() ==> #[trigger] unifies(
                    sg,
                    typ_of(q->Func_0@[j]),
                    typ_of(p->Func_0@[j]),
                )
            &&& unifies(sg, ret_typ(p), ret_typ(q))
        },
{
    lemma_apply_res(sg, s, tp, typ_of(p));
    lemma_apply_res(sg, s, tq, typ_of(q));
    lemma_kall_sym(apply(sg, tp), apply(sg, typ_of(p)));
    lemma_kall_trans(apply(sg, typ_of(p)), apply(sg, tp), apply(sg, tq));
    lemma_kall_trans(apply(sg, typ_of(p)), apply(sg, tq), apply(sg, typ_of(q)));
    let (n, m) = (p->Func_0@.len(), q->Func_0@.len());
    lemma_args_of(p, n);
    lemma_args_of(q, m);
    let (xt, yt) = (args_of(p, n), args_of(q, m));
    assert(typ_of(p) == Typ::Func(xt, Box::new(ret_typ(p))));
    assert(typ_of(q) == Typ::Func(yt, Box::new(ret_typ(q))));
    if n == m {
        let (ap, aq) = (apply(sg, typ_of(p)), apply(sg, typ_of(q)));
        if let (Typ::Func(axs, ar), Typ::Func(ays, aq2)) = (ap, aq) {
            lemma_kall_func(axs, *ar, ays, *aq2);
            assert forall|j: int|
                0 <= j < n implies #[trigger] unifies(
                sg,
                typ_of(q->Func_0@[j]),
                typ_of(p->Func_0@[j]),
            ) by {
                assert(axs[j] == apply(sg, xt[j]));
                assert(ays[j] == apply(sg, yt[j]));
                lemma_kall_sym(axs[j], ays[j]);
            }
        }
    }
}

/// Two types that differ in head, neither a variable nor outside the fragment, are made
/// different by every substitution.
pub(super) proof fn lemma_clash(sg: Subst, p: Ty, q: Ty)
    requires
        !(p is Var),
        !(q is Var),
        !outside(p),
        !outside(q),
        !(p is Func && q is Func),
        !(p is Record && q is Record),
        !(p is Variant && q is Variant),
        typ_of(p) != typ_of(q),
    ensures
        !unifies(sg, typ_of(p), typ_of(q)),
{
    let (ap, aq) = (apply(sg, typ_of(p)), apply(sg, typ_of(q)));
    assert(ap is Func <==> p is Func);
    assert(aq is Func <==> q is Func);
    assert(ap is Record <==> p is Record);
    assert(aq is Record <==> q is Record);
    assert(ap is Variant <==> p is Variant);
    assert(aq is Variant <==> q is Variant);
    if ap == aq {
        assert(typ_of(p) == typ_of(q));
    }
    lemma_kall_clash(ap, aq);
}

/// Two functions read the same, at one level, when their arguments (paired the other way
/// round, as the unifier walks them) and results do, one level down.
pub(super) proof fn lemma_eqv_func_at(
    sf: &Store,
    tp: Typ,
    tq: Typ,
    xs: Seq<Typ>,
    r: Box<Typ>,
    ys: Seq<Typ>,
    q: Box<Typ>,
    n: nat,
)
    requires
        n > 0,
        res(sf, tp) == Some(Typ::Func(xs, r)),
        res(sf, tq) == Some(Typ::Func(ys, q)),
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] eqv(sf, ys[i], xs[i], (n - 1) as nat),
        eqv(sf, *r, *q, (n - 1) as nat),
    ensures
        eqv(sf, tp, tq, n),
{
    reveal_with_fuel(eqv, 2);
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] eqv(
        sf,
        xs[i],
        ys[i],
        (n - 1) as nat,
    ) by {
        lemma_eqv_sym(sf, ys[i], xs[i], (n - 1) as nat);
    }
    lemma_args_all(sf, xs, ys, (n - 1) as nat);
}

/// `unify_plain` on `a` and `b`, which resolve to the functions `p` and `q`: the arguments pair
/// by pair, then the results.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
// `xs` and `ys` are `&Vec` because the requires equate them with the vectors inside `p` and `q`.
#[allow(unused_variables, clippy::too_many_arguments, clippy::ptr_arg)]
pub(super) fn unify_funcs<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    p: &Ty,
    q: &Ty,
    xs: &Vec<Ty>,
    r: &std::sync::Arc<Ty>,
    ys: &Vec<Ty>,
    q2: &std::sync::Arc<Ty>,
    fuel: u32,
) -> (done: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        res(&*old(s), typ_of(*a)) == Some(typ_of(*p)),
        res(&*old(s), typ_of(*b)) == Some(typ_of(*q)),
        typ_below(typ_of(*p), old(s).limit()),
        typ_below(typ_of(*q), old(s).limit()),
        *p == Ty::Func(*xs, *r),
        *q == Ty::Func(*ys, *q2),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        done.plain ==> good(&*old(s), &*final(s)),
        done.plain && done.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        done.plain && !done.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !done.unclaimed && done.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) && done.plain ==> fin(&*final(s)),
        done.plain && done.clean && xf_in(&*old(s), typ_of(*a), typ_of(*b)) ==> mg_out(
            &*old(s),
            &*final(s),
            typ_of(*a),
            typ_of(*b),
        ),
        excused(done),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> done.gap@ != Gap::Left,
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && done.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (tp, tq) = (typ_of(*a), typ_of(*b));
    proof {
        lemma_agree_self();
        lemma_good_refl(&s0);
        assert forall|sg: Subst| respects(sg, &s0) implies kall(
            apply(sg, tp),
            apply(sg, typ_of(*p)),
        ) && kall(apply(sg, tq), apply(sg, typ_of(*q))) by {
            lemma_apply_res(sg, &s0, tp, typ_of(*p));
            lemma_apply_res(sg, &s0, tq, typ_of(*q));
        }
    }
    if xs.len() != ys.len() {
        out.arity(s, p, q);
        proof {
            lemma_func_parts(*p, s0.limit());
            lemma_func_parts(*q, s0.limit());
            assert forall|sg: Subst| respects(sg, &s0) implies !unifies(sg, tp, tq) by {
                lemma_func_apply_len(sg, typ_of(*p), typ_of(*q));
                lemma_kall_via(
                    apply(sg, tp),
                    apply(sg, tq),
                    apply(sg, typ_of(*p)),
                    apply(sg, typ_of(*q)),
                );
            }
        }
        return Run { clean: false, plain: true, refuted: true, unclaimed: false, gap: Ghost(Gap::None) };
    }
    let n = xs.len();
    let mut i: usize = 0;
    let mut run = Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
    proof {
        lemma_func_parts(*p, s0.limit());
        lemma_func_parts(*q, s0.limit());
        assert(*p == Ty::Func(*xs, *r));
        assert(*q == Ty::Func(*ys, *q2));
        lemma_mg_mid_start(&s0, tp, tq);
        if in_fragment(&s0, tp, tq) {
            lemma_res_no_rec(&s0, tp);
            lemma_res_no_rec(&s0, tq);
        }
    }
    while i < n
        invariant
            fuel > 0,
            n == xs@.len(),
            n == ys@.len(),
            i <= n,
            s.wf(),
            s.now(),
            s.limit() >= s0.limit(),
            lacks_kept(&s0) ==> lacks_kept(s),
            run.plain ==> good(&s0, s),
            fin(&s0) && run.plain ==> fin(s),
            s0.wf(),
            excused(run),
            in_fragment(&s0, tp, tq) ==> no_rec(typ_of(*p)) && no_rec(typ_of(*q)),
            in_fragment(&s0, tp, tq) && run.plain ==> frag_store(s),
            in_fragment(&s0, tp, tq) ==> run.gap@ != Gap::Left,
            run.plain && run.clean && xf_in(&s0, tp, tq) ==> mg_mid(&s0, s, tp, tq) && xf_keeps(
                &s0,
                s,
            ),
            res(&s0, tp) == Some(typ_of(*p)),
            res(&s0, tq) == Some(typ_of(*q)),
            run.plain && !run.unclaimed ==> forall|sg: Subst|
                #![trigger respects(sg, &s0)]
                respects(sg, &s0) && unifies(sg, tp, tq) ==> exists|sg2: Subst|
                    #[trigger] respects(sg2, s) && agree(sg, sg2, s0.limit()),
            !run.unclaimed && run.refuted ==> forall|sg: Subst|
                #![trigger respects(sg, &s0)]
                respects(sg, &s0) ==> !unifies(sg, tp, tq),
            run.plain && run.clean ==> forall|sf: Store, n: nat|
                #![trigger hyp(&sf, ea, n)]
                extends(s, &sf) && hyp(&sf, ea, n) ==> (forall|j: int|
                    0 <= j < i ==> #[trigger] eqv(
                        &sf,
                        typ_of(ys@[j]),
                        typ_of(xs@[j]),
                        n,
                    )) && hyp(&sf, out.assumed(), n),
            *p == Ty::Func(*xs, *r),
            *q == Ty::Func(*ys, *q2),
            typ_below(typ_of(*p), s0.limit()),
            typ_below(typ_of(*q), s0.limit()),
        decreases n - i,
    {
        let ghost s_prev = *s;
        proof {
            lemma_func_parts(*p, s0.limit());
            lemma_func_parts(*q, s0.limit());
            assert(p->Func_0@ == xs@);
            assert(q->Func_0@ == ys@);
            let ii = i as int;
            assert(args_of(*p, n as nat)[ii] == typ_of(p->Func_0@[ii]));
            assert(args_of(*q, n as nat)[ii] == typ_of(q->Func_0@[ii]));
            assert(typ_below(typ_of(ys@[ii]), s0.limit()));
            assert(typ_below(typ_of(xs@[ii]), s0.limit()));
            lemma_typ_below_mono(typ_of(ys@[i as int]), s0.limit(), s.limit());
            lemma_typ_below_mono(typ_of(xs@[i as int]), s0.limit(), s.limit());
            if run.plain && run.clean && xf_in(&s0, tp, tq) {
                lemma_mg_func_sub(&s0, s, tp, tq, *p, *q, ii);
            }
        }
        let ghost e_prev = out.assumed();
        proof {
            if in_fragment(&s0, tp, tq) {
                let ii = i as int;
                lemma_func_parts(*p, s0.limit());
                lemma_func_parts(*q, s0.limit());
                let pa = args_of(*p, p->Func_0@.len());
                let qa = args_of(*q, q->Func_0@.len());
                assert(0 <= ii < pa.len() && 0 <= ii < qa.len());
                lemma_no_rec_arg(typ_of(*p), ii);
                lemma_no_rec_arg(typ_of(*q), ii);
                assert(pa[ii] == typ_of(xs@[ii]));
                assert(qa[ii] == typ_of(ys@[ii]));
            }
        }
        let c = unify_plain(s, out, &ys[i], &xs[i], fuel - 1);
        proof {
            if run.plain && run.clean && c.plain && c.clean && xf_in(&s0, tp, tq) {
                lemma_good_trans(&s0, &s_prev, s);
                lemma_mg_func_step(&s0, &s_prev, s, tp, tq, *p, *q, i as int);
            }
        }
        proof {
            if run.plain && c.plain {
                lemma_good_trans(&s0, &s_prev, s);
                if run.clean && c.clean {
                    assert forall|sf: Store, n: nat|
                        extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies (forall|
                            j: int,
                        |
                            0 <= j < i + 1 ==> #[trigger] eqv(
                                &sf,
                                typ_of(ys@[j]),
                                typ_of(xs@[j]),
                                n,
                            )) && hyp(&sf, out.assumed(), n) by {
                        lemma_extends_trans(&s_prev, s, &sf);
                        lemma_gives_use(
                            s,
                            &sf,
                            e_prev,
                            out.assumed(),
                            typ_of(ys@[i as int]),
                            typ_of(xs@[i as int]),
                            n,
                        );
                    }
                }
            }
        }
        proof {
            if run.plain && !run.unclaimed && !c.unclaimed {
                if c.plain {
                assert forall|sg: Subst|
                    respects(sg, &s0) && unifies(sg, tp, tq) implies exists|sg2: Subst|
                    #[trigger] respects(sg2, s) && agree(sg, sg2, s0.limit()) by {
                    lemma_func_unifies(sg, &s0, tp, tq, *p, *q);
                    assert(unifies(sg, typ_of(ys@[i as int]), typ_of(xs@[i as int])));
                    let sg1 = choose|sg1: Subst|
                        respects(sg1, &s_prev) && agree(sg, sg1, s0.limit());
                    lemma_apply_agree(sg, sg1, s0.limit(), typ_of(ys@[i as int]));
                    lemma_apply_agree(sg, sg1, s0.limit(), typ_of(xs@[i as int]));
                    assert(unifies(sg1, typ_of(ys@[i as int]), typ_of(xs@[i as int])));
                    let sg3 = choose|sg3: Subst|
                        respects(sg3, s) && agree(sg1, sg3, s_prev.limit());
                    lemma_agree_trans(
                        sg,
                        sg1,
                        sg3,
                        s0.limit(),
                        s_prev.limit(),
                        s0.limit(),
                    );
                }
                }
                if c.refuted {
                    assert forall|sg: Subst| respects(sg, &s0) implies !unifies(
                        sg,
                        tp,
                        tq,
                    ) by {
                        if unifies(sg, tp, tq) {
                            lemma_func_unifies(sg, &s0, tp, tq, *p, *q);
                            assert(unifies(
                                sg,
                                typ_of(ys@[i as int]),
                                typ_of(xs@[i as int]),
                            ));
                            let sg1 = choose|sg1: Subst|
                                respects(sg1, &s_prev) && agree(sg, sg1, s0.limit());
                            lemma_apply_agree(
                                sg,
                                sg1,
                                s0.limit(),
                                typ_of(ys@[i as int]),
                            );
                            lemma_apply_agree(
                                sg,
                                sg1,
                                s0.limit(),
                                typ_of(xs@[i as int]),
                            );
                            assert(unifies(
                                sg1,
                                typ_of(ys@[i as int]),
                                typ_of(xs@[i as int]),
                            ));
                        }
                    }
                }
            }
        }
        run = Run {
            clean: run.clean && c.clean,
            plain: run.plain && c.plain,
            refuted: run.refuted || (run.plain && c.refuted),
            unclaimed: run.unclaimed || (run.plain && c.unclaimed),
            gap: Ghost(
                if !run.plain {
                    run.gap@
                } else {
                    gap_after(run.unclaimed, c)
                },
            ),
        };
        i += 1;
    }
    let ghost s_prev = *s;
    proof {
        lemma_func_parts(*p, s0.limit());
        lemma_func_parts(*q, s0.limit());
        lemma_typ_below_mono(ret_typ(*p), s0.limit(), s.limit());
        lemma_typ_below_mono(ret_typ(*q), s0.limit(), s.limit());
        if run.plain && run.clean && xf_in(&s0, tp, tq) {
            lemma_mg_func_sub(&s0, s, tp, tq, *p, *q, n as int);
        }
    }
    let ghost e_prev = out.assumed();
    proof {
        if in_fragment(&s0, tp, tq) {
            assert(no_rec(ret_typ(*p)));
            assert(no_rec(ret_typ(*q)));
        }
    }
    let c = unify_plain(s, out, r, q2, fuel - 1);
    proof {
        if run.plain && run.clean && c.plain && c.clean && xf_in(&s0, tp, tq) {
            lemma_good_trans(&s0, &s_prev, s);
            lemma_mg_func_step(&s0, &s_prev, s, tp, tq, *p, *q, n as int);
            lemma_mg_mid_done(&s0, s, tp, tq);
        }
    }
    proof {
        if run.plain && c.plain {
            lemma_good_trans(&s0, &s_prev, s);
            if run.clean && c.clean {
                let xt = args_of(*p, n as nat);
                let yt = args_of(*q, n as nat);
                assert(typ_of(*p) == Typ::Func(xt, Box::new(ret_typ(*p))));
                assert(typ_of(*q) == Typ::Func(yt, Box::new(ret_typ(*q))));
                assert forall|sf: Store, m: nat|
                    extends(s, &sf) && #[trigger] hyp(&sf, ea, m) implies eqv(
                    &sf,
                    typ_of(*a),
                    typ_of(*b),
                    m,
                ) && hyp(&sf, out.assumed(), m) by {
                    lemma_extends_trans(&s_prev, s, &sf);
                    lemma_extends_trans(&s0, s, &sf);
                    lemma_gives_use(
                        s,
                        &sf,
                        e_prev,
                        out.assumed(),
                        ret_typ(*p),
                        ret_typ(*q),
                        m,
                    );
                    if m > 0 {
                        let k = (m - 1) as nat;
                        lemma_hyp_mono(&sf, ea, k);
                        lemma_gives_use(
                            s,
                            &sf,
                            e_prev,
                            out.assumed(),
                            ret_typ(*p),
                            ret_typ(*q),
                            k,
                        );
                        lemma_res_ext(&s0, &sf, tp, typ_of(*p));
                        lemma_res_ext(&s0, &sf, tq, typ_of(*q));
                        lemma_res_of_stuck(&sf, typ_of(*p));
                        lemma_res_of_stuck(&sf, typ_of(*q));
                        assert forall|j: int|
                            0 <= j < xt.len() implies #[trigger] eqv(
                            &sf,
                            yt[j],
                            xt[j],
                            k,
                        ) by {
                            assert(yt[j] == typ_of(ys@[j]));
                            assert(xt[j] == typ_of(xs@[j]));
                        }
                        lemma_eqv_func_at(
                            &sf,
                            tp,
                            tq,
                            xt,
                            Box::new(ret_typ(*p)),
                            yt,
                            Box::new(ret_typ(*q)),
                            m,
                        );
                    }
                }
            }
        }
    }
    proof {
        if run.plain && !run.unclaimed && !c.unclaimed {
            if c.plain {
            assert forall|sg: Subst|
                respects(sg, &s0) && unifies(sg, tp, tq) implies exists|sg2: Subst|
                #[trigger] respects(sg2, s) && agree(sg, sg2, s0.limit()) by {
                lemma_func_unifies(sg, &s0, tp, tq, *p, *q);
                let sg1 = choose|sg1: Subst|
                    respects(sg1, &s_prev) && agree(sg, sg1, s0.limit());
                lemma_apply_agree(sg, sg1, s0.limit(), ret_typ(*p));
                lemma_apply_agree(sg, sg1, s0.limit(), ret_typ(*q));
                assert(unifies(sg1, ret_typ(*p), ret_typ(*q)));
                let sg3 = choose|sg3: Subst|
                    respects(sg3, s) && agree(sg1, sg3, s_prev.limit());
                lemma_agree_trans(
                    sg,
                    sg1,
                    sg3,
                    s0.limit(),
                    s_prev.limit(),
                    s0.limit(),
                );
            }
            }
            if c.refuted {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(
                    sg,
                    tp,
                    tq,
                ) by {
                    if unifies(sg, tp, tq) {
                        lemma_func_unifies(sg, &s0, tp, tq, *p, *q);
                        let sg1 = choose|sg1: Subst|
                            respects(sg1, &s_prev) && agree(sg, sg1, s0.limit());
                        lemma_apply_agree(sg, sg1, s0.limit(), ret_typ(*p));
                        lemma_apply_agree(sg, sg1, s0.limit(), ret_typ(*q));
                        assert(unifies(sg1, ret_typ(*p), ret_typ(*q)));
                    }
                }
            }
        }
    }
    Run {
        clean: run.clean && c.clean,
        plain: run.plain && c.plain,
        refuted: run.refuted || (run.plain && c.refuted),
        unclaimed: run.unclaimed || (run.plain && c.unclaimed),
        gap: Ghost(
            if !run.plain {
                run.gap@
            } else {
                gap_after(run.unclaimed, c)
            },
        ),
    }
}

} // verus!
