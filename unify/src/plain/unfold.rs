//! Unrolling a recursive type by one level, and unifying the unrolled forms.

use super::*;
use vstd::prelude::*;

verus! {

/// Unfolding a recursive type keeps every variable inside the bound.
pub(super) proof fn lemma_subst_below(t: Typ, v: u32, w: Typ, n: int)
    requires
        typ_below(t, n),
        typ_below(w, n),
    ensures
        typ_below(subst_ty(t, v, w), n),
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => {
            lemma_subst_args_below(t, v, w, n, xs.len());
            lemma_subst_below(*r, v, w, n);
            let ys = subst_args(t, v, w, xs.len());
            reveal_with_fuel(typ_below, 2);
            assert forall|i: int| 0 <= i < ys.len() implies typ_below(#[trigger] ys[i], n) by {}
        },
        Typ::Record(r) | Typ::Variant(r) => lemma_subst_rw_below(r, v, w, n),
        Typ::Rec(b, body) => {
            if b != v {
                lemma_subst_below(*body, v, w, n);
            }
        },
        _ => {},
    }
}

pub(super) proof fn lemma_subst_args_below(t: Typ, v: u32, w: Typ, n: int, k: nat)
    requires
        t is Func,
        typ_below(t, n),
        typ_below(w, n),
        k <= t->Func_0.len(),
    ensures
        subst_args(t, v, w, k).len() == k,
        forall|i: int|
            0 <= i < k ==> #[trigger] subst_args(t, v, w, k)[i] == subst_ty(t->Func_0[i], v, w)
                && typ_below(subst_args(t, v, w, k)[i], n),
    decreases t, 0nat, k,
{
    if k > 0 {
        lemma_subst_args_below(t, v, w, n, (k - 1) as nat);
        let xs = t->Func_0;
        assert(typ_below(xs[(k - 1) as int], n));
        lemma_subst_below(xs[(k - 1) as int], v, w, n);
    }
}

pub(super) proof fn lemma_subst_rw_below(r: Rw, v: u32, w: Typ, n: int)
    requires
        rw_below(r, n),
        typ_below(w, n),
    ensures
        rw_below(subst_rw(r, v, w), n),
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            lemma_subst_below(*t, v, w, n);
            lemma_subst_below(*m, v, w, n);
            lemma_subst_rw_below(*rest, v, w, n);
        },
        Rw::Maybe(_, p, t, m, rest) => {
            lemma_subst_below(*t, v, w, n);
            lemma_subst_below(*m, v, w, n);
            lemma_subst_rw_below(*rest, v, w, n);
        },
        _ => {},
    }
}

pub(super) proof fn lemma_unf_below(t: Typ, n: int)
    requires
        typ_below(t, n),
    ensures
        typ_below(unf(t), n),
{
    if let Typ::Rec(v, b) = t {
        lemma_subst_below(*b, v, t, n);
    }
}

pub(super) proof fn lemma_unf_k_below(t: Typ, n: int, k: nat)
    requires
        typ_below(t, n),
    ensures
        typ_below(unf_k(t, k), n),
    decreases k,
{
    if k > 0 {
        if let Typ::Rec(..) = t {
            lemma_unf_below(t, n);
            lemma_unf_k_below(unf(t), n, (k - 1) as nat);
        }
    }
}

pub(super) proof fn lemma_open_head_below(t: Typ, n: int)
    requires
        typ_below(t, n),
    ensures
        typ_below(open_head(t), n),
{
    lemma_unf_k_below(t, n, stacked(t) + 1);
}

/// `unfold_head` of `Ty::unfold_head`: the type unfolded to its constructor.
#[verifier::external_body]
pub(super) fn unfold_head(t: &Ty) -> (r: Ty)
    ensures
        typ_of(r) == open_head(typ_of(*t)),
{
    t.unfold_head()
}

/// A recursive pair that unifies, taking itself as given, unifies: each pair in `e0` holds to
/// `n` levels, then the recursive pair holds to `n` levels by induction on `n`, because each
/// level of it is the unfolding one level down.
pub(super) proof fn lemma_rec_levels(
    sf: &Store,
    e0: Set<(Typ, Typ)>,
    e1: Set<(Typ, Typ)>,
    hp: Typ,
    hq: Typ,
    n: nat,
)
    requires
        !(hp is Var),
        !(hq is Var),
        hp is Rec || hq is Rec,
        is_stuck(sf, hp),
        is_stuck(sf, hq),
        forall|m: nat|
            #![trigger hyp(sf, e0.insert((hp, hq)), m)]
            hyp(sf, e0.insert((hp, hq)), m) ==> eqv(sf, open_head(hp), open_head(hq), m)
                && hyp(sf, e1, m),
        hyp(sf, e0, n),
    ensures
        eqv(sf, hp, hq, n),
    decreases n,
{
    reveal_with_fuel(eqv, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_hyp_mono(sf, e0, m);
        lemma_rec_levels(sf, e0, e1, hp, hq, m);
        assert(hyp(sf, e0.insert((hp, hq)), m)) by {
            assert forall|p: (Typ, Typ)| #[trigger] e0.insert((hp, hq)).contains(p) implies eqv(
                sf,
                p.0,
                p.1,
                m,
            ) by {
                if p != (hp, hq) {
                    assert(e0.contains(p));
                }
            }
        }
        assert(eqv(sf, open_head(hp), open_head(hq), m));
        lemma_res_of_stuck(sf, hp);
        lemma_res_of_stuck(sf, hq);
    }
}

/// `unify_plain` on `a` and `b`, which resolve to `p` and `q`, at least one of them recursive:
/// the pair is assumed equal while their unfoldings are unified.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
#[allow(unused_variables, clippy::too_many_arguments)]
pub(super) fn unify_rec<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    p: &Ty,
    q: &Ty,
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
        *p is Rec || *q is Rec,
        !(*p is Var) && !(*q is Var),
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
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> excused(done),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> done.gap@ != Gap::Left,
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && done.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (tp, tq) = (typ_of(*a), typ_of(*b));
    proof {
        if in_fragment(&s0, tp, tq) {
            lemma_res_no_rec(&s0, tp);
            lemma_res_no_rec(&s0, tq);
        }
        assert(!in_fragment(&s0, tp, tq));
    }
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
    match out.assume(p, q) {
        Assume::Same => {
            proof {
                assert(typ_of(*p) == typ_of(*q));
                lemma_sound_of_res_eq(&s0, tp, tq);
                lemma_gives_of_sound(&s0, ea, tp, tq);
                lemma_good_refl(&s0);
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) }
        },
        Assume::TooMany => {
            out.too_complex(s);
            proof {
                lemma_good_refl(&s0);
            }
            Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) }
        },
        Assume::Hit => {
            proof {
                lemma_good_refl(&s0);
                let pair = (typ_of(*p), typ_of(*q));
                assert(ea.contains(pair));
                assert forall|sf: Store, n: nat|
                    extends(&s0, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv(
                    &sf,
                    tp,
                    tq,
                    n,
                ) && hyp(&sf, ea, n) by {
                    reveal_with_fuel(eqv, 2);
                    assert(eqv(&sf, pair.0, pair.1, n));
                    if n > 0 {
                        lemma_res_ext(&s0, &sf, tp, typ_of(*p));
                        lemma_res_ext(&s0, &sf, tq, typ_of(*q));
                        lemma_res_stuck(&s0, tp, typ_of(*p));
                        lemma_res_stuck(&s0, tq, typ_of(*q));
                        lemma_res_of_stuck(&sf, typ_of(*p));
                        lemma_res_of_stuck(&sf, typ_of(*q));
                    }
                }
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) }
        },
        Assume::New => {
            if !out.within_budget(s, p) || !out.within_budget(s, q) {
                out.too_complex(s);
                proof {
                    lemma_good_refl(&s0);
                }
                return Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) };
            }
            let pu = unfold_head(p);
            let qu = unfold_head(q);
            proof {
                lemma_open_head_below(typ_of(*p), s0.limit());
                lemma_open_head_below(typ_of(*q), s0.limit());
                assert(*s == s0);
            }
            let c = unify_plain(s, out, &pu, &qu, fuel - 1);
            proof {
                if c.plain && c.clean {
                    let hp = typ_of(*p);
                    let hq = typ_of(*q);
                    lemma_res_stuck(&s0, tp, hp);
                    lemma_res_stuck(&s0, tq, hq);
                    assert forall|sf: Store, n: nat|
                        extends(s, &sf) && #[trigger] hyp(&sf, ea, n) implies eqv(
                        &sf,
                        tp,
                        tq,
                        n,
                    ) && hyp(&sf, out.assumed(), n) by {
                        lemma_extends_trans(&s0, s, &sf);
                        lemma_res_ext(&s0, &sf, tp, hp);
                        lemma_res_ext(&s0, &sf, tq, hq);
                        lemma_res_of_stuck(&sf, hp);
                        lemma_res_of_stuck(&sf, hq);
                        assert forall|m: nat|
                            #![trigger hyp(&sf, ea.insert((hp, hq)), m)]
                            hyp(&sf, ea.insert((hp, hq)), m) implies eqv(
                            &sf,
                            open_head(hp),
                            open_head(hq),
                            m,
                        ) && hyp(&sf, out.assumed(), m) by {
                            lemma_gives_use(
                                s,
                                &sf,
                                ea.insert((hp, hq)),
                                out.assumed(),
                                typ_of(pu),
                                typ_of(qu),
                                m,
                            );
                        }
                        lemma_rec_levels(&sf, ea, out.assumed(), hp, hq, n);
                        assert(hyp(&sf, ea.insert((hp, hq)), n)) by {
                            assert forall|pr: (Typ, Typ)|
                                #[trigger] ea.insert((hp, hq)).contains(pr) implies eqv(
                                &sf,
                                pr.0,
                                pr.1,
                                n,
                            ) by {
                                if pr != (hp, hq) {
                                    assert(ea.contains(pr));
                                }
                            }
                        }
                        lemma_gives_use(
                            s,
                            &sf,
                            ea.insert((hp, hq)),
                            out.assumed(),
                            typ_of(pu),
                            typ_of(qu),
                            n,
                        );
                        reveal_with_fuel(eqv, 2);
                    }
                }
            }
            Run { clean: c.clean, plain: c.plain, refuted: c.refuted, unclaimed: true, gap: Ghost(Gap::None) }
        },
    }
}

} // verus!
