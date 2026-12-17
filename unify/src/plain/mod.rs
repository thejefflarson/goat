//! Unification of the plain fragment (type variables, constructors, functions) over the checker's
//! store, with its soundness proof. A node outside the fragment, or any constraint on a variable,
//! is handed to the rest of the unifier through [`Outside::escape`].
//!
//! `eqv` below says when two types read as the same type under the store's substitution; see
//! `proofs/verus/README.md` for how it restates `teq` of `goat.ott`.

#[cfg(verus_keep_ghost)]
mod apply;
mod bind;
#[cfg(verus_keep_ghost)]
mod eqv;
#[cfg(verus_keep_ghost)]
mod examples;
mod funcs;
#[cfg(verus_keep_ghost)]
mod good;
mod kinds;
mod lacks;
#[cfg(verus_keep_ghost)]
mod most_general;
mod occurs;
mod outside;
mod presence;
#[cfg(verus_keep_ghost)]
mod pushed;
#[cfg(verus_keep_ghost)]
mod read;
mod rows;
mod scalar;
mod sorts;
#[cfg(test)]
mod tests;
mod unfold;
#[cfg(verus_keep_ghost)]
mod wf;

#[cfg(verus_keep_ghost)]
pub use apply::*;
use bind::*;
#[cfg(verus_keep_ghost)]
pub use eqv::*;
use funcs::*;
#[cfg(verus_keep_ghost)]
pub use good::*;
#[cfg(verus_keep_ghost)]
pub use kinds::*;
#[cfg(not(verus_keep_ghost))]
use kinds::*;
pub use lacks::*;
#[cfg(verus_keep_ghost)]
pub use most_general::*;
pub use occurs::*;
pub use outside::*;
use presence::*;
#[cfg(verus_keep_ghost)]
pub use pushed::*;
#[cfg(verus_keep_ghost)]
pub use read::*;
pub use rows::*;
#[cfg(verus_keep_ghost)]
pub use scalar::*;
#[cfg(not(verus_keep_ghost))]
use scalar::*;
use sorts::*;
use unfold::*;
#[cfg(verus_keep_ghost)]
pub use wf::*;

use crate::store::Store;
use crate::ty::{Origin, Row, Ty, TypeVar};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

use crate::kinds::{Kinds, Leaf};
#[cfg(verus_keep_ghost)]
use crate::kinds::{finer, leaf_sat, lemma_finer_trans, lemma_leaf_sat_finer, Sort};
#[cfg(verus_keep_ghost)]
use crate::store::{args_of, lemma_rw_below_mono, lemma_typ_below_mono, rw_below, rw_of, typ_below, typ_of};

#[cfg(verus_keep_ghost)]
use crate::store::{Rw, Typ};
#[cfg(verus_keep_ghost)]
use crate::req::{
    kall, kr_all, kt, kt_eq, lemma_kall_clash, lemma_kall_func, lemma_kall_refl, lemma_kall_rows,
    lemma_kall_sym, lemma_kall_trans, lemma_kr_all_abs, lemma_kr_all_cons, lemma_kr_all_end, lemma_kr_all_find,
    lemma_kr_all_pre,
    lemma_kr_all_refl, lemma_kr_all_sym, lemma_kr_all_trans, lemma_kt_args_at, lemma_rperm_end,
    lemma_rperm_find, lemma_rfind_cols, rcols, rlacks_t, rfind_t, rperm, rtail, cols_rel, lemma_kall_via,
    lemma_kr_all_via, lemma_kt_refl, lemma_kt_sym, lemma_kt_args_all, lemma_rperm_refl, lemma_rperm_sym,
    erel, lemma_cols_at,
};

/// Statement A on its fragment (premise 6 of `UnifierMostGeneral`): when a substitution that
/// respects the store unifies the pair, the pair and the store are in the fragment, and the run
/// hit none of the limits and gaps below, the run is plain. `Gap::Left` is not a hypothesis:
/// every plain step keeps the fragment, so a run that starts inside it never leaves it.
pub open spec fn plain_on_fragment(s0: &Store, a: Typ, b: Typ, r: Run) -> bool {
    forall|sg: Subst|
        #![trigger respects(sg, s0)]
        respects(sg, s0) && unifies(sg, a, b) && in_fragment(s0, a, b) && r.gap@ != Gap::Limit
            && r.gap@ != Gap::Cycle && r.gap@ != Gap::Ordered && r.gap@ != Gap::Maybe && r.gap@
            != Gap::Mirror && r.gap@ != Gap::Open ==> r.plain
}

#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
pub fn unify_plain<O: Outside>(s: &mut Store, out: &mut O, a: &Ty, b: &Ty, fuel: u32) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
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
        r.plain && r.clean && mg_arm(&*old(s), typ_of(*a), typ_of(*b)) ==> mg_out(
            &*old(s),
            &*final(s),
            typ_of(*a),
            typ_of(*b),
        ),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> excused(r),
        plain_on_fragment(&*old(s), typ_of(*a), typ_of(*b), r),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 2nat,
{
    let ghost s0 = *s;
    proof {
        lemma_agree_self();
    }
    let ghost ea = out.assumed();
    if fuel == 0 {
        out.escape(s, a, b);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Limit) };
    }
    let ha = head(s, a);
    let hb = head(s, b);
    if matches!(ha, Head::Lost) || matches!(hb, Head::Lost) {
        out.escape(s, a, b);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Limit) };
    }
    let a_ref: &Ty = match &ha {
        Head::Shared(rc) => rc,
        _ => a,
    };
    let b_ref: &Ty = match &hb {
        Head::Shared(rc) => rc,
        _ => b,
    };
    proof {
        assert(res(&s0, typ_of(*a)) == Some(typ_of(*a_ref)));
        assert(res(&s0, typ_of(*b)) == Some(typ_of(*b_ref)));
        assert(typ_below(typ_of(*a_ref), s0.limit()));
        assert(typ_below(typ_of(*b_ref), s0.limit()));
    }
    let recv_a = is_receiver_head(s, a_ref);
    let recv_b = is_receiver_head(s, b_ref);
    if recv_a || recv_b {
        proof {
            assert(!frag_store(&s0));
        }
        out.escape(s, a, b);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
    }
    let swap = match (a_ref, b_ref) {
        (Ty::Var(x), Ty::Var(y)) => *x < *y,
        _ => false,
    };
    let p: &Ty = if swap { b_ref } else { a_ref };
    let q: &Ty = if swap { a_ref } else { b_ref };
    let ghost (tp, tq) = if swap { (typ_of(*b), typ_of(*a)) } else { (typ_of(*a), typ_of(*b)) };
    proof {
        assert(res(&s0, tp) == Some(typ_of(*p)));
        assert(res(&s0, tq) == Some(typ_of(*q)));
        assert(typ_below(typ_of(*p), s0.limit()));
        assert(typ_below(typ_of(*q), s0.limit()));
        lemma_good_refl(&s0);
        assert forall|sg: Subst| respects(sg, &s0) implies kall(
            apply(sg, tp),
            apply(sg, typ_of(*p)),
        ) && kall(apply(sg, tq), apply(sg, typ_of(*q))) by {
            lemma_apply_res(sg, &s0, tp, typ_of(*p));
            lemma_apply_res(sg, &s0, tq, typ_of(*q));
        }
    }
    match (p, q) {
        (Ty::Var(x), Ty::Var(y)) if *x == *y => {
            proof {
                assert(typ_of(*p) == typ_of(*q));
                lemma_sound_of_res_eq(&s0, tp, tq);
                if swap {
                    lemma_sound_sym(&s0, tp, tq);
                }
                lemma_gives_of_sound(&s0, ea, typ_of(*a), typ_of(*b));
                lemma_mg_refl(&s0, typ_of(*a), typ_of(*b));
            }
            return Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
        },
        _ => {},
    }
    let (x, t): (TypeVar, &Ty) = match p {
        Ty::Var(x) => (*x, q),
        _ => match q {
            Ty::Var(x) => (*x, p),
            _ => (0, p),
        },
    };
    let ghost var_first = *p is Var;
    let has_var = matches!(p, Ty::Var(_)) || matches!(q, Ty::Var(_));
    if has_var {
        proof {
            let tx = if var_first { tp } else { tq };
            let tt = if var_first { tq } else { tp };
            assert(res(&s0, tx) == Some(Typ::Var(x)));
            assert(res(&s0, tt) == Some(typ_of(*t)));
            lemma_res_stuck(&s0, tx, Typ::Var(x));
        }
        if !out.within_budget(s, t) {
            out.too_complex(s);
            return Run { clean: false, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
        }
        let mut work = OCCURS_WORK;
        if occurs_plain(s, x, false, t, OCCURS_DEPTH, &mut work) {
            out.escape(s, a, b);
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Cycle) };
        }
        proof {
            assert(occ_free(&s0, Tgt::Ty(x), typ_of(*t)));
            assert(*s == s0);
        }
        match s.kinds_of(&x) {
            Some(k) if k.scalar_only() && violates_scalar(t) => {
                proof {
                    let tx = if var_first { tp } else { tq };
                    let tt = if var_first { tq } else { tp };
                    assert(res(&s0, tx) == Some(Typ::Var(x)));
                    assert(res(&s0, tt) == Some(typ_of(*t)));
                    assert(tx == typ_of(*a) || tx == typ_of(*b));
                    assert(tt == typ_of(*a) || tt == typ_of(*b));
                }
                return refuse_scalar(s, out, a, b, x, t, k, matches!(p, Ty::Var(_)));
            },
            _ => {},
        }
        if let Ty::Record(row) | Ty::Variant(row) = t {
            let ko = s.kinds_of(&x);
            if let Some(k) = ko {
                let variant = matches!(t, Ty::Variant(_));
                proof {
                    let tx = if var_first { tp } else { tq };
                    let tt = if var_first { tq } else { tp };
                    assert(res(&s0, tx) == Some(Typ::Var(x)));
                    assert(res(&s0, tt) == Some(typ_of(*t)));
                    assert(typ_of(*t) == row_typ(variant, rw_of(*row)));
                    assert(tx == typ_of(*a) || tx == typ_of(*b));
                    assert(tt == typ_of(*a) || tt == typ_of(*b));
                    assert(frag_store(&s0) ==> k.fragment());
                }
                return bind_record(s, out, a, b, x, t, row, k, variant);
            }
        }
        proof {
            let tx = if var_first { tp } else { tq };
            let tt = if var_first { tq } else { tp };
            assert(res(&s0, tx) == Some(Typ::Var(x)));
            assert(res(&s0, tt) == Some(typ_of(*t)));
            assert(tx == typ_of(*a) || tx == typ_of(*b));
            assert(tt == typ_of(*a) || tt == typ_of(*b));
        }
        if let Some((q, l)) = float_join(s, x, t) {
            return bind_join(s, out, a, b, q, l);
        }
        proof {
            assert(bind_only(&s0, x, typ_of(*t)));
        }
        return bind_var(s, out, a, b, x, t);
    }
    match (p, q) {
        (Ty::Int, Ty::Int) | (Ty::Float, Ty::Float) | (Ty::Str, Ty::Str) | (Ty::Bool, Ty::Bool) | (
            Ty::Unit,
            Ty::Unit,
        ) => {
            proof {
                assert(typ_of(*p) == typ_of(*q));
                lemma_sound_of_res_eq(&s0, tp, tq);
                lemma_gives_of_sound(&s0, ea, typ_of(*a), typ_of(*b));
                lemma_mg_refl(&s0, typ_of(*a), typ_of(*b));
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
        (Ty::Foreign(x), Ty::Foreign(y)) if x == y => {
            proof {
                assert(typ_of(*p) == typ_of(*q));
                lemma_sound_of_res_eq(&s0, tp, tq);
                lemma_gives_of_sound(&s0, ea, typ_of(*a), typ_of(*b));
                lemma_mg_refl(&s0, typ_of(*a), typ_of(*b));
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
        (Ty::Func(xs, r), Ty::Func(ys, q2)) => {
            proof {
                assert(!swap);
            }
            unify_funcs(s, out, a, b, p, q, xs, r, ys, q2, fuel)
        },
        (Ty::Record(ra), Ty::Record(rb)) => {
            proof {
                assert(!swap);
            }
            unify_row_arm(s, out, a, b, p, q, ra, rb, false, fuel)
        },
        (Ty::Variant(ra), Ty::Variant(rb)) => {
            proof {
                assert(!swap);
            }
            unify_row_arm(s, out, a, b, p, q, ra, rb, true, fuel)
        },
        (Ty::Rec(..), _) | (_, Ty::Rec(..)) => {
            proof {
                assert(!swap);
                if fin(&s0) {
                    if p is Rec {
                        lemma_xf_head(&s0, tp, typ_of(*p));
                    } else {
                        lemma_xf_head(&s0, tq, typ_of(*q));
                    }
                }
            }
            unify_rec(s, out, a, b, p, q, fuel)
        },
        _ => {
            proof {
                assert(!(p is Record && q is Record));
                assert(!(p is Variant && q is Variant));
                assert(!outside(*p) && !outside(*q));
            }
            out.clash(s, p, q);
            proof {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(sg, tp, tq) by {
                    lemma_clash(sg, *p, *q);
                    lemma_kall_via(
                        apply(sg, tp),
                        apply(sg, tq),
                        apply(sg, typ_of(*p)),
                        apply(sg, typ_of(*q)),
                    );
                }
            }
            Run { clean: false, plain: true, refuted: true, unclaimed: false, gap: Ghost(Gap::None) }
        },
    }
}

/// Rocq's `typ_Arrow` takes one argument; a function of several arguments reads as the arrows
/// folded right, and one with none as an arrow from `Unit`.
pub open spec fn curry(args: Seq<Typ>, r: Typ) -> Typ
    decreases args.len(),
{
    if args.len() == 0 {
        Typ::Func(seq![Typ::Unit], Box::new(r))
    } else if args.len() == 1 {
        Typ::Func(seq![args[0]], Box::new(r))
    } else {
        Typ::Func(seq![args[0]], Box::new(curry(args.drop_first(), r)))
    }
}

/// Rocq's `teq` on the plain fragment. Without `mu`, rows and `teq_swap`, its syntax-directed
/// rules (`teq_int`, `teq_float`, `teq_bool`, `teq_string`, `teq_arrow`, and reflexivity on
/// variables) hold exactly between types that are the same, once functions are curried (`curry`).
pub open spec fn teq(u: Typ, v: Typ) -> bool {
    u == v
}

} // verus!
