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
mod funcs;
#[cfg(verus_keep_ghost)]
mod good;
mod kinds;
mod lacks;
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

/// `t` reads as the finite type `u`, to `n` levels of constructors, under the substitution.
pub open spec fn reads(s: &Store, t: Typ, u: Typ, n: nat) -> bool
    decreases n, 1nat,
{
    match res(s, t) {
        Some(Typ::Func(xs, r)) => match u {
            Typ::Func(us, ur) => n > 0 && reads_args(s, xs, us, (n - 1) as nat) && reads(
                s,
                *r,
                *ur,
                (n - 1) as nat,
            ),
            _ => false,
        },
        Some(Typ::Record(ra)) => match u {
            Typ::Record(ua) => n > 0 && reads_rw(s, ra, ua, (n - 1) as nat),
            _ => false,
        },
        Some(Typ::Variant(ra)) => match u {
            Typ::Variant(ua) => n > 0 && reads_rw(s, ra, ua, (n - 1) as nat),
            _ => false,
        },
        Some(rb) => u == rb,
        None => false,
    }
}

/// The row, read through the substitution of row variables, reads as `ua`, entry by entry,
/// to `n` levels (each entry takes one); a row that is not an extension reads as itself.
pub open spec fn reads_rw(s: &Store, ra: Rw, ua: Rw, n: nat) -> bool
    decreases n, 2nat,
{
    match rres(s, ra) {
        Some(Rw::Ext(l1, t, f1, r1)) => match ua {
            Rw::Ext(l2, u, f2, r2) => {
                n > 0 && l1 == l2 && reads(s, *t, *u, (n - 1) as nat) && reads(
                    s,
                    *f1,
                    *f2,
                    (n - 1) as nat,
                ) && reads_rw(s, *r1, *r2, (n - 1) as nat)
            },
            _ => false,
        },
        Some(Rw::Maybe(l1, p1, t, f1, r1)) => match ua {
            Rw::Maybe(l2, p2, u, f2, r2) => {
                n > 0 && l1 == l2 && reads(s, *p1, *p2, (n - 1) as nat) && reads(
                    s,
                    *t,
                    *u,
                    (n - 1) as nat,
                ) && reads(s, *f1, *f2, (n - 1) as nat) && reads_rw(s, *r1, *r2, (n - 1) as nat)
            },
            _ => false,
        },
        Some(h) => ua == h,
        None => false,
    }
}

pub open spec fn reads_args(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat) -> bool
    decreases n, 2nat, xs.len(),
{
    if xs.len() != us.len() {
        false
    } else if xs.len() == 0 {
        true
    } else {
        reads(s, xs[0], us[0], n) && reads_args(s, xs.drop_first(), us.drop_first(), n)
    }
}

/// `u` is `t` with the store's bindings applied, read to some depth (`t`'s finite reading).
pub open spec fn is_full(s: &Store, t: Typ, u: Typ) -> bool {
    exists|n: nat| reads(s, t, u, n)
}

/// The same for a row.
pub open spec fn is_full_rw(s: &Store, r: Rw, u: Rw) -> bool {
    exists|n: nat| reads_rw(s, r, u, n)
}

/// `t` with every binding of the store applied, the type Coq's W hands to `unify_tD`. The premises
/// `ps_a`, `ld_t`, `af_t` and `rows_agree` are asked of it, not of `t`: none of them passes from a
/// variable to what the store binds it to (`example_rows_agree_not_through_binding`). It is
/// meaningful when `fin(s)`, which gives `t` a reading (`lemma_full_reads`); its parts are the
/// `full` of the parts of `t` (`lemma_full_func`, `lemma_full_record`, `lemma_full_rw_ext`).
pub open spec fn full(s: &Store, t: Typ) -> Typ {
    choose|u: Typ| is_full(s, t, u)
}

/// `full` of a row.
pub open spec fn full_rw(s: &Store, r: Rw) -> Rw {
    choose|u: Rw| is_full_rw(s, r, u)
}

proof fn lemma_reads_unique(s: &Store, t: Typ, u: Typ, n: nat, v: Typ, m: nat)
    requires
        reads(s, t, u, n),
        reads(s, t, v, m),
    ensures
        u == v,
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    match res(s, t) {
        Some(Typ::Func(xs, r)) => {
            if let (Typ::Func(us, ur), Typ::Func(vs, vr)) = (u, v) {
                lemma_reads_args_unique(s, xs, us, (n - 1) as nat, vs, (m - 1) as nat);
                lemma_reads_unique(s, *r, *ur, (n - 1) as nat, *vr, (m - 1) as nat);
            }
        },
        Some(Typ::Record(ra)) => {
            if let (Typ::Record(ua), Typ::Record(va)) = (u, v) {
                lemma_reads_rw_unique(s, ra, ua, (n - 1) as nat, va, (m - 1) as nat);
            }
        },
        Some(Typ::Variant(ra)) => {
            if let (Typ::Variant(ua), Typ::Variant(va)) = (u, v) {
                lemma_reads_rw_unique(s, ra, ua, (n - 1) as nat, va, (m - 1) as nat);
            }
        },
        _ => {},
    }
}

proof fn lemma_reads_rw_unique(s: &Store, ra: Rw, ua: Rw, n: nat, va: Rw, m: nat)
    requires
        reads_rw(s, ra, ua, n),
        reads_rw(s, ra, va, m),
    ensures
        ua == va,
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    match rres(s, ra) {
        Some(Rw::Ext(l1, t, f1, r1)) => {
            if let (Rw::Ext(_, u, f2, r2), Rw::Ext(_, v, f3, r3)) = (ua, va) {
                lemma_reads_unique(s, *t, *u, (n - 1) as nat, *v, (m - 1) as nat);
                lemma_reads_unique(s, *f1, *f2, (n - 1) as nat, *f3, (m - 1) as nat);
                lemma_reads_rw_unique(s, *r1, *r2, (n - 1) as nat, *r3, (m - 1) as nat);
            }
        },
        Some(Rw::Maybe(l1, p1, t, f1, r1)) => {
            if let (Rw::Maybe(_, p2, u, f2, r2), Rw::Maybe(_, p3, v, f3, r3)) = (ua, va) {
                lemma_reads_unique(s, *p1, *p2, (n - 1) as nat, *p3, (m - 1) as nat);
                lemma_reads_unique(s, *t, *u, (n - 1) as nat, *v, (m - 1) as nat);
                lemma_reads_unique(s, *f1, *f2, (n - 1) as nat, *f3, (m - 1) as nat);
                lemma_reads_rw_unique(s, *r1, *r2, (n - 1) as nat, *r3, (m - 1) as nat);
            }
        },
        _ => {},
    }
}

proof fn lemma_reads_args_unique(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, vs: Seq<Typ>, m: nat)
    requires
        reads_args(s, xs, us, n),
        reads_args(s, xs, vs, m),
    ensures
        us == vs,
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        lemma_reads_unique(s, xs[0], us[0], n, vs[0], m);
        lemma_reads_args_unique(
            s,
            xs.drop_first(),
            us.drop_first(),
            n,
            vs.drop_first(),
            m,
        );
        assert forall|i: int| 0 <= i < us.len() implies us[i] == vs[i] by {
            if i > 0 {
                assert(us.drop_first()[i - 1] == vs.drop_first()[i - 1]);
            }
        }
        assert(us =~= vs);
    }
}

/// A reading of `t` is `full(s, t)`.
proof fn lemma_full_is(s: &Store, t: Typ, u: Typ, n: nat)
    requires
        reads(s, t, u, n),
    ensures
        full(s, t) == u,
{
    assert(is_full(s, t, u));
    let w = full(s, t);
    let m = choose|m: nat| reads(s, t, w, m);
    lemma_reads_unique(s, t, w, m, u, n);
}

proof fn lemma_full_rw_is(s: &Store, r: Rw, u: Rw, n: nat)
    requires
        reads_rw(s, r, u, n),
    ensures
        full_rw(s, r) == u,
{
    assert(is_full_rw(s, r, u));
    let w = full_rw(s, r);
    let m = choose|m: nat| reads_rw(s, r, w, m);
    lemma_reads_rw_unique(s, r, w, m, u, n);
}

/// In a finite store `t` has a reading, and `full(s, t)` is it.
proof fn lemma_full_reads(s: &Store, t: Typ)
    requires
        fin(s),
    ensures
        exists|n: nat| reads(s, t, full(s, t), n),
{
    assert(has_reading(s, t));
    let (n, u) = choose|n: nat, u: Typ| reads(s, t, u, n);
    assert(is_full(s, t, u));
}

/// A chain of bindings from a type below `lim` stays below it: the store binds only variables it
/// has made, to types over them (`Store::lemma_bound_below`).
proof fn lemma_res_k_below(s: &Store, t: Typ, k: nat, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        typ_below(t, lim),
    ensures
        typ_below(res_k(s, t, k), lim),
    decreases k,
{
    if k > 0 {
        if let Typ::Var(v) = t {
            if let Some(u) = bound(s, v) {
                s.lemma_bound_below(v);
                lemma_typ_below_mono(u, s.limit(), lim);
                lemma_res_k_below(s, u, (k - 1) as nat, lim);
            }
        }
    }
}

proof fn lemma_rres_k_below(s: &Store, r: Rw, k: nat, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        rw_below(r, lim),
    ensures
        rw_below(rres_k(s, r, k), lim),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                s.lemma_bound_below(v);
                lemma_rw_below_mono(u, s.limit(), lim);
                lemma_rres_k_below(s, u, (k - 1) as nat, lim);
            }
        }
    }
}

proof fn lemma_res_below(s: &Store, t: Typ, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        typ_below(t, lim),
        res(s, t) is Some,
    ensures
        typ_below(res(s, t)->Some_0, lim),
{
    lemma_res_k_below(s, t, choose|k: nat| settles(s, t, k), lim);
}

proof fn lemma_rres_below(s: &Store, r: Rw, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        rw_below(r, lim),
        rres(s, r) is Some,
    ensures
        rw_below(rres(s, r)->Some_0, lim),
{
    lemma_rres_k_below(s, r, choose|k: nat| rsettles(s, r, k), lim);
}

proof fn lemma_reads_below(s: &Store, t: Typ, u: Typ, n: nat, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        typ_below(t, lim),
        reads(s, t, u, n),
    ensures
        typ_below(u, lim),
    decreases n, 1nat,
{
    lemma_res_below(s, t, lim);
    match res(s, t) {
        Some(Typ::Func(xs, r)) => {
            if let Typ::Func(us, ur) = u {
                lemma_reads_args_below(s, xs, us, (n - 1) as nat, lim);
                lemma_reads_below(s, *r, *ur, (n - 1) as nat, lim);
            }
        },
        Some(Typ::Record(ra)) => {
            if let Typ::Record(ua) = u {
                lemma_reads_rw_below(s, ra, ua, (n - 1) as nat, lim);
            }
        },
        Some(Typ::Variant(ra)) => {
            if let Typ::Variant(ua) = u {
                lemma_reads_rw_below(s, ra, ua, (n - 1) as nat, lim);
            }
        },
        _ => {},
    }
}

proof fn lemma_reads_rw_below(s: &Store, ra: Rw, ua: Rw, n: nat, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        rw_below(ra, lim),
        reads_rw(s, ra, ua, n),
    ensures
        rw_below(ua, lim),
    decreases n, 2nat,
{
    lemma_rres_below(s, ra, lim);
    match rres(s, ra) {
        Some(Rw::Ext(_, t, f1, r1)) => {
            if let Rw::Ext(_, u, f2, r2) = ua {
                lemma_reads_below(s, *t, *u, (n - 1) as nat, lim);
                lemma_reads_below(s, *f1, *f2, (n - 1) as nat, lim);
                lemma_reads_rw_below(s, *r1, *r2, (n - 1) as nat, lim);
            }
        },
        Some(Rw::Maybe(_, p1, t, f1, r1)) => {
            if let Rw::Maybe(_, p2, u, f2, r2) = ua {
                lemma_reads_below(s, *p1, *p2, (n - 1) as nat, lim);
                lemma_reads_below(s, *t, *u, (n - 1) as nat, lim);
                lemma_reads_below(s, *f1, *f2, (n - 1) as nat, lim);
                lemma_reads_rw_below(s, *r1, *r2, (n - 1) as nat, lim);
            }
        },
        _ => {},
    }
}

proof fn lemma_reads_args_below(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, lim: int)
    requires
        s.wf(),
        s.limit() <= lim,
        forall|i: int| 0 <= i < xs.len() ==> typ_below(#[trigger] xs[i], lim),
        reads_args(s, xs, us, n),
    ensures
        forall|i: int| 0 <= i < us.len() ==> typ_below(#[trigger] us[i], lim),
    decreases n, 2nat, xs.len(),
{
    if xs.len() > 0 {
        lemma_reads_below(s, xs[0], us[0], n, lim);
        assert forall|i: int| 0 <= i < xs.len() - 1 implies typ_below(
            #[trigger] xs.drop_first()[i],
            lim,
        ) by {
            assert(xs.drop_first()[i] == xs[i + 1]);
        }
        lemma_reads_args_below(s, xs.drop_first(), us.drop_first(), n, lim);
        assert forall|i: int| 0 <= i < us.len() implies typ_below(#[trigger] us[i], lim) by {
            if i > 0 {
                assert(us[i] == us.drop_first()[i - 1]);
            }
        }
    }
}

/// `full` stays below a limit the store's variables are below.
pub proof fn lemma_full_below(s: &Store, t: Typ, lim: int)
    requires
        s.wf(),
        fin(s),
        s.limit() <= lim,
        typ_below(t, lim),
    ensures
        typ_below(full(s, t), lim),
{
    lemma_full_reads(s, t);
    lemma_reads_below(s, t, full(s, t), choose|n: nat| reads(s, t, full(s, t), n), lim);
}

pub proof fn lemma_full_rw_below(s: &Store, r: Rw, lim: int)
    requires
        s.wf(),
        rw_fin(s, r),
        s.limit() <= lim,
        rw_below(r, lim),
    ensures
        rw_below(full_rw(s, r), lim),
{
    let u = choose|u: Rw| is_full_rw(s, r, u);
    let n = choose|n: nat| reads_rw(s, r, u, n);
    lemma_full_rw_is(s, r, u, n);
    lemma_reads_rw_below(s, r, u, n, lim);
}

/// What the old variables of a call read as after it is below the store's limit, the `lim1` that
/// `lemma_carries_trans` asks of the next call.
pub proof fn lemma_full_vars_below(s0: &Store, s1: &Store, lim: int, lim1: int)
    requires
        s1.wf(),
        fin(s1),
        lim <= s1.limit(),
        s1.limit() <= lim1,
    ensures
        forall|v: u32|
            #![trigger full(s1, Typ::Var(v))]
            v < lim && bound(s0, v) is None ==> typ_below(full(s1, Typ::Var(v)), lim1),
        forall|w: u32|
            #![trigger full_rw(s1, Rw::Var(w))]
            w < lim && rbound(s0, w) is None ==> rw_below(full_rw(s1, Rw::Var(w)), lim1),
{
    assert forall|v: u32|
        #![trigger full(s1, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies typ_below(full(s1, Typ::Var(v)), lim1) by {
        lemma_full_below(s1, Typ::Var(v), lim1);
    }
    assert forall|w: u32|
        #![trigger full_rw(s1, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies rw_below(full_rw(s1, Rw::Var(w)), lim1) by {
        let t = Typ::Record(Rw::Var(w));
        lemma_res_of_stuck(s1, t);
        lemma_row_fin(s1, t);
        lemma_full_rw_below(s1, Rw::Var(w), lim1);
    }
}

/// Every variable `apply` reads in `t` is one the store leaves free.
pub open spec fn free_t(s: &Store, t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => bound(s, v) is None,
        Typ::Func(xs, r) => (forall|i: int| 0 <= i < xs.len() ==> free_t(s, #[trigger] xs[i]))
            && free_t(s, *r),
        Typ::Record(r) | Typ::Variant(r) => free_rw(s, r),
        _ => true,
    }
}

pub open spec fn free_rw(s: &Store, r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, f, rest) => free_t(s, *t) && free_t(s, *f) && free_rw(s, *rest),
        Rw::Maybe(_, p, t, f, rest) => free_t(s, *p) && free_t(s, *t) && free_t(s, *f) && free_rw(
            s,
            *rest,
        ),
        Rw::Var(w) => rbound(s, w) is None,
        Rw::Empty => true,
    }
}

/// A reading leaves no bound variable behind.
proof fn lemma_reads_free(s: &Store, t: Typ, u: Typ, n: nat)
    requires
        reads(s, t, u, n),
    ensures
        free_t(s, u),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let h = res(s, t)->Some_0;
    lemma_res_stuck(s, t, h);
    match (h, u) {
        (Typ::Func(xs, r), Typ::Func(us, ur)) => {
            assert forall|i: int| 0 <= i < us.len() implies free_t(s, #[trigger] us[i]) by {
                lemma_reads_args_free(s, xs, us, (n - 1) as nat, i);
            }
            lemma_reads_free(s, *r, *ur, (n - 1) as nat);
        },
        (Typ::Record(ra), Typ::Record(ua)) => {
            lemma_reads_rw_free(s, ra, ua, (n - 1) as nat);
        },
        (Typ::Variant(ra), Typ::Variant(ua)) => {
            lemma_reads_rw_free(s, ra, ua, (n - 1) as nat);
        },
        _ => {},
    }
}

proof fn lemma_reads_args_free(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, i: int)
    requires
        reads_args(s, xs, us, n),
        0 <= i < us.len(),
    ensures
        free_t(s, us[i]),
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if i == 0 {
        lemma_reads_free(s, xs[0], us[0], n);
    } else {
        lemma_reads_args_free(s, xs.drop_first(), us.drop_first(), n, i - 1);
    }
}

proof fn lemma_reads_rw_free(s: &Store, r: Rw, u: Rw, n: nat)
    requires
        reads_rw(s, r, u, n),
    ensures
        free_rw(s, u),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, r)->Some_0;
    lemma_rres_stuck(s, r, h);
    match (h, u) {
        (Rw::Ext(_, t, f, r1), Rw::Ext(_, ut, uf, ur)) => {
            lemma_reads_free(s, *t, *ut, (n - 1) as nat);
            lemma_reads_free(s, *f, *uf, (n - 1) as nat);
            lemma_reads_rw_free(s, *r1, *ur, (n - 1) as nat);
        },
        (Rw::Maybe(_, p, t, f, r1), Rw::Maybe(_, up, ut, uf, ur)) => {
            lemma_reads_free(s, *p, *up, (n - 1) as nat);
            lemma_reads_free(s, *t, *ut, (n - 1) as nat);
            lemma_reads_free(s, *f, *uf, (n - 1) as nat);
            lemma_reads_rw_free(s, *r1, *ur, (n - 1) as nat);
        },
        _ => {},
    }
}

/// `full(s, t)` leaves no bound variable behind.
pub proof fn lemma_full_free(s: &Store, t: Typ)
    requires
        fin(s),
    ensures
        free_t(s, full(s, t)),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    lemma_reads_free(s, t, full(s, t), n);
}

/// A type with no bound variable reads as itself.
proof fn lemma_reads_free_self(s: &Store, u: Typ, w: Typ, n: nat)
    requires
        reads(s, u, w, n),
        free_t(s, u),
    ensures
        w == u,
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    lemma_res_of_stuck(s, u);
    match (u, w) {
        (Typ::Func(xs, r), Typ::Func(ws, wr)) => {
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] ws[i] == xs[i] by {
                lemma_reads_args_free_self(s, xs, ws, (n - 1) as nat, i);
            }
            lemma_reads_free_self(s, *r, *wr, (n - 1) as nat);
            assert(ws =~= xs);
        },
        (Typ::Record(ra), Typ::Record(wa)) => {
            lemma_reads_rw_free_self(s, ra, wa, (n - 1) as nat);
        },
        (Typ::Variant(ra), Typ::Variant(wa)) => {
            lemma_reads_rw_free_self(s, ra, wa, (n - 1) as nat);
        },
        _ => {},
    }
}

proof fn lemma_reads_args_free_self(s: &Store, xs: Seq<Typ>, ws: Seq<Typ>, n: nat, i: int)
    requires
        reads_args(s, xs, ws, n),
        forall|j: int| 0 <= j < xs.len() ==> free_t(s, #[trigger] xs[j]),
        0 <= i < xs.len(),
    ensures
        ws.len() == xs.len(),
        ws[i] == xs[i],
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if i == 0 {
        lemma_reads_free_self(s, xs[0], ws[0], n);
    } else {
        assert(free_t(s, xs[i]));
        assert(xs.drop_first()[i - 1] == xs[i]);
        lemma_reads_args_free_self(s, xs.drop_first(), ws.drop_first(), n, i - 1);
    }
}

proof fn lemma_reads_rw_free_self(s: &Store, r: Rw, w: Rw, n: nat)
    requires
        reads_rw(s, r, w, n),
        free_rw(s, r),
    ensures
        w == r,
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    lemma_rres_of_stuck(s, r);
    match (r, w) {
        (Rw::Ext(_, t, f, r1), Rw::Ext(_, wt, wf, wr)) => {
            lemma_reads_free_self(s, *t, *wt, (n - 1) as nat);
            lemma_reads_free_self(s, *f, *wf, (n - 1) as nat);
            lemma_reads_rw_free_self(s, *r1, *wr, (n - 1) as nat);
        },
        (Rw::Maybe(_, p, t, f, r1), Rw::Maybe(_, wp, wt, wf, wr)) => {
            lemma_reads_free_self(s, *p, *wp, (n - 1) as nat);
            lemma_reads_free_self(s, *t, *wt, (n - 1) as nat);
            lemma_reads_free_self(s, *f, *wf, (n - 1) as nat);
            lemma_reads_rw_free_self(s, *r1, *wr, (n - 1) as nat);
        },
        _ => {},
    }
}

/// A type with no bound variable is its own `full`.
pub proof fn lemma_full_self(s: &Store, u: Typ)
    requires
        fin(s),
        free_t(s, u),
    ensures
        full(s, u) == u,
{
    lemma_full_reads(s, u);
    let n = choose|n: nat| reads(s, u, full(s, u), n);
    lemma_reads_free_self(s, u, full(s, u), n);
}

/// Two rows that start with entries of one label and one presence are related when their rests
/// are, and, unless the presence is `Bool`, their fields and flags.
proof fn lemma_kr_all_cons_maybe(
    l: Seq<char>,
    p: Typ,
    t1: Typ,
    m1: Typ,
    r1: Rw,
    t2: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        kr_all(r1, r2),
        p == Typ::Bool || (kall(t1, t2) && kall(m1, m2)),
    ensures
        kr_all(
            Rw::Maybe(l, Box::new(p), Box::new(t1), Box::new(m1), Box::new(r1)),
            Rw::Maybe(l, Box::new(p), Box::new(t2), Box::new(m2), Box::new(r2)),
        ),
{
    assert forall|n: nat|
        #[trigger] rperm(
            kt_eq(n),
            Rw::Maybe(l, Box::new(p), Box::new(t1), Box::new(m1), Box::new(r1)),
            Rw::Maybe(l, Box::new(p), Box::new(t2), Box::new(m2), Box::new(r2)),
        ) by {
        assert(rperm(kt_eq(n), r1, r2));
        if p != Typ::Bool {
            assert(kt(n, t1, t2));
            assert(kt(n, m1, m2));
        }
        lemma_rperm_cons_maybe(kt_eq(n), l, p, t1, m1, r1, t2, m2, r2);
    }
}

/// Under a substitution that respects the store, a type and its reading have images equal up to
/// `req`, when the reading's presences are `Unit` or `Bool` under it and its flags are leaves: a
/// presence `kall`-equal to `Unit` or `Bool` is that presence, which `rcols` compares by `==`.
proof fn lemma_apply_reads(sg: Subst, s: &Store, t: Typ, u: Typ, n: nat)
    requires
        respects(sg, s),
        reads(s, t, u, n),
        ps_a(sg, u),
        flags_leaf(u),
    ensures
        kall(apply(sg, t), apply(sg, u)),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let h = res(s, t)->Some_0;
    lemma_apply_res(sg, s, t, h);
    match (h, u) {
        (Typ::Func(xs, r), Typ::Func(us, ur)) => {
            lemma_ps_func(sg, us, *ur);
            let (ah, au) = (apply(sg, h), apply(sg, u));
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kall(
                ah->Func_0[i],
                au->Func_0[i],
            ) by {
                lemma_reads_args_apply(sg, s, xs, us, (n - 1) as nat, i);
            }
            lemma_reads_args_apply(sg, s, xs, us, (n - 1) as nat, 0);
            lemma_apply_reads(sg, s, *r, *ur, (n - 1) as nat);
            lemma_kall_func(ah->Func_0, *ah->Func_1, au->Func_0, *au->Func_1);
            lemma_kall_trans(apply(sg, t), ah, au);
        },
        (Typ::Record(ra), Typ::Record(ua)) => {
            lemma_apply_reads_rw(sg, s, ra, ua, (n - 1) as nat);
            lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, ua));
            lemma_kall_trans(apply(sg, t), apply(sg, h), apply(sg, u));
        },
        (Typ::Variant(ra), Typ::Variant(ua)) => {
            lemma_apply_reads_rw(sg, s, ra, ua, (n - 1) as nat);
            lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, ua));
            lemma_kall_trans(apply(sg, t), apply(sg, h), apply(sg, u));
        },
        _ => {},
    }
}

proof fn lemma_reads_args_apply(sg: Subst, s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat, i: int)
    requires
        respects(sg, s),
        reads_args(s, xs, us, n),
        forall|j: int| 0 <= j < us.len() ==> ps_a(sg, #[trigger] us[j]),
        forall|j: int| 0 <= j < us.len() ==> flags_leaf(#[trigger] us[j]),
        0 <= i,
    ensures
        xs.len() == us.len(),
        i < xs.len() ==> kall(apply(sg, xs[i]), apply(sg, us[i])),
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        assert(ps_a(sg, us[0]) && flags_leaf(us[0]));
        if i == 0 {
            lemma_apply_reads(sg, s, xs[0], us[0], n);
        } else if i < xs.len() {
            assert forall|j: int| 0 <= j < us.drop_first().len() implies ps_a(
                sg,
                #[trigger] us.drop_first()[j],
            ) && flags_leaf(us.drop_first()[j]) by {
                assert(us.drop_first()[j] == us[j + 1]);
            }
            lemma_reads_args_apply(sg, s, xs.drop_first(), us.drop_first(), n, i - 1);
        } else {
            lemma_reads_args_apply(sg, s, xs.drop_first(), us.drop_first(), n, 0);
        }
    }
}

proof fn lemma_apply_reads_rw(sg: Subst, s: &Store, r: Rw, u: Rw, n: nat)
    requires
        respects(sg, s),
        reads_rw(s, r, u, n),
        psr_a(sg, u),
        flags_leaf_rw(u),
    ensures
        kr_all(apply_rw(sg, r), apply_rw(sg, u)),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, r)->Some_0;
    lemma_apply_rres(sg, s, r, h);
    match (h, u) {
        (Rw::Ext(l, t, f, r1), Rw::Ext(_, ut, uf, ur)) => {
            lemma_apply_reads(sg, s, *t, *ut, (n - 1) as nat);
            lemma_apply_reads(sg, s, *f, *uf, (n - 1) as nat);
            lemma_apply_reads_rw(sg, s, *r1, *ur, (n - 1) as nat);
            lemma_kr_all_cons(
                l,
                apply(sg, *t),
                apply(sg, *f),
                apply_rw(sg, *r1),
                apply(sg, *ut),
                apply(sg, *uf),
                apply_rw(sg, *ur),
            );
            lemma_kr_all_trans(apply_rw(sg, r), apply_rw(sg, h), apply_rw(sg, u));
        },
        (Rw::Maybe(l, p, t, f, r1), Rw::Maybe(_, up, ut, uf, ur)) => {
            lemma_apply_reads(sg, s, *p, *up, (n - 1) as nat);
            lemma_kall_sym(apply(sg, *p), apply(sg, *up));
            lemma_kall_pres(apply(sg, *up), apply(sg, *p));
            let pp = apply(sg, *up);
            if pp != Typ::Bool {
                lemma_apply_reads(sg, s, *t, *ut, (n - 1) as nat);
                lemma_apply_reads(sg, s, *f, *uf, (n - 1) as nat);
            }
            lemma_apply_reads_rw(sg, s, *r1, *ur, (n - 1) as nat);
            lemma_kr_all_cons_maybe(
                l,
                pp,
                apply(sg, *t),
                apply(sg, *f),
                apply_rw(sg, *r1),
                apply(sg, *ut),
                apply(sg, *uf),
                apply_rw(sg, *ur),
            );
            lemma_kr_all_trans(apply_rw(sg, r), apply_rw(sg, h), apply_rw(sg, u));
        },
        _ => {},
    }
}

/// `apply(sg, t)` and `apply(sg, full(s, t))` are equal up to `req` when `sg` respects the store,
/// under the presence and flag conditions of `lemma_apply_reads`.
pub proof fn lemma_apply_full(sg: Subst, s: &Store, t: Typ)
    requires
        fin(s),
        respects(sg, s),
        ps_a(sg, full(s, t)),
        flags_leaf(full(s, t)),
    ensures
        kall(apply(sg, t), apply(sg, full(s, t))),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    lemma_apply_reads(sg, s, t, full(s, t), n);
}

/// What a bind of `x` to `tt` carries, with the substitution unchanged: `x` now reads as what
/// `tt` read as (the occurs check keeps `x` out of it), so its premises are those of `tt`'s side;
/// every other old variable `s0` left free is still free. `tt`'s side reads by `x`'s sort.
pub proof fn lemma_carries_bind(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    sg: Subst,
    lim: int,
    x: u32,
    tt: Typ,
)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        respects(sg, s),
        prem_one(s0, sg, tt),
        fd_var(fs, fs, x, full(s0, tt)),
        flags_leaf(full(s0, tt)),
    ensures
        carries(s0, s, fs, fs, sg, sg, lim),
{
    lemma_fd_bind(s0, s, fs, lim, x, tt);
    let u = full(s0, tt);
    lemma_full_reads(s0, tt);
    let n = choose|n: nat| reads(s0, tt, u, n);
    assert(leaf_free(u, Tgt::Ty(x)));
    lemma_reads_bind(s0, s, Tgt::Ty(x), tt, u, n);
    lemma_full_is(s, tt, u, n);
    lemma_res_step(s, x, tt);
    lemma_full_res_eq(s, Typ::Var(x), tt);
    lemma_ld_mono(s0, s, sg, u);
    assert forall|v: u32|
        #![trigger full(s, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies {
        &&& kall((sg.ty)(v), apply(sg, full(s, Typ::Var(v))))
        &&& ps_a(sg, full(s, Typ::Var(v)))
        &&& ld_t(s, sg, full(s, Typ::Var(v)))
        &&& af_t(sg, full(s, Typ::Var(v)))
    } by {
        if v == x {
            assert(kall((sg.ty)(x), apply(sg, tt)));
            lemma_apply_full(sg, s, tt);
            lemma_kall_trans((sg.ty)(x), apply(sg, tt), apply(sg, u));
        } else {
            assert(leaf_free(Typ::Var(v), Tgt::Ty(x)));
            assert(bound(s, v) == bound(s0, v));
            lemma_full_leaf(s, Typ::Var(v));
            lemma_kall_refl((sg.ty)(v));
        }
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies {
        &&& kr_all((sg.row)(w), apply_rw(sg, full_rw(s, Rw::Var(w))))
        &&& psr_a(sg, full_rw(s, Rw::Var(w)))
        &&& ldr_d(s, sg, full_rw(s, Rw::Var(w)))
        &&& afr_t(sg, full_rw(s, Rw::Var(w)))
    } by {
        assert(leaf_free_rw(Rw::Var(w), Tgt::Ty(x)));
        assert(rbound(s, w) == rbound(s0, w));
        lemma_full_rw_leaf(s, Rw::Var(w));
        lemma_kr_all_refl((sg.row)(w));
    }
    assert forall|w: u32, l: Seq<char>|
        #![trigger s0.lacks_at(w, u32::MAX, l)]
        w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l) implies rl_d(
        s,
        full_rw(s, Rw::Var(w)),
        l,
    ) by {
        assert(leaf_free_rw(Rw::Var(w), Tgt::Ty(x)));
        assert(rbound(s, w) == rbound(s0, w));
        lemma_full_rw_leaf(s, Rw::Var(w));
        assert(s.lacks_at(w, u32::MAX, l));
    }
}

/// A call can give an old type a flag that is not a leaf, so `flags_leaf(full(s0, x))` does not
/// carry to `full(s, x)`. Nothing keeps a variable that stands in a flag position out of a type
/// position: `unify_plain` on `f ~ () -> Int` takes its bind arm (no kinds, the occurs check
/// passes) and binds `f` to the function, and the record `{l^f: Int}`, flag `f`, then reads with
/// the function as its flag. `ps_a`, `ld_t`, `af_t`, `rows_agree` and `rows_nodup` do not read a
/// flag, so none of them rules this out; the flag discipline does (`fd_t`): `f` cannot be both a
/// flag variable and a variable at a type. `bind_record` binds a variable to a record the same
/// way; `unify_flag`, `unify_pres` and `absent_pres` bind only to a leaf, and a row binding binds
/// no type variable.
proof fn example_flag_bound_off_leaf(s0: &Store, s: &Store, f: u32)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Ty(f), Typ::Func(Seq::empty(), Box::new(Typ::Int)), Rw::Empty),
    ensures
        ({
            let fun = Typ::Func(Seq::empty(), Box::new(Typ::Int));
            let x = Typ::Record(
                Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Var(f)), Box::new(Rw::Empty)),
            );
            &&& full(s0, x) == x
            &&& flags_leaf(full(s0, x))
            &&& full(s, x) == Typ::Record(
                Rw::Ext("l"@, Box::new(Typ::Int), Box::new(fun), Box::new(Rw::Empty)),
            )
            &&& !flags_leaf(full(s, x))
        }),
{
    let fun = Typ::Func(Seq::empty(), Box::new(Typ::Int));
    let ra = Rw::Ext("l"@, Box::new(Typ::Int), Box::new(Typ::Var(f)), Box::new(Rw::Empty));
    let x = Typ::Record(ra);
    assert(free_t(s0, Typ::Var(f)));
    assert(free_t(s0, Typ::Int));
    assert(free_rw(s0, Rw::Empty));
    assert(free_rw(s0, ra));
    lemma_full_self(s0, x);
    lemma_res_of_stuck(s, x);
    lemma_full_record(s, x, ra);
    lemma_row_fin(s, x);
    lemma_rres_of_stuck(s, ra);
    lemma_full_rw_ext(s, ra, "l"@, Typ::Int, Typ::Var(f), Rw::Empty);
    lemma_full_self(s, Typ::Int);
    lemma_res_step(s, f, fun);
    lemma_full_res_eq(s, Typ::Var(f), fun);
    assert(free_t(s, Typ::Int));
    assert(free_t(s, fun));
    lemma_full_self(s, fun);
    lemma_rres_of_stuck(s, Rw::Empty);
    lemma_full_rw_leaf(s, Rw::Empty);
    assert(full_rw(s, ra) == Rw::Ext("l"@, Box::new(Typ::Int), Box::new(fun), Box::new(Rw::Empty)));
    assert(flags_leaf(Typ::Int));
    assert(flags_leaf_rw(Rw::Empty));
    assert(flags_leaf_rw(ra));
    assert(flags_leaf(x));
    assert(!leaf_t(fun));
    let rs = Rw::Ext("l"@, Box::new(Typ::Int), Box::new(fun), Box::new(Rw::Empty));
    assert(full(s, x) == Typ::Record(rs));
    assert(!flags_leaf_rw(rs));
}

/// Two types the store resolves alike have one `full`.
pub proof fn lemma_full_res_eq(s: &Store, t: Typ, t2: Typ)
    requires
        fin(s),
        res(s, t) == res(s, t2),
    ensures
        full(s, t) == full(s, t2),
{
    lemma_full_reads(s, t2);
    let n = choose|n: nat| reads(s, t2, full(s, t2), n);
    lemma_reads_of_res_eq(s, t, t2, full(s, t2), n);
    lemma_full_is(s, t, full(s, t2), n);
}

proof fn lemma_rl_d_mono(s: &Store, s2: &Store, r: Rw, l: Seq<char>)
    requires
        lacks_grow(s, s2),
        rl_d(s, r, l),
    ensures
        rl_d(s2, r, l),
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => lemma_rl_d_mono(s, s2, *rest, l),
        Rw::Maybe(_, _, _, _, rest) => lemma_rl_d_mono(s, s2, *rest, l),
        Rw::Var(w) => {
            assert(s2.lacks_at(w, u32::MAX, l));
        },
        Rw::Empty => {},
    }
}

/// `ld_t` holds on in a store whose lacks sets only grew.
proof fn lemma_ld_mono(s: &Store, s2: &Store, sg: Subst, t: Typ)
    requires
        lacks_grow(s, s2),
        ld_t(s, sg, t),
    ensures
        ld_t(s2, sg, t),
    decreases t, 1nat,
{
    match t {
        Typ::Func(xs, r) => {
            lemma_ld_func(s, sg, xs, *r);
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] ld_t(s2, sg, xs[i]) by {
                lemma_ld_mono(s, s2, sg, xs[i]);
            }
            lemma_ld_mono(s, s2, sg, *r);
            lemma_ld_func(s2, sg, xs, *r);
        },
        Typ::Record(r) => lemma_ldr_mono(s, s2, sg, r),
        Typ::Variant(r) => lemma_ldr_mono(s, s2, sg, r),
        _ => {},
    }
}

proof fn lemma_ldr_mono(s: &Store, s2: &Store, sg: Subst, r: Rw)
    requires
        lacks_grow(s, s2),
        ldr_d(s, sg, r),
    ensures
        ldr_d(s2, sg, r),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => {
            lemma_ld_mono(s, s2, sg, *t);
            lemma_ldr_mono(s, s2, sg, *rest);
        },
        Rw::Maybe(l, p, t, _, rest) => {
            if apply(sg, *p) == Typ::Bool {
                lemma_rl_d_mono(s, s2, *rest, l);
            }
            lemma_ld_mono(s, s2, sg, *t);
            lemma_ldr_mono(s, s2, sg, *rest);
        },
        _ => {},
    }
}

/// `full` of a function is a function of the `full` of its parts.
pub proof fn lemma_full_func(s: &Store, t: Typ, xs: Seq<Typ>, r: Typ)
    requires
        fin(s),
        res(s, t) == Some(Typ::Func(xs, Box::new(r))),
    ensures
        full(s, t) is Func,
        full(s, t)->Func_0.len() == xs.len(),
        forall|i: int|
            0 <= i < xs.len() ==> #[trigger] full(s, t)->Func_0[i] == full(s, xs[i]),
        *full(s, t)->Func_1 == full(s, r),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    reveal_with_fuel(reads, 2);
    match full(s, t) {
        Typ::Func(us, ur) => {
            assert(n > 0);
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] us[i] == full(
                s,
                xs[i],
            ) by {
                lemma_reads_args_at(s, xs, us, (n - 1) as nat, i);
                lemma_full_is(s, xs[i], us[i], (n - 1) as nat);
            }
            lemma_full_is(s, r, *ur, (n - 1) as nat);
        },
        _ => {
            assert(false);
        },
    }
}

/// `full` of a record is a record, of the `full` of its row.
pub proof fn lemma_full_record(s: &Store, t: Typ, ra: Rw)
    requires
        fin(s),
        res(s, t) == Some(Typ::Record(ra)),
    ensures
        full(s, t) is Record,
        full(s, t)->Record_0 == full_rw(s, ra),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    reveal_with_fuel(reads, 2);
    match full(s, t) {
        Typ::Record(ua) => {
            assert(n > 0);
            lemma_full_rw_is(s, ra, ua, (n - 1) as nat);
        },
        _ => {
            assert(false);
        },
    }
}

/// `full` of a row that reads to an extension is the extension of the `full` of its parts, when
/// the row has a finite reading.
pub proof fn lemma_full_rw_ext(s: &Store, r: Rw, l: Seq<char>, t: Typ, f: Typ, rest: Rw)
    requires
        exists|u: Rw| is_full_rw(s, r, u),
        rres(s, r) == Some(Rw::Ext(l, Box::new(t), Box::new(f), Box::new(rest))),
    ensures
        full_rw(s, r) is Ext,
        full_rw(s, r)->Ext_0 == l,
        *full_rw(s, r)->Ext_1 == full(s, t),
        *full_rw(s, r)->Ext_2 == full(s, f),
        *full_rw(s, r)->Ext_3 == full_rw(s, rest),
{
    let u0 = choose|u: Rw| is_full_rw(s, r, u);
    let n = choose|n: nat| reads_rw(s, r, u0, n);
    lemma_full_rw_is(s, r, u0, n);
    reveal_with_fuel(reads_rw, 2);
    match u0 {
        Rw::Ext(_, tu, fu, ru) => {
            assert(n > 0);
            lemma_full_is(s, t, *tu, (n - 1) as nat);
            lemma_full_is(s, f, *fu, (n - 1) as nat);
            lemma_full_rw_is(s, rest, *ru, (n - 1) as nat);
        },
        _ => {
            assert(false);
        },
    }
}

/// `full` of a row that reads to an entry of uncertain presence, likewise.
pub proof fn lemma_full_rw_maybe(
    s: &Store,
    r: Rw,
    l: Seq<char>,
    p: Typ,
    t: Typ,
    f: Typ,
    rest: Rw,
)
    requires
        exists|u: Rw| is_full_rw(s, r, u),
        rres(s, r) == Some(Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(f), Box::new(rest))),
    ensures
        full_rw(s, r) is Maybe,
        full_rw(s, r)->Maybe_0 == l,
        *full_rw(s, r)->Maybe_1 == full(s, p),
        *full_rw(s, r)->Maybe_2 == full(s, t),
        *full_rw(s, r)->Maybe_3 == full(s, f),
        *full_rw(s, r)->Maybe_4 == full_rw(s, rest),
{
    let u0 = choose|u: Rw| is_full_rw(s, r, u);
    let n = choose|n: nat| reads_rw(s, r, u0, n);
    lemma_full_rw_is(s, r, u0, n);
    reveal_with_fuel(reads_rw, 2);
    match u0 {
        Rw::Maybe(_, pu, tu, fu, ru) => {
            assert(n > 0);
            lemma_full_is(s, p, *pu, (n - 1) as nat);
            lemma_full_is(s, t, *tu, (n - 1) as nat);
            lemma_full_is(s, f, *fu, (n - 1) as nat);
            lemma_full_rw_is(s, rest, *ru, (n - 1) as nat);
        },
        _ => {
            assert(false);
        },
    }
}

/// Premises 2 to 4 of `UnifierMostGeneral` on one input: `psA`, `ldT` and `af` of `full(s, t)`.
pub open spec fn prem_one(s: &Store, sg: Subst, t: Typ) -> bool {
    &&& ps_a(sg, full(s, t))
    &&& ld_t(s, sg, full(s, t))
    &&& af_t(sg, full(s, t))
}

/// Premises 2 to 5 on the two inputs of a call, with the store's bindings applied.
pub open spec fn prem_pair(s: &Store, sg: Subst, a: Typ, b: Typ) -> bool {
    &&& prem_one(s, sg, a)
    &&& prem_one(s, sg, b)
    &&& rows_agree(sg, full(s, a), full(s, b))
}

/// Premises 2 to 4 on a row, with the store's bindings applied.
pub open spec fn prem_rw(s: &Store, sg: Subst, r: Rw) -> bool {
    &&& psr_a(sg, full_rw(s, r))
    &&& ldr_d(s, sg, full_rw(s, r))
    &&& afr_t(sg, full_rw(s, r))
}

/// The premises on a function are the premises on its arguments and its result.
pub proof fn lemma_prem_one_func(s: &Store, sg: Subst, t: Typ, xs: Seq<Typ>, r: Typ)
    requires
        fin(s),
        res(s, t) == Some(Typ::Func(xs, Box::new(r))),
    ensures
        prem_one(s, sg, t) <==> ((forall|i: int|
            0 <= i < xs.len() ==> #[trigger] prem_one(s, sg, xs[i])) && prem_one(s, sg, r)),
{
    lemma_full_func(s, t, xs, r);
    let us = full(s, t)->Func_0;
    let ur = *full(s, t)->Func_1;
    assert(full(s, t) == Typ::Func(us, Box::new(ur)));
    lemma_ps_func(sg, us, ur);
    lemma_ld_func(s, sg, us, ur);
    lemma_af_func(sg, us, ur);
    if (forall|i: int| 0 <= i < xs.len() ==> #[trigger] prem_one(s, sg, xs[i]))
        && prem_one(s, sg, r) {
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] ps_a(sg, us[i]) by {
            assert(prem_one(s, sg, xs[i]));
        }
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] ld_t(s, sg, us[i]) by {
            assert(prem_one(s, sg, xs[i]));
        }
        assert forall|i: int| 0 <= i < us.len() implies #[trigger] af_t(sg, us[i]) by {
            assert(prem_one(s, sg, xs[i]));
        }
    }
    if prem_one(s, sg, t) {
        assert forall|i: int| 0 <= i < xs.len() implies #[trigger] prem_one(s, sg, xs[i]) by {
            assert(ps_a(sg, us[i]));
            assert(ld_t(s, sg, us[i]));
            assert(af_t(sg, us[i]));
        }
    }
}

/// The premises on a record are the premises on its row.
pub proof fn lemma_prem_one_record(s: &Store, sg: Subst, t: Typ, ra: Rw)
    requires
        fin(s),
        res(s, t) == Some(Typ::Record(ra)),
    ensures
        prem_one(s, sg, t) <==> prem_rw(s, sg, ra),
{
    lemma_full_record(s, t, ra);
}

/// The premises on a row that reads to an extension are the premises on its field and its rest.
pub proof fn lemma_prem_rw_ext(s: &Store, sg: Subst, r: Rw, l: Seq<char>, t: Typ, f: Typ, rest: Rw)
    requires
        exists|u: Rw| is_full_rw(s, r, u),
        rres(s, r) == Some(Rw::Ext(l, Box::new(t), Box::new(f), Box::new(rest))),
    ensures
        prem_rw(s, sg, r) <==> (prem_one(s, sg, t) && prem_rw(s, sg, rest)),
{
    lemma_full_rw_ext(s, r, l, t, f, rest);
}

/// The same for an entry of uncertain presence: its presence is `Unit` or `Bool` under `sg`, and
/// when `Bool` its rest lacks the label (`rl_d`) and its field satisfies `Eq`.
pub proof fn lemma_prem_rw_maybe(
    s: &Store,
    sg: Subst,
    r: Rw,
    l: Seq<char>,
    p: Typ,
    t: Typ,
    f: Typ,
    rest: Rw,
)
    requires
        exists|u: Rw| is_full_rw(s, r, u),
        rres(s, r) == Some(Rw::Maybe(l, Box::new(p), Box::new(t), Box::new(f), Box::new(rest))),
    ensures
        prem_rw(s, sg, r) <==> ({
            let pp = apply(sg, full(s, p));
            &&& pp == Typ::Unit || pp == Typ::Bool
            &&& pp == Typ::Bool ==> rl_d(s, full_rw(s, rest), l)
            &&& pp == Typ::Bool ==> sat_b(sg, Sort::Eq, apply(sg, full(s, t)), Seq::empty())
            &&& prem_one(s, sg, t)
            &&& prem_rw(s, sg, rest)
        }),
{
    lemma_full_rw_maybe(s, r, l, p, t, f, rest);
}

/// `full` of a variant is a variant, of the `full` of its row.
pub proof fn lemma_full_variant(s: &Store, t: Typ, ra: Rw)
    requires
        fin(s),
        res(s, t) == Some(Typ::Variant(ra)),
    ensures
        full(s, t) is Variant,
        full(s, t)->Variant_0 == full_rw(s, ra),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    reveal_with_fuel(reads, 2);
    match full(s, t) {
        Typ::Variant(ua) => {
            assert(n > 0);
            lemma_full_rw_is(s, ra, ua, (n - 1) as nat);
        },
        _ => {
            assert(false);
        },
    }
}

/// The row has a reading.
pub open spec fn rw_fin(s: &Store, r: Rw) -> bool {
    exists|u: Rw| is_full_rw(s, r, u)
}

/// The row of a record or a variant with a reading has a reading.
proof fn lemma_row_fin(s: &Store, t: Typ)
    requires
        fin(s),
        res(s, t) matches Some(h) && (h is Record || h is Variant),
    ensures
        res(s, t)->Some_0 is Record ==> rw_fin(s, res(s, t)->Some_0->Record_0),
        res(s, t)->Some_0 is Variant ==> rw_fin(s, res(s, t)->Some_0->Variant_0),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    reveal_with_fuel(reads, 2);
    match (res(s, t)->Some_0, full(s, t)) {
        (Typ::Record(ra), Typ::Record(ua)) => {
            assert(reads_rw(s, ra, ua, (n - 1) as nat));
            assert(is_full_rw(s, ra, ua));
        },
        (Typ::Variant(ra), Typ::Variant(ua)) => {
            assert(reads_rw(s, ra, ua, (n - 1) as nat));
            assert(is_full_rw(s, ra, ua));
        },
        _ => {},
    }
}

/// The rest of an entry of a row with a reading has a reading.
proof fn lemma_rest_fin(s: &Store, r: Rw)
    requires
        rw_fin(s, r),
        rres(s, r) matches Some(h) && (h is Ext || h is Maybe),
    ensures
        rres(s, r)->Some_0 is Ext ==> rw_fin(s, *rres(s, r)->Some_0->Ext_3),
        rres(s, r)->Some_0 is Maybe ==> rw_fin(s, *rres(s, r)->Some_0->Maybe_4),
{
    let u0 = choose|u: Rw| is_full_rw(s, r, u);
    let n = choose|n: nat| reads_rw(s, r, u0, n);
    reveal_with_fuel(reads_rw, 2);
    match (rres(s, r)->Some_0, u0) {
        (Rw::Ext(_, _, _, r1), Rw::Ext(_, _, _, r2)) => {
            assert(reads_rw(s, *r1, *r2, (n - 1) as nat));
            assert(is_full_rw(s, *r1, *r2));
        },
        (Rw::Maybe(_, _, _, _, r1), Rw::Maybe(_, _, _, _, r2)) => {
            assert(reads_rw(s, *r1, *r2, (n - 1) as nat));
            assert(is_full_rw(s, *r1, *r2));
        },
        _ => {},
    }
}

/// A type the store leaves alone that is no function, record or variant is its own `full`.
proof fn lemma_full_leaf(s: &Store, t: Typ)
    requires
        is_stuck(s, t),
        !(t is Func || t is Record || t is Variant),
    ensures
        full(s, t) == t,
{
    lemma_res_of_stuck(s, t);
    reveal_with_fuel(reads, 1);
    assert(reads(s, t, t, 0));
    lemma_full_is(s, t, t, 0);
}

/// The same for a row: the empty row, or a row variable the store leaves alone.
proof fn lemma_full_rw_leaf(s: &Store, r: Rw)
    requires
        is_rstuck(s, r),
        !(r is Ext || r is Maybe),
    ensures
        full_rw(s, r) == r,
{
    lemma_rres_of_stuck(s, r);
    reveal_with_fuel(reads_rw, 1);
    assert(reads_rw(s, r, r, 0));
    lemma_full_rw_is(s, r, r, 0);
}

/// Reading again in a store that extends the first: what `t` reads as in `s` reads in `s2` as
/// `t` itself does, at the same depth.
proof fn lemma_reads_ext_full(s: &Store, s2: &Store, t: Typ, u: Typ, n: nat, w: Typ, m: nat)
    requires
        extends(s, s2),
        reads(s, t, u, n),
        reads(s2, t, w, m),
    ensures
        reads(s2, u, w, m),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let h = res(s, t)->Some_0;
    lemma_res_ext(s, s2, t, h);
    match h {
        Typ::Func(xs, r) => {
            lemma_res_of_stuck(s2, h);
            lemma_res_of_stuck(s2, u);
            if let (Typ::Func(us, ur), Typ::Func(ws, wr)) = (u, w) {
                lemma_reads_args_ext_full(s, s2, xs, us, (n - 1) as nat, ws, (m - 1) as nat);
                lemma_reads_ext_full(s, s2, *r, *ur, (n - 1) as nat, *wr, (m - 1) as nat);
            }
        },
        Typ::Record(ra) => {
            lemma_res_of_stuck(s2, h);
            lemma_res_of_stuck(s2, u);
            if let (Typ::Record(ua), Typ::Record(wa)) = (u, w) {
                lemma_reads_rw_ext_full(s, s2, ra, ua, (n - 1) as nat, wa, (m - 1) as nat);
            }
        },
        Typ::Variant(ra) => {
            lemma_res_of_stuck(s2, h);
            lemma_res_of_stuck(s2, u);
            if let (Typ::Variant(ua), Typ::Variant(wa)) = (u, w) {
                lemma_reads_rw_ext_full(s, s2, ra, ua, (n - 1) as nat, wa, (m - 1) as nat);
            }
        },
        _ => {
            lemma_reads_of_res_eq(s2, u, t, w, m);
        },
    }
}

proof fn lemma_reads_rw_ext_full(s: &Store, s2: &Store, r: Rw, u: Rw, n: nat, w: Rw, m: nat)
    requires
        extends(s, s2),
        reads_rw(s, r, u, n),
        reads_rw(s2, r, w, m),
    ensures
        reads_rw(s2, u, w, m),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, r)->Some_0;
    lemma_rres_ext(s, s2, r, h);
    match h {
        Rw::Ext(_, t, f, r1) => {
            lemma_rres_of_stuck(s2, h);
            lemma_rres_of_stuck(s2, u);
            if let (Rw::Ext(_, ut, uf, ur), Rw::Ext(_, wt, wf, wr)) = (u, w) {
                lemma_reads_ext_full(s, s2, *t, *ut, (n - 1) as nat, *wt, (m - 1) as nat);
                lemma_reads_ext_full(s, s2, *f, *uf, (n - 1) as nat, *wf, (m - 1) as nat);
                lemma_reads_rw_ext_full(s, s2, *r1, *ur, (n - 1) as nat, *wr, (m - 1) as nat);
            }
        },
        Rw::Maybe(_, p, t, f, r1) => {
            lemma_rres_of_stuck(s2, h);
            lemma_rres_of_stuck(s2, u);
            if let (Rw::Maybe(_, up, ut, uf, ur), Rw::Maybe(_, wp, wt, wf, wr)) = (u, w) {
                lemma_reads_ext_full(s, s2, *p, *up, (n - 1) as nat, *wp, (m - 1) as nat);
                lemma_reads_ext_full(s, s2, *t, *ut, (n - 1) as nat, *wt, (m - 1) as nat);
                lemma_reads_ext_full(s, s2, *f, *uf, (n - 1) as nat, *wf, (m - 1) as nat);
                lemma_reads_rw_ext_full(s, s2, *r1, *ur, (n - 1) as nat, *wr, (m - 1) as nat);
            }
        },
        _ => {
            lemma_reads_rw_of_res_eq(s2, u, r, w, m);
        },
    }
}

proof fn lemma_reads_args_ext_full(
    s: &Store,
    s2: &Store,
    xs: Seq<Typ>,
    us: Seq<Typ>,
    n: nat,
    ws: Seq<Typ>,
    m: nat,
)
    requires
        extends(s, s2),
        reads_args(s, xs, us, n),
        reads_args(s2, xs, ws, m),
    ensures
        reads_args(s2, us, ws, m),
    decreases n, 2nat, xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        lemma_reads_ext_full(s, s2, xs[0], us[0], n, ws[0], m);
        lemma_reads_args_ext_full(
            s,
            s2,
            xs.drop_first(),
            us.drop_first(),
            n,
            ws.drop_first(),
            m,
        );
    }
}

/// Applying the bindings of `s`, then those of a store that extends it, is applying those of the
/// second: `full(s2, x)` is `full(s, x)` with the bindings the call added applied.
pub proof fn lemma_full_full(s: &Store, s2: &Store, x: Typ)
    requires
        fin(s),
        fin(s2),
        extends(s, s2),
    ensures
        full(s2, full(s, x)) == full(s2, x),
{
    lemma_full_reads(s, x);
    lemma_full_reads(s2, x);
    let n = choose|n: nat| reads(s, x, full(s, x), n);
    let m = choose|m: nat| reads(s2, x, full(s2, x), m);
    lemma_reads_ext_full(s, s2, x, full(s, x), n, full(s2, x), m);
    lemma_full_is(s2, full(s, x), full(s2, x), m);
}

/// `kall` relates `Unit` and `Bool` only to themselves.
proof fn lemma_kall_pres(u: Typ, w: Typ)
    requires
        kall(u, w),
        u == Typ::Unit || u == Typ::Bool,
    ensures
        w == u,
{
    assert(kt(1, u, w));
}

/// What `rsat_b` asks of the row variable a row ends in.
pub open spec fn tail_sat(sg: Subst, k: Sort, r: Rw) -> bool {
    match rtail(r) {
        Rw::Var(v) => finer((sg.rsort)(v), k),
        _ => true,
    }
}

/// Every entry of `r` that `rcols` reads, unless its presence is `Bool`, has a field that
/// satisfies `k`.
pub open spec fn cols_sat(sg: Subst, k: Sort, r: Rw, bv: Seq<u32>) -> bool {
    forall|l: Seq<char>, i: int|
        #![trigger rcols(r, l)[i]]
        0 <= i < rcols(r, l).len() && rcols(r, l)[i].0 != Typ::Bool ==> sat_b(
            sg,
            k,
            rcols(r, l)[i].1,
            bv,
        )
}

proof fn lemma_rsat_tail(sg: Subst, k: Sort, r: Rw, bv: Seq<u32>)
    requires
        rsat_b(sg, k, r, bv),
    ensures
        tail_sat(sg, k, r),
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => lemma_rsat_tail(sg, k, *rest, bv),
        Rw::Maybe(_, _, _, _, rest) => lemma_rsat_tail(sg, k, *rest, bv),
        _ => {},
    }
}

/// `rsat_b` read through `rcols`: a row satisfies `k` when every entry `rcols` reads, unless
/// its presence is `Bool`, has a field that does, and its row variable does.
proof fn lemma_rsat_of_cols(sg: Subst, k: Sort, r: Rw, bv: Seq<u32>)
    requires
        cols_sat(sg, k, r, bv),
        tail_sat(sg, k, r),
    ensures
        rsat_b(sg, k, r, bv),
    decreases r,
{
    match r {
        Rw::Ext(l2, t, m, rest) => {
            assert(rcols(r, l2)[0] == (Typ::Unit, *t, *m));
            assert forall|l: Seq<char>, i: int|
                #![trigger rcols(*rest, l)[i]]
                0 <= i < rcols(*rest, l).len() && rcols(*rest, l)[i].0 != Typ::Bool implies sat_b(
                sg,
                k,
                rcols(*rest, l)[i].1,
                bv,
            ) by {
                if l == l2 {
                    assert(rcols(r, l)[i + 1] == rcols(*rest, l)[i]);
                } else {
                    assert(rcols(r, l) == rcols(*rest, l));
                }
            }
            lemma_rsat_of_cols(sg, k, *rest, bv);
        },
        Rw::Maybe(l2, p, t, m, rest) => {
            let dropped = *p == Typ::Bool && rcols(*rest, l2).len() == 0 && rtail(*rest)
                == Rw::Empty;
            if !dropped {
                assert(rcols(r, l2)[0] == (*p, *t, *m));
            }
            assert forall|l: Seq<char>, i: int|
                #![trigger rcols(*rest, l)[i]]
                0 <= i < rcols(*rest, l).len() && rcols(*rest, l)[i].0 != Typ::Bool implies sat_b(
                sg,
                k,
                rcols(*rest, l)[i].1,
                bv,
            ) by {
                if l == l2 {
                    assert(rcols(r, l)[i + 1] == rcols(*rest, l)[i]);
                } else {
                    assert(rcols(r, l) == rcols(*rest, l));
                }
            }
            lemma_rsat_of_cols(sg, k, *rest, bv);
        },
        _ => {},
    }
}

/// An entry `rcols` reads from a row that satisfies `k`, unless its presence is `Bool`, has a
/// field whose `kall`-equals satisfy `k`.
proof fn lemma_cols_sat_kall(sg: Subst, k: Sort, r: Rw, bv: Seq<u32>, l: Seq<char>, i: int, w: Typ)
    requires
        rsat_b(sg, k, r, bv),
        0 <= i < rcols(r, l).len(),
        rcols(r, l)[i].0 != Typ::Bool,
        kall(rcols(r, l)[i].1, w),
    ensures
        sat_b(sg, k, w, bv),
    decreases r, 0nat,
{
    match r {
        Rw::Ext(l2, t, m, rest) => {
            if l2 == l {
                if i == 0 {
                    lemma_sat_kall(sg, k, *t, w, bv);
                } else {
                    assert(rcols(r, l)[i] == rcols(*rest, l)[i - 1]);
                    lemma_cols_sat_kall(sg, k, *rest, bv, l, i - 1, w);
                }
            } else {
                lemma_cols_sat_kall(sg, k, *rest, bv, l, i, w);
            }
        },
        Rw::Maybe(l2, p, t, m, rest) => {
            if l2 == l {
                if i == 0 {
                    assert(rcols(r, l)[0] == (*p, *t, *m));
                    lemma_sat_kall(sg, k, *t, w, bv);
                } else {
                    assert(rcols(r, l)[i] == rcols(*rest, l)[i - 1]);
                    lemma_cols_sat_kall(sg, k, *rest, bv, l, i - 1, w);
                }
            } else {
                lemma_cols_sat_kall(sg, k, *rest, bv, l, i, w);
            }
        },
        _ => {},
    }
}

/// A row related by `kr_all` to one that satisfies `k` satisfies it.
pub proof fn lemma_rsat_kall(sg: Subst, k: Sort, ra: Rw, rb: Rw, bv: Seq<u32>)
    requires
        rsat_b(sg, k, ra, bv),
        kr_all(ra, rb),
    ensures
        rsat_b(sg, k, rb, bv),
    decreases ra, 1nat,
{
    assert(rperm(kt_eq(0), ra, rb));
    lemma_rsat_tail(sg, k, ra, bv);
    assert forall|l: Seq<char>, i: int|
        #![trigger rcols(rb, l)[i]]
        0 <= i < rcols(rb, l).len() && rcols(rb, l)[i].0 != Typ::Bool implies sat_b(
        sg,
        k,
        rcols(rb, l)[i].1,
        bv,
    ) by {
        let (ca, cb) = (rcols(ra, l), rcols(rb, l));
        assert(cols_rel(kt_eq(0), ca, cb));
        assert(erel(kt_eq(0), ca[i], cb[i]));
        assert forall|n: nat| #[trigger] kt(n, ca[i].1, cb[i].1) by {
            assert(rperm(kt_eq(n), ra, rb));
            assert(cols_rel(kt_eq(n), ca, cb));
            assert(erel(kt_eq(n), ca[i], cb[i]));
        }
        lemma_cols_sat_kall(sg, k, ra, bv, l, i, cb[i].1);
    }
    lemma_rsat_of_cols(sg, k, rb, bv);
}

/// A type related by `kall` to one that satisfies `k` satisfies it: `sat_b` reads a live
/// entry's field, which `kall` relates, and not a dead one's.
pub proof fn lemma_sat_kall(sg: Subst, k: Sort, u: Typ, v: Typ, bv: Seq<u32>)
    requires
        sat_b(sg, k, u, bv),
        kall(u, v),
    ensures
        sat_b(sg, k, v, bv),
    decreases u, 2nat,
{
    assert(kt(1, u, v));
    match (u, v) {
        (Typ::Record(ra), Typ::Record(rb)) => {
            lemma_kall_rows(ra, rb);
            if k != Sort::Any && k != Sort::Literal {
                lemma_rsat_kall(sg, k, ra, rb, bv);
            }
        },
        (Typ::Variant(ra), Typ::Variant(rb)) => {
            lemma_kall_rows(ra, rb);
            if k == Sort::Eq {
                lemma_rsat_kall(sg, k, ra, rb, bv);
            }
        },
        _ => {},
    }
}

/// The flag discipline (`fd`) on `t`, read at a type position: the variables of `fs` are the flag
/// variables. Every method flag is a constant or a flag variable, and every variable at a type or
/// a presence is not a flag variable. The calculus has no flags, so it has no twin in
/// `GoatUnifySpec.v`. Without it a call can bind a flag variable that also stands at a type to a
/// function (`example_flag_bound_off_leaf`); the checker never makes such a variable, since it
/// mints a flag variable fresh for a flag position only.
pub open spec fn fd_t(fs: Set<u32>, t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => !fs.contains(v),
        Typ::Func(xs, r) => (forall|i: int| 0 <= i < xs.len() ==> fd_t(fs, #[trigger] xs[i]))
            && fd_t(fs, *r),
        Typ::Record(r) | Typ::Variant(r) => fd_rw(fs, r),
        _ => true,
    }
}

pub open spec fn fd_rw(fs: Set<u32>, r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => fd_t(fs, *t) && fd_flag(fs, *m) && fd_rw(fs, *rest),
        Rw::Maybe(_, p, t, m, rest) => fd_t(fs, *p) && fd_t(fs, *t) && fd_flag(fs, *m) && fd_rw(
            fs,
            *rest,
        ),
        _ => true,
    }
}

/// A method flag under the discipline: a constant, or a variable of `fs`.
pub open spec fn fd_flag(fs: Set<u32>, m: Typ) -> bool {
    &&& leaf_t(m)
    &&& m is Var ==> fs.contains(m->Var_0)
}

/// The discipline on the two inputs of a call, read through the store: an input premise of
/// `UnifierMostGeneral`'s Verus statement beside `ps_a`, `ld_t` and `af_t`.
pub open spec fn flag_disc(s: &Store, fs: Set<u32>, a: Typ, b: Typ) -> bool {
    &&& fd_t(fs, full(s, a))
    &&& fd_t(fs, full(s, b))
}

/// What the old variable `v` reads as keeps its sort: a flag variable reads as a flag, any other
/// as a type, both under the later set `fs2`.
pub open spec fn fd_var(fs: Set<u32>, fs2: Set<u32>, v: u32, u: Typ) -> bool {
    if fs.contains(v) {
        fd_flag(fs2, u)
    } else {
        fd_t(fs2, u)
    }
}

/// The discipline a call hands on: every old variable `s` leaves free reads in `s2` as a flag or
/// a type by its sort, and every old row variable as a row, under the flag variables `fs2`.
pub open spec fn fd_carries(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int) -> bool {
    &&& forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < lim && bound(s, v) is None ==> fd_var(fs, fs2, v, full(s2, Typ::Var(v)))
    &&& forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < lim && rbound(s, w) is None ==> fd_rw(fs2, full_rw(s2, Rw::Var(w)))
}

/// What a call hands on, for premises 2 to 4 (`PkgD`'s `psA`, `PkgE`'s `ldT` and `PkgF`'s `af`
/// of `GoatUnifySpec.v`): each old variable that `s` leaves free reads in `s2` as a type whose image under `sg2` is, up
/// to `req`, its image under `sg`, and meets `ps_a`, `ld_t` and `af_t` there; each old row
/// variable reads as a row that meets them, whose image is the variable's up to `req`, and that
/// lacks, read in `s2`, what the variable lacked in `s`. The sorts are `sg`'s. The flag discipline
/// passes from `fs` to `fs2` (`fd_carries`).
pub open spec fn carries(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
) -> bool {
    &&& fd_carries(s, s2, fs, fs2, lim)
    &&& sg2.tsort == sg.tsort
    &&& sg2.rsort == sg.rsort
    &&& forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < lim && bound(s, v) is None ==> {
            &&& kall((sg.ty)(v), apply(sg2, full(s2, Typ::Var(v))))
            &&& ps_a(sg2, full(s2, Typ::Var(v)))
            &&& ld_t(s2, sg2, full(s2, Typ::Var(v)))
            &&& af_t(sg2, full(s2, Typ::Var(v)))
        }
    &&& forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < lim && rbound(s, w) is None ==> {
            &&& kr_all((sg.row)(w), apply_rw(sg2, full_rw(s2, Rw::Var(w))))
            &&& psr_a(sg2, full_rw(s2, Rw::Var(w)))
            &&& ldr_d(s2, sg2, full_rw(s2, Rw::Var(w)))
            &&& afr_t(sg2, full_rw(s2, Rw::Var(w)))
        }
    &&& forall|w: u32, l: Seq<char>|
        #![trigger s.lacks_at(w, u32::MAX, l)]
        w < lim && rbound(s, w) is None && s.lacks_at(w, u32::MAX, l) ==> rl_d(
            s2,
            full_rw(s2, Rw::Var(w)),
            l,
        )
}

/// `rl_d` passes from a row to its reading in a later store.
proof fn lemma_carry_rl(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    r: Rw,
    l: Seq<char>,
)
    requires
        carries(s, s2, fs, fs2, sg, sg2, lim),
        rw_below(r, lim),
        free_rw(s, r),
        rw_fin(s2, r),
        rl_d(s, r, l),
    ensures
        rl_d(s2, full_rw(s2, r), l),
    decreases r,
{
    match r {
        Rw::Ext(l2, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l2, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_rl(s, s2, fs, fs2, sg, sg2, lim, *rest, l);
        },
        Rw::Maybe(l2, p, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_maybe(s2, r, l2, *p, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_rl(s, s2, fs, fs2, sg, sg2, lim, *rest, l);
            if l == l2 {
                lemma_full_leaf(s2, *p);
            }
        },
        Rw::Var(w) => {},
        Rw::Empty => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// A sort that the image of `t` under `sg` satisfies, the image of its reading in a later store
/// under `sg2` satisfies, given what the call carries.
proof fn lemma_sat_carry(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    k: Sort,
    t: Typ,
    bv: Seq<u32>,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        typ_below(t, lim),
        free_t(s, t),
        ps_a(sg, t),
        sat_b(sg, k, apply(sg, t), bv),
    ensures
        sat_b(sg2, k, apply(sg2, full(s2, t)), bv),
    decreases t, 1nat,
{
    match t {
        Typ::Var(v) => {
            let w = apply(sg2, full(s2, t));
            lemma_sat_kall(sg, k, (sg.ty)(v), w, bv);
            lemma_sat_agree(sg, sg2, k, w, bv);
        },
        Typ::Func(xs, r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_func(s2, t, xs, *r);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            if k != Sort::Any && k != Sort::Literal {
                lemma_rsat_carry(s, s2, fs, fs2, sg, sg2, lim, k, r, bv);
            }
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            if k == Sort::Eq {
                lemma_rsat_carry(s, s2, fs, fs2, sg, sg2, lim, k, r, bv);
            }
        },
        _ => {
            lemma_full_leaf(s2, t);
            lemma_sat_agree(sg, sg2, k, t, bv);
        },
    }
}

proof fn lemma_rsat_carry(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    k: Sort,
    r: Rw,
    bv: Seq<u32>,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        rw_below(r, lim),
        free_rw(s, r),
        rw_fin(s2, r),
        psr_a(sg, r),
        rsat_b(sg, k, apply_rw(sg, r), bv),
    ensures
        rsat_b(sg2, k, apply_rw(sg2, full_rw(s2, r)), bv),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_sat_carry(s, s2, fs, fs2, sg, sg2, lim, k, *t, bv);
            lemma_rsat_carry(s, s2, fs, fs2, sg, sg2, lim, k, *rest, bv);
        },
        Rw::Maybe(l, q, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_maybe(s2, r, l, *q, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_pres(s, s2, fs, fs2, sg, sg2, lim, *q);
            if apply(sg, *q) != Typ::Bool {
                lemma_sat_carry(s, s2, fs, fs2, sg, sg2, lim, k, *t, bv);
            }
            lemma_rsat_carry(s, s2, fs, fs2, sg, sg2, lim, k, *rest, bv);
        },
        Rw::Var(w) => {
            let u = apply_rw(sg2, full_rw(s2, r));
            lemma_rsat_kall(sg, k, (sg.row)(w), u, bv);
            lemma_rsat_agree(sg, sg2, k, u, bv);
        },
        Rw::Empty => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// A presence `ps_a` allows reads the same in a later store.
proof fn lemma_carry_pres(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    q: Typ,
)
    requires
        carries(s, s2, fs, fs2, sg, sg2, lim),
        typ_below(q, lim),
        free_t(s, q),
        apply(sg, q) == Typ::Unit || apply(sg, q) == Typ::Bool,
    ensures
        apply(sg2, full(s2, q)) == apply(sg, q),
{
    match q {
        Typ::Var(v) => {
            assert(v < lim);
            lemma_kall_pres(apply(sg, q), apply(sg2, full(s2, q)));
        },
        _ => {
            lemma_full_leaf(s2, q);
        },
    }
}

/// Premises 2 to 4 pass from a type to its reading in a later store, given what the call
/// carries for the variables in it.
proof fn lemma_carry_t(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    t: Typ,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        typ_below(t, lim),
        free_t(s, t),
        ps_a(sg, t),
        ld_t(s, sg, t),
        af_t(sg, t),
    ensures
        ps_a(sg2, full(s2, t)),
        ld_t(s2, sg2, full(s2, t)),
        af_t(sg2, full(s2, t)),
    decreases t, 1nat,
{
    match t {
        Typ::Var(v) => {},
        Typ::Func(xs, r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_func(s2, t, xs, *r);
            let u = full(s2, t);
            let (us, ur) = (u->Func_0, *u->Func_1);
            assert(u == Typ::Func(us, Box::new(ur)));
            lemma_ps_func(sg, xs, *r);
            lemma_ld_func(s, sg, xs, *r);
            lemma_af_func(sg, xs, *r);
            assert forall|i: int| #![trigger us[i]]
                0 <= i < us.len() implies ps_a(sg2, us[i]) && ld_t(s2, sg2, us[i]) && af_t(
                sg2,
                us[i],
            ) by {
                assert(typ_below(xs[i], lim));
                lemma_carry_t(s, s2, fs, fs2, sg, sg2, lim, xs[i]);
            }
            lemma_carry_t(s, s2, fs, fs2, sg, sg2, lim, *r);
            lemma_ps_func(sg2, us, ur);
            lemma_ld_func(s2, sg2, us, ur);
            lemma_af_func(sg2, us, ur);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_carry_rw(s, s2, fs, fs2, sg, sg2, lim, r);
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_carry_rw(s, s2, fs, fs2, sg, sg2, lim, r);
        },
        _ => {
            lemma_full_leaf(s2, t);
        },
    }
}

proof fn lemma_carry_rw(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    r: Rw,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        rw_below(r, lim),
        free_rw(s, r),
        rw_fin(s2, r),
        psr_a(sg, r),
        ldr_d(s, sg, r),
        afr_t(sg, r),
    ensures
        psr_a(sg2, full_rw(s2, r)),
        ldr_d(s2, sg2, full_rw(s2, r)),
        afr_t(sg2, full_rw(s2, r)),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_t(s, s2, fs, fs2, sg, sg2, lim, *t);
            lemma_carry_rw(s, s2, fs, fs2, sg, sg2, lim, *rest);
        },
        Rw::Maybe(l, q, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_maybe(s2, r, l, *q, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_t(s, s2, fs, fs2, sg, sg2, lim, *t);
            lemma_carry_rw(s, s2, fs, fs2, sg, sg2, lim, *rest);
            let pq = apply(sg, *q);
            lemma_carry_pres(s, s2, fs, fs2, sg, sg2, lim, *q);
            if pq == Typ::Bool {
                lemma_carry_rl(s, s2, fs, fs2, sg, sg2, lim, *rest, l);
                lemma_sat_carry(s, s2, fs, fs2, sg, sg2, lim, Sort::Eq, *t, Seq::empty());
            }
        },
        Rw::Var(w) => {},
        Rw::Empty => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// Premises 2 to 4 on an input, read in the store a call started from, pass to the input read in
/// the store it left, given what the call carries for the old variables (`PkgD`, `PkgE`, `PkgF`).
/// `rows_agree` does not pass this way (`example_rows_agree_not_through_binding`): it is asked
/// of each call's own pair. The flag discipline passes the same way.
pub proof fn lemma_prem_carry(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    x: Typ,
)
    requires
        fin(s),
        fin(s2),
        extends(s, s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        typ_below(full(s, x), lim),
        prem_one(s, sg, x),
    ensures
        prem_one(s2, sg2, x),
        fd_t(fs, full(s, x)) ==> fd_t(fs2, full(s2, x)),
{
    lemma_full_free(s, x);
    lemma_carry_t(s, s2, fs, fs2, sg, sg2, lim, full(s, x));
    lemma_full_full(s, s2, x);
    if fd_t(fs, full(s, x)) {
        lemma_fd_carry_t(s, s2, fs, fs2, lim, full(s, x));
    }
}

/// The discipline makes every flag a leaf.
pub proof fn lemma_fd_flags_leaf(fs: Set<u32>, t: Typ)
    requires
        fd_t(fs, t),
    ensures
        flags_leaf(t),
    decreases t, 1nat,
{
    match t {
        Typ::Func(xs, r) => {
            assert forall|i: int| 0 <= i < xs.len() implies flags_leaf(#[trigger] xs[i]) by {
                lemma_fd_flags_leaf(fs, xs[i]);
            }
            lemma_fd_flags_leaf(fs, *r);
        },
        Typ::Record(r) => lemma_fd_flags_leaf_rw(fs, r),
        Typ::Variant(r) => lemma_fd_flags_leaf_rw(fs, r),
        _ => {},
    }
}

proof fn lemma_fd_flags_leaf_rw(fs: Set<u32>, r: Rw)
    requires
        fd_rw(fs, r),
    ensures
        flags_leaf_rw(r),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => {
            lemma_fd_flags_leaf(fs, *t);
            lemma_fd_flags_leaf_rw(fs, *rest);
        },
        Rw::Maybe(_, _, t, _, rest) => {
            lemma_fd_flags_leaf(fs, *t);
            lemma_fd_flags_leaf_rw(fs, *rest);
        },
        _ => {},
    }
}

/// An old variable reads, after a call that carries the discipline, as a type whose flags are
/// leaves: a flag variable as a leaf, any other as a type under the discipline.
pub proof fn lemma_fd_carries_flags_leaf(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    lim: int,
    v: u32,
)
    requires
        fd_carries(s, s2, fs, fs2, lim),
        v < lim,
        bound(s, v) is None,
    ensures
        flags_leaf(full(s2, Typ::Var(v))),
{
    let u = full(s2, Typ::Var(v));
    assert(fd_var(fs, fs2, v, u));
    if !fs.contains(v) {
        lemma_fd_flags_leaf(fs2, u);
    }
}

/// The discipline passes from a type to its reading in a later store, given what the call
/// carries for the variables in it.
proof fn lemma_fd_carry_t(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int, t: Typ)
    requires
        fin(s2),
        fd_carries(s, s2, fs, fs2, lim),
        typ_below(t, lim),
        free_t(s, t),
        fd_t(fs, t),
    ensures
        fd_t(fs2, full(s2, t)),
    decreases t, 1nat,
{
    match t {
        Typ::Var(v) => {
            assert(fd_var(fs, fs2, v, full(s2, t)));
        },
        Typ::Func(xs, r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_func(s2, t, xs, *r);
            let u = full(s2, t);
            let (us, ur) = (u->Func_0, *u->Func_1);
            assert(u == Typ::Func(us, Box::new(ur)));
            assert forall|i: int| #![trigger us[i]] 0 <= i < us.len() implies fd_t(fs2, us[i]) by {
                assert(typ_below(xs[i], lim));
                assert(free_t(s, xs[i]));
                assert(fd_t(fs, xs[i]));
                lemma_fd_carry_t(s, s2, fs, fs2, lim, xs[i]);
            }
            lemma_fd_carry_t(s, s2, fs, fs2, lim, *r);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_fd_carry_rw(s, s2, fs, fs2, lim, r);
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_fd_carry_rw(s, s2, fs, fs2, lim, r);
        },
        _ => {
            lemma_full_leaf(s2, t);
        },
    }
}

/// A flag under the discipline reads as one in a later store.
proof fn lemma_fd_carry_flag(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int, m: Typ)
    requires
        fd_carries(s, s2, fs, fs2, lim),
        typ_below(m, lim),
        free_t(s, m),
        fd_flag(fs, m),
    ensures
        fd_flag(fs2, full(s2, m)),
{
    match m {
        Typ::Var(v) => {
            assert(fd_var(fs, fs2, v, full(s2, m)));
        },
        _ => {
            lemma_full_leaf(s2, m);
        },
    }
}

proof fn lemma_fd_carry_rw(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int, r: Rw)
    requires
        fin(s2),
        fd_carries(s, s2, fs, fs2, lim),
        rw_below(r, lim),
        free_rw(s, r),
        rw_fin(s2, r),
        fd_rw(fs, r),
    ensures
        fd_rw(fs2, full_rw(s2, r)),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_fd_carry_t(s, s2, fs, fs2, lim, *t);
            lemma_fd_carry_flag(s, s2, fs, fs2, lim, *f);
            lemma_fd_carry_rw(s, s2, fs, fs2, lim, *rest);
        },
        Rw::Maybe(l, q, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_maybe(s2, r, l, *q, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_fd_carry_t(s, s2, fs, fs2, lim, *q);
            lemma_fd_carry_t(s, s2, fs, fs2, lim, *t);
            lemma_fd_carry_flag(s, s2, fs, fs2, lim, *f);
            lemma_fd_carry_rw(s, s2, fs, fs2, lim, *rest);
        },
        Rw::Var(w) => {},
        Rw::Empty => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// A bind of a type variable carries the discipline with the flag variables unchanged when what
/// it binds to has the variable's sort: a type for a type variable (`unify_plain`'s bind arm,
/// `bind_record`), a flag for a flag variable (`unify_flag`, which binds to a leaf), and `Unit`,
/// `Bool` or a presence variable for a presence variable (`unify_pres`, `absent_pres`).
pub proof fn lemma_fd_bind(s0: &Store, s: &Store, fs: Set<u32>, lim: int, x: u32, tt: Typ)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        fd_var(fs, fs, x, full(s0, tt)),
    ensures
        fd_carries(s0, s, fs, fs, lim),
        full(s, Typ::Var(x)) == full(s0, tt),
{
    let u = full(s0, tt);
    lemma_full_reads(s0, tt);
    let n = choose|n: nat| reads(s0, tt, u, n);
    assert(leaf_free(u, Tgt::Ty(x)));
    lemma_reads_bind(s0, s, Tgt::Ty(x), tt, u, n);
    lemma_full_is(s, tt, u, n);
    lemma_res_step(s, x, tt);
    lemma_full_res_eq(s, Typ::Var(x), tt);
    assert forall|v: u32|
        #![trigger full(s, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies fd_var(fs, fs, v, full(s, Typ::Var(v))) by {
        if v != x {
            assert(leaf_free(Typ::Var(v), Tgt::Ty(x)));
            assert(bound(s, v) == bound(s0, v));
            lemma_full_leaf(s, Typ::Var(v));
        }
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies fd_rw(fs, full_rw(s, Rw::Var(w))) by {
        assert(leaf_free_rw(Rw::Var(w), Tgt::Ty(x)));
        assert(rbound(s, w) == rbound(s0, w));
        lemma_full_rw_leaf(s, Rw::Var(w));
    }
}

/// A bind of a row variable carries the discipline to any `fs2` that agrees with `fs` on the old
/// variables and under which the row it binds to reads by the discipline: `surface` grows a row
/// variable with a fresh flag variable, which joins `fs2`, and a fresh field variable, which does
/// not.
pub proof fn lemma_fd_bind_row(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    lim: int,
    w: u32,
    rr: Rw,
)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Row(w), Typ::Unit, rr),
        forall|v: u32|
            #![trigger fs2.contains(v)]
            v < lim ==> (fs2.contains(v) <==> fs.contains(v)),
        fd_rw(fs2, full_rw(s0, rr)),
    ensures
        fd_carries(s0, s, fs, fs2, lim),
        full_rw(s, Rw::Var(w)) == full_rw(s0, rr),
{
    let ur = full_rw(s0, rr);
    lemma_res_of_stuck(s0, Typ::Record(rr));
    lemma_row_fin(s0, Typ::Record(rr));
    let n = choose|n: nat| reads_rw(s0, rr, ur, n);
    assert(leaf_free_rw(ur, Tgt::Row(w)));
    lemma_reads_rw_bind(s0, s, Tgt::Row(w), rr, ur, n);
    lemma_rres_step(s, w, rr);
    assert(reads_rw(s, Rw::Var(w), ur, n));
    lemma_full_rw_is(s, Rw::Var(w), ur, n);
    assert forall|v: u32|
        #![trigger full(s, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies fd_var(fs, fs2, v, full(s, Typ::Var(v))) by {
        assert(leaf_free(Typ::Var(v), Tgt::Row(w)));
        assert(bound(s, v) == bound(s0, v));
        lemma_full_leaf(s, Typ::Var(v));
        assert(fs2.contains(v) <==> fs.contains(v));
    }
    assert forall|w2: u32|
        #![trigger full_rw(s, Rw::Var(w2))]
        w2 < lim && rbound(s0, w2) is None implies fd_rw(fs2, full_rw(s, Rw::Var(w2))) by {
        if w2 != w {
            assert(leaf_free_rw(Rw::Var(w2), Tgt::Row(w)));
            assert(rbound(s, w2) == rbound(s0, w2));
            lemma_full_rw_leaf(s, Rw::Var(w2));
        }
    }
}

/// `surface`'s growth of a row variable (`grown_row`) carries the discipline: the fresh flag
/// variable `first + 2` joins the flag variables, and the fresh field variable `first` is not one.
pub proof fn lemma_fd_grown(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    lim: int,
    w: u32,
    first: u32,
    l: Seq<char>,
)
    requires
        fin(s0),
        fin(s),
        lim <= first,
        first + 2 < u32::MAX,
        bound(s0, first) is None,
        bound(s0, (first + 2) as u32) is None,
        rbound(s0, (first + 1) as u32) is None,
        bnd_ok(
            s0,
            s,
            Tgt::Row(w),
            Typ::Unit,
            Rw::Ext(
                l,
                Box::new(Typ::Var(first)),
                Box::new(Typ::Var((first + 2) as u32)),
                Box::new(Rw::Var((first + 1) as u32)),
            ),
        ),
    ensures
        fd_carries(s0, s, fs, fs.remove(first).insert((first + 2) as u32), lim),
        full_rw(s, Rw::Var(w)) == Rw::Ext(
            l,
            Box::new(Typ::Var(first)),
            Box::new(Typ::Var((first + 2) as u32)),
            Box::new(Rw::Var((first + 1) as u32)),
        ),
{
    let rr = Rw::Ext(
        l,
        Box::new(Typ::Var(first)),
        Box::new(Typ::Var((first + 2) as u32)),
        Box::new(Rw::Var((first + 1) as u32)),
    );
    let fs2 = fs.remove(first).insert((first + 2) as u32);
    let t = Typ::Record(rr);
    assert(free_t(s0, Typ::Var(first)));
    assert(free_t(s0, Typ::Var((first + 2) as u32)));
    assert(free_rw(s0, Rw::Var((first + 1) as u32)));
    assert(free_rw(s0, rr));
    lemma_res_of_stuck(s0, t);
    lemma_full_record(s0, t, rr);
    lemma_full_self(s0, t);
    assert(fd_t(fs2, Typ::Var(first)));
    assert(fd_flag(fs2, Typ::Var((first + 2) as u32)));
    assert(fd_rw(fs2, Rw::Var((first + 1) as u32)));
    assert(fd_rw(fs2, rr));
    assert forall|v: u32| #![trigger fs2.contains(v)] v < lim implies (fs2.contains(v)
        <==> fs.contains(v)) by {
        assert(v != first && v != (first + 2) as u32);
    }
    lemma_fd_bind_row(s0, s, fs, fs2, lim, w, rr);
}

/// `full_rw` through two stores is `full_rw` through the second, as `lemma_full_full` is for a
/// type.
proof fn lemma_full_rw_full(s: &Store, s2: &Store, r: Rw)
    requires
        fin(s),
        fin(s2),
        extends(s, s2),
    ensures
        full_rw(s2, full_rw(s, r)) == full_rw(s2, r),
        free_rw(s, full_rw(s, r)),
        rw_fin(s2, full_rw(s, r)),
{
    let t = Typ::Record(r);
    lemma_res_of_stuck(s, t);
    lemma_res_of_stuck(s2, t);
    lemma_full_record(s, t, r);
    lemma_full_record(s2, t, r);
    lemma_full_full(s, s2, t);
    lemma_full_free(s, t);
    let u = Typ::Record(full_rw(s, r));
    lemma_res_of_stuck(s2, u);
    lemma_full_record(s2, u, full_rw(s, r));
    lemma_row_fin(s2, u);
}

/// The discipline a call hands on composes: what the first call's old variables read as is, in
/// the second's store, read further by the second.
pub proof fn lemma_fd_carries_trans(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs1: Set<u32>,
    fs2: Set<u32>,
    lim: int,
    lim1: int,
)
    requires
        fin(s1),
        fin(s2),
        extends(s1, s2),
        fd_carries(s0, s1, fs, fs1, lim),
        fd_carries(s1, s2, fs1, fs2, lim1),
        s1.wf(),
        lim <= s1.limit(),
        s1.limit() <= lim1,
    ensures
        fd_carries(s0, s2, fs, fs2, lim),
{
    lemma_full_vars_below(s0, s1, lim, lim1);
    assert forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies fd_var(fs, fs2, v, full(s2, Typ::Var(v))) by {
        let x = Typ::Var(v);
        let u1 = full(s1, x);
        assert(fd_var(fs, fs1, v, u1));
        assert(typ_below(u1, lim1));
        lemma_full_free(s1, x);
        lemma_full_full(s1, s2, x);
        if fs.contains(v) {
            lemma_fd_carry_flag(s1, s2, fs1, fs2, lim1, u1);
        } else {
            lemma_fd_carry_t(s1, s2, fs1, fs2, lim1, u1);
        }
    }
    assert forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies fd_rw(fs2, full_rw(s2, Rw::Var(w))) by {
        let r = Rw::Var(w);
        let u1 = full_rw(s1, r);
        assert(fd_rw(fs1, u1));
        assert(rw_below(u1, lim1));
        lemma_full_rw_full(s1, s2, r);
        lemma_fd_carry_rw(s1, s2, fs1, fs2, lim1, u1);
    }
}

/// The image of a type under `sg` and the image of its reading in a later store under `sg2` are
/// equal up to `req`, given what the call carries for the variables in it: `lemma_apply_reads`
/// across a call. Its presences are `Unit` or `Bool` under `sg` and its flags are leaves, for the
/// reasons `lemma_apply_reads` gives.
proof fn lemma_carry_kall(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    t: Typ,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        typ_below(t, lim),
        free_t(s, t),
        ps_a(sg, t),
        flags_leaf(t),
    ensures
        kall(apply(sg, t), apply(sg2, full(s2, t))),
    decreases t, 1nat,
{
    match t {
        Typ::Var(v) => {},
        Typ::Func(xs, r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_func(s2, t, xs, *r);
            let u = full(s2, t);
            let (us, ur) = (u->Func_0, *u->Func_1);
            assert(u == Typ::Func(us, Box::new(ur)));
            lemma_ps_func(sg, xs, *r);
            let (at, au) = (apply(sg, t), apply(sg2, u));
            assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kall(
                at->Func_0[i],
                au->Func_0[i],
            ) by {
                assert(typ_below(xs[i], lim));
                assert(free_t(s, xs[i]));
                assert(flags_leaf(xs[i]));
                lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, xs[i]);
            }
            lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, *r);
            lemma_kall_func(at->Func_0, *at->Func_1, au->Func_0, *au->Func_1);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_carry_kall_rw(s, s2, fs, fs2, sg, sg2, lim, r);
            lemma_kall_rows(apply_rw(sg, r), apply_rw(sg2, full_rw(s2, r)));
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_carry_kall_rw(s, s2, fs, fs2, sg, sg2, lim, r);
            lemma_kall_rows(apply_rw(sg, r), apply_rw(sg2, full_rw(s2, r)));
        },
        _ => {
            lemma_full_leaf(s2, t);
            lemma_kall_refl(t);
        },
    }
}

proof fn lemma_carry_kall_rw(
    s: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    lim: int,
    r: Rw,
)
    requires
        fin(s2),
        carries(s, s2, fs, fs2, sg, sg2, lim),
        rw_below(r, lim),
        free_rw(s, r),
        rw_fin(s2, r),
        psr_a(sg, r),
        flags_leaf_rw(r),
    ensures
        kr_all(apply_rw(sg, r), apply_rw(sg2, full_rw(s2, r))),
    decreases r, 1nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, *t);
            lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, *f);
            lemma_carry_kall_rw(s, s2, fs, fs2, sg, sg2, lim, *rest);
            lemma_kr_all_cons(
                l,
                apply(sg, *t),
                apply(sg, *f),
                apply_rw(sg, *rest),
                apply(sg2, full(s2, *t)),
                apply(sg2, full(s2, *f)),
                apply_rw(sg2, full_rw(s2, *rest)),
            );
        },
        Rw::Maybe(l, q, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_maybe(s2, r, l, *q, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_carry_pres(s, s2, fs, fs2, sg, sg2, lim, *q);
            let pp = apply(sg, *q);
            lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, *t);
            lemma_carry_kall(s, s2, fs, fs2, sg, sg2, lim, *f);
            lemma_carry_kall_rw(s, s2, fs, fs2, sg, sg2, lim, *rest);
            lemma_kr_all_cons_maybe(
                l,
                pp,
                apply(sg, *t),
                apply(sg, *f),
                apply_rw(sg, *rest),
                apply(sg2, full(s2, *t)),
                apply(sg2, full(s2, *f)),
                apply_rw(sg2, full_rw(s2, *rest)),
            );
        },
        Rw::Var(w) => {},
        Rw::Empty => {
            lemma_full_rw_leaf(s2, r);
            lemma_kr_all_refl(r);
        },
    }
}

/// Step 2 of `UnifierMostGeneral` for a call from `s0` to `s` on `a` and `b`, under a `sg` that
/// unifies them: a re-choice `sg1` of `sg` on the inputs, and a `sg2` that respects `s`, agrees
/// with `sg1` on the old variables, and with it carries the premises and the flag discipline from
/// `s0` to `s`.
#[verifier::opaque]
pub open spec fn mg_step(s0: &Store, s: &Store, fs: Set<u32>, sg: Subst, a: Typ, b: Typ) -> bool {
    exists|sg1: Subst, sg2: Subst, fs2: Set<u32>|
        #![trigger re_choice(s0, sg, sg1, a, b), respects(sg2, s), carries(
            s0,
            s,
            fs,
            fs2,
            sg1,
            sg2,
            s0.limit(),
        )]
        {
            &&& re_choice(s0, sg, sg1, a, b)
            &&& respects(sg2, s)
            &&& agree(sg1, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
        }
}

/// Step 2 in `unify_plain`'s bind arm: `tx` reads as the free variable `x` and `tt0` as `tt`, and
/// the bind of `x` to `tt` makes `s`. The re-choice is empty and `sg` itself is the witness; the
/// discipline on `tx` keeps `x` out of `fs`.
pub proof fn lemma_mg_bind(
    s0: &Store,
    s: &Store,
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
        fin(s0),
        fin(s),
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        respects(sg, s),
        prem_one(s0, sg, tt0),
        fd_t(fs, full(s0, tx)),
        fd_t(fs, full(s0, tt0)),
    ensures
        mg_step(s0, s, fs, sg, a, b),
{
    reveal(mg_step);
    lemma_res_stuck(s0, tx, Typ::Var(x));
    lemma_res_of_stuck(s0, Typ::Var(x));
    lemma_full_res_eq(s0, tx, Typ::Var(x));
    lemma_full_leaf(s0, Typ::Var(x));
    lemma_res_stuck(s0, tt0, tt);
    lemma_res_of_stuck(s0, tt);
    lemma_full_res_eq(s0, tt0, tt);
    lemma_fd_flags_leaf(fs, full(s0, tt));
    lemma_carries_bind(s0, s, fs, sg, s0.limit(), x, tt);
    lemma_re_choice_empty(s0, sg, a, b);
    lemma_agree_refl(sg, s0.limit());
    assert(re_choice(s0, sg, sg, a, b) && respects(sg, s) && carries(
        s0,
        s,
        fs,
        fs,
        sg,
        sg,
        s0.limit(),
    ));
}

/// What step 2 asks of a call's inputs: `sg` respects the store and unifies them, the store is
/// finite, and the flag discipline, premises 2 to 5, `meets_agree` and `rows_nodup` hold of their
/// readings.
#[verifier::opaque]
pub open spec fn mg_pre(s0: &Store, fs: Set<u32>, sg: Subst, a: Typ, b: Typ) -> bool {
    &&& respects(sg, s0)
    &&& unifies(sg, a, b)
    &&& fin(s0)
    &&& flag_disc(s0, fs, a, b)
    &&& prem_pair(s0, sg, a, b)
    &&& meets_agree(s0, sg, full(s0, a), full(s0, b))
    &&& rows_nodup(full(s0, a))
    &&& rows_nodup(full(s0, b))
}

/// Step 2 for a call from `s0` to `s` on `a` and `b`, under every `fs` and `sg` its premises admit.
/// Opaque so that `unify_plain` and `bind_var`, which state it, do not unfold it.
#[verifier::opaque]
pub open spec fn mg_call(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) ==> mg_step(s0, s, fs, sg, a, b)
}

/// `lemma_mg_bind` for every `fs` and `sg` that `unify_plain`'s claim covers.
pub proof fn lemma_mg_bind_arm(
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        tx == a && tt0 == b || tx == b && tt0 == a,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s),
    ensures
        mg_out(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        lemma_mg_bind(s0, s, fs, sg, a, b, tx, tt0, x, tt);
    }
    if xf_in(s0, a, b) {
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, a, b)]
            mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
            reveal(mg_pre_xf);
            lemma_mg_bind(s0, s, fs, sg, a, b, tx, tt0, x, tt);
        }
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_xf_keeps_bind(s0, s, x, tt);
    }
}

/// The pairs whose step 2 `unify_plain` states: one side reads as a variable and the other as
/// neither that variable nor a record, so a clean run on them is `bind_var`'s; or both inputs
/// read with only closed records and variants of entries of certain presence (`xf_in`), so a
/// clean run on them takes only the bind, function, row and constant arms.
pub open spec fn mg_arm(s: &Store, a: Typ, b: Typ) -> bool {
    ||| match (res(s, a), res(s, b)) {
        (Some(Typ::Var(x)), Some(t)) => t != Typ::Var(x) && !(t is Record),
        (Some(t), Some(Typ::Var(x))) => t != Typ::Var(x) && !(t is Record),
        _ => false,
    }
    ||| xf_in(s, a, b)
}

/// `t` has no recursive type in it, and every record and variant in it has only entries of
/// certain presence (`xf_rw`), ending in the empty row or a row variable. A flag is not asked
/// about.
pub open spec fn xf_t(t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => (forall|i: int| 0 <= i < xs.len() ==> xf_t(#[trigger] xs[i])) && xf_t(
            *r,
        ),
        Typ::Record(r) | Typ::Variant(r) => xf_rw(r),
        Typ::Rec(..) => false,
        _ => true,
    }
}

pub open spec fn xf_rw(r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => xf_t(*t) && xf_rw(*rest),
        Rw::Maybe(..) => false,
        _ => true,
    }
}

/// The inputs of a call, read through a finite store, are in the class `xf_t`.
pub open spec fn xf_in(s: &Store, a: Typ, b: Typ) -> bool {
    &&& fin(s)
    &&& xf_t(full(s, a))
    &&& xf_t(full(s, b))
}

/// Every old variable that `s` leaves free reads in `s2` as a type in the class `xf_t`, and every
/// old row variable as a row in it.
pub open spec fn xf_keeps(s: &Store, s2: &Store) -> bool {
    &&& forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < s.limit() && bound(s, v) is None ==> xf_t(full(s2, Typ::Var(v)))
    &&& forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < s.limit() && rbound(s, w) is None ==> xf_rw(full_rw(s2, Rw::Var(w)))
}

/// `mg_pre` without `rows_agree` and `rows_nodup`. The parts of a call do not inherit
/// `rows_agree` (`example_rows_agree_not_through_binding`), and on inputs in the class `xf_t` no
/// arm asks either: every entry is present, so `unifies` alone pairs the fields.
#[verifier::opaque]
pub open spec fn mg_pre_xf(s0: &Store, fs: Set<u32>, sg: Subst, a: Typ, b: Typ) -> bool {
    &&& respects(sg, s0)
    &&& unifies(sg, a, b)
    &&& fin(s0)
    &&& flag_disc(s0, fs, a, b)
    &&& prem_one(s0, sg, a)
    &&& prem_one(s0, sg, b)
}

/// `mg_call` under `mg_pre_xf`.
#[verifier::opaque]
pub open spec fn mg_call_xf(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> mg_step(s0, s, fs, sg, a, b)
}

/// What `unify_plain` states of a clean run on a pair `mg_arm` admits: step 2, and, when the
/// inputs are in the class `xf_t`, step 2 under `mg_pre_xf` and the class kept by what the old
/// variables read as. The second part is what lets the function and record arms hand their
/// premises to each sub-pair.
#[verifier::opaque]
pub open spec fn mg_out(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& mg_call(s0, s, a, b)
    &&& xf_in(s0, a, b) ==> mg_call_xf(s0, s, a, b) && xf_keeps(s0, s)
}

/// The most-general claim of V3 (#1021) with nothing opaque: what `unify_plain`'s `mg_out` says
/// of a clean plain run from `s0` to `s` on a pair `mg_arm` admits. Every `fs` and `sg` that meet
/// the premises of `UnifierMostGeneral`, as Verus states them on the inputs' readings, have a
/// re-choice `sg1` and an extension `sg2` of it that respects the final store and carries the
/// premises to the next call.
pub open spec fn most_general(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger respects(sg, s0), flag_disc(s0, fs, a, b)]
        {
            &&& respects(sg, s0)
            &&& unifies(sg, a, b)
            &&& fin(s0)
            &&& flag_disc(s0, fs, a, b)
            &&& prem_pair(s0, sg, a, b)
            &&& meets_agree(s0, sg, full(s0, a), full(s0, b))
            &&& rows_nodup(full(s0, a))
            &&& rows_nodup(full(s0, b))
        } ==> exists|sg1: Subst, sg2: Subst, fs2: Set<u32>|
            #![trigger re_choice(s0, sg, sg1, a, b), respects(sg2, s), carries(
                s0,
                s,
                fs,
                fs2,
                sg1,
                sg2,
                s0.limit(),
            )]
            {
                &&& re_choice(s0, sg, sg1, a, b)
                &&& respects(sg2, s)
                &&& agree(sg1, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
            }
}

pub proof fn lemma_most_general(s0: &Store, s: &Store, a: Typ, b: Typ)
    requires
        mg_out(s0, s, a, b),
    ensures
        most_general(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger respects(sg, s0), flag_disc(s0, fs, a, b)]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && flag_disc(s0, fs, a, b) && prem_pair(
            s0,
            sg,
            a,
            b,
        ) && meets_agree(s0, sg, full(s0, a), full(s0, b)) && rows_nodup(full(s0, a))
            && rows_nodup(full(s0, b)) implies exists|sg1: Subst, sg2: Subst, fs2: Set<u32>|
        #![trigger re_choice(s0, sg, sg1, a, b), respects(sg2, s), carries(
            s0,
            s,
            fs,
            fs2,
            sg1,
            sg2,
            s0.limit(),
        )]
        {
            &&& re_choice(s0, sg, sg1, a, b)
            &&& respects(sg2, s)
            &&& agree(sg1, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
        } by {
        reveal(mg_pre);
        assert(mg_pre(s0, fs, sg, a, b));
        reveal(mg_step);
    }
}

/// `sg2` respects `s`, agrees with `sg` below the old limit, and with it carries from `s0`.
pub open spec fn grow_wit(s0: &Store, s: &Store, fs: Set<u32>, sg: Subst) -> bool {
    exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s, fs, fs2, sg, sg2, s0.limit())]
        {
            &&& respects(sg2, s)
            &&& agree(sg, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
        }
}

/// What `surface` hands on from a row in the class `xf_t` in which it finds `l`, growing the row's
/// variable if it must: the old variables keep the class, and every `sg` that respects `s0` and
/// has `l` in the row's image has a witness in `s`.
#[verifier::opaque]
pub open spec fn grow_out(s0: &Store, s: &Store, row: Rw, l: Seq<char>) -> bool {
    &&& xf_keeps(s0, s)
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some ==> grow_wit(s0, s, fs, sg)
}

/// `surface` past an entry of another label: what it hands on from the rest it hands on from the
/// row, since a row whose image has `l` has a rest whose image has it.
proof fn lemma_grow_out_past(
    s0: &Store,
    s: &Store,
    row: Rw,
    l2: Seq<char>,
    f: Typ,
    m: Typ,
    rr: Rw,
    l: Seq<char>,
)
    requires
        rres(s0, row) == Some(Rw::Ext(l2, Box::new(f), Box::new(m), Box::new(rr))),
        l2 != l,
        grow_out(s0, s, rr, l),
    ensures
        grow_out(s0, s, row, l),
{
    reveal(grow_out);
    let cur = Rw::Ext(l2, Box::new(f), Box::new(m), Box::new(rr));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some implies grow_wit(
        s0,
        s,
        fs,
        sg,
    ) by {
        lemma_apply_rres(sg, s0, row, cur);
        lemma_rfind_some_kr(apply_rw(sg, row), apply_rw(sg, cur), l);
        assert(rfind_t(apply_rw(sg, rr), l) is Some);
    }
}

/// `surface`'s growth of the unkinded row variable `v`, which the row resolves to, by an entry of
/// `l` on the fresh ids `first`, `first + 1` and `first + 2`. The witness gives the fresh field, flag
/// and rest what the image of `v` has at `l`; the fresh flag variable joins the flag variables.
proof fn lemma_grow_out_grown(s0: &Store, s: &Store, row: Rw, v: u32, first: u32, l: Seq<char>)
    requires
        s0.wf(),
        fin(s0),
        fin(s),
        first as int == s0.limit(),
        first + 3 < u32::MAX,
        v < s0.limit(),
        rres(s0, row) == Some(Rw::Var(v)),
        !s0.lacks_at(v, u32::MAX, l),
        forall|w: u32| #[trigger] bound(s, w) == bound(s0, w),
        forall|w: u32| w != v ==> #[trigger] rbound(s, w) == rbound(s0, w),
        bnd_ok(
            s0,
            s,
            Tgt::Row(v),
            Typ::Unit,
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
    ensures
        grow_out(s0, s, row, l),
{
    reveal(grow_out);
    let lim = s0.limit();
    let g = Rw::Ext(
        l,
        Box::new(Typ::Var(first)),
        Box::new(Typ::Var((first + 2) as u32)),
        Box::new(Rw::Var((first + 1) as u32)),
    );
    s0.lemma_unbound_above(first);
    s0.lemma_unbound_above((first + 1) as u32);
    s0.lemma_unbound_above((first + 2) as u32);
    lemma_fd_grown(s0, s, Set::empty(), lim, v, first, l);
    assert(full_rw(s, Rw::Var(v)) == g);
    assert forall|x: u32|
        #![trigger full(s, Typ::Var(x))]
        x < lim && bound(s0, x) is None implies full(s, Typ::Var(x)) == Typ::Var(x) by {
        lemma_full_leaf(s, Typ::Var(x));
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < lim && rbound(s0, w) is None && w != v implies full_rw(s, Rw::Var(w)) == Rw::Var(w) by {
        lemma_full_rw_leaf(s, Rw::Var(w));
    }
    assert(xf_rw(g)) by {
        reveal_with_fuel(xf_rw, 2);
    }
    assert(xf_keeps(s0, s));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some implies grow_wit(
        s0,
        s,
        fs,
        sg,
    ) by {
        lemma_apply_rres(sg, s0, row, Rw::Var(v));
        lemma_rfind_some_kr(apply_rw(sg, row), (sg.row)(v), l);
        let (ft, fm, fr) = rfind_t((sg.row)(v), l)->Some_0;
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
        assert(rbound(s, v) == Some(g));
        lemma_grow_respects(sg, sg2, s0, s, v, first, l, ft, fm, fr);
        assert(agree(sg, sg2, lim));
        let fs2 = fs.remove(first).insert((first + 2) as u32);
        lemma_fd_grown(s0, s, fs, lim, v, first, l);
        assert forall|x: u32|
            #![trigger full(s, Typ::Var(x))]
            x < lim && bound(s0, x) is None implies {
            &&& kall((sg.ty)(x), apply(sg2, full(s, Typ::Var(x))))
            &&& ps_a(sg2, full(s, Typ::Var(x)))
            &&& ld_t(s, sg2, full(s, Typ::Var(x)))
            &&& af_t(sg2, full(s, Typ::Var(x)))
        } by {
            assert(sub_ty(sg2, x) == sub_ty(sg, x));
            lemma_kall_refl((sg.ty)(x));
        }
        assert forall|w: u32|
            #![trigger full_rw(s, Rw::Var(w))]
            w < lim && rbound(s0, w) is None implies {
            &&& kr_all((sg.row)(w), apply_rw(sg2, full_rw(s, Rw::Var(w))))
            &&& psr_a(sg2, full_rw(s, Rw::Var(w)))
            &&& ldr_d(s, sg2, full_rw(s, Rw::Var(w)))
            &&& afr_t(sg2, full_rw(s, Rw::Var(w)))
        } by {
            assert(sub_row(sg2, w) == sub_row(sg, w));
            if w == v {
                assert(kr_all((sg2.row)(v), apply_rw(sg2, g)));
                reveal_with_fuel(psr_a, 2);
                reveal_with_fuel(ldr_d, 2);
                reveal_with_fuel(afr_t, 2);
            } else {
                lemma_kr_all_refl((sg.row)(w));
            }
        }
        assert forall|w: u32, l2: Seq<char>|
            #![trigger s0.lacks_at(w, u32::MAX, l2)]
            w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l2) implies rl_d(
            s,
            full_rw(s, Rw::Var(w)),
            l2,
        ) by {
            assert(s.lacks_at(w, u32::MAX, l2));
            if w == v {
                assert(l2 != l);
                assert(s.lacks_at((first + 1) as u32, u32::MAX, l2));
                reveal_with_fuel(rl_d, 2);
            }
        }
        assert(carries(s0, s, fs, fs2, sg, sg2, lim));
    }
}

/// A `surface` that leaves the store as it was.
proof fn lemma_grow_out_refl(s0: &Store, row: Rw, l: Seq<char>)
    ensures
        grow_out(s0, s0, row, l),
{
    reveal(grow_out);
    lemma_xf_keeps_refl(s0);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger grow_wit(s0, s0, fs, sg)]
        respects(sg, s0) && rfind_t(apply_rw(sg, row), l) is Some implies grow_wit(
        s0,
        s0,
        fs,
        sg,
    ) by {
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
    }
}

/// The function or record arm part way through: under every `fs` and `sg` that `mg_pre_xf` admits
/// for the whole pair, some `sg2` respects `s`, agrees with `sg` below the old limit, and carries
/// the premises from `s0`. The re-choice is empty, since a type in the class `xf_t` has no dead
/// place (`lemma_re_choice_xf`).
#[verifier::opaque]
pub open spec fn mg_mid(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> exists|sg2: Subst, fs2: Set<u32>|
            #![trigger carries(s0, s, fs, fs2, sg, sg2, s0.limit())]
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            }
}

/// The `k`-th pair `unify_funcs` hands to `unify_plain`: an argument of `q` against the same
/// argument of `p`, or, at `k` equal to the arity, the results.
pub open spec fn fn_sub(p: Ty, q: Ty, k: int) -> (Typ, Typ) {
    if k < p->Func_0@.len() {
        (typ_of(q->Func_0@[k]), typ_of(p->Func_0@[k]))
    } else {
        (ret_typ(p), ret_typ(q))
    }
}

/// A call that changes nothing carries everything, with `sg` as its own witness.
proof fn lemma_carries_refl(s0: &Store, fs: Set<u32>, sg: Subst, lim: int)
    ensures
        carries(s0, s0, fs, fs, sg, sg, lim),
{
    assert forall|v: u32|
        #![trigger full(s0, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies full(s0, Typ::Var(v)) == Typ::Var(v) && kall(
        (sg.ty)(v),
        apply(sg, Typ::Var(v)),
    ) by {
        lemma_full_leaf(s0, Typ::Var(v));
        lemma_kall_refl((sg.ty)(v));
    }
    assert forall|w: u32|
        #![trigger full_rw(s0, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies full_rw(s0, Rw::Var(w)) == Rw::Var(w) && kr_all(
        (sg.row)(w),
        apply_rw(sg, Rw::Var(w)),
    ) by {
        lemma_full_rw_leaf(s0, Rw::Var(w));
        lemma_kr_all_refl((sg.row)(w));
    }
    assert forall|w: u32, l: Seq<char>|
        #![trigger s0.lacks_at(w, u32::MAX, l)]
        w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l) implies rl_d(
        s0,
        full_rw(s0, Rw::Var(w)),
        l,
    ) by {
        lemma_full_rw_leaf(s0, Rw::Var(w));
    }
}

proof fn lemma_xf_keeps_refl(s0: &Store)
    ensures
        xf_keeps(s0, s0),
{
    assert forall|v: u32|
        #![trigger full(s0, Typ::Var(v))]
        v < s0.limit() && bound(s0, v) is None implies xf_t(full(s0, Typ::Var(v))) by {
        lemma_full_leaf(s0, Typ::Var(v));
    }
    assert forall|w: u32|
        #![trigger full_rw(s0, Rw::Var(w))]
        w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s0, Rw::Var(w))) by {
        lemma_full_rw_leaf(s0, Rw::Var(w));
    }
}

/// `mg_step` with the empty re-choice.
proof fn lemma_mg_step_empty(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg2: Subst,
    a: Typ,
    b: Typ,
)
    requires
        respects(sg2, s),
        agree(sg, sg2, s0.limit()),
        carries(s0, s, fs, fs2, sg, sg2, s0.limit()),
    ensures
        mg_step(s0, s, fs, sg, a, b),
{
    reveal(mg_step);
    lemma_re_choice_empty(s0, sg, a, b);
    assert(re_choice(s0, sg, sg, a, b) && respects(sg2, s) && carries(
        s0,
        s,
        fs,
        fs2,
        sg,
        sg2,
        s0.limit(),
    ));
}

/// A clean run that leaves the store as it was: `unify_plain`'s constant arms and a variable
/// against itself.
pub proof fn lemma_mg_refl(s0: &Store, a: Typ, b: Typ)
    ensures
        mg_out(s0, s0, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s0, fs, sg, a, b) by {
        reveal(mg_pre);
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
        lemma_mg_step_empty(s0, s0, fs, fs, sg, sg, a, b);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s0, fs, sg, a, b) by {
        reveal(mg_pre_xf);
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
        lemma_mg_step_empty(s0, s0, fs, fs, sg, sg, a, b);
    }
    lemma_xf_keeps_refl(s0);
}

/// `t` in the class `xf_t`, and what its variables read as in `s2` too: `full(s2, t)` is.
proof fn lemma_xf_carry(s: &Store, s2: &Store, t: Typ)
    requires
        fin(s2),
        xf_keeps(s, s2),
        xf_t(t),
        free_t(s, t),
        typ_below(t, s.limit()),
    ensures
        xf_t(full(s2, t)),
    decreases t, 1nat,
{
    match t {
        Typ::Var(v) => {},
        Typ::Func(xs, r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_func(s2, t, xs, *r);
            let u = full(s2, t);
            let (us, ur) = (u->Func_0, *u->Func_1);
            assert(u == Typ::Func(us, Box::new(ur)));
            assert forall|i: int| #![trigger us[i]] 0 <= i < us.len() implies xf_t(us[i]) by {
                assert(typ_below(xs[i], s.limit()));
                assert(free_t(s, xs[i]));
                assert(xf_t(xs[i]));
                lemma_xf_carry(s, s2, xs[i]);
            }
            lemma_xf_carry(s, s2, *r);
        },
        Typ::Record(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_record(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_xf_carry_rw(s, s2, r);
        },
        Typ::Variant(r) => {
            lemma_res_of_stuck(s2, t);
            lemma_full_variant(s2, t, r);
            lemma_row_fin(s2, t);
            lemma_xf_carry_rw(s, s2, r);
        },
        _ => {
            lemma_full_leaf(s2, t);
        },
    }
}

proof fn lemma_xf_carry_rw(s: &Store, s2: &Store, r: Rw)
    requires
        fin(s2),
        xf_keeps(s, s2),
        xf_rw(r),
        free_rw(s, r),
        rw_below(r, s.limit()),
        rw_fin(s2, r),
    ensures
        xf_rw(full_rw(s2, r)),
    decreases r, 0nat,
{
    match r {
        Rw::Ext(l, t, f, rest) => {
            lemma_rres_of_stuck(s2, r);
            lemma_full_rw_ext(s2, r, l, *t, *f, *rest);
            lemma_rest_fin(s2, r);
            lemma_xf_carry(s, s2, *t);
            lemma_xf_carry_rw(s, s2, *rest);
        },
        Rw::Var(w) => {},
        _ => {
            lemma_full_rw_leaf(s2, r);
        },
    }
}

/// A type that resolves to a recursive type is not in the class `xf_t`.
pub proof fn lemma_xf_head(s: &Store, t: Typ, h: Typ)
    requires
        fin(s),
        res(s, t) == Some(h),
        h is Rec,
    ensures
        !xf_t(full(s, t)),
{
    lemma_full_reads(s, t);
    let n = choose|n: nat| reads(s, t, full(s, t), n);
    assert(full(s, t) == h);
}

/// The bind of `x` to `tt`, in the class `xf_t`: every old variable reads in the class after it.
proof fn lemma_xf_keeps_bind(s0: &Store, s: &Store, x: u32, tt: Typ)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        xf_t(full(s0, tt)),
    ensures
        xf_keeps(s0, s),
{
    let u = full(s0, tt);
    lemma_full_reads(s0, tt);
    let n = choose|n: nat| reads(s0, tt, u, n);
    assert(leaf_free(u, Tgt::Ty(x)));
    lemma_reads_bind(s0, s, Tgt::Ty(x), tt, u, n);
    lemma_full_is(s, tt, u, n);
    lemma_res_step(s, x, tt);
    lemma_full_res_eq(s, Typ::Var(x), tt);
    assert forall|v: u32|
        #![trigger full(s, Typ::Var(v))]
        v < s0.limit() && bound(s0, v) is None implies xf_t(full(s, Typ::Var(v))) by {
        if v != x {
            assert(bound(s, v) == bound(s0, v));
            lemma_full_leaf(s, Typ::Var(v));
        }
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s, Rw::Var(w))) by {
        assert(leaf_free_rw(Rw::Var(w), Tgt::Ty(x)));
        assert(rbound(s, w) == rbound(s0, w));
        lemma_full_rw_leaf(s, Rw::Var(w));
    }
}

/// The function arm starts with the store as it was.
proof fn lemma_mg_mid_start(s0: &Store, a: Typ, b: Typ)
    ensures
        mg_mid(s0, s0, a, b),
        xf_keeps(s0, s0),
{
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s0, fs, fs2, sg, sg2, s0.limit())]
        {
            &&& respects(sg2, s0)
            &&& agree(sg, sg2, s0.limit())
            &&& carries(s0, s0, fs, fs2, sg, sg2, s0.limit())
        } by {
        reveal(mg_pre_xf);
        lemma_carries_refl(s0, fs, sg, s0.limit());
        lemma_agree_refl(sg, s0.limit());
    }
    lemma_xf_keeps_refl(s0);
}

/// The `k`-th sub-pair of a function pair with no rows, read in a later store whose old
/// variables read with no rows: below the old limit, and with no rows itself.
proof fn lemma_mg_func_sub(s0: &Store, s1: &Store, tp: Typ, tq: Typ, p: Ty, q: Ty, k: int)
    requires
        s0.wf(),
        fin(s1),
        extends(s0, s1),
        p is Func,
        q is Func,
        p->Func_0@.len() == q->Func_0@.len(),
        0 <= k <= p->Func_0@.len(),
        res(s0, tp) == Some(typ_of(p)),
        res(s0, tq) == Some(typ_of(q)),
        typ_below(typ_of(p), s0.limit()),
        typ_below(typ_of(q), s0.limit()),
        xf_in(s0, tp, tq),
        xf_keeps(s0, s1),
    ensures
        typ_below(fn_sub(p, q, k).0, s0.limit()),
        typ_below(fn_sub(p, q, k).1, s0.limit()),
        xf_t(full(s0, fn_sub(p, q, k).0)),
        xf_t(full(s0, fn_sub(p, q, k).1)),
        xf_in(s1, fn_sub(p, q, k).0, fn_sub(p, q, k).1),
{
    let (u, v) = fn_sub(p, q, k);
    let n = p->Func_0@.len();
    lemma_func_parts(p, s0.limit());
    lemma_func_parts(q, s0.limit());
    let (xt, yt) = (args_of(p, n), args_of(q, n));
    lemma_full_func(s0, tp, xt, ret_typ(p));
    lemma_full_func(s0, tq, yt, ret_typ(q));
    let (fp, fq) = (full(s0, tp), full(s0, tq));
    assert(fp == Typ::Func(fp->Func_0, fp->Func_1));
    assert(fq == Typ::Func(fq->Func_0, fq->Func_1));
    if k < n {
        assert(xf_t(fq->Func_0[k]));
        assert(xf_t(fp->Func_0[k]));
    }
    lemma_full_free(s0, u);
    lemma_full_free(s0, v);
    lemma_full_below(s0, u, s0.limit());
    lemma_full_below(s0, v, s0.limit());
    lemma_full_full(s0, s1, u);
    lemma_full_full(s0, s1, v);
    lemma_xf_carry(s0, s1, full(s0, u));
    lemma_xf_carry(s0, s1, full(s0, v));
}

/// One sub-call of the function arm: `mg_mid` and `xf_keeps` pass from `s1` to `s2`.
proof fn lemma_mg_func_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    tp: Typ,
    tq: Typ,
    p: Ty,
    q: Ty,
    k: int,
)
    requires
        s0.wf(),
        s1.wf(),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        p is Func,
        q is Func,
        p->Func_0@.len() == q->Func_0@.len(),
        0 <= k <= p->Func_0@.len(),
        res(s0, tp) == Some(typ_of(p)),
        res(s0, tq) == Some(typ_of(q)),
        typ_below(typ_of(p), s0.limit()),
        typ_below(typ_of(q), s0.limit()),
        xf_in(s0, tp, tq),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, tp, tq),
        mg_out(s1, s2, fn_sub(p, q, k).0, fn_sub(p, q, k).1),
    ensures
        mg_mid(s0, s2, tp, tq),
        xf_keeps(s0, s2),
{
    let (u, v) = fn_sub(p, q, k);
    let n = p->Func_0@.len();
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    lemma_mg_func_sub(s0, s1, tp, tq, p, q, k);
    reveal(mg_out);
    assert(mg_call_xf(s1, s2, u, v) && xf_keeps(s1, s2));
    lemma_func_parts(p, lim0);
    lemma_func_parts(q, lim0);
    let (xt, yt) = (args_of(p, n), args_of(q, n));
    lemma_xf_keeps_trans(s0, s1, s2);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, tp, tq)]
        mg_pre_xf(s0, fs, sg, tp, tq) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s2, fs, fs2, sg, sg2, lim0)]
        {
            &&& respects(sg2, s2)
            &&& agree(sg, sg2, lim0)
            &&& carries(s0, s2, fs, fs2, sg, sg2, lim0)
        } by {
        reveal(mg_pre_xf);
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_func_unifies(sg, s0, tp, tq, p, q);
        assert(unifies(sg, u, v));
        lemma_apply_agree(sg, sg1, lim0, u);
        lemma_apply_agree(sg, sg1, lim0, v);
        lemma_full_func(s0, tp, xt, ret_typ(p));
        lemma_full_func(s0, tq, yt, ret_typ(q));
        lemma_prem_one_func(s0, sg, tp, xt, ret_typ(p));
        lemma_prem_one_func(s0, sg, tq, yt, ret_typ(q));
        let (fp, fq) = (full(s0, tp), full(s0, tq));
        assert(fp == Typ::Func(fp->Func_0, fp->Func_1));
        assert(fq == Typ::Func(fq->Func_0, fq->Func_1));
        if k < n {
            assert(fd_t(fs, fq->Func_0[k]));
            assert(fd_t(fs, fp->Func_0[k]));
            assert(prem_one(s0, sg, yt[k]));
            assert(prem_one(s0, sg, xt[k]));
        }
        assert(fd_t(fs, full(s0, u)) && fd_t(fs, full(s0, v)));
        assert(prem_one(s0, sg, u) && prem_one(s0, sg, v));
        lemma_full_below(s0, u, lim0);
        lemma_full_below(s0, v, lim0);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, u);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, v);
        assert(mg_pre_xf(s1, fs1, sg1, u, v));
        reveal(mg_call_xf);
        assert(mg_step(s1, s2, fs1, sg1, u, v));
        reveal(mg_step);
        let (sg1r, sg2, fs2) = choose|sg1r: Subst, sg2: Subst, fs2: Set<u32>|
            {
                &&& re_choice(s1, sg1, sg1r, u, v)
                &&& respects(sg2, s2)
                &&& agree(sg1r, sg2, lim1)
                &&& carries(s1, s2, fs1, fs2, sg1r, sg2, lim1)
            };
        reveal(mg_pre_xf);
        lemma_fd_flags_leaf(fs1, full(s1, u));
        lemma_fd_flags_leaf(fs1, full(s1, v));
        lemma_re_choice_xf(s1, sg1, sg1r, u, v);
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs2, sg, sg1, sg2, lim0, lim1);
        lemma_agree_trans(sg, sg1, sg2, lim0, lim1, lim0);
        assert(respects(sg2, s2) && agree(sg, sg2, lim0) && carries(
            s0,
            s2,
            fs,
            fs2,
            sg,
            sg2,
            lim0,
        ));
    }
}

/// The function or record arm at its end: `mg_mid` gives step 2 with the empty re-choice.
proof fn lemma_mg_mid_done(s0: &Store, s: &Store, a: Typ, b: Typ)
    requires
        xf_in(s0, a, b),
        mg_mid(s0, s, a, b),
        xf_keeps(s0, s),
    ensures
        mg_out(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        let (sg2, fs2) = choose|sg2: Subst, fs2: Set<u32>|
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            };
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, a, b);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, a, b));
    }
}

/// What two stores in sequence keep of the class `xf_t` composes.
proof fn lemma_xf_keeps_trans(s0: &Store, s1: &Store, s2: &Store)
    requires
        s1.wf(),
        fin(s1),
        fin(s2),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        xf_keeps(s0, s1),
        xf_keeps(s1, s2),
    ensures
        xf_keeps(s0, s2),
{
    lemma_full_vars_below(s0, s1, s0.limit(), s1.limit());
    assert forall|w: u32|
        #![trigger full(s2, Typ::Var(w))]
        w < s0.limit() && bound(s0, w) is None implies xf_t(full(s2, Typ::Var(w))) by {
        let x = Typ::Var(w);
        assert(xf_t(full(s1, x)));
        lemma_full_free(s1, x);
        lemma_full_full(s1, s2, x);
        lemma_xf_carry(s1, s2, full(s1, x));
    }
    assert forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < s0.limit() && rbound(s0, w) is None implies xf_rw(full_rw(s2, Rw::Var(w))) by {
        let x = Rw::Var(w);
        assert(xf_rw(full_rw(s1, x)));
        lemma_full_rw_full(s1, s2, x);
        lemma_xf_carry_rw(s1, s2, full_rw(s1, x));
    }
}

/// `u` and `v` are a part of the pair `a`, `b`, as the field or the rest of a record's entry is:
/// below the limit, in the class `xf_t`, and, under every `fs` and `sg` that `mg_pre_xf` admits for
/// the pair, made the same and meeting the premises and the discipline.
pub open spec fn xf_part(s0: &Store, a: Typ, b: Typ, u: Typ, v: Typ) -> bool {
    &&& typ_below(u, s0.limit())
    &&& typ_below(v, s0.limit())
    &&& xf_t(full(s0, u))
    &&& xf_t(full(s0, v))
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> {
            &&& unifies(sg, u, v)
            &&& prem_one(s0, sg, u)
            &&& prem_one(s0, sg, v)
            &&& fd_t(fs, full(s0, u))
            &&& fd_t(fs, full(s0, v))
        }
}

/// The same for the method flags of an entry: below the limit and, under every `fs` and `sg` that
/// `mg_pre_xf` admits for the pair, made the same and flags under `fs`.
pub open spec fn flag_part(s0: &Store, a: Typ, b: Typ, m1: Typ, m2: Typ) -> bool {
    &&& typ_below(m1, s0.limit())
    &&& typ_below(m2, s0.limit())
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> {
            &&& unifies(sg, m1, m2)
            &&& fd_flag(fs, full(s0, m1))
            &&& fd_flag(fs, full(s0, m2))
        }
}

/// A part of the pair, read in a later store whose old variables keep the class, is in the class.
proof fn lemma_mg_part_sub(s0: &Store, s1: &Store, a: Typ, b: Typ, u: Typ, v: Typ)
    requires
        s0.wf(),
        fin(s0),
        fin(s1),
        extends(s0, s1),
        xf_part(s0, a, b, u, v),
        xf_keeps(s0, s1),
    ensures
        xf_in(s1, u, v),
{
    lemma_full_free(s0, u);
    lemma_full_free(s0, v);
    lemma_full_below(s0, u, s0.limit());
    lemma_full_below(s0, v, s0.limit());
    lemma_full_full(s0, s1, u);
    lemma_full_full(s0, s1, v);
    lemma_xf_carry(s0, s1, full(s0, u));
    lemma_xf_carry(s0, s1, full(s0, v));
}

/// One sub-call on a part of the pair: `mg_mid` and `xf_keeps` pass from `s1` to `s2`.
proof fn lemma_mg_part_step(s0: &Store, s1: &Store, s2: &Store, a: Typ, b: Typ, u: Typ, v: Typ)
    requires
        s0.wf(),
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        extends(s0, s1),
        extends(s1, s2),
        s0.limit() <= s1.limit(),
        xf_part(s0, a, b, u, v),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, a, b),
        mg_out(s1, s2, u, v),
    ensures
        mg_mid(s0, s2, a, b),
        xf_keeps(s0, s2),
{
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    lemma_mg_part_sub(s0, s1, a, b, u, v);
    reveal(mg_out);
    assert(mg_call_xf(s1, s2, u, v) && xf_keeps(s1, s2));
    lemma_xf_keeps_trans(s0, s1, s2);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s2, fs, fs2, sg, sg2, lim0)]
        {
            &&& respects(sg2, s2)
            &&& agree(sg, sg2, lim0)
            &&& carries(s0, s2, fs, fs2, sg, sg2, lim0)
        } by {
        assert(unifies(sg, u, v) && prem_one(s0, sg, u) && prem_one(s0, sg, v));
        assert(fd_t(fs, full(s0, u)) && fd_t(fs, full(s0, v)));
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_apply_agree(sg, sg1, lim0, u);
        lemma_apply_agree(sg, sg1, lim0, v);
        lemma_full_below(s0, u, lim0);
        lemma_full_below(s0, v, lim0);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, u);
        lemma_prem_carry(s0, s1, fs, fs1, sg, sg1, lim0, v);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s1, fs1, sg1, u, v));
        reveal(mg_call_xf);
        assert(mg_step(s1, s2, fs1, sg1, u, v));
        reveal(mg_step);
        let (sg1r, sg2, fs2) = choose|sg1r: Subst, sg2: Subst, fs2: Set<u32>|
            {
                &&& re_choice(s1, sg1, sg1r, u, v)
                &&& respects(sg2, s2)
                &&& agree(sg1r, sg2, lim1)
                &&& carries(s1, s2, fs1, fs2, sg1r, sg2, lim1)
            };
        reveal(mg_pre_xf);
        lemma_fd_flags_leaf(fs1, full(s1, u));
        lemma_fd_flags_leaf(fs1, full(s1, v));
        lemma_re_choice_xf(s1, sg1, sg1r, u, v);
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs2, sg, sg1, sg2, lim0, lim1);
        lemma_agree_trans(sg, sg1, sg2, lim0, lim1, lim0);
        assert(respects(sg2, s2) && agree(sg, sg2, lim0) && carries(
            s0,
            s2,
            fs,
            fs2,
            sg,
            sg2,
            lim0,
        ));
    }
}

/// Step 2 for `unify_flag` from `s0` to `s` on the flags `a` and `b`: every `sg` that respects
/// `s0`, makes the flags the same and reads them as flags under `fs` respects `s` and is its own
/// witness for what the call carries; and the old variables keep the class `xf_t`.
#[verifier::opaque]
pub open spec fn flag_out(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_flag(fs, full(s0, a)) && fd_flag(
            fs,
            full(s0, b),
        ) ==> respects(sg, s) && carries(s0, s, fs, fs, sg, sg, s0.limit())
    &&& fin(s0) ==> xf_keeps(s0, s)
}

/// A flag run that leaves the store as it was.
proof fn lemma_flag_out_refl(s0: &Store, a: Typ, b: Typ)
    ensures
        flag_out(s0, s0, a, b),
{
    reveal(flag_out);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s0, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_flag(fs, full(s0, a)) && fd_flag(
            fs,
            full(s0, b),
        ) implies respects(sg, s0) && carries(s0, s0, fs, fs, sg, sg, s0.limit()) by {
        lemma_carries_refl(s0, fs, sg, s0.limit());
    }
    lemma_xf_keeps_refl(s0);
}

/// `unify_flag`'s bind of the flag variable `x` to the leaf `tt`: the discipline puts `x` in `fs`
/// and makes `tt` a flag, which has no premise to meet.
proof fn lemma_mg_flag_bind(
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        tx == a && tt0 == b || tx == b && tt0 == a,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        leaf_t(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s),
    ensures
        flag_out(s0, s, a, b),
{
    reveal(flag_out);
    if fin(s0) {
        lemma_res_stuck(s0, tx, Typ::Var(x));
        lemma_res_of_stuck(s0, Typ::Var(x));
        lemma_full_res_eq(s0, tx, Typ::Var(x));
        lemma_full_leaf(s0, Typ::Var(x));
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_full_leaf(s0, tt);
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
            respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_flag(fs, full(s0, a))
                && fd_flag(fs, full(s0, b)) implies respects(sg, s) && carries(
            s0,
            s,
            fs,
            fs,
            sg,
            sg,
            s0.limit(),
        ) by {
            assert(respects(sg, s));
            assert(fd_var(fs, fs, x, full(s0, tt)));
            assert(prem_one(s0, sg, tt));
            lemma_carries_bind(s0, s, fs, sg, s0.limit(), x, tt);
        }
        lemma_xf_keeps_bind(s0, s, x, tt);
    }
}

/// A flag of a part, read in a later store, is a flag under the later set.
proof fn lemma_fd_flag_carry(s: &Store, s2: &Store, fs: Set<u32>, fs2: Set<u32>, lim: int, m: Typ)
    requires
        fin(s),
        fin(s2),
        extends(s, s2),
        fd_carries(s, s2, fs, fs2, lim),
        typ_below(full(s, m), lim),
        fd_flag(fs, full(s, m)),
    ensures
        fd_flag(fs2, full(s2, m)),
{
    let u = full(s, m);
    lemma_full_free(s, m);
    lemma_full_full(s, s2, m);
    if let Typ::Var(v) = u {
        assert(fd_var(fs, fs2, v, full(s2, Typ::Var(v))));
    } else {
        lemma_full_leaf(s2, u);
    }
}

/// One `unify_flag` call on the flags of the pair: `mg_mid` and `xf_keeps` pass from `s1` to `s2`,
/// each `sg1` its own witness.
proof fn lemma_mg_flag_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    a: Typ,
    b: Typ,
    m1: Typ,
    m2: Typ,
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
        flag_part(s0, a, b, m1, m2),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, a, b),
        flag_out(s1, s2, m1, m2),
    ensures
        mg_mid(s0, s2, a, b),
        xf_keeps(s0, s2),
{
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    reveal(flag_out);
    lemma_xf_keeps_trans(s0, s1, s2);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s2, fs, fs2, sg, sg2, lim0)]
        {
            &&& respects(sg2, s2)
            &&& agree(sg, sg2, lim0)
            &&& carries(s0, s2, fs, fs2, sg, sg2, lim0)
        } by {
        assert(unifies(sg, m1, m2) && fd_flag(fs, full(s0, m1)) && fd_flag(fs, full(s0, m2)));
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_apply_agree(sg, sg1, lim0, m1);
        lemma_apply_agree(sg, sg1, lim0, m2);
        lemma_full_below(s0, m1, lim0);
        lemma_full_below(s0, m2, lim0);
        lemma_fd_flag_carry(s0, s1, fs, fs1, lim0, m1);
        lemma_fd_flag_carry(s0, s1, fs, fs1, lim0, m2);
        assert(respects(sg1, s1) && unifies(sg1, m1, m2) && fin(s1));
        assert(fd_flag(fs1, full(s1, m1)) && fd_flag(fs1, full(s1, m2)));
        assert(carries(s1, s2, fs1, fs1, sg1, sg1, lim1));
        assert(respects(sg1, s2));
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs1, sg, sg1, sg1, lim0, lim1);
        lemma_agree_refl(sg1, lim1);
        lemma_agree_trans(sg, sg1, sg1, lim0, lim1, lim0);
        assert(respects(sg1, s2) && agree(sg, sg1, lim0) && carries(
            s0,
            s2,
            fs,
            fs1,
            sg,
            sg1,
            lim0,
        ));
    }
}

/// Step 2 for a presence bind from `s0` to `s` on the presences `a` and `b`: every `sg` that
/// respects `s0`, makes them the same and reads them as types under `fs` respects `s` and is its
/// own witness; and the old variables keep the class `xf_t`.
#[verifier::opaque]
pub open spec fn pres_out(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_t(fs, full(s0, a)) && fd_t(
            fs,
            full(s0, b),
        ) ==> respects(sg, s) && carries(s0, s, fs, fs, sg, sg, s0.limit())
    &&& fin(s0) ==> xf_keeps(s0, s)
}

/// A presence run that leaves the store as it was.
proof fn lemma_pres_out_refl(s0: &Store, a: Typ, b: Typ)
    ensures
        pres_out(s0, s0, a, b),
{
    reveal(pres_out);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger carries(s0, s0, fs, fs, sg, sg, s0.limit())]
        respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_t(fs, full(s0, a)) && fd_t(
            fs,
            full(s0, b),
        ) implies respects(sg, s0) && carries(s0, s0, fs, fs, sg, sg, s0.limit()) by {
        lemma_carries_refl(s0, fs, sg, s0.limit());
    }
    lemma_xf_keeps_refl(s0);
}

/// A bind of the presence variable `x` to the leaf `tt`: the discipline keeps `x` out of `fs`, and
/// a leaf has no premise to meet.
proof fn lemma_mg_pres_bind(
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    tx: Typ,
    tt0: Typ,
    x: u32,
    tt: Typ,
)
    requires
        tx == a && tt0 == b || tx == b && tt0 == a,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        leaf_t(tt),
        bnd_ok(s0, s, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s0, s),
        fin(s0) ==> fin(s),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s),
    ensures
        pres_out(s0, s, a, b),
{
    reveal(pres_out);
    if fin(s0) {
        lemma_res_stuck(s0, tx, Typ::Var(x));
        lemma_res_of_stuck(s0, Typ::Var(x));
        lemma_full_res_eq(s0, tx, Typ::Var(x));
        lemma_full_leaf(s0, Typ::Var(x));
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_full_leaf(s0, tt);
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(s0, s, fs, fs, sg, sg, s0.limit())]
            respects(sg, s0) && unifies(sg, a, b) && fin(s0) && fd_t(fs, full(s0, a)) && fd_t(
                fs,
                full(s0, b),
            ) implies respects(sg, s) && carries(s0, s, fs, fs, sg, sg, s0.limit()) by {
            assert(respects(sg, s));
            assert(fd_var(fs, fs, x, full(s0, tt)));
            assert(prem_one(s0, sg, tt));
            lemma_carries_bind(s0, s, fs, sg, s0.limit(), x, tt);
        }
        lemma_xf_keeps_bind(s0, s, x, tt);
    }
}

/// The presences of an entry, as a part of the pair: below the limit and, under every `fs` and
/// `sg` that `mg_pre_xf` admits for the pair, made the same and types under `fs`.
pub open spec fn pres_part(s0: &Store, a: Typ, b: Typ, p: Typ, q: Typ) -> bool {
    &&& typ_below(p, s0.limit())
    &&& typ_below(q, s0.limit())
    &&& forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) ==> {
            &&& unifies(sg, p, q)
            &&& fd_t(fs, full(s0, p))
            &&& fd_t(fs, full(s0, q))
        }
}

/// One presence bind on the presences of the pair: `mg_mid` and `xf_keeps` pass from `s1` to
/// `s2`, each `sg1` its own witness.
proof fn lemma_mg_pres_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    a: Typ,
    b: Typ,
    p: Typ,
    q: Typ,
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
        pres_part(s0, a, b, p, q),
        xf_keeps(s0, s1),
        mg_mid(s0, s1, a, b),
        pres_out(s1, s2, p, q),
    ensures
        mg_mid(s0, s2, a, b),
        xf_keeps(s0, s2),
{
    let lim0 = s0.limit();
    let lim1 = s1.limit();
    reveal(pres_out);
    lemma_xf_keeps_trans(s0, s1, s2);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies exists|sg2: Subst, fs2: Set<u32>|
        #![trigger carries(s0, s2, fs, fs2, sg, sg2, lim0)]
        {
            &&& respects(sg2, s2)
            &&& agree(sg, sg2, lim0)
            &&& carries(s0, s2, fs, fs2, sg, sg2, lim0)
        } by {
        assert(unifies(sg, p, q) && fd_t(fs, full(s0, p)) && fd_t(fs, full(s0, q)));
        let (sg1, fs1) = choose|sg1: Subst, fs1: Set<u32>|
            {
                &&& respects(sg1, s1)
                &&& agree(sg, sg1, lim0)
                &&& carries(s0, s1, fs, fs1, sg, sg1, lim0)
            };
        lemma_apply_agree(sg, sg1, lim0, p);
        lemma_apply_agree(sg, sg1, lim0, q);
        lemma_full_below(s0, p, lim0);
        lemma_full_below(s0, q, lim0);
        lemma_full_free(s0, p);
        lemma_full_free(s0, q);
        lemma_fd_carry_t(s0, s1, fs, fs1, lim0, full(s0, p));
        lemma_fd_carry_t(s0, s1, fs, fs1, lim0, full(s0, q));
        lemma_full_full(s0, s1, p);
        lemma_full_full(s0, s1, q);
        assert(respects(sg1, s1) && unifies(sg1, p, q) && fin(s1));
        assert(fd_t(fs1, full(s1, p)) && fd_t(fs1, full(s1, q)));
        assert(carries(s1, s2, fs1, fs1, sg1, sg1, lim1));
        assert(respects(sg1, s2));
        lemma_carries_trans(s0, s1, s2, fs, fs1, fs1, sg, sg1, sg1, lim0, lim1);
        lemma_agree_refl(sg1, lim1);
        lemma_agree_trans(sg, sg1, sg1, lim0, lim1, lim0);
        assert(respects(sg1, s2) && agree(sg, sg1, lim0) && carries(
            s0,
            s2,
            fs,
            fs1,
            sg,
            sg1,
            lim0,
        ));
    }
}

/// Step 2 for a call whose inputs need not be in the class `xf_t`: `mg_call`, `mg_call_xf`, and the
/// class kept by what the old variables read as.
#[verifier::opaque]
pub open spec fn mg_res(s0: &Store, s: &Store, a: Typ, b: Typ) -> bool {
    &&& mg_call(s0, s, a, b)
    &&& mg_call_xf(s0, s, a, b)
    &&& xf_keeps(s0, s)
}

/// An arm at its end: `mg_mid` gives step 2 with the empty re-choice, whatever class the inputs
/// are in.
proof fn lemma_mg_mid_res(s0: &Store, s: &Store, a: Typ, b: Typ)
    requires
        mg_mid(s0, s, a, b),
        xf_keeps(s0, s),
    ensures
        mg_res(s0, s, a, b),
{
    reveal(mg_res);
    reveal(mg_call);
    reveal(mg_call_xf);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        let (sg2, fs2) = choose|sg2: Subst, fs2: Set<u32>|
            {
                &&& respects(sg2, s)
                &&& agree(sg, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg, sg2, s0.limit())
            };
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, a, b);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, a, b));
    }
}

/// The parts of a pair of records one of which resolves to an entry of uncertain presence and the
/// other to the empty row (`left` when the entry is in the first): every `sg` that makes the records
/// the same reads the presence as absent, and the record of the row behind the entry, against the
/// record of the empty side, is a part of the pair.
proof fn lemma_absent_parts(s0: &Store, ra: Rw, rb: Rw, h: Rw, left: bool)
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
proof fn lemma_kr_maybe_ext(l: Seq<char>, p: Typ, t: Typ, m: Typ, r: Rw, u: Typ, m2: Typ, r2: Rw)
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
proof fn lemma_entry_side(s0: &Store, sg: Subst, fs: Set<u32>, r: Rw, h: Rw)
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
proof fn lemma_entries_parts(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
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
proof fn lemma_kr_maybes(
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
proof fn lemma_ag_dead_head(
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
proof fn lemma_pres_leaf(s0: &Store, sg: Subst, p: Typ)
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
proof fn lemma_vpair(s0: &Store, fs: Set<u32>, sg: Subst, us: Seq<Typ>, vs: Seq<Typ>)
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
proof fn lemma_vpair_part(s0: &Store, us: Seq<Typ>, vs: Seq<Typ>, i: int)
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
proof fn lemma_part_weaken(s0: &Store, a: Typ, b: Typ, a2: Typ, b2: Typ, u: Typ, v: Typ)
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
proof fn lemma_mm_parts(s0: &Store, ha: Rw, hb: Rw)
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
proof fn lemma_mm_side(s0: &Store, fs: Set<u32>, sg: Subst, r: Rw, h: Rw)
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
proof fn lemma_mm_pre(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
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
proof fn lemma_mm_res(s0: &Store, s: &Store, a: Typ, b: Typ, va: Typ, vb: Typ)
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
proof fn lemma_ent_xf_ext(s0: &Store, h: Rw)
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
proof fn lemma_rl_apply(sg: Subst, s: &Store, r: Rw, l: Seq<char>)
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

/// The parts of a pair of records, the first resolving to an entry of uncertain presence and the
/// second to a row in the class `xf_t` that lacks its label: every `sg` that makes the records the
/// same reads the entry absent, and the record of the row behind it, against the second record,
/// is a part of the pair.
proof fn lemma_mirror_absent_parts(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        ha is Maybe,
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        rl_ex(s0, hb, ha->Maybe_0),
        rw_below(ha, s0.limit()),
        rw_below(rb, s0.limit()),
        xf_t(full(s0, Typ::Record(*ha->Maybe_4))),
        xf_t(full(s0, Typ::Record(rb))),
    ensures
        pres_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_1, Typ::Bool),
        xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(rb),
        ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let (l, p, f, m, n) = (ha->Maybe_0, *ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let tn = Typ::Record(n);
    reveal_with_fuel(rw_below, 2);
    lemma_xf_rows_head(s0, rb, hb);
    let th = Typ::Record(hb);
    lemma_rres_stuck(s0, rb, hb);
    lemma_rres_of_stuck(s0, hb);
    lemma_res_of_stuck(s0, th);
    lemma_full_record(s0, th, hb);
    lemma_row_fin(s0, th);
    let k = choose|k: nat| rl_rd(s0, hb, l, k);
    lemma_rl_full(s0, hb, l, k);
    lemma_res_of_stuck(s0, tb);
    lemma_full_record(s0, tb, rb);
    lemma_row_fin(s0, tb);
    lemma_full_rw_res_eq(s0, hb, rb);
    let fr = full_rw(s0, rb);
    assert(xf_rw(fr) && rl_d(s0, fr, l));
    lemma_res_of_stuck(s0, Typ::Bool);
    lemma_full_leaf(s0, Typ::Bool);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& unifies(sg, p, Typ::Bool)
        &&& unifies(sg, tn, tb)
        &&& prem_one(s0, sg, tn)
        &&& prem_one(s0, sg, tb)
        &&& fd_t(fs, full(s0, p))
        &&& fd_t(fs, full(s0, Typ::Bool))
        &&& fd_t(fs, full(s0, tn))
        &&& fd_t(fs, full(s0, tb))
    } by {
        reveal(mg_pre_xf);
        lemma_entry_side(s0, sg, fs, ra, ha);
        let (aa, ab, ah) = (apply_rw(sg, ra), apply_rw(sg, rb), apply_rw(sg, ha));
        lemma_kall_rows(aa, ab);
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_kr_all_sym(aa, ah);
        lemma_kr_all_trans(ah, aa, ab);
        lemma_rl_apply(sg, s0, fr, l);
        lemma_fd_flags_leaf(fs, full(s0, tb));
        lemma_apply_full(sg, s0, tb);
        assert(apply(sg, tb) == Typ::Record(ab));
        assert(apply(sg, full(s0, tb)) == Typ::Record(apply_rw(sg, fr)));
        lemma_kall_rows(ab, apply_rw(sg, fr));
        lemma_rl_kr(s0, ab, apply_rw(sg, fr), l);
        lemma_rl_kr(s0, ah, ab, l);
        let (pp, ff, mm, nn) = (apply(sg, p), apply(sg, f), apply(sg, m), apply_rw(sg, n));
        assert(ah == Rw::Maybe(l, Box::new(pp), Box::new(ff), Box::new(mm), Box::new(nn)));
        assert(pp == Typ::Bool && rlacks_t(nn, l));
        lemma_kall_refl(Typ::Bool);
        lemma_kr_all_abs(l, ff, mm, nn);
        lemma_kr_all_sym(ah, nn);
        lemma_kr_all_trans(nn, ah, ab);
        assert(apply(sg, tn) == Typ::Record(nn));
        lemma_kall_rows(nn, ab);
        assert(prem_one(s0, sg, ta) && fd_t(fs, full(s0, ta)));
    }
    assert(typ_below(p, s0.limit()));
    assert(typ_below(Typ::Bool, s0.limit()));
    assert(typ_below(tn, s0.limit()));
    assert(typ_below(tb, s0.limit()));
}

/// The parts of a pair of records, the first resolving to an entry of uncertain presence and the
/// second to a row in the class `xf_t` in which `rfind_k` finds an entry of its label: every `sg`
/// that makes the records the same reads the entry present, so the presence against `Unit`, the
/// flags, the fields and the records of the rows without the entries are parts of the pair.
proof fn lemma_mirror_found_parts(
    s0: &Store,
    ra: Rw,
    rb: Rw,
    ha: Rw,
    hb: Rw,
    k: nat,
    fb: Typ,
    mb: Typ,
    nb: Rw,
)
    requires
        fin(s0),
        ha is Maybe,
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        rfind_k(s0, hb, ha->Maybe_0, k) == Some((fb, mb, nb)),
        rw_below(ha, s0.limit()),
        typ_below(fb, s0.limit()),
        typ_below(mb, s0.limit()),
        rw_below(nb, s0.limit()),
        ent_xf(s0, ha),
        xf_t(full(s0, Typ::Record(rb))),
    ensures
        pres_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_1, Typ::Unit),
        flag_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_3, mb),
        xf_part(s0, Typ::Record(ra), Typ::Record(rb), *ha->Maybe_2, fb),
        xf_part(
            s0,
            Typ::Record(ra),
            Typ::Record(rb),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(nb),
        ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let (l, p, f, m, n) = (ha->Maybe_0, *ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let e = as_ext(ha);
    let te = Typ::Record(e);
    reveal_with_fuel(rw_below, 2);
    lemma_rres_of_stuck(s0, e);
    lemma_ent_xf_ext(s0, ha);
    assert(xf_in(s0, te, tb));
    lemma_rres_stuck(s0, rb, hb);
    lemma_rres_of_stuck(s0, hb);
    lemma_res_of_stuck(s0, Typ::Unit);
    lemma_full_leaf(s0, Typ::Unit);
    lemma_xf_rows_parts(s0, e, rb, l, f, m, n, hb, k, fb, mb, nb);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies {
        &&& mg_pre_xf(s0, fs, sg, te, tb)
        &&& unifies(sg, p, Typ::Unit)
        &&& fd_t(fs, full(s0, p))
        &&& fd_t(fs, full(s0, Typ::Unit))
    } by {
        reveal(mg_pre_xf);
        lemma_mm_side(s0, fs, sg, ra, ha);
        let (aa, ab) = (apply_rw(sg, ra), apply_rw(sg, rb));
        let (ah, bh, ae) = (apply_rw(sg, ha), apply_rw(sg, hb), apply_rw(sg, e));
        lemma_kall_rows(aa, ab);
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_apply_rres(sg, s0, rb, hb);
        lemma_rfind_apply(sg, s0, hb, l, k);
        let hf = Rw::Ext(
            l,
            Box::new(apply(sg, fb)),
            Box::new(apply(sg, mb)),
            Box::new(apply_rw(sg, nb)),
        );
        lemma_kr_all_sym(aa, ah);
        lemma_kr_all_trans(ah, aa, ab);
        lemma_kr_all_trans(ah, ab, bh);
        lemma_kr_all_trans(ah, bh, hf);
        let (pp, ff, mm, nn) = (apply(sg, p), apply(sg, f), apply(sg, m), apply_rw(sg, n));
        assert(ah == Rw::Maybe(l, Box::new(pp), Box::new(ff), Box::new(mm), Box::new(nn)));
        lemma_kr_maybe_ext(l, pp, ff, mm, nn, apply(sg, fb), apply(sg, mb), apply_rw(sg, nb));
        lemma_kr_all_pre(l, ff, mm, nn);
        assert(ae == Rw::Ext(l, Box::new(ff), Box::new(mm), Box::new(nn)));
        lemma_kr_all_sym(ah, ae);
        lemma_kr_all_trans(ae, ah, ab);
        lemma_kall_rows(ae, ab);
        lemma_kall_refl(Typ::Unit);
    }
    lemma_part_weaken(s0, te, tb, ta, tb, m, mb);
    lemma_part_weaken(s0, te, tb, ta, tb, f, fb);
    lemma_part_weaken(s0, te, tb, ta, tb, Typ::Record(n), Typ::Record(nb));
    assert(typ_below(p, s0.limit()));
    assert(typ_below(Typ::Unit, s0.limit()));
}

/// Two heads that no substitution makes the same: constructors that differ, or two `Foreign`
/// types of different names (`heads_clash`). A variable, a variant and a recursive type never
/// clash by head.
pub open spec fn clash_t(x: Typ, y: Typ) -> bool {
    &&& !(x is Var || x is Variant || x is Rec)
    &&& !(y is Var || y is Variant || y is Rec)
    &&& !(x is Func && y is Func)
    &&& !(x is Record && y is Record)
    &&& x != y
}

/// `fields_clash` by heads is sound: no substitution that respects the store makes two types whose
/// heads clash the same.
proof fn lemma_clash_sound(sg: Subst, s0: &Store, a: Typ, b: Typ)
    requires
        respects(sg, s0),
        res(s0, a) matches Some(x) && res(s0, b) matches Some(y) && clash_t(x, y),
    ensures
        !unifies(sg, a, b),
{
    let (x, y) = (res(s0, a)->Some_0, res(s0, b)->Some_0);
    lemma_apply_res(sg, s0, a, x);
    lemma_apply_res(sg, s0, b, y);
    let (ux, uy) = (apply(sg, x), apply(sg, y));
    assert(ux is Func <==> x is Func);
    assert(ux is Record <==> x is Record);
    assert(uy is Func <==> y is Func);
    assert(uy is Record <==> y is Record);
    assert(!(ux is Variant) && !(uy is Variant));
    if !(x is Func || x is Record) {
        assert(ux == x);
    }
    if !(y is Func || y is Record) {
        assert(uy == y);
    }
    assert(ux != uy);
    lemma_kall_clash(ux, uy);
    if unifies(sg, a, b) {
        lemma_kall_sym(apply(sg, a), ux);
        lemma_kall_trans(ux, apply(sg, a), apply(sg, b));
        lemma_kall_trans(ux, apply(sg, b), uy);
    }
}

/// Two entries of uncertain presence that `settle_absent` claims step 2 for: their fields' heads
/// clash, and the record of the row behind each is in the class `xf_t`. A clash `fields_clash`
/// finds through a variable's kinds is left out: the sorts of `req.rs` do not model `Appendable`
/// or `Ordered`, so a unifier in this model may read such entries present.
pub open spec fn settle_ok(s: &Store, ha: Rw, hb: Rw) -> bool {
    &&& ha is Maybe
    &&& hb is Maybe
    &&& ha->Maybe_0 == hb->Maybe_0
    &&& res(s, *ha->Maybe_2) matches Some(x) && res(s, *hb->Maybe_2) matches Some(y) && clash_t(
        x,
        y,
    )
    &&& xf_t(full(s, Typ::Record(*ha->Maybe_4)))
    &&& xf_t(full(s, Typ::Record(*hb->Maybe_4)))
}

/// The parts `settle_absent` unifies, as one function: the two presences, each against `Bool`
/// for the first, and the records of the rows behind the entries.
pub open spec fn settle_v(h: Rw, absent: bool) -> Typ {
    vpair(
        seq![
            *h->Maybe_1,
            if absent {
                Typ::Bool
            } else {
                *h->Maybe_1
            },
            Typ::Record(*h->Maybe_4),
        ],
    )
}

proof fn lemma_settle_parts(s0: &Store, ha: Rw, hb: Rw)
    requires
        fin(s0),
        ha is Maybe,
        hb is Maybe,
        rw_below(ha, s0.limit()),
        rw_below(hb, s0.limit()),
        xf_t(full(s0, Typ::Record(*ha->Maybe_4))),
        xf_t(full(s0, Typ::Record(*hb->Maybe_4))),
    ensures
        pres_part(s0, settle_v(ha, false), settle_v(hb, true), *ha->Maybe_1, *hb->Maybe_1),
        pres_part(s0, settle_v(ha, false), settle_v(hb, true), *ha->Maybe_1, Typ::Bool),
        xf_part(
            s0,
            settle_v(ha, false),
            settle_v(hb, true),
            Typ::Record(*ha->Maybe_4),
            Typ::Record(*hb->Maybe_4),
        ),
{
    reveal_with_fuel(rw_below, 2);
    let pa = *ha->Maybe_1;
    let us = seq![pa, pa, Typ::Record(*ha->Maybe_4)];
    let vs = seq![*hb->Maybe_1, Typ::Bool, Typ::Record(*hb->Maybe_4)];
    assert(settle_v(ha, false) == vpair(us));
    assert(settle_v(hb, true) == vpair(vs));
    assert(us[0] == pa && us[1] == pa && us[2] == Typ::Record(*ha->Maybe_4));
    assert(vs[0] == *hb->Maybe_1 && vs[1] == Typ::Bool && vs[2] == Typ::Record(*hb->Maybe_4));
    lemma_vpair_part(s0, us, vs, 0);
    lemma_vpair_part(s0, us, vs, 1);
    lemma_vpair_part(s0, us, vs, 2);
}

/// What `settle_v` asks of the parts, from what `mg_pre` gives of the records when the fields'
/// heads clash: `unifies` makes the presences the same and, since the fields cannot be the same,
/// `Bool`, and makes the rests the same.
proof fn lemma_settle_pre(s0: &Store, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        settle_ok(s0, ha, hb),
    ensures
        forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb))]
            mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb)) ==> mg_pre_xf(
                s0,
                fs,
                sg,
                settle_v(ha, false),
                settle_v(hb, true),
            ),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, ta, tb)]
        mg_pre(s0, fs, sg, ta, tb) implies mg_pre_xf(
            s0,
            fs,
            sg,
            settle_v(ha, false),
            settle_v(hb, true),
        ) by {
        lemma_settle_one(s0, fs, sg, ra, rb, ha, hb);
    }
}

proof fn lemma_settle_one(s0: &Store, fs: Set<u32>, sg: Subst, ra: Rw, rb: Rw, ha: Rw, hb: Rw)
    requires
        fin(s0),
        rres(s0, ra) == Some(ha),
        rres(s0, rb) == Some(hb),
        settle_ok(s0, ha, hb),
        mg_pre(s0, fs, sg, Typ::Record(ra), Typ::Record(rb)),
    ensures
        mg_pre_xf(s0, fs, sg, settle_v(ha, false), settle_v(hb, true)),
{
    reveal(mg_pre);
    let l = ha->Maybe_0;
    let (pa, fa, ma, na) = (*ha->Maybe_1, *ha->Maybe_2, *ha->Maybe_3, *ha->Maybe_4);
    let (pb, fb, mb, nb) = (*hb->Maybe_1, *hb->Maybe_2, *hb->Maybe_3, *hb->Maybe_4);
    lemma_mm_side(s0, fs, sg, ra, ha);
    lemma_mm_side(s0, fs, sg, rb, hb);
    lemma_entry_side(s0, sg, fs, ra, ha);
    lemma_entry_side(s0, sg, fs, rb, hb);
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
    lemma_clash_sound(sg, s0, fa, fb);
    assert(pp == Typ::Bool);
    lemma_kall_refl(Typ::Bool);
    lemma_kall_rows(nn, n2);
    lemma_res_of_stuck(s0, Typ::Bool);
    lemma_full_leaf(s0, Typ::Bool);
    assert(prem_one(s0, sg, Typ::Bool) && fd_t(fs, full(s0, Typ::Bool)));
    let us = seq![pa, pa, Typ::Record(na)];
    let vs = seq![pb, Typ::Bool, Typ::Record(nb)];
    assert(settle_v(ha, false) == vpair(us));
    assert(settle_v(hb, true) == vpair(vs));
    assert(as_ext(ha)->Ext_3 == ha->Maybe_4 && as_ext(hb)->Ext_3 == hb->Maybe_4);
    assert(part_ok(s0, fs, sg, us[0], vs[0]));
    assert(part_ok(s0, fs, sg, us[1], vs[1]));
    assert(part_ok(s0, fs, sg, us[2], vs[2]));
    assert forall|i: int| 0 <= i < us.len() implies #[trigger] part_ok(
        s0,
        fs,
        sg,
        us[i],
        vs[i],
    ) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    lemma_vpair(s0, fs, sg, us, vs);
}

/// Two rows that resolve alike have one `full_rw`.
proof fn lemma_full_rw_res_eq(s: &Store, r: Rw, r2: Rw)
    requires
        rres(s, r) == rres(s, r2),
        rw_fin(s, r2),
    ensures
        full_rw(s, r) == full_rw(s, r2),
        rw_fin(s, r),
{
    let u = choose|u: Rw| is_full_rw(s, r2, u);
    let n = choose|n: nat| reads_rw(s, r2, u, n);
    lemma_full_rw_is(s, r2, u, n);
    assert(reads_rw(s, r, u, n));
    assert(is_full_rw(s, r, u));
    lemma_full_rw_is(s, r, u, n);
}

/// The rest of the first entry of a record in the class `xf_t` makes a record in the class.
proof fn lemma_xf_rest(s: &Store, r: Rw)
    requires
        fin(s),
        xf_t(full(s, Typ::Record(r))),
        r is Ext,
    ensures
        xf_t(full(s, Typ::Record(*r->Ext_3))),
{
    let t = Typ::Record(r);
    lemma_res_of_stuck(s, t);
    lemma_full_record(s, t, r);
    lemma_row_fin(s, t);
    lemma_rres_of_stuck(s, r);
    if let Rw::Ext(l, f, m, rest) = r {
        lemma_full_rw_ext(s, r, l, *f, *m, *rest);
        let tr = Typ::Record(*rest);
        lemma_res_of_stuck(s, tr);
        lemma_full_record(s, tr, *rest);
        let fr = Rw::Ext(l, Box::new(full(s, *f)), Box::new(full(s, *m)), Box::new(full_rw(s, *rest)));
        assert(full_rw(s, r) == fr);
        assert(xf_rw(fr));
        assert(full(s, tr) == Typ::Record(full_rw(s, *rest)));
    }
}

/// A record in the class `xf_t`, read through a finite store, has a row that resolves to an entry
/// of certain presence, the empty row or a row variable, and that head is in the class too.
proof fn lemma_xf_rows_head(s: &Store, r: Rw, h: Rw)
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
proof fn lemma_xf_rows_parts(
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
proof fn lemma_rfind_one(s: &Store, h: Rw)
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
proof fn lemma_xf_rows_flag(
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
proof fn lemma_xf_rows_field(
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
proof fn lemma_rl_full(s: &Store, r: Rw, l: Seq<char>, n: nat)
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

/// What a bind of the row variable `x` to `rr` carries, with the substitution unchanged: `x` now
/// reads as what `rr` read as, so its premises are those of `rr`, and it lacks what it lacked as
/// `rr` does in `s`; every other old variable is still free.
pub proof fn lemma_carries_bind_row(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    sg: Subst,
    lim: int,
    x: u32,
    rr: Rw,
)
    requires
        fin(s0),
        fin(s),
        bnd_ok(s0, s, Tgt::Row(x), Typ::Unit, rr),
        lacks_grow(s0, s),
        respects(sg, s0),
        kr_all((sg.row)(x), apply_rw(sg, rr)),
        prem_rw(s0, sg, rr),
        fd_rw(fs, full_rw(s0, rr)),
        forall|l: Seq<char>|
            #![trigger s0.lacks_at(x, u32::MAX, l)]
            s0.lacks_at(x, u32::MAX, l) ==> rl_d(s, full_rw(s0, rr), l),
    ensures
        carries(s0, s, fs, fs, sg, sg, lim),
{
    lemma_fd_bind_row(s0, s, fs, fs, lim, x, rr);
    let ur = full_rw(s0, rr);
    let t = Typ::Record(rr);
    lemma_res_of_stuck(s0, t);
    lemma_full_record(s0, t, rr);
    lemma_fd_flags_leaf(fs, Typ::Record(ur));
    lemma_apply_full(sg, s0, t);
    lemma_kall_rows(apply_rw(sg, rr), apply_rw(sg, ur));
    lemma_kr_all_trans((sg.row)(x), apply_rw(sg, rr), apply_rw(sg, ur));
    lemma_ldr_mono(s0, s, sg, ur);
    assert forall|v: u32|
        #![trigger full(s, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies {
        &&& kall((sg.ty)(v), apply(sg, full(s, Typ::Var(v))))
        &&& ps_a(sg, full(s, Typ::Var(v)))
        &&& ld_t(s, sg, full(s, Typ::Var(v)))
        &&& af_t(sg, full(s, Typ::Var(v)))
    } by {
        assert(leaf_free(Typ::Var(v), Tgt::Row(x)));
        assert(bound(s, v) == bound(s0, v));
        lemma_full_leaf(s, Typ::Var(v));
        lemma_kall_refl((sg.ty)(v));
    }
    assert forall|w: u32|
        #![trigger full_rw(s, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies {
        &&& kr_all((sg.row)(w), apply_rw(sg, full_rw(s, Rw::Var(w))))
        &&& psr_a(sg, full_rw(s, Rw::Var(w)))
        &&& ldr_d(s, sg, full_rw(s, Rw::Var(w)))
        &&& afr_t(sg, full_rw(s, Rw::Var(w)))
    } by {
        if w != x {
            assert(leaf_free_rw(Rw::Var(w), Tgt::Row(x)));
            assert(rbound(s, w) == rbound(s0, w));
            lemma_full_rw_leaf(s, Rw::Var(w));
            lemma_kr_all_refl((sg.row)(w));
        }
    }
    assert forall|w: u32, l: Seq<char>|
        #![trigger s0.lacks_at(w, u32::MAX, l)]
        w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l) implies rl_d(
        s,
        full_rw(s, Rw::Var(w)),
        l,
    ) by {
        if w != x {
            assert(leaf_free_rw(Rw::Var(w), Tgt::Row(x)));
            assert(rbound(s, w) == rbound(s0, w));
            lemma_full_rw_leaf(s, Rw::Var(w));
            assert(s.lacks_at(w, u32::MAX, l));
        }
    }
}

/// Step 2 in `unify_row_var`'s bind of `x` to the row `h` the other side resolves to, for inputs in
/// the class `xf_t`: the re-choice is empty and `sg` is its own witness.
proof fn lemma_mg_bind_row_arm(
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

/// A pair in the class is a part of itself.
proof fn lemma_xf_part_self(s0: &Store, a: Typ, b: Typ)
    requires
        typ_below(a, s0.limit()),
        typ_below(b, s0.limit()),
        xf_in(s0, a, b),
    ensures
        xf_part(s0, a, b, a, b),
{
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, a, b)]
        mg_pre_xf(s0, fs, sg, a, b) implies {
        &&& unifies(sg, a, b)
        &&& prem_one(s0, sg, a)
        &&& prem_one(s0, sg, b)
        &&& fd_t(fs, full(s0, a))
        &&& fd_t(fs, full(s0, b))
    } by {
        reveal(mg_pre_xf);
    }
}

/// The swap arm's `surface` on the second row, from `s0` to `ss`: every `sg` that `mg_pre_xf`
/// admits for the pair has `l` in the second row's image, since the first row's head has it, so
/// `surface`'s witness carries the pair part way.
proof fn lemma_mg_mid_grow(
    s0: &Store,
    ss: &Store,
    ra: Rw,
    rb: Rw,
    l: Seq<char>,
    fa: Typ,
    ma: Typ,
    na: Rw,
    hb: Rw,
)
    requires
        rres(s0, ra) == Some(Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na))),
        rres(s0, rb) == Some(hb),
        grow_out(s0, ss, hb, l),
    ensures
        mg_mid(s0, ss, Typ::Record(ra), Typ::Record(rb)),
        xf_keeps(s0, ss),
{
    let (ta, tb) = (Typ::Record(ra), Typ::Record(rb));
    let ha = Rw::Ext(l, Box::new(fa), Box::new(ma), Box::new(na));
    reveal(grow_out);
    reveal(mg_mid);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, ta, tb)]
        mg_pre_xf(s0, fs, sg, ta, tb) implies grow_wit(s0, ss, fs, sg) by {
        reveal(mg_pre_xf);
        assert(apply(sg, ta) == Typ::Record(apply_rw(sg, ra)));
        assert(apply(sg, tb) == Typ::Record(apply_rw(sg, rb)));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        lemma_apply_rres(sg, s0, ra, ha);
        lemma_apply_rres(sg, s0, rb, hb);
        lemma_kr_all_via(
            apply_rw(sg, ra),
            apply_rw(sg, rb),
            apply_rw(sg, ha),
            apply_rw(sg, hb),
        );
        lemma_kr_all_find(l, apply(sg, fa), apply(sg, ma), apply_rw(sg, na), apply_rw(sg, hb));
    }
}

/// A call that runs part way on the pair and then runs on the pair again from where it stopped:
/// step 2 for the whole.
proof fn lemma_mg_out_seq(s0: &Store, ss: &Store, s: &Store, a: Typ, b: Typ)
    requires
        s0.wf(),
        ss.wf(),
        fin(s0),
        fin(ss),
        fin(s),
        extends(s0, ss),
        extends(ss, s),
        s0.limit() <= ss.limit(),
        typ_below(a, s0.limit()),
        typ_below(b, s0.limit()),
        xf_in(s0, a, b),
        mg_mid(s0, ss, a, b),
        xf_keeps(s0, ss),
        mg_out(ss, s, a, b),
    ensures
        mg_out(s0, s, a, b),
{
    lemma_xf_part_self(s0, a, b);
    lemma_mg_part_step(s0, ss, s, a, b, a, b);
    lemma_mg_mid_done(s0, s, a, b);
}

/// The record arm at its end: step 2 for the pair.
proof fn lemma_xf_rows_rest(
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

/// `mg_out` reads its inputs through the store: pairs that resolve alike have one `mg_out`.
pub proof fn lemma_mg_out_res(s0: &Store, s: &Store, a: Typ, b: Typ, a2: Typ, b2: Typ)
    requires
        res(s0, a) is Some,
        res(s0, b) is Some,
        res(s0, a) == res(s0, a2),
        res(s0, b) == res(s0, b2),
        mg_out(s0, s, a2, b2),
    ensures
        mg_out(s0, s, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    let (ha, hb) = (res(s0, a)->Some_0, res(s0, b)->Some_0);
    if fin(s0) {
        lemma_full_res_eq(s0, a, a2);
        lemma_full_res_eq(s0, b, b2);
    }
    assert forall|sg: Subst| respects(sg, s0) implies (unifies(sg, a, b) <==> unifies(
        sg,
        a2,
        b2,
    )) by {
        lemma_apply_res(sg, s0, a, ha);
        lemma_apply_res(sg, s0, a2, ha);
        lemma_apply_res(sg, s0, b, hb);
        lemma_apply_res(sg, s0, b2, hb);
        lemma_kall_via(apply(sg, a), apply(sg, b), apply(sg, ha), apply(sg, hb));
        lemma_kall_via(apply(sg, a2), apply(sg, b2), apply(sg, ha), apply(sg, hb));
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
        reveal(mg_pre);
        assert(mg_pre(s0, fs, sg, a2, b2));
        lemma_mg_step_res(s0, s, fs, sg, a, b, a2, b2);
    }
    if xf_in(s0, a, b) {
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, a, b)]
            mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s, fs, sg, a, b) by {
            reveal(mg_pre_xf);
            assert(mg_pre_xf(s0, fs, sg, a2, b2));
            lemma_mg_step_res(s0, s, fs, sg, a, b, a2, b2);
        }
    }
}

/// A pair of variants has step 2 when the pair of records of the same rows has it: every premise,
/// `unifies` and the class read a variant's row as a record's, and the re-choice is empty.
proof fn lemma_mg_out_variant(s0: &Store, s: &Store, ra: Rw, rb: Rw)
    requires
        xf_in(s0, Typ::Variant(ra), Typ::Variant(rb)),
        xf_in(s0, Typ::Record(ra), Typ::Record(rb)) ==> mg_out(
            s0,
            s,
            Typ::Record(ra),
            Typ::Record(rb),
        ),
    ensures
        mg_out(s0, s, Typ::Variant(ra), Typ::Variant(rb)),
{
    let (va, vb, ta, tb) = (
        Typ::Variant(ra),
        Typ::Variant(rb),
        Typ::Record(ra),
        Typ::Record(rb),
    );
    lemma_res_of_stuck(s0, va);
    lemma_res_of_stuck(s0, vb);
    lemma_res_of_stuck(s0, ta);
    lemma_res_of_stuck(s0, tb);
    lemma_full_variant(s0, va, ra);
    lemma_full_variant(s0, vb, rb);
    lemma_full_record(s0, ta, ra);
    lemma_full_record(s0, tb, rb);
    let (fa, fb) = (full_rw(s0, ra), full_rw(s0, rb));
    assert(full(s0, va) == Typ::Variant(fa) && full(s0, ta) == Typ::Record(fa));
    assert(full(s0, vb) == Typ::Variant(fb) && full(s0, tb) == Typ::Record(fb));
    assert(xf_in(s0, ta, tb));
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre_xf(s0, fs, sg, va, vb)]
        mg_pre_xf(s0, fs, sg, va, vb) implies mg_step(s0, s, fs, sg, va, vb) by {
        reveal(mg_pre_xf);
        assert(apply(sg, va) == Typ::Variant(apply_rw(sg, ra)));
        assert(apply(sg, vb) == Typ::Variant(apply_rw(sg, rb)));
        assert(apply(sg, ta) == Typ::Record(apply_rw(sg, ra)));
        assert(apply(sg, tb) == Typ::Record(apply_rw(sg, rb)));
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, rb));
        assert(ps_a(sg, full(s0, ta)) == ps_a(sg, full(s0, va)));
        assert(ps_a(sg, full(s0, tb)) == ps_a(sg, full(s0, vb)));
        assert(ld_t(s0, sg, full(s0, ta)) == ld_t(s0, sg, full(s0, va)));
        assert(ld_t(s0, sg, full(s0, tb)) == ld_t(s0, sg, full(s0, vb)));
        assert(af_t(sg, full(s0, ta)) == af_t(sg, full(s0, va)));
        assert(af_t(sg, full(s0, tb)) == af_t(sg, full(s0, vb)));
        assert(fd_t(fs, full(s0, ta)) == fd_t(fs, full(s0, va)));
        assert(fd_t(fs, full(s0, tb)) == fd_t(fs, full(s0, vb)));
        assert(mg_pre_xf(s0, fs, sg, ta, tb));
        assert(mg_step(s0, s, fs, sg, ta, tb));
        reveal(mg_step);
        let (sg1, sg2, fs2) = choose|sg1: Subst, sg2: Subst, fs2: Set<u32>|
            {
                &&& re_choice(s0, sg, sg1, ta, tb)
                &&& respects(sg2, s)
                &&& agree(sg1, sg2, s0.limit())
                &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
            };
        lemma_fd_flags_leaf(fs, full(s0, ta));
        lemma_fd_flags_leaf(fs, full(s0, tb));
        lemma_re_choice_xf(s0, sg, sg1, ta, tb);
        lemma_mg_step_empty(s0, s, fs, fs2, sg, sg2, va, vb);
    }
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, va, vb)]
        mg_pre(s0, fs, sg, va, vb) implies mg_step(s0, s, fs, sg, va, vb) by {
        reveal(mg_pre);
        reveal(mg_pre_xf);
        assert(mg_pre_xf(s0, fs, sg, va, vb));
    }
}

proof fn lemma_mg_step_res(
    s0: &Store,
    s: &Store,
    fs: Set<u32>,
    sg: Subst,
    a: Typ,
    b: Typ,
    a2: Typ,
    b2: Typ,
)
    requires
        full(s0, a) == full(s0, a2),
        full(s0, b) == full(s0, b2),
        mg_step(s0, s, fs, sg, a2, b2),
    ensures
        mg_step(s0, s, fs, sg, a, b),
{
    reveal(mg_step);
    let (sg1, sg2, fs2) = choose|sg1: Subst, sg2: Subst, fs2: Set<u32>|
        {
            &&& re_choice(s0, sg, sg1, a2, b2)
            &&& respects(sg2, s)
            &&& agree(sg1, sg2, s0.limit())
            &&& carries(s0, s, fs, fs2, sg1, sg2, s0.limit())
        };
    assert(re_choice(s0, sg, sg1, a, b));
}

/// What two calls in sequence carry composes: an old variable of the first reads, after the
/// first, as a type the second carries on (`lemma_carry_t`, `lemma_carry_kall`), and its reading
/// after the second is that type's (`lemma_full_full`). The flags of what it reads as after the
/// first are leaves by the discipline the first carries, which `lemma_carry_kall` needs.
pub proof fn lemma_carries_trans(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    fs: Set<u32>,
    fs1: Set<u32>,
    fs2: Set<u32>,
    sg: Subst,
    sg1: Subst,
    sg2: Subst,
    lim: int,
    lim1: int,
)
    requires
        fin(s1),
        fin(s2),
        extends(s1, s2),
        carries(s0, s1, fs, fs1, sg, sg1, lim),
        carries(s1, s2, fs1, fs2, sg1, sg2, lim1),
        s1.wf(),
        lim <= s1.limit(),
        s1.limit() <= lim1,
    ensures
        carries(s0, s2, fs, fs2, sg, sg2, lim),
{
    lemma_full_vars_below(s0, s1, lim, lim1);
    lemma_fd_carries_trans(s0, s1, s2, fs, fs1, fs2, lim, lim1);
    assert forall|v: u32|
        #![trigger full(s2, Typ::Var(v))]
        v < lim && bound(s0, v) is None implies {
        &&& kall((sg.ty)(v), apply(sg2, full(s2, Typ::Var(v))))
        &&& ps_a(sg2, full(s2, Typ::Var(v)))
        &&& ld_t(s2, sg2, full(s2, Typ::Var(v)))
        &&& af_t(sg2, full(s2, Typ::Var(v)))
    } by {
        let x = Typ::Var(v);
        let u1 = full(s1, x);
        assert(typ_below(u1, lim1));
        lemma_fd_carries_flags_leaf(s0, s1, fs, fs1, lim, v);
        lemma_full_free(s1, x);
        lemma_full_full(s1, s2, x);
        lemma_carry_t(s1, s2, fs1, fs2, sg1, sg2, lim1, u1);
        lemma_carry_kall(s1, s2, fs1, fs2, sg1, sg2, lim1, u1);
        lemma_kall_trans((sg.ty)(v), apply(sg1, u1), apply(sg2, full(s2, x)));
    }
    assert forall|w: u32|
        #![trigger full_rw(s2, Rw::Var(w))]
        w < lim && rbound(s0, w) is None implies {
        &&& kr_all((sg.row)(w), apply_rw(sg2, full_rw(s2, Rw::Var(w))))
        &&& psr_a(sg2, full_rw(s2, Rw::Var(w)))
        &&& ldr_d(s2, sg2, full_rw(s2, Rw::Var(w)))
        &&& afr_t(sg2, full_rw(s2, Rw::Var(w)))
    } by {
        let r = Rw::Var(w);
        let u1 = full_rw(s1, r);
        assert(rw_below(u1, lim1));
        assert(fd_rw(fs1, u1));
        lemma_fd_flags_leaf_rw(fs1, u1);
        lemma_full_rw_full(s1, s2, r);
        lemma_carry_rw(s1, s2, fs1, fs2, sg1, sg2, lim1, u1);
        lemma_carry_kall_rw(s1, s2, fs1, fs2, sg1, sg2, lim1, u1);
        lemma_kr_all_trans((sg.row)(w), apply_rw(sg1, u1), apply_rw(sg2, full_rw(s2, r)));
    }
    assert forall|w: u32, l: Seq<char>|
        #![trigger s0.lacks_at(w, u32::MAX, l)]
        w < lim && rbound(s0, w) is None && s0.lacks_at(w, u32::MAX, l) implies rl_d(
        s2,
        full_rw(s2, Rw::Var(w)),
        l,
    ) by {
        let r = Rw::Var(w);
        let u1 = full_rw(s1, r);
        assert(full_rw(s1, r) == u1);
        assert(rw_below(u1, lim1));
        assert(rl_d(s1, u1, l));
        lemma_full_rw_full(s1, s2, r);
        lemma_carry_rl(s1, s2, fs1, fs2, sg1, sg2, lim1, u1, l);
    }
}
/// Every occurrence of `p` in `t`, as a type or a row variable, is where `sg` reads it dead
/// (`deadT` of `GoatUnifySpec.v`): inside a field of an entry whose presence `sg` reads `Bool`.
/// `d` says the walk is already inside such a place. The walk is over `t` itself, not
/// `apply(sg, t)`: a re-choice changes the atoms that stand in `t`, not those inside the images
/// `sg` gives its variables.
pub open spec fn dead_t(sg: Subst, p: u32, d: bool, t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Var(v) => v == p ==> d,
        Typ::Func(xs, r) => {
            &&& forall|i: int| 0 <= i < xs.len() ==> dead_t(sg, p, d, #[trigger] xs[i])
            &&& dead_t(sg, p, d, *r)
        },
        Typ::Record(r) => dead_rw(sg, p, d, r),
        Typ::Variant(r) => dead_rw(sg, p, d, r),
        _ => true,
    }
}

pub open spec fn dead_rw(sg: Subst, p: u32, d: bool, r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            dead_t(sg, p, d, *t) && dead_t(sg, p, d, *m) && dead_rw(sg, p, d, *rest)
        },
        Rw::Maybe(_, q, t, m, rest) => {
            &&& dead_t(sg, p, d, *q)
            &&& dead_t(sg, p, d || apply(sg, *q) == Typ::Bool, *t)
            &&& dead_t(sg, p, d, *m)
            &&& dead_rw(sg, p, d, *rest)
        },
        Rw::Var(w) => w == p ==> d,
        Rw::Empty => true,
    }
}

pub open spec fn dead_only(sg: Subst, p: u32, t: Typ) -> bool {
    dead_t(sg, p, false, t)
}

/// `sg1` gives `p` the images `sg` gives it, as a type and as a row variable.
pub open spec fn same_at(sg: Subst, sg1: Subst, p: u32) -> bool {
    sub_ty(sg1, p) == sub_ty(sg, p) && sub_row(sg1, p) == sub_row(sg, p)
}

/// `sg1` is `sg` with any images at atoms that stand in `a` or `b`, each only where `sg` reads it
/// dead in both (`ReChoice` of `GoatUnifySpec.v`), and with the sorts of `sg`.
pub open spec fn re_at(sg: Subst, sg1: Subst, a: Typ, b: Typ) -> bool {
    &&& sg1.tsort == sg.tsort
    &&& sg1.rsort == sg.rsort
    &&& forall|p: u32|
        #![trigger same_at(sg, sg1, p)]
        same_at(sg, sg1, p) || ((occ_t(p, a) || occ_t(p, b)) && dead_only(sg, p, a) && dead_only(
            sg,
            p,
            b,
        ))
}

/// `p` stands in `a` or `b` and `sg` reads it dead in both: a re-choice may give it any image.
pub open spec fn re_free(sg: Subst, p: u32, a: Typ, b: Typ) -> bool {
    (occ_t(p, a) || occ_t(p, b)) && dead_only(sg, p, a) && dead_only(sg, p, b)
}

/// `p` is bound in `s` to a type whose reading has an atom `re_free` on `a` and `b`, and `sg1`
/// reads `p` as that reading: a bound copy follows the re-choice. Without it `agree`, which
/// covers bound old variables, would pin `p` to `sg`'s image while the re-choice moves what `p`
/// is bound to (`example_rechoice_reaches_bound_copy`).
pub open spec fn re_bound(s: &Store, sg: Subst, sg1: Subst, a: Typ, b: Typ, p: u32) -> bool {
    ||| {
        &&& bound(s, p) is Some
        &&& sub_row(sg1, p) == sub_row(sg, p)
        &&& sub_ty(sg1, p) == apply(sg1, full(s, Typ::Var(p)))
        &&& exists|q: u32| #[trigger] occ_t(q, full(s, Typ::Var(p))) && re_free(sg, q, a, b)
    }
    ||| {
        &&& rbound(s, p) is Some
        &&& sub_ty(sg1, p) == sub_ty(sg, p)
        &&& sub_row(sg1, p) == apply_rw(sg1, full_rw(s, Rw::Var(p)))
        &&& exists|q: u32| #[trigger] occ_rw(q, full_rw(s, Rw::Var(p))) && re_free(sg, q, a, b)
    }
}

/// `re_at` on the readings `a` and `b` through `s`, with the bound variables of `s` free to
/// follow (`re_bound`).
pub open spec fn re_at_s(s: &Store, sg: Subst, sg1: Subst, a: Typ, b: Typ) -> bool {
    &&& sg1.tsort == sg.tsort
    &&& sg1.rsort == sg.rsort
    &&& forall|p: u32|
        #![trigger same_at(sg, sg1, p)]
        same_at(sg, sg1, p) || re_free(sg, p, a, b) || re_bound(s, sg, sg1, a, b, p)
}

/// Conclusion 1 of `UnifierMostGeneral` for the two inputs of a call, with the store's bindings
/// applied: `sg1` is a re-choice of `sg` on them, and makes each the same type as `sg` does.
/// Equality is up to the re-choice: `sg` itself need not agree with the result of the call.
pub open spec fn re_choice(s: &Store, sg: Subst, sg1: Subst, a: Typ, b: Typ) -> bool {
    &&& re_at_s(s, sg, sg1, full(s, a), full(s, b))
    &&& kall(apply(sg1, full(s, a)), apply(sg, full(s, a)))
    &&& kall(apply(sg1, full(s, b)), apply(sg, full(s, b)))
}

/// The presence atom of a live entry is not dead-only, whatever `sg` reads it as: a new image
/// there could revive the entry.
proof fn example_dead_only_live_presence(sg: Subst, p: u32, l: Seq<char>)
    ensures
        !dead_only(
            sg,
            p,
            Typ::Record(
                Rw::Maybe(
                    l,
                    Box::new(Typ::Var(p)),
                    Box::new(Typ::Int),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
        ),
{
    reveal_with_fuel(dead_t, 4);
    reveal_with_fuel(dead_rw, 4);
}

/// An atom that occurs inside the field of an entry that `sg` reads absent is dead-only, whatever
/// `sg` makes of the atom.
proof fn example_dead_only_in_dead_field(sg: Subst, p: u32, q: u32, l: Seq<char>)
    requires
        (sg.ty)(q) == Typ::Bool,
        p != q,
    ensures
        dead_only(
            sg,
            p,
            Typ::Record(
                Rw::Maybe(
                    l,
                    Box::new(Typ::Var(q)),
                    Box::new(Typ::Var(p)),
                    Box::new(Typ::Unit),
                    Box::new(Rw::Empty),
                ),
            ),
        ),
{
    reveal_with_fuel(dead_t, 4);
    reveal_with_fuel(dead_rw, 4);
}

/// A record of two plain fields `a` and `b`.
pub open spec fn cx_rec(ta: Typ, tb: Typ) -> Typ {
    Typ::Record(
        Rw::Ext(
            "a"@,
            Box::new(ta),
            Box::new(Typ::Unit),
            Box::new(Rw::Ext("b"@, Box::new(tb), Box::new(Typ::Unit), Box::new(Rw::Empty))),
        ),
    )
}

/// The closed record `{l^p: t}` of one entry of uncertain presence.
pub open spec fn cx_maybe(p: Typ, t: Typ) -> Typ {
    Typ::Record(Rw::Maybe("l"@, Box::new(p), Box::new(t), Box::new(Typ::Unit), Box::new(Rw::Empty)))
}

/// `sg` with `y` read as `t`.
pub open spec fn cx_with(sg: Subst, y: u32, t: Typ) -> Subst {
    Sub {
        ty: |x: u32|
            if x == y {
                t
            } else {
                (sg.ty)(x)
            },
        ..sg
    }
}

/// The counterexample of #1021 to step 2 with a re-choice of presence atoms only. The unifier
/// takes `{a: v, b: v}` against `{a: {l^r: y}, b: {l^q: Bool}}` to a store that binds `v` to
/// `{l^r: y}`, `r` to `q` and `y` to `Bool`. `sg` sends `v` to `{}`, `r` and `q` to `Bool` and `y`
/// to `Int`, and unifies the two. `y` is no presence atom of either input, so a `sg1` that differs
/// from `sg` only at presence atoms keeps `y` at `Int`, and no `sg2` agrees with it at `y` and
/// respects the store.
proof fn example_presence_rechoice_misses_dead_field(
    sg: Subst,
    sg1: Subst,
    s: &Store,
    sg2: Subst,
    v: u32,
    r: u32,
    q: u32,
    y: u32,
)
    requires
        v != r && v != q && v != y && r != q && r != y && q != y,
        (sg.ty)(v) == Typ::Record(Rw::Empty),
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
        (sg.ty)(y) == Typ::Int,
        forall|p: u32|
            #![trigger same_at(sg, sg1, p)]
            same_at(sg, sg1, p) || pres_t(p, cx_rec(Typ::Var(v), Typ::Var(v))) || pres_t(
                p,
                cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool)),
            ),
        bound(s, y) == Some(Typ::Bool),
        respects(sg2, s),
    ensures
        unifies(
            sg,
            cx_rec(Typ::Var(v), Typ::Var(v)),
            cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool)),
        ),
        !agree(sg1, sg2, y as int + 1),
{
    let e = Rw::Empty;
    let (l, u) = ("l"@, Typ::Unit);
    let ma = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Int), Box::new(u), Box::new(e));
    let mb = Rw::Maybe(l, Box::new(Typ::Bool), Box::new(Typ::Bool), Box::new(u), Box::new(e));
    let t2 = cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool));
    reveal_with_fuel(apply, 3);
    reveal_with_fuel(apply_rw, 3);
    assert(apply(sg, cx_maybe(Typ::Var(r), Typ::Var(y))) == Typ::Record(ma));
    assert(apply(sg, cx_maybe(Typ::Var(q), Typ::Bool)) == Typ::Record(mb));
    assert(apply(sg, cx_rec(Typ::Var(v), Typ::Var(v))) == cx_rec(Typ::Record(e), Typ::Record(e)));
    assert(apply(sg, t2) == cx_rec(Typ::Record(ma), Typ::Record(mb)));
    lemma_kr_all_abs(l, Typ::Int, u, e);
    lemma_kr_all_abs(l, Typ::Bool, u, e);
    lemma_kr_all_sym(ma, e);
    lemma_kr_all_sym(mb, e);
    lemma_kall_rows(e, ma);
    lemma_kall_rows(e, mb);
    lemma_kall_refl(u);
    lemma_kr_all_refl(e);
    let rb1 = Rw::Ext("b"@, Box::new(Typ::Record(e)), Box::new(u), Box::new(e));
    let rb2 = Rw::Ext("b"@, Box::new(Typ::Record(mb)), Box::new(u), Box::new(e));
    lemma_kr_all_cons("b"@, Typ::Record(e), u, e, Typ::Record(mb), u, e);
    lemma_kr_all_cons("a"@, Typ::Record(e), u, rb1, Typ::Record(ma), u, rb2);
    lemma_kall_rows(
        Rw::Ext("a"@, Box::new(Typ::Record(e)), Box::new(u), Box::new(rb1)),
        Rw::Ext("a"@, Box::new(Typ::Record(ma)), Box::new(u), Box::new(rb2)),
    );
    reveal_with_fuel(pres_t, 3);
    reveal_with_fuel(pres_r, 3);
    let rv = Rw::Ext("b"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(e));
    assert(!pres_r(y, rv));
    assert(!pres_r(y, Rw::Ext("a"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(rv))));
    assert(!pres_t(y, cx_maybe(Typ::Var(r), Typ::Var(y))));
    assert(!pres_t(y, cx_maybe(Typ::Var(q), Typ::Bool)));
    assert(!pres_t(y, cx_rec(Typ::Var(v), Typ::Var(v))));
    assert(!pres_t(y, t2));
    assert(same_at(sg, sg1, y));
    assert(apply(sg2, Typ::Bool) == Typ::Bool);
    assert(kall(sub_ty(sg2, y), Typ::Bool));
    lemma_kall_clash(Typ::Int, Typ::Bool);
}

/// The counterexample of #1021 meets conclusion 1 at the re-choice that reads `y` as `Bool`, the
/// type the unifier binds it to: `y` stands in the second input only inside the field of the
/// entry `l^r`, which `sg` reads absent.
proof fn example_rechoice_dead_field_var(sg: Subst, v: u32, r: u32, q: u32, y: u32)
    requires
        v != r && v != q && v != y && r != q && r != y && q != y,
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
    ensures
        ({
            let t1 = cx_rec(Typ::Var(v), Typ::Var(v));
            let t2 = cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool));
            let sy = cx_with(sg, y, Typ::Bool);
            &&& re_at(sg, sy, t1, t2)
            &&& re_keeps(sg, sy, t1)
            &&& re_keeps(sg, sy, t2)
        }),
{
    let t1 = cx_rec(Typ::Var(v), Typ::Var(v));
    let ta = cx_maybe(Typ::Var(r), Typ::Var(y));
    let tb = cx_maybe(Typ::Var(q), Typ::Bool);
    let t2 = cx_rec(ta, tb);
    let sy = cx_with(sg, y, Typ::Bool);
    reveal_with_fuel(occ_t, 3);
    reveal_with_fuel(occ_rw, 3);
    reveal_with_fuel(dead_t, 3);
    reveal_with_fuel(dead_rw, 3);
    reveal_with_fuel(ps_a, 3);
    reveal_with_fuel(psr_a, 3);
    reveal_with_fuel(flags_leaf, 3);
    reveal_with_fuel(flags_leaf_rw, 3);
    assert(occ_t(y, ta));
    assert(occ_t(y, t2));
    assert(dead_only(sg, y, ta));
    assert(dead_only(sg, y, tb));
    assert(dead_only(sg, y, t2));
    assert(dead_only(sg, y, t1));
    assert forall|p: u32| #![trigger same_at(sg, sy, p)]
        same_at(sg, sy, p) || ((occ_t(p, t1) || occ_t(p, t2)) && dead_only(sg, p, t1)
            && dead_only(sg, p, t2)) by {
        if p != y {
            assert(sub_ty(sy, p) == sub_ty(sg, p));
        }
    }
    let (e, u) = (Rw::Empty, Typ::Unit);
    let ra = Rw::Maybe("l"@, Box::new(Typ::Var(r)), Box::new(Typ::Var(y)), Box::new(u), Box::new(e));
    let rb = Rw::Maybe("l"@, Box::new(Typ::Var(q)), Box::new(Typ::Bool), Box::new(u), Box::new(e));
    let r1b = Rw::Ext("b"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(e));
    let r2b = Rw::Ext("b"@, Box::new(tb), Box::new(u), Box::new(e));
    assert(ta == Typ::Record(ra) && tb == Typ::Record(rb));
    assert(t1 == Typ::Record(Rw::Ext("a"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(r1b))));
    assert(t2 == Typ::Record(Rw::Ext("a"@, Box::new(ta), Box::new(u), Box::new(r2b))));
    assert(apply(sg, Typ::Var(r)) == Typ::Bool && apply(sg, Typ::Var(q)) == Typ::Bool);
    assert(psr_a(sg, ra) && psr_a(sg, rb));
    assert(ps_a(sg, ta) && ps_a(sg, tb));
    assert(psr_a(sg, r2b) && psr_a(sg, r1b));
    assert(ps_a(sg, t2) && ps_a(sg, t1));
    assert(flags_leaf_rw(ra) && flags_leaf_rw(rb));
    assert(flags_leaf(ta) && flags_leaf(tb));
    assert(flags_leaf_rw(r2b) && flags_leaf_rw(r1b));
    assert(flags_leaf(t2) && flags_leaf(t1));
    lemma_dead_frame(sg, sy, t1);
    lemma_dead_frame(sg, sy, t2);
}

/// The record `{a: ta, b: tb, c: tc}` of three plain fields.
pub open spec fn cx_rec3(ta: Typ, tb: Typ, tc: Typ) -> Typ {
    let u = Typ::Unit;
    Typ::Record(
        Rw::Ext(
            "a"@,
            Box::new(ta),
            Box::new(u),
            Box::new(
                Rw::Ext(
                    "b"@,
                    Box::new(tb),
                    Box::new(u),
                    Box::new(Rw::Ext("c"@, Box::new(tc), Box::new(u), Box::new(Rw::Empty))),
                ),
            ),
        ),
    )
}

/// A counterexample to step 2 under `rows_agree` alone, with the re-choice over dead-only atoms;
/// `meets_agree` excludes `sg` (`example_meets_agree_excludes_live_copy`). The unifier takes
/// `{a: v, b: v, c: y}` against `{a: {l^r: y}, b: {l^q: Int}, c: w}` cleanly to a store that
/// binds `v` to `{l^r: y}`, `r` to `q`, `y` to `Int` and `w` to `Int`. `sg` sends `v` to `{}`,
/// `r` and `q` to `Bool` and `y` and `w` to `Bool`; it unifies the two and the rows agree, since
/// the two `l` entries are never paired in the inputs' images. `y` stands live in the `c` entry of
/// the first input, so it is not dead-only and every re-choice keeps it at `Bool`, and no `sg2`
/// agrees with it at `y` and respects the store.
proof fn example_rechoice_misses_live_copy(
    sg: Subst,
    sg1: Subst,
    s: &Store,
    sg2: Subst,
    v: u32,
    r: u32,
    q: u32,
    y: u32,
    w: u32,
)
    requires
        v != r && v != q && v != y && v != w && r != q && r != y && r != w && q != y && q != w && y
            != w,
        (sg.ty)(v) == Typ::Record(Rw::Empty),
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
        (sg.ty)(y) == Typ::Bool,
        (sg.ty)(w) == Typ::Bool,
        re_at(
            sg,
            sg1,
            cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y)),
            cx_rec3(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int), Typ::Var(w)),
        ),
        bound(s, y) == Some(Typ::Int),
        respects(sg2, s),
    ensures
        unifies(
            sg,
            cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y)),
            cx_rec3(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int), Typ::Var(w)),
        ),
        rows_agree(
            sg,
            cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y)),
            cx_rec3(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int), Typ::Var(w)),
        ),
        !agree(sg1, sg2, y as int + 1),
{
    let e = Rw::Empty;
    let (l, u, bl) = ("l"@, Typ::Unit, Typ::Bool);
    let t1 = cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y));
    let t2 = cx_rec3(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int), Typ::Var(w));
    let ma = Rw::Maybe(l, Box::new(bl), Box::new(bl), Box::new(u), Box::new(e));
    let mb = Rw::Maybe(l, Box::new(bl), Box::new(Typ::Int), Box::new(u), Box::new(e));
    let (te, ta, tb) = (Typ::Record(e), Typ::Record(ma), Typ::Record(mb));
    reveal_with_fuel(apply, 4);
    reveal_with_fuel(apply_rw, 4);
    assert(apply(sg, cx_maybe(Typ::Var(r), Typ::Var(y))) == ta);
    assert(apply(sg, cx_maybe(Typ::Var(q), Typ::Int)) == tb);
    assert(apply(sg, t1) == cx_rec3(te, te, bl));
    let rw2 = Rw::Ext("c"@, Box::new(Typ::Var(w)), Box::new(u), Box::new(e));
    let rw1 = Rw::Ext("b"@, Box::new(cx_maybe(Typ::Var(q), Typ::Int)), Box::new(u), Box::new(rw2));
    assert(apply_rw(sg, rw2) == Rw::Ext("c"@, Box::new(bl), Box::new(u), Box::new(e)));
    assert(apply_rw(sg, rw1) == Rw::Ext(
        "b"@,
        Box::new(tb),
        Box::new(u),
        Box::new(Rw::Ext("c"@, Box::new(bl), Box::new(u), Box::new(e))),
    ));
    assert(apply(sg, t2) == cx_rec3(ta, tb, bl));
    lemma_kr_all_abs(l, bl, u, e);
    lemma_kr_all_abs(l, Typ::Int, u, e);
    lemma_kr_all_sym(ma, e);
    lemma_kr_all_sym(mb, e);
    lemma_kall_rows(e, ma);
    lemma_kall_rows(e, mb);
    lemma_kall_refl(u);
    lemma_kall_refl(bl);
    lemma_kr_all_refl(e);
    let rc = Rw::Ext("c"@, Box::new(bl), Box::new(u), Box::new(e));
    let rb1 = Rw::Ext("b"@, Box::new(te), Box::new(u), Box::new(rc));
    let rb2 = Rw::Ext("b"@, Box::new(tb), Box::new(u), Box::new(rc));
    let ra1 = Rw::Ext("a"@, Box::new(te), Box::new(u), Box::new(rb1));
    let ra2 = Rw::Ext("a"@, Box::new(ta), Box::new(u), Box::new(rb2));
    lemma_kr_all_cons("c"@, bl, u, e, bl, u, e);
    lemma_kr_all_cons("b"@, te, u, rc, tb, u, rc);
    lemma_kr_all_cons("a"@, te, u, rb1, ta, u, rb2);
    lemma_kall_rows(ra1, ra2);
    reveal_with_fuel(rents, 4);
    reveal_with_fuel(ag_l, 3);
    reveal_with_fuel(ag_l_eq, 2);
    reveal_with_fuel(ag_n, 2);
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(e, m), rents(ma, m)) by {
        assert(rents(e, m) =~= Seq::<(bool, Typ, Typ)>::empty());
    }
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(e, m), rents(mb, m)) by {
        assert(rents(e, m) =~= Seq::<(bool, Typ, Typ)>::empty());
    }
    lemma_ag_record(0, e, ma);
    lemma_ag_record(0, e, mb);
    assert(ag_n(1, bl, bl));
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(1)(rents(ra1, m), rents(ra2, m)) by {
        if m == "a"@ {
            assert(rents(ra1, m) =~= seq![(false, te, u)]);
            assert(rents(ra2, m) =~= seq![(false, ta, u)]);
        } else if m == "b"@ {
            assert(rents(ra1, m) =~= seq![(false, te, u)]);
            assert(rents(ra2, m) =~= seq![(false, tb, u)]);
        } else if m == "c"@ {
            assert(rents(ra1, m) =~= seq![(false, bl, u)]);
            assert(rents(ra2, m) =~= seq![(false, bl, u)]);
        } else {
            assert(rents(ra1, m) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(1, ra1, ra2);
    assert(ag_n(2, apply(sg, t1), apply(sg, t2)));
    reveal_with_fuel(dead_t, 2);
    reveal_with_fuel(dead_rw, 4);
    let ry = Rw::Ext("c"@, Box::new(Typ::Var(y)), Box::new(u), Box::new(e));
    let ry1 = Rw::Ext("b"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(ry));
    assert(!dead_t(sg, y, false, Typ::Var(y)));
    assert(!dead_rw(sg, y, false, ry));
    assert(!dead_rw(sg, y, false, ry1));
    assert(t1 == Typ::Record(Rw::Ext("a"@, Box::new(Typ::Var(v)), Box::new(u), Box::new(ry1))));
    assert(!dead_only(sg, y, t1));
    assert(same_at(sg, sg1, y));
    assert(apply(sg2, Typ::Int) == Typ::Int);
    assert(kall(sub_ty(sg2, y), Typ::Int));
    lemma_kall_clash(bl, Typ::Int);
}

/// `meets_agree` excludes the witness of `example_rechoice_misses_live_copy`. The two `l` entries
/// both meet `v`, so they meet each other, and `sg` reads both absent with fields `Bool` and
/// `Int`. No re-choice helps: `r`, `q` and `y` each stand somewhere `sg` reads live.
proof fn example_meets_agree_excludes_live_copy(
    s: &Store,
    sg: Subst,
    v: u32,
    r: u32,
    q: u32,
    y: u32,
    w: u32,
)
    requires
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
        (sg.ty)(y) == Typ::Bool,
    ensures
        !meets_agree(
            s,
            sg,
            cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y)),
            cx_rec3(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int), Typ::Var(w)),
        ),
{
    let (ta, tb) = (cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Int));
    let t1 = cx_rec3(Typ::Var(v), Typ::Var(v), Typ::Var(y));
    let t2 = cx_rec3(ta, tb, Typ::Var(w));
    let (r1, r2) = (t1->Record_0, t2->Record_0);
    let (tv, u, e) = (Typ::Var(v), Typ::Unit, Rw::Empty);
    reveal_with_fuel(rents, 4);
    assert(rents(r1, "a"@) =~= seq![(false, tv, u)]);
    assert(rents(r2, "a"@) =~= seq![(false, ta, u)]);
    assert(rents(r1, "b"@) =~= seq![(false, tv, u)]);
    assert(rents(r2, "b"@) =~= seq![(false, tb, u)]);
    assert(rents(r1, "a"@)[0].1 == tv && rents(r2, "a"@)[0].1 == ta);
    assert(rents(r1, "b"@)[0].1 == tv && rents(r2, "b"@)[0].1 == tb);
    assert(row_part(s, t1, r1, r2, tv, ta));
    assert(row_part(s, t1, r1, r2, tv, tb));
    assert(meet_part(s, t1, t2, tv, ta));
    assert(meet_part(s, t1, t2, tv, tb));
    assert(meets(s, 0, t1, t2, t1, t2));
    lemma_meets_part(s, 0, t1, t2, t1, t2, tv, ta);
    lemma_meets_part(s, 0, t1, t2, t1, t2, tv, tb);
    lemma_meets_sym(s, 1, t1, t2, tv, ta);
    lemma_meets_sym(s, 1, t1, t2, tv, tb);
    lemma_meets_junction(s, 2, t1, t2, ta, tv, tb);
    lemma_meets_sym(s, 3, t1, t2, ta, tb);
    reveal_with_fuel(dead_t, 2);
    reveal_with_fuel(dead_rw, 4);
    let ry = Rw::Ext("c"@, Box::new(Typ::Var(y)), Box::new(u), Box::new(e));
    let ry1 = Rw::Ext("b"@, Box::new(tv), Box::new(u), Box::new(ry));
    assert(!dead_rw(sg, y, false, ry));
    assert(!dead_rw(sg, y, false, ry1));
    assert(t1 == Typ::Record(Rw::Ext("a"@, Box::new(tv), Box::new(u), Box::new(ry1))));
    assert(!dead_only(sg, y, t1));
    let rw = Rw::Ext("c"@, Box::new(Typ::Var(w)), Box::new(u), Box::new(e));
    let rq = Rw::Ext("b"@, Box::new(tb), Box::new(u), Box::new(rw));
    assert(t2 == Typ::Record(Rw::Ext("a"@, Box::new(ta), Box::new(u), Box::new(rq))));
    let mr = Rw::Maybe("l"@, Box::new(Typ::Var(r)), Box::new(Typ::Var(y)), Box::new(u), Box::new(e));
    let mq = Rw::Maybe("l"@, Box::new(Typ::Var(q)), Box::new(Typ::Int), Box::new(u), Box::new(e));
    assert(ta == Typ::Record(mr) && tb == Typ::Record(mq));
    assert(!dead_t(sg, r, false, Typ::Var(r)));
    assert(!dead_rw(sg, r, false, mr));
    assert(!dead_t(sg, r, false, ta));
    assert(!dead_only(sg, r, t2));
    assert(!dead_t(sg, q, false, Typ::Var(q)));
    assert(!dead_rw(sg, q, false, mq));
    assert(!dead_t(sg, q, false, tb));
    assert(!dead_rw(sg, q, false, rq));
    assert(!dead_only(sg, q, t2));
    reveal_with_fuel(apply, 4);
    reveal_with_fuel(apply_rw, 4);
    let ma = Rw::Maybe("l"@, Box::new(Typ::Bool), Box::new(Typ::Bool), Box::new(u), Box::new(e));
    let mb = Rw::Maybe("l"@, Box::new(Typ::Bool), Box::new(Typ::Int), Box::new(u), Box::new(e));
    if meets_agree(s, sg, t1, t2) {
        let sg1 = choose|sg1: Subst| #[trigger] re_at(sg, sg1, t1, t2) && meets_ag(s, sg1, t1, t2);
        assert(same_at(sg, sg1, r));
        assert(same_at(sg, sg1, q));
        assert(same_at(sg, sg1, y));
        assert(apply(sg1, ta) == Typ::Record(ma));
        assert(apply(sg1, tb) == Typ::Record(mb));
        assert(rows_agree(sg1, tb, ta));
        let m = choose|m: nat| ag_n(m, apply(sg1, tb), apply(sg1, ta));
        example_rows_agree_rejects_dead_clash(m);
    }
}

/// Every pair the inputs meet is in `p`, when `p` holds of the inputs and is closed under one step.
proof fn lemma_meets_in(
    s: &Store,
    n: nat,
    t1: Typ,
    t2: Typ,
    a: Typ,
    b: Typ,
    p: spec_fn(Typ, Typ) -> bool,
)
    requires
        p(t1, t2),
        forall|x: Typ, y: Typ| #[trigger] meets_from(s, p, x, y) ==> p(x, y),
        meets(s, n, t1, t2, a, b),
    ensures
        p(a, b),
    decreases n,
{
    if !(a == t1 && b == t2) {
        let m = meets_eq(s, (n - 1) as nat, t1, t2);
        assert forall|x: Typ, y: Typ| #[trigger] m(x, y) implies p(x, y) by {
            lemma_meets_in(s, (n - 1) as nat, t1, t2, x, y, p);
        }
        lemma_meets_from_mono(s, m, p, a, b);
    }
}

proof fn lemma_meets_from_mono(
    s: &Store,
    m: spec_fn(Typ, Typ) -> bool,
    p: spec_fn(Typ, Typ) -> bool,
    a: Typ,
    b: Typ,
)
    requires
        meets_from(s, m, a, b),
        forall|x: Typ, y: Typ| #[trigger] m(x, y) ==> p(x, y),
    ensures
        meets_from(s, p, a, b),
{
    if exists|j: Typ| junction(j) && #[trigger] m(a, j) && m(j, b) {
        let j = choose|j: Typ| junction(j) && #[trigger] m(a, j) && m(j, b);
        assert(p(a, j) && p(j, b));
    }
    if exists|c: Typ, d: Typ| #[trigger] m(c, d) && meet_part(s, c, d, a, b) {
        let (c, d) = choose|c: Typ, d: Typ| #[trigger] m(c, d) && meet_part(s, c, d, a, b);
        assert(p(c, d));
    }
}

/// The pairs `{a: v, b: v}` and `{a: {l^r: y}, b: {l^q: Bool}}` meet: the inputs, the fields of
/// each label against `v`, the two `l` entries against each other through `v`, their fields
/// against each other through `y`, and the flags.
pub open spec fn cx_bound_pairs(v: u32, r: u32, q: u32, y: u32) -> spec_fn(Typ, Typ) -> bool {
    let (tv, ty, u, bl) = (Typ::Var(v), Typ::Var(y), Typ::Unit, Typ::Bool);
    let (ma, mb) = (cx_maybe(Typ::Var(r), ty), cx_maybe(Typ::Var(q), bl));
    let (t1, t2) = (cx_rec(tv, tv), cx_rec(ma, mb));
    |a: Typ, b: Typ|
        {
            ||| a == t1 && b == t2
            ||| a == t2 && b == t1
            ||| a == tv && (b == ma || b == mb)
            ||| b == tv && (a == ma || a == mb)
            ||| a == u && b == u
            ||| (a == ma || a == mb) && (b == ma || b == mb)
            ||| (a == ty || a == bl) && (b == ty || b == bl)
        }
}

proof fn lemma_cx_bound_closed(s: &Store, v: u32, r: u32, q: u32, y: u32, a: Typ, b: Typ)
    requires
        v != r && v != q && v != y && r != q && r != y && q != y,
        meets_from(s, cx_bound_pairs(v, r, q, y), a, b),
    ensures
        cx_bound_pairs(v, r, q, y)(a, b),
{
    let p = cx_bound_pairs(v, r, q, y);
    let (tv, ty, u, bl, e) = (Typ::Var(v), Typ::Var(y), Typ::Unit, Typ::Bool, Rw::Empty);
    let (ma, mb) = (cx_maybe(Typ::Var(r), ty), cx_maybe(Typ::Var(q), bl));
    let (t1, t2) = (cx_rec(tv, tv), cx_rec(ma, mb));
    let l = "l"@;
    let mr = Rw::Maybe(l, Box::new(Typ::Var(r)), Box::new(ty), Box::new(u), Box::new(e));
    let mq = Rw::Maybe(l, Box::new(Typ::Var(q)), Box::new(bl), Box::new(u), Box::new(e));
    let rb1 = Rw::Ext("b"@, Box::new(tv), Box::new(u), Box::new(e));
    let rb2 = Rw::Ext("b"@, Box::new(mb), Box::new(u), Box::new(e));
    let r1 = Rw::Ext("a"@, Box::new(tv), Box::new(u), Box::new(rb1));
    let r2 = Rw::Ext("a"@, Box::new(ma), Box::new(u), Box::new(rb2));
    assert(t1 == Typ::Record(r1) && t2 == Typ::Record(r2));
    assert(ma == Typ::Record(mr) && mb == Typ::Record(mq));
    assert(ma != mb);
    reveal_with_fuel(row_tail, 3);
    reveal_with_fuel(rents, 3);
    if exists|j: Typ| junction(j) && #[trigger] p(a, j) && p(j, b) {
        let j = choose|j: Typ| junction(j) && #[trigger] p(a, j) && p(j, b);
        assert(j == tv || j == ty);
    }
    if exists|c: Typ, d: Typ| #[trigger] p(c, d) && meet_part(s, c, d, a, b) {
        let (c, d) = choose|c: Typ, d: Typ| #[trigger] p(c, d) && meet_part(s, c, d, a, b);
        assert(c is Record && d is Record);
        let (rc, rd) = (c->Record_0, d->Record_0);
        assert(row_part(s, c, rc, rd, a, b));
        assert(row_tail(rc) == e);
        let (lb, k) = choose|lb: Seq<char>, k: int|
            0 <= k < rents(rc, lb).len() && k < rents(rd, lb).len() && {
                ||| a == #[trigger] rents(rc, lb)[k].1 && b == rents(rd, lb)[k].1
                ||| a == rents(rc, lb)[k].2 && b == rents(rd, lb)[k].2
            };
        if c == t1 || c == t2 {
            assert(d == t1 || d == t2);
            if lb == "a"@ {
                assert(rents(r1, lb) =~= seq![(false, tv, u)]);
                assert(rents(r2, lb) =~= seq![(false, ma, u)]);
            } else if lb == "b"@ {
                assert(rents(r1, lb) =~= seq![(false, tv, u)]);
                assert(rents(r2, lb) =~= seq![(false, mb, u)]);
            } else {
                assert(rents(r1, lb) =~= Seq::<(bool, Typ, Typ)>::empty());
            }
        } else {
            assert(c == ma || c == mb);
            assert(d == ma || d == mb);
            if lb == l {
                assert(rents(mr, lb) =~= seq![(false, ty, u)]);
                assert(rents(mq, lb) =~= seq![(false, bl, u)]);
            } else {
                assert(rents(mr, lb) =~= Seq::<(bool, Typ, Typ)>::empty());
                assert(rents(mq, lb) =~= Seq::<(bool, Typ, Typ)>::empty());
            }
        }
    }
}

/// The inputs of #1021's first counterexample, `{a: v, b: v}` against
/// `{a: {l^r: y}, b: {l^q: Bool}}`, meet `meets_agree` at the re-choice that reads `y` as `Bool`.
proof fn example_meets_agree_dead_field_var(s: &Store, sg: Subst, v: u32, r: u32, q: u32, y: u32)
    requires
        v != r && v != q && v != y && r != q && r != y && q != y,
        (sg.ty)(v) == Typ::Record(Rw::Empty),
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
    ensures
        meets_agree(
            s,
            sg,
            cx_rec(Typ::Var(v), Typ::Var(v)),
            cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool)),
        ),
{
    let p = cx_bound_pairs(v, r, q, y);
    let (tv, ty, u, bl, e) = (Typ::Var(v), Typ::Var(y), Typ::Unit, Typ::Bool, Rw::Empty);
    let (ma, mb) = (cx_maybe(Typ::Var(r), ty), cx_maybe(Typ::Var(q), bl));
    let (t1, t2) = (cx_rec(tv, tv), cx_rec(ma, mb));
    let sy = cx_with(sg, y, bl);
    example_rechoice_dead_field_var(sg, v, r, q, y);
    assert forall|x: Typ, z: Typ| #[trigger] meets_from(s, p, x, z) implies p(x, z) by {
        lemma_cx_bound_closed(s, v, r, q, y, x, z);
    }
    let mm = Rw::Maybe("l"@, Box::new(bl), Box::new(bl), Box::new(u), Box::new(e));
    let (te, tm) = (Typ::Record(e), Typ::Record(mm));
    reveal_with_fuel(apply, 3);
    reveal_with_fuel(apply_rw, 3);
    assert(sub_ty(sy, v) == te && sub_ty(sy, r) == bl && sub_ty(sy, q) == bl && sub_ty(sy, y)
        == bl);
    assert(apply(sy, tv) == te);
    assert(apply(sy, ma) == tm);
    assert(apply(sy, mb) == tm);
    let rb1 = Rw::Ext("b"@, Box::new(te), Box::new(u), Box::new(e));
    let rb2 = Rw::Ext("b"@, Box::new(tm), Box::new(u), Box::new(e));
    let r1 = Rw::Ext("a"@, Box::new(te), Box::new(u), Box::new(rb1));
    let r2 = Rw::Ext("a"@, Box::new(tm), Box::new(u), Box::new(rb2));
    assert(apply(sy, t1) == Typ::Record(r1));
    assert(apply_rw(sy, Rw::Ext("b"@, Box::new(mb), Box::new(u), Box::new(e))) == rb2);
    assert(apply(sy, t2) == Typ::Record(r2));
    reveal_with_fuel(rents, 3);
    reveal_with_fuel(ag_l, 3);
    reveal_with_fuel(ag_l_eq, 2);
    reveal_with_fuel(ag_n, 2);
    lemma_kall_refl(bl);
    lemma_kall_refl(u);
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(e, m), rents(mm, m)) by {
        assert(rents(e, m) =~= Seq::<(bool, Typ, Typ)>::empty());
    }
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(mm, m), rents(e, m)) by {
        assert(rents(e, m) =~= Seq::<(bool, Typ, Typ)>::empty());
    }
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(0)(rents(mm, m), rents(mm, m)) by {
        if m == "l"@ {
            assert(rents(mm, m) =~= seq![(true, bl, u)]);
        } else {
            assert(rents(mm, m) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(0, e, mm);
    lemma_ag_record(0, mm, e);
    lemma_ag_record(0, mm, mm);
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(1)(rents(r1, m), rents(r2, m)) by {
        if m == "a"@ || m == "b"@ {
            assert(rents(r1, m) =~= seq![(false, te, u)]);
            assert(rents(r2, m) =~= seq![(false, tm, u)]);
        } else {
            assert(rents(r1, m) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    assert forall|m: Seq<char>| #[trigger] ag_l_eq(1)(rents(r2, m), rents(r1, m)) by {
        if m == "a"@ || m == "b"@ {
            assert(rents(r1, m) =~= seq![(false, te, u)]);
            assert(rents(r2, m) =~= seq![(false, tm, u)]);
        } else {
            assert(rents(r1, m) =~= Seq::<(bool, Typ, Typ)>::empty());
        }
    }
    lemma_ag_record(1, r1, r2);
    lemma_ag_record(1, r2, r1);
    assert forall|n: nat, a: Typ, b: Typ| #[trigger] meets(s, n, t1, t2, a, b) implies rows_agree(
        sy,
        a,
        b,
    ) by {
        lemma_meets_in(s, n, t1, t2, a, b, p);
        if a == t1 && b == t2 {
            assert(ag_n(2, apply(sy, a), apply(sy, b)));
        } else if a == t2 && b == t1 {
            assert(ag_n(2, apply(sy, a), apply(sy, b)));
        } else {
            assert(ag_n(1, apply(sy, a), apply(sy, b)));
        }
    }
    assert(re_at(sg, sy, t1, t2) && meets_ag(s, sy, t1, t2));
}

/// The inputs of `example_meets_agree_dead_field_var` on a store `s0` that binds an old variable
/// `x` to `y`, with `sg` reading `x` as `Int`. The unifier binds `y` to `Bool`, and the final
/// store `s` reads `x` as `y`, so `agree` and `respects(_, s)` both fix the re-choice's image of
/// `x`. The re-choice `sx` that reads `y` as `Bool` reads `x` as `Bool` too (`re_bound`), and meets
/// the binding clauses of `respects(_, s)` at `x` and `y`.
#[verifier::spinoff_prover]
proof fn example_rechoice_reaches_bound_copy(
    sg: Subst,
    s0: &Store,
    s: &Store,
    a: Typ,
    b: Typ,
    v: u32,
    r: u32,
    q: u32,
    y: u32,
    x: u32,
)
    requires
        v != r && v != q && v != y && r != q && r != y && q != y,
        x != v && x != r && x != q && x != y,
        (sg.ty)(r) == Typ::Bool,
        (sg.ty)(q) == Typ::Bool,
        (sg.ty)(x) == Typ::Int,
        full(s0, a) == cx_rec(Typ::Var(v), Typ::Var(v)),
        full(s0, b) == cx_rec(cx_maybe(Typ::Var(r), Typ::Var(y)), cx_maybe(Typ::Var(q), Typ::Bool)),
        bound(s0, x) is Some,
        full(s0, Typ::Var(x)) == Typ::Var(y),
        bound(s, x) == Some(Typ::Var(y)),
        bound(s, y) == Some(Typ::Bool),
    ensures
        ({
            let sx = cx_with(cx_with(sg, y, Typ::Bool), x, Typ::Bool);
            &&& re_choice(s0, sg, sx, a, b)
            &&& kall(sub_ty(sx, x), apply(sx, bound(s, x)->Some_0))
            &&& kall(sub_ty(sx, y), apply(sx, bound(s, y)->Some_0))
        }),
{
    let (tv, ty, bl) = (Typ::Var(v), Typ::Var(y), Typ::Bool);
    let (ma, mb) = (cx_maybe(Typ::Var(r), ty), cx_maybe(Typ::Var(q), bl));
    let (t1, t2) = (cx_rec(tv, tv), cx_rec(ma, mb));
    let sy = cx_with(sg, y, bl);
    let sx = cx_with(sy, x, bl);
    reveal_with_fuel(occ_t, 3);
    reveal_with_fuel(occ_rw, 3);
    reveal_with_fuel(occ_args, 2);
    reveal_with_fuel(dead_t, 3);
    reveal_with_fuel(dead_rw, 3);
    assert(occ_t(y, ma));
    assert(occ_t(y, t2));
    assert(dead_only(sg, y, ma));
    assert(dead_only(sg, y, mb));
    assert(dead_only(sg, y, t2));
    assert(dead_only(sg, y, t1));
    assert(re_free(sg, y, t1, t2));
    assert(dead_only(sg, x, ma));
    assert(dead_only(sg, x, mb));
    assert(dead_only(sg, x, t2));
    assert(dead_only(sg, x, t1));
    assert(occ_t(y, full(s0, Typ::Var(x))));
    assert(apply(sx, full(s0, Typ::Var(x))) == bl);
    assert(re_bound(s0, sg, sx, t1, t2, x));
    assert forall|p: u32| #![trigger same_at(sg, sx, p)]
        same_at(sg, sx, p) || re_free(sg, p, t1, t2) || re_bound(s0, sg, sx, t1, t2, p) by {
        if p != y && p != x {
            assert(sub_ty(sx, p) == sub_ty(sg, p));
        }
    }
    assert(re_at_s(s0, sg, sx, t1, t2));
    assert forall|p: u32| #![trigger same_at(sg, sx, p)] same_at(sg, sx, p) || dead_only(sg, p, t1) by {
        if p != y && p != x {
            assert(sub_ty(sx, p) == sub_ty(sg, p));
        }
    }
    assert forall|p: u32| #![trigger same_at(sg, sx, p)] same_at(sg, sx, p) || dead_only(sg, p, t2) by {
        if p != y && p != x {
            assert(sub_ty(sx, p) == sub_ty(sg, p));
        }
    }
    reveal_with_fuel(ps_a, 3);
    reveal_with_fuel(psr_a, 3);
    reveal_with_fuel(flags_leaf, 3);
    reveal_with_fuel(flags_leaf_rw, 3);
    let (e, u) = (Rw::Empty, Typ::Unit);
    let ra = Rw::Maybe("l"@, Box::new(Typ::Var(r)), Box::new(ty), Box::new(u), Box::new(e));
    let rb = Rw::Maybe("l"@, Box::new(Typ::Var(q)), Box::new(bl), Box::new(u), Box::new(e));
    let r1b = Rw::Ext("b"@, Box::new(tv), Box::new(u), Box::new(e));
    let r2b = Rw::Ext("b"@, Box::new(mb), Box::new(u), Box::new(e));
    assert(ma == Typ::Record(ra) && mb == Typ::Record(rb));
    assert(t1 == Typ::Record(Rw::Ext("a"@, Box::new(tv), Box::new(u), Box::new(r1b))));
    assert(t2 == Typ::Record(Rw::Ext("a"@, Box::new(ma), Box::new(u), Box::new(r2b))));
    assert(apply(sg, Typ::Var(r)) == bl && apply(sg, Typ::Var(q)) == bl);
    assert(psr_a(sg, ra) && psr_a(sg, rb));
    assert(ps_a(sg, ma) && ps_a(sg, mb));
    assert(psr_a(sg, r2b) && psr_a(sg, r1b));
    assert(ps_a(sg, t2) && ps_a(sg, t1));
    assert(flags_leaf_rw(ra) && flags_leaf_rw(rb));
    assert(flags_leaf(ma) && flags_leaf(mb));
    assert(flags_leaf_rw(r2b) && flags_leaf_rw(r1b));
    assert(flags_leaf(t2) && flags_leaf(t1));
    lemma_dead_frame(sg, sx, t1);
    lemma_dead_frame(sg, sx, t2);
    lemma_kall_refl(bl);
}

/// `sg` is a re-choice of itself on any pair.
proof fn lemma_re_choice_empty(s: &Store, sg: Subst, a: Typ, b: Typ)
    ensures
        re_choice(s, sg, sg, a, b),
{
    lemma_kall_refl(apply(sg, full(s, a)));
    lemma_kall_refl(apply(sg, full(s, b)));
}

/// A re-choice on two types of the class `xf_t` whose flags are leaves is `sg` itself: such a type
/// has no dead place, so an atom that stands in it is not dead-only.
pub proof fn lemma_re_choice_xf(s: &Store, sg: Subst, sg1: Subst, a: Typ, b: Typ)
    requires
        re_choice(s, sg, sg1, a, b),
        xf_t(full(s, a)),
        xf_t(full(s, b)),
        flags_leaf(full(s, a)),
        flags_leaf(full(s, b)),
    ensures
        sg1 == sg,
{
    let (fa, fb) = (full(s, a), full(s, b));
    assert forall|p: u32| !#[trigger] re_free(sg, p, fa, fb) by {
        if dead_only(sg, p, fa) && dead_only(sg, p, fb) {
            lemma_xf_dead_no_occ(sg, p, fa);
            lemma_xf_dead_no_occ(sg, p, fb);
        }
    }
    assert forall|p: u32| #[trigger] same_at(sg, sg1, p) by {
        if !same_at(sg, sg1, p) {
            assert(!re_free(sg, p, fa, fb));
        }
    }
    assert forall|p: u32| #[trigger] (sg1.ty)(p) == (sg.ty)(p) by {
        assert(same_at(sg, sg1, p));
    }
    assert forall|p: u32| #[trigger] (sg1.row)(p) == (sg.row)(p) by {
        assert(same_at(sg, sg1, p));
    }
    assert(sg1.ty =~= sg.ty);
    assert(sg1.row =~= sg.row);
}

/// In a type of the class `xf_t` whose flags are leaves, an atom read dead from the top does not
/// stand at all.
proof fn lemma_xf_dead_no_occ(sg: Subst, p: u32, t: Typ)
    requires
        xf_t(t),
        flags_leaf(t),
        dead_t(sg, p, false, t),
    ensures
        !occ_t(p, t),
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(_, r) => {
            lemma_xf_dead_no_occ_args(sg, p, t, 0);
            lemma_xf_dead_no_occ(sg, p, *r);
        },
        Typ::Record(r) | Typ::Variant(r) => lemma_xf_dead_no_occ_rw(sg, p, r),
        _ => {},
    }
}

proof fn lemma_xf_dead_no_occ_rw(sg: Subst, p: u32, r: Rw)
    requires
        xf_rw(r),
        flags_leaf_rw(r),
        dead_rw(sg, p, false, r),
    ensures
        !occ_rw(p, r),
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            lemma_xf_dead_no_occ(sg, p, *t);
            assert(leaf_t(*m) && dead_t(sg, p, false, *m));
            if let Typ::Var(w) = *m {
                assert(w != p);
            }
            assert(!occ_t(p, *m));
            lemma_xf_dead_no_occ_rw(sg, p, *rest);
        },
        Rw::Var(w) => {
            assert(w != p);
        },
        _ => {},
    }
}

proof fn lemma_xf_dead_no_occ_args(sg: Subst, p: u32, t: Typ, i: nat)
    requires
        xf_t(t),
        flags_leaf(t),
        dead_t(sg, p, false, t),
        t is Func,
    ensures
        !occ_args(p, t, i),
    decreases t, 1nat, (t->Func_0.len() - i) as nat,
{
    if i < t->Func_0.len() {
        let x = t->Func_0[i as int];
        assert(xf_t(x) && flags_leaf(x) && dead_t(sg, p, false, x));
        lemma_xf_dead_no_occ(sg, p, x);
        lemma_xf_dead_no_occ_args(sg, p, t, i + 1);
    }
}

/// No type or row variable of `ps` occurs where `apply` reads the type (it does not read a
/// recursive type).
pub open spec fn typ_avoids(t: Typ, ps: Set<u32>) -> bool
    decreases t,
{
    match t {
        Typ::Func(xs, r) => (forall|i: int|
            0 <= i < xs.len() ==> typ_avoids(#[trigger] xs[i], ps)) && typ_avoids(*r, ps),
        Typ::Record(r) | Typ::Variant(r) => rw_avoids(r, ps),
        Typ::Var(v) => !ps.contains(v),
        _ => true,
    }
}

pub open spec fn rw_avoids(r: Rw, ps: Set<u32>) -> bool
    decreases r,
{
    match r {
        Rw::Ext(_, t, m, rest) => typ_avoids(*t, ps) && typ_avoids(*m, ps) && rw_avoids(*rest, ps),
        Rw::Maybe(_, p, t, m, rest) => {
            typ_avoids(*p, ps) && typ_avoids(*t, ps) && typ_avoids(*m, ps) && rw_avoids(*rest, ps)
        },
        Rw::Var(w) => !ps.contains(w),
        Rw::Empty => true,
    }
}

/// An atom that a type does not mention occurs in it only where `sg` reads it dead.
proof fn lemma_dead_avoids(sg: Subst, p: u32, d: bool, t: Typ)
    requires
        typ_avoids(t, Set::empty().insert(p)),
    ensures
        dead_t(sg, p, d, t),
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => {
            assert forall|i: int| 0 <= i < xs.len() implies dead_t(sg, p, d, xs[i]) by {
                lemma_dead_avoids(sg, p, d, xs[i]);
            }
            lemma_dead_avoids(sg, p, d, *r);
        },
        Typ::Record(r) => lemma_dead_rw_avoids(sg, p, d, r),
        Typ::Variant(r) => lemma_dead_rw_avoids(sg, p, d, r),
        _ => {},
    }
}

proof fn lemma_dead_rw_avoids(sg: Subst, p: u32, d: bool, r: Rw)
    requires
        rw_avoids(r, Set::empty().insert(p)),
    ensures
        dead_rw(sg, p, d, r),
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            lemma_dead_avoids(sg, p, d, *t);
            lemma_dead_avoids(sg, p, d, *m);
            lemma_dead_rw_avoids(sg, p, d, *rest);
        },
        Rw::Maybe(_, q, t, m, rest) => {
            lemma_dead_avoids(sg, p, d, *q);
            lemma_dead_avoids(sg, p, d || apply(sg, *q) == Typ::Bool, *t);
            lemma_dead_avoids(sg, p, d, *m);
            lemma_dead_rw_avoids(sg, p, d, *rest);
        },
        _ => {},
    }
}

/// `sg1` leaves the type `t` the same type as `sg` makes it: one input's half of `re_choice`.
pub open spec fn re_keeps(sg: Subst, sg1: Subst, t: Typ) -> bool {
    kall(apply(sg1, t), apply(sg, t))
}

/// Not a function, record, variant or recursive type: a variable or a constant.
pub open spec fn leaf_t(t: Typ) -> bool {
    !(t is Func || t is Record || t is Variant || t is Rec)
}

/// Every method flag of `t` is a leaf (`METHOD`, `PLAIN` or a flag variable). The calculus has no
/// flags; this is what lets a flag be compared by `==` where `dead_t` keeps a re-chosen atom out.
pub open spec fn flags_leaf(t: Typ) -> bool
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => (forall|i: int| 0 <= i < xs.len() ==> flags_leaf(#[trigger] xs[i]))
            && flags_leaf(*r),
        Typ::Record(r) | Typ::Variant(r) => flags_leaf_rw(r),
        _ => true,
    }
}

pub open spec fn flags_leaf_rw(r: Rw) -> bool
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => leaf_t(*m) && flags_leaf(*t) && flags_leaf_rw(*rest),
        Rw::Maybe(_, _, t, m, rest) => leaf_t(*m) && flags_leaf(*t) && flags_leaf_rw(*rest),
        _ => true,
    }
}

/// `sg1` differs from `sg` only at atoms that `sg` reads dead in `t` from the top.
pub open spec fn off_dead(sg: Subst, sg1: Subst, t: Typ) -> bool {
    forall|p: u32| #![trigger same_at(sg, sg1, p)] same_at(sg, sg1, p) || dead_t(sg, p, false, t)
}

pub open spec fn off_dead_rw(sg: Subst, sg1: Subst, r: Rw) -> bool {
    forall|p: u32| #![trigger same_at(sg, sg1, p)] same_at(sg, sg1, p) || dead_rw(sg, p, false, r)
}

/// A leaf that `sg1` changes no live atom of reads the same under `sg1` as under `sg`.
proof fn lemma_leaf_same(sg: Subst, sg1: Subst, t: Typ)
    requires
        off_dead(sg, sg1, t),
        leaf_t(t),
    ensures
        apply(sg1, t) == apply(sg, t),
{
    if let Typ::Var(v) = t {
        assert(!dead_t(sg, v, false, t));
        assert(same_at(sg, sg1, v));
    }
}

/// A row related to another stays related when both gain an entry in front whose presences are
/// the same and whose fields and flags are related unless the presence is `Bool`.
proof fn lemma_rperm_cons_maybe(
    eq: spec_fn(Typ, Typ) -> bool,
    l: Seq<char>,
    p: Typ,
    t1: Typ,
    m1: Typ,
    r1: Rw,
    t2: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        rperm(eq, r1, r2),
        p == Typ::Bool || (eq(t1, t2) && eq(m1, m2)),
    ensures
        rperm(
            eq,
            Rw::Maybe(l, Box::new(p), Box::new(t1), Box::new(m1), Box::new(r1)),
            Rw::Maybe(l, Box::new(p), Box::new(t2), Box::new(m2), Box::new(r2)),
        ),
{
    let a = Rw::Maybe(l, Box::new(p), Box::new(t1), Box::new(m1), Box::new(r1));
    let b = Rw::Maybe(l, Box::new(p), Box::new(t2), Box::new(m2), Box::new(r2));
    assert(rtail(a) == rtail(r1) && rtail(b) == rtail(r2));
    assert forall|l2: Seq<char>| #[trigger] cols_rel(eq, rcols(a, l2), rcols(b, l2)) by {
        assert(cols_rel(eq, rcols(r1, l2), rcols(r2, l2)));
        if l2 == l {
            let (c1, c2) = (rcols(r1, l), rcols(r2, l));
            if !(p == Typ::Bool && c1.len() == 0 && rtail(r1) == Rw::Empty) {
                let (x, y) = (rcols(a, l), rcols(b, l));
                assert(x == seq![(p, t1, m1)].add(c1));
                assert(y == seq![(p, t2, m2)].add(c2));
                assert forall|i: int| #![trigger x[i], y[i]] 0 <= i < x.len() implies erel(
                    eq,
                    x[i],
                    y[i],
                ) by {
                    if i > 0 {
                        assert(x[i] == c1[i - 1]);
                        assert(y[i] == c2[i - 1]);
                        lemma_cols_at(eq, c1, c2, i - 1);
                    }
                }
            }
        }
    }
}

/// The same for an extension.
proof fn lemma_rperm_cons_ext(
    eq: spec_fn(Typ, Typ) -> bool,
    l: Seq<char>,
    t1: Typ,
    m1: Typ,
    r1: Rw,
    t2: Typ,
    m2: Typ,
    r2: Rw,
)
    requires
        rperm(eq, r1, r2),
        eq(t1, t2),
        eq(m1, m2),
    ensures
        rperm(
            eq,
            Rw::Ext(l, Box::new(t1), Box::new(m1), Box::new(r1)),
            Rw::Ext(l, Box::new(t2), Box::new(m2), Box::new(r2)),
        ),
{
    lemma_rperm_find(eq, l, t1, m1, r1, Rw::Ext(l, Box::new(t2), Box::new(m2), Box::new(r2)));
}

/// The frame at one depth: when `sg1` differs from `sg` only at atoms that occur in `t` only
/// inside fields `sg` reads absent, `t` reads under the two as types equal to `n` levels. The
/// presences of `t` are leaves (`ps_a`), so they read the same, and a field they make absent is
/// not compared.
proof fn lemma_kt_dead(sg: Subst, sg1: Subst, n: nat, t: Typ)
    requires
        off_dead(sg, sg1, t),
        ps_a(sg, t),
        flags_leaf(t),
    ensures
        kt(n, apply(sg1, t), apply(sg, t)),
    decreases t, 1nat, 0nat,
{
    reveal_with_fuel(kt, 2);
    match t {
        Typ::Func(xs, r) => {
            if n > 0 {
                lemma_ps_func(sg, xs, *r);
                let (a1, a2) = (apply(sg1, t), apply(sg, t));
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kt(
                    (n - 1) as nat,
                    a1->Func_0[i],
                    a2->Func_0[i],
                ) by {
                    assert(flags_leaf(xs[i]));
                    assert forall|p: u32| #[trigger]
                        same_at(sg, sg1, p) || dead_t(sg, p, false, xs[i]) by {
                        if !same_at(sg, sg1, p) {
                            assert(dead_t(sg, p, false, t));
                        }
                    }
                    lemma_kt_dead(sg, sg1, (n - 1) as nat, xs[i]);
                }
                assert forall|p: u32| #[trigger] same_at(sg, sg1, p) || dead_t(sg, p, false, *r) by {
                    if !same_at(sg, sg1, p) {
                        assert(dead_t(sg, p, false, t));
                    }
                }
                lemma_kt_dead(sg, sg1, (n - 1) as nat, *r);
                lemma_kt_args_all((n - 1) as nat, a1->Func_0, a2->Func_0);
            }
        },
        Typ::Record(r) => {
            if n > 0 {
                assert forall|p: u32| #[trigger] same_at(sg, sg1, p) || dead_rw(sg, p, false, r) by {
                    if !same_at(sg, sg1, p) {
                        assert(dead_t(sg, p, false, t));
                    }
                }
                lemma_rperm_dead(sg, sg1, (n - 1) as nat, r);
            }
        },
        Typ::Variant(r) => {
            if n > 0 {
                assert forall|p: u32| #[trigger] same_at(sg, sg1, p) || dead_rw(sg, p, false, r) by {
                    if !same_at(sg, sg1, p) {
                        assert(dead_t(sg, p, false, t));
                    }
                }
                lemma_rperm_dead(sg, sg1, (n - 1) as nat, r);
            }
        },
        Typ::Var(v) => {
            lemma_leaf_same(sg, sg1, t);
            lemma_kt_refl(n, apply(sg1, t));
        },
        _ => {
            lemma_kt_refl(n, apply(sg1, t));
        },
    }
}

proof fn lemma_rperm_dead(sg: Subst, sg1: Subst, n: nat, r: Rw)
    requires
        off_dead_rw(sg, sg1, r),
        psr_a(sg, r),
        flags_leaf_rw(r),
    ensures
        rperm(kt_eq(n), apply_rw(sg1, r), apply_rw(sg, r)),
    decreases r, 1nat, 0nat,
{
    let eq = kt_eq(n);
    match r {
        Rw::Ext(l, t, m, rest) => {
            assert forall|p: u32| #[trigger]
                same_at(sg, sg1, p) || (dead_t(sg, p, false, *t) && dead_t(sg, p, false, *m)
                    && dead_rw(sg, p, false, *rest)) by {
                if !same_at(sg, sg1, p) {
                    assert(dead_rw(sg, p, false, r));
                }
            }
            lemma_kt_dead(sg, sg1, n, *t);
            lemma_leaf_same(sg, sg1, *m);
            lemma_kt_refl(n, apply(sg, *m));
            lemma_rperm_dead(sg, sg1, n, *rest);
            lemma_rperm_cons_ext(
                eq,
                l,
                apply(sg1, *t),
                apply(sg1, *m),
                apply_rw(sg1, *rest),
                apply(sg, *t),
                apply(sg, *m),
                apply_rw(sg, *rest),
            );
        },
        Rw::Maybe(l, q, t, m, rest) => {
            let dq = apply(sg, *q) == Typ::Bool;
            assert forall|p: u32| #[trigger]
                same_at(sg, sg1, p) || (dead_t(sg, p, false, *q) && dead_t(sg, p, dq, *t)
                    && dead_t(sg, p, false, *m) && dead_rw(sg, p, false, *rest)) by {
                if !same_at(sg, sg1, p) {
                    assert(dead_rw(sg, p, false, r));
                }
            }
            assert(leaf_t(*q));
            lemma_leaf_same(sg, sg1, *q);
            let pp = apply(sg, *q);
            if !dq {
                lemma_kt_dead(sg, sg1, n, *t);
            }
            lemma_leaf_same(sg, sg1, *m);
            lemma_kt_refl(n, apply(sg, *m));
            lemma_rperm_dead(sg, sg1, n, *rest);
            lemma_rperm_cons_maybe(
                eq,
                l,
                pp,
                apply(sg1, *t),
                apply(sg1, *m),
                apply_rw(sg1, *rest),
                apply(sg, *t),
                apply(sg, *m),
                apply_rw(sg, *rest),
            );
        },
        _ => {
            if let Rw::Var(w) = r {
                assert(!dead_rw(sg, w, false, r));
                assert(same_at(sg, sg1, w));
            }
            assert forall|a: Typ| #[trigger] eq(a, a) by {
                lemma_kt_refl(n, a);
            }
            lemma_rperm_refl(eq, apply_rw(sg, r));
        },
    }
}

/// The dead-only frame: a `sg1` that differs from `sg` only at atoms dead-only in `t` leaves `t`
/// the same type up to `req`, whatever images it gives them.
pub proof fn lemma_dead_frame(sg: Subst, sg1: Subst, t: Typ)
    requires
        ps_a(sg, t),
        flags_leaf(t),
        forall|p: u32| #![trigger same_at(sg, sg1, p)] same_at(sg, sg1, p) || dead_only(sg, p, t),
    ensures
        re_keeps(sg, sg1, t),
{
    assert(off_dead(sg, sg1, t));
    assert forall|n: nat| #[trigger] kt(n, apply(sg1, t), apply(sg, t)) by {
        lemma_kt_dead(sg, sg1, n, t);
    }
}

/// The re-choices of two parts of a call, joined atom by atom: an atom `sg1` re-chooses takes
/// `sg1`'s images, any other `sg2`'s.
pub open spec fn re_join(sg: Subst, sg1: Subst, sg2: Subst) -> Subst {
    Sub {
        ty: |p: u32|
            if same_at(sg, sg1, p) {
                (sg2.ty)(p)
            } else {
                (sg1.ty)(p)
            },
        row: |p: u32|
            if same_at(sg, sg1, p) {
                (sg2.row)(p)
            } else {
                (sg1.row)(p)
            },
        ..sg
    }
}

/// Two re-choices on the inputs of a call, each made for one part: their join is a re-choice on
/// the inputs and keeps both. An atom may be re-chosen by both parts.
pub proof fn lemma_re_keeps_parts_dead(sg: Subst, sg1: Subst, sg2: Subst, t1: Typ, t2: Typ)
    requires
        re_at(sg, sg1, t1, t2),
        re_at(sg, sg2, t1, t2),
        ps_a(sg, t1),
        ps_a(sg, t2),
        flags_leaf(t1),
        flags_leaf(t2),
    ensures
        re_at(sg, re_join(sg, sg1, sg2), t1, t2),
        re_keeps(sg, re_join(sg, sg1, sg2), t1),
        re_keeps(sg, re_join(sg, sg1, sg2), t2),
{
    let j = re_join(sg, sg1, sg2);
    assert forall|p: u32| #![trigger same_at(sg, j, p)]
        same_at(sg, j, p) || ((occ_t(p, t1) || occ_t(p, t2)) && dead_only(sg, p, t1)
            && dead_only(sg, p, t2)) by {
        if same_at(sg, sg1, p) {
            assert(same_at(sg, sg2, p) ==> same_at(sg, j, p));
        } else {
            assert(sub_ty(j, p) == sub_ty(sg1, p));
        }
    }
    lemma_dead_frame(sg, j, t1);
    lemma_dead_frame(sg, j, t2);
}

/// A leaf reads dead alike under any two substitutions.
proof fn lemma_dead_leaf(sg: Subst, sg1: Subst, p: u32, d: bool, t: Typ)
    requires
        leaf_t(t),
    ensures
        dead_t(sg1, p, d, t) == dead_t(sg, p, d, t),
{
}

/// Where `sg1` differs from `sg` only at atoms dead in `t`, `sg1` reads an atom dead in `t`
/// only where `sg` does: the presences at live places read the same.
proof fn lemma_dead_re(sg: Subst, sg1: Subst, p: u32, d: bool, t: Typ)
    requires
        ps_a(sg, t),
        flags_leaf(t),
        forall|c: u32| #![trigger same_at(sg, sg1, c)] same_at(sg, sg1, c) || dead_t(sg, c, d, t),
        dead_t(sg1, p, d, t),
    ensures
        dead_t(sg, p, d, t),
    decreases t, 1nat, 0nat,
{
    match t {
        Typ::Func(xs, r) => {
            lemma_ps_func(sg, xs, *r);
            assert forall|i: int| 0 <= i < xs.len() implies dead_t(sg, p, d, #[trigger] xs[i]) by {
                assert(flags_leaf(xs[i]));
                assert forall|c: u32| #[trigger] same_at(sg, sg1, c) || dead_t(sg, c, d, xs[i]) by {
                    if !same_at(sg, sg1, c) {
                        assert(dead_t(sg, c, d, t));
                    }
                }
                assert(dead_t(sg1, p, d, xs[i]));
                lemma_dead_re(sg, sg1, p, d, xs[i]);
            }
            assert forall|c: u32| #[trigger] same_at(sg, sg1, c) || dead_t(sg, c, d, *r) by {
                if !same_at(sg, sg1, c) {
                    assert(dead_t(sg, c, d, t));
                }
            }
            lemma_dead_re(sg, sg1, p, d, *r);
        },
        Typ::Record(r) | Typ::Variant(r) => {
            assert forall|c: u32| #[trigger] same_at(sg, sg1, c) || dead_rw(sg, c, d, r) by {
                if !same_at(sg, sg1, c) {
                    assert(dead_t(sg, c, d, t));
                }
            }
            lemma_dead_re_rw(sg, sg1, p, d, r);
        },
        _ => {},
    }
}

proof fn lemma_dead_re_rw(sg: Subst, sg1: Subst, p: u32, d: bool, r: Rw)
    requires
        psr_a(sg, r),
        flags_leaf_rw(r),
        forall|c: u32| #![trigger same_at(sg, sg1, c)] same_at(sg, sg1, c) || dead_rw(sg, c, d, r),
        dead_rw(sg1, p, d, r),
    ensures
        dead_rw(sg, p, d, r),
    decreases r, 1nat, 0nat,
{
    match r {
        Rw::Ext(_, t, m, rest) => {
            assert forall|c: u32| #[trigger]
                same_at(sg, sg1, c) || (dead_t(sg, c, d, *t) && dead_rw(sg, c, d, *rest)) by {
                if !same_at(sg, sg1, c) {
                    assert(dead_rw(sg, c, d, r));
                }
            }
            lemma_dead_re(sg, sg1, p, d, *t);
            lemma_dead_leaf(sg, sg1, p, d, *m);
            lemma_dead_re_rw(sg, sg1, p, d, *rest);
        },
        Rw::Maybe(_, q, t, m, rest) => {
            let dq = d || apply(sg, *q) == Typ::Bool;
            assert forall|c: u32| #[trigger]
                same_at(sg, sg1, c) || (dead_t(sg, c, d, *q) && dead_t(sg, c, dq, *t) && dead_rw(
                    sg,
                    c,
                    d,
                    *rest,
                )) by {
                if !same_at(sg, sg1, c) {
                    assert(dead_rw(sg, c, d, r));
                }
            }
            assert(leaf_t(*q));
            if !d {
                lemma_leaf_same(sg, sg1, *q);
            }
            assert(dq == (d || apply(sg1, *q) == Typ::Bool));
            lemma_dead_leaf(sg, sg1, p, d, *q);
            lemma_dead_re(sg, sg1, p, dq, *t);
            lemma_dead_leaf(sg, sg1, p, d, *m);
            lemma_dead_re_rw(sg, sg1, p, d, *rest);
        },
        _ => {},
    }
}

/// A re-choice made against a re-choice `sg1` of `sg` is a re-choice of `sg`, and keeps the inputs.
pub proof fn lemma_re_keeps_seq(sg: Subst, sg1: Subst, sg2: Subst, a: Typ, b: Typ)
    requires
        re_at(sg, sg1, a, b),
        re_at(sg1, sg2, a, b),
        ps_a(sg, a),
        ps_a(sg, b),
        flags_leaf(a),
        flags_leaf(b),
    ensures
        re_at(sg, sg2, a, b),
        re_keeps(sg, sg2, a),
        re_keeps(sg, sg2, b),
{
    assert forall|c: u32| #[trigger] same_at(sg, sg1, c) || dead_t(sg, c, false, a) by {
        assert(same_at(sg, sg1, c) || dead_only(sg, c, a));
    }
    assert forall|c: u32| #[trigger] same_at(sg, sg1, c) || dead_t(sg, c, false, b) by {
        assert(same_at(sg, sg1, c) || dead_only(sg, c, b));
    }
    assert forall|p: u32| #![trigger same_at(sg, sg2, p)]
        same_at(sg, sg2, p) || ((occ_t(p, a) || occ_t(p, b)) && dead_only(sg, p, a)
            && dead_only(sg, p, b)) by {
        if same_at(sg, sg1, p) && !same_at(sg1, sg2, p) {
            lemma_dead_re(sg, sg1, p, false, a);
            lemma_dead_re(sg, sg1, p, false, b);
        }
    }
    lemma_dead_frame(sg, sg2, a);
    lemma_dead_frame(sg, sg2, b);
}

/// The type has no recursive type and no entry of uncertain presence in it.
pub open spec fn rec_free(t: Typ) -> bool
    decreases t,
{
    match t {
        Typ::Func(us, r) => (forall|i: int| 0 <= i < us.len() ==> rec_free(#[trigger] us[i]))
            && rec_free(*r),
        Typ::Record(r) | Typ::Variant(r) => rec_free_rw(r),
        Typ::Rec(..) => false,
        _ => true,
    }
}

pub open spec fn rec_free_rw(r: Rw) -> bool
    decreases r,
{
    match r {
        Rw::Ext(_, t, m, rest) => rec_free(*t) && rec_free(*m) && rec_free_rw(*rest),
        Rw::Maybe(..) => false,
        _ => true,
    }
}

/// `eqv` of two finished types, to `n` levels: the same shape, with rows equal up to `req`
/// (`req_to`). Any other pair is equal when it is the same type.
pub open spec fn teq_to(u: Typ, v: Typ, n: nat) -> bool
    decreases n, 1nat,
{
    if n == 0 {
        true
    } else {
        match (u, v) {
            (Typ::Func(xs, r), Typ::Func(ys, q)) => {
                teq_args_to(xs, ys, (n - 1) as nat) && teq_to(*r, *q, (n - 1) as nat)
            },
            (Typ::Record(ra), Typ::Record(rb)) => req_to(ra, rb, (n - 1) as nat),
            (Typ::Variant(ra), Typ::Variant(rb)) => req_to(ra, rb, (n - 1) as nat),
            _ => u == v,
        }
    }
}

/// The two argument lists have one length and are `teq_to` pairwise.
pub open spec fn teq_args_to(xs: Seq<Typ>, ys: Seq<Typ>, n: nat) -> bool
    decreases n, 2nat, xs.len(),
{
    if xs.len() != ys.len() {
        false
    } else if xs.len() == 0 {
        true
    } else {
        teq_to(xs[0], ys[0], n) && teq_args_to(xs.drop_first(), ys.drop_first(), n)
    }
}

/// `eqv_rw` of two finished rows.
pub open spec fn req_to(ra: Rw, rb: Rw, n: nat) -> bool
    decreases n, 2nat,
{
    if n == 0 {
        true
    } else {
        match (ra, rb) {
            (Rw::Ext(l1, t, m1, r1), Rw::Ext(l2, u, m2, r2)) => {
                if l1 == l2 {
                    teq_to(*t, *u, (n - 1) as nat) && teq_to(*m1, *m2, (n - 1) as nat) && req_to(
                        *r1,
                        *r2,
                        (n - 1) as nat,
                    )
                } else {
                    req_swap_to(l1, *t, *m1, *r1, rb, (n - 1) as nat) || req_swap_to(
                        l2,
                        *u,
                        *m2,
                        *r2,
                        ra,
                        (n - 1) as nat,
                    )
                }
            },
            _ => ra == rb,
        }
    }
}

/// `eqv_swap` of a finished row.
pub open spec fn req_swap_to(l: Seq<char>, t: Typ, m: Typ, r: Rw, other: Rw, n: nat) -> bool
    decreases n, 3nat,
{
    match rfind_t(other, l) {
        Some((ft, fm, fr)) => teq_to(t, ft, n) && teq_to(m, fm, n) && req_to(r, fr, n),
        None => false,
    }
}

/// Two finished types are equal to every depth, up to `req` in their rows.
pub open spec fn teq_req(u: Typ, v: Typ) -> bool {
    forall|n: nat| #[trigger] teq_to(u, v, n)
}

proof fn lemma_teq_args_all(xs: Seq<Typ>, ys: Seq<Typ>, n: nat)
    requires
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] teq_to(xs[i], ys[i], n),
    ensures
        teq_args_to(xs, ys, n),
    decreases xs.len(),
{
    reveal_with_fuel(teq_args_to, 2);
    if xs.len() > 0 {
        assert forall|i: int|
            0 <= i < xs.drop_first().len() implies #[trigger] teq_to(
            xs.drop_first()[i],
            ys.drop_first()[i],
            n,
        ) by {
            assert(xs.drop_first()[i] == xs[i + 1]);
            assert(ys.drop_first()[i] == ys[i + 1]);
            assert(teq_to(xs[i + 1], ys[i + 1], n));
        }
        assert(teq_to(xs[0], ys[0], n));
        lemma_teq_args_all(xs.drop_first(), ys.drop_first(), n);
    }
}

/// Rows related up to reordering to `n - 1` levels (`rperm`) satisfy `req_to` to `n` levels.
proof fn lemma_rperm_req_to(n: nat, ra: Rw, rb: Rw, k: nat)
    requires
        rec_free_rw(ra),
        rec_free_rw(rb),
        n > 0,
        rperm(kt_eq((n - 1) as nat), ra, rb),
        k <= n,
    ensures
        req_to(ra, rb, k),
    decreases n, 0nat, ra,
{
    reveal_with_fuel(req_to, 2);
    if k > 0 {
        let m = (n - 1) as nat;
        match ra {
            Rw::Ext(l, t, m1, r1) => {
                lemma_rperm_find(kt_eq(m), l, *t, *m1, *r1, rb);
                lemma_rfind_cols(rb, l);
                if let Some((ft, fm, fr)) = rfind_t(rb, l) {
                    lemma_rec_free_find(rb, l);
                    lemma_kt_teq_to(m, *t, ft, (k - 1) as nat);
                    lemma_kt_teq_to(m, *m1, fm, (k - 1) as nat);
                    lemma_rperm_req_to(n, *r1, fr, (k - 1) as nat);
                    if let Rw::Ext(l2, u, m2, r2) = rb {
                        if l2 != l {
                            assert(req_swap_to(l, *t, *m1, *r1, rb, (k - 1) as nat));
                        }
                    }
                }
            },
            _ => {
                lemma_rperm_end(kt_eq(m), ra, rb);
                if let Rw::Ext(l, ..) = rb {
                    assert(rcols(rb, l).len() > 0);
                }
            },
        }
    }
}

proof fn lemma_rec_free_find(r: Rw, l: Seq<char>)
    requires
        rec_free_rw(r),
        rfind_t(r, l) is Some,
    ensures
        rec_free(rfind_t(r, l)->Some_0.0),
        rec_free(rfind_t(r, l)->Some_0.1),
        rec_free_rw(rfind_t(r, l)->Some_0.2),
    decreases r,
{
    if let Rw::Ext(l2, _, _, rest) = r {
        if l2 != l {
            lemma_rec_free_find(*rest, l);
        }
    }
}

/// Types related to `n` levels up to reordering satisfy `teq_to` to every depth up to `n`.
proof fn lemma_kt_teq_to(n: nat, u: Typ, v: Typ, k: nat)
    requires
        rec_free(u),
        rec_free(v),
        kt(n, u, v),
        k <= n,
    ensures
        teq_to(u, v, k),
    decreases n, 1nat,
{
    reveal_with_fuel(kt, 2);
    reveal_with_fuel(teq_to, 2);
    if k > 0 {
        let m = (n - 1) as nat;
        match (u, v) {
            (Typ::Func(xs, r), Typ::Func(ys, q)) => {
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] teq_to(
                    xs[i],
                    ys[i],
                    (k - 1) as nat,
                ) by {
                    lemma_kt_args_at(m, xs, ys, i);
                    lemma_kt_teq_to(m, xs[i], ys[i], (k - 1) as nat);
                }
                lemma_teq_args_all(xs, ys, (k - 1) as nat);
                lemma_kt_teq_to(m, *r, *q, (k - 1) as nat);
            },
            (Typ::Record(ra), Typ::Record(rb)) => lemma_rperm_req_to(n, ra, rb, (k - 1) as nat),
            (Typ::Variant(ra), Typ::Variant(rb)) => lemma_rperm_req_to(n, ra, rb, (k - 1) as nat),
            _ => {},
        }
    }
}

/// Types related to every depth up to reordering are `teq_req`.
pub proof fn lemma_kall_teq_req(u: Typ, v: Typ)
    requires
        rec_free(u),
        rec_free(v),
        kall(u, v),
    ensures
        teq_req(u, v),
{
    assert forall|n: nat| #[trigger] teq_to(u, v, n) by {
        lemma_kt_teq_to(n, u, v, n);
    }
}

proof fn lemma_teq_args_at(xs: Seq<Typ>, ys: Seq<Typ>, n: nat, i: int)
    requires
        teq_args_to(xs, ys, n),
        0 <= i < xs.len(),
    ensures
        teq_to(xs[i], ys[i], n),
    decreases xs.len(),
{
    if i > 0 {
        lemma_teq_args_at(xs.drop_first(), ys.drop_first(), n, i - 1);
    }
}

/// `teq_to` to one more level gives `teq_to` to one less.
proof fn lemma_teq_to_mono(n: nat, u: Typ, v: Typ)
    requires
        teq_to(u, v, n + 1),
    ensures
        teq_to(u, v, n),
    decreases n, 1nat,
{
    reveal_with_fuel(teq_to, 2);
    if n > 0 {
        let k = (n - 1) as nat;
        match (u, v) {
            (Typ::Func(xs, r), Typ::Func(ys, q)) => {
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] teq_to(
                    xs[i],
                    ys[i],
                    k,
                ) by {
                    lemma_teq_args_at(xs, ys, n, i);
                    lemma_teq_to_mono(k, xs[i], ys[i]);
                }
                lemma_teq_args_all(xs, ys, k);
                lemma_teq_to_mono(k, *r, *q);
            },
            (Typ::Record(ra), Typ::Record(rb)) => lemma_req_to_mono(k, ra, rb),
            (Typ::Variant(ra), Typ::Variant(rb)) => lemma_req_to_mono(k, ra, rb),
            _ => {},
        }
    }
}

proof fn lemma_req_to_mono(n: nat, ra: Rw, rb: Rw)
    requires
        req_to(ra, rb, n + 1),
    ensures
        req_to(ra, rb, n),
    decreases n, 2nat,
{
    reveal_with_fuel(req_to, 2);
    if n > 0 {
        if let (Rw::Ext(l1, t, m1, r1), Rw::Ext(l2, u, m2, r2)) = (ra, rb) {
            let k = (n - 1) as nat;
            if l1 == l2 {
                lemma_teq_to_mono(k, *t, *u);
                lemma_teq_to_mono(k, *m1, *m2);
                lemma_req_to_mono(k, *r1, *r2);
            } else {
                if req_swap_to(l1, *t, *m1, *r1, rb, n) {
                    lemma_req_swap_to_mono(k, l1, *t, *m1, *r1, rb);
                }
                if req_swap_to(l2, *u, *m2, *r2, ra, n) {
                    lemma_req_swap_to_mono(k, l2, *u, *m2, *r2, ra);
                }
            }
        }
    }
}

proof fn lemma_req_swap_to_mono(n: nat, l: Seq<char>, t: Typ, m: Typ, r: Rw, other: Rw)
    requires
        req_swap_to(l, t, m, r, other, n + 1),
    ensures
        req_swap_to(l, t, m, r, other, n),
    decreases n, 3nat,
{
    if let Some((ft, fm, fr)) = rfind_t(other, l) {
        lemma_teq_to_mono(n, t, ft);
        lemma_teq_to_mono(n, m, fm);
        lemma_req_to_mono(n, r, fr);
    }
}

proof fn lemma_req_swap_to_down(
    l: Seq<char>,
    t: Typ,
    m: Typ,
    r: Rw,
    other: Rw,
    n: nat,
    k: nat,
)
    requires
        k <= n,
        req_swap_to(l, t, m, r, other, n),
    ensures
        req_swap_to(l, t, m, r, other, k),
    decreases n - k,
{
    if k < n {
        lemma_req_swap_to_mono((n - 1) as nat, l, t, m, r, other);
        lemma_req_swap_to_down(l, t, m, r, other, (n - 1) as nat, k);
    }
}

pub open spec fn rlen(r: Rw) -> nat
    decreases r,
{
    match r {
        Rw::Ext(_, _, _, rest) => 1 + rlen(*rest),
        Rw::Maybe(_, _, _, _, rest) => 1 + rlen(*rest),
        _ => 0,
    }
}

proof fn lemma_rfind_len(r: Rw, l: Seq<char>)
    ensures
        match rfind_t(r, l) {
            Some((_, _, fr)) => (r is Ext || r is Maybe) && rlen(fr) + 1 == rlen(r),
            None => true,
        },
    decreases r,
{
    match r {
        Rw::Ext(l2, _, _, rest) => if l2 != l {
            lemma_rfind_len(*rest, l);
        },
        Rw::Maybe(l2, _, _, _, rest) => if l2 != l {
            lemma_rfind_len(*rest, l);
        },
        _ => {},
    }
}

/// Rows equal to every depth under `req_to` are related at every level by `kt` up to reordering,
/// given that their fields are.
proof fn lemma_req_inv(m: nat, ra: Rw, rb: Rw)
    requires
        forall|n: nat| #[trigger] req_to(ra, rb, n),
    ensures
        rperm(kt_eq(m), ra, rb),
    decreases m + 1, 1nat, rlen(ra) + rlen(rb),
{
    reveal_with_fuel(req_to, 2);
    let eq = kt_eq(m);
    assert forall|a: Typ| #[trigger] eq(a, a) by {
        lemma_kt_refl(m, a);
    }
    assert forall|a: Typ, b: Typ| eq(a, b) implies #[trigger] eq(b, a) by {
        lemma_kt_sym(m, a, b);
    }
    assert(req_to(ra, rb, 1));
    match ra {
        Rw::Ext(l, t, m1, r1) => {
            if let Rw::Ext(l2, u, m2, r2) = rb {
                if l == l2 {
                    assert forall|n: nat| #[trigger] teq_to(*t, *u, n) by {
                        assert(req_to(ra, rb, n + 1));
                    }
                    assert forall|n: nat| #[trigger] teq_to(*m1, *m2, n) by {
                        assert(req_to(ra, rb, n + 1));
                    }
                    assert forall|n: nat| #[trigger] req_to(*r1, *r2, n) by {
                        assert(req_to(ra, rb, n + 1));
                    }
                    lemma_teq_req_kt(m, *t, *u);
                    lemma_teq_req_kt(m, *m1, *m2);
                    lemma_req_inv(m, *r1, *r2);
                    assert(rfind_t(rb, l) == Some((*u, *m2, *r2)));
                    lemma_rperm_find(eq, l, *t, *m1, *r1, rb);
                } else if forall|n: nat| #[trigger] req_swap_to(l, *t, *m1, *r1, rb, n) {
                    assert(req_swap_to(l, *t, *m1, *r1, rb, 0));
                    if let Some((ft, fm, fr)) = rfind_t(rb, l) {
                        assert forall|n: nat| #[trigger] teq_to(*t, ft, n) by {
                            assert(req_swap_to(l, *t, *m1, *r1, rb, n));
                        }
                        assert forall|n: nat| #[trigger] teq_to(*m1, fm, n) by {
                            assert(req_swap_to(l, *t, *m1, *r1, rb, n));
                        }
                        assert forall|n: nat| #[trigger] req_to(*r1, fr, n) by {
                            assert(req_swap_to(l, *t, *m1, *r1, rb, n));
                        }
                        lemma_rfind_len(rb, l);
                        lemma_teq_req_kt(m, *t, ft);
                        lemma_teq_req_kt(m, *m1, fm);
                        lemma_req_inv(m, *r1, fr);
                        lemma_rperm_find(eq, l, *t, *m1, *r1, rb);
                    }
                } else {
                    let n0 = choose|n: nat| !req_swap_to(l, *t, *m1, *r1, rb, n);
                    assert forall|n: nat| #[trigger] req_swap_to(l2, *u, *m2, *r2, ra, n) by {
                        let big = if n > n0 {
                            n
                        } else {
                            n0
                        };
                        assert(req_to(ra, rb, big + 1));
                        if req_swap_to(l, *t, *m1, *r1, rb, big) {
                            lemma_req_swap_to_down(l, *t, *m1, *r1, rb, big, n0);
                        }
                        assert(req_swap_to(l2, *u, *m2, *r2, ra, big));
                        lemma_req_swap_to_down(l2, *u, *m2, *r2, ra, big, n);
                    }
                    assert(req_swap_to(l2, *u, *m2, *r2, ra, 0));
                    if let Some((ft, fm, fr)) = rfind_t(ra, l2) {
                        assert forall|n: nat| #[trigger] teq_to(*u, ft, n) by {
                            assert(req_swap_to(l2, *u, *m2, *r2, ra, n));
                        }
                        assert forall|n: nat| #[trigger] teq_to(*m2, fm, n) by {
                            assert(req_swap_to(l2, *u, *m2, *r2, ra, n));
                        }
                        assert forall|n: nat| #[trigger] req_to(*r2, fr, n) by {
                            assert(req_swap_to(l2, *u, *m2, *r2, ra, n));
                        }
                        lemma_rfind_len(ra, l2);
                        lemma_teq_req_kt(m, *u, ft);
                        lemma_teq_req_kt(m, *m2, fm);
                        lemma_req_inv(m, *r2, fr);
                        lemma_rperm_find(eq, l2, *u, *m2, *r2, ra);
                        lemma_rperm_sym(eq, rb, ra);
                    }
                }
            }
        },
        _ => {
            assert(ra == rb);
            lemma_rperm_refl(eq, ra);
        },
    }
}

/// Finished types that are `teq_req` are related to every depth `n` by `kt`.
proof fn lemma_teq_req_kt(n: nat, u: Typ, v: Typ)
    requires
        forall|k: nat| #[trigger] teq_to(u, v, k),
    ensures
        kt(n, u, v),
    decreases n, 2nat,
{
    reveal_with_fuel(kt, 2);
    reveal_with_fuel(teq_to, 2);
    if n > 0 {
        let m = (n - 1) as nat;
        assert(teq_to(u, v, 1));
        match (u, v) {
            (Typ::Func(xs, r), Typ::Func(ys, q)) => {
                assert(xs.len() == ys.len());
                assert forall|i: int| 0 <= i < xs.len() implies #[trigger] kt(m, xs[i], ys[i]) by {
                    assert forall|k: nat| #[trigger] teq_to(xs[i], ys[i], k) by {
                        assert(teq_to(u, v, k + 1));
                        lemma_teq_args_at(xs, ys, k, i);
                    }
                    lemma_teq_req_kt(m, xs[i], ys[i]);
                }
                lemma_kt_args_all(m, xs, ys);
                assert forall|k: nat| #[trigger] teq_to(*r, *q, k) by {
                    assert(teq_to(u, v, k + 1));
                }
                lemma_teq_req_kt(m, *r, *q);
            },
            (Typ::Record(ra), Typ::Record(rb)) => {
                assert forall|k: nat| #[trigger] req_to(ra, rb, k) by {
                    assert(teq_to(u, v, k + 1));
                }
                lemma_req_inv(m, ra, rb);
            },
            (Typ::Variant(ra), Typ::Variant(rb)) => {
                assert forall|k: nat| #[trigger] req_to(ra, rb, k) by {
                    assert(teq_to(u, v, k + 1));
                }
                lemma_req_inv(m, ra, rb);
            },
            _ => {},
        }
    }
}

/// `teq_req` is `kall`: finished types equal to every depth under `req_to` are related at every
/// level up to reordering, so `teq_req` is an equivalence relation.
pub proof fn lemma_teq_req_kall(u: Typ, v: Typ)
    requires
        teq_req(u, v),
    ensures
        kall(u, v),
{
    assert forall|n: nat| #[trigger] kt(n, u, v) by {
        lemma_teq_req_kt(n, u, v);
    }
}

pub proof fn lemma_req_trans(u: Typ, v: Typ, w: Typ)
    requires
        rec_free(u),
        rec_free(v),
        rec_free(w),
        teq_req(u, v),
        teq_req(v, w),
    ensures
        teq_req(u, w),
{
    lemma_teq_req_kall(u, v);
    lemma_teq_req_kall(v, w);
    lemma_kall_trans(u, v, w);
    lemma_kall_teq_req(u, w);
}

proof fn lemma_reads_args_agree(
    s: &Store,
    xs: Seq<Typ>,
    ys: Seq<Typ>,
    us: Seq<Typ>,
    vs: Seq<Typ>,
    n1: nat,
    n2: nat,
    nn: nat,
    g: nat,
)
    requires
        eqv_args(s, xs, ys, nn),
        reads_args(s, xs, us, n1),
        reads_args(s, ys, vs, n2),
        forall|i: int| 0 <= i < us.len() ==> rec_free(#[trigger] us[i]),
        forall|i: int| 0 <= i < vs.len() ==> rec_free(#[trigger] vs[i]),
        nn >= g + n1 + n2 + 1,
    ensures
        teq_args_to(us, vs, g),
    decreases nn, 2nat, xs.len(),
{
    reveal_with_fuel(eqv_args, 2);
    reveal_with_fuel(reads_args, 2);
    reveal_with_fuel(teq_args_to, 2);
    lemma_reads_args_at_len(s, xs, us, n1);
    lemma_reads_args_at_len(s, ys, vs, n2);
    if xs.len() > 0 {
        lemma_reads_agree_at(s, xs[0], ys[0], us[0], vs[0], n1, n2, nn, g);
        lemma_reads_args_agree(
            s,
            xs.drop_first(),
            ys.drop_first(),
            us.drop_first(),
            vs.drop_first(),
            n1,
            n2,
            nn,
            g,
        );
    }
}

proof fn lemma_reads_agree_at(
    s: &Store,
    a: Typ,
    b: Typ,
    u: Typ,
    v: Typ,
    n1: nat,
    n2: nat,
    nn: nat,
    g: nat,
)
    requires
        eqv(s, a, b, nn),
        reads(s, a, u, n1),
        reads(s, b, v, n2),
        rec_free(u),
        rec_free(v),
        nn >= g + n1 + n2 + 1,
    ensures
        teq_to(u, v, g),
    decreases nn, 1nat,
{
    reveal_with_fuel(reads, 2);
    reveal_with_fuel(eqv, 2);
    reveal_with_fuel(teq_to, 2);
    if g > 0 {
        if let (Some(x), Some(y)) = (res(s, a), res(s, b)) {
            if !(x is Func || x is Record || x is Variant) {
                assert(u == x);
            }
            if !(y is Func || y is Record || y is Variant) {
                assert(v == y);
            }
            if !(x is Var) && !(y is Var) && (x is Rec || y is Rec) {
                assert(!rec_free(u) || !rec_free(v));
            }
            if !(x is Func || x is Record || x is Variant) && !(y is Func || y is Record
                || y is Variant) {
                assert(x == y);
                assert(teq_to(u, v, g));
            }
            if x is Func && y is Func {
                assert(u is Func && v is Func);
            }
            if x is Record && y is Record {
                assert(u is Record && v is Record);
            }
            if x is Variant && y is Variant {
                assert(u is Variant && v is Variant);
            }
        }
        if let (Some(Typ::Func(xs, r)), Some(Typ::Func(ys, q))) = (res(s, a), res(s, b)) {
            if let (Typ::Func(us, ur), Typ::Func(vs, vr)) = (u, v) {
                lemma_reads_args_agree(
                    s,
                    xs,
                    ys,
                    us,
                    vs,
                    (n1 - 1) as nat,
                    (n2 - 1) as nat,
                    (nn - 1) as nat,
                    (g - 1) as nat,
                );
                lemma_reads_agree_at(
                    s,
                    *r,
                    *q,
                    *ur,
                    *vr,
                    (n1 - 1) as nat,
                    (n2 - 1) as nat,
                    (nn - 1) as nat,
                    (g - 1) as nat,
                );
                assert(teq_to(u, v, g));
            }
        }
        if let (Some(Typ::Record(ra)), Some(Typ::Record(rb))) = (res(s, a), res(s, b)) {
            if let (Typ::Record(ua), Typ::Record(ub)) = (u, v) {
                lemma_reads_rw_agree(
                    s,
                    ra,
                    rb,
                    ua,
                    ub,
                    (n1 - 1) as nat,
                    (n2 - 1) as nat,
                    (nn - 1) as nat,
                    (g - 1) as nat,
                );
                assert(teq_to(u, v, g));
            }
        }
        if let (Some(Typ::Variant(ra)), Some(Typ::Variant(rb))) = (res(s, a), res(s, b)) {
            if let (Typ::Variant(ua), Typ::Variant(ub)) = (u, v) {
                lemma_reads_rw_agree(
                    s,
                    ra,
                    rb,
                    ua,
                    ub,
                    (n1 - 1) as nat,
                    (n2 - 1) as nat,
                    (nn - 1) as nat,
                    (g - 1) as nat,
                );
                assert(teq_to(u, v, g));
            }
        }
    }
}

/// A row that reads as a row with no entry of uncertain presence has none ahead of the entry
/// `rfind_m` finds, so `rfind_k` finds the same.
proof fn lemma_rfind_m_k(s: &Store, rb: Rw, ub: Rw, l: Seq<char>, k: nat, m: nat)
    requires
        reads_rw(s, rb, ub, m),
        rec_free_rw(ub),
        rfind_m(s, rb, l, k) is Some,
    ensures
        rfind_k(s, rb, l, k) == rfind_m(s, rb, l, k),
    decreases k,
{
    reveal_with_fuel(reads_rw, 2);
    if let Some(Rw::Ext(l2, t, f, rest)) = rres(s, rb) {
        if l2 != l {
            if let Rw::Ext(_, _, _, ur) = ub {
                lemma_rfind_m_k(s, *rest, *ur, l, (k - 1) as nat, (m - 1) as nat);
            }
        }
    }
}

/// The entry that `rfind_k` finds in a row is the entry `rfind_t` finds in what the row reads
/// as, and the row without it reads as the reading without it.
proof fn lemma_reads_rw_find(s: &Store, rb: Rw, ub: Rw, l: Seq<char>, k: nat, m: nat)
    requires
        reads_rw(s, rb, ub, m),
        rfind_k(s, rb, l, k) is Some,
        rec_free_rw(ub),
    ensures
        rfind_t(ub, l) is Some,
        rec_free(rfind_t(ub, l)->Some_0.0),
        rec_free(rfind_t(ub, l)->Some_0.1),
        rec_free_rw(rfind_t(ub, l)->Some_0.2),
        m > 0,
        reads(s, rfind_k(s, rb, l, k)->Some_0.0, rfind_t(ub, l)->Some_0.0, (m - 1) as nat),
        reads(s, rfind_k(s, rb, l, k)->Some_0.1, rfind_t(ub, l)->Some_0.1, (m - 1) as nat),
        reads_rw(s, rfind_k(s, rb, l, k)->Some_0.2, rfind_t(ub, l)->Some_0.2, m),
    decreases k,
{
    reveal_with_fuel(reads_rw, 2);
    if let Some(Rw::Ext(l2, t, mm, rest)) = rres(s, rb) {
        if let Rw::Ext(l3, tu, fu, ru) = ub {
            if l2 == l {
                lemma_reads_rw_mono(s, *rest, *ru, (m - 1) as nat, m);
            } else {
                lemma_reads_rw_find(s, *rest, *ru, l, (k - 1) as nat, (m - 1) as nat);
                let f = rfind_k(s, *rest, l, (k - 1) as nat)->Some_0;
                let g = rfind_t(*ru, l)->Some_0;
                lemma_reads_mono(s, f.0, g.0, (m - 2) as nat, (m - 1) as nat);
                lemma_reads_mono(s, f.1, g.1, (m - 2) as nat, (m - 1) as nat);
                let fe = Rw::Ext(l2, t, mm, Box::new(f.2));
                lemma_rres_of_stuck(s, fe);
                assert(reads_rw(s, fe, Rw::Ext(l3, tu, fu, Box::new(g.2)), m));
            }
        }
    }
}

proof fn lemma_reads_rw_agree(
    s: &Store,
    ra: Rw,
    rb: Rw,
    ua: Rw,
    ub: Rw,
    m1: nat,
    m2: nat,
    nn: nat,
    g: nat,
)
    requires
        eqv_rw(s, ra, rb, nn),
        reads_rw(s, ra, ua, m1),
        reads_rw(s, rb, ub, m2),
        rec_free_rw(ua),
        rec_free_rw(ub),
        nn >= g + m1 + m2 + 1,
    ensures
        req_to(ua, ub, g),
    decreases nn, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    reveal_with_fuel(eqv_rw, 2);
    reveal_with_fuel(req_to, 2);
    if g > 0 {
        if let (Some(Rw::Ext(l1, t, f1, r1)), Some(Rw::Ext(l2, u, f2, r2))) = (
            rres(s, ra),
            rres(s, rb),
        ) {
            if let (Rw::Ext(k1, tu, fu, ru), Rw::Ext(k2, tv, fv, rv)) = (ua, ub) {
                assert(m1 > 0 && m2 > 0);
                let (n1, n2, n3, g1) = (
                    (m1 - 1) as nat,
                    (m2 - 1) as nat,
                    (nn - 1) as nat,
                    (g - 1) as nat,
                );
                if l1 == l2 {
                    lemma_reads_agree_at(s, *t, *u, *tu, *tv, n1, n2, n3, g1);
                    lemma_reads_agree_at(s, *f1, *f2, *fu, *fv, n1, n2, n3, g1);
                    lemma_reads_rw_agree(s, *r1, *r2, *ru, *rv, n1, n2, n3, g1);
                } else if eqv_swap(s, l1, *t, *f1, *r1, rb, n3) {
                    let k = choose|k: nat|
                        #![trigger rfind_m(s, rb, l1, k)]
                        rfind_m(s, rb, l1, k) is Some && eqv(
                            s,
                            *t,
                            rfind_m(s, rb, l1, k)->Some_0.0,
                            n3,
                        ) && eqv(s, *f1, rfind_m(s, rb, l1, k)->Some_0.1, n3) && eqv_rw(
                            s,
                            *r1,
                            rfind_m(s, rb, l1, k)->Some_0.2,
                            n3,
                        );
                    lemma_rfind_m_k(s, rb, ub, l1, k, m2);
                    lemma_reads_rw_find(s, rb, ub, l1, k, m2);
                    assert(rec_free_rw(ub));
                    let f = rfind_k(s, rb, l1, k)->Some_0;
                    let w = rfind_t(ub, l1)->Some_0;
                    lemma_reads_agree_at(s, *t, f.0, *tu, w.0, n1, n2, n3, g1);
                    lemma_reads_agree_at(s, *f1, f.1, *fu, w.1, n1, n2, n3, g1);
                    lemma_reads_rw_agree(s, *r1, f.2, *ru, w.2, n1, m2, n3, g1);
                } else {
                    let k = choose|k: nat|
                        #![trigger rfind_m(s, ra, l2, k)]
                        rfind_m(s, ra, l2, k) is Some && eqv(
                            s,
                            *u,
                            rfind_m(s, ra, l2, k)->Some_0.0,
                            n3,
                        ) && eqv(s, *f2, rfind_m(s, ra, l2, k)->Some_0.1, n3) && eqv_rw(
                            s,
                            *r2,
                            rfind_m(s, ra, l2, k)->Some_0.2,
                            n3,
                        );
                    lemma_rfind_m_k(s, ra, ua, l2, k, m1);
                    lemma_reads_rw_find(s, ra, ua, l2, k, m1);
                    let f = rfind_k(s, ra, l2, k)->Some_0;
                    let w = rfind_t(ua, l2)->Some_0;
                    lemma_reads_agree_at(s, *u, f.0, *tv, w.0, n2, n1, n3, g1);
                    lemma_reads_agree_at(s, *f2, f.1, *fv, w.1, n2, n1, n3, g1);
                    lemma_reads_rw_agree(s, *r2, f.2, *rv, w.2, n2, m1, n3, g1);
                }
            }
        }
    }
}

/// Types the unifier made equal, and that read as finite types, read as finite types that are
/// equal up to `req` in their rows.
pub proof fn lemma_reads_agree(s: &Store, a: Typ, b: Typ, u: Typ, v: Typ, n: nat)
    requires
        sound(s, a, b),
        reads(s, a, u, n),
        reads(s, b, v, n),
        rec_free(u),
        rec_free(v),
    ensures
        teq_req(u, v),
{
    assert forall|g: nat| #[trigger] teq_to(u, v, g) by {
        let nn = g + n + n + 1;
        assert(eqv(s, a, b, nn));
        lemma_reads_agree_at(s, a, b, u, v, n, n, nn, g);
    }
}

/// A substitution that extends the store stands for each type as it stands for what the store
/// reads the type as, up to `req`: it factors through the store.
pub proof fn lemma_factors(sg: Subst, s: &Store, t: Typ, u: Typ, n: nat)
    requires
        respects(sg, s),
        reads(s, t, u, n),
        rec_free(u),
    ensures
        kall(apply(sg, t), apply(sg, u)),
    decreases n, 1nat,
{
    reveal_with_fuel(reads, 2);
    let r = res(s, t)->Some_0;
    lemma_apply_res(sg, s, t, r);
    lemma_kall_refl(apply(sg, r));
    if let (Typ::Func(xs, rr), Typ::Func(us, ur)) = (r, u) {
        lemma_reads_args_at_len(s, xs, us, (n - 1) as nat);
        lemma_factors(sg, s, *rr, *ur, (n - 1) as nat);
        if let (Typ::Func(axs, ar), Typ::Func(aus, aur)) = (apply(sg, r), apply(sg, u)) {
            assert forall|i: int| 0 <= i < axs.len() implies #[trigger] kall(axs[i], aus[i]) by {
                lemma_reads_args_at(s, xs, us, (n - 1) as nat, i);
                lemma_factors(sg, s, xs[i], us[i], (n - 1) as nat);
            }
            lemma_kall_func(axs, *ar, aus, *aur);
        }
    }
    if let (Typ::Record(ra), Typ::Record(ua)) = (r, u) {
        lemma_factors_rw(sg, s, ra, ua, (n - 1) as nat);
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, ua));
    }
    if let (Typ::Variant(ra), Typ::Variant(ua)) = (r, u) {
        lemma_factors_rw(sg, s, ra, ua, (n - 1) as nat);
        lemma_kall_rows(apply_rw(sg, ra), apply_rw(sg, ua));
    }
    lemma_kall_trans(apply(sg, t), apply(sg, r), apply(sg, u));
}

proof fn lemma_factors_rw(sg: Subst, s: &Store, ra: Rw, ua: Rw, n: nat)
    requires
        respects(sg, s),
        reads_rw(s, ra, ua, n),
        rec_free_rw(ua),
    ensures
        kr_all(apply_rw(sg, ra), apply_rw(sg, ua)),
    decreases n, 2nat,
{
    reveal_with_fuel(reads_rw, 2);
    let h = rres(s, ra)->Some_0;
    lemma_apply_rres(sg, s, ra, h);
    lemma_kr_all_refl(apply_rw(sg, h));
    if let (Rw::Ext(l1, t, f1, r1), Rw::Ext(l2, u, f2, r2)) = (h, ua) {
        lemma_factors(sg, s, *t, *u, (n - 1) as nat);
        lemma_factors(sg, s, *f1, *f2, (n - 1) as nat);
        lemma_factors_rw(sg, s, *r1, *r2, (n - 1) as nat);
        lemma_kr_all_cons(
            l1,
            apply(sg, *t),
            apply(sg, *f1),
            apply_rw(sg, *r1),
            apply(sg, *u),
            apply(sg, *f2),
            apply_rw(sg, *r2),
        );
    }
    lemma_kr_all_trans(apply_rw(sg, ra), apply_rw(sg, h), apply_rw(sg, ua));
}

proof fn lemma_reads_args_at_len(s: &Store, xs: Seq<Typ>, us: Seq<Typ>, n: nat)
    requires
        reads_args(s, xs, us, n),
    ensures
        xs.len() == us.len(),
    decreases xs.len(),
{
    reveal_with_fuel(reads_args, 2);
    if xs.len() > 0 {
        lemma_reads_args_at_len(s, xs.drop_first(), us.drop_first(), n);
    }
}

/// When every type reads as a finite type, two types the unifier made equal read as the same
/// finite type.
pub proof fn lemma_finite_unifier(s: &Store, a: Typ, b: Typ)
    requires
        fin(s),
        sound(s, a, b),
    ensures
        exists|n: nat, u: Typ, v: Typ|
            reads(s, a, u, n) && reads(s, b, v, n) && (rec_free(u) && rec_free(v) ==> teq_req(u, v)),
{
    assert(has_reading(s, a));
    assert(has_reading(s, b));
    let (n1, u) = choose|n: nat, u: Typ| reads(s, a, u, n);
    let (n2, v) = choose|n: nat, v: Typ| reads(s, b, v, n);
    let n = if n1 > n2 {
        n1
    } else {
        n2
    };
    lemma_reads_mono(s, a, u, n1, n);
    lemma_reads_mono(s, b, v, n2, n);
    if rec_free(u) && rec_free(v) {
        lemma_reads_agree(s, a, b, u, v, n);
    }
}

} // verus!
