//! Entries of uncertain presence: unifying presences and flags, and the spec of which presence
//! variables a type holds.

use super::*;
use vstd::prelude::*;

verus! {

/// Whether the head is a constant: `Int`, `Float`, `Str`, `Bool` or `Unit`.
pub open spec fn constant(t: Ty) -> bool {
    matches!(t, Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_))
}

pub(super) fn is_leaf(t: &Ty) -> (r: bool)
    ensures
        r == (t is Var || constant(*t)),
{
    matches!(t, Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_))
}

/// Makes two presences agree as `Unifier::unify_presence` does when neither reads as absent: a
/// variable takes the other presence (the first side's variable when both are variables). A
/// presence that is not a variable or `Unit`, or a variable that has kinds, leaves the store as
/// it was and gives `false`: the entry goes to the rest of the unifier. Like the old code this
/// takes no budget and no fresh id, and raises no failure.
pub(super) fn unify_pres<O: Outside>(s: &mut Store, out: &mut O, a: &Ty, b: &Ty) -> (ok: bool)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
    ensures
        final(out).assumed() == old(out).assumed(),
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        !ok ==> *final(s) == *old(s),
        ok ==> good(&*old(s), &*final(s)),
        ok ==> res(&*final(s), typ_of(*a)) is Some && res(&*final(s), typ_of(*a)) == res(
            &*final(s),
            typ_of(*b),
        ),
        fin(&*old(s)) && ok ==> fin(&*final(s)),
        ok ==> pres_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        frag_store(&*old(s)) && ok ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
        lemma_pres_out_refl(&s0, typ_of(*a), typ_of(*b));
    }
    let ha = head(s, a);
    let hb = head(s, b);
    if matches!(ha, Head::Lost) || matches!(hb, Head::Lost) {
        return false;
    }
    let a_ref: &Ty = match &ha {
        Head::Shared(rc) => rc,
        _ => a,
    };
    let b_ref: &Ty = match &hb {
        Head::Shared(rc) => rc,
        _ => b,
    };
    let ghost (ta, tb) = (typ_of(*a), typ_of(*b));
    proof {
        assert(res(&s0, ta) == Some(typ_of(*a_ref)));
        assert(res(&s0, tb) == Some(typ_of(*b_ref)));
    }
    match (a_ref, b_ref) {
        (Ty::Var(x), Ty::Var(y)) if *x == *y => {
            return true;
        },
        (Ty::Unit, Ty::Unit) => {
            return true;
        },
        _ => {},
    }
    let (x, other): (TypeVar, &Ty) = match (a_ref, b_ref) {
        (Ty::Var(x), Ty::Var(_)) | (Ty::Var(x), Ty::Unit) => (*x, b_ref),
        (Ty::Unit, Ty::Var(y)) => (*y, a_ref),
        _ => {
            return false;
        },
    };
    let ghost var_first = a_ref is Var;
    proof {
        let tx = if var_first { ta } else { tb };
        let tt = if var_first { tb } else { ta };
        assert(res(&s0, tx) == Some(Typ::Var(x)));
        assert(res(&s0, tt) == Some(typ_of(*other)));
        lemma_res_stuck(&s0, tx, Typ::Var(x));
        assert(other is Unit || other is Var);
    }
    if !s.is_unkinded(&x) {
        return false;
    }
    let ghost tx = if var_first { ta } else { tb };
    let ghost tt = if var_first { tb } else { ta };
    proof {
        match *other {
            Ty::Var(y) => {
                assert(y != x);
                assert(bound(&s0, y) is None) by {
                    lemma_res_stuck(&s0, tt, typ_of(*other));
                }
                lemma_occ_free_var(&s0, Tgt::Ty(x), y);
            },
            _ => {
                lemma_occ_free_const(&s0, Tgt::Ty(x), typ_of(*other));
            },
        }
    }
    let bound_ty = Rc::new(copy_ty(other));
    out.binding(s, x, &bound_ty);
    s.bind_ty(x, bound_ty);
    proof {
        if frag_store(&s0) {
            lemma_frag_bind(&s0, s, x, typ_of(*other));
        }
    }
    proof {
        s.lemma_row_at_follows_row_subst(&s0);
        assert forall|v: u32| #![trigger rbound(s, v)] rbound(&s0, v) is Some implies rbound(
            s,
            v,
        ) == rbound(&s0, v) by {}
        assert forall|v: u32| #![trigger bound(s, v)]
            bound(&s0, v) is None && bound(s, v) is Some implies s0.sort_at(
            v,
            u32::MAX,
        ) == Sort::Any by {
            if v != x {
                assert(bound(s, v) == bound(&s0, v));
            }
        }
        assert forall|v: u32| #[trigger] rbound(s, v) == rbound(&s0, v) by {}
        assert(rebinds(&s0, s, x));
        lemma_rebinds_grows(&s0, s, x);
        lemma_lacks_same_grow(&s0, s);
        s0.lemma_lacks_at_follows_lacks(s);
        lemma_good_of_plain(&s0, s);
        if fin(&s0) {
            lemma_fin_bind(&s0, s, Tgt::Ty(x), typ_of(*other), Rw::Empty);
        }
        lemma_res_ext(&s0, s, tx, Typ::Var(x));
        lemma_res_ext(&s0, s, tt, typ_of(*other));
        lemma_res_step(s, x, typ_of(*other));
        match *other {
            Ty::Var(y) => {
                assert(bound(s, y) == bound(&s0, y));
                lemma_res_of_stuck(s, typ_of(*other));
            },
            _ => {
                lemma_res_of_stuck(s, typ_of(*other));
            },
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies #[trigger] respects(sg, s) by {
            lemma_sorted_by_kinds(sg, &s0, s);
            lemma_respects_rwf(sg, &s0, s);
            lemma_unify_var(sg, &s0, ta, tb, tx, tt, x, typ_of(*other), var_first);
            assert forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
                bound(s, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
                if v != x {
                    assert(bound(s, v) == bound(&s0, v));
                }
            }
            assert forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
                rbound(s, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
                assert(rbound(s, v) == rbound(&s0, v));
            }
            assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
                s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
                lemma_rl_mono(&s0, s, (sg.row)(v), l);
            }
        }
        lemma_mg_pres_bind(&s0, s, ta, tb, tx, tt, x, typ_of(*other));
    }
    true
}

/// Binds a presence that reads as a variable with no kinds to absent (`Bool`), as the old code
/// does for an entry of uncertain presence that meets a closed end. A presence that is anything
/// else, or a variable that has kinds, leaves the store as it was and gives `false`.
pub(super) fn absent_pres<O: Outside>(s: &mut Store, out: &mut O, a: &Ty) -> (ok: bool)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
    ensures
        final(out).assumed() == old(out).assumed(),
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        !ok ==> *final(s) == *old(s),
        ok ==> good(&*old(s), &*final(s)),
        ok ==> res(&*final(s), typ_of(*a)) == Some(Typ::Bool),
        ok ==> forall|t: Typ|
            #![trigger res(&*final(s), t)]
            res(&*old(s), t) == res(&*old(s), typ_of(*a)) ==> res(&*final(s), t) == Some(
                Typ::Bool,
            ),
        fin(&*old(s)) && ok ==> fin(&*final(s)),
        ok ==> pres_out(&*old(s), &*final(s), typ_of(*a), Typ::Bool),
        frag_store(&*old(s)) && ok ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
    }
    let ha = head(s, a);
    if matches!(ha, Head::Lost) {
        return false;
    }
    let a_ref: &Ty = match &ha {
        Head::Shared(rc) => rc,
        _ => a,
    };
    let ghost ta = typ_of(*a);
    proof {
        assert(res(&s0, ta) == Some(typ_of(*a_ref)));
    }
    let x: TypeVar = match a_ref {
        Ty::Var(x) => *x,
        _ => {
            return false;
        },
    };
    proof {
        lemma_res_stuck(&s0, ta, Typ::Var(x));
    }
    if !s.is_unkinded(&x) {
        return false;
    }
    proof {
        lemma_occ_free_const(&s0, Tgt::Ty(x), Typ::Bool);
    }
    out.binding(s, x, &Ty::Bool);
    s.bind_ty(x, Rc::new(Ty::Bool));
    proof {
        if frag_store(&s0) {
            lemma_frag_bind(&s0, s, x, Typ::Bool);
        }
    }
    proof {
        s.lemma_row_at_follows_row_subst(&s0);
        assert forall|v: u32| #![trigger rbound(s, v)] rbound(&s0, v) is Some implies rbound(
            s,
            v,
        ) == rbound(&s0, v) by {}
        assert forall|v: u32| #![trigger bound(s, v)]
            bound(&s0, v) is None && bound(s, v) is Some implies s0.sort_at(
            v,
            u32::MAX,
        ) == Sort::Any by {
            if v != x {
                assert(bound(s, v) == bound(&s0, v));
            }
        }
        assert forall|v: u32| #[trigger] rbound(s, v) == rbound(&s0, v) by {}
        assert(rebinds(&s0, s, x));
        lemma_rebinds_grows(&s0, s, x);
        lemma_lacks_same_grow(&s0, s);
        s0.lemma_lacks_at_follows_lacks(s);
        lemma_good_of_plain(&s0, s);
        if fin(&s0) {
            lemma_fin_bind(&s0, s, Tgt::Ty(x), Typ::Bool, Rw::Empty);
        }
        lemma_res_ext(&s0, s, ta, Typ::Var(x));
        lemma_res_step(s, x, Typ::Bool);
        lemma_res_of_stuck(s, Typ::Bool);
        assert forall|t: Typ|
            #![trigger res(&*s, t)]
            res(&s0, t) == res(&s0, ta) implies res(&*s, t) == Some(Typ::Bool) by {
            lemma_res_ext(&s0, s, t, Typ::Var(x));
        }
        lemma_res_of_stuck(&s0, Typ::Bool);
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, Typ::Bool) implies #[trigger] respects(
            sg,
            s,
        ) by {
            lemma_sorted_by_kinds(sg, &s0, s);
            lemma_respects_rwf(sg, &s0, s);
            lemma_unify_var(sg, &s0, ta, Typ::Bool, ta, Typ::Bool, x, Typ::Bool, true);
            assert forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
                bound(s, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
                if v != x {
                    assert(bound(s, v) == bound(&s0, v));
                }
            }
            assert forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
                rbound(s, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
                assert(rbound(s, v) == rbound(&s0, v));
            }
            assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
                s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
                lemma_rl_mono(&s0, s, (sg.row)(v), l);
            }
        }
        lemma_mg_pres_bind(&s0, s, ta, Typ::Bool, ta, Typ::Bool, x, Typ::Bool);
    }
    true
}

/// Makes two method flags agree as `Unifier::unify_method` does: a variable takes the other
/// flag, and two constants that differ raise `MethodFlag` for `label`. A flag that is not a
/// variable or a constant, a variable that has kinds, or an occurs hit leaves the store as it
/// was and is not `plain`: the caller hands the entry to the rest of the unifier. Like the old
/// code this raises no budget failure, takes no fresh id and does not note the binding.
pub(super) fn unify_flag<O: Outside>(s: &mut Store, out: &mut O, label: &str, a: &Ty, b: &Ty) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        !r.plain ==> *final(s) == *old(s),
        final(out).assumed() == old(out).assumed(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            typ_of(*a),
            typ_of(*b),
        ),
        r.plain ==> forall|sg: Subst|
            #![trigger respects(sg, &*final(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> respects(
                sg,
                &*final(s),
            ),
        r.plain && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies(sg, typ_of(*a), typ_of(*b)),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean ==> flag_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        !r.plain ==> r.gap@ != Gap::None,
        frag_store(&*old(s)) && r.plain ==> frag_store(&*final(s)),
        r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    proof {
        lemma_good_refl(&s0);
        lemma_flag_out_refl(&s0, typ_of(*a), typ_of(*b));
    }
    let ha = head(s, a);
    let hb = head(s, b);
    if matches!(ha, Head::Lost) || matches!(hb, Head::Lost) {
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
    let ghost (ta, tb) = (typ_of(*a), typ_of(*b));
    proof {
        assert(res(&s0, ta) == Some(typ_of(*a_ref)));
        assert(res(&s0, tb) == Some(typ_of(*b_ref)));
        assert(typ_below(typ_of(*a_ref), s0.limit()));
        assert(typ_below(typ_of(*b_ref), s0.limit()));
        assert forall|sg: Subst| respects(sg, &s0) implies kall(
            apply(sg, ta),
            apply(sg, typ_of(*a_ref)),
        ) && kall(apply(sg, tb), apply(sg, typ_of(*b_ref))) by {
            lemma_apply_res(sg, &s0, ta, typ_of(*a_ref));
            lemma_apply_res(sg, &s0, tb, typ_of(*b_ref));
        }
    }
    match (a_ref, b_ref) {
        (Ty::Var(x), Ty::Var(y)) if *x == *y => {
            proof {
                assert(typ_of(*a_ref) == typ_of(*b_ref));
                lemma_sound_of_res_eq(&s0, ta, tb);
                lemma_gives_of_sound(&s0, out.assumed(), ta, tb);
            }
            return Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
        },
        _ => {},
    }
    if matches!(a_ref, Ty::Var(_)) || matches!(b_ref, Ty::Var(_)) {
        let (x, other): (TypeVar, &Ty) = match a_ref {
            Ty::Var(x) => (*x, b_ref),
            _ => match b_ref {
                Ty::Var(x) => (*x, a_ref),
                _ => (0, a_ref),
            },
        };
        let ghost var_first = a_ref is Var;
        if !is_leaf(other) {
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
        }
        proof {
            let tx = if var_first { ta } else { tb };
            let tt = if var_first { tb } else { ta };
            assert(res(&s0, tx) == Some(Typ::Var(x)));
            assert(res(&s0, tt) == Some(typ_of(*other)));
            lemma_res_stuck(&s0, tx, Typ::Var(x));
        }
        let mut work = OCCURS_WORK;
        if occurs_plain(s, x, false, other, OCCURS_DEPTH, &mut work) {
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Cycle) };
        }
        if !s.is_unkinded(&x) {
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
        }
        proof {
            assert(occ_free(&s0, Tgt::Ty(x), typ_of(*other)));
        }
        let bound_ty = Rc::new(copy_ty(other));
        out.binding(s, x, &bound_ty);
        s.bind_ty(x, bound_ty);
        proof {
            if frag_store(&s0) {
                lemma_frag_bind(&s0, s, x, typ_of(*other));
            }
        }
        proof {
            let tx = if var_first { ta } else { tb };
            let tt = if var_first { tb } else { ta };
            s.lemma_row_at_follows_row_subst(&s0);
            assert forall|v: u32| #![trigger rbound(s, v)] rbound(&s0, v) is Some implies rbound(
                s,
                v,
            ) == rbound(&s0, v) by {}
            lemma_bind_sound(&s0, s, tx, tt, x, typ_of(*other));
            if !var_first {
                lemma_sound_sym(s, tx, tt);
            }
            lemma_gives_of_sound(s, out.assumed(), ta, tb);
            assert forall|v: u32| #![trigger bound(s, v)]
                bound(&s0, v) is None && bound(s, v) is Some implies s0.sort_at(
                v,
                u32::MAX,
            ) == Sort::Any by {
                if v == x {
                } else {
                    assert(bound(s, v) == bound(&s0, v));
                }
            }
            s.lemma_row_at_follows_row_subst(&s0);
            assert forall|v: u32| #[trigger] rbound(s, v) == rbound(&s0, v) by {}
            assert(rebinds(&s0, s, x));
            lemma_rebinds_grows(&s0, s, x);
            lemma_lacks_same_grow(&s0, s);
            s0.lemma_lacks_at_follows_lacks(s);
            lemma_good_of_plain(&s0, s);
            if fin(&s0) {
                lemma_fin_bind(&s0, s, Tgt::Ty(x), typ_of(*other), Rw::Empty);
            }
            assert forall|sg: Subst|
                respects(sg, &s0) && unifies(sg, ta, tb) implies #[trigger] respects(sg, s) by {
                lemma_sorted_by_kinds(sg, &s0, s);
                lemma_respects_rwf(sg, &s0, s);
                lemma_unify_var(sg, &s0, ta, tb, tx, tt, x, typ_of(*other), var_first);
                assert forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
                    bound(s, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
                    if v != x {
                        assert(bound(s, v) == bound(&s0, v));
                    }
                }
                assert forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
                    rbound(s, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
                    assert(rbound(s, v) == rbound(&s0, v));
                }
                assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
                    s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
                    lemma_rl_mono(&s0, s, (sg.row)(v), l);
                }
            }
            lemma_mg_flag_bind(&s0, s, ta, tb, tx, tt, x, typ_of(*other));
        }
        return Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
    }
    match (a_ref, b_ref) {
        (Ty::Int, Ty::Int) | (Ty::Float, Ty::Float) | (Ty::Str, Ty::Str) | (Ty::Bool, Ty::Bool) | (
            Ty::Unit,
            Ty::Unit,
        ) => {
            proof {
                assert(typ_of(*a_ref) == typ_of(*b_ref));
                lemma_sound_of_res_eq(&s0, ta, tb);
                lemma_gives_of_sound(&s0, out.assumed(), ta, tb);
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
        (Ty::Foreign(x), Ty::Foreign(y)) if x == y => {
            proof {
                assert(typ_of(*a_ref) == typ_of(*b_ref));
                lemma_sound_of_res_eq(&s0, ta, tb);
                lemma_gives_of_sound(&s0, out.assumed(), ta, tb);
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
        _ => {
            if !is_leaf(a_ref) || !is_leaf(b_ref) {
                return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
            }
            out.method_flag(s, label);
            proof {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(sg, ta, tb) by {
                    lemma_clash(sg, *a_ref, *b_ref);
                    lemma_kall_via(
                        apply(sg, ta),
                        apply(sg, tb),
                        apply(sg, typ_of(*a_ref)),
                        apply(sg, typ_of(*b_ref)),
                    );
                }
            }
            Run { clean: false, plain: true, refuted: true, unclaimed: false, gap: Ghost(Gap::None) }
        },
    }
}

/// Whether the presence reads as a variable.
pub(super) fn pres_is_var(s: &Store, t: &Ty) -> bool
    requires
        s.wf(),
        s.now(),
{
    match head(s, t) {
        Head::Lost => false,
        Head::Itself => matches!(t, Ty::Var(_)),
        Head::Shared(rc) => matches!(&*rc, Ty::Var(_)),
    }
}


/// `p` is the presence variable of an entry of uncertain presence of `t`, at any depth through
/// functions and rows (a variant's row is read as a record's).
/// `example_presence_rechoice_misses_dead_field` shows that a re-choice of these atoms alone does
/// not make step 2 hold.
pub open spec fn pres_t(p: u32, t: Typ) -> bool
    decreases t, 2nat, 0nat,
{
    match t {
        Typ::Func(_, r) => pres_args(p, t, 0) || pres_t(p, *r),
        Typ::Record(r) => pres_r(p, r),
        Typ::Variant(r) => pres_r(p, r),
        _ => false,
    }
}

/// `pres_t` of some argument of the function `t` from the `i`-th on, read by a recursion on the
/// index as `ps_args` is: an `exists` triggered on a call of `pres_t` inside its own body never
/// fires from outside.
pub open spec fn pres_args(p: u32, t: Typ, i: nat) -> bool
    decreases t, 1nat, (if t is Func {
        (t->Func_0.len() - i) as nat
    } else {
        0nat
    }),
{
    match t {
        Typ::Func(xs, _) => if i < xs.len() {
            pres_t(p, xs[i as int]) || pres_args(p, t, i + 1)
        } else {
            false
        },
        _ => false,
    }
}

pub open spec fn pres_r(p: u32, r: Rw) -> bool
    decreases r, 2nat, 0nat,
{
    match r {
        Rw::Ext(_, t, _, rest) => pres_t(p, *t) || pres_r(p, *rest),
        Rw::Maybe(_, q, t, _, rest) => *q == Typ::Var(p) || pres_t(p, *t) || pres_r(p, *rest),
        _ => false,
    }
}

} // verus!
