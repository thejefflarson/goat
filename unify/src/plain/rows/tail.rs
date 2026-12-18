//! Unifying two rows: the walk down their spines, a row variable at the end, and the record
//! and variant arms of `unify_plain` that start it.

use super::*;
use vstd::prelude::*;

verus! {

/// Where a row's chain of row bindings ends.
pub enum RHead {
    /// The row itself is where it ends.
    Itself,
    Shared(Rc<Row>),
    /// The walk did not end within `u32::MAX` bindings.
    Lost,
}

/// Follows the row substitution from `r` to an extension, the empty row or an unbound row
/// variable.
pub fn row_head(s: &Store, r: &Row) -> (res: RHead)
    requires
        s.wf(),
        s.now(),
    ensures
        match res {
            RHead::Itself => rres(s, rw_of(*r)) == Some(rw_of(*r)),
            RHead::Shared(rc) => rres(s, rw_of(*r)) == Some(rw_of(*rc)) && rw_below(
                rw_of(*rc),
                s.limit(),
            ),
            RHead::Lost => true,
        },
{
    match r {
        Row::Var(v) => match s.bound_row(v) {
            None => {
                proof {
                    lemma_rres_of_stuck(s, rw_of(*r));
                }
                RHead::Itself
            },
            Some(first) => {
                let mut cur: Rc<Row> = Rc::clone(first);
                let mut steps: u32 = 0;
                proof {
                    reveal_with_fuel(rres_k, 2);
                    assert(rw_of(*r) == Rw::Var(*v));
                }
                while steps < u32::MAX
                    invariant
                        s.wf(),
                        s.now(),
                        rres_k(s, rw_of(*r), (steps + 1) as nat) == rw_of(*cur),
                        rw_below(rw_of(*cur), s.limit()),
                    decreases u32::MAX - steps,
                {
                    match &*cur {
                        Row::Var(n) => match s.bound_row(n) {
                            Some(next) => {
                                proof {
                                    reveal_with_fuel(rres_k, 2);
                                    lemma_rres_k_step(s, rw_of(*r), (steps + 1) as nat);
                                    assert(rw_of(*cur) == Rw::Var(*n));
                                }
                                cur = Rc::clone(next);
                                steps += 1;
                            },
                            None => {
                                proof {
                                    lemma_rres_is(s, rw_of(*r), (steps + 1) as nat);
                                }
                                return RHead::Shared(cur);
                            },
                        },
                        _ => {
                            proof {
                                lemma_rres_is(s, rw_of(*r), (steps + 1) as nat);
                            }
                            return RHead::Shared(cur);
                        },
                    }
                }
                RHead::Lost
            },
        },
        _ => {
            proof {
                lemma_rres_of_stuck(s, rw_of(*r));
            }
            RHead::Itself
        },
    }
}

/// Entries a row walk passes before it hands the rest of the pair to the rest of the unifier,
/// which then starts it afresh.
pub const ROW_SPINE: u32 = 1_024;

/// Unifies two rows as `Unifier::unify_row` does, entry by entry and field against field: a
/// row variable with no kinds and no lacks takes the other row, and anything else (a field
/// of uncertain presence, two labels that differ, a closed end against an entry) is handed
/// to `Unifier::unify_row` from that pair on.
#[verifier::rlimit(500)]
#[verifier::spinoff_prover]
pub(in crate::plain) fn unify_rows<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    kind: RowKind,
    fuel: u32,
    spine: u32,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        fuel > 0,
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) ==> exists|
                sg2: Subst,
            |
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies_rw(sg, rw_of(*ra), rw_of(*rb)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        r.plain && r.clean && (rres(&*old(s), rw_of(*ra)) == Some(Rw::Empty) || rres(
            &*old(s),
            rw_of(*rb),
        ) == Some(Rw::Empty)) ==> closed_ex(&*final(s), rw_of(*ra)) && closed_ex(
            &*final(s),
            rw_of(*rb),
        ),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && xf_in(
            &*old(s),
            Typ::Record(rw_of(*ra)),
            Typ::Record(rw_of(*rb)),
        ) ==> mg_out(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, spine, 2nat,
{
    let ghost s0 = *s;
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_agree_self();
    }
    if spine == 0 {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Limit) };
    }
    let ha = row_head(s, ra);
    let hb = row_head(s, rb);
    if matches!(ha, RHead::Lost) || matches!(hb, RHead::Lost) {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Limit) };
    }
    let a_ref: &Row = match &ha {
        RHead::Shared(rc) => rc,
        _ => ra,
    };
    let b_ref: &Row = match &hb {
        RHead::Shared(rc) => rc,
        _ => rb,
    };
    proof {
        assert(rres(&s0, rw_of(*ra)) == Some(rw_of(*a_ref)));
        assert(rres(&s0, rw_of(*rb)) == Some(rw_of(*b_ref)));
        assert(rw_below(rw_of(*a_ref), s0.limit()));
        assert(rw_below(rw_of(*b_ref), s0.limit()));
        if xf_in(&s0, xa, xb) {
            lemma_xf_rows_head(&s0, rw_of(*ra), rw_of(*a_ref));
            lemma_xf_rows_head(&s0, rw_of(*rb), rw_of(*b_ref));
        }
        lemma_rres_stuck(&s0, rw_of(*ra), rw_of(*a_ref));
        lemma_rres_stuck(&s0, rw_of(*rb), rw_of(*b_ref));
        assert forall|sg: Subst| respects(sg, &s0) implies kr_all(
            apply_rw(sg, rw_of(*ra)),
            apply_rw(sg, rw_of(*a_ref)),
        ) && kr_all(apply_rw(sg, rw_of(*rb)), apply_rw(sg, rw_of(*b_ref))) by {
            lemma_apply_rres(sg, &s0, rw_of(*ra), rw_of(*a_ref));
            lemma_apply_rres(sg, &s0, rw_of(*rb), rw_of(*b_ref));
        }
    }
    if matches!(a_ref, Row::Var(_)) || matches!(b_ref, Row::Var(_)) {
        return unify_row_var(s, out, ra, rb, a_ref, b_ref, kind);
    }
    match (a_ref, b_ref) {
        (Row::Empty, Row::Empty) => {
            proof {
                assert(rw_of(*a_ref) == rw_of(*b_ref));
                assert forall|n: nat| #[trigger] eqv_rw(&s0, rw_of(*ra), rw_of(*rb), n) by {
                    lemma_eqv_rw_of_res_eq(&s0, rw_of(*ra), rw_of(*rb), n);
                }
                lemma_gives_rw_of_all(&s0, out.assumed(), rw_of(*ra), rw_of(*rb));
                lemma_closed_of_rres(&s0, &s0, rw_of(*ra), Rw::Empty, 0);
                lemma_closed_of_rres(&s0, &s0, rw_of(*rb), Rw::Empty, 0);
                lemma_mg_refl(&s0, xa, xb);
            }
            Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
        (Row::Extend { label: l1, .. }, Row::Extend { label: l2, .. }) => {
            if !same_label(l1, l2) {
                unify_ext_swap(s, out, ra, rb, a_ref, b_ref, kind, fuel, spine)
            } else {
                unify_ext_same(s, out, ra, rb, a_ref, b_ref, kind, fuel, spine)
            }
        },
        (Row::Extend { label: l1, .. }, Row::Maybe { label: l2, .. }) if !same_label(l1, l2) => {
            proof {
                reveal_with_fuel(rw_below, 2);
            }
            unify_swap_maybe(s, out, ra, rb, a_ref, b_ref, kind, fuel, spine)
        },
        (Row::Maybe { label: l1, .. }, Row::Extend { label: l2, .. }) if !same_label(l1, l2) => {
            proof {
                reveal_with_fuel(rw_below, 2);
            }
            unify_mirror(s, out, ra, rb, a_ref, b_ref, kind, fuel, spine)
        },
        (Row::Maybe { .. }, Row::Maybe { .. })
        | (Row::Maybe { .. }, Row::Extend { .. })
        | (Row::Extend { .. }, Row::Maybe { .. }) => {
            proof {
                reveal_with_fuel(rw_below, 2);
            }
            unify_entries(s, out, ra, rb, a_ref, b_ref, kind, fuel, spine)
        },
        (Row::Maybe { .. }, Row::Empty) | (Row::Empty, Row::Maybe { .. }) => {
            unify_absent(s, out, ra, rb, a_ref, b_ref, kind, fuel, spine)
        },
        (Row::Extend { label, .. }, Row::Empty) => {
            out.unexpected_label(s, label, a_ref, b_ref, kind);
            Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) }
        },
        (Row::Empty, Row::Extend { label, .. }) => {
            out.missing_label(s, label, a_ref, b_ref, kind);
            Run { clean: false, plain: true, refuted: false, unclaimed: true, gap: Ghost(Gap::None) }
        },
        _ => {
            proof {
                assert(false);
            }
            out.escape_row(s, ra, rb, kind);
            Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
        },
    }
}

/// What binding the row variable `x` to `ot` (`Store::bind_row`) leaves from `s0` to `sb`: every
/// other binding and every table but the row substitution as they were.
pub open spec fn row_var_bound(s0: &Store, sb: &Store, x: u32, ot: Rw) -> bool {
    &&& sb.limit() == s0.limit()
    &&& sb.subst == s0.subst
    &&& sb.kinds == s0.kinds
    &&& sb.row_kinds == s0.row_kinds
    &&& sb.lacks == s0.lacks
    &&& rbound(s0, x) is None
    &&& rbound(sb, x) == Some(ot)
    &&& forall|v: u32| v != x ==> #[trigger] rbound(sb, v) == rbound(s0, v)
}

/// What `pass_lacks` leaves from `sb` to `s`: no binding changed, and when the row ends in an
/// unbound variable `u`, `u` lacks what `x` lacked too.
pub open spec fn lacks_passed(sb: &Store, s: &Store, x: u32, lack: Lack) -> bool {
    &&& s.limit() == sb.limit()
    &&& s.subst == sb.subst
    &&& s.row_subst == sb.row_subst
    &&& s.kinds == sb.kinds
    &&& s.row_kinds == sb.row_kinds
    &&& forall|v: u32| #[trigger] bound(s, v) == bound(sb, v)
    &&& forall|v: u32| #[trigger] rbound(s, v) == rbound(sb, v)
    &&& good(sb, s)
    &&& fin(sb) ==> fin(s)
    &&& lack is Tail ==> forall|v: u32, l: Seq<char>|
        #[trigger] s.lacks_at(v, u32::MAX, l) == (sb.lacks_at(v, u32::MAX, l) || (v
            == lack->Tail_0 && sb.lacks_at(x, u32::MAX, l)))
    &&& !(lack is Tail) ==> *s == *sb
}

/// The bind of `x` only added a binding, and passing the lacks on only grew the lacks sets.
proof fn lemma_row_bind_grows(s0: &Store, sb: &Store, s: &Store, x: u32, ot: Rw, lack: Lack)
    requires
        s0.wf(),
        row_var_bound(s0, sb, x, ot),
        lacks_passed(sb, s, x, lack),
    ensures
        extends(s0, sb),
        extends(sb, s),
        grows(s0, sb, Tgt::Row(x)),
        lacks_grow(s0, sb),
{
    sb.lemma_typ_at_follows_subst(s0);
    assert forall|v: u32| #[trigger] bound(sb, v) == bound(s0, v) by {}
    assert(rrebinds(s0, sb, x));
    lemma_rrebinds_grows(s0, sb, x);
    lemma_lacks_same_grow(s0, sb);
}

/// With no kinds on `x`, the bind and the lacks it passes on are `good`.
proof fn lemma_row_bind_good(
    s0: &Store,
    sb: &Store,
    s: &Store,
    x: u32,
    ot: Rw,
    lack: Lack,
    kxo: Option<Kinds>,
)
    requires
        s0.wf(),
        row_var_bound(s0, sb, x, ot),
        lacks_passed(sb, s, x, lack),
        kxo is None ==> s0.row_sort_at(x, u32::MAX) == Sort::Any,
    ensures
        kxo is None ==> good(s0, s),
{
    lemma_row_bind_grows(s0, sb, s, x, ot, lack);
    assert forall|v: u32| #![trigger rbound(sb, v)]
        rbound(s0, v) is None && rbound(sb, v) is Some && kxo is None implies s0.row_sort_at(
        v,
        u32::MAX,
    ) == Sort::Any by {
        assert(v == x);
    }
    assert forall|v: u32| #![trigger bound(sb, v)]
        bound(s0, v) is None && bound(sb, v) is Some implies s0.sort_at(v, u32::MAX) == Sort::Any
        by {}
    if kxo is None {
        lemma_good_of_plain(s0, sb);
        lemma_good_trans(s0, sb, s);
    }
}

/// The bind of `x` leaves a finite store finite when the row does not mention `x`.
proof fn lemma_row_bind_fin(s0: &Store, sb: &Store, s: &Store, x: u32, ot: Rw, lack: Lack)
    requires
        s0.wf(),
        row_var_bound(s0, sb, x, ot),
        lacks_passed(sb, s, x, lack),
        fin(s0),
        occ_free_rw(s0, Tgt::Row(x), ot),
    ensures
        fin(s),
{
    lemma_row_bind_grows(s0, sb, s, x, ot, lack);
    lemma_fin_bind(s0, sb, Tgt::Row(x), Typ::Unit, ot);
}

/// The two rows are equal under `s` once the bound variable stands for the other row.
proof fn lemma_row_bind_eqv(
    s0: &Store,
    sb: &Store,
    s: &Store,
    x: u32,
    ra: Rw,
    rb: Rw,
    rx: Rw,
    ro: Rw,
    ot: Rw,
    var_first: bool,
    lack: Lack,
)
    requires
        s0.wf(),
        row_var_bound(s0, sb, x, ot),
        lacks_passed(sb, s, x, lack),
        var_first ==> rx == ra && ro == rb,
        !var_first ==> rx == rb && ro == ra,
        rres(s0, rx) == Some(Rw::Var(x)),
        rres(s0, ro) == Some(ot),
    ensures
        forall|n: nat| #[trigger] eqv_rw(s, ra, rb, n),
{
    lemma_row_bind_grows(s0, sb, s, x, ot, lack);
    lemma_bind_row_sound(s0, sb, rx, ro, x, ot);
    assert forall|n: nat| #[trigger] eqv_rw(s, ra, rb, n) by {
        if !var_first {
            lemma_eqv_rw_sym(sb, rx, ro, n);
        }
        lemma_eqv_rw_ext(sb, s, ra, rb, n);
    }
}

/// A substitution that respects `s0` and unifies the rows respects the store after the bind of
/// `x` and the lacks it passes on.
proof fn lemma_row_bind_respects(
    s0: &Store,
    sb: &Store,
    s: &Store,
    x: u32,
    ra: Rw,
    rb: Rw,
    rx: Rw,
    ro: Rw,
    ot: Rw,
    var_first: bool,
    lack: Lack,
)
    requires
        s0.wf(),
        row_var_bound(s0, sb, x, ot),
        lacks_passed(sb, s, x, lack),
        var_first ==> rx == ra && ro == rb,
        !var_first ==> rx == rb && ro == ra,
        rres(s0, rx) == Some(Rw::Var(x)),
        rres(s0, ro) == Some(ot),
        lack is Tail ==> tail_goal(s0, ot, lack->Tail_0),
    ensures
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies_rw(sg, ra, rb) ==> respects(sg, s),
{
    lemma_row_bind_grows(s0, sb, s, x, ot, lack);
    assert forall|sg: Subst| respects(sg, s0) && unifies_rw(sg, ra, rb) implies #[trigger] respects(
        sg,
        s,
    ) by {
        lemma_unify_rvar(sg, s0, ra, rb, rx, ro, x, ot, var_first);
        assert forall|v: u32, u: Typ| #![trigger bound(sb, v), apply(sg, u)]
            bound(sb, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
            assert(bound(s0, v) == Some(u));
        }
        assert forall|v: u32, u: Rw| #![trigger rbound(sb, v), apply_rw(sg, u)]
            rbound(sb, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
            if v != x {
                assert(rbound(s0, v) == Some(u));
            }
        }
        s0.lemma_lacks_at_follows_lacks(sb);
        lemma_sorted_by_kinds(sg, s0, sb);
        lemma_respects_rwf(sg, s0, sb);
        assert forall|v: u32, l: Seq<char>| #![trigger sb.lacks_at(v, u32::MAX, l)]
            sb.lacks_at(v, u32::MAX, l) implies rl(sb, (sg.row)(v), l) by {
            lemma_rl_mono(s0, sb, (sg.row)(v), l);
        }
        assert(respects(sg, sb));
        if let Lack::Tail(u) = lack {
            lemma_tail_goal_ext(s0, sb, ot, u);
            lemma_inherit_respects(sg, sb, s, x, u, ot);
        } else {
            assert(*s == *sb);
        }
    }
}

/// Binding `x` to `Empty` closes both rows that resolve through it.
proof fn lemma_row_bind_closed(s0: &Store, s: &Store, rx: Rw, ro: Rw, x: u32)
    requires
        extends(s0, s),
        rres(s0, rx) == Some(Rw::Var(x)),
        rres(s0, ro) == Some(Rw::Empty),
        rbound(s, x) == Some(Rw::Empty),
    ensures
        closed_ex(s, rx),
        closed_ex(s, ro),
{
    reveal_with_fuel(closed_rd, 2);
    assert(closed_rd(s, Rw::Var(x), 1));
    lemma_closed_of_rres(s0, s, rx, Rw::Var(x), 1);
    lemma_closed_of_rres(s0, s, ro, Rw::Empty, 0);
}

/// After the bind of `x` and the lacks it passes on, and the pushes into `s` that change no
/// table the bind read, the unifier is most general for inputs in the class `xf_t`.
proof fn lemma_row_bind_mg(
    s0: &Store,
    sb: &Store,
    sf: &Store,
    s: &Store,
    x: u32,
    ra: Rw,
    rb: Rw,
    rx: Rw,
    ro: Rw,
    ot: Rw,
    var_first: bool,
    lack: Lack,
)
    requires
        s0.wf(),
        row_var_bound(s0, sb, x, ot),
        lacks_passed(sb, sf, x, lack),
        s.subst == sf.subst,
        s.row_subst == sf.row_subst,
        s.lacks == sf.lacks,
        extends(sf, s),
        fin(s0) ==> fin(s),
        var_first ==> rx == ra && ro == rb,
        !var_first ==> rx == rb && ro == ra,
        rres(s0, rx) == Some(Rw::Var(x)),
        rres(s0, ro) == Some(ot),
        occ_free_rw(s0, Tgt::Row(x), ot),
        forall|l: Seq<char>|
            #![trigger s0.lacks_at(x, u32::MAX, l)]
            s0.lacks_at(x, u32::MAX, l) ==> rl_ex(s, ot, l),
        xf_in(s0, Typ::Record(ra), Typ::Record(rb)),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies_rw(sg, ra, rb) ==> respects(sg, s),
    ensures
        mg_out(s0, s, Typ::Record(ra), Typ::Record(rb)),
{
    lemma_row_bind_grows(s0, sb, sf, x, ot, lack);
    lemma_extends_trans(s0, sf, s);
    s.lemma_typ_at_follows_subst(sf);
    sf.lemma_row_at_follows_row_subst(s);
    assert forall|v: u32| #[trigger] bound(s, v) == bound(sb, v) by {}
    assert forall|v: u32| #[trigger] rbound(s, v) == rbound(sb, v) by {}
    assert(bnd_ok(s0, s, Tgt::Row(x), Typ::Unit, ot));
    s0.lemma_lacks_at_follows_lacks(sb);
    sf.lemma_lacks_at_follows_lacks(s);
    assert(lacks_grow(s0, s));
    lemma_mg_bind_row_arm(s0, s, ra, rb, rx, ro, x, ot, var_first);
}

/// `unify_rows` when either row resolves to a row variable: the variable is bound to the other
/// row, which must not mention it and must lack what it lacks, with its lacks and kinds passed on.
#[verifier::rlimit(500)]
#[verifier::spinoff_prover]
#[allow(unused_variables, clippy::too_many_arguments)]
pub(in crate::plain) fn unify_row_var<O: Outside>(
    s: &mut Store,
    out: &mut O,
    ra: &Row,
    rb: &Row,
    a_ref: &Row,
    b_ref: &Row,
    kind: RowKind,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        rw_below(rw_of(*ra), old(s).limit()),
        rw_below(rw_of(*rb), old(s).limit()),
        rw_below(rw_of(*a_ref), old(s).limit()),
        rw_below(rw_of(*b_ref), old(s).limit()),
        rres(&*old(s), rw_of(*ra)) == Some(rw_of(*a_ref)),
        rres(&*old(s), rw_of(*rb)) == Some(rw_of(*b_ref)),
        a_ref is Var || b_ref is Var,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain ==> good(&*old(s), &*final(s)),
        r.plain && r.clean ==> gives_rw(
            &*final(s),
            old(out).assumed(),
            final(out).assumed(),
            rw_of(*ra),
            rw_of(*rb),
        ),
        r.plain && !r.unclaimed ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) ==> exists|
                sg2: Subst,
            |
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        !r.unclaimed && r.refuted ==> forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) ==> !unifies_rw(sg, rw_of(*ra), rw_of(*rb)),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        r.plain && r.clean && (rres(&*old(s), rw_of(*ra)) == Some(Rw::Empty) || rres(
            &*old(s),
            rw_of(*rb),
        ) == Some(Rw::Empty)) ==> closed_ex(&*final(s), rw_of(*ra)) && closed_ex(
            &*final(s),
            rw_of(*rb),
        ),
        fin(&*old(s)) && r.plain ==> fin(&*final(s)),
        r.plain && r.clean && xf_in(
            &*old(s),
            Typ::Record(rw_of(*ra)),
            Typ::Record(rw_of(*rb)),
        ) ==> mg_out(&*old(s), &*final(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> excused(r),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) && r.plain ==> frag_store(&*final(s)),
        in_fragment(&*old(s), Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb))) ==> r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    let ghost (xa, xb) = (Typ::Record(rw_of(*ra)), Typ::Record(rw_of(*rb)));
    proof {
        lemma_good_refl(&s0);
        lemma_agree_self();
        lemma_rres_stuck(&s0, rw_of(*ra), rw_of(*a_ref));
        lemma_rres_stuck(&s0, rw_of(*rb), rw_of(*b_ref));
        assert forall|sg: Subst| respects(sg, &s0) implies kr_all(
            apply_rw(sg, rw_of(*ra)),
            apply_rw(sg, rw_of(*a_ref)),
        ) && kr_all(apply_rw(sg, rw_of(*rb)), apply_rw(sg, rw_of(*b_ref))) by {
            lemma_apply_rres(sg, &s0, rw_of(*ra), rw_of(*a_ref));
            lemma_apply_rres(sg, &s0, rw_of(*rb), rw_of(*b_ref));
        }
    }
    match (a_ref, b_ref) {
        (Row::Var(x), Row::Var(y)) if *x == *y => {
            proof {
                assert(rw_of(*a_ref) == rw_of(*b_ref));
                assert forall|n: nat| #[trigger] eqv_rw(&s0, rw_of(*ra), rw_of(*rb), n) by {
                    lemma_eqv_rw_of_res_eq(&s0, rw_of(*ra), rw_of(*rb), n);
                }
                lemma_gives_rw_of_all(&s0, out.assumed(), rw_of(*ra), rw_of(*rb));
                lemma_mg_refl(&s0, xa, xb);
            }
            return Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
        },
        _ => {},
    }
    let (x, other): (TypeVar, &Row) = match a_ref {
        Row::Var(x) => (*x, b_ref),
        _ => match b_ref {
            Row::Var(x) => (*x, a_ref),
            _ => (0, a_ref),
        },
    };
    let ghost var_first = a_ref is Var;
    proof {
        let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
        let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
        assert(rres(&s0, rx) == Some(Rw::Var(x)));
        assert(rres(&s0, ro) == Some(rw_of(*other)));
        lemma_rres_stuck(&s0, rx, Rw::Var(x));
    }
    let kxo = s.row_kinds_of(&x);
    let kinds_fit = match kxo {
        Some(k) => k.fits_record(),
        None => true,
    };
    if !kinds_fit {
        proof {
            assert(!frag_store(&s0));
        }
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
    }
    let mut lack_work = OCCURS_WORK;
    let lack = lack_tail(s, &x, other, OCCURS_DEPTH, &mut lack_work);
    if matches!(lack, Lack::Clash) {
        proof {
            let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
            let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
            assert(*s == s0);
            assert forall|sg: Subst| respects(sg, &s0) implies !unifies_rw(
                sg,
                rw_of(*ra),
                rw_of(*rb),
            ) by {
                if unifies_rw(sg, rw_of(*ra), rw_of(*rb)) {
                    lemma_unify_rvar(
                        sg,
                        &s0,
                        rw_of(*ra),
                        rw_of(*rb),
                        rx,
                        ro,
                        x,
                        rw_of(*other),
                        var_first,
                    );
                    let l = choose|l: Seq<char>|
                        s0.lacks_at(x, u32::MAX, l) && forall|sg2: Subst|
                            respects(sg2, &s0) ==> !rl(&s0, apply_rw(sg2, rw_of(*other)), l);
                    lemma_rl_kr(&s0, (sg.row)(x), apply_rw(sg, rw_of(*other)), l);
                }
            }
        }
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: true, unclaimed: false, gap: Ghost(Gap::None) };
    }
    if matches!(lack, Lack::Hit) {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Maybe) };
    }
    proof {
        let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
        let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
        assert(rw_of(*if var_first { a_ref } else { b_ref }) == Rw::Var(x));
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies kr_all(
            (sg.row)(x),
            apply_rw(sg, rw_of(*other)),
        ) by {
            lemma_unify_rvar(
                sg,
                &s0,
                rw_of(*ra),
                rw_of(*rb),
                rx,
                ro,
                x,
                rw_of(*other),
                var_first,
            );
        }
    }
    if !out.within_row_budget(s, other) {
        let ghost s_full = *s;
        pass_lacks(s, &x, &lack);
        proof {
            if lacks_kept(&s0) {
                assert(s_full == s0);
                if lack is Tail {
                    lemma_kept_nobind(&s0, &*s);
                }
            }
        }
        out.too_complex(s);
        proof {
            if let Lack::Tail(u) = lack {
                assert forall|sg: Subst|
                    respects(sg, &s_full) && unifies_rw(
                        sg,
                        rw_of(*ra),
                        rw_of(*rb),
                    ) implies #[trigger] respects(sg, s) by {
                    lemma_inherit_respects(sg, &s_full, s, x, u, rw_of(*other));
                }
                assert forall|sg: Subst|
                    respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies exists|
                    sg2: Subst,
                | #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                    assert(s_full == s0);
                    assert(respects(sg, &*s));
                }
            } else {
                assert forall|sg: Subst|
                    respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies exists|
                    sg2: Subst,
                | #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                    assert(*s == s0);
                }
            }
        }
        return Run { clean: false, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) };
    }
    let mut work = OCCURS_WORK;
    if occurs_row_plain(s, x, true, other, OCCURS_DEPTH, &mut work) {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Cycle) };
    }
    let pushable = match kxo {
        Some(k) => check_row(s, k, u32::MAX, other, OCCURS_DEPTH, false),
        None => true,
    };
    if !pushable {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
    }
    proof {
        assert(*s == s0);
    }
    if matches!(lack, Lack::Tail(u) if u == x) {
        out.escape_row(s, ra, rb, kind);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Cycle) };
    }
    let bound_row = Rc::new(copy_row(other));
    out.row_binding(x);
    s.bind_row(x, bound_row);
    let ghost s_b = *s;
    pass_lacks(s, &x, &lack);
    let ghost s_f = *s;
    proof {
        if in_fragment(&s0, xa, xb) {
            let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
            assert(rres(&s0, ro) == Some(rw_of(*other)));
            lemma_rres_no_rec(&s0, ro);
            s_b.lemma_typ_at_follows_subst(&s0);
            lemma_frag_bind_row(&s0, &s_b, x, rw_of(*other));
            if let Some(k) = kxo {
                assert(s0.row_kinds.reading_at(x, u32::MAX) == Some(k));
                assert(k.fits());
            }
        }
    }
    proof {
        let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
        let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
        let ot = rw_of(*other);
        assert(row_var_bound(&s0, &s_b, x, ot));
        assert(lacks_passed(&s_b, s, x, lack));
        lemma_row_bind_grows(&s0, &s_b, s, x, ot, lack);
        lemma_bind_row_sound(&s0, &s_b, rx, ro, x, ot);
        lemma_row_bind_good(&s0, &s_b, s, x, ot, lack, kxo);
        if fin(&s0) {
            assert(occ_free_rw(&s0, Tgt::Row(x), ot));
            lemma_row_bind_fin(&s0, &s_b, s, x, ot, lack);
        }
        lemma_row_bind_eqv(&s0, &s_b, s, x, rw_of(*ra), rw_of(*rb), rx, ro, ot, var_first, lack);
        lemma_gives_rw_of_all(s, out.assumed(), rw_of(*ra), rw_of(*rb));
        lemma_row_bind_respects(
            &s0, &s_b, s, x, rw_of(*ra), rw_of(*rb), rx, ro, ot, var_first, lack,
        );
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies exists|
            sg2: Subst,
        | #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
            assert(respects(sg, &*s));
        }
    }
    proof {
        assert(rbound(&s_f, x) == Some(rw_of(*other)));
        s0.lemma_lacks_at_follows_lacks(&s_b);
        if lacks_kept(&s0) {
            assert forall|l: Seq<char>| #[trigger] s_f.lacks_at(x, u32::MAX, l) implies rl_ex(
                &s_f,
                rbound(&s_f, x)->Some_0,
                l,
            ) by {
                assert(s0.lacks_at(x, u32::MAX, l));
                assert(extends(&s0, &s_f));
                assert(lacks_grow(&s0, &s_f));
                if let Lack::Tail(u) = lack {
                    assert(s_f.lacks_at(u, u32::MAX, l));
                    assert(rbound(&s_f, u) is None);
                }
                assert(rl_ex(&s_f, rw_of(*other), l));
            }
            lemma_kept_bind(&s0, &s_f, x);
        }
    }
    if let Some(k) = kxo {
        let ghost s_pl = *s;
        proof {
            assert(s_pl.row_kinds == s0.row_kinds);
            s0.lemma_row_sorts_follow_row_kinds(&s_pl, x, u32::MAX);
            assert(rbound(&s_pl, x) == Some(rw_of(*other)));
        }
        if !push_bound_row(s, k, x, other) {
            proof {
                lemma_same_tables(&s_pl, &*s);
                if lacks_kept(&s_pl) {
                    lemma_kept_same_rows(&s_pl, &*s);
                }
            }
            out.escape_row(s, ra, rb, kind);
            return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
        }
        proof {
            let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
            let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
            lemma_good_rowbind(&s0, &s_pl, &*s, x, rw_of(*other));
            assert(extends(&s_pl, &*s));
            assert forall|n: nat| #[trigger] eqv_rw(&*s, rw_of(*ra), rw_of(*rb), n) by {
                lemma_eqv_rw_ext(&s_pl, &*s, rw_of(*ra), rw_of(*rb), n);
            }
            lemma_gives_rw_of_all(&*s, out.assumed(), rw_of(*ra), rw_of(*rb));
            assert forall|sg: Subst|
                respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies exists|
                sg2: Subst,
            | #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
                assert(respects(sg, &s_pl));
                assert(respects(sg, &*s));
            }
            if lacks_kept(&s_f) {
                lemma_kept_same_rows(&s_f, &*s);
            }
        }
    }
    proof {
        let rx = if var_first { rw_of(*ra) } else { rw_of(*rb) };
        let ro = if var_first { rw_of(*rb) } else { rw_of(*ra) };
        assert(s.row_subst == s_f.row_subst);
        s_f.lemma_row_at_follows_row_subst(&*s);
        assert(extends(&s_f, &*s));
        lemma_extends_trans(&s0, &s_f, &*s);
        if rres(&s0, ro) == Some(Rw::Empty) {
            assert(rw_of(*other) == Rw::Empty);
            assert(rbound(&*s, x) == Some(Rw::Empty));
            lemma_row_bind_closed(&s0, &*s, rx, ro, x);
        }
        if xf_in(&s0, xa, xb) {
            assert forall|sg: Subst|
                #![trigger respects(sg, &s0)]
                respects(sg, &s0) && unifies_rw(sg, rw_of(*ra), rw_of(*rb)) implies respects(
                sg,
                &*s,
            ) by {
                assert(respects(sg, &s_f));
            }
            assert forall|l: Seq<char>| #[trigger] s0.lacks_at(x, u32::MAX, l) implies rl_ex(
                &*s,
                rw_of(*other),
                l,
            ) by {
                if let Lack::Tail(u) = lack {
                    assert(s_f.lacks_at(u, u32::MAX, l));
                    assert(s.lacks_at(u, u32::MAX, l));
                    assert(rbound(&*s, u) == rbound(&s0, u));
                }
            }
            lemma_row_bind_mg(
                &s0, &s_b, &s_f, &*s, x, rw_of(*ra), rw_of(*rb), rx, ro, rw_of(*other), var_first,
                lack,
            );
        }
    }
    Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
}

/// The record and variant arms of `unify_plain`: `p` and `q` are both records, or both variants,
/// of `ra` and `rb`.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
#[allow(unused_variables, clippy::too_many_arguments)]
pub(in crate::plain) fn unify_row_arm<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    p: &Ty,
    q: &Ty,
    ra: &Row,
    rb: &Row,
    kind: RowKind,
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
        kind is Variant ==> *p == Ty::Variant(*ra) && *q == Ty::Variant(*rb),
        kind is Record ==> *p == Ty::Record(*ra) && *q == Ty::Record(*rb),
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
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> excused(done),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> done.gap@ != Gap::Left,
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && done.plain ==> frag_store(&*final(s)),
    decreases fuel, 1nat, ROW_SPINE + 1, 0nat,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (tp, tq) = (typ_of(*a), typ_of(*b));
    proof {
        lemma_agree_self();
        lemma_good_refl(&s0);
        match kind {
            RowKind::Variant => {
                assert(typ_of(*p) == Typ::Variant(rw_of(*ra)));
                assert(typ_of(*q) == Typ::Variant(rw_of(*rb)));
            },
            RowKind::Record => {
                assert(typ_of(*p) == Typ::Record(rw_of(*ra)));
                assert(typ_of(*q) == Typ::Record(rw_of(*rb)));
            },
        }
        lemma_res_of_stuck(&s0, typ_of(*p));
        lemma_res_of_stuck(&s0, typ_of(*q));
        if fin(&s0) {
            lemma_full_res_eq(&s0, tp, typ_of(*p));
            lemma_full_res_eq(&s0, tq, typ_of(*q));
        }
        if in_fragment(&s0, tp, tq) {
            lemma_res_no_rec(&s0, tp);
            lemma_res_no_rec(&s0, tq);
        }
    }
    let c = unify_rows(s, out, ra, rb, kind, fuel, ROW_SPINE);
    out.note_rows(c.plain);
    proof {
        if c.plain && c.clean && xf_in(&s0, tp, tq) {
            if kind is Variant {
                lemma_mg_out_variant(&s0, s, rw_of(*ra), rw_of(*rb));
            }
            lemma_mg_out_res(&s0, s, tp, tq, typ_of(*p), typ_of(*q));
        }
    }
    proof {
        if c.plain {
            lemma_res_ext(&s0, s, tp, typ_of(*p));
            lemma_res_ext(&s0, s, tq, typ_of(*q));
            lemma_res_of_stuck(s, typ_of(*p));
            lemma_res_of_stuck(s, typ_of(*q));
            if c.clean {
                lemma_gives_of_rows(
                    &s0,
                    s,
                    ea,
                    out.assumed(),
                    tp,
                    tq,
                    typ_of(*p),
                    typ_of(*q),
                    rw_of(*ra),
                    rw_of(*rb),
                );
            }
        }
        if !c.unclaimed {
            assert forall|sg: Subst| respects(sg, &s0) && unifies(sg, tp, tq) implies unifies_rw(
                sg,
                rw_of(*ra),
                rw_of(*rb),
            ) by {
                lemma_apply_res(sg, &s0, tp, typ_of(*p));
                lemma_apply_res(sg, &s0, tq, typ_of(*q));
                lemma_kall_via(
                    apply(sg, tp),
                    apply(sg, tq),
                    apply(sg, typ_of(*p)),
                    apply(sg, typ_of(*q)),
                );
                lemma_kall_rows(apply_rw(sg, rw_of(*ra)), apply_rw(sg, rw_of(*rb)));
            }
        }
    }
    Run { clean: c.clean, plain: c.plain, refuted: c.refuted, unclaimed: c.unclaimed, gap: c.gap }
}

} // verus!
