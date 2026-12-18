//! Binding a variable to a type: records and their fields, and joining two variables.

use super::*;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use crate::subst::table::Trail;
#[cfg(verus_keep_ghost)]
use crate::types::kinds::opt_sort;

/// Binds the kinded variable `x` to a record or kind, as `bind_fields` does. A record whose
/// fields include a `Literal` variable when `x` reads as `Quot` (`check_row` refuses it, and takes
/// it with `float` set) first has those fields bound to `Float` (`float_fields`); the occurs check
/// is then run again on the store the binds left.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
pub(super) fn bind_record<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    x: TypeVar,
    t: &Ty,
    row: &Row,
    k: Kinds,
    kind: RowKind,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
        typ_below(typ_of(*t), old(s).limit()),
        x < old(s).limit(),
        typ_of(*t) == row_typ(kind, rw_of(*row)),
        old(s).sort_at(x, u32::MAX) == k.sort(),
        occ_free(&*old(s), Tgt::Ty(x), typ_of(*t)),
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
        r.plain && r.clean ==> mg_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        k.fragment() ==> excused(r),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && r.plain ==> frag_store(&*final(s)),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> r.gap@ != Gap::Left,
{
    if matches!(kind, RowKind::Variant) || !k.fits_record() || !k.has_quot_sort() || check_row(
        s,
        k,
        x,
        row,
        OCCURS_DEPTH,
        false,
    ) || !check_row(
        s,
        k,
        x,
        row,
        OCCURS_DEPTH,
        true,
    ) {
        return bind_fields(s, out, a, b, x, t, row, k, kind);
    }
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (ta, tb) = (typ_of(*a), typ_of(*b));
    let ghost rw = rw_of(*row);
    proof {
        assert(k.sort() == Sort::Quot);
        assert(typ_of(*t) == Typ::Record(rw));
        assert(rw_below(rw, s0.limit()));
    }
    float_fields(s, out, k, x, row, OCCURS_DEPTH);
    let ghost s1 = *s;
    let ghost ea1 = out.assumed();
    proof {
        lemma_typ_below_mono(ta, s0.limit(), s1.limit());
        lemma_typ_below_mono(tb, s0.limit(), s1.limit());
        lemma_typ_below_mono(typ_of(*t), s0.limit(), s1.limit());
    }
    let mut work = OCCURS_WORK;
    if occurs_plain(s, x, false, t, OCCURS_DEPTH, &mut work) {
        out.escape(s, a, b);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Cycle) };
    }
    proof {
        assert(occ_free(&s1, Tgt::Ty(x), typ_of(*t)));
        let tx = if res(&s0, ta) == Some(Typ::Var(x)) { ta } else { tb };
        let tt = if res(&s0, ta) == Some(Typ::Var(x)) { tb } else { ta };
        lemma_res_ext(&s0, &s1, tx, Typ::Var(x));
        lemma_res_ext(&s0, &s1, tt, typ_of(*t));
        lemma_res_of_stuck(&s1, Typ::Var(x));
        lemma_res_of_stuck(&s1, typ_of(*t));
    }
    let r = bind_fields(s, out, a, b, x, t, row, k, kind);
    proof {
        let s2 = *s;
        let tx = if res(&s0, ta) == Some(Typ::Var(x)) { ta } else { tb };
        let tt = if res(&s0, ta) == Some(Typ::Var(x)) { tb } else { ta };
        assert forall|sg: Subst|
            #![trigger respects(sg, &s1)]
            respects(sg, &s0) && unifies(sg, ta, tb) implies respects(sg, &s1) by {
            lemma_quot_row(sg, &s0, ta, tb, x, rw);
        }
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(&s0, &s1, fs, fs, sg, sg, s0.limit())]
            fin(&s0) && respects(sg, &s0) && unifies(sg, ta, tb) implies carries(
            &s0,
            &s1,
            fs,
            fs,
            sg,
            sg,
            s0.limit(),
        ) by {
            lemma_quot_row(sg, &s0, ta, tb, x, rw);
        }
        if r.plain {
            lemma_good_trans(&s0, &s1, &s2);
        }
        if r.plain && r.clean {
            assert forall|sf: Store, n: nat|
                #![trigger hyp(&sf, ea, n)]
                extends(&s2, &sf) && hyp(&sf, ea, n) implies eqv(&sf, ta, tb, n) && hyp(
                &sf,
                out.assumed(),
                n,
            ) by {
                lemma_extends_trans(&s1, &s2, &sf);
                assert(hyp(&sf, ea1, n));
            }
        }
        if r.plain && !r.unclaimed {
            assert forall|sg: Subst|
                #![trigger respects(sg, &s0)]
                respects(sg, &s0) && unifies(sg, ta, tb) implies exists|sg2: Subst|
                #[trigger] respects(sg2, &s2) && agree(sg, sg2, s0.limit()) by {
                assert(respects(sg, &s1));
                let sg2 = choose|sg2: Subst|
                    #[trigger] respects(sg2, &s2) && agree(sg, sg2, s1.limit());
                lemma_agree_trans(sg, sg2, sg2, s1.limit(), s1.limit(), s0.limit());
                lemma_agree_refl(sg2, s1.limit());
            }
        }
        if !r.unclaimed && r.refuted {
            assert forall|sg: Subst|
                #![trigger respects(sg, &s0)]
                respects(sg, &s0) implies !unifies(sg, ta, tb) by {
                if unifies(sg, ta, tb) {
                    assert(respects(sg, &s1));
                }
            }
        }
        if r.plain && r.clean {
            assert forall|sg: Subst|
                #![trigger respects(sg, &s2)]
                respects(sg, &s0) && unifies(sg, ta, tb) implies respects(sg, &s2) by {
                assert(respects(sg, &s1));
            }
            lemma_mg_float_out(&s0, &s1, &s2, ta, tb, tx, tt, x, typ_of(*t));
        }
    }
    r
}

/// `lemma_mg_float_bind` for every `fs` and `sg` that `bind_record`'s claim covers.
#[verifier::rlimit(200)]
pub(super) proof fn lemma_mg_float_out(
    s0: &Store,
    s1: &Store,
    s2: &Store,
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
        floated(s0, s1, x),
        tx == a && tt0 == b || tx == b && tt0 == a,
        typ_below(tt, s0.limit()),
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt0) == Some(tt),
        res(s1, tx) == Some(Typ::Var(x)),
        res(s1, tt0) == Some(tt),
        bnd_ok(s1, s2, Tgt::Ty(x), tt, Rw::Empty),
        lacks_grow(s1, s2),
        fin(s1) ==> fin(s2),
        forall|sg: Subst|
            #![trigger respects(sg, s2)]
            respects(sg, s0) && unifies(sg, a, b) ==> respects(sg, s2),
        forall|fs: Set<u32>, sg: Subst|
            #![trigger carries(s0, s1, fs, fs, sg, sg, s0.limit())]
            fin(s0) && respects(sg, s0) && unifies(sg, a, b) ==> carries(
                s0,
                s1,
                fs,
                fs,
                sg,
                sg,
                s0.limit(),
            ),
    ensures
        mg_out(s0, s2, a, b),
{
    reveal(mg_out);
    reveal(mg_call);
    reveal(mg_call_xf);
    assert forall|fs: Set<u32>, sg: Subst|
        #![trigger mg_pre(s0, fs, sg, a, b)]
        mg_pre(s0, fs, sg, a, b) implies mg_step(s0, s2, fs, sg, a, b) by {
        reveal(mg_pre);
        lemma_res_stuck(s0, tx, Typ::Var(x));
        lemma_res_of_stuck(s0, Typ::Var(x));
        lemma_full_res_eq(s0, tx, Typ::Var(x));
        lemma_full_leaf(s0, Typ::Var(x));
        assert(carries(s0, s1, fs, fs, sg, sg, s0.limit()));
        lemma_mg_float_bind(s0, s1, s2, fs, sg, a, b, tx, tt0, x, tt);
    }
    if xf_in(s0, a, b) {
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre_xf(s0, fs, sg, a, b)]
            mg_pre_xf(s0, fs, sg, a, b) implies mg_step(s0, s2, fs, sg, a, b) by {
            reveal(mg_pre_xf);
            lemma_res_stuck(s0, tx, Typ::Var(x));
            lemma_res_of_stuck(s0, Typ::Var(x));
            lemma_full_res_eq(s0, tx, Typ::Var(x));
            lemma_full_leaf(s0, Typ::Var(x));
            assert(carries(s0, s1, fs, fs, sg, sg, s0.limit()));
            lemma_mg_float_bind(s0, s1, s2, fs, sg, a, b, tx, tt0, x, tt);
        }
        lemma_res_stuck(s0, tt0, tt);
        lemma_res_of_stuck(s0, tt);
        lemma_full_res_eq(s0, tt0, tt);
        lemma_full_free(s0, tt);
        lemma_full_below(s0, tt, s0.limit());
        lemma_full_full(s0, s1, tt);
        lemma_xf_carry(s0, s1, full(s0, tt));
        lemma_res_stuck(s1, tt0, tt);
        lemma_res_of_stuck(s1, tt);
        lemma_full_res_eq(s1, tt0, tt);
        lemma_xf_keeps_bind(s1, s2, x, tt);
        lemma_xf_keeps_trans(s0, s1, s2);
    }
}

/// Binds the kinded variable `x` to a row of the given `kind`: each field
/// takes on the kinds of `x`, and `x` loses them. One the walk of its fields gives up on goes to
/// the old code.
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub(super) fn bind_fields<O: Outside>(
    s: &mut Store,
    out: &mut O,
    a: &Ty,
    b: &Ty,
    x: TypeVar,
    t: &Ty,
    row: &Row,
    k: Kinds,
    kind: RowKind,
) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
        typ_below(typ_of(*t), old(s).limit()),
        x < old(s).limit(),
        typ_of(*t) == row_typ(kind, rw_of(*row)),
        old(s).sort_at(x, u32::MAX) == k.sort(),
        occ_free(&*old(s), Tgt::Ty(x), typ_of(*t)),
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
        r.plain && r.clean ==> mg_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        r.plain && r.clean ==> bnd_ok(&*old(s), &*final(s), Tgt::Ty(x), typ_of(*t), Rw::Empty)
            && lacks_grow(&*old(s), &*final(s)),
        r.plain && r.clean ==> forall|sg: Subst|
            #![trigger respects(sg, &*final(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> respects(
                sg,
                &*final(s),
            ),
        k.fragment() ==> excused(r),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && r.plain ==> frag_store(&*final(s)),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    proof {
        lemma_agree_self();
    }
    let fits = match kind {
        RowKind::Variant => k.asks_only_eq(),
        RowKind::Record => k.fits_record(),
    };
    if !fits {
        let blocked = match kind {
            RowKind::Variant => k.refutes_eq_types(),
            RowKind::Record => k.refutes_record(),
        };
        proof {
            lemma_good_refl(&s0);
            if lacks_kept(&s0) {
                lemma_kept_same_rows(&s0, &*s);
            }
            if blocked {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(
                    sg,
                    typ_of(*a),
                    typ_of(*b),
                ) by {
                    if unifies(sg, typ_of(*a), typ_of(*b)) {
                        lemma_sort_unify_false(
                            sg,
                            &s0,
                            typ_of(*a),
                            typ_of(*b),
                            x,
                            typ_of(*t),
                        );
                    }
                }
            }
        }
        out.escape(s, a, b);
        let ghost gap = if blocked || !k.fragment() {
            Gap::None
        } else {
            Gap::Ordered
        };
        return Run { clean: false, plain: false, refuted: blocked, unclaimed: false, gap: Ghost(gap) };
    }
    if !check_row(s, k, x, row, OCCURS_DEPTH, false) {
        let held = row_blocks(s, k, row, OCCURS_DEPTH);
        proof {
            lemma_good_refl(&s0);
            if lacks_kept(&s0) {
                lemma_kept_same_rows(&s0, &*s);
            }
            if held {
                assert forall|sg: Subst| respects(sg, &s0) implies !unifies(
                    sg,
                    typ_of(*a),
                    typ_of(*b),
                ) by {
                    if unifies(sg, typ_of(*a), typ_of(*b)) {
                        lemma_row_blocks_false(
                            sg,
                            &s0,
                            typ_of(*a),
                            typ_of(*b),
                            x,
                            kind,
                            rw_of(*row),
                        );
                    }
                }
            }
        }
        out.escape(s, a, b);
        let ghost gap = if held {
            Gap::None
        } else {
            Gap::Open
        };
        return Run { clean: false, plain: false, refuted: held, unclaimed: false, gap: Ghost(gap) };
    }
    if !push_row(
        s,
        k,
        x,
        row,
        OCCURS_DEPTH,
    ) {
        proof {
            lemma_same_tables(&s0, &*s);
            if lacks_kept(&s0) {
                lemma_kept_same_rows(&s0, &*s);
            }
        }
        out.escape(s, a, b);
        return Run { clean: false, plain: false, refuted: false, unclaimed: false, gap: Ghost(Gap::Open) };
    }
    let ghost s_p = *s;
    let _kx = s.kinds_of(&x);
    let _taken = s.take_kinds(&x);
    let ghost s_k = *s;
    let bound_ty = Rc::new(copy_ty(t));
    out.binding(s, x, &bound_ty);
    s.bind_ty(x, bound_ty);
    out.note_bound(x);
    proof {
        if in_fragment(&s0, typ_of(*a), typ_of(*b)) {
            let tt = if res(&s0, typ_of(*a)) == Some(Typ::Var(x)) {
                typ_of(*b)
            } else {
                typ_of(*a)
            };
            lemma_res_no_rec(&s0, tt);
            lemma_frag_kinds(&s_p, &s_k);
            s.lemma_row_at_follows_row_subst(&s_k);
            lemma_frag_bind(&s_k, s, x, typ_of(*t));
        }
    }
    proof {
        let ta = typ_of(*a);
        let tb = typ_of(*b);
        let rw = rw_of(*row);
        let (fs, e) = choose|fs: Seq<Typ>, e: Rw|
            tail_end(e) && entries(&s_p, rw, fs, e) && pushed(
                &s0,
                &s_p,
                k.sort(),
                x,
                fs,
            ) && row_pushed(&s0, &s_p, k.sort(), e);
        lemma_fields_bound_shape(&s0, &s_p, &s_k, &*s, x, ta, tb, typ_of(*t), k, kind, rw, fs, e, _kx, _taken);
        lemma_fields_bound_good(&s0, &s_p, &s_k, &*s, x, ta, tb, typ_of(*t), k, kind, rw, fs, e, _kx, _taken);
        if fin(&s0) {
            lemma_fin_bind(&s0, s, Tgt::Ty(x), typ_of(*t), Rw::Empty);
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies #[trigger] respects(sg, s) by {
            lemma_fields_bound_respects(&s0, &s_p, &s_k, &*s, x, ta, tb, typ_of(*t), k, kind, rw, fs, e, _kx, _taken, sg);
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies exists|sg2: Subst|
            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
            assert(respects(sg, &*s));
        }
        lemma_fields_bound_claims(&s0, &s_p, &s_k, &*s, x, ta, tb, typ_of(*t), k, kind, rw, fs, e, _kx, _taken, ea);
    }
    Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
}

/// What `bind_fields` is called with: `x` is the kinded variable that one of `ta`, `tb` reads as,
/// the other reading as the row type `tr` of `rw`, which `x` does not occur in.
spec fn fields_pre(
    s0: &Store,
    x: u32,
    ta: Typ,
    tb: Typ,
    tr: Typ,
    k: Kinds,
    kind: RowKind,
    rw: Rw,
) -> bool {
    &&& s0.wf()
    &&& s0.now()
    &&& typ_below(ta, s0.limit())
    &&& typ_below(tb, s0.limit())
    &&& typ_below(tr, s0.limit())
    &&& x < s0.limit()
    &&& tr == row_typ(kind, rw)
    &&& s0.sort_at(x, u32::MAX) == k.sort()
    &&& k.sort() != Sort::Literal
    &&& (kind is Variant ==> k.sort() == Sort::Any || k.sort() == Sort::Eq)
    &&& occ_free(s0, Tgt::Ty(x), tr)
    &&& (res(s0, ta) == Some(Typ::Var(x)) && res(s0, tb) == Some(tr) || res(s0, tb) == Some(
        Typ::Var(x),
    ) && res(s0, ta) == Some(tr))
}

/// The chain of store calls `bind_fields` makes from `s0` to `s`: `push_row` gave the fields of
/// the row `rw` (the entries `fs` ending in `e`) the sort of `x`, `kinds_of` and `take_kinds` took
/// `x`'s kinds, and `bind_ty` bound `x` to `tr`.
spec fn fields_bound(
    s0: &Store,
    s_p: &Store,
    s_k: &Store,
    s: &Store,
    x: u32,
    ta: Typ,
    tb: Typ,
    tr: Typ,
    k: Kinds,
    kind: RowKind,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
    kx: Option<Kinds>,
    taken: Option<Kinds>,
) -> bool {
    &&& s_p.wf()
    &&& s_p.now()
    &&& s_p.limit() == s0.limit()
    &&& s_p.subst == s0.subst
    &&& s_p.row_subst == s0.row_subst
    &&& s_p.lacks == s0.lacks
    &&& s_p.sort_at(x, u32::MAX) == s0.sort_at(x, u32::MAX)
    &&& tail_end(e)
    &&& entries(s_p, rw, fs, e)
    &&& pushed(s0, s_p, k.sort(), x, fs)
    &&& row_pushed(s0, s_p, k.sort(), e)
    &&& s_p.self_defs == s0.self_defs
    &&& kx == s_p.kinds.reading_at(x, u32::MAX)
    &&& s_p.sort_at(x, u32::MAX) == opt_sort(kx)
    &&& s_k.wf()
    &&& s_k.limit() == s_p.limit()
    &&& taken is Some ==> s_k.sort_at(x, u32::MAX) == Sort::Any
    &&& taken is None ==> *s_k == *s_p
    &&& s_p.now() && s_p.kinds.reading_at(x, u32::MAX) is Some ==> taken is Some
    &&& forall|v: u32, h: Trail|
        h <= s_p.kinds.trail_pos() || v != x ==> s_k.sort_at(v, h) == s_p.sort_at(v, h)
    &&& s_k.subst == s_p.subst
    &&& s_k.row_subst == s_p.row_subst
    &&& s_k.row_kinds == s_p.row_kinds
    &&& s_k.lacks == s_p.lacks
    &&& s_k.now() == s_p.now()
    &&& s_k.self_defs == s_p.self_defs
    &&& forall|v: u32| #![trigger s_k.kinds.reading_at(v, u32::MAX)]
        s_k.kinds.reading_at(v, u32::MAX) is Some ==> s_k.kinds.reading_at(v, u32::MAX)
            == s_p.kinds.reading_at(v, u32::MAX)
    &&& s.wf()
    &&& s_k.subst.reading_at(x, u32::MAX) is None
    &&& s.typ_at(x, u32::MAX) == Some(tr)
    &&& forall|v: u32, h: Trail|
        h <= s_k.subst.trail_pos() || v != x ==> s.typ_at(v, h) == s_k.typ_at(v, h)
    &&& s.limit() == s_k.limit()
    &&& s.kinds == s_k.kinds
    &&& s.row_subst == s_k.row_subst
    &&& s.row_kinds == s_k.row_kinds
    &&& s.lacks == s_k.lacks
    &&& s.now() == s_k.now()
    &&& s.self_defs == s_k.self_defs
}

/// Binding `x` changes no row binding and no other variable's type, and only grows what the
/// variables lack (here, not at all), so `s` extends `s0` by the one binding of `x`.
proof fn lemma_fields_bound_shape(
    s0: &Store,
    s_p: &Store,
    s_k: &Store,
    s: &Store,
    x: u32,
    ta: Typ,
    tb: Typ,
    tr: Typ,
    k: Kinds,
    kind: RowKind,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
    kx: Option<Kinds>,
    taken: Option<Kinds>,
)
    requires
        fields_pre(s0, x, ta, tb, tr, k, kind, rw),
        fields_bound(s0, s_p, s_k, s, x, ta, tb, tr, k, kind, rw, fs, e, kx, taken),
    ensures
        entries(s0, rw, fs, e),
        forall|v: u32| v != x ==> #[trigger] bound(s, v) == bound(s0, v),
        forall|v: u32| #[trigger] rbound(s, v) == rbound(s0, v),
        bound(s0, x) is None,
        bound(s, x) == Some(tr),
        rebinds(s0, s, x),
        extends(s0, s),
        lacks_grow(s0, s),
        forall|v: u32, l: Seq<char>|
            #[trigger] s.lacks_at(v, u32::MAX, l) == s0.lacks_at(v, u32::MAX, l),
        s.limit() == s0.limit(),
        lacks_kept(s0) ==> lacks_kept(s),
        bnd_ok(s0, s, Tgt::Ty(x), tr, Rw::Empty),
{
    let var_first = res(s0, ta) == Some(Typ::Var(x));
    let tx = if var_first { ta } else { tb };
    lemma_same_tables(s0, s_p);
    lemma_entries_same(s_p, s0, rw, fs, e);
    s_k.lemma_typ_at_follows_subst(s0);
    s.lemma_row_at_follows_row_subst(s0);
    assert(s.row_kinds == s_p.row_kinds);
    assert forall|v: u32| #![trigger rbound(s, v)] rbound(s0, v) is Some implies rbound(
        s,
        v,
    ) == rbound(s0, v) by {}
    lemma_res_stuck(s0, tx, Typ::Var(x));
    assert forall|v: u32| #[trigger] rbound(s, v) == rbound(s0, v) by {}
    assert(rebinds(s0, s, x));
    lemma_rebinds_grows(s0, s, x);
    lemma_lacks_same_grow(s0, s);
    s0.lemma_lacks_at_follows_lacks(s);
    if lacks_kept(s0) {
        lemma_kept_same_rows(s0, s);
    }
}

/// Only `x` changes sort among the type variables, and no row variable does: the fields took
/// their sorts in `push_row`, and `take_kinds` and `bind_ty` moved only `x`.
proof fn lemma_fields_bound_sorts(
    s0: &Store,
    s_p: &Store,
    s_k: &Store,
    s: &Store,
    x: u32,
    ta: Typ,
    tb: Typ,
    tr: Typ,
    k: Kinds,
    kind: RowKind,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
    kx: Option<Kinds>,
    taken: Option<Kinds>,
)
    requires
        fields_pre(s0, x, ta, tb, tr, k, kind, rw),
        fields_bound(s0, s_p, s_k, s, x, ta, tb, tr, k, kind, rw, fs, e, kx, taken),
    ensures
        forall|v: u32| v != x ==> #[trigger] s.sort_at(v, u32::MAX) == s_p.sort_at(v, u32::MAX),
        s.sort_at(x, u32::MAX) == Sort::Any,
        forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
            s.row_sort_at(v, u32::MAX) == s_p.row_sort_at(v, u32::MAX),
{
    assert forall|v: u32| v != x implies #[trigger] s.sort_at(v, u32::MAX) == s_p.sort_at(
        v,
        u32::MAX,
    ) by {
        s_k.lemma_sorts_follow_kinds(s, v, u32::MAX);
    }
    assert(s_k.sort_at(x, u32::MAX) == Sort::Any) by {
        if taken is None {
            assert(kx is None);
        }
    }
    s_k.lemma_sorts_follow_kinds(s, x, u32::MAX);
    assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
        s.row_sort_at(v, u32::MAX) == s_p.row_sort_at(v, u32::MAX) by {
        s_p.lemma_row_sorts_follow_row_kinds(s, v, u32::MAX);
    }
}

/// Binding `x` to the row type is `good`: the fields satisfy the sort `x` had, so the record does.
proof fn lemma_fields_bound_good(
    s0: &Store,
    s_p: &Store,
    s_k: &Store,
    s: &Store,
    x: u32,
    ta: Typ,
    tb: Typ,
    tr: Typ,
    k: Kinds,
    kind: RowKind,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
    kx: Option<Kinds>,
    taken: Option<Kinds>,
)
    requires
        fields_pre(s0, x, ta, tb, tr, k, kind, rw),
        fields_bound(s0, s_p, s_k, s, x, ta, tb, tr, k, kind, rw, fs, e, kx, taken),
    ensures
        good(s0, s),
{
    let ks = s0.sort_at(x, u32::MAX);
    let var_first = res(s0, ta) == Some(Typ::Var(x));
    let tt = if var_first { tb } else { ta };
    lemma_fields_bound_shape(s0, s_p, s_k, s, x, ta, tb, tr, k, kind, rw, fs, e, kx, taken);
    lemma_fields_bound_sorts(s0, s_p, s_k, s, x, ta, tb, tr, k, kind, rw, fs, e, kx, taken);
    lemma_same_tables(s0, s_p);
    lemma_res_stuck(s0, tt, tr);
    assert forall|v: u32| #[trigger] bound(s_p, v) == bound(s0, v) by {}
    lemma_fields_after(s_p, s, ks, x, fs);
    lemma_entries_same(s_p, s, rw, fs, e);
    assert forall|v: u32| #![trigger rbound(s, v)]
        rbound(s, v) is None implies finer(
        s.row_sort_at(v, u32::MAX),
        s0.row_sort_at(v, u32::MAX),
    ) by {}
    lemma_ssat_record(s, ks, kind, rw, fs, e);
    lemma_good_of_rec(s0, s, x, tr);
}

/// A substitution that respects `s0` and unifies the two sides respects `s`: it gives `x` the row
/// type, the fields the sorts they took, and the row what it bound.
proof fn lemma_fields_bound_respects(
    s0: &Store,
    s_p: &Store,
    s_k: &Store,
    s: &Store,
    x: u32,
    ta: Typ,
    tb: Typ,
    tr: Typ,
    k: Kinds,
    kind: RowKind,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
    kx: Option<Kinds>,
    taken: Option<Kinds>,
    sg: Subst,
)
    requires
        fields_pre(s0, x, ta, tb, tr, k, kind, rw),
        fields_bound(s0, s_p, s_k, s, x, ta, tb, tr, k, kind, rw, fs, e, kx, taken),
        respects(sg, s0),
        unifies(sg, ta, tb),
    ensures
        respects(sg, s),
{
    let var_first = res(s0, ta) == Some(Typ::Var(x));
    let tx = if var_first { ta } else { tb };
    let tt = if var_first { tb } else { ta };
    lemma_fields_bound_shape(s0, s_p, s_k, s, x, ta, tb, tr, k, kind, rw, fs, e, kx, taken);
    lemma_fields_bound_sorts(s0, s_p, s_k, s, x, ta, tb, tr, k, kind, rw, fs, e, kx, taken);
    lemma_same_tables(s0, s_p);
    lemma_unify_var(sg, s0, ta, tb, tx, tt, x, tr, var_first);
    assert(apply(sg, tr) == row_typ(kind, apply_rw(sg, rw)));
    lemma_sorted_pushed(sg, s0, s_p, x, kind, rw, fs, e);
    assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        exists|t: Typ| kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()) by {
        if v == x {
            lemma_kall_refl((sg.ty)(v));
            lemma_sat_any(sg, (sg.ty)(v), Seq::empty());
        } else {
            assert(s.sort_at(v, u32::MAX) == s_p.sort_at(v, u32::MAX));
        }
    }
    assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
        exists|r: Rw|
            kr_all((sg.row)(v), r) && rsat_b(sg, s.row_sort_at(v, u32::MAX), r, Seq::empty()) by {
        s_p.lemma_row_sorts_follow_row_kinds(s, v, u32::MAX);
    }
    lemma_respects_rwf(sg, s0, s);
    assert forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
        bound(s, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
        if v != x {
            assert(bound(s, v) == bound(s0, v));
        }
    }
    assert forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
        rbound(s, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
        assert(rbound(s, v) == rbound(s0, v));
    }
    assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
        s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
        lemma_rl_mono(s0, s, (sg.row)(v), l);
    }
}

/// Binding `x` to the row type is sound for the two sides, and the most general unifier of them.
proof fn lemma_fields_bound_claims(
    s0: &Store,
    s_p: &Store,
    s_k: &Store,
    s: &Store,
    x: u32,
    ta: Typ,
    tb: Typ,
    tr: Typ,
    k: Kinds,
    kind: RowKind,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
    kx: Option<Kinds>,
    taken: Option<Kinds>,
    ea: Set<(Typ, Typ)>,
)
    requires
        fields_pre(s0, x, ta, tb, tr, k, kind, rw),
        fields_bound(s0, s_p, s_k, s, x, ta, tb, tr, k, kind, rw, fs, e, kx, taken),
        fin(s0) ==> fin(s),
        forall|sg: Subst|
            #![trigger respects(sg, s0)]
            respects(sg, s0) && unifies(sg, ta, tb) ==> respects(sg, s),
    ensures
        gives(s, ea, ea, ta, tb),
        mg_out(s0, s, ta, tb),
{
    let var_first = res(s0, ta) == Some(Typ::Var(x));
    let tx = if var_first { ta } else { tb };
    let tt = if var_first { tb } else { ta };
    lemma_fields_bound_shape(s0, s_p, s_k, s, x, ta, tb, tr, k, kind, rw, fs, e, kx, taken);
    lemma_res_stuck(s0, tx, Typ::Var(x));
    lemma_bind_sound(s0, s, tx, tt, x, tr);
    if !var_first {
        lemma_sound_sym(s, tx, tt);
    }
    lemma_gives_of_sound(s, ea, ta, tb);
    lemma_res_stuck(s0, tt, tr);
    lemma_mg_bind_arm(s0, s, ta, tb, tx, tt, x, tr);
}

/// Binds `x` to `t`, which carries no kinds a record would need, once `x` is known not to occur
/// in `t`: `x`'s kinds pass to `t`, or the pair goes to the old code when they cannot.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
pub(super) fn bind_var<O: Outside>(s: &mut Store, out: &mut O, a: &Ty, b: &Ty, x: TypeVar, t: &Ty) -> (r: Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
        typ_below(typ_of(*t), old(s).limit()),
        x < old(s).limit(),
        occ_free(&*old(s), Tgt::Ty(x), typ_of(*t)),
        res(&*old(s), typ_of(*a)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*b)) == Some(
            typ_of(*t),
        ) || res(&*old(s), typ_of(*b)) == Some(Typ::Var(x)) && res(&*old(s), typ_of(*a)) == Some(
            typ_of(*t),
        ),
        bind_only(&*old(s), x, typ_of(*t)),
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
        r.plain && r.clean ==> mg_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        *t == Ty::Float && float_ok(&*old(s), x) ==> r.plain && r.clean && !r.unclaimed,
        r.plain && r.clean ==> bnd_ok(&*old(s), &*final(s), Tgt::Ty(x), typ_of(*t), Rw::Empty)
            && lacks_grow(&*old(s), &*final(s)) && kind_step(
            &*old(s),
            &*final(s),
            x,
            ty_var(*t),
        ),
        r.plain && r.clean ==> forall|sg: Subst|
            #![trigger respects(sg, &*final(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> respects(
                sg,
                &*final(s),
            ),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> excused(r),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) && r.plain ==> frag_store(&*final(s)),
        in_fragment(&*old(s), typ_of(*a), typ_of(*b)) ==> r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (ta, tb) = (typ_of(*a), typ_of(*b));
    let ghost x_first = res(&s0, ta) == Some(Typ::Var(x)) && res(&s0, tb) == Some(typ_of(*t));
    let ghost (tx, tt) = if x_first { (ta, tb) } else { (tb, ta) };
    proof {
        lemma_agree_self();
    }
    if !push_kinds(s, x, t) {
        let blocked = kinds_block(s, &x, t);
        proof {
            assert(res(&s0, tx) == Some(Typ::Var(x)));
            assert(res(&s0, tt) == Some(typ_of(*t)));
            assert(tx == typ_of(*a) || tx == typ_of(*b));
            assert(tt == typ_of(*a) || tt == typ_of(*b));
            assert(*s == s0);
            if blocked {
                lemma_bind_var_blocked(&s0, typ_of(*a), typ_of(*b), x, typ_of(*t));
            }
        }
        out.escape(s, a, b);
        let ghost kx = s0.kinds.reading_at(x, u32::MAX);
        let ghost outside = !frag_kinds(&s0, x) || (ty_var(*t) is Some && !frag_kinds(
            &s0,
            ty_var(*t)->Some_0,
        ));
        let ghost gap = if blocked || outside {
            Gap::None
        } else if kx is Some && ordered_refuses_ty(kx->Some_0, typ_of(*t)) {
            Gap::Ordered
        } else {
            Gap::Left
        };
        proof {
            if gap == Gap::Left && in_fragment(&s0, ta, tb) {
                lemma_bind_var_refused_in_fragment(&s0, ta, tb, tx, tt, x, typ_of(*t));
            }
        }
        return Run { clean: false, plain: false, refuted: blocked, unclaimed: false, gap: Ghost(gap) };
    }
    let ghost ytgt: Option<u32> = ty_var(*t);
    proof {
        assert(s.subst == s0.subst);
        assert(s.row_subst == s0.row_subst);
        assert(s.lacks == s0.lacks);
    }
    let ghost s_k = *s;
    let bound_ty = Rc::new(copy_ty(t));
    out.binding(s, x, &bound_ty);
    s.bind_ty(x, bound_ty);
    out.note_bound(x);
    proof {
        if in_fragment(&s0, ta, tb) {
            lemma_res_no_rec(&s0, tt);
            s.lemma_row_at_follows_row_subst(&s_k);
            lemma_frag_bind(&s_k, s, x, typ_of(*t));
        }
    }
    proof {
        lemma_bind_var_store(&s0, &s_k, s, ea, ta, tb, tx, tt, x, typ_of(*t), ytgt);
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies #[trigger] respects(sg, s) by {
            lemma_bind_var_respects(sg, &s0, s, ta, tb, tx, tt, x, typ_of(*t), ytgt);
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies exists|sg2: Subst|
            #[trigger] respects(sg2, &*s) && agree(sg, sg2, s0.limit()) by {
            assert(respects(sg, &*s));
        }
        lemma_mg_bind_arm(&s0, s, ta, tb, tx, tt, x, typ_of(*t));
    }
    Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
}

/// A kind that blocks `t` leaves no substitution that unifies a variable `x` of that kind with
/// it.
proof fn lemma_bind_var_blocked(s0: &Store, a: Typ, b: Typ, x: u32, t: Typ)
    requires
        sort_blocks(s0.sort_at(x, u32::MAX), t),
        res(s0, a) == Some(Typ::Var(x)) && res(s0, b) == Some(t) || res(s0, b) == Some(
            Typ::Var(x),
        ) && res(s0, a) == Some(t),
    ensures
        forall|sg: Subst| respects(sg, s0) ==> !unifies(sg, a, b),
{
    assert forall|sg: Subst| respects(sg, s0) implies !unifies(sg, a, b) by {
        if unifies(sg, a, b) {
            lemma_sort_unify_false(sg, s0, a, b, x, t);
        }
    }
}

/// Inside the fragment, a bind that `push_kinds` refused for a reason neither the kind nor the
/// ordered kind accounts for cannot happen: the refusal is `push_refused`, which is one of them.
proof fn lemma_bind_var_refused_in_fragment(
    s0: &Store,
    ta: Typ,
    tb: Typ,
    tx: Typ,
    tt: Typ,
    x: u32,
    t: Typ,
)
    requires
        s0.wf(),
        typ_below(t, s0.limit()),
        occ_free(s0, Tgt::Ty(x), t),
        bind_only(s0, x, t),
        in_fragment(s0, ta, tb),
        tx == ta && tt == tb || tx == tb && tt == ta,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt) == Some(t),
        push_refused(s0, x, t),
        !kind_blocks(s0.kinds.reading_at(x, u32::MAX), t),
        !(s0.kinds.reading_at(x, u32::MAX) is Some && ordered_refuses_ty(
            s0.kinds.reading_at(x, u32::MAX)->Some_0,
            t,
        )),
    ensures
        false,
{
    lemma_res_no_rec(s0, tt);
    lemma_res_stuck(s0, tx, Typ::Var(x));
    lemma_res_of_stuck(s0, Typ::Var(x));
    assert(reads(s0, t, t, 0nat));
    if t == Typ::Var(x) {
        assert(leaf_free(t, Tgt::Ty(x)));
    }
}

/// What `push_kinds` and `bind_ty` did to the store: `s_k` is `s0` with the kinds `x` and the
/// variable `y` (if `t` is one) now share, and `s` is `s_k` with `x` bound to `t`.
spec fn var_bound(s0: &Store, s_k: &Store, s: &Store, x: u32, t: Typ, y: Option<u32>) -> bool {
    &&& s_k.wf()
    &&& s_k.limit() == s0.limit()
    &&& s_k.subst == s0.subst
    &&& s_k.row_subst == s0.row_subst
    &&& s_k.lacks == s0.lacks
    &&& kind_step(s0, s_k, x, y)
    &&& s.wf()
    &&& s.limit() == s_k.limit()
    &&& s.kinds == s_k.kinds
    &&& s.row_subst == s_k.row_subst
    &&& s.row_kinds == s_k.row_kinds
    &&& s.lacks == s_k.lacks
    &&& s.self_defs == s_k.self_defs
    &&& s_k.subst.reading_at(x, u32::MAX) is None
    &&& s.typ_at(x, u32::MAX) == Some(t)
    &&& forall|v: u32, h: Trail|
        h <= s_k.subst.trail_pos() || v != x ==> s.typ_at(v, h) == s_k.typ_at(v, h)
    &&& match y {
        Some(w) => t == Typ::Var(w),
        None => true,
    }
}

/// The store after `bind_var`'s bind: it only grows, keeps the lacks and the row bindings,
/// satisfies the sorts, and gives `ta` and `tb` as sound.
proof fn lemma_bind_var_store(
    s0: &Store,
    s_k: &Store,
    s: &Store,
    ea: Set<(Typ, Typ)>,
    ta: Typ,
    tb: Typ,
    tx: Typ,
    tt: Typ,
    x: u32,
    t: Typ,
    y: Option<u32>,
)
    requires
        s0.wf(),
        var_bound(s0, s_k, s, x, t, y),
        tx == ta && tt == tb || tx == tb && tt == ta,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt) == Some(t),
        occ_free(s0, Tgt::Ty(x), t),
        match y {
            Some(w) => true,
            None => s0.sort_at(x, u32::MAX) == Sort::Any || leaf_ok(s0.sort_at(x, u32::MAX), t),
        },
    ensures
        extends(s0, s),
        rebinds(s0, s, x),
        lacks_grow(s0, s),
        kind_step(s0, s, x, y),
        s.limit() == s0.limit(),
        s.lacks == s0.lacks,
        good(s0, s),
        gives(s, ea, ea, ta, tb),
        bnd_ok(s0, s, Tgt::Ty(x), t, Rw::Empty),
        lacks_kept(s0) ==> lacks_kept(s),
        fin(s0) ==> fin(s),
{
    s_k.lemma_typ_at_follows_subst(s0);
    s.lemma_row_at_follows_row_subst(s0);
    assert forall|v: u32| #![trigger rbound(s, v)] rbound(s0, v) is Some implies rbound(
        s,
        v,
    ) == rbound(s0, v) by {}
    lemma_bind_sound(s0, s, tx, tt, x, t);
    if tx != ta || tt != tb {
        lemma_sound_sym(s, tx, tt);
    }
    lemma_gives_of_sound(s, ea, ta, tb);
    assert forall|v: u32| #[trigger] rbound(s, v) == rbound(s0, v) by {}
    assert(rebinds(s0, s, x));
    lemma_rebinds_grows(s0, s, x);
    lemma_lacks_same_grow(s0, s);
    s0.lemma_lacks_at_follows_lacks(s);
    if lacks_kept(s0) {
        lemma_kept_same_rows(s0, s);
    }
    lemma_kind_step_keeps(s0, s_k, s, x, y);
    lemma_res_stuck(s0, tt, t);
    lemma_ssat_step(s0, s, x, y, t);
    lemma_good_of_step(s0, s, x, y, t);
    if fin(s0) {
        lemma_fin_bind(s0, s, Tgt::Ty(x), t, Rw::Empty);
    }
}

/// A substitution that respects the store before `bind_var` and unifies the pair respects the
/// store after: `x` and `t` have related images, the kinds step keeps the sorts, and the lacks
/// only grew.
proof fn lemma_bind_var_respects(
    sg: Subst,
    s0: &Store,
    s: &Store,
    ta: Typ,
    tb: Typ,
    tx: Typ,
    tt: Typ,
    x: u32,
    t: Typ,
    y: Option<u32>,
)
    requires
        respects(sg, s0),
        unifies(sg, ta, tb),
        tx == ta && tt == tb || tx == tb && tt == ta,
        res(s0, tx) == Some(Typ::Var(x)),
        res(s0, tt) == Some(t),
        rebinds(s0, s, x),
        lacks_grow(s0, s),
        s.lacks == s0.lacks,
        kind_step(s0, s, x, y),
        bound(s, x) == Some(t),
        match y {
            Some(w) => t == Typ::Var(w),
            None => true,
        },
    ensures
        respects(sg, s),
{
    lemma_unify_var(sg, s0, ta, tb, tx, tt, x, t, tx == ta && tt == tb);
    if let Some(w) = y {
        assert(apply(sg, Typ::Var(w)) == (sg.ty)(w));
        lemma_kall_sym((sg.ty)(x), (sg.ty)(w));
    }
    s0.lemma_lacks_at_follows_lacks(s);
    lemma_sorted_step(sg, s0, s, x, y);
    lemma_respects_rwf(sg, s0, s);
    assert forall|v: u32, u: Typ| #![trigger bound(s, v), apply(sg, u)]
        bound(s, v) == Some(u) implies kall((sg.ty)(v), apply(sg, u)) by {
        if v != x {
            assert(bound(s, v) == bound(s0, v));
        }
    }
    assert forall|v: u32, u: Rw| #![trigger rbound(s, v), apply_rw(sg, u)]
        rbound(s, v) == Some(u) implies kr_all((sg.row)(v), apply_rw(sg, u)) by {
        assert(rbound(s, v) == rbound(s0, v));
    }
    assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
        s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
        lemma_rl_mono(s0, s, (sg.row)(v), l);
    }
}

/// `Literal` and `Quot` are satisfied together only by `Float`: an image related to a type of
/// each sort is related to `Float`.
pub(super) proof fn lemma_literal_quot_float(sg: Subst, u: Typ, tl: Typ, tq: Typ)
    requires
        kall(u, tl),
        kall(u, tq),
        sat_b(sg, Sort::Literal, tl, Seq::empty()),
        sat_b(sg, Sort::Quot, tq, Seq::empty()),
    ensures
        kall(u, Typ::Float),
{
    lemma_kall_sym(u, tl);
    lemma_kall_trans(tl, u, tq);
    if tl != tq {
        lemma_kall_clash(tl, tq);
    }
}

/// A substitution that respects the store and unifies a `Quot` variable `q` with a `Literal`
/// variable `l` gives both an image related to `Float`.
pub(super) proof fn lemma_join_float(sg: Subst, s0: &Store, a: Typ, b: Typ, q: u32, l: u32)
    requires
        respects(sg, s0),
        unifies(sg, a, b),
        res(s0, a) == Some(Typ::Var(q)) && res(s0, b) == Some(Typ::Var(l)) || res(s0, a) == Some(
            Typ::Var(l),
        ) && res(s0, b) == Some(Typ::Var(q)),
        s0.sort_at(q, u32::MAX) == Sort::Quot,
        s0.sort_at(l, u32::MAX) == Sort::Literal,
    ensures
        kall((sg.ty)(q), Typ::Float),
        kall((sg.ty)(l), Typ::Float),
{
    let (tq0, tl0) = if res(s0, a) == Some(Typ::Var(q)) && res(s0, b) == Some(Typ::Var(l)) {
        (a, b)
    } else {
        (b, a)
    };
    lemma_apply_res(sg, s0, tq0, Typ::Var(q));
    lemma_apply_res(sg, s0, tl0, Typ::Var(l));
    assert(kall(apply(sg, tq0), apply(sg, tl0))) by {
        if tq0 != a {
            lemma_kall_sym(apply(sg, a), apply(sg, b));
        }
    }
    lemma_kall_sym(apply(sg, tq0), (sg.ty)(q));
    lemma_kall_trans((sg.ty)(q), apply(sg, tq0), apply(sg, tl0));
    lemma_kall_trans((sg.ty)(q), apply(sg, tl0), (sg.ty)(l));
    assert(s0.sort_at(q, u32::MAX) == Sort::Quot);
    assert(s0.sort_at(l, u32::MAX) == Sort::Literal);
    let tq = choose|t: Typ|
        kall((sg.ty)(q), t) && sat_b(sg, s0.sort_at(q, u32::MAX), t, Seq::empty());
    let tl = choose|t: Typ|
        kall((sg.ty)(l), t) && sat_b(sg, s0.sort_at(l, u32::MAX), t, Seq::empty());
    lemma_kall_trans((sg.ty)(q), (sg.ty)(l), tl);
    lemma_literal_quot_float(sg, (sg.ty)(q), tl, tq);
    lemma_kall_sym((sg.ty)(q), (sg.ty)(l));
    lemma_kall_trans((sg.ty)(l), (sg.ty)(q), Typ::Float);
}

/// Step 2 of `bind_join`: `sg` is its own witness, and carries across both binds.
pub(super) proof fn lemma_mg_join_step(
    s0: &Store,
    s1: &Store,
    s2: &Store,
    fs: Set<u32>,
    sg: Subst,
    a: Typ,
    b: Typ,
    q: u32,
    l: u32,
)
    requires
        s1.wf(),
        fin(s0),
        fin(s1),
        fin(s2),
        s0.limit() <= s1.limit(),
        res(s0, a) == Some(Typ::Var(q)) && res(s0, b) == Some(Typ::Var(l)) || res(s0, a) == Some(
            Typ::Var(l),
        ) && res(s0, b) == Some(Typ::Var(q)),
        flag_disc(s0, fs, a, b),
        bnd_ok(s0, s1, Tgt::Ty(q), Typ::Float, Rw::Empty),
        bnd_ok(s1, s2, Tgt::Ty(l), Typ::Float, Rw::Empty),
        lacks_grow(s0, s1),
        lacks_grow(s1, s2),
        respects(sg, s1),
        respects(sg, s2),
    ensures
        mg_step(s0, s2, fs, sg, a, b),
{
    reveal(mg_step);
    lemma_res_stuck(s0, a, res(s0, a)->Some_0);
    lemma_res_stuck(s0, b, res(s0, b)->Some_0);
    lemma_res_of_stuck(s0, Typ::Var(q));
    lemma_res_of_stuck(s0, Typ::Var(l));
    lemma_full_res_eq(s0, a, res(s0, a)->Some_0);
    lemma_full_res_eq(s0, b, res(s0, b)->Some_0);
    lemma_full_leaf(s0, Typ::Var(q));
    lemma_full_leaf(s0, Typ::Var(l));
    assert(!fs.contains(q) && !fs.contains(l));
    lemma_full_leaf(s0, Typ::Float);
    lemma_full_leaf(s1, Typ::Float);
    lemma_carries_bind(s0, s1, fs, sg, s0.limit(), q, Typ::Float);
    lemma_carries_bind(s1, s2, fs, sg, s1.limit(), l, Typ::Float);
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

/// The `Quot` and the `Literal` variable, in that order, when `x` and the variable `t` meet at
/// `Float`.
pub(super) fn float_join(s: &Store, x: TypeVar, t: &Ty) -> (r: Option<(TypeVar, TypeVar)>)
    requires
        s.wf(),
        s.now(),
    ensures
        match r {
            Some((q, l)) => {
                &&& q != l
                &&& q == x && *t == Ty::Var(l) || l == x && *t == Ty::Var(q)
                &&& float_ok(s, q)
                &&& s.sort_at(q, u32::MAX) == Sort::Quot
                &&& s.sort_at(l, u32::MAX) == Sort::Literal
            },
            None => no_float_meet(s, x, typ_of(*t)),
        },
{
    match (t, s.kinds_of(&x)) {
        (Ty::Var(y), Some(k)) if *y != x && k.meet_at_float(s.kinds_of(y)) => {
            if k.has_literal_sort() {
                Some((*y, x))
            } else {
                Some((x, *y))
            }
        },
        _ => None,
    }
}

/// Binds a `Quot` variable `q` and a `Literal` variable `l`, which `a` and `b` read as, to
/// `Float`, the one type that satisfies both sorts. `q` goes first: the sort `Literal` that `l`
/// still has afterwards is what shows its kinds accept `Float`.
#[verifier::rlimit(1000)]
#[verifier::spinoff_prover]
#[allow(unused_variables)]
pub(super) fn bind_join<O: Outside>(s: &mut Store, out: &mut O, a: &Ty, b: &Ty, q: TypeVar, l: TypeVar) -> (r:
    Run)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*a), old(s).limit()),
        typ_below(typ_of(*b), old(s).limit()),
        q < old(s).limit(),
        l < old(s).limit(),
        q != l,
        res(&*old(s), typ_of(*a)) == Some(Typ::Var(q)) && res(&*old(s), typ_of(*b)) == Some(
            Typ::Var(l),
        ) || res(&*old(s), typ_of(*a)) == Some(Typ::Var(l)) && res(&*old(s), typ_of(*b)) == Some(
            Typ::Var(q),
        ),
        float_ok(&*old(s), q),
        old(s).sort_at(q, u32::MAX) == Sort::Quot,
        old(s).sort_at(l, u32::MAX) == Sort::Literal,
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() >= old(s).limit(),
        r.plain && r.clean && !r.unclaimed && !r.refuted,
        good(&*old(s), &*final(s)),
        gives(&*final(s), old(out).assumed(), final(out).assumed(), typ_of(*a), typ_of(*b)),
        forall|sg: Subst|
            #![trigger respects(sg, &*old(s))]
            respects(sg, &*old(s)) && unifies(sg, typ_of(*a), typ_of(*b)) ==> exists|sg2: Subst|
                #[trigger] respects(sg2, &*final(s)) && agree(sg, sg2, old(s).limit()),
        lacks_kept(&*old(s)) ==> lacks_kept(&*final(s)),
        fin(&*old(s)) ==> fin(&*final(s)),
        mg_out(&*old(s), &*final(s), typ_of(*a), typ_of(*b)),
        excused(r),
        frag_store(&*old(s)) && r.plain ==> frag_store(&*final(s)),
        r.gap@ != Gap::Left,
{
    let ghost s0 = *s;
    let ghost ea = out.assumed();
    let ghost (ta, tb) = (typ_of(*a), typ_of(*b));
    proof {
        lemma_agree_self();
        lemma_res_stuck(&s0, ta, res(&s0, ta)->Some_0);
        lemma_res_stuck(&s0, tb, res(&s0, tb)->Some_0);
        lemma_res_of_stuck(&s0, Typ::Var(q));
        lemma_res_of_stuck(&s0, Typ::Float);
        lemma_occ_free_const(&s0, Tgt::Ty(q), Typ::Float);
    }
    let vq = Ty::Var(q);
    let vl = Ty::Var(l);
    let r1 = bind_var(s, out, &vq, &Ty::Float, q, &Ty::Float);
    let ghost s1 = *s;
    let ghost ea1 = out.assumed();
    proof {
        assert(bound(&s1, l) is None);
        assert(finer(s1.sort_at(l, u32::MAX), s0.sort_at(l, u32::MAX)));
        s1.lemma_literal_not_app(l);
        lemma_res_of_stuck(&s1, Typ::Var(l));
        lemma_res_of_stuck(&s1, Typ::Float);
        lemma_occ_free_const(&s1, Tgt::Ty(l), Typ::Float);
    }
    let r2 = bind_var(s, out, &vl, &Ty::Float, l, &Ty::Float);
    proof {
        let s2 = *s;
        let ea2 = out.assumed();
        lemma_good_trans(&s0, &s1, &s2);
        lemma_extends_trans(&s0, &s1, &s2);
        assert(bound(&s2, q) == Some(Typ::Float));
        assert(bound(&s2, l) == Some(Typ::Float));
        lemma_res_of_stuck(&s2, Typ::Float);
        lemma_res_step(&s2, q, Typ::Float);
        lemma_res_step(&s2, l, Typ::Float);
        lemma_res_ext(&s0, &s2, ta, res(&s0, ta)->Some_0);
        lemma_res_ext(&s0, &s2, tb, res(&s0, tb)->Some_0);
        lemma_sound_of_res_eq(&s2, ta, tb);
        assert forall|sf: Store, n: nat|
            #![trigger hyp(&sf, ea, n)]
            extends(&s2, &sf) && hyp(&sf, ea, n) implies eqv(&sf, ta, tb, n) && hyp(
            &sf,
            ea2,
            n,
        ) by {
            lemma_eqv_ext(&s2, &sf, ta, tb, n);
            lemma_extends_trans(&s1, &s2, &sf);
            assert(hyp(&sf, ea1, n));
        }
        assert forall|sg: Subst|
            respects(sg, &s0) && unifies(sg, ta, tb) implies #[trigger] respects(sg, &s2) by {
            lemma_join_float(sg, &s0, ta, tb, q, l);
            assert(respects(sg, &s1));
        }
        assert forall|sg: Subst|
            #![trigger respects(sg, &s0)]
            respects(sg, &s0) && unifies(sg, ta, tb) implies exists|sg2: Subst|
                #[trigger] respects(sg2, &s2) && agree(sg, sg2, s0.limit()) by {
            assert(respects(sg, &s2));
        }
        reveal(mg_out);
        reveal(mg_call);
        reveal(mg_call_xf);
        assert forall|fs: Set<u32>, sg: Subst|
            #![trigger mg_pre(&s0, fs, sg, ta, tb)]
            mg_pre(&s0, fs, sg, ta, tb) implies mg_step(&s0, &s2, fs, sg, ta, tb) by {
            reveal(mg_pre);
            assert(respects(sg, &s2));
            lemma_join_float(sg, &s0, ta, tb, q, l);
            assert(respects(sg, &s1));
            lemma_mg_join_step(&s0, &s1, &s2, fs, sg, ta, tb, q, l);
        }
        if xf_in(&s0, ta, tb) {
            assert forall|fs: Set<u32>, sg: Subst|
                #![trigger mg_pre_xf(&s0, fs, sg, ta, tb)]
                mg_pre_xf(&s0, fs, sg, ta, tb) implies mg_step(&s0, &s2, fs, sg, ta, tb) by {
                reveal(mg_pre_xf);
                assert(respects(sg, &s2));
                lemma_join_float(sg, &s0, ta, tb, q, l);
                assert(respects(sg, &s1));
                lemma_mg_join_step(&s0, &s1, &s2, fs, sg, ta, tb, q, l);
            }
            lemma_full_leaf(&s0, Typ::Float);
            lemma_full_leaf(&s1, Typ::Float);
            lemma_xf_keeps_bind(&s0, &s1, q, Typ::Float);
            lemma_xf_keeps_bind(&s1, &s2, l, Typ::Float);
            lemma_xf_keeps_trans(&s0, &s1, &s2);
        }
    }
    Run { clean: true, plain: true, refuted: false, unclaimed: false, gap: Ghost(Gap::None) }
}

} // verus!
