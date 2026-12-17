//! Row-variable lacks: where the labels a row variable lacks end up when it is bound to a row,
//! and whether a row lacks a label.

use super::*;
use vstd::prelude::*;

verus! {

pub(super) proof fn lemma_lacks_same_grow(a: &Store, b: &Store)
    requires
        a.lacks == b.lacks,
    ensures
        lacks_grow(a, b),
{
    a.lemma_lacks_at_follows_lacks(b);
}

/// Where the labels a row variable lacks end up when it is bound to a row.
pub enum Lack {
    /// A label the variable lacks shows on the row's spine,
    /// or the walk spent its budget: the rest of the unifier sees to the pair.
    Hit,
    /// A label the variable lacks shows on the row's spine as an extension, so no substitution
    /// that respects the store makes the variable the row.
    Clash,
    /// The row ends in `Empty`.
    Closed,
    /// The row ends in this unbound row variable.
    Tail(TypeVar),
}

/// A substitution that respects the store and lacks what `r` (substituted) lacks also lacks it
/// at the variable `u`: `u` ends the spine of `r`.
pub open spec fn tail_goal(s: &Store, r: Rw, u: u32) -> bool {
    forall|sg: Subst, l: Seq<char>|
        #![trigger rl(s, apply_rw(sg, r), l)]
        respects(sg, s) && rl(s, apply_rw(sg, r), l) ==> rl(s, (sg.row)(u), l)
}

/// Walks the spine of `row` through the row substitution, as `Unifier::lack` does, and reports
/// where it ends. A label that the row variable `x` lacks on the spine, or an entry of
/// uncertain presence, is a `Hit`. It writes nothing.
pub(super) fn lack_tail(s: &Store, x: &TypeVar, row: &Row, depth: u32, work: &mut u32) -> (r: Lack)
    requires
        s.wf(),
        s.now(),
        depth > 0,
        rw_below(rw_of(*row), s.limit()),
    ensures
        match r {
            Lack::Tail(u) => u < s.limit() && rbound(s, u) is None && tail_goal(
                s,
                rw_of(*row),
                u,
            ),
            _ => true,
        },
        r is Clash ==> exists|l: Seq<char>|
            #![trigger s.lacks_at(*x, u32::MAX, l)]
            s.lacks_at(*x, u32::MAX, l) && forall|sg: Subst|
                respects(sg, s) ==> !rl(s, apply_rw(sg, rw_of(*row)), l),
        forall|s2: Store, l: Seq<char>|
            #![trigger rl_ex(&s2, rw_of(*row), l)]
            (r is Closed || r is Tail) && s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2) && (r
                is Tail ==> s2.lacks_at(r->Tail_0, u32::MAX, l) && rbound(&s2, r->Tail_0) is None)
                ==> rl_ex(&s2, rw_of(*row), l),
    decreases depth, 0nat,
{
    let mut cur: &Row = row;
    loop
        invariant
            s.wf(),
            s.now(),
            depth > 0,
            rw_below(rw_of(*cur), s.limit()),
            forall|u: u32| tail_goal(s, rw_of(*cur), u) ==> tail_goal(s, rw_of(*row), u),
            forall|sg: Subst, l: Seq<char>|
                #![trigger rl(s, apply_rw(sg, rw_of(*cur)), l)]
                respects(sg, s) && rl(s, apply_rw(sg, rw_of(*row)), l) ==> rl(
                    s,
                    apply_rw(sg, rw_of(*cur)),
                    l,
                ),
            forall|s2: Store, l: Seq<char>|
                #![trigger rl_ex(&s2, rw_of(*row), l)]
                s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2) && rl_ex(
                    &s2,
                    rw_of(*cur),
                    l,
                ) ==> rl_ex(&s2, rw_of(*row), l),
        decreases rw_of(*cur),
    {
        match cur {
            Row::Empty => {
                proof {
                    assert forall|s2: Store, l: Seq<char>|
                        s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2)
                            implies #[trigger] rl_ex(&s2, rw_of(*row), l) by {
                        assert(rw_of(*cur) == Rw::Empty);
                        assert(rl_rd(&s2, Rw::Empty, l, 0));
                    }
                }
                return Lack::Closed;
            },
            Row::Var(v) => match s.bound_row(v) {
                None => {
                    proof {
                        assert forall|sg: Subst, l: Seq<char>|
                            #![trigger rl(s, apply_rw(sg, rw_of(*cur)), l)]
                            respects(sg, s) && rl(s, apply_rw(sg, rw_of(*cur)), l) implies rl(
                            s,
                            (sg.row)(*v),
                            l,
                        ) by {
                            assert(rw_of(*cur) == Rw::Var(*v));
                        }
                        assert forall|s2: Store, l: Seq<char>|
                            s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2)
                                && s2.lacks_at(*v, u32::MAX, l) && rbound(&s2, *v) is None
                                implies #[trigger] rl_ex(&s2, rw_of(*row), l) by {
                            assert(rl_rd(&s2, rw_of(*cur), l, 0));
                        }
                    }
                    return Lack::Tail(*v);
                },
                Some(rc) => {
                    if depth == 1 || *work == 0 {
                        return Lack::Hit;
                    }
                    *work -= 1;
                    let inner: &Row = rc;
                    let found = lack_tail(s, x, inner, depth - 1, work);
                    proof {
                        assert forall|s2: Store, l: Seq<char>|
                            (found is Closed || found is Tail) && s.lacks_at(*x, u32::MAX, l)
                                && extends(s, &s2)
                                && lacks_grow(s, &s2) && (found is Tail ==> s2.lacks_at(
                                found->Tail_0,
                                u32::MAX,
                                l,
                            ) && rbound(&s2, found->Tail_0) is None) implies #[trigger] rl_ex(
                            &s2,
                            rw_of(*row),
                            l,
                        ) by {
                            assert(rl_ex(&s2, rw_of(*inner), l));
                            let m = choose|m: nat| rl_rd(&s2, rw_of(*inner), l, m);
                            assert(rbound(&s2, *v) == Some(rw_of(*inner)));
                            assert(rw_of(*cur) == Rw::Var(*v));
                            assert(rl_rd(&s2, rw_of(*cur), l, m + 1));
                        }
                    }
                    if matches!(found, Lack::Tail(_)) {
                        proof {
                            let u = found->Tail_0;
                            assert(rw_of(*cur) == Rw::Var(*v));
                            assert forall|sg: Subst, l: Seq<char>|
                                #![trigger rl(s, apply_rw(sg, rw_of(*cur)), l)]
                                respects(sg, s) && rl(s, apply_rw(sg, rw_of(*cur)), l) implies rl(
                                s,
                                (sg.row)(u),
                                l,
                            ) by {
                                assert(rbound(s, *v) == Some(rw_of(*inner)));
                                lemma_rl_kr(s, (sg.row)(*v), apply_rw(sg, rw_of(*inner)), l);
                            }
                        }
                    }
                    if matches!(found, Lack::Clash) {
                        proof {
                            let l = choose|l: Seq<char>|
                                s.lacks_at(*x, u32::MAX, l) && forall|sg: Subst|
                                    respects(sg, s) ==> !rl(s, apply_rw(sg, rw_of(*inner)), l);
                            assert(rw_of(*cur) == Rw::Var(*v));
                            assert(rbound(s, *v) == Some(rw_of(*inner)));
                            assert forall|sg: Subst|
                                respects(sg, s) implies !rl(
                                s,
                                apply_rw(sg, rw_of(*row)),
                                l,
                            ) by {
                                if rl(s, apply_rw(sg, rw_of(*row)), l) {
                                    assert(rl(s, apply_rw(sg, rw_of(*cur)), l));
                                    lemma_rl_kr(s, (sg.row)(*v), apply_rw(sg, rw_of(*inner)), l);
                                }
                            }
                        }
                    }
                    return found;
                },
            },
            Row::Extend { label, field: _field, method: _method, rest, .. } => {
                if *work == 0 {
                    return Lack::Hit;
                }
                let next: &Row = rest;
                if s.lacks_has(x, label) {
                    proof {
                        assert(rw_of(*cur) == Rw::Ext(
                            label@,
                            Box::new(typ_of(**_field)),
                            Box::new(typ_of(**_method)),
                            Box::new(rw_of(*next)),
                        ));
                        assert forall|sg: Subst|
                            respects(sg, s) implies !rl(s, apply_rw(sg, rw_of(*row)), label@) by {
                            if rl(s, apply_rw(sg, rw_of(*row)), label@) {
                                assert(rl(s, apply_rw(sg, rw_of(*cur)), label@));
                            }
                        }
                    }
                    return Lack::Clash;
                }
                *work -= 1;
                proof {
                    assert forall|sg: Subst, l: Seq<char>|
                        #![trigger rl(s, apply_rw(sg, rw_of(*next)), l)]
                        respects(sg, s) && rl(s, apply_rw(sg, rw_of(*row)), l) implies rl(
                        s,
                        apply_rw(sg, rw_of(*next)),
                        l,
                    ) by {
                        assert(rl(s, apply_rw(sg, rw_of(*cur)), l));
                    }
                    assert(rw_of(*cur) == Rw::Ext(
                        label@,
                        Box::new(typ_of(**_field)),
                        Box::new(typ_of(**_method)),
                        Box::new(rw_of(*next)),
                    ));
                    assert forall|s2: Store, l: Seq<char>|
                        s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2)
                            && rl_ex(&s2, rw_of(*next), l) implies #[trigger] rl_ex(
                        &s2,
                        rw_of(*row),
                        l,
                    ) by {
                        let m = choose|m: nat| rl_rd(&s2, rw_of(*next), l, m);
                        assert(label@ != l);
                        assert(rl_rd(&s2, rw_of(*cur), l, m));
                    }
                    assert forall|u: u32|
                        tail_goal(s, rw_of(*next), u) implies tail_goal(s, rw_of(*cur), u) by {
                        assert forall|sg: Subst, l: Seq<char>|
                            #![trigger rl(s, apply_rw(sg, rw_of(*cur)), l)]
                            respects(sg, s) && rl(s, apply_rw(sg, rw_of(*cur)), l) implies rl(
                            s,
                            (sg.row)(u),
                            l,
                        ) by {
                            assert(rl(s, apply_rw(sg, rw_of(*next)), l));
                        }
                    }
                }
                cur = next;
            },
            Row::Maybe { label, pres: _pres, field: _field, method: _method, rest } => {
                if *work == 0 || s.lacks_has(x, label) {
                    return Lack::Hit;
                }
                *work -= 1;
                let next: &Row = rest;
                proof {
                    assert forall|sg: Subst, l: Seq<char>|
                        #![trigger rl(s, apply_rw(sg, rw_of(*next)), l)]
                        respects(sg, s) && rl(s, apply_rw(sg, rw_of(*row)), l) implies rl(
                        s,
                        apply_rw(sg, rw_of(*next)),
                        l,
                    ) by {
                        assert(rw_of(*cur) == Rw::Maybe(
                            label@,
                            Box::new(Typ::Var(*_pres)),
                            Box::new(typ_of(**_field)),
                            Box::new(typ_of(**_method)),
                            Box::new(rw_of(*next)),
                        ));
                        assert(rl(s, apply_rw(sg, rw_of(*cur)), l));
                        lemma_rl_maybe_rest(s, apply_rw(sg, rw_of(*cur)), l);
                    }
                    assert(rw_of(*cur) == Rw::Maybe(
                        label@,
                        Box::new(Typ::Var(*_pres)),
                        Box::new(typ_of(**_field)),
                        Box::new(typ_of(**_method)),
                        Box::new(rw_of(*next)),
                    ));
                    assert forall|s2: Store, l: Seq<char>|
                        s.lacks_at(*x, u32::MAX, l) && extends(s, &s2) && lacks_grow(s, &s2)
                            && rl_ex(&s2, rw_of(*next), l) implies #[trigger] rl_ex(
                        &s2,
                        rw_of(*row),
                        l,
                    ) by {
                        let m = choose|m: nat| rl_rd(&s2, rw_of(*next), l, m);
                        assert(label@ != l);
                        assert(rl_rd(&s2, rw_of(*cur), l, m));
                    }
                    assert forall|u: u32|
                        tail_goal(s, rw_of(*next), u) implies tail_goal(s, rw_of(*cur), u) by {
                        assert forall|sg: Subst, l: Seq<char>|
                            #![trigger rl(s, apply_rw(sg, rw_of(*cur)), l)]
                            respects(sg, s) && rl(s, apply_rw(sg, rw_of(*cur)), l) implies rl(
                            s,
                            (sg.row)(u),
                            l,
                        ) by {
                            lemma_rl_maybe_rest(s, apply_rw(sg, rw_of(*cur)), l);
                            assert(rl(s, apply_rw(sg, rw_of(*next)), l));
                        }
                    }
                }
                cur = next;
            },
        }
    }
}

/// Giving the row variable `u`, which ends the spine of `other`, the labels `x` lacks keeps a
/// substitution that lacks them at `x` respecting the store.
pub(super) proof fn lemma_inherit_respects(sg: Subst, s0: &Store, s1: &Store, x: u32, u: u32, other: Rw)
    requires
        respects(sg, s0),
        tail_goal(s0, other, u),
        kr_all((sg.row)(x), apply_rw(sg, other)),
        forall|v: u32, l: Seq<char>|
            #[trigger] s1.lacks_at(v, u32::MAX, l) == (s0.lacks_at(v, u32::MAX, l) || (v == u
                && s0.lacks_at(x, u32::MAX, l))),
        forall|v: u32| #[trigger] bound(s1, v) == bound(s0, v),
        forall|v: u32| #[trigger] rbound(s1, v) == rbound(s0, v),
        s1.kinds == s0.kinds,
        s1.row_kinds == s0.row_kinds,
    ensures
        respects(sg, s1),
{
    lemma_sorted_by_kinds(sg, s0, s1);
    assert(lacks_grow(s0, s1));
    lemma_respects_rwf(sg, s0, s1);
    assert forall|v: u32, l: Seq<char>| #![trigger s1.lacks_at(v, u32::MAX, l)]
        s1.lacks_at(v, u32::MAX, l) implies rl(s1, (sg.row)(v), l) by {
        if s0.lacks_at(v, u32::MAX, l) {
            lemma_rl_mono(s0, s1, (sg.row)(v), l);
        } else {
            assert(v == u && s0.lacks_at(x, u32::MAX, l));
            lemma_rl_kr(s0, (sg.row)(x), apply_rw(sg, other), l);
            lemma_rl_mono(s0, s1, (sg.row)(u), l);
        }
    }
    assert forall|v: u32, w: Typ| #![trigger bound(s1, v), apply(sg, w)]
        bound(s1, v) == Some(w) implies kall((sg.ty)(v), apply(sg, w)) by {
        assert(bound(s0, v) == Some(w));
    }
    assert forall|v: u32, w: Rw| #![trigger rbound(s1, v), apply_rw(sg, w)]
        rbound(s1, v) == Some(w) implies kr_all((sg.row)(v), apply_rw(sg, w)) by {
        assert(rbound(s0, v) == Some(w));
    }
}

/// A store that binds nothing new and whose lacks sets only grew keeps every reading.
pub(super) proof fn lemma_tail_goal_ext(s0: &Store, s1: &Store, r: Rw, u: u32)
    requires
        extends(s0, s1),
        s0.lacks == s1.lacks,
        s0.kinds == s1.kinds,
        s0.row_kinds == s1.row_kinds,
        tail_goal(s0, r, u),
    ensures
        tail_goal(s1, r, u),
{
    s0.lemma_lacks_at_follows_lacks(s1);
    lemma_lacks_same_grow(s0, s1);
    lemma_lacks_same_grow(s1, s0);
    assert forall|sg: Subst, l: Seq<char>|
        #![trigger rl(s1, apply_rw(sg, r), l)]
        respects(sg, s1) && rl(s1, apply_rw(sg, r), l) implies rl(s1, (sg.row)(u), l) by {
        lemma_sorted_by_kinds(sg, s1, s0);
        lemma_respects_rwf(sg, s1, s0);
        assert forall|v: u32, w: Typ| #![trigger bound(s0, v), apply(sg, w)]
            bound(s0, v) == Some(w) implies kall((sg.ty)(v), apply(sg, w)) by {
            assert(bound(s1, v) == Some(w));
        }
        assert forall|v: u32, w: Rw| #![trigger rbound(s0, v), apply_rw(sg, w)]
            rbound(s0, v) == Some(w) implies kr_all((sg.row)(v), apply_rw(sg, w)) by {
            assert(rbound(s1, v) == Some(w));
        }
        assert forall|v: u32, m: Seq<char>| #![trigger s0.lacks_at(v, u32::MAX, m)]
            s0.lacks_at(v, u32::MAX, m) implies rl(s0, (sg.row)(v), m) by {
            assert(s1.lacks_at(v, u32::MAX, m));
            lemma_rl_mono(s1, s0, (sg.row)(v), m);
        }
        lemma_rl_mono(s1, s0, apply_rw(sg, r), l);
        lemma_rl_mono(s0, s1, (sg.row)(u), l);
    }
}

/// Gives the row variable that ends the spine of the row `x` was bound to the labels `x`
/// lacks, as `Unifier::lack` does.
pub(super) fn pass_lacks(s: &mut Store, x: &TypeVar, lack: &Lack)
    requires
        old(s).wf(),
        old(s).now(),
        lack is Tail ==> lack->Tail_0 < old(s).limit(),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).subst == old(s).subst,
        final(s).row_subst == old(s).row_subst,
        final(s).kinds == old(s).kinds,
        final(s).row_kinds == old(s).row_kinds,
        forall|v: u32| #[trigger] bound(&*final(s), v) == bound(&*old(s), v),
        forall|v: u32| #[trigger] rbound(&*final(s), v) == rbound(&*old(s), v),
        good(&*old(s), &*final(s)),
        fin(&*old(s)) ==> fin(&*final(s)),
        lack is Tail ==> forall|v: u32, l: Seq<char>|
            #[trigger] final(s).lacks_at(v, u32::MAX, l) == (old(s).lacks_at(v, u32::MAX, l) || (v
                == lack->Tail_0 && old(s).lacks_at(*x, u32::MAX, l))),
        !(lack is Tail) ==> *final(s) == *old(s),
        frag_store(&*old(s)) ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    proof {
        lemma_good_refl(&s0);
        lemma_extends_refl(&s0);
    }
    if let Lack::Tail(u) = lack {
        s.inherit_lacks(x, *u);
        proof {
            if frag_store(&s0) {
                lemma_frag_lacks(&s0, s);
            }
            s.lemma_typ_at_follows_subst(&s0);
            s.lemma_row_at_follows_row_subst(&s0);
            assert forall|v: u32| #[trigger] bound(s, v) == bound(&s0, v) by {}
            assert forall|v: u32| #[trigger] rbound(s, v) == rbound(&s0, v) by {}
            assert(extends(&s0, s));
            assert(lacks_grow(&s0, s));
            assert forall|v: u32| #![trigger bound(s, v)]
                bound(&s0, v) is None && bound(s, v) is Some implies s0.sort_at(
                v,
                u32::MAX,
            ) == Sort::Any by {}
            assert forall|v: u32| #![trigger rbound(s, v)]
                rbound(&s0, v) is None && rbound(s, v) is Some implies s0.row_sort_at(
                v,
                u32::MAX,
            ) == Sort::Any by {}
            lemma_good_of_plain(&s0, s);
            if fin(&s0) {
                lemma_fin_bind(&s0, s, Tgt::None, Typ::Unit, Rw::Empty);
            }
        }
    }
}

/// Whether `row` has no entry labeled `label` within `depth` entries and ends in the empty row
/// or a row variable that lacks the label (`Unifier::row_lacks`). A row that is too long to tell
/// gives `false`, and the caller hands the pair to the old code, which decides it.
pub(super) fn row_lacks(s: &Store, row: &Row, label: &String, depth: u32) -> (r: bool)
    requires
        s.wf(),
        s.now(),
    ensures
        r ==> rl_ex(s, rw_of(*row), label@),
    decreases depth,
{
    if depth == 0 {
        return false;
    }
    let h = row_head(s, row);
    let cur: &Row = match &h {
        RHead::Lost => {
            return false;
        },
        RHead::Shared(rc) => rc,
        RHead::Itself => row,
    };
    proof {
        assert(rres(s, rw_of(*row)) == Some(rw_of(*cur)));
        lemma_rres_stuck(s, rw_of(*row), rw_of(*cur));
        reveal_with_fuel(rl_rd, 2);
    }
    match cur {
        Row::Empty => {
            proof {
                lemma_rl_of_rres(s, rw_of(*row), rw_of(*cur), label@, 0);
            }
            true
        },
        Row::Var(v) => {
            let r = s.lacks_has(v, label);
            proof {
                if r {
                    lemma_rl_of_rres(s, rw_of(*row), rw_of(*cur), label@, 0);
                }
            }
            r
        },
        Row::Extend { label: l, rest, .. } | Row::Maybe { label: l, rest, .. } => {
            let rr: &Row = rest;
            let r = !same_label(l, label) && row_lacks(s, rr, label, depth - 1);
            proof {
                if r {
                    let n = choose|n: nat| rl_rd(s, rw_of(*rr), label@, n);
                    lemma_rl_of_rres(s, rw_of(*row), rw_of(*cur), label@, n);
                }
            }
            r
        },
    }
}

} // verus!
