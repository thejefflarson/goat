//! Pushing a row's entries onto a variable: checking each entry, then rebinding the spine.

use super::*;
use vstd::prelude::*;

verus! {

/// The kinds step of binding the kinded variable `x` to a field of a record, as
/// `Unifier::constrain` does it: a variable takes on the kinds (and is not `x`, and not a receiver
/// variable), a constructor with no parts must accept them, and anything else gives up.
pub(in crate::plain) fn push_field(s: &mut Store, k: Kinds, x: TypeVar, f: &Ty) -> (go: bool)
    requires
        old(s).wf(),
        old(s).now(),
        typ_below(typ_of(*f), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).subst == old(s).subst,
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        final(s).row_kinds == old(s).row_kinds,
        final(s).sort_at(x, u32::MAX) == old(s).sort_at(x, u32::MAX),
        go ==> pushed(&*old(s), &*final(s), k.sort(), x, seq![typ_of(*f)]),
        final(s).self_defs == old(s).self_defs,
        frag_store(&*old(s)) && k.fragment() && go ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    let h = head(s, f);
    let hr: &Ty = match &h {
        Head::Shared(rc) => rc,
        Head::Itself => f,
        Head::Lost => {
            return false;
        },
    };
    proof {
        assert(res(&s0, typ_of(*f)) == Some(typ_of(*hr)));
        assert(typ_below(typ_of(*hr), s0.limit()));
    }
    match hr {
        Ty::Var(w) => {
            if *w == x || s.is_receiver(w) {
                return false;
            }
            let ko = s.kinds_of(w);
            let merged = k.merge(ko);
            proof {
                assert(typ_of(*hr) == Typ::Var(*w));
            }
            match merged {
                Some(m) => {
                    s.set_kinds(*w, m);
                    proof {
                        if frag_store(&s0) && k.fragment() {
                            lemma_frag_kinds(&s0, s);
                        }
                    }
                    proof {
                        lemma_same_tables(&s0, s);
                        lemma_res_same(&s0, s, typ_of(*f));
                        let sq = seq![typ_of(*f)];
                        assert(sq[0] == typ_of(*f));
                        assert(typ_of(*hr) == Typ::Var(*w));
                        assert forall|v: u32|
                            #![trigger s.sort_at(v, u32::MAX)]
                            v != x implies (s.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX)
                            || (s.sort_at(v, u32::MAX) == k.sort() && exists|j: int|
                            0 <= j < sq.len() && res(s, #[trigger] sq[j]) == Some(
                                Typ::Var(v),
                            ))) by {
                            if v == *w && s.sort_at(v, u32::MAX) != s0.sort_at(v, u32::MAX) {
                                assert(res(s, sq[0]) == Some(Typ::Var(v)));
                            }
                        }
                    }
                    true
                },
                None => false,
            }
        },
        _ => {
            if allows_head(k, hr) != Some(true) {
                return false;
            }
            proof {
                let sq = seq![typ_of(*f)];
                assert(sq[0] == typ_of(*f));
                assert(field_ok(&s0, k.sort(), typ_of(*f)));
            }
            true
        },
    }
}

/// Whether `push_field` would take the kinds `k` on the field `f`, which it decides without
/// writing, or with `float` set, whether `float_fields` would bind it to `Float` first. Only the
/// answer matters: the proof is in `push_field`.
pub(in crate::plain) fn check_field(s: &Store, k: Kinds, x: TypeVar, f: &Ty, float: bool) -> (go: bool)
    requires
        s.wf(),
        s.now(),
        typ_below(typ_of(*f), s.limit()),
{
    let h = head(s, f);
    let hr: &Ty = match &h {
        Head::Shared(rc) => rc,
        Head::Itself => f,
        Head::Lost => {
            return false;
        },
    };
    match hr {
        Ty::Var(w) => *w != x && !s.is_receiver(w) && (k.merge(s.kinds_of(w)).is_some() || float
            && k.meet_at_float(s.kinds_of(w))),
        _ => allows_head(k, hr) == Some(true),
    }
}

/// A row that reads as an extension, and is the same as a row `rb` whose entries satisfy `ks`
/// (up to `req`), has a field that satisfies it up to `req`, and the rest of it is the same as a
/// row that satisfies it too.
pub(in crate::plain) proof fn lemma_row_cons_sat(
    sg: Subst,
    s0: &Store,
    ks: Sort,
    rw: Rw,
    l: Seq<char>,
    f: Typ,
    m: Typ,
    rest: Rw,
    rb: Rw,
)
    requires
        respects(sg, s0),
        rres(s0, rw) == Some(Rw::Ext(l, Box::new(f), Box::new(m), Box::new(rest))),
        kr_all(apply_rw(sg, rw), rb),
        rsat_b(sg, ks, rb, Seq::empty()),
    ensures
        exists|t: Typ| kall(apply(sg, f), t) && sat_b(sg, ks, t, Seq::empty()),
        exists|fr: Rw| kr_all(apply_rw(sg, rest), fr) && rsat_b(sg, ks, fr, Seq::empty()),
{
    let h = Rw::Ext(l, Box::new(f), Box::new(m), Box::new(rest));
    lemma_apply_rres(sg, s0, rw, h);
    lemma_kr_all_sym(apply_rw(sg, rw), apply_rw(sg, h));
    lemma_kr_all_trans(apply_rw(sg, h), apply_rw(sg, rw), rb);
    lemma_kr_all_find(l, apply(sg, f), apply(sg, m), apply_rw(sg, rest), rb);
    lemma_rsat_find(sg, ks, rb, l, Seq::empty());
    let found = rfind_t(rb, l)->Some_0;
    assert(kall(apply(sg, f), found.0) && sat_b(sg, ks, found.0, Seq::empty()));
    assert(kr_all(apply_rw(sg, rest), found.2) && rsat_b(sg, ks, found.2, Seq::empty()));
}

/// A variable of sort `ks` that meets a record or variant whose row no row that satisfies `ks` is
/// the same as, up to `req`, cannot be made the same as it.
pub(in crate::plain) proof fn lemma_row_blocks_false(
    sg: Subst,
    s0: &Store,
    ta: Typ,
    tb: Typ,
    x: u32,
    kind: RowKind,
    row: Rw,
)
    requires
        respects(sg, s0),
        unifies(sg, ta, tb),
        res(s0, ta) == Some(Typ::Var(x)) && res(s0, tb) == Some(row_typ(kind, row)) || res(
            s0,
            tb,
        ) == Some(Typ::Var(x)) && res(s0, ta) == Some(row_typ(kind, row)),
        forall|sg2: Subst, rb: Rw|
            #![trigger kr_all(apply_rw(sg2, row), rb)]
            respects(sg2, s0) && kr_all(apply_rw(sg2, row), rb) && rsat_b(
                sg2,
                s0.sort_at(x, u32::MAX),
                rb,
                Seq::empty(),
            ) ==> false,
    ensures
        false,
{
    let var_first = res(s0, ta) == Some(Typ::Var(x));
    let (tx, tt) = if var_first {
        (ta, tb)
    } else {
        (tb, ta)
    };
    let tr = row_typ(kind, row);
    lemma_unify_var(sg, s0, ta, tb, tx, tt, x, tr, var_first);
    let k = s0.sort_at(x, u32::MAX);
    let tx0 = choose|u: Typ| kall((sg.ty)(x), u) && sat_b(sg, k, u, Seq::empty());
    lemma_kall_sym((sg.ty)(x), tx0);
    lemma_kall_trans(tx0, (sg.ty)(x), apply(sg, tr));
    let arow = apply_rw(sg, row);
    assert(apply(sg, tr) == row_typ(kind, arow));
    if kind is Variant && !(tx0 is Variant) || kind is Record && !(tx0 is Record) {
        lemma_kall_clash(tx0, row_typ(kind, arow));
    }
    match tx0 {
        Typ::Record(rb) | Typ::Variant(rb) => {
            lemma_kall_rows(rb, arow);
            lemma_kr_all_sym(rb, arow);
            if k == Sort::Any {
                lemma_rsat_any(sg, rb, Seq::empty());
            }
            assert(kr_all(arow, rb) && rsat_b(sg, k, rb, Seq::empty()));
        },
        _ => {},
    }
}

/// Whether a field of the record's row is a constructor the kinds `k` rule out, which `check_row`
/// refuses. Then no row that satisfies the sort of `k` is the same as the record's row.
pub(in crate::plain) fn row_blocks(s: &Store, k: Kinds, row: &Row, spine: u32) -> (r: bool)
    requires
        s.wf(),
        s.now(),
        rw_below(rw_of(*row), s.limit()),
    ensures
        r ==> forall|sg: Subst, rb: Rw|
            #![trigger kr_all(apply_rw(sg, rw_of(*row)), rb)]
            respects(sg, s) && kr_all(apply_rw(sg, rw_of(*row)), rb) && rsat_b(
                sg,
                k.sort(),
                rb,
                Seq::empty(),
            ) ==> false,
    decreases spine,
{
    if spine == 0 {
        return false;
    }
    let hd = row_head(s, row);
    let r: &Row = match &hd {
        RHead::Shared(rc) => rc,
        RHead::Itself => row,
        RHead::Lost => {
            return false;
        },
    };
    match r {
        Row::Extend { label: _label, field, method: _method, rest, .. } => {
            let f: &Ty = field;
            let next: &Row = rest;
            proof {
                assert(rw_of(*r) == Rw::Ext(
                    _label@,
                    Box::new(typ_of(**field)),
                    Box::new(typ_of(**_method)),
                    Box::new(rw_of(*next)),
                ));
                assert(typ_below(typ_of(*f), s.limit())) by {
                    reveal_with_fuel(rw_below, 2);
                }
            }
            let h = head(s, f);
            let hr: &Ty = match &h {
                Head::Shared(rc) => rc,
                Head::Itself => f,
                Head::Lost => {
                    return false;
                },
            };
            proof {
                assert(res(s, typ_of(*f)) == Some(typ_of(*hr)));
            }
            let here = match hr {
                Ty::Func(..) => k.refutes_func(),
                Ty::Foreign(_) | Ty::Variant(_) => k.refutes_eq_types(),
                _ => match leaf_of(hr) {
                    Some(l) => {
                        let b = k.refutes_leaf(l);
                        proof {
                            match l {
                                Leaf::Int => {},
                                Leaf::Float => {},
                                Leaf::Str => {},
                                Leaf::Bool => {},
                                Leaf::Unit => {},
                            }
                        }
                        b
                    },
                    None => false,
                },
            };
            if here {
                proof {
                    assert(sort_blocks(k.sort(), typ_of(*hr)));
                    assert forall|sg: Subst, rb: Rw|
                        respects(sg, s) && #[trigger] kr_all(
                            apply_rw(sg, rw_of(*row)),
                            rb,
                        ) && rsat_b(sg, k.sort(), rb, Seq::empty()) implies false by {
                        lemma_row_cons_sat(
                            sg,
                            s,
                            k.sort(),
                            rw_of(*row),
                            _label@,
                            typ_of(*f),
                            typ_of(**_method),
                            rw_of(*next),
                            rb,
                        );
                        let t = choose|t: Typ|
                            kall(apply(sg, typ_of(*f)), t) && sat_b(
                                sg,
                                k.sort(),
                                t,
                                Seq::empty(),
                            );
                        lemma_apply_res(sg, s, typ_of(*f), typ_of(*hr));
                        lemma_kall_sym(apply(sg, typ_of(*f)), t);
                        lemma_kall_trans(t, apply(sg, typ_of(*f)), apply(sg, typ_of(*hr)));
                        lemma_sort_clash(sg, k.sort(), t, typ_of(*hr));
                    }
                }
                return true;
            }
            let found = row_blocks(s, k, next, spine - 1);
            proof {
                if found {
                    assert forall|sg: Subst, rb: Rw|
                        respects(sg, s) && #[trigger] kr_all(
                            apply_rw(sg, rw_of(*row)),
                            rb,
                        ) && rsat_b(sg, k.sort(), rb, Seq::empty()) implies false by {
                        lemma_row_cons_sat(
                            sg,
                            s,
                            k.sort(),
                            rw_of(*row),
                            _label@,
                            typ_of(*f),
                            typ_of(**_method),
                            rw_of(*next),
                            rb,
                        );
                        let fr = choose|fr: Rw|
                            kr_all(apply_rw(sg, rw_of(*next)), fr) && rsat_b(
                                sg,
                                k.sort(),
                                fr,
                                Seq::empty(),
                            );
                        assert(kr_all(apply_rw(sg, rw_of(*next)), fr));
                    }
                }
            }
            found
        },
        _ => false,
    }
}

/// Whether `push_row` would take the kinds `k` on every field of the record and on the row
/// variable it ends in, which it decides without writing, so that a record that takes some
/// fields and not others writes none.
pub(in crate::plain) fn check_row(s: &Store, k: Kinds, x: TypeVar, row: &Row, spine: u32, float: bool) -> (go: bool)
    requires
        s.wf(),
        s.now(),
        rw_below(rw_of(*row), s.limit()),
    decreases spine,
{
    if spine == 0 {
        return false;
    }
    let hd = row_head(s, row);
    let r: &Row = match &hd {
        RHead::Shared(rc) => rc,
        RHead::Itself => row,
        RHead::Lost => {
            return false;
        },
    };
    match r {
        Row::Empty => true,
        Row::Extend { label: _label, field, method: _method, rest, .. } => {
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
            check_field(s, k, x, f, float) && check_row(s, k, x, next, spine - 1, float)
        },
        Row::Var(rv) => k.merge(s.row_kinds_of(rv)).is_some(),
        _ => false,
    }
}

/// The kinds step for the entries of a record: each field takes on the kinds `k`, and so does the
/// row variable the row ends in. An entry of uncertain presence, or a field that is not a variable
/// or a constructor with no parts, gives up, after the fields before it took theirs (`check_row`
/// rules that out beforehand).
pub(in crate::plain) fn push_row(s: &mut Store, k: Kinds, x: TypeVar, row: &Row, spine: u32) -> (go: bool)
    requires
        old(s).wf(),
        old(s).now(),
        rw_below(rw_of(*row), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).subst == old(s).subst,
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        final(s).sort_at(x, u32::MAX) == old(s).sort_at(x, u32::MAX),
        go ==> exists|fs: Seq<Typ>, e: Rw|
            tail_end(e) && entries(&*final(s), rw_of(*row), fs, e) && pushed(
                &*old(s),
                &*final(s),
                k.sort(),
                x,
                fs,
            ) && row_pushed(&*old(s), &*final(s), k.sort(), e),
        final(s).self_defs == old(s).self_defs,
        frag_store(&*old(s)) && k.fits() && go ==> frag_store(&*final(s)),
    decreases spine,
{
    if spine == 0 {
        return false;
    }
    let ghost s0 = *s;
    let hd = row_head(s, row);
    let r: &Row = match &hd {
        RHead::Shared(rc) => rc,
        RHead::Itself => row,
        RHead::Lost => {
            return false;
        },
    };
    proof {
        assert(rres(&s0, rw_of(*row)) == Some(rw_of(*r)));
        assert(rw_below(rw_of(*r), s0.limit()));
    }
    match r {
        Row::Empty => {
            proof {
                let fs: Seq<Typ> = Seq::empty();
                assert(entries(&s0, rw_of(*row), fs, Rw::Empty));
                assert(pushed(&s0, &s0, k.sort(), x, fs));
                assert(row_pushed(&s0, &s0, k.sort(), Rw::Empty));
            }
            true
        },
        Row::Var(rv) => {
            let ko = s.row_kinds_of(rv);
            match k.merge(ko) {
                Some(m) => {
                    s.set_row_kinds(*rv, m);
                    proof {
                        if frag_store(&s0) && k.fits() {
                            lemma_frag_row_kinds(&s0, s);
                        }
                    }
                    proof {
                        let fs: Seq<Typ> = Seq::empty();
                        lemma_same_tables(&s0, s);
                        lemma_rres_same(&s0, s, rw_of(*row));
                        s0.lemma_sorts_follow_kinds(s, x, u32::MAX);
                        assert forall|v: u32|
                            #![trigger s.sort_at(v, u32::MAX)]
                            s.sort_at(v, u32::MAX) == s0.sort_at(v, u32::MAX) by {
                            s0.lemma_sorts_follow_kinds(s, v, u32::MAX);
                        }
                        assert(entries(&*s, rw_of(*row), fs, Rw::Var(*rv)));
                        assert(pushed(&s0, &*s, k.sort(), x, fs));
                        assert(row_pushed(&s0, &*s, k.sort(), Rw::Var(*rv)));
                    }
                    true
                },
                None => false,
            }
        },
        Row::Extend { label: _label, field, method: _method, rest, .. } => {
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
            proof {
                if k.fits() {
                    k.lemma_fits_fragment();
                }
            }
            if !push_field(s, k, x, f) {
                return false;
            }
            let ghost s1 = *s;
            if !push_row(s, k, x, next, spine - 1) {
                return false;
            }
            proof {
                let (fs, e) = choose|fs: Seq<Typ>, e: Rw|
                    tail_end(e) && entries(&*s, rw_of(*next), fs, e) && pushed(
                        &s1,
                        &*s,
                        k.sort(),
                        x,
                        fs,
                    ) && row_pushed(&s1, &*s, k.sort(), e);
                lemma_pushed_trans(&s0, &s1, &*s, k.sort(), x, typ_of(*f), fs);
                let all = seq![typ_of(*f)].add(fs);
                lemma_same_tables(&s0, &*s);
                lemma_rres_same(&s0, &*s, rw_of(*row));
                assert(all[0] == typ_of(*f));
                assert(all.drop_first() =~= fs);
                assert(entries(&*s, rw_of(*row), all, e));
                lemma_row_pushed_rebase(&s0, &s1, &*s, k.sort(), e);
            }
            true
        },
        _ => false,
    }
}

pub(in crate::plain) proof fn lemma_entries_end_unbound(s: &Store, r: Rw, fs: Seq<Typ>, e: Rw)
    requires
        entries(s, r, fs, e),
        e is Var,
    ensures
        rbound(s, e->Var_0) is None,
    decreases fs.len(),
{
    if fs.len() == 0 {
        lemma_rres_stuck(s, r, e);
    } else if let Some(Rw::Ext(_, _, _, rest)) = rres(s, r) {
        lemma_entries_end_unbound(s, *rest, fs.drop_first(), e);
    }
}

/// A bind of the row variable `x` whose kinds the walk of the row then satisfied is `good`.
pub(in crate::plain) proof fn lemma_good_rowbind(s0: &Store, sp: &Store, sf: &Store, x: u32, rw: Rw)
    requires
        extends(s0, sp),
        lacks_grow(s0, sp),
        sp.limit() >= s0.limit(),
        sp.kinds == s0.kinds,
        sp.row_kinds == s0.row_kinds,
        forall|v: u32| #[trigger] bound(sp, v) == bound(s0, v),
        forall|v: u32| v != x ==> #[trigger] rbound(sp, v) == rbound(s0, v),
        rbound(s0, x) is None,
        rbound(sp, x) == Some(rw),
        rows_pushed(sp, sf, x, rw),
    ensures
        good(s0, sf),
{
    assert(good(sp, sf));
    assert forall|v: u32| #![trigger bound(sf, v)]
        bound(sf, v) is None implies finer(sf.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)) by {
        s0.lemma_sorts_follow_kinds(sp, v, u32::MAX);
    }
    assert forall|v: u32| #![trigger rbound(sf, v)]
        rbound(sf, v) is None implies finer(sf.row_sort_at(v, u32::MAX), s0.row_sort_at(v, u32::MAX))
        by {
        s0.lemma_row_sorts_follow_row_kinds(sp, v, u32::MAX);
        lemma_finer_trans(
            sf.row_sort_at(v, u32::MAX),
            sp.row_sort_at(v, u32::MAX),
            s0.row_sort_at(v, u32::MAX),
        );
    }
    assert forall|v: u32| #![trigger bound(sf, v)]
        bound(s0, v) is None && bound(sf, v) is Some implies ssat(
        sf,
        s0.sort_at(v, u32::MAX),
        bound(sf, v)->Some_0,
    ) by {
        assert(bound(sp, v) is None);
        s0.lemma_sorts_follow_kinds(sp, v, u32::MAX);
    }
    assert forall|v: u32| #![trigger rbound(sf, v)]
        rbound(s0, v) is None && rbound(sf, v) is Some implies rssat(
        sf,
        s0.row_sort_at(v, u32::MAX),
        rbound(sf, v)->Some_0,
    ) by {
        s0.lemma_row_sorts_follow_row_kinds(sp, v, u32::MAX);
        if v == x {
            assert(rbound(sf, x) == Some(rw));
        } else {
            assert(rbound(sp, v) is None);
        }
    }
}

/// What the kinds step on the row a row variable `x` is bound to leaves: the tables are the
/// same, sorts only got finer, the row satisfies the sort `x` had, and a substitution that
/// respects the store before respects it after.
pub open spec fn rows_pushed(s0: &Store, s: &Store, x: u32, rw: Rw) -> bool {
    &&& s.subst == s0.subst
    &&& s.row_subst == s0.row_subst
    &&& s.lacks == s0.lacks
    &&& good(s0, s)
    &&& rssat(s, s0.row_sort_at(x, u32::MAX), rw)
    &&& forall|sg: Subst| #![trigger respects(sg, s0)] respects(sg, s0) ==> respects(sg, s)
}

/// What `push_row` leaves from `s0` to `sp` when it goes: the entries of `rw` ending in `e`, with
/// the kinds `ks` pushed onto them, and the tables as they were.
pub open spec fn row_walked(s0: &Store, sp: &Store, ks: Sort, rw: Rw, fs: Seq<Typ>, e: Rw) -> bool {
    &&& sp.wf()
    &&& sp.limit() == s0.limit()
    &&& sp.subst == s0.subst
    &&& sp.row_subst == s0.row_subst
    &&& sp.lacks == s0.lacks
    &&& sp.sort_at(u32::MAX, u32::MAX) == s0.sort_at(u32::MAX, u32::MAX)
    &&& tail_end(e)
    &&& entries(sp, rw, fs, e)
    &&& pushed(s0, sp, ks, u32::MAX, fs)
    &&& row_pushed(s0, sp, ks, e)
}

/// What `Store::take_row_kinds` leaves of `sp` in `s`: the tables as they were, and the row
/// variable `x` with the sort `Any` and every other row variable with the sort it had.
pub open spec fn row_kinds_taken(sp: &Store, s: &Store, x: u32) -> bool {
    &&& s.wf()
    &&& s.limit() == sp.limit()
    &&& s.subst == sp.subst
    &&& s.row_subst == sp.row_subst
    &&& s.kinds == sp.kinds
    &&& s.lacks == sp.lacks
    &&& s.row_sort_at(x, u32::MAX) == Sort::Any
    &&& forall|v: u32|
        #![trigger s.row_sort_at(v, u32::MAX)]
        v != x ==> s.row_sort_at(v, u32::MAX) == sp.row_sort_at(v, u32::MAX)
}

/// Taking the kinds of `x` leaves the entries of its row alone, and the row does not end in `x`.
proof fn lemma_taken_entries(
    s0: &Store,
    sp: &Store,
    s: &Store,
    x: u32,
    ks: Sort,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
)
    requires
        row_walked(s0, sp, ks, rw, fs, e),
        row_kinds_taken(sp, s, x),
        rbound(s0, x) == Some(rw),
    ensures
        entries(s, rw, fs, e),
        entries(s0, rw, fs, e),
        e is Var ==> e->Var_0 != x,
{
    lemma_same_tables(s0, sp);
    lemma_same_tables(sp, s);
    lemma_entries_same(sp, s, rw, fs, e);
    lemma_entries_same(sp, s0, rw, fs, e);
    if e is Var {
        lemma_entries_end_unbound(sp, rw, fs, e);
    }
}

/// The bind of `x` to the row, the push of its kinds and the take of its kinds together are
/// `good`, and sorts of the type variables are as `push_row` left them.
proof fn lemma_taken_good(
    s0: &Store,
    sp: &Store,
    s: &Store,
    x: u32,
    ks: Sort,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
)
    requires
        s0.wf(),
        row_walked(s0, sp, ks, rw, fs, e),
        row_kinds_taken(sp, s, x),
        ks == s0.row_sort_at(x, u32::MAX),
        rbound(s0, x) == Some(rw),
        e is Var ==> e->Var_0 != x,
    ensures
        good(s0, s),
        forall|v: u32|
            #![trigger s.sort_at(v, u32::MAX)]
            s.sort_at(v, u32::MAX) == sp.sort_at(v, u32::MAX),
{
    lemma_same_tables(s0, sp);
    lemma_same_tables(sp, s);
    assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
        s.sort_at(v, u32::MAX) == sp.sort_at(v, u32::MAX) by {
        sp.lemma_sorts_follow_kinds(s, v, u32::MAX);
    }
    assert(row_pushed(s0, sp, ks, e));
    assert(sp.row_sort_at(x, u32::MAX) == ks);
    assert forall|v: u32| #![trigger rbound(s, v)]
        rbound(s, v) is None implies finer(
        s.row_sort_at(v, u32::MAX),
        s0.row_sort_at(v, u32::MAX),
    ) by {
        assert(v != x);
    }
    assert forall|v: u32| #![trigger bound(s, v)]
        bound(s, v) is None implies finer(
        s.sort_at(v, u32::MAX),
        s0.sort_at(v, u32::MAX),
    ) by {
        assert(finer(sp.sort_at(v, u32::MAX), s0.sort_at(v, u32::MAX)) || v == u32::MAX);
    }
    assert(extends(s0, s));
    s0.lemma_lacks_at_follows_lacks(s);
    lemma_lacks_same_grow(s0, s);
    assert forall|v: u32| rbound(s0, v) is None && #[trigger] rbound(s, v) is Some implies false
        by {}
    assert forall|v: u32| #![trigger bound(s, v)]
        bound(s0, v) is None && bound(s, v) is Some implies false by {}
}

/// The row of `x` satisfies the sort `x` had once its kinds are taken.
proof fn lemma_taken_rssat(
    s0: &Store,
    sp: &Store,
    s: &Store,
    x: u32,
    ks: Sort,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
)
    requires
        row_walked(s0, sp, ks, rw, fs, e),
        row_kinds_taken(sp, s, x),
        ks == s0.row_sort_at(x, u32::MAX),
        e is Var ==> e->Var_0 != x,
        entries(s, rw, fs, e),
        forall|v: u32|
            #![trigger s.sort_at(v, u32::MAX)]
            s.sort_at(v, u32::MAX) == sp.sort_at(v, u32::MAX),
    ensures
        rssat(s, ks, rw),
{
    lemma_same_tables(sp, s);
    assert(row_pushed(s0, sp, ks, e));
    if ks == Sort::Any {
        lemma_rssat_any(s, rw);
    } else {
        assert forall|j: int| 0 <= j < fs.len() implies field_ok(s, ks, #[trigger] fs[j]) by {
            assert(field_ok(sp, ks, fs[j]));
            lemma_res_same(sp, s, fs[j]);
        }
        lemma_entries_rssat(s, ks, rw, fs, e);
        reveal(rssat);
        assert(rssat_n(s, ks, rw, fs.len()));
    }
}

/// Taking the kinds of `x` keeps a finite store finite.
proof fn lemma_taken_fin(
    s0: &Store,
    sp: &Store,
    s: &Store,
    x: u32,
    ks: Sort,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
)
    requires
        row_walked(s0, sp, ks, rw, fs, e),
        row_kinds_taken(sp, s, x),
        fin(s0),
    ensures
        fin(s),
{
    lemma_same_tables(s0, sp);
    lemma_same_tables(sp, s);
    lemma_same_tables(s0, s);
    lemma_fin_bind(s0, s, Tgt::None, Typ::Unit, Rw::Empty);
}

/// A substitution that respects the store before the bind respects it after the push and the take.
proof fn lemma_taken_respects(
    s0: &Store,
    sp: &Store,
    s: &Store,
    x: u32,
    ks: Sort,
    rw: Rw,
    fs: Seq<Typ>,
    e: Rw,
)
    requires
        s0.wf(),
        row_walked(s0, sp, ks, rw, fs, e),
        row_kinds_taken(sp, s, x),
        ks == s0.row_sort_at(x, u32::MAX),
        good(s0, s),
        forall|v: u32|
            #![trigger s.sort_at(v, u32::MAX)]
            s.sort_at(v, u32::MAX) == sp.sort_at(v, u32::MAX),
        rbound(s0, x) == Some(rw),
        entries(s0, rw, fs, e),
    ensures
        forall|sg: Subst| #![trigger respects(sg, s0)] respects(sg, s0) ==> respects(sg, s),
{
    lemma_same_tables(s0, s);
    s0.lemma_lacks_at_follows_lacks(s);
    assert forall|sg: Subst| respects(sg, s0) implies #[trigger] respects(sg, s) by {
        let rbx = choose|r: Rw| kr_all((sg.row)(x), r) && rsat_b(sg, ks, r, Seq::empty());
        assert(kr_all((sg.row)(x), apply_rw(sg, rw)));
        lemma_kr_all_sym((sg.row)(x), apply_rw(sg, rw));
        lemma_kr_all_trans(apply_rw(sg, rw), (sg.row)(x), rbx);
        lemma_sorted_pushed_core(sg, s0, sp, u32::MAX, ks, rw, fs, e, rbx);
        assert forall|v: u32| #![trigger s.sort_at(v, u32::MAX)]
            exists|t: Typ|
                kall((sg.ty)(v), t) && sat_b(sg, s.sort_at(v, u32::MAX), t, Seq::empty()) by {
            if v == u32::MAX {
                assert(s.sort_at(v, u32::MAX) == sp.sort_at(v, u32::MAX));
            }
        }
        assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
            exists|r: Rw|
                kr_all((sg.row)(v), r) && rsat_b(sg, s.row_sort_at(v, u32::MAX), r, Seq::empty())
            by {
            if v == x {
                lemma_kr_all_refl((sg.row)(v));
                lemma_rsat_any(sg, (sg.row)(v), Seq::empty());
            }
        }
        lemma_respects_rwf(sg, s0, s);
        assert forall|v: u32, l: Seq<char>| #![trigger s.lacks_at(v, u32::MAX, l)]
            s.lacks_at(v, u32::MAX, l) implies rl(s, (sg.row)(v), l) by {
            lemma_rl_mono(s0, s, (sg.row)(v), l);
        }
    }
}

/// The kinds of the row variable `x`, already bound to `other`, go into the fields of `other` and
/// into the row variable it ends in, and `x` loses them: what `Unifier::unify_row` does after the
/// bind. A row the walk gives up on leaves the store changed, and `check_row` rules it out.
#[verifier::rlimit(100)]
pub(in crate::plain) fn push_bound_row(s: &mut Store, k: Kinds, x: TypeVar, other: &Row) -> (go: bool)
    requires
        old(s).wf(),
        old(s).now(),
        rw_below(rw_of(*other), old(s).limit()),
        rbound(&*old(s), x) == Some(rw_of(*other)),
        old(s).row_sort_at(x, u32::MAX) == k.sort(),
        x < old(s).limit(),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).subst == old(s).subst,
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        go ==> rows_pushed(&*old(s), &*final(s), x, rw_of(*other)),
        go && fin(&*old(s)) ==> fin(&*final(s)),
        frag_store(&*old(s)) && k.fits() && go ==> frag_store(&*final(s)),
{
    let ghost s0 = *s;
    if !push_row(s, k, u32::MAX, other, OCCURS_DEPTH) {
        return false;
    }
    let ghost s_p = *s;
    let _t = s.take_row_kinds(&x);
    proof {
        if frag_store(&s0) && k.fits() {
            lemma_frag_row_kinds(&s_p, s);
        }
    }
    proof {
        let ks = s0.row_sort_at(x, u32::MAX);
        let rw = rw_of(*other);
        let (fs, e) = choose|fs: Seq<Typ>, e: Rw|
            tail_end(e) && entries(&s_p, rw, fs, e) && pushed(&s0, &s_p, ks, u32::MAX, fs)
                && row_pushed(&s0, &s_p, ks, e);
        assert(row_walked(&s0, &s_p, ks, rw, fs, e));
        assert(row_kinds_taken(&s_p, &*s, x)) by {
            assert forall|v: u32| #![trigger s.row_sort_at(v, u32::MAX)]
                v != x implies s.row_sort_at(v, u32::MAX) == s_p.row_sort_at(v, u32::MAX) by {}
        }
        lemma_taken_entries(&s0, &s_p, &*s, x, ks, rw, fs, e);
        lemma_taken_good(&s0, &s_p, &*s, x, ks, rw, fs, e);
        lemma_taken_rssat(&s0, &s_p, &*s, x, ks, rw, fs, e);
        lemma_taken_respects(&s0, &s_p, &*s, x, ks, rw, fs, e);
        if fin(&s0) {
            lemma_taken_fin(&s0, &s_p, &*s, x, ks, rw, fs, e);
        }
    }
    true
}

} // verus!
