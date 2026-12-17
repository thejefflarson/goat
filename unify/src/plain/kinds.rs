//! Kinds and the plain fragment: which bindings a variable's kinds refuse, and the proofs that a
//! step keeps the store inside the fragment.

use super::*;
use vstd::prelude::*;

verus! {

/// `x` carries no `Appendable`, so its kinds accept `Float`.
pub open spec fn float_ok(s: &Store, x: u32) -> bool {
    match s.kinds.reading_at(x, u32::MAX) {
        Some(k) => !k.is_app(),
        None => true,
    }
}

/// The kinds step of binding the kinded variable `x` to `t`, which `Unifier::constrain` does for
/// a type with no parts, a foreign type or a variable, and gives up on (`false`, nothing written)
/// for any other: `x` loses its kinds, and a variable it is bound to takes them on.
pub(super) fn push_kinds(s: &mut Store, x: TypeVar, t: &Ty) -> (go: bool)
    requires
        old(s).wf(),
        old(s).now(),
        x < old(s).limit(),
        typ_below(typ_of(*t), old(s).limit()),
    ensures
        final(s).wf(),
        final(s).now(),
        final(s).limit() == old(s).limit(),
        final(s).subst == old(s).subst,
        final(s).row_subst == old(s).row_subst,
        final(s).lacks == old(s).lacks,
        !go ==> *final(s) == *old(s),
        go ==> kind_step(&*old(s), &*final(s), x, ty_var(*t)),
        go && ty_var(*t) is None ==> old(s).sort_at(x, u32::MAX) == Sort::Any || leaf_ok(
            old(s).sort_at(x, u32::MAX),
            typ_of(*t),
        ),
        *t == Ty::Float && float_ok(&*old(s), x) ==> go,
        frag_store(&*old(s)) && go ==> frag_store(&*final(s)),
        !go && frag_kinds(&*old(s), x) && (ty_var(*t) is Some ==> frag_kinds(
            &*old(s),
            ty_var(*t)->Some_0,
        )) ==> push_refused(&*old(s), x, typ_of(*t)),
{
    let ghost s0 = *s;
    let kx = s.kinds_of(&x);
    let k = match kx {
        Some(k) => k,
        None => {
            return match t {
                Ty::Var(y) => *y != x,
                _ => true,
            };
        },
    };
    match t {
        Ty::Var(y) => {
            if *y == x {
                return false;
            }
            let merged = k.merge(s.kinds_of(y));
            match merged {
                Some(m) => {
                    s.take_kinds(&x);
                    let ghost s1 = *s;
                    s.set_kinds(*y, m);
                    proof {
                        if frag_store(&s0) {
                            lemma_frag_kinds(&s0, &s1);
                            lemma_frag_kinds(&s1, &*s);
                        }
                    }
                    true
                },
                None => false,
            }
        },
        Ty::Func(..) => {
            if !k.takes_func() {
                return false;
            }
            s.take_kinds(&x);
            proof {
                if frag_store(&s0) {
                    lemma_frag_kinds(&s0, &*s);
                }
            }
            true
        },
        _ => {
            let ah = allows_head(k, t);
            if ah != Some(true) {
                proof {
                    assert(kx == Some(k));
                    assert(s.kinds.reading_at(x, u32::MAX) == Some(k));
                    assert(frag_kinds(&s0, x) ==> k.fragment());
                    assert(!(typ_of(*t) is Var) && !(typ_of(*t) is Func));
                    assert(ah is None || ah == Some(false));
                }
                return false;
            }
            s.take_kinds(&x);
            proof {
                if frag_store(&s0) {
                    lemma_frag_kinds(&s0, &*s);
                }
            }
            true
        },
    }
}

pub(super) fn is_receiver_head(s: &Store, t: &Ty) -> (r: bool)
    requires
        s.wf(),
    ensures
        r ==> t is Var,
        r ==> exists|v: u32| #![trigger s.self_defs.reading(v)] s.self_defs.reading(v) is Some,
{
    match t {
        Ty::Var(v) => s.is_receiver(v),
        _ => false,
    }
}

/// A type that is not a number and not a variable: a scalar kind cannot be asked of it.
pub(super) fn violates_scalar(t: &Ty) -> (r: bool)
    ensures
        r == !(typ_of(*t) is Var || typ_of(*t) is Int || typ_of(*t) is Float),
{
    !matches!(t, Ty::Var(_) | Ty::Int | Ty::Float)
}

/// A type without a recursive type in it.
pub open spec fn no_rec(t: Typ) -> bool
    decreases t,
{
    match t {
        Typ::Func(us, r) => (forall|i: int| 0 <= i < us.len() ==> no_rec(#[trigger] us[i]))
            && no_rec(*r),
        Typ::Record(r) | Typ::Variant(r) => no_rec_rw(r),
        Typ::Rec(..) => false,
        _ => true,
    }
}

pub open spec fn no_rec_rw(r: Rw) -> bool
    decreases r,
{
    match r {
        Rw::Ext(_, t, m, rest) => no_rec(*t) && no_rec(*m) && no_rec_rw(*rest),
        Rw::Maybe(_, p, t, m, rest) => no_rec(*p) && no_rec(*t) && no_rec(*m) && no_rec_rw(*rest),
        _ => true,
    }
}

/// The store half of statement A's fragment: no variable carries `Appendable`
/// (`Kinds::fragment`), no row variable carries a kind a record cannot take
/// (`Kinds::fits`), no variable is a receiver, and no binding holds a recursive type.
pub open spec fn frag_store(s: &Store) -> bool {
    &&& forall|v: u32|
        #![trigger s.kinds.reading_at(v, u32::MAX)]
        s.kinds.reading_at(v, u32::MAX) is Some ==> s.kinds.reading_at(v, u32::MAX)->Some_0.fragment()
    &&& forall|v: u32|
        #![trigger s.row_kinds.reading_at(v, u32::MAX)]
        s.row_kinds.reading_at(v, u32::MAX) is Some ==> s.row_kinds.reading_at(v, u32::MAX)->Some_0.fits()
    &&& forall|v: u32| #![trigger s.self_defs.reading(v)] s.self_defs.reading(v) is None
    &&& forall|v: u32, u: Typ| #![trigger bound(s, v), no_rec(u)] bound(s, v) == Some(u) ==> no_rec(u)
    &&& forall|v: u32, u: Rw|
        #![trigger rbound(s, v), no_rec_rw(u)]
        rbound(s, v) == Some(u) ==> no_rec_rw(u)
}

/// Statement A's fragment for the pair `a`, `b`: the store meets `frag_store` and neither type has a
/// recursive type in it. The escapes it leaves out (receivers, recursive types, a row variable
/// whose kinds no record meets) are proved unreachable at their sites.
pub open spec fn in_fragment(s: &Store, a: Typ, b: Typ) -> bool {
    frag_store(s) && no_rec(a) && no_rec(b)
}

pub(super) proof fn lemma_res_k_no_rec(s: &Store, t: Typ, k: nat)
    requires
        frag_store(s),
        no_rec(t),
    ensures
        no_rec(res_k(s, t, k)),
    decreases k,
{
    if k > 0 {
        if let Typ::Var(v) = t {
            if let Some(u) = bound(s, v) {
                lemma_res_k_no_rec(s, u, (k - 1) as nat);
            }
        }
    }
}

/// In a store of the fragment, a type with no recursive type resolves to one with none.
pub(super) proof fn lemma_res_no_rec(s: &Store, t: Typ)
    requires
        frag_store(s),
        no_rec(t),
        res(s, t) is Some,
    ensures
        no_rec(res(s, t)->Some_0),
{
    lemma_res_k_no_rec(s, t, choose|k: nat| settles(s, t, k));
}

pub(super) proof fn lemma_rres_k_no_rec(s: &Store, r: Rw, k: nat)
    requires
        frag_store(s),
        no_rec_rw(r),
    ensures
        no_rec_rw(rres_k(s, r, k)),
    decreases k,
{
    if k > 0 {
        if let Rw::Var(v) = r {
            if let Some(u) = rbound(s, v) {
                lemma_rres_k_no_rec(s, u, (k - 1) as nat);
            }
        }
    }
}

pub(super) proof fn lemma_rres_no_rec(s: &Store, r: Rw)
    requires
        frag_store(s),
        no_rec_rw(r),
        rres(s, r) is Some,
    ensures
        no_rec_rw(rres(s, r)->Some_0),
{
    lemma_rres_k_no_rec(s, r, choose|k: nat| rsettles(s, r, k));
}

pub(super) proof fn lemma_no_rec_arg(t: Typ, i: int)
    requires
        no_rec(t),
        t is Func,
        0 <= i < t->Func_0.len(),
    ensures
        no_rec(t->Func_0[i]),
        no_rec(*t->Func_1),
{
}

/// A write of type-variable kinds inside the fragment keeps `frag_store`.
pub(super) proof fn lemma_frag_kinds(s0: &Store, s1: &Store)
    requires
        frag_store(s0),
        s1.subst == s0.subst,
        s1.row_subst == s0.row_subst,
        s1.row_kinds == s0.row_kinds,
        s1.self_defs == s0.self_defs,
        forall|v: u32|
            #![trigger s1.kinds.reading_at(v, u32::MAX)]
            s1.kinds.reading_at(v, u32::MAX) is Some ==> s1.kinds.reading_at(v, u32::MAX)
                == s0.kinds.reading_at(v, u32::MAX) || s1.kinds.reading_at(
                v,
                u32::MAX,
            )->Some_0.fragment(),
    ensures
        frag_store(s1),
{
    assert forall|v: u32, u: Typ| #![trigger bound(s1, v), no_rec(u)] bound(s1, v) == Some(u)
        implies no_rec(u) by {
        s1.lemma_typ_at_follows_subst(s0);
        assert(bound(s1, v) == bound(s0, v));
    }
    assert forall|v: u32, u: Rw| #![trigger rbound(s1, v), no_rec_rw(u)] rbound(s1, v) == Some(u)
        implies no_rec_rw(u) by {
        s1.lemma_row_at_follows_row_subst(s0);
        assert(rbound(s1, v) == rbound(s0, v));
    }
}

/// A write of row-variable kinds a record can take keeps `frag_store`.
pub(super) proof fn lemma_frag_row_kinds(s0: &Store, s1: &Store)
    requires
        frag_store(s0),
        s1.subst == s0.subst,
        s1.row_subst == s0.row_subst,
        s1.kinds == s0.kinds,
        s1.self_defs == s0.self_defs,
        forall|v: u32|
            #![trigger s1.row_kinds.reading_at(v, u32::MAX)]
            s1.row_kinds.reading_at(v, u32::MAX) is Some ==> s1.row_kinds.reading_at(v, u32::MAX)
                == s0.row_kinds.reading_at(v, u32::MAX) || s1.row_kinds.reading_at(
                v,
                u32::MAX,
            )->Some_0.fits(),
    ensures
        frag_store(s1),
{
    assert forall|v: u32, u: Typ| #![trigger bound(s1, v), no_rec(u)] bound(s1, v) == Some(u)
        implies no_rec(u) by {
        s1.lemma_typ_at_follows_subst(s0);
        assert(bound(s1, v) == bound(s0, v));
    }
    assert forall|v: u32, u: Rw| #![trigger rbound(s1, v), no_rec_rw(u)] rbound(s1, v) == Some(u)
        implies no_rec_rw(u) by {
        s1.lemma_row_at_follows_row_subst(s0);
        assert(rbound(s1, v) == rbound(s0, v));
    }
}

/// A bind to a type with no recursive type in it keeps `frag_store`.
pub(super) proof fn lemma_frag_bind(s0: &Store, s1: &Store, x: u32, t: Typ)
    requires
        frag_store(s0),
        no_rec(t),
        s1.row_subst == s0.row_subst,
        s1.kinds == s0.kinds,
        s1.row_kinds == s0.row_kinds,
        s1.self_defs == s0.self_defs,
        bound(s1, x) == Some(t),
        forall|v: u32| v != x ==> #[trigger] bound(s1, v) == bound(s0, v),
    ensures
        frag_store(s1),
{
    assert forall|v: u32, u: Rw| #![trigger rbound(s1, v), no_rec_rw(u)] rbound(s1, v) == Some(u)
        implies no_rec_rw(u) by {
        s1.lemma_row_at_follows_row_subst(s0);
        assert(rbound(s1, v) == rbound(s0, v));
    }
}

/// A bind of a row variable to a row with no recursive type in it keeps `frag_store`.
pub(super) proof fn lemma_frag_bind_row(s0: &Store, s1: &Store, x: u32, r: Rw)
    requires
        frag_store(s0),
        no_rec_rw(r),
        s1.subst == s0.subst,
        s1.kinds == s0.kinds,
        s1.row_kinds == s0.row_kinds,
        s1.self_defs == s0.self_defs,
        rbound(s1, x) == Some(r),
        forall|v: u32| v != x ==> #[trigger] rbound(s1, v) == rbound(s0, v),
    ensures
        frag_store(s1),
{
    assert forall|v: u32, u: Typ| #![trigger bound(s1, v), no_rec(u)] bound(s1, v) == Some(u)
        implies no_rec(u) by {
        s1.lemma_typ_at_follows_subst(s0);
        assert(bound(s1, v) == bound(s0, v));
    }
}

/// A write of the lacks sets alone keeps `frag_store`.
pub(super) proof fn lemma_frag_lacks(s0: &Store, s1: &Store)
    requires
        frag_store(s0),
        s1.subst == s0.subst,
        s1.row_subst == s0.row_subst,
        s1.kinds == s0.kinds,
        s1.row_kinds == s0.row_kinds,
        s1.self_defs == s0.self_defs,
    ensures
        frag_store(s1),
{
    lemma_frag_kinds(s0, s1);
}

/// The kinds of `v`, if it has any, are inside the fragment.
pub open spec fn frag_kinds(s: &Store, v: u32) -> bool {
    s.kinds.reading_at(v, u32::MAX) is Some ==> s.kinds.reading_at(v, u32::MAX)->Some_0.fragment()
}

/// The sort of the kinds `kx` rules out the head of `t`: what `kinds_block` decides.
pub open spec fn kind_blocks(kx: Option<Kinds>, t: Typ) -> bool {
    match kx {
        None => false,
        Some(k) => match t {
            Typ::Func(..) => k.rules_out_func(),
            Typ::Record(_) => k.rules_out_record(),
            Typ::Foreign(_) | Typ::Variant(_) => k.rules_out_eq_types(),
            Typ::Int => k.rules_out_leaf(Leaf::Int),
            Typ::Float => k.rules_out_leaf(Leaf::Float),
            Typ::Str => k.rules_out_leaf(Leaf::Str),
            Typ::Bool => k.rules_out_leaf(Leaf::Bool),
            Typ::Unit => k.rules_out_leaf(Leaf::Unit),
            _ => false,
        },
    }
}

/// Why `push_kinds` of `x` against `t` refuses: a variable against itself, two variables whose
/// kinds meet only at `Float`, a record, variant or recursive type against a kinded variable
/// (which `bind_record` takes), or a head the kinds rule out or `Ordered` refuses.
pub open spec fn push_refused(s: &Store, x: u32, t: Typ) -> bool {
    match s.kinds.reading_at(x, u32::MAX) {
        None => t == Typ::Var(x),
        Some(k) => match t {
            Typ::Var(y) => y == x || k.meet_at_float_spec(s.kinds.reading_at(y, u32::MAX)),
            Typ::Record(_) | Typ::Variant(_) | Typ::Rec(..) => true,
            _ => kind_blocks(Some(k), t) || ordered_refuses_ty(k, t),
        },
    }
}

/// Two variables whose kinds meet at `Float` are not the pair: `float_join` takes those.
pub open spec fn no_float_meet(s: &Store, x: u32, t: Typ) -> bool {
    match t {
        Typ::Var(y) => match s.kinds.reading_at(x, u32::MAX) {
            Some(k) => y == x || !k.meet_at_float_spec(s.kinds.reading_at(y, u32::MAX)),
            None => true,
        },
        _ => true,
    }
}

/// `float_join` and `bind_record` have taken the pairs `bind_var` cannot: two variables whose
/// kinds meet at `Float`, a record or a variant against a kinded variable.
pub open spec fn bind_only(s: &Store, x: u32, t: Typ) -> bool {
    no_float_meet(s, x, t) && ((t is Record || t is Variant) ==> s.kinds.reading_at(x, u32::MAX) is None)
}

/// `Ordered` refuses `t` where its reading as `Any` lets it through (D5): a string, a boolean or
/// unit, a function, a foreign type or a variant, or a record, which `Literal` with `Quot` refuses as well.
pub open spec fn ordered_refuses_ty(k: Kinds, t: Typ) -> bool {
    match t {
        Typ::Int => k.ordered_refuses(Leaf::Int),
        Typ::Float => k.ordered_refuses(Leaf::Float),
        Typ::Func(..) => k.ordered_refuses_func(),
        Typ::Str => k.ordered_refuses(Leaf::Str),
        Typ::Bool => k.ordered_refuses(Leaf::Bool),
        Typ::Unit => k.ordered_refuses(Leaf::Unit),
        Typ::Foreign(_) | Typ::Variant(_) => k.ordered_refuses_eq_types(),
        Typ::Record(_) => k.record_unseen_by_sort(),
        _ => false,
    }
}

/// The sort rules out the head of `t`: a constructor with no parts or a foreign type that does not
/// satisfy it, a function under any sort but `Any`, a record under `Literal`, or a variant under a
/// sort that asks more than `Eq`.
pub open spec fn sort_blocks(k: Sort, t: Typ) -> bool {
    match t {
        Typ::Int | Typ::Float | Typ::Str | Typ::Bool | Typ::Unit | Typ::Foreign(_) => !leaf_ok(k, t),
        Typ::Func(_, _) => k != Sort::Any,
        Typ::Record(_) => k == Sort::Literal,
        Typ::Variant(_) => k != Sort::Any && k != Sort::Eq,
        _ => false,
    }
}

pub(super) proof fn lemma_sort_clash(sg: Subst, k: Sort, u: Typ, t: Typ)
    requires
        kall(u, apply(sg, t)),
        sat_b(sg, k, u, Seq::empty()),
        sort_blocks(k, t),
    ensures
        false,
{
    match t {
        Typ::Func(_, _) => {
            if !(u is Func) {
                lemma_kall_clash(u, apply(sg, t));
            }
        },
        Typ::Record(_) => {
            if !(u is Record) {
                lemma_kall_clash(u, apply(sg, t));
            }
        },
        Typ::Variant(_) => {
            if !(u is Variant) {
                lemma_kall_clash(u, apply(sg, t));
            }
        },
        _ => {
            assert(apply(sg, t) == t);
            if u != t {
                lemma_kall_clash(u, t);
            }
        },
    }
}

/// A variable whose sort rules out the head of what it meets cannot be made the same as it by a
/// substitution that respects the store.
pub(super) proof fn lemma_sort_unify_false(sg: Subst, s0: &Store, ta: Typ, tb: Typ, x: u32, t: Typ)
    requires
        respects(sg, s0),
        unifies(sg, ta, tb),
        sort_blocks(s0.sort_at(x, u32::MAX), t),
        res(s0, ta) == Some(Typ::Var(x)) && res(s0, tb) == Some(t) || res(s0, tb) == Some(
            Typ::Var(x),
        ) && res(s0, ta) == Some(t),
    ensures
        false,
{
    let var_first = res(s0, ta) == Some(Typ::Var(x));
    let (tx, tt) = if var_first {
        (ta, tb)
    } else {
        (tb, ta)
    };
    lemma_unify_var(sg, s0, ta, tb, tx, tt, x, t, var_first);
    let k = s0.sort_at(x, u32::MAX);
    let tx0 = choose|u: Typ| kall((sg.ty)(x), u) && sat_b(sg, k, u, Seq::empty());
    lemma_kall_sym((sg.ty)(x), tx0);
    lemma_kall_trans(tx0, (sg.ty)(x), apply(sg, t));
    lemma_sort_clash(sg, k, tx0, t);
}

/// Whether the kinds of `x` rule out the head of `t`, which `push_kinds` and `bind_record` refuse.
pub(super) fn kinds_block(s: &Store, x: &TypeVar, t: &Ty) -> (r: bool)
    requires
        s.wf(),
        s.now(),
    ensures
        r ==> sort_blocks(s.sort_at(*x, u32::MAX), typ_of(*t)),
        r == kind_blocks(s.kinds.reading_at(*x, u32::MAX), typ_of(*t)),
{
    match s.kinds_of(x) {
        None => false,
        Some(k) => match t {
            Ty::Func(..) => k.refutes_func(),
            Ty::Record(_) => k.refutes_record(),
            Ty::Foreign(_) | Ty::Variant(_) => k.refutes_eq_types(),
            _ => match leaf_of(t) {
                Some(l) => {
                    let r = k.refutes_leaf(l);
                    proof {
                        match l {
                            Leaf::Int => {},
                            Leaf::Float => {},
                            Leaf::Str => {},
                            Leaf::Bool => {},
                            Leaf::Unit => {},
                        }
                    }
                    r
                },
                None => false,
            },
        },
    }
}

} // verus!
