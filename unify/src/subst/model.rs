//! How the substitution tables read as the calculus's types: `typ_of` and `rw_of` turn a stored
//! `Ty` or `Row` into the `Typ` and `Rw` of `goat.ott`, and `acyclic` says no chain of variables
//! bound to variables runs in a circle. Inside the `verus!` block, verified by
//! `proofs/verus/run.sh`.

#[cfg(verus_keep_ghost)]
use super::table::{Table, Trail};
#[cfg(verus_keep_ghost)]
use crate::types::ty::{Row, Ty};
#[cfg(verus_keep_ghost)]
use std::rc::Rc;
use vstd::prelude::*;

verus! {

/// `typ` of `goat.ott`, over the checker's `Ty`: a function takes its arguments together, a
/// variant row is kept apart from a record row, and a recursive binder is a named variable.
#[cfg(verus_keep_ghost)]
pub enum Typ {
    Int,
    Float,
    Bool,
    Unit,
    Str,
    /// A host-owned nominal type; it has no calculus twin in `goat.ott`, where it would be a
    /// group of one tag no program can name.
    Foreign(Seq<char>),
    Func(Seq<Typ>, Box<Typ>),
    Record(Rw),
    Variant(Rw),
    Var(u32),
    Rec(u32, Box<Typ>),
}

/// `row` of `goat.ott`, with each `Ext` entry's method flag (ADR 0034) kept as a type after its
/// field, which `goat.ott` erases; a `Maybe` keeps its presence as a variable type, as `row_Maybe`
/// does, and its flag too, so that an entry whose presence settles to present reads as an `Ext`.
#[cfg(verus_keep_ghost)]
pub enum Rw {
    Empty,
    Var(u32),
    Ext(Seq<char>, Box<Typ>, Box<Typ>, Box<Rw>),
    Maybe(Seq<char>, Box<Typ>, Box<Typ>, Box<Typ>, Box<Rw>),
}

pub open spec fn typ_of(t: Ty) -> Typ
    decreases t, 1nat, 0nat,
{
    match t {
        Ty::Var(v) => Typ::Var(v),
        Ty::Int => Typ::Int,
        Ty::Float => Typ::Float,
        Ty::Str => Typ::Str,
        Ty::Bool => Typ::Bool,
        Ty::Unit => Typ::Unit,
        Ty::Func(args, r) => Typ::Func(args_of(t, args@.len()), Box::new(typ_of(*r))),
        Ty::Record(row) => Typ::Record(rw_of(row)),
        Ty::Variant(row) => Typ::Variant(rw_of(row)),
        Ty::Rec(v, b) => Typ::Rec(v, Box::new(typ_of(*b))),
        Ty::Foreign(name) => Typ::Foreign(name@),
    }
}

/// The first `n` arguments of the function type `t`, read as `typ`.
pub open spec fn args_of(t: Ty, n: nat) -> Seq<Typ>
    decreases t, 0nat, n,
{
    match t {
        Ty::Func(args, r) => if n == 0 || n > args@.len() {
            Seq::empty()
        } else {
            args_of(t, (n - 1) as nat).push(typ_of(args[(n - 1) as int]))
        },
        _ => Seq::empty(),
    }
}

pub open spec fn rw_of(r: Row) -> Rw
    decreases r, 1nat, 0nat,
{
    match r {
        Row::Empty => Rw::Empty,
        Row::Var(v) => Rw::Var(v),
        Row::Extend { label, field, method, at, rest } => Rw::Ext(
            label@,
            Box::new(typ_of(*field)),
            Box::new(typ_of(*method)),
            Box::new(rw_of(*rest)),
        ),
        Row::Maybe { label, pres, field, method, rest } => Rw::Maybe(
            label@,
            Box::new(Typ::Var(pres)),
            Box::new(typ_of(*field)),
            Box::new(typ_of(*method)),
            Box::new(rw_of(*rest)),
        ),
    }
}

/// Every variable the type mentions, a binder included, is below `n`.
pub open spec fn typ_below(t: Typ, n: int) -> bool
    decreases t,
{
    match t {
        Typ::Int | Typ::Float | Typ::Bool | Typ::Unit | Typ::Str | Typ::Foreign(_) => true,
        Typ::Func(args, r) => (forall|i: int|
            0 <= i < args.len() ==> typ_below(#[trigger] args[i], n)) && typ_below(*r, n),
        Typ::Record(row) | Typ::Variant(row) => rw_below(row, n),
        Typ::Var(v) => v < n,
        Typ::Rec(v, b) => v < n && typ_below(*b, n),
    }
}

pub open spec fn rw_below(r: Rw, n: int) -> bool
    decreases r,
{
    match r {
        Rw::Empty => true,
        Rw::Var(v) => v < n,
        Rw::Ext(_, t, m, rest) => typ_below(*t, n) && typ_below(*m, n) && rw_below(*rest, n),
        Rw::Maybe(_, p, t, m, rest) => {
            typ_below(*p, n) && typ_below(*t, n) && typ_below(*m, n) && rw_below(*rest, n)
        },
    }
}

pub proof fn lemma_typ_below_mono(t: Typ, n: int, m: int)
    requires
        n <= m,
        typ_below(t, n),
    ensures
        typ_below(t, m),
    decreases t,
{
    match t {
        Typ::Func(args, r) => {
            assert forall|i: int| 0 <= i < args.len() implies typ_below(#[trigger] args[i], m) by {
                lemma_typ_below_mono(args[i], n, m);
            }
            lemma_typ_below_mono(*r, n, m);
        },
        Typ::Record(row) | Typ::Variant(row) => lemma_rw_below_mono(row, n, m),
        Typ::Rec(_, b) => lemma_typ_below_mono(*b, n, m),
        _ => {},
    }
}

pub proof fn lemma_rw_below_mono(r: Rw, n: int, m: int)
    requires
        n <= m,
        rw_below(r, n),
    ensures
        rw_below(r, m),
    decreases r,
{
    match r {
        Rw::Ext(_, t, f, rest) => {
            lemma_typ_below_mono(*t, n, m);
            lemma_typ_below_mono(*f, n, m);
            lemma_rw_below_mono(*rest, n, m);
        },
        Rw::Maybe(_, p, t, f, rest) => {
            lemma_typ_below_mono(*p, n, m);
            lemma_typ_below_mono(*t, n, m);
            lemma_typ_below_mono(*f, n, m);
            lemma_rw_below_mono(*rest, n, m);
        },
        _ => {},
    }
}

/// What the substitution table binds `v` to at trail position `h`, read as a `typ`.
pub open spec fn tt(t: &Table<Rc<Ty>>, v: u32, h: Trail) -> Option<Typ> {
    match t.reading_at(v, h) {
        Some(rc) => Some(typ_of(*rc)),
        None => None,
    }
}

/// `z` reaches `x` in exactly `n` steps, each from a variable bound to a variable.
pub open spec fn chain(t: &Table<Rc<Ty>>, z: u32, x: u32, n: nat) -> bool
    decreases n,
{
    if n == 0 {
        z == x
    } else {
        match tt(t, z, u32::MAX) {
            Some(Typ::Var(w)) => chain(t, w, x, (n - 1) as nat),
            _ => false,
        }
    }
}

/// Following bindings from variable to variable, `z` arrives at `x`.
pub open spec fn reach(t: &Table<Rc<Ty>>, z: u32, x: u32) -> bool {
    exists|n: nat| chain(t, z, x, n)
}

/// `rho`, at most `n` everywhere, falls along every binding of a variable to a variable.
pub open spec fn ranks(t: &Table<Rc<Ty>>, rho: spec_fn(u32) -> nat, n: nat) -> bool {
    &&& forall|z: u32| #[trigger] rho(z) <= n
    &&& forall|z: u32|
        #![trigger tt(t, z, u32::MAX)]
        match tt(t, z, u32::MAX) {
            Some(Typ::Var(w)) => rho(z) > rho(w),
            _ => true,
        }
}

/// No chain of variables bound to variables runs in a circle, and the chains have a common
/// bound on their length.
pub open spec fn acyclic(t: &Table<Rc<Ty>>) -> bool {
    exists|rho: spec_fn(u32) -> nat, n: nat| ranks(t, rho, n)
}

/// Tables that read alike now are acyclic alike.
pub proof fn lemma_acyclic_by_readings(t0: &Table<Rc<Ty>>, t1: &Table<Rc<Ty>>)
    requires
        forall|v: u32| #[trigger] t0.reading_at(v, u32::MAX) == t1.reading_at(v, u32::MAX),
        acyclic(t0),
    ensures
        acyclic(t1),
{
    let (rho, n) = choose|rho: spec_fn(u32) -> nat, n: nat| ranks(t0, rho, n);
    assert(ranks(t1, rho, n)) by {
        assert forall|z: u32| #![trigger tt(t1, z, u32::MAX)]
            match tt(t1, z, u32::MAX) {
                Some(Typ::Var(w)) => rho(z) > rho(w),
                _ => true,
            } by {
            assert(tt(t1, z, u32::MAX) == tt(t0, z, u32::MAX));
        }
    }
}

proof fn lemma_reach_step(t: &Table<Rc<Ty>>, z: u32, w: u32, x: u32)
    requires
        tt(t, z, u32::MAX) == Some(Typ::Var(w)),
        reach(t, w, x),
    ensures
        reach(t, z, x),
{
    let n = choose|n: nat| chain(t, w, x, n);
    assert(chain(t, z, x, n + 1));
}

/// A variable that is not `x` reaches `x` exactly when the variable it is bound to does.
pub(crate) proof fn lemma_reach_unfold(t: &Table<Rc<Ty>>, z: u32, x: u32)
    requires
        z != x,
    ensures
        reach(t, z, x) == match tt(t, z, u32::MAX) {
            Some(Typ::Var(w)) => reach(t, w, x),
            _ => false,
        },
{
    if reach(t, z, x) {
        let n = choose|n: nat| chain(t, z, x, n);
        assert(n > 0);
        if let Some(Typ::Var(w)) = tt(t, z, u32::MAX) {
            assert(chain(t, w, x, (n - 1) as nat));
        }
    }
    if let Some(Typ::Var(w)) = tt(t, z, u32::MAX) {
        if reach(t, w, x) {
            lemma_reach_step(t, z, w, x);
        }
    }
}

/// Binding `x`, which nothing bound, to a type that no chain from a variable it is the type of
/// leads back to `x`, keeps the bindings acyclic.
pub(crate) proof fn lemma_acyclic_bind(t0: &Table<Rc<Ty>>, t1: &Table<Rc<Ty>>, x: u32, new: Typ)
    requires
        acyclic(t0),
        tt(t0, x, u32::MAX) is None,
        tt(t1, x, u32::MAX) == Some(new),
        forall|v: u32| v != x ==> #[trigger] tt(t1, v, u32::MAX) == tt(t0, v, u32::MAX),
        match new {
            Typ::Var(y) => !reach(t0, y, x),
            _ => true,
        },
    ensures
        acyclic(t1),
{
    let (rho, n) = choose|rho: spec_fn(u32) -> nat, n: nat| ranks(t0, rho, n);
    match new {
        Typ::Var(y) => {
            let b = (rho(y) + 1) as nat;
            let rho2 = |z: u32| (rho(z) + (if reach(t0, z, x) { b } else { 0nat })) as nat;
            assert(chain(t0, x, x, 0));
            assert(ranks(t1, rho2, n + b)) by {
                assert forall|z: u32| #![trigger tt(t1, z, u32::MAX)]
                    match tt(t1, z, u32::MAX) {
                        Some(Typ::Var(w)) => rho2(z) > rho2(w),
                        _ => true,
                    } by {
                    if let Some(Typ::Var(w)) = tt(t1, z, u32::MAX) {
                        if z == x {
                            assert(w == y);
                        } else {
                            assert(tt(t0, z, u32::MAX) == Some(Typ::Var(w)));
                            if reach(t0, w, x) {
                                lemma_reach_step(t0, z, w, x);
                            }
                        }
                    }
                }
            }
        },
        _ => {
            assert(ranks(t1, rho, n)) by {
                assert forall|z: u32| #![trigger tt(t1, z, u32::MAX)]
                    match tt(t1, z, u32::MAX) {
                        Some(Typ::Var(w)) => rho(z) > rho(w),
                        _ => true,
                    } by {
                    if z != x {
                        assert(tt(t1, z, u32::MAX) == tt(t0, z, u32::MAX));
                    }
                }
            }
        },
    }
}

} // verus!
