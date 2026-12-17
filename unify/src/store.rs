//! The tables a unification run writes: the substitutions for type and row variables, the
//! kinds a variable must satisfy, the labels a row variable lacks, the receiver definitions,
//! and the counter that hands out variable ids.
//!
//! Verus verifies the operations below against `Store::wf`, which also says how a stored value
//! reads as the calculus's `typ` and `row` (`typ_of`, `rw_of`; see `proofs/verus/README.md`).

use crate::kinds::Kinds;
use crate::table::{Table, Trail};
use crate::ty::{Row, Ty, TypeVar};
use std::collections::BTreeSet;
use std::rc::Rc;
use vstd::prelude::*;

verus! {

#[cfg(verus_keep_ghost)]
use crate::kinds::{opt_sort, Sort};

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

/// Where the tables stood at one moment.
#[verifier::external_derive]
#[derive(Clone, Copy)]
pub struct Marks {
    pub tys: Trail,
    pub rows: Trail,
    pub kinds: Trail,
    pub row_kinds: Trail,
}

/// The labels of `from`, together with those of `into`, or `None` when `from` has no label.
#[verifier::external_body]
fn merge_labels(from: &BTreeSet<String>, into: Option<&BTreeSet<String>>) -> (r: Option<
    BTreeSet<String>,
>)
    ensures
        match r {
            None => forall|l: String| !from@.contains(l),
            Some(m) => forall|l: String|
                #[trigger] m@.contains(l) <==> (from@.contains(l) || (into is Some
                    && into->Some_0@.contains(l))),
        },
{
    if from.is_empty() {
        return None;
    }
    let mut merged = from.clone();
    if let Some(have) = into {
        merged.extend(have.iter().cloned());
    }
    Some(merged)
}

/// Whether `set` holds `label`.
#[verifier::external_body]
fn has_label(set: &BTreeSet<String>, label: &String) -> (r: bool)
    ensures
        r == exists|l: String| l@ == label@ && set@.contains(l),
{
    set.contains(label)
}

/// The labels of `set`, if any, together with `label`.
#[verifier::external_body]
#[allow(clippy::ptr_arg)]
fn with_label(set: Option<&BTreeSet<String>>, label: &String) -> (r: BTreeSet<String>)
    ensures
        forall|l: String|
            #[trigger] r@.contains(l) <==> ((set is Some && set->Some_0@.contains(l)) || l@
                == label@),
{
    let mut merged = set.cloned().unwrap_or_default();
    merged.insert(label.clone());
    merged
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
proof fn lemma_reach_unfold(t: &Table<Rc<Ty>>, z: u32, x: u32)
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
proof fn lemma_acyclic_bind(t0: &Table<Rc<Ty>>, t1: &Table<Rc<Ty>>, x: u32, new: Typ)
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


pub struct Store {
    /// The next variable id. Ids stop at `TypeVar::MAX`, where `ids_spent` is raised once and
    /// every later variable aliases it.
    pub next: TypeVar,
    pub ids_spent: bool,
    /// Whether the spent ids have been reported, which the checker does once.
    pub spent_reported: bool,
    pub subst: Table<Rc<Ty>>,
    pub row_subst: Table<Rc<Row>>,
    /// The constraints each unbound type variable must satisfy once it is bound. Binding a
    /// variable checks them against its type and hands them on to the variables inside it.
    pub kinds: Table<Kinds>,
    /// The same for row variables: every field a row gains must satisfy them.
    pub row_kinds: Table<Kinds>,
    /// Row variables that must never gain these labels: `{x, ...rest} = m` takes only the front
    /// `x` out of `m`, so a second `x` behind it (left by a `...` override) would resurface in
    /// `rest`, while the runtime layout keeps one `x` per record.
    pub lacks: Table<BTreeSet<String>>,
    /// The receiver variable of each record literal whose methods are being inferred, with the
    /// record it stands for: the literal's fields as variables, plus a row for whatever a later
    /// extension adds. The variable is never bound until the literal is done, so a method that
    /// calls a sibling through `self` mentions it without cycling through its own type;
    /// unifying it unifies its record instead.
    pub self_defs: Table<Rc<Ty>>,
    /// The variables that have (or had) a receiver definition: every one that has one is here,
    /// so a reader can list the definitions without scanning a table.
    pub receivers: Vec<u32>,
}

/// Stops unless the variable is unbound: a binding is never replaced.
#[verifier::external_body]
fn check_unbound(bound: bool)
    ensures
        !bound,
{
    assert!(!bound, "a bound variable is bound again");
}

/// Stops unless the variable is bound to something that does not lead back to it through
/// variables bound to variables: a chain of bindings is never a circle.
#[verifier::external_body]
fn check_acyclic(cyclic: bool)
    ensures
        !cyclic,
{
    assert!(!cyclic, "a variable is bound to a chain that leads back to it");
}

/// The list without `x`.
fn without(list: &[u32], x: u32) -> (r: Vec<u32>)
    ensures
        forall|y: u32| r@.contains(y) <==> (list@.contains(y) && y != x),
{
    let mut r: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < list.len()
        invariant
            i <= list@.len(),
            forall|y: u32| r@.contains(y) <==> (list@.take(i as int).contains(y) && y != x),
        decreases list.len() - i,
    {
        let ghost before = r@;
        if list[i] != x {
            r.push(list[i]);
        }
        proof {
            let t = list@.take(i as int);
            assert(list@.take(i as int + 1) =~= t.push(list@[i as int]));
            lemma_contains_push(t, list@[i as int]);
            if list[i as int] != x {
                assert(r@ == before.push(list@[i as int]));
                lemma_contains_push(before, list@[i as int]);
            } else {
                assert(r@ == before);
            }
            assert forall|y: u32| r@.contains(y) <==> (list@.take(i as int + 1).contains(y) && y
                != x) by {
                assert(t.push(list@[i as int]).contains(y) <==> (t.contains(y) || y == list@[i as int]));
                assert(before.contains(y) <==> (t.contains(y) && y != x));
            }
        }
        i += 1;
    }
    proof {
        assert(list@.take(list@.len() as int) =~= list@);
    }
    r
}

proof fn lemma_contains_push(s: Seq<u32>, x: u32)
    ensures
        forall|y: u32| s.push(x).contains(y) <==> (s.contains(y) || y == x),
{
    assert forall|y: u32| s.push(x).contains(y) <==> (s.contains(y) || y == x) by {
        if y == x {
            assert(s.push(x)[s.len() as int] == y);
        }
        if s.push(x).contains(y) && y != x {
            let t = s.push(x);
            let i = choose|i: int| 0 <= i < t.len() && t[i] == y;
            assert(s[i] == y);
        }
        if s.contains(y) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
            assert(s.push(x)[i] == y);
        }
    }
}

impl Store {
    /// The ids that exist: all below this once ids are spent.
    pub closed spec fn limit(&self) -> int {
        if self.ids_spent {
            0x1_0000_0000
        } else {
            self.next as int
        }
    }

    /// A stored type reads as a `typ` whose variables all exist.
    spec fn ty_ok(&self, t: Option<Rc<Ty>>) -> bool {
        match t {
            Some(rc) => typ_below(typ_of(*rc), self.limit()),
            None => true,
        }
    }

    spec fn row_ok(&self, r: Option<Rc<Row>>) -> bool {
        match r {
            Some(rc) => rw_below(rw_of(*rc), self.limit()),
            None => true,
        }
    }

    spec fn kinds_ok(&self, k: Option<Kinds>) -> bool {
        match k {
            Some(k) => k.conflict_free(),
            None => true,
        }
    }

    /// Each table is well formed. At every trail position of every table, a variable that holds
    /// a value exists, a stored type or row mentions only variables that exist, and a kind set
    /// names no number kind with `Appendable`. The type variables' bindings from a variable to
    /// a variable have no cycle (`acyclic`). Ids stop at `u32::MAX`, so that is where they are
    /// spent.
    pub closed spec fn wf(&self) -> bool {
        &&& self.subst.wf()
        &&& self.row_subst.wf()
        &&& self.kinds.wf()
        &&& self.row_kinds.wf()
        &&& self.subst.tracking()
        &&& self.row_subst.tracking()
        &&& acyclic(&self.subst)
        &&& forall|v: u32| #![trigger self.subst.taken_val(v)]
            self.subst.taken_val(v) is Some ==> self.subst.reading_at(v, u32::MAX)
                == self.subst.taken_val(v)
        &&& forall|v: u32| #![trigger self.row_subst.taken_val(v)]
            self.row_subst.taken_val(v) is Some ==> self.row_subst.reading_at(v, u32::MAX)
                == self.row_subst.taken_val(v)
        &&& self.lacks.wf()
        &&& self.self_defs.wf()
        &&& forall|v: u32| #![trigger self.self_defs.reading_at(v, u32::MAX)]
            self.self_defs.reading_at(v, u32::MAX) is Some ==> self.receivers@.contains(v)
        &&& self.ids_spent <==> self.next == u32::MAX
        &&& forall|v: u32, h: Trail| #![trigger self.subst.reading_at(v, h)]
            self.subst.reading_at(v, h) is Some ==> v < self.limit() && self.ty_ok(
                self.subst.reading_at(v, h),
            )
        &&& forall|v: u32, h: Trail| #![trigger self.row_subst.reading_at(v, h)]
            self.row_subst.reading_at(v, h) is Some ==> v < self.limit() && self.row_ok(
                self.row_subst.reading_at(v, h),
            )
        &&& forall|v: u32, h: Trail| #![trigger self.self_defs.reading_at(v, h)]
            self.self_defs.reading_at(v, h) is Some ==> v < self.limit() && self.ty_ok(
                self.self_defs.reading_at(v, h),
            )
        &&& forall|v: u32, h: Trail| #![trigger self.kinds.reading_at(v, h)]
            self.kinds.reading_at(v, h) is Some ==> v < self.limit() && self.kinds_ok(
                self.kinds.reading_at(v, h),
            )
        &&& forall|v: u32, h: Trail| #![trigger self.row_kinds.reading_at(v, h)]
            self.row_kinds.reading_at(v, h) is Some ==> v < self.limit() && self.kinds_ok(
                self.row_kinds.reading_at(v, h),
            )
        &&& forall|v: u32, h: Trail| #![trigger self.lacks.reading_at(v, h)]
            self.lacks.reading_at(v, h) is Some ==> v < self.limit()
    }

    /// What a type variable is bound to at trail position `h`, read as a `typ`.
    pub closed spec fn typ_at(&self, var: u32, h: Trail) -> Option<Typ> {
        tt(&self.subst, var, h)
    }

    /// What a row variable is bound to at trail position `h`, read as a `row`.
    pub closed spec fn row_at(&self, var: u32, h: Trail) -> Option<Rw> {
        match self.row_subst.reading_at(var, h) {
            Some(rc) => Some(rw_of(*rc)),
            None => None,
        }
    }

    /// The sort of a type variable at `h`: `Any` where it has no kinds.
    pub closed spec fn sort_at(&self, var: u32, h: Trail) -> Sort {
        match self.kinds.reading_at(var, h) {
            Some(k) => k.sort(),
            None => Sort::Any,
        }
    }

    /// The sort a row variable's fields must satisfy, at `h`.
    pub closed spec fn row_sort_at(&self, var: u32, h: Trail) -> Sort {
        match self.row_kinds.reading_at(var, h) {
            Some(k) => k.sort(),
            None => Sort::Any,
        }
    }

    /// Whether the row variable lacks the label at `h` (`rk_lacks` of `proofs/Calculus/Defs.v`).
    pub closed spec fn lacks_at(&self, var: u32, h: Trail, label: Seq<char>) -> bool {
        match self.lacks.reading_at(var, h) {
            Some(set) => exists|l: String| l@ == label && set@.contains(l),
            None => false,
        }
    }

    /// Equal kind tables give equal sorts.
    pub proof fn lemma_sorts_follow_kinds(&self, other: &Store, var: u32, h: Trail)
        requires
            self.kinds == other.kinds,
        ensures
            self.sort_at(var, h) == other.sort_at(var, h),
    {
    }

    /// A variable of sort `Literal` carries no `Appendable`.
    pub proof fn lemma_literal_not_app(&self, var: u32)
        requires
            self.wf(),
            self.sort_at(var, u32::MAX) == Sort::Literal,
        ensures
            self.kinds.reading_at(var, u32::MAX) is Some,
            !self.kinds.reading_at(var, u32::MAX)->Some_0.is_app(),
    {
        let k = self.kinds.reading_at(var, u32::MAX)->Some_0;
        assert(self.kinds_ok(self.kinds.reading_at(var, u32::MAX)));
        k.lemma_literal_not_app();
    }

    /// Equal row kind tables give equal row sorts.
    pub proof fn lemma_row_sorts_follow_row_kinds(&self, other: &Store, var: u32, h: Trail)
        requires
            self.row_kinds == other.row_kinds,
        ensures
            self.row_sort_at(var, h) == other.row_sort_at(var, h),
    {
    }

    /// Equal type tables read the same.
    pub proof fn lemma_typ_at_follows_subst(&self, other: &Store)
        requires
            self.subst == other.subst,
        ensures
            forall|v: u32, h: Trail| self.typ_at(v, h) == other.typ_at(v, h),
    {
    }

    /// Equal lacks tables read the same.
    pub proof fn lemma_lacks_at_follows_lacks(&self, other: &Store)
        requires
            self.lacks == other.lacks,
        ensures
            forall|v: u32, h: Trail, l: Seq<char>| self.lacks_at(v, h, l) == other.lacks_at(v, h, l),
    {
    }

    /// Equal row tables read the same.
    pub proof fn lemma_row_at_follows_row_subst(&self, other: &Store)
        requires
            self.row_subst == other.row_subst,
        ensures
            forall|v: u32, h: Trail| self.row_at(v, h) == other.row_at(v, h),
    {
    }

    /// The tables the unifier reads and writes are read as they stand now.
    pub closed spec fn now(&self) -> bool {
        &&& self.subst.at_view() == u32::MAX
        &&& self.kinds.at_view() == u32::MAX
        &&& self.row_subst.at_view() == u32::MAX
        &&& self.row_kinds.at_view() == u32::MAX
        &&& self.lacks.at_view() == u32::MAX
        &&& self.self_defs.at_view() == u32::MAX
    }

    pub closed spec fn next_id(&self) -> u32 {
        self.next
    }

    pub closed spec fn spent(&self) -> bool {
        self.ids_spent
    }

    pub closed spec fn marks_at(&self) -> Marks {
        Marks {
            tys: self.subst.trail_pos(),
            rows: self.row_subst.trail_pos(),
            kinds: self.kinds.trail_pos(),
            row_kinds: self.row_kinds.trail_pos(),
        }
    }

    pub fn new() -> (s: Store)
        ensures
            s.wf(),
            s.next_id() == 0,
            !s.spent(),
    {
        let s = Store {
            next: 0,
            ids_spent: false,
            spent_reported: false,
            subst: Table::new(),
            row_subst: Table::new(),
            kinds: Table::new(),
            row_kinds: Table::new(),
            lacks: Table::untracked(),
            self_defs: Table::untracked(),
            receivers: Vec::new(),
        };
        proof {
            assert forall|v: u32, h: Trail| s.subst.reading_at(v, h) is None by {}
            assert(ranks(&s.subst, |z: u32| 0nat, 0nat)) by {
                assert forall|z: u32| #![trigger tt(&s.subst, z, u32::MAX)]
                    match tt(&s.subst, z, u32::MAX) {
                        Some(Typ::Var(w)) => (|z: u32| 0nat)(z) > (|z: u32| 0nat)(w),
                        _ => true,
                    } by {}
            }
        }
        s
    }

    /// The id the next variable gets.
    pub fn peek_id(&self) -> (v: TypeVar)
        ensures
            v == self.next_id(),
    {
        self.next
    }

    /// While ids last, the limit is the next id.
    pub proof fn lemma_limit_is_next(&self)
        requires
            self.wf(),
            self.next_id() < u32::MAX,
        ensures
            self.limit() == self.next_id() as int,
    {
    }

    /// An id at or above the limit has no entry in any table.
    pub proof fn lemma_unused_id(&self, v: u32)
        requires
            self.wf(),
            v >= self.limit(),
        ensures
            forall|h: Trail| #[trigger] self.kinds.reading_at(v, h) is None,
            forall|h: Trail| #[trigger] self.row_kinds.reading_at(v, h) is None,
            forall|h: Trail, l: Seq<char>| !#[trigger] self.lacks_at(v, h, l),
    {
        assert forall|h: Trail| #[trigger] self.kinds.reading_at(v, h) is None by {}
        assert forall|h: Trail| #[trigger] self.row_kinds.reading_at(v, h) is None by {}
        assert forall|h: Trail| #[trigger] self.lacks.reading_at(v, h) is None by {}
    }

    /// Hands out the next id.
    pub fn take_id(&mut self) -> (v: TypeVar)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            v == old(self).next_id(),
            v < final(self).limit(),
            old(self).limit() <= final(self).limit(),
            final(self).next_id() as int == if old(self).next_id() < u32::MAX {
                old(self).next_id() + 1
            } else {
                u32::MAX as int
            },
            final(self).subst == old(self).subst,
            final(self).row_subst == old(self).row_subst,
            final(self).kinds == old(self).kinds,
            final(self).row_kinds == old(self).row_kinds,
            final(self).lacks == old(self).lacks,
            final(self).self_defs == old(self).self_defs,
            final(self).now() == old(self).now(),
    {
        let v = self.next;
        if v == TypeVar::MAX - 1 {
            self.ids_spent = true;
        }
        self.next = if v < TypeVar::MAX {
            v + 1
        } else {
            v
        };
        proof {
            self.lemma_limit_grows(*old(self));
        }
        v
    }

    /// Ids that existed still do, once the limit grows.
    proof fn lemma_limit_grows(&self, older: Store)
        requires
            older.wf(),
            self.subst == older.subst,
            self.row_subst == older.row_subst,
            self.kinds == older.kinds,
            self.row_kinds == older.row_kinds,
            self.lacks == older.lacks,
            self.self_defs == older.self_defs,
            self.receivers == older.receivers,
            older.limit() <= self.limit(),
            self.ids_spent <==> self.next == u32::MAX,
        ensures
            self.wf(),
    {
        assert forall|v: u32, h: Trail| #![trigger self.subst.reading_at(v, h)]
            self.subst.reading_at(v, h) is Some implies v < self.limit() && self.ty_ok(
            self.subst.reading_at(v, h),
        ) by {
            let rc = self.subst.reading_at(v, h).unwrap();
            lemma_typ_below_mono(typ_of(*rc), older.limit(), self.limit());
        }
        assert forall|v: u32, h: Trail| #![trigger self.row_subst.reading_at(v, h)]
            self.row_subst.reading_at(v, h) is Some implies v < self.limit() && self.row_ok(
            self.row_subst.reading_at(v, h),
        ) by {
            let rc = self.row_subst.reading_at(v, h).unwrap();
            lemma_rw_below_mono(rw_of(*rc), older.limit(), self.limit());
        }
        assert forall|v: u32, h: Trail| #![trigger self.self_defs.reading_at(v, h)]
            self.self_defs.reading_at(v, h) is Some implies v < self.limit() && self.ty_ok(
            self.self_defs.reading_at(v, h),
        ) by {
            let rc = self.self_defs.reading_at(v, h).unwrap();
            lemma_typ_below_mono(typ_of(*rc), older.limit(), self.limit());
        }
    }

    /// Whether following bindings from variable to variable leads from `y` to `x`.
    fn chain_hits(&self, y: u32, x: u32) -> (r: bool)
        requires
            self.wf(),
            self.now(),
        ensures
            r == reach(&self.subst, y, x),
    {
        let ghost (rho, n) = choose|rho: spec_fn(u32) -> nat, n: nat| ranks(&self.subst, rho, n);
        let mut cur = y;
        loop
            invariant
                self.wf(),
                self.now(),
                ranks(&self.subst, rho, n),
                reach(&self.subst, y, x) == reach(&self.subst, cur, x),
            decreases rho(cur),
        {
            if cur == x {
                proof {
                    assert(chain(&self.subst, cur, x, 0));
                }
                return true;
            }
            proof {
                lemma_reach_unfold(&self.subst, cur, x);
            }
            let step = self.bound_ty(&cur);
            match step {
                None => return false,
                Some(rc) => {
                    let inner: &Ty = rc;
                    match inner {
                        Ty::Var(w) => {
                            cur = *w;
                        },
                        _ => return false,
                    }
                },
            }
        }
    }

    /// Binds the type variable `var` to `ty`. A variable bound to a variable does not lead back
    /// to itself (a checked assertion, as for a variable bound twice), so the bindings stay
    /// acyclic.
    pub fn bind_ty(&mut self, var: TypeVar, ty: Rc<Ty>)
        requires
            old(self).wf(),
            old(self).now(),
            var < old(self).limit(),
            typ_below(typ_of(*ty), old(self).limit()),
        ensures
            final(self).wf(),
            old(self).subst.reading_at(var, u32::MAX) is None,
            final(self).typ_at(var, u32::MAX) == Some(typ_of(*ty)),
            forall|v: u32, h: Trail|
                h <= old(self).subst.trail_pos() || v != var ==> final(self).typ_at(v, h)
                    == old(self).typ_at(v, h),
            final(self).limit() == old(self).limit(),
            final(self).kinds == old(self).kinds,
            final(self).row_subst == old(self).row_subst,
            final(self).row_kinds == old(self).row_kinds,
            final(self).lacks == old(self).lacks,
            final(self).now() == old(self).now(),
            final(self).self_defs == old(self).self_defs,
    {
        let was_bound = self.subst.contains_key(&var);
        proof {
            self.subst.lemma_reading_is_at_view(var);
        }
        check_unbound(was_bound);
        let tref: &Ty = &ty;
        let cyclic = match tref {
            Ty::Var(y) => self.chain_hits(*y, var),
            _ => false,
        };
        check_acyclic(cyclic);
        let ghost bound_typ = typ_of(*tref);
        self.subst.insert(var, ty);
        proof {
            lemma_acyclic_bind(&old(self).subst, &self.subst, var, bound_typ);
            assert forall|v: u32| #![trigger self.subst.taken_val(v)]
                self.subst.taken_val(v) is Some implies self.subst.reading_at(v, u32::MAX)
                == self.subst.taken_val(v) by {
                assert(self.subst.taken_val(v) == old(self).subst.taken_val(v));
                if v == var {
                    assert(old(self).subst.reading_at(var, u32::MAX) is None);
                }
            }
            assert forall|v: u32, h: Trail| #![trigger self.subst.reading_at(v, h)]
                self.subst.reading_at(v, h) is Some implies v < self.limit() && self.ty_ok(
                self.subst.reading_at(v, h),
            ) by {
                if h <= old(self).subst.trail_pos() || v != var {
                    assert(self.subst.reading_at(v, h) == old(self).subst.reading_at(v, h));
                }
            }
            assert(self.subst.reading_at(var, u32::MAX) is Some);
        }
    }

    /// Binds the row variable `var` to `row`.
    pub fn bind_row(&mut self, var: TypeVar, row: Rc<Row>)
        requires
            old(self).wf(),
            old(self).now(),
            var < old(self).limit(),
            rw_below(rw_of(*row), old(self).limit()),
        ensures
            final(self).wf(),
            old(self).row_subst.reading_at(var, u32::MAX) is None,
            final(self).row_at(var, u32::MAX) == Some(rw_of(*row)),
            forall|v: u32, h: Trail|
                h <= old(self).row_subst.trail_pos() || v != var ==> final(self).row_at(v, h)
                    == old(self).row_at(v, h),
            final(self).limit() == old(self).limit(),
            final(self).subst == old(self).subst,
            final(self).kinds == old(self).kinds,
            final(self).row_kinds == old(self).row_kinds,
            final(self).lacks == old(self).lacks,
            final(self).now() == old(self).now(),
            final(self).self_defs == old(self).self_defs,
    {
        let was_bound = self.row_subst.contains_key(&var);
        proof {
            self.row_subst.lemma_reading_is_at_view(var);
        }
        check_unbound(was_bound);
        self.row_subst.insert(var, row);
        proof {
            assert forall|v: u32| #![trigger self.row_subst.taken_val(v)]
                self.row_subst.taken_val(v) is Some implies self.row_subst.reading_at(v, u32::MAX)
                == self.row_subst.taken_val(v) by {
                assert(self.row_subst.taken_val(v) == old(self).row_subst.taken_val(v));
                if v == var {
                    assert(old(self).row_subst.reading_at(var, u32::MAX) is None);
                }
            }
            assert forall|v: u32, h: Trail| #![trigger self.row_subst.reading_at(v, h)]
                self.row_subst.reading_at(v, h) is Some implies v < self.limit() && self.row_ok(
                self.row_subst.reading_at(v, h),
            ) by {
                if h <= old(self).row_subst.trail_pos() || v != var {
                    assert(self.row_subst.reading_at(v, h) == old(self).row_subst.reading_at(v, h));
                }
            }
            assert(self.row_subst.reading_at(var, u32::MAX) is Some);
        }
    }

    /// The record a receiver variable stands for.
    pub fn get_self(&self, var: &TypeVar) -> (r: Option<&Rc<Ty>>)
        requires
            self.wf(),
            self.now(),
        ensures
            match r {
                Some(rc) => self.self_defs.reading_at(*var, u32::MAX) == Some(*rc),
                None => self.self_defs.reading_at(*var, u32::MAX) is None,
            },
    {
        proof {
            self.self_defs.lemma_reading_is_at_view(*var);
        }
        self.self_defs.get(var)
    }

    /// Every variable with a receiver definition is among `receivers`.
    pub proof fn lemma_receivers_cover(&self, var: u32)
        requires
            self.wf(),
            self.self_defs.reading_at(var, u32::MAX) is Some,
        ensures
            self.receivers@.contains(var),
    {
    }

    /// Records the record a receiver variable stands for.
    pub fn define_self(&mut self, var: TypeVar, ty: Rc<Ty>)
        requires
            old(self).wf(),
            var < old(self).limit(),
            typ_below(typ_of(*ty), old(self).limit()),
        ensures
            final(self).wf(),
            final(self).limit() == old(self).limit(),
    {
        self.self_defs.insert(var, ty);
        self.receivers.push(var);
        proof {
            assert forall|v: u32| #![trigger self.self_defs.reading_at(v, u32::MAX)]
                self.self_defs.reading_at(v, u32::MAX) is Some implies self.receivers@.contains(v) by {
                if v == var {
                    assert(self.receivers@[old(self).receivers@.len() as int] == v);
                } else {
                    assert(self.self_defs.reading_at(v, u32::MAX) == old(self).self_defs.reading_at(
                        v,
                        u32::MAX,
                    ));
                    assert(old(self).receivers@.contains(v));
                    let k = choose|k: int| 0 <= k < old(self).receivers@.len() && old(
                        self,
                    ).receivers@[k] == v;
                    assert(self.receivers@[k] == v);
                }
            }
            assert forall|v: u32, h: Trail| #![trigger self.self_defs.reading_at(v, h)]
                self.self_defs.reading_at(v, h) is Some implies v < self.limit() && self.ty_ok(
                self.self_defs.reading_at(v, h),
            ) by {
                if h <= old(self).self_defs.trail_pos() || v != var {
                    assert(self.self_defs.reading_at(v, h) == old(self).self_defs.reading_at(v, h));
                }
            }
        }
    }

    /// Sets the kinds of the type variable `var`.
    pub fn set_kinds(&mut self, var: TypeVar, kinds: Kinds)
        requires
            old(self).wf(),
            var < old(self).limit(),
            kinds.conflict_free(),
        ensures
            final(self).wf(),
            final(self).sort_at(var, u32::MAX) == kinds.sort(),
            final(self).kinds.reading_at(var, u32::MAX) == Some(kinds),
            forall|v: u32, h: Trail| v != var ==> final(self).kinds.reading_at(v, h) == old(self).kinds.reading_at(v, h),
            forall|v: u32, h: Trail|
                h <= old(self).kinds.trail_pos() || v != var ==> final(self).sort_at(v, h)
                    == old(self).sort_at(v, h),
            final(self).limit() == old(self).limit(),
            final(self).subst == old(self).subst,
            final(self).row_subst == old(self).row_subst,
            final(self).row_kinds == old(self).row_kinds,
            final(self).lacks == old(self).lacks,
            final(self).now() == old(self).now(),
            final(self).next_id() == old(self).next_id(),
            final(self).self_defs == old(self).self_defs,
    {
        self.kinds.insert(var, kinds);
        proof {
            assert forall|v: u32, h: Trail| #![trigger self.kinds.reading_at(v, h)]
                self.kinds.reading_at(v, h) is Some implies v < self.limit() && self.kinds_ok(
                self.kinds.reading_at(v, h),
            ) by {
                if h <= old(self).kinds.trail_pos() || v != var {
                    assert(self.kinds.reading_at(v, h) == old(self).kinds.reading_at(v, h));
                }
            }
            assert(self.kinds.reading_at(var, u32::MAX) is Some);
        }
    }

    /// Sets the kinds a row variable's fields must satisfy.
    pub fn set_row_kinds(&mut self, var: TypeVar, kinds: Kinds)
        requires
            old(self).wf(),
            var < old(self).limit(),
            kinds.conflict_free(),
        ensures
            final(self).wf(),
            final(self).row_sort_at(var, u32::MAX) == kinds.sort(),
            final(self).row_kinds.reading_at(var, u32::MAX) == Some(kinds),
            forall|v: u32, h: Trail| v != var ==> final(self).row_kinds.reading_at(v, h) == old(self).row_kinds.reading_at(v, h),
            forall|v: u32, h: Trail|
                h <= old(self).row_kinds.trail_pos() || v != var ==> final(self).row_sort_at(v, h)
                    == old(self).row_sort_at(v, h),
            final(self).limit() == old(self).limit(),
            final(self).subst == old(self).subst,
            final(self).row_subst == old(self).row_subst,
            final(self).kinds == old(self).kinds,
            final(self).lacks == old(self).lacks,
            final(self).now() == old(self).now(),
            final(self).next_id() == old(self).next_id(),
            final(self).self_defs == old(self).self_defs,
    {
        self.row_kinds.insert(var, kinds);
        proof {
            assert forall|v: u32, h: Trail| #![trigger self.row_kinds.reading_at(v, h)]
                self.row_kinds.reading_at(v, h) is Some implies v < self.limit()
                && self.kinds_ok(self.row_kinds.reading_at(v, h)) by {
                if h <= old(self).row_kinds.trail_pos() || v != var {
                    assert(self.row_kinds.reading_at(v, h) == old(self).row_kinds.reading_at(v, h));
                }
            }
            assert(self.row_kinds.reading_at(var, u32::MAX) is Some);
        }
    }

    /// Records the labels a row variable must never gain.
    pub fn ban_labels(&mut self, var: TypeVar, labels: BTreeSet<String>)
        requires
            old(self).wf(),
            var < old(self).limit(),
        ensures
            final(self).wf(),
            final(self).limit() == old(self).limit(),
    {
        self.lacks.insert(var, labels);
        proof {
            assert forall|v: u32, h: Trail| #![trigger self.lacks.reading_at(v, h)]
                self.lacks.reading_at(v, h) is Some implies v < self.limit() by {
                if h <= old(self).lacks.trail_pos() || v != var {
                    assert(self.lacks.reading_at(v, h) == old(self).lacks.reading_at(v, h));
                }
            }
        }
    }

    /// Takes the kinds of the type variable `var` out, returning them.
    pub fn take_kinds(&mut self, var: &u32) -> (r: Option<Kinds>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).limit() == old(self).limit(),
            r is Some ==> final(self).sort_at(*var, u32::MAX) == Sort::Any,
            r is None ==> *final(self) == *old(self),
            old(self).now() && old(self).kinds.reading_at(*var, u32::MAX) is Some ==> r is Some,
            forall|v: u32, h: Trail|
                h <= old(self).kinds.trail_pos() || v != *var ==> final(self).sort_at(v, h)
                    == old(self).sort_at(v, h),
            final(self).subst == old(self).subst,
            final(self).row_subst == old(self).row_subst,
            final(self).row_kinds == old(self).row_kinds,
            final(self).lacks == old(self).lacks,
            final(self).now() == old(self).now(),
            final(self).self_defs == old(self).self_defs,
            forall|v: u32| #![trigger final(self).kinds.reading_at(v, u32::MAX)]
                final(self).kinds.reading_at(v, u32::MAX) is Some ==> final(self).kinds.reading_at(
                    v,
                    u32::MAX,
                ) == old(self).kinds.reading_at(v, u32::MAX),
    {
        proof {
            self.kinds.lemma_reading_is_at_view(*var);
        }
        let r = self.kinds.remove(var);
        proof {
            assert forall|v: u32| #![trigger self.kinds.reading_at(v, u32::MAX)]
                self.kinds.reading_at(v, u32::MAX) is Some implies self.kinds.reading_at(v, u32::MAX)
                == old(self).kinds.reading_at(v, u32::MAX) by {
                if r is Some && v == *var && u32::MAX > old(self).kinds.trail_pos() {
                    assert(self.kinds.reading_at(v, u32::MAX) is None);
                }
            }
            if r is Some {
                assert forall|v: u32, h: Trail| #![trigger self.kinds.reading_at(v, h)]
                    self.kinds.reading_at(v, h) is Some implies v < self.limit() && self.kinds_ok(
                    self.kinds.reading_at(v, h),
                ) by {
                    if h <= old(self).kinds.trail_pos() || v != *var {
                        assert(self.kinds.reading_at(v, h) == old(self).kinds.reading_at(v, h));
                    }
                }
            }
        }
        r
    }

    /// Takes the kinds of the row variable `var` out, returning them.
    pub fn take_row_kinds(&mut self, var: &u32) -> (r: Option<Kinds>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).limit() == old(self).limit(),
            r is Some ==> final(self).row_sort_at(*var, u32::MAX) == Sort::Any,
            r is None ==> *final(self) == *old(self),
            old(self).now() && old(self).row_kinds.reading_at(*var, u32::MAX) is Some ==> r
                is Some,
            old(self).now() ==> final(self).row_sort_at(*var, u32::MAX) == Sort::Any,
            forall|v: u32, h: Trail|
                h <= old(self).row_kinds.trail_pos() || v != *var ==> final(self).row_sort_at(v, h)
                    == old(self).row_sort_at(v, h),
            final(self).subst == old(self).subst,
            final(self).row_subst == old(self).row_subst,
            final(self).kinds == old(self).kinds,
            final(self).lacks == old(self).lacks,
            final(self).now() == old(self).now(),
            final(self).self_defs == old(self).self_defs,
            forall|v: u32| #![trigger final(self).row_kinds.reading_at(v, u32::MAX)]
                final(self).row_kinds.reading_at(v, u32::MAX) is Some
                    ==> final(self).row_kinds.reading_at(v, u32::MAX)
                    == old(self).row_kinds.reading_at(v, u32::MAX),
    {
        proof {
            self.row_kinds.lemma_reading_is_at_view(*var);
        }
        let r = self.row_kinds.remove(var);
        proof {
            assert forall|v: u32| #![trigger self.row_kinds.reading_at(v, u32::MAX)]
                self.row_kinds.reading_at(v, u32::MAX) is Some implies self.row_kinds.reading_at(
                v,
                u32::MAX,
            ) == old(self).row_kinds.reading_at(v, u32::MAX) by {
                if r is Some && v == *var && u32::MAX > old(self).row_kinds.trail_pos() {
                    assert(self.row_kinds.reading_at(v, u32::MAX) is None);
                }
            }
            if r is Some {
                assert forall|v: u32, h: Trail| #![trigger self.row_kinds.reading_at(v, h)]
                    self.row_kinds.reading_at(v, h) is Some implies v < self.limit()
                    && self.kinds_ok(self.row_kinds.reading_at(v, h)) by {
                    if h <= old(self).row_kinds.trail_pos() || v != *var {
                        assert(self.row_kinds.reading_at(v, h) == old(self).row_kinds.reading_at(
                            v,
                            h,
                        ));
                    }
                }
            }
        }
        r
    }

    /// Whether the ids ran out since this was last asked, which the checker reports once.
    pub fn report_spent(&mut self) -> (r: bool)
        ensures
            *final(self) == (Store { spent_reported: final(self).spent_reported, ..*old(self) }),
            r ==> old(self).spent(),
    {
        let r = self.ids_spent && !self.spent_reported;
        if r {
            self.spent_reported = true;
        }
        r
    }

    /// Hands out ids from `first_free` on, for a harness that numbers its own variables.
    pub fn skip_ids_to(&mut self, first_free: TypeVar)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).limit() >= old(self).limit(),
    {
        if first_free > self.next {
            self.next = first_free;
            self.ids_spent = first_free == TypeVar::MAX;
        }
        proof {
            self.lemma_limit_grows(*old(self));
        }
    }

    /// Forgets the receiver definition of `var`.
    #[allow(unused_variables)]
    pub fn remove_self(&mut self, var: &TypeVar)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).limit() == old(self).limit(),
    {
        let removed = self.self_defs.remove(var);
        let ghost old_receivers = self.receivers;
        if removed.is_some() {
            self.receivers = without(&self.receivers, *var);
        }
        proof {
            old(self).self_defs.lemma_trail_room();
            assert forall|v: u32| #![trigger self.self_defs.reading_at(v, u32::MAX)]
                self.self_defs.reading_at(v, u32::MAX) is Some implies self.receivers@.contains(v) by {
                if removed is Some {
                    assert(self.self_defs.reading_at(*var, u32::MAX) is None);
                    assert(v != *var);
                    assert(self.self_defs.reading_at(v, u32::MAX) == old(self).self_defs.reading_at(
                        v,
                        u32::MAX,
                    ));
                    assert(old_receivers@.contains(v));
                } else {
                    assert(self.self_defs == old(self).self_defs);
                    assert(old_receivers@.contains(v));
                    assert(self.receivers == old_receivers);
                }
            }
            if removed is Some {
                assert forall|v: u32, h: Trail| #![trigger self.self_defs.reading_at(v, h)]
                    self.self_defs.reading_at(v, h) is Some implies v < self.limit() && self.ty_ok(
                    self.self_defs.reading_at(v, h),
                ) by {
                    if h <= old(self).self_defs.trail_pos() || v != *var {
                        assert(self.self_defs.reading_at(v, h) == old(self).self_defs.reading_at(
                            v,
                            h,
                        ));
                    }
                }
            }
        }
    }

    /// A variable reads as bound in the present exactly when its substitution cell holds a type.
    pub proof fn lemma_typ_at_some(&self, var: u32)
        ensures
            self.typ_at(var, u32::MAX) is Some <==> self.subst.reading_at(var, u32::MAX) is Some,
            self.row_at(var, u32::MAX) is Some <==> self.row_subst.reading_at(var, u32::MAX) is Some,
    {
    }

    /// A variable whose substitution cell reads alike in two stores is bound alike.
    pub proof fn lemma_bound_alike(&self, other: &Store, var: u32)
        ensures
            self.subst.reading_at(var, u32::MAX) == other.subst.reading_at(var, u32::MAX)
                ==> self.typ_at(var, u32::MAX) == other.typ_at(var, u32::MAX),
            self.row_subst.reading_at(var, u32::MAX) == other.row_subst.reading_at(var, u32::MAX)
                ==> self.row_at(var, u32::MAX) == other.row_at(var, u32::MAX),
    {
    }

    /// What held when the bound variables were last taken holds still.
    pub proof fn lemma_monotone(&self, var: u32)
        requires
            self.wf(),
        ensures
            self.subst.taken_val(var) is Some ==> self.subst.reading_at(var, u32::MAX)
                == self.subst.taken_val(var),
            self.row_subst.taken_val(var) is Some ==> self.row_subst.reading_at(var, u32::MAX)
                == self.row_subst.taken_val(var),
    {
    }

    /// A type variable that holds something other than it held when the bound variables were
    /// last taken is among the ones the next take will list.
    pub proof fn lemma_bound_since_take(&self, var: u32)
        requires
            self.wf(),
            self.subst.reading_at(var, u32::MAX) != self.subst.taken_val(var),
        ensures
            self.subst.pending().contains(var),
    {
        self.subst.lemma_changed_is_pending(var);
    }

    /// The same for a row variable.
    pub proof fn lemma_row_bound_since_take(&self, var: u32)
        requires
            self.wf(),
            self.row_subst.reading_at(var, u32::MAX) != self.row_subst.taken_val(var),
        ensures
            self.row_subst.pending().contains(var),
    {
        self.row_subst.lemma_changed_is_pending(var);
    }

    /// Stores whose substitutions read alike bind alike.
    pub proof fn lemma_bindings_by_readings(&self, other: &Store)
        requires
            forall|v: u32, h: Trail| self.subst.reading_at(v, h) == other.subst.reading_at(v, h),
            forall|v: u32, h: Trail|
                self.row_subst.reading_at(v, h) == other.row_subst.reading_at(v, h),
        ensures
            forall|v: u32, h: Trail| self.typ_at(v, h) == other.typ_at(v, h),
            forall|v: u32, h: Trail| self.row_at(v, h) == other.row_at(v, h),
    {
    }

    /// The type variables bound since the last call.
    pub fn take_bound_tys(&mut self) -> (list: Vec<TypeVar>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            list@ == old(self).subst.pending(),
            final(self).row_subst.pending() == old(self).row_subst.pending(),
            forall|v: u32, h: Trail| final(self).subst.reading_at(v, h) == old(self).subst.reading_at(v, h),
            forall|v: u32, h: Trail|
                final(self).row_subst.reading_at(v, h) == old(self).row_subst.reading_at(v, h),
            final(self).limit() == old(self).limit(),
            final(self).now() == old(self).now(),
            final(self).subst.pending() == Seq::<u32>::empty(),
            forall|v: u32| #[trigger] final(self).subst.taken_val(v) == old(self).subst.reading_at(
                v,
                u32::MAX,
            ),
    {
        let list = self.subst.take_newly_bound();
        proof {
            lemma_acyclic_by_readings(&old(self).subst, &self.subst);
            assert forall|v: u32, h: Trail| #![trigger self.subst.reading_at(v, h)]
                self.subst.reading_at(v, h) is Some implies v < self.limit() && self.ty_ok(
                self.subst.reading_at(v, h),
            ) by {
                assert(self.subst.reading_at(v, h) == old(self).subst.reading_at(v, h));
            }
        }
        list
    }

    /// The row variables bound since the last call.
    pub fn take_bound_rows(&mut self) -> (list: Vec<TypeVar>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            list@ == old(self).row_subst.pending(),
            forall|v: u32, h: Trail| final(self).row_subst.reading_at(v, h) == old(self).row_subst.reading_at(v, h),
            forall|v: u32, h: Trail|
                final(self).subst.reading_at(v, h) == old(self).subst.reading_at(v, h),
            final(self).subst.pending() == old(self).subst.pending(),
            forall|v: u32| #[trigger] final(self).subst.taken_val(v) == old(self).subst.taken_val(v),
            final(self).limit() == old(self).limit(),
            final(self).now() == old(self).now(),
            final(self).row_subst.pending() == Seq::<u32>::empty(),
            forall|v: u32| #[trigger] final(self).row_subst.taken_val(v) == old(
                self,
            ).row_subst.reading_at(v, u32::MAX),
    {
        let list = self.row_subst.take_newly_bound();
        proof {
            assert forall|v: u32, h: Trail| #![trigger self.row_subst.reading_at(v, h)]
                self.row_subst.reading_at(v, h) is Some implies v < self.limit() && self.row_ok(
                self.row_subst.reading_at(v, h),
            ) by {
                assert(self.row_subst.reading_at(v, h) == old(self).row_subst.reading_at(v, h));
            }
        }
        list
    }

    /// Drops the lists of kinds written since the last call.
    pub fn forget_new_kinds(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).subst == old(self).subst,
            final(self).row_subst == old(self).row_subst,
            final(self).limit() == old(self).limit(),
            final(self).now() == old(self).now(),
    {
        let _ = self.kinds.take_newly_bound();
        let _ = self.row_kinds.take_newly_bound();
        proof {
            assert forall|v: u32, h: Trail| #![trigger self.kinds.reading_at(v, h)]
                self.kinds.reading_at(v, h) is Some implies v < self.limit() && self.kinds_ok(
                self.kinds.reading_at(v, h),
            ) by {
                assert(self.kinds.reading_at(v, h) == old(self).kinds.reading_at(v, h));
            }
            assert forall|v: u32, h: Trail| #![trigger self.row_kinds.reading_at(v, h)]
                self.row_kinds.reading_at(v, h) is Some implies v < self.limit()
                && self.kinds_ok(self.row_kinds.reading_at(v, h)) by {
                assert(self.row_kinds.reading_at(v, h) == old(self).row_kinds.reading_at(v, h));
            }
        }
    }

    /// What the substitution binds `var` to.
    pub fn bound_ty(&self, var: &TypeVar) -> (r: Option<&Rc<Ty>>)
        requires
            self.wf(),
            self.now(),
        ensures
            match r {
                Some(rc) => self.typ_at(*var, u32::MAX) == Some(typ_of(**rc)) && typ_below(
                    typ_of(**rc),
                    self.limit(),
                ),
                None => self.typ_at(*var, u32::MAX) is None,
            },
    {
        let r = self.subst.get(var);
        proof {
            self.subst.lemma_reading_is_at_view(*var);
        }
        r
    }

    /// What the substitution binds the row variable `var` to.
    pub fn bound_row(&self, var: &TypeVar) -> (r: Option<&Rc<Row>>)
        requires
            self.wf(),
            self.now(),
        ensures
            match r {
                Some(rc) => self.row_at(*var, u32::MAX) == Some(rw_of(**rc)) && rw_below(
                    rw_of(**rc),
                    self.limit(),
                ),
                None => self.row_at(*var, u32::MAX) is None,
            },
    {
        let r = self.row_subst.get(var);
        proof {
            self.row_subst.lemma_reading_is_at_view(*var);
        }
        r
    }

    /// Whether the row variable `var` carries no kinds, so its sort is `Any`.
    pub fn row_unkinded(&self, var: &TypeVar) -> (r: bool)
        requires
            self.wf(),
            self.now(),
        ensures
            r ==> self.row_sort_at(*var, u32::MAX) == Sort::Any,
    {
        let r = !self.row_kinds.contains_key(var);
        proof {
            self.row_kinds.lemma_reading_is_at_view(*var);
        }
        r
    }

    /// Whether the row variable `var` lacks `label`.
    pub fn lacks_has(&self, var: &TypeVar, label: &String) -> (r: bool)
        requires
            self.wf(),
            self.now(),
        ensures
            r == self.lacks_at(*var, u32::MAX, label@),
    {
        let r = match self.lacks.get(var) {
            Some(set) => has_label(set, label),
            None => false,
        };
        proof {
            self.lacks.lemma_reading_is_at_view(*var);
        }
        r
    }

    /// Makes the row variable `to` lack every label the row variable `from` lacks, as a row
    /// variable does when it is bound to a row that ends in `to`.
    pub fn inherit_lacks(&mut self, from: &TypeVar, to: TypeVar)
        requires
            old(self).wf(),
            old(self).now(),
            to < old(self).limit(),
        ensures
            final(self).wf(),
            final(self).now(),
            final(self).limit() == old(self).limit(),
            final(self).subst == old(self).subst,
            final(self).row_subst == old(self).row_subst,
            final(self).kinds == old(self).kinds,
            final(self).row_kinds == old(self).row_kinds,
            forall|v: u32, l: Seq<char>|
                #[trigger] final(self).lacks_at(v, u32::MAX, l) == (old(self).lacks_at(
                    v,
                    u32::MAX,
                    l,
                ) || (v == to && old(self).lacks_at(*from, u32::MAX, l))),
            final(self).next_id() == old(self).next_id(),
            final(self).self_defs == old(self).self_defs,
    {
        proof {
            self.lacks.lemma_reading_is_at_view(*from);
            self.lacks.lemma_reading_is_at_view(to);
        }
        let merged = match self.lacks.get(from) {
            Some(set) => merge_labels(set, self.lacks.get(&to)),
            None => None,
        };
        if let Some(labels) = merged {
            self.lacks.insert(to, labels);
            proof {
                assert(self.lacks.reading_at(to, u32::MAX) is Some);
                assert forall|v: u32, h: Trail| #![trigger self.lacks.reading_at(v, h)]
                    self.lacks.reading_at(v, h) is Some implies v < self.limit() by {
                    if h <= old(self).lacks.trail_pos() || v != to {
                        assert(self.lacks.reading_at(v, h) == old(self).lacks.reading_at(v, h));
                    }
                }
            }
        }
    }

    /// Makes the row variable `var` lack `label` too.
    pub fn ban_label(&mut self, var: TypeVar, label: &String)
        requires
            old(self).wf(),
            old(self).now(),
            var < old(self).limit(),
        ensures
            final(self).wf(),
            final(self).now(),
            final(self).limit() == old(self).limit(),
            final(self).subst == old(self).subst,
            final(self).row_subst == old(self).row_subst,
            final(self).kinds == old(self).kinds,
            final(self).row_kinds == old(self).row_kinds,
            forall|v: u32, l: Seq<char>|
                #[trigger] final(self).lacks_at(v, u32::MAX, l) == (old(self).lacks_at(
                    v,
                    u32::MAX,
                    l,
                ) || (v == var && l == label@)),
            final(self).self_defs == old(self).self_defs,
    {
        proof {
            self.lacks.lemma_reading_is_at_view(var);
        }
        let labels = with_label(self.lacks.get(&var), label);
        self.lacks.insert(var, labels);
        proof {
            assert(self.lacks.reading_at(var, u32::MAX) is Some);
            assert forall|v: u32, h: Trail| #![trigger self.lacks.reading_at(v, h)]
                self.lacks.reading_at(v, h) is Some implies v < self.limit() by {
                if h <= old(self).lacks.trail_pos() || v != var {
                    assert(self.lacks.reading_at(v, h) == old(self).lacks.reading_at(v, h));
                }
            }
        }
    }

    /// Hands out three consecutive ids and returns the first, unless the ids are nearly spent.
    pub fn take_three_ids(&mut self) -> (r: Option<TypeVar>)
        requires
            old(self).wf(),
            old(self).now(),
        ensures
            final(self).wf(),
            final(self).now(),
            final(self).subst == old(self).subst,
            final(self).row_subst == old(self).row_subst,
            final(self).kinds == old(self).kinds,
            final(self).row_kinds == old(self).row_kinds,
            final(self).lacks == old(self).lacks,
            final(self).self_defs == old(self).self_defs,
            match r {
                Some(a) => a as int == old(self).limit() && final(self).limit() == old(
                    self,
                ).limit() + 3 && a + 3 < u32::MAX,
                None => *final(self) == *old(self),
            },
    {
        if self.ids_spent || self.next > TypeVar::MAX - 8 {
            return None;
        }
        let a = self.next;
        self.next = a + 3;
        proof {
            self.lemma_limit_grows(*old(self));
        }
        Some(a)
    }

    /// Variables at or above the limit do not exist: nothing is bound, kinded or lacking there.
    pub proof fn lemma_unbound_above(&self, v: u32)
        requires
            self.wf(),
            v >= self.limit(),
        ensures
            self.typ_at(v, u32::MAX) is None,
            self.row_at(v, u32::MAX) is None,
            self.sort_at(v, u32::MAX) == Sort::Any,
            self.row_sort_at(v, u32::MAX) == Sort::Any,
            forall|l: Seq<char>| !self.lacks_at(v, u32::MAX, l),
    {
        assert(self.subst.reading_at(v, u32::MAX) is None);
        assert(self.row_subst.reading_at(v, u32::MAX) is None);
        assert(self.kinds.reading_at(v, u32::MAX) is None);
        assert(self.row_kinds.reading_at(v, u32::MAX) is None);
        assert(self.lacks.reading_at(v, u32::MAX) is None);
    }

    /// A binding from a variable to a variable falls in rank.
    pub proof fn lemma_rank_edge(&self, rho: spec_fn(u32) -> nat, n: nat, z: u32, w: u32)
        requires
            ranks(&self.subst, rho, n),
            self.typ_at(z, u32::MAX) == Some(Typ::Var(w)),
        ensures
            rho(z) > rho(w),
    {
    }

    /// A rank is at most the bound.
    pub proof fn lemma_rank_bound(&self, rho: spec_fn(u32) -> nat, n: nat, z: u32)
        requires
            ranks(&self.subst, rho, n),
        ensures
            rho(z) <= n,
    {
    }

    /// The bindings of a well formed store are ranked.
    pub proof fn lemma_wf_ranks(&self)
        requires
            self.wf(),
        ensures
            exists|rho: spec_fn(u32) -> nat, n: nat| ranks(&self.subst, rho, n),
    {
    }

    /// A variable that is bound exists, and what it is bound to mentions only variables that exist.
    pub proof fn lemma_bound_below(&self, v: u32)
        requires
            self.wf(),
        ensures
            self.typ_at(v, u32::MAX) is Some ==> v < self.limit() && typ_below(
                self.typ_at(v, u32::MAX)->Some_0,
                self.limit(),
            ),
            self.row_at(v, u32::MAX) is Some ==> v < self.limit() && rw_below(
                self.row_at(v, u32::MAX)->Some_0,
                self.limit(),
            ),
    {
    }

    /// Whether `var` carries no kinds, so its sort is `Any`.
    pub fn is_unkinded(&self, var: &TypeVar) -> (r: bool)
        requires
            self.wf(),
            self.now(),
        ensures
            r ==> self.sort_at(*var, u32::MAX) == Sort::Any,
            r == (self.kinds.reading_at(*var, u32::MAX) is None),
    {
        let r = !self.kinds.contains_key(var);
        proof {
            self.kinds.lemma_reading_is_at_view(*var);
        }
        r
    }

    /// Whether `var` stands for a whole-number literal's type.
    pub fn is_literal(&self, var: &TypeVar) -> (r: bool)
        requires
            self.wf(),
            self.now(),
        ensures
            r == match self.kinds.reading_at(*var, u32::MAX) {
                Some(k) => k.is_lit(),
                None => false,
            },
    {
        match self.kinds_of(var) {
            Some(k) => k.is_literal(),
            None => false,
        }
    }

    /// The kinds the type variable `var` carries.
    #[allow(clippy::manual_map)]
    pub fn kinds_of(&self, var: &TypeVar) -> (r: Option<Kinds>)
        requires
            self.wf(),
            self.now(),
        ensures
            r == self.kinds.reading_at(*var, u32::MAX),
            r is Some ==> r->Some_0.conflict_free(),
            self.sort_at(*var, u32::MAX) == opt_sort(r),
    {
        let r = match self.kinds.get(var) {
            Some(k) => Some(*k),
            None => None,
        };
        proof {
            self.kinds.lemma_reading_is_at_view(*var);
        }
        r
    }

    /// The kinds the row variable `var` carries.
    #[allow(clippy::manual_map)]
    pub fn row_kinds_of(&self, var: &TypeVar) -> (r: Option<Kinds>)
        requires
            self.wf(),
            self.now(),
        ensures
            r == self.row_kinds.reading_at(*var, u32::MAX),
            r is Some ==> r->Some_0.conflict_free(),
            self.row_sort_at(*var, u32::MAX) == opt_sort(r),
    {
        let r = match self.row_kinds.get(var) {
            Some(k) => Some(*k),
            None => None,
        };
        proof {
            self.row_kinds.lemma_reading_is_at_view(*var);
        }
        r
    }

    /// Whether `var` is a receiver variable: one the unifier never binds, and unifies
    /// through the record it stands for.
    pub fn is_receiver(&self, var: &TypeVar) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.self_defs.reading(*var) is Some),
    {
        self.self_defs.contains_key(var)
    }

    /// Where every table stands now.
    pub fn mark(&self) -> (m: Marks)
        requires
            self.wf(),
        ensures
            m == self.marks_at(),
    {
        Marks {
            tys: self.subst.trail(),
            rows: self.row_subst.trail(),
            kinds: self.kinds.trail(),
            row_kinds: self.row_kinds.trail(),
        }
    }

    /// Reads the tables as they stood at `marks`. No read at an earlier position changes.
    pub fn view(&mut self, marks: Marks)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            forall|v: u32, h: Trail|
                final(self).typ_at(v, h) == old(self).typ_at(v, h) && final(self).row_at(v, h)
                    == old(self).row_at(v, h) && final(self).sort_at(v, h) == old(self).sort_at(
                    v,
                    h,
                ) && final(self).row_sort_at(v, h) == old(self).row_sort_at(v, h),
            final(self).marks_at() == old(self).marks_at(),
            final(self).limit() == old(self).limit(),
    {
        self.subst.view(marks.tys);
        self.row_subst.view(marks.rows);
        self.kinds.view(marks.kinds);
        self.row_kinds.view(marks.row_kinds);
        proof {
            lemma_acyclic_by_readings(&old(self).subst, &self.subst);
        }
    }
}

} // verus!

impl Default for Store {
    fn default() -> Self {
        Store::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    fn store_with_ids(n: u32) -> Store {
        let mut store = Store::new();
        for _ in 0..n {
            store.take_id();
        }
        store
    }

    #[test]
    fn a_chain_of_variables_bound_to_variables_is_allowed() {
        let mut store = store_with_ids(4);
        store.bind_ty(0, Rc::new(Ty::Var(1)));
        store.bind_ty(1, Rc::new(Ty::Var(2)));
        store.bind_ty(3, Rc::new(Ty::Var(2)));
        assert!(matches!(store.bound_ty(&1).map(|t| &**t), Some(Ty::Var(2))));
    }

    #[test]
    #[should_panic(expected = "leads back to it")]
    fn a_variable_bound_to_itself_stops() {
        let mut store = store_with_ids(1);
        store.bind_ty(0, Rc::new(Ty::Var(0)));
    }

    #[test]
    #[should_panic(expected = "leads back to it")]
    fn a_variable_bound_to_the_start_of_its_own_chain_stops() {
        let mut store = store_with_ids(3);
        store.bind_ty(0, Rc::new(Ty::Var(1)));
        store.bind_ty(1, Rc::new(Ty::Var(2)));
        store.bind_ty(2, Rc::new(Ty::Var(0)));
    }

    #[test]
    fn a_recursive_type_may_mention_its_own_binder() {
        let mut store = store_with_ids(1);
        let rec = Ty::Rec(0, Arc::new(Ty::Func(vec![Ty::Var(0)], Arc::new(Ty::Int))));
        store.bind_ty(0, Rc::new(rec));
        assert!(store.bound_ty(&0).is_some());
    }
}
