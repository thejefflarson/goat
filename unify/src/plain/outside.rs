//! The seam between the plain fragment and the rest of the unifier: what a type's head shows, what a
//! run of the plain unifier reports, and [`Outside`], which takes the pairs the fragment leaves.

use super::*;
use vstd::prelude::*;

verus! {

/// Whether the head shows a constructor the plain fragment leaves to the rest of the unifier.
pub open spec fn outside(t: Ty) -> bool {
    matches!(t, Ty::Rec(..))
}

/// What the result of a function type reads as.
pub open spec fn ret_typ(t: Ty) -> Typ {
    typ_of(*t->Func_1)
}

pub proof fn lemma_args_of(t: Ty, n: nat)
    requires
        t is Func,
        n <= t->Func_0@.len(),
    ensures
        args_of(t, n).len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] args_of(t, n)[i] == typ_of(t->Func_0@[i]),
    decreases n,
{
    if n > 0 {
        lemma_args_of(t, (n - 1) as nat);
    }
}

/// The arguments and result of a function type, and what they read as.
pub(super) proof fn lemma_func_parts(t: Ty, n: int)
    requires
        t is Func,
        typ_below(typ_of(t), n),
    ensures
        typ_of(t) == Typ::Func(args_of(t, t->Func_0@.len()), Box::new(typ_of(*t->Func_1))),
        args_of(t, t->Func_0@.len()).len() == t->Func_0@.len(),
        forall|i: int|
            0 <= i < t->Func_0@.len() ==> #[trigger] args_of(t, t->Func_0@.len())[i] == typ_of(
                t->Func_0@[i],
            ) && typ_below(typ_of(t->Func_0@[i]), n),
        typ_below(typ_of(*t->Func_1), n),
{
    lemma_args_of(t, t->Func_0@.len());
    assert(typ_of(t) == Typ::Func(args_of(t, t->Func_0@.len()), Box::new(typ_of(*t->Func_1))));
    let xs = args_of(t, t->Func_0@.len());
    assert(typ_below(Typ::Func(xs, Box::new(typ_of(*t->Func_1))), n));
    reveal_with_fuel(typ_below, 2);
    assert forall|i: int|
        0 <= i < t->Func_0@.len() implies #[trigger] typ_below(typ_of(t->Func_0@[i]), n) by {
        assert(xs.len() == t->Func_0@.len());
        let tf = Typ::Func(xs, Box::new(typ_of(*t->Func_1)));
        assert(typ_below(tf, n));
        assert(0 <= i < tf->Func_0.len());
        assert(typ_below(tf->Func_0[i], n));
        assert(typ_below(xs[i], n));
    }
}

/// Where a type's chain of bindings ends.
pub enum Head {
    /// The type itself is where it ends.
    Itself,
    Shared(Rc<Ty>),
    /// The walk did not end within `u32::MAX` bindings.
    Lost,
}

/// Follows the substitution from `t` to a constructor or an unbound variable.
pub fn head(s: &Store, t: &Ty) -> (r: Head)
    requires
        s.wf(),
        s.now(),
    ensures
        match r {
            Head::Itself => res(s, typ_of(*t)) == Some(typ_of(*t)),
            Head::Shared(rc) => res(s, typ_of(*t)) == Some(typ_of(*rc)) && typ_below(
                typ_of(*rc),
                s.limit(),
            ),
            Head::Lost => !settles(s, typ_of(*t), u32::MAX as nat),
        },
{
    match t {
        Ty::Var(v) => match s.bound_ty(v) {
            None => {
                proof {
                    lemma_res_of_stuck(s, typ_of(*t));
                }
                Head::Itself
            },
            Some(first) => {
                let mut cur: Rc<Ty> = Rc::clone(first);
                let mut steps: u32 = 0;
                proof {
                    reveal_with_fuel(res_k, 2);
                    assert(typ_of(*t) == Typ::Var(*v));
                }
                while steps < u32::MAX
                    invariant
                        s.wf(),
                        s.now(),
                        res_k(s, typ_of(*t), (steps + 1) as nat) == typ_of(*cur),
                        typ_below(typ_of(*cur), s.limit()),
                        !settles(s, typ_of(*t), steps as nat),
                    decreases u32::MAX - steps,
                {
                    match &*cur {
                        Ty::Var(n) => match s.bound_ty(n) {
                            Some(next) => {
                                proof {
                                    reveal_with_fuel(res_k, 2);
                                    lemma_res_k_step(s, typ_of(*t), (steps + 1) as nat);
                                    assert(typ_of(*cur) == Typ::Var(*n));
                                }
                                cur = Rc::clone(next);
                                steps += 1;
                            },
                            None => {
                                proof {
                                    lemma_res_is(s, typ_of(*t), (steps + 1) as nat);
                                }
                                return Head::Shared(cur);
                            },
                        },
                        _ => {
                            proof {
                                lemma_res_is(s, typ_of(*t), (steps + 1) as nat);
                            }
                            return Head::Shared(cur);
                        },
                    }
                }
                Head::Lost
            },
        },
        _ => {
            proof {
                lemma_res_of_stuck(s, typ_of(*t));
            }
            Head::Itself
        },
    }
}

#[verifier::external_body]
pub(super) fn var_ty(v: TypeVar) -> (t: Ty)
    ensures
        typ_of(t) == Typ::Var(v),
{
    Ty::Var(v)
}

/// A copy of `t`, which reads as `t` does.
#[verifier::external_body]
pub(super) fn copy_ty(t: &Ty) -> (r: Ty)
    ensures
        typ_of(r) == typ_of(*t),
{
    t.clone()
}

/// What a call of [`unify_plain`] did, beyond the store.
pub struct Run {
    /// No failure was raised.
    pub clean: bool,
    /// Every node the call met was in the plain fragment, so the rest of the unifier was not
    /// called and the substitution only grew.
    pub plain: bool,
    /// A constructor clash or an arity failure was raised.
    pub refuted: bool,
    /// A recursive type was unfolded or met again, or an entry of uncertain presence was
    /// unified. The claims about substitutions (`respects`, `refuted`) leave such a call out:
    /// `apply` treats a recursive type as a constant, which the unfolding does not, and
    /// `req.rs` reads an entry of uncertain presence as the end of its row.
    pub unclaimed: bool,
    /// Why a run that is not plain and not refuted gave up, for statement A's lemma
    /// (`lemma_statement_a`), which assumes each of these away.
    pub gap: Ghost<Gap>,
}

/// The causes of an escape that statement A's lemma takes as hypotheses.
// Constructed only in ghost code, which a normal build erases.
#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
pub enum Gap {
    /// None: the run is plain, refuted, or outside the fragment.
    None,
    /// Fuel ran out, a head was `Lost`, a budget was spent (`within_budget`, a spine, a walk's
    /// work or depth).
    Limit,
    /// The occurs check hit: the pair needs a type that contains itself.
    Cycle,
    /// `Ordered` refused a type its reading as `Any` lets through (D5).
    Ordered,
    /// The run met an entry of uncertain presence, whose claims are V3c's (#1021).
    Maybe,
    /// The mirrored order against a row that ends in an open row variable (V4b).
    Mirror,
    /// An arm not yet moved into the plain fragment or refuted at its site.
    Open,
    /// A part of the run met a store or a pair outside the fragment. No run that starts inside
    /// the fragment has it: every plain step keeps `frag_store`.
    Left,
}

/// A run that is not plain was refuted, or gave up for a reason in its `gap`.
pub open spec fn excused(r: Run) -> bool {
    r.plain || (r.refuted && !r.unclaimed) || r.gap@ != Gap::None
}

/// The gap of a run whose first part that is not plain is `c`, when `lost` says an earlier part
/// was unclaimed: a refutation of `c` then claims nothing for the whole.
pub open spec fn gap_after(lost: bool, c: Run) -> Gap {
    if c.plain {
        Gap::None
    } else if c.gap@ != Gap::None {
        c.gap@
    } else if !(c.refuted && !c.unclaimed) {
        Gap::Left
    } else if lost {
        Gap::Maybe
    } else {
        Gap::None
    }
}

/// What [`Outside::assume`] did with a pair of recursive types.
pub enum Assume {
    /// The two are the same type.
    Same,
    /// The set of assumed pairs is full.
    TooMany,
    /// The pair was in the set already.
    Hit,
    /// The pair was new, and is in the set now.
    New,
}

/// What the rest of the unifier does for [`unify_plain`]: the budget, the
/// failures it raises and the nodes outside the plain fragment.
pub trait Outside {
    /// The pairs of types the unifier is unifying or has unified, within one top-level unify,
    /// as the types they read as.
    open spec fn assumed(&self) -> Set<(Typ, Typ)> {
        Set::empty()
    }

    /// Whether `ty` is small enough to bind a variable to.
    fn within_budget(&mut self, store: &mut Store, ty: &Ty) -> bool
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Called just before `var` is bound to `ty`, which it does not change: where the rest of the
    /// unifier holds that no variable a scheme quantifies is bound any way the environment
    /// index does not allow for.
    fn binding(&mut self, store: &Store, var: TypeVar, ty: &Ty)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Called just before the row variable `var` is bound, which it does not change.
    fn row_binding(&mut self, var: TypeVar)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Notes that `var` was bound to a type.
    fn note_bound(&mut self, var: TypeVar)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Reports a spent budget.
    fn too_complex(&mut self, store: &mut Store)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of two constructors that differ.
    fn clash(&mut self, store: &mut Store, a: &Ty, b: &Ty)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of a scalar kind (`Literal` or `Ordered`) asked of the type `t`, which
    /// is not a number: the variable keeps its kinds and stays unbound.
    fn not_number(&mut self, store: &mut Store, t: &Ty, found_is_number: bool)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of two method flags that are different constants.
    fn method_flag(&mut self, store: &mut Store, label: &str)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of two functions that take different numbers of arguments.
    fn arity(&mut self, store: &mut Store, a: &Ty, b: &Ty)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of `label`, an entry of the open side `a`, which the closed row `b`
    /// does not have (`UnifyFailure::Unexpected`). `variant` says which kind of row the two are.
    fn unexpected_label(&mut self, store: &mut Store, label: &str, a: &Row, b: &Row, variant: bool)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Raises the failure of `label`, an entry of `b` that the closed row `a` does not have
    /// (`UnifyFailure::Missing`).
    fn missing_label(&mut self, store: &mut Store, label: &str, a: &Row, b: &Row, variant: bool)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Whether `row` is small enough to bind a row variable to.
    fn within_row_budget(&mut self, store: &mut Store, row: &Row) -> bool
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Notes that `surface` grew the row variable `grown`, taking the ids `first` to `first + 2`.
    fn surfaced(&mut self, grown: TypeVar, first: TypeVar)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Notes that a pair of records was unified, and whether the plain fragment kept all of it.
    fn note_rows(&mut self, plain: bool)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Whether no substitution makes the two field types equal (`Unifier::fields_clash`). Soundness
    /// does not depend on the answer: it decides only whether the entries are settled as absent.
    fn fields_clash(&mut self, store: &mut Store, a: &Ty, b: &Ty) -> bool
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Records that the entries labeled `label` were decided absent because their fields clash.
    fn forced_absent(&mut self, store: &mut Store, label: &str, a: &Ty, b: &Ty)
        ensures
            *final(store) == *old(store),
            final(self).assumed() == old(self).assumed(),
    ;

    /// Marks where the failures of one record entry's field start.
    fn entry_start(&mut self) -> usize
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Notes, on the failures raised since `start`, where the entry was written.
    fn entry_done(&mut self, start: usize, a: &Origin, b: &Origin)
        ensures
            final(self).assumed() == old(self).assumed(),
    ;

    /// Looks `(a, b)` up among the assumed pairs: whether the two are the same type, the set is
    /// full, the pair is there, or it was new and is there now.
    fn assume(&mut self, a: &Ty, b: &Ty) -> (r: Assume)
        ensures
            match r {
                Assume::Same => typ_of(*a) == typ_of(*b) && final(self).assumed() == old(
                    self,
                ).assumed(),
                Assume::TooMany => final(self).assumed() == old(self).assumed(),
                Assume::Hit => old(self).assumed().contains((typ_of(*a), typ_of(*b)))
                    && final(self).assumed() == old(self).assumed(),
                Assume::New => !old(self).assumed().contains((typ_of(*a), typ_of(*b)))
                    && final(self).assumed() == old(self).assumed().insert(
                    (typ_of(*a), typ_of(*b)),
                ),
            },
    ;

    /// Unifies a pair of record rows the plain fragment does not cover, by the rest of the
    /// unifier, from this pair on. It may write any table, and leaves the store well formed. A
    /// store with `lacks_kept` still has it (trusted: see the README).
    fn escape_row(&mut self, store: &mut Store, a: &Row, b: &Row, variant: bool)
        requires
            old(store).wf(),
            old(store).now(),
            rw_below(rw_of(*a), old(store).limit()),
            rw_below(rw_of(*b), old(store).limit()),
        ensures
            final(store).wf(),
            final(store).now(),
            final(store).limit() >= old(store).limit(),
            lacks_kept(&*old(store)) ==> lacks_kept(&*final(store)),
    ;

    /// Unifies a pair the plain fragment does not cover, by the rest of the unifier. It may
    /// write any table, and leaves the store well formed. A store with `lacks_kept` still has it
    /// (trusted: see the README).
    fn escape(&mut self, store: &mut Store, a: &Ty, b: &Ty)
        requires
            old(store).wf(),
            old(store).now(),
            typ_below(typ_of(*a), old(store).limit()),
            typ_below(typ_of(*b), old(store).limit()),
        ensures
            final(store).wf(),
            final(store).now(),
            final(store).limit() >= old(store).limit(),
            lacks_kept(&*old(store)) ==> lacks_kept(&*final(store)),
    ;
}

} // verus!
