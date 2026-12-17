//! The built-in constraints a type variable can carry, Elm-style. A user never
//! writes one: `==` and `<` put `Eq` on their operands, `+ - *` put `Numeric`, `/`
//! puts `Ordered`, and unification checks each against the type the
//! variable is bound to.

use crate::types::ty::Ty;
use vstd::prelude::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Any type with no function inside it: what `==` and `<` compare (ADR 0036).
    Eq,
    /// `String`, or a list.
    Appendable,
    /// `Int` or `Float`, or a record whose fields are all `Numeric`.
    Numeric,
    /// `Int` or `Float`.
    Ordered,
    /// The type of a whole-number literal: `Ordered`, and `Int` unless the
    /// context makes it `Float` (ADR 0017).
    Literal,
    /// What `/` works at: `Numeric`, and a scalar of this kind is a `Float`,
    /// never an `Int` (ADR 0012).
    Quot,
}

verus! {

/// The set of constraints on one variable. `Numeric`, `Ordered` and `Literal`
/// each exclude `Appendable`.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Kinds {
    eq: bool,
    appendable: bool,
    numeric: bool,
    ordered: bool,
    literal: bool,
    quot: bool,
}

/// `sort` of `proofs/Calculus/Defs.v`.
#[cfg(verus_keep_ghost)]
pub enum Sort {
    Any,
    Eq,
    Numeric,
    Literal,
    Quot,
}

/// The constructors with no parts, which a kinded variable can be bound to without pushing its
/// kinds anywhere.
#[verifier::external_derive]
#[derive(Clone, Copy)]
pub enum Leaf {
    Int,
    Float,
    Str,
    Bool,
    Unit,
}

/// `finer` of `proofs/Calculus/Defs.v`: a variable of sort `a` may stand wherever one of sort `b` is asked.
pub open spec fn finer(a: Sort, b: Sort) -> bool {
    a == b || b == Sort::Any || (a == Sort::Literal && b != Sort::Quot) || (a == Sort::Numeric && b
        == Sort::Eq) || (a == Sort::Quot && (b == Sort::Numeric || b == Sort::Eq))
}

/// The sort of a variable that may carry no kinds.
pub open spec fn opt_sort(k: Option<Kinds>) -> Sort {
    match k {
        Some(k) => k.sort(),
        None => Sort::Any,
    }
}

pub proof fn lemma_finer_trans(a: Sort, b: Sort, c: Sort)
    requires
        finer(a, b),
        finer(b, c),
    ensures
        finer(a, c),
{
}

/// `sat` of `proofs/Calculus/Defs.v` for a constructor with no parts.
pub open spec fn leaf_sat(k: Sort, l: Leaf) -> bool {
    match l {
        Leaf::Int => k != Sort::Quot,
        Leaf::Float => true,
        Leaf::Str | Leaf::Bool | Leaf::Unit => k == Sort::Any || k == Sort::Eq,
    }
}

pub proof fn lemma_leaf_sat_finer(a: Sort, b: Sort, l: Leaf)
    requires
        finer(a, b),
        leaf_sat(a, l),
    ensures
        leaf_sat(b, l),
{
}

impl Kinds {
    /// The set names no number kind together with `Appendable`.
    pub closed spec fn conflict_free(self) -> bool {
        !((self.numeric || self.ordered || self.literal) && self.appendable)
    }

    /// The sort of `proofs/Calculus/Defs.v` the set stands for: the finest of its kinds that has one.
    pub closed spec fn sort(self) -> Sort {
        if self.quot {
            Sort::Quot
        } else if self.literal {
            Sort::Literal
        } else if self.numeric {
            Sort::Numeric
        } else if self.eq {
            Sort::Eq
        } else {
            Sort::Any
        }
    }

    /// Whether every kind in the set accepts the constructor, as `Unifier::constrain` decides it.
    pub fn allows(self, l: Leaf) -> (r: bool)
        ensures
            r ==> leaf_sat(self.sort(), l),
            !r && self.fragment() ==> self.rules_out_leaf(l) || self.ordered_refuses(l),
            l is Float && !self.is_app() ==> r,
    {
        let number = matches!(l, Leaf::Int | Leaf::Float);
        (!self.appendable || matches!(l, Leaf::Str)) && (!(self.numeric || self.ordered
            || self.literal) || number) && (!self.quot || matches!(l, Leaf::Float))
    }

    /// Whether a record can satisfy every kind in the set: `Eq`, `Numeric` and `Quot` can be
    /// asked of its fields, the others cannot.
    pub fn fits_record(self) -> (r: bool)
        ensures
            r == self.fits(),
            r ==> self.sort() != Sort::Literal,
            !r && self.fragment() ==> self.rules_out_record() || self.record_unseen_by_sort(),
    {
        !self.appendable && !self.ordered && !self.literal
    }

    /// The sort of the set rules out the constructor: no type that satisfies the sort is that
    /// constructor. `Eq` rules out nothing here, and `Appendable` and `Ordered` have no sort.
    pub closed spec fn rules_out_leaf(self, l: Leaf) -> bool {
        (self.quot && !(l is Float)) || ((self.literal || self.numeric) && (l is Str || l is Bool
            || l is Unit))
    }

    pub fn refutes_leaf(self, l: Leaf) -> (r: bool)
        ensures
            r == self.rules_out_leaf(l),
            r ==> !leaf_sat(self.sort(), l),
    {
        let non_number = matches!(l, Leaf::Str | Leaf::Bool | Leaf::Unit);
        (self.quot && !matches!(l, Leaf::Float)) || ((self.literal || self.numeric) && non_number)
    }

    /// Whether the set asks nothing but `Eq`, the one kind a foreign type or a variant can meet.
    pub fn asks_only_eq(self) -> (r: bool)
        ensures
            r ==> self.sort() == Sort::Any || self.sort() == Sort::Eq,
            r ==> self.fits(),
            !r && self.fragment() ==> self.rules_out_eq_types() || self.ordered_refuses_eq_types(),
    {
        !self.appendable && !self.numeric && !self.ordered && !self.literal && !self.quot
    }

    /// The sort of the set rules out a foreign type and a variant: it is `Numeric`, `Literal` or
    /// `Quot`.
    pub closed spec fn rules_out_eq_types(self) -> bool {
        self.numeric || self.literal || self.quot
    }

    /// `Ordered` refuses a foreign type and a variant, which its reading as `Any` lets through.
    pub closed spec fn ordered_refuses_eq_types(self) -> bool {
        self.ordered
    }

    pub fn refutes_eq_types(self) -> (r: bool)
        ensures
            r == self.rules_out_eq_types(),
            r ==> self.sort() != Sort::Any && self.sort() != Sort::Eq,
    {
        self.numeric || self.literal || self.quot
    }

    /// The sort of the set rules out a function, which only `Any` lets through.
    pub closed spec fn rules_out_func(self) -> bool {
        self.eq || self.numeric || self.literal || self.quot
    }

    /// `Ordered` refuses a function, which its reading as `Any` lets through.
    pub closed spec fn ordered_refuses_func(self) -> bool {
        self.ordered
    }

    pub fn refutes_func(self) -> (r: bool)
        ensures
            r == self.rules_out_func(),
            r ==> self.sort() != Sort::Any,
    {
        self.eq || self.numeric || self.literal || self.quot
    }

    /// Whether the set asks nothing, so that `Unifier::constrain` accepts a function.
    pub fn takes_func(self) -> (r: bool)
        ensures
            r ==> self.sort() == Sort::Any,
            !r && self.fragment() ==> self.rules_out_func() || self.ordered_refuses_func(),
    {
        !self.appendable && !self.eq && !self.numeric && !self.ordered && !self.literal
            && !self.quot
    }

    /// `Ordered` refuses a constructor that is not a number, which its reading as `Any` lets through.
    pub closed spec fn ordered_refuses(self, l: Leaf) -> bool {
        self.ordered && (l is Str || l is Bool || l is Unit)
    }

    /// `fits_record` refuses a record for `Ordered`, or for `Literal` with `Quot`, though the sort
    /// of the set (`Any`, `Eq`, `Numeric` or `Quot`) lets it through.
    pub closed spec fn record_unseen_by_sort(self) -> bool {
        self.ordered || (self.literal && self.quot)
    }

    /// The sort of the set rules out a record, which `Literal` does.
    pub closed spec fn rules_out_record(self) -> bool {
        self.literal && !self.quot
    }

    pub fn refutes_record(self) -> (r: bool)
        ensures
            r == self.rules_out_record(),
            r ==> self.sort() == Sort::Literal,
    {
        self.literal && !self.quot
    }

    /// The set is inside statement A's fragment: no `Appendable`, which the sorts leave out.
    /// `Ordered` reads as `Any` and `sort` prefers `Quot` to `Literal`, so a refusal that only
    /// `Ordered` or `Literal` with `Quot` explains (`allows`, `fits_record`) is named in the
    /// ensures there and is not a refutation.
    pub closed spec fn fragment(self) -> bool {
        !self.appendable
    }

    /// Whether a record can satisfy every kind in the set, as a spec.
    pub closed spec fn fits(self) -> bool {
        !self.appendable && !self.ordered && !self.literal
    }

    pub proof fn lemma_fits_fragment(self)
        requires
            self.fits(),
        ensures
            self.fragment(),
    {
    }

    /// `scalar_only` as a spec.
    pub closed spec fn only_scalar(self) -> bool {
        !self.eq && !self.appendable && !self.numeric && !self.quot && (self.literal
            != self.ordered)
    }

    /// Whether the set is `Literal` alone or `Ordered` alone, which the unifier refuses to bind
    /// to anything but a number without changing the store (`Kinds::is_scalar`).
    pub fn scalar_only(self) -> (r: bool)
        ensures
            r ==> self.sort() == Sort::Literal || self.sort() == Sort::Any,
            r == self.only_scalar(),
    {
        !self.eq && !self.appendable && !self.numeric && !self.quot && (self.literal
            != self.ordered)
    }

    /// The set names `Appendable`.
    pub closed spec fn is_app(self) -> bool {
        self.appendable
    }

    /// Whether the set names `Appendable`.
    pub fn appendable(self) -> (r: bool)
        ensures
            r == self.is_app(),
    {
        self.appendable
    }

    /// What a field of a record or tag payload must satisfy when the whole does: everything but
    /// `Appendable`, which is about the whole's shape. The sort ignores `Appendable`.
    pub fn for_fields(self) -> (r: Kinds)
        ensures
            r.sort() == self.sort(),
            self.conflict_free() ==> r.conflict_free(),
            r.fragment(),
            self.fits() ==> r.fits(),
    {
        Kinds {
            eq: self.eq,
            appendable: false,
            numeric: self.numeric,
            ordered: self.ordered,
            literal: self.literal,
            quot: self.quot,
        }
    }

    /// Whether the variable is a whole-number literal's type, which falls back to `Int` if
    /// nothing makes it `Float`.
    pub fn is_literal(self) -> (r: bool)
        ensures
            r == self.is_lit(),
    {
        self.literal
    }

    /// The set names `Literal`.
    pub closed spec fn is_lit(self) -> bool {
        self.literal
    }

    /// Whether the set reads as sort `Literal`.
    pub fn has_literal_sort(self) -> (r: bool)
        ensures
            r == (self.sort() == Sort::Literal),
    {
        self.literal && !self.quot
    }

    /// Whether the set reads as sort `Quot`.
    pub fn has_quot_sort(self) -> (r: bool)
        ensures
            r == (self.sort() == Sort::Quot),
    {
        self.quot
    }

    /// Whether one set reads as `Literal` and the other as `Quot`, neither with `Appendable`.
    /// No sort is finer than both, and `Float` is the one type that satisfies both, so the two
    /// variables meet at `Float` (`meet_float` in `proofs/Inference/Infer.v`).
    pub closed spec fn meet_at_float_spec(self, other: Option<Kinds>) -> bool {
        match other {
            Some(o) => !self.appendable && !o.appendable && ((self.literal && !self.quot && o.quot)
                || (self.quot && o.literal && !o.quot)),
            None => false,
        }
    }

    pub fn meet_at_float(self, other: Option<Kinds>) -> (r: bool)
        ensures
            r == self.meet_at_float_spec(other),
            r ==> other is Some && !self.is_app() && !other->Some_0.is_app(),
            r ==> (self.sort() == Sort::Literal && other->Some_0.sort() == Sort::Quot) || (
            self.sort() == Sort::Quot && other->Some_0.sort() == Sort::Literal),
    {
        match other {
            Some(o) => !self.appendable && !o.appendable && ((self.literal && !self.quot && o.quot)
                || (self.quot && o.literal && !o.quot)),
            None => false,
        }
    }

    pub proof fn lemma_literal_not_app(self)
        requires
            self.sort() == Sort::Literal,
            self.conflict_free(),
        ensures
            !self.is_app(),
    {
    }

    /// The set with the kinds of both, as `constrain` builds it by adding one kind at a time, or
    /// `None` when the two conflict or no sort of `proofs/Calculus/Defs.v` is finer than both of theirs
    /// (`Literal` with `Quot`).
    pub fn merge(self, other: Option<Kinds>) -> (r: Option<Kinds>)
        ensures
            match r {
                Some(u) => {
                    &&& u.conflict_free()
                    &&& u.sort() == self.sort() || u.sort() == opt_sort(other)
                    &&& finer(u.sort(), self.sort())
                    &&& finer(u.sort(), opt_sort(other))
                    &&& self.fragment() && (other is None || other->Some_0.fragment()) ==> u.fragment()
                    &&& self.fits() && (other is None || other->Some_0.fits()) ==> u.fits()
                },
                None => self.fragment() && (other is None || other->Some_0.fragment())
                    ==> self.meet_at_float_spec(other),
            },
    {
        let (oe, oa, on, oo, ol, oq) = match other {
            Some(o) => (o.eq, o.appendable, o.numeric, o.ordered, o.literal, o.quot),
            None => (false, false, false, false, false, false),
        };
        let u = Kinds {
            eq: self.eq || oe,
            appendable: self.appendable || oa,
            numeric: self.numeric || on,
            ordered: self.ordered || oo,
            literal: self.literal || ol,
            quot: self.quot || oq,
        };
        if (u.numeric || u.ordered || u.literal) && u.appendable {
            return None;
        }
        if u.quot && ((self.literal && !self.quot) || (ol && !oq)) {
            return None;
        }
        Some(u)
    }
}

} // verus!

impl Kinds {
    pub fn of(kind: Kind) -> Kinds {
        Kinds::default().with(kind)
    }

    pub fn with(mut self, kind: Kind) -> Kinds {
        match kind {
            Kind::Eq => self.eq = true,
            Kind::Appendable => self.appendable = true,
            Kind::Numeric => self.numeric = true,
            Kind::Ordered => self.ordered = true,
            Kind::Literal => self.literal = true,
            Kind::Quot => {
                self.numeric = true;
                self.quot = true;
            }
        }
        self
    }

    pub fn iter(self) -> impl Iterator<Item = Kind> {
        [
            (self.eq, Kind::Eq),
            (self.appendable, Kind::Appendable),
            (self.numeric, Kind::Numeric),
            (self.ordered, Kind::Ordered),
            (self.literal, Kind::Literal),
            (self.quot, Kind::Quot),
        ]
        .into_iter()
        .filter_map(|(set, kind)| set.then_some(kind))
    }

    pub fn conflicts(self) -> bool {
        (self.numeric || self.ordered || self.literal) && self.appendable
    }

    /// Whether the variable can only be an `Int` or a `Float`, so a clash with
    /// anything else reads as a mismatch with `Number`.
    pub fn is_scalar(self) -> bool {
        self.literal || self.ordered
    }

    /// Whether the variable may be an `Int` or a `Float`: a number, a literal,
    /// or a `Numeric`, which a record of numbers also satisfies.
    pub fn can_be_number(self) -> bool {
        self.numeric || self.ordered || self.literal
    }

    /// Whether a scalar this variable becomes is a `Float`, not an `Int`.
    pub fn is_quot(self) -> bool {
        self.quot
    }
}

/// The tags a list is built from.
pub fn is_list_tag(label: &str) -> bool {
    matches!(label, "Empty" | "Link")
}

/// A type that cannot satisfy `kind`: either the part of it that offends, or
/// the variable that would have to be both a number and a string or list.
#[derive(Clone, Debug, PartialEq)]
pub struct Violation {
    pub kind: Kind,
    pub offender: Offender,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Offender {
    Type(Ty),
    Both,
}

#[cfg(test)]
mod tests {
    use super::*;

    const LEAVES: [Leaf; 5] = [Leaf::Int, Leaf::Float, Leaf::Str, Leaf::Bool, Leaf::Unit];

    fn conflict_free_sets() -> impl Iterator<Item = Kinds> {
        (0..64u32)
            .map(|bits| Kinds {
                eq: bits & 1 != 0,
                appendable: bits & 2 != 0,
                numeric: bits & 4 != 0,
                ordered: bits & 8 != 0,
                literal: bits & 16 != 0,
                quot: bits & 32 != 0,
            })
            .filter(|k| !k.conflicts())
    }

    fn in_fragment(k: Kinds) -> bool {
        !k.appendable
    }

    fn kinds(spec: &str) -> Kinds {
        spec.chars().fold(Kinds::default(), |k, c| match c {
            'E' => k.with(Kind::Eq),
            'N' => k.with(Kind::Numeric),
            'O' => k.with(Kind::Ordered),
            'L' => k.with(Kind::Literal),
            'Q' => k.with(Kind::Quot),
            _ => unreachable!(),
        })
    }

    #[test]
    fn a_merge_of_fragment_sets_fails_only_when_a_literal_meets_quot() {
        for a in conflict_free_sets().filter(|k| in_fragment(*k)) {
            for b in conflict_free_sets().filter(|k| in_fragment(*k)) {
                let literal_meets_quot =
                    (a.literal && !a.quot && b.quot) || (b.literal && !b.quot && a.quot);
                assert_eq!(
                    a.merge(Some(b)).is_none(),
                    literal_meets_quot,
                    "{a:?} {b:?}"
                );
                assert_eq!(a.meet_at_float(Some(b)), literal_meets_quot, "{a:?} {b:?}");
            }
        }
        for (a, b) in [
            ("NOL", "NOQ"),
            ("NOQ", "NOL"),
            ("NOQ", "OL"),
            ("OL", "NOLQ"),
        ] {
            assert!(kinds(a).merge(Some(kinds(b))).is_none(), "{a} {b}");
        }
    }

    #[test]
    fn a_refutation_is_a_refusal() {
        for k in conflict_free_sets() {
            for l in LEAVES {
                assert!(!k.refutes_leaf(l) || !k.allows(l), "{k:?} {}", l as u8);
            }
            assert!(!k.refutes_record() || !k.fits_record(), "{k:?}");
        }
    }

    #[test]
    fn a_refusal_in_the_fragment_is_a_refutation_or_one_the_sorts_do_not_carry() {
        for k in conflict_free_sets().filter(|k| in_fragment(*k)) {
            for l in LEAVES {
                let non_number = matches!(l, Leaf::Str | Leaf::Bool | Leaf::Unit);
                assert!(
                    k.allows(l) || k.refutes_leaf(l) || (k.ordered && non_number),
                    "{k:?} {}",
                    l as u8
                );
            }
            assert!(
                k.fits_record() || k.refutes_record() || k.ordered || (k.literal && k.quot),
                "{k:?}"
            );
            assert!(
                k.asks_only_eq() || k.refutes_eq_types() || k.ordered,
                "{k:?}"
            );
            assert!(k.takes_func() || k.refutes_func() || k.ordered, "{k:?}");
        }
    }
}
