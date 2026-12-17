//! The type language's data: monomorphic types, rows for records, declared tag groups and type
//! schemes for let-polymorphism. What the types can do is in `ops`; how they print, in `show`.

use super::ops::field_of;
use crate::span::Span;
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// A unification variable. The same numbering space is shared by type variables
/// and row variables; any given id is only ever used in one role.
pub type TypeVar = u32;

#[verifier::external_derive]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    /// An as-yet-unknown type, to be filled in by unification.
    Var(TypeVar),
    /// A whole number: `i64` on desktop and web (ADR 0017).
    Int,
    /// A number with a fraction: `f64` on desktop and web.
    Float,
    Str,
    Bool,
    /// The type of an expression that yields no value (an empty program, a
    /// side-effecting conditional with no else branch).
    Unit,
    /// A function from positional argument types to a result type. Goat's
    /// `program(a, b) do ... done`.
    Func(Vec<Ty>, Arc<Ty>),
    /// A record: a collection of labeled fields, represented as a [`Row`]. This
    /// is the scoped-labels foundation — a record literal is a closed row, and
    /// field access unifies against an open one.
    Record(Row),
    /// A variant: the dual of a record. Each label is a tag and its field type
    /// is the payload (`Unit` for a bare tag). Constructing an undeclared tag
    /// yields an open row, which `match` closes; a tag of a [`Group`] yields the
    /// group's closed row.
    Variant(Row),
    /// A recursive type `μv. body`: `Var(v)` inside `body` stands for the whole
    /// type. The binder is a fresh id that is never bound by unification, and
    /// every path from the binder to an occurrence crosses a variant payload,
    /// so unfolding always exposes a constructor. The body is shared
    /// because an unfolding puts the whole type at each mention of the binder,
    /// and a record of n methods mentions it 2n times.
    Rec(TypeVar, Arc<Ty>),
    /// A type the host owns, written `foreign type "module" "name"`: a handle
    /// into a host-side table. It is nominal: the string is `module.name`, two
    /// foreign types unify only when those agree, and no other type is equal
    /// to one. A program can neither build nor look inside one.
    Foreign(String),
}

/// A row of record fields or variant tags. Either closed ([`Row::Empty`] tail), open on a row
/// variable ([`Row::Var`]), or a field prepended to a smaller row.
#[verifier::external_derive]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Row {
    Empty,
    Var(TypeVar),
    Extend {
        label: String,
        field: Arc<Ty>,
        /// Whether the field is a method: [`METHOD`], [`PLAIN`], or a flag
        /// variable that a dot call or a unification will settle.
        method: Arc<Ty>,
        /// Where a list element was written, for blaming it in a clash.
        at: Origin,
        rest: Arc<Row>,
    },
    /// A field that is there or not, by the presence variable `pres` (Rémy):
    /// a spread over a base of unknown shape, `{...r, x: 1}`, reads `r`'s `x`
    /// as `Maybe` at the type it writes. Binding `pres` to [`PRESENT`] makes it
    /// an `Extend`, to [`ABSENT`] drops it.
    Maybe {
        label: String,
        pres: TypeVar,
        field: Arc<Ty>,
        method: Arc<Ty>,
        rest: Arc<Row>,
    },
}

/// Whether a row belongs to a record or to a variant.
#[verifier::external_derive]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RowKind {
    Record,
    Variant,
}

/// The source span a type was written at. It is not part of the type: any two
/// origins compare equal and hash alike, so it never changes how types unify.
#[verifier::external_derive]
#[derive(Clone, Copy, Debug, Default)]
pub struct Origin(pub Option<Span>);

} // verus!

impl PartialEq for Origin {
    fn eq(&self, _: &Origin) -> bool {
        true
    }
}

impl Eq for Origin {}

impl Hash for Origin {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

/// What a presence variable is bound to, as a type, so that the substitutions
/// that map type variables to types carry it (mono's instantiation does).
pub const PRESENT: Ty = Ty::Unit;
pub const ABSENT: Ty = Ty::Bool;

/// A field's method flag, bound the same way (ADR 0034): a method starts with
/// `self` and a dot call passes the record to it; anything else is plain. Mono
/// and canon erase it.
pub const METHOD: Ty = Ty::Int;
pub const PLAIN: Ty = Ty::Str;

/// The tags of one `tag` declaration: a closed variant type. A payload that
/// mentions the group itself holds `Ty::Var(Group::SELF)`, and one that
/// mentions its `i`th parameter, written `_` in the declaration, holds
/// `Ty::Var(Group::param(i))`, which each instantiation replaces with a fresh
/// variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    pub name: String,
    pub tags: Vec<(String, Ty)>,
    pub recursive: bool,
    pub params: usize,
}

impl Group {
    pub const SELF: TypeVar = TypeVar::MAX;

    /// How a value of this group that mixes the types of its slots starts to
    /// be described: the built-in list keeps its own wording.
    pub fn clash(&self) -> String {
        match self.name.as_str() {
            "List" => "a list holds one kind of thing".to_string(),
            "" => "a group holds one kind of thing".to_string(),
            name => format!("a `{name}` holds one kind of thing"),
        }
    }

    /// The positions of the fields of `tag`'s payload that are bare
    /// parameters: the items a recursive group is built around.
    pub fn slots_of(&self, tag: &str) -> Vec<usize> {
        let Some((_, Ty::Record(row))) = self.tags.iter().find(|(name, _)| name == tag) else {
            return Vec::new();
        };
        (0..row.fields().count())
            .filter(|i| {
                matches!(field_of(row, &i.to_string()), Some(&Ty::Var(v))
                    if v < Self::SELF && Self::SELF - 1 - v < self.params as TypeVar)
            })
            .collect()
    }

    /// The positions of the fields of `tag`'s payload that hold the group
    /// itself.
    pub fn tails_of(&self, tag: &str) -> Vec<usize> {
        let Some((_, Ty::Record(row))) = self.tags.iter().find(|(name, _)| name == tag) else {
            return Vec::new();
        };
        (0..row.fields().count())
            .filter(|i| matches!(field_of(row, &i.to_string()), Some(&Ty::Var(Self::SELF))))
            .collect()
    }

    /// The placeholder for the group's `index`th parameter in a payload.
    pub const fn param(index: usize) -> TypeVar {
        Self::SELF - 1 - index as TypeVar
    }

    /// The group as a type, closed over `binder` when it is recursive, for a
    /// group without parameters.
    pub fn instantiate(&self, binder: TypeVar) -> Ty {
        debug_assert_eq!(self.params, 0);
        self.instantiate_with(binder, &[])
    }

    /// The group as a type with `args` standing for its parameters in order.
    pub fn instantiate_with(&self, binder: TypeVar, args: &[TypeVar]) -> Ty {
        debug_assert_eq!(args.len(), self.params);
        let params: Vec<TypeVar> = (0..args.len()).map(Self::param).collect();
        crate::scheme::inst::instantiate_group(
            &self.tags,
            self.recursive,
            binder,
            Self::SELF,
            &params,
            args,
        )
        .0
    }
}

impl Row {
    /// A closed row of `fields`, in order.
    pub fn of(
        fields: impl IntoIterator<Item = (String, Ty), IntoIter: DoubleEndedIterator>,
    ) -> Row {
        fields
            .into_iter()
            .rev()
            .fold(Row::Empty, |rest, (label, field)| Row::Extend {
                at: Default::default(),
                label,
                field: Arc::new(field),
                method: Arc::new(PLAIN),
                rest: Arc::new(rest),
            })
    }
}

/// A type scheme `forall vars. ty` — a polymorphic type produced by
/// generalizing a declaration's type. Instantiated with fresh variables at
/// each use site, which is what gives `let`-bound names polymorphism.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scheme {
    pub vars: Vec<TypeVar>,
    pub ty: Ty,
}

impl Scheme {
    /// A monomorphic scheme: no quantified variables.
    pub fn mono(ty: Ty) -> Scheme {
        Scheme {
            vars: Vec::new(),
            ty,
        }
    }
}
