//! The type language: monomorphic types, rows for records, and type schemes
//! for let-polymorphism.

use crate::span::Span;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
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
        crate::inst::instantiate_group(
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
    fn find_plain_func(&self) -> Option<&Ty> {
        match self {
            Row::Empty | Row::Var(_) => None,
            Row::Extend {
                field,
                method,
                rest,
                ..
            }
            | Row::Maybe {
                field,
                method,
                rest,
                ..
            } => (**method != METHOD)
                .then(|| field.find_plain_func())
                .flatten()
                .or_else(|| rest.find_plain_func()),
        }
    }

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

impl Ty {
    pub fn func(args: Vec<Ty>, ret: Ty) -> Ty {
        Ty::Func(args, Arc::new(ret))
    }

    /// Feed `state` the top `depth` levels of this type: equal types feed the
    /// same bytes, and the cost does not grow with the size of the type, which
    /// hashing the whole of a large receiver type would.
    pub fn fingerprint<H: Hasher>(&self, state: &mut H, depth: usize) {
        std::mem::discriminant(self).hash(state);
        let Some(depth) = depth.checked_sub(1) else {
            return;
        };
        match self {
            Ty::Var(v) => v.hash(state),
            Ty::Func(args, ret) => {
                args.len().hash(state);
                args.iter().for_each(|a| a.fingerprint(state, depth));
                ret.fingerprint(state, depth);
            }
            Ty::Record(row) | Ty::Variant(row) => row.fingerprint(state, depth),
            Ty::Rec(binder, body) => {
                binder.hash(state);
                body.fingerprint(state, depth);
            }
            Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {}
        }
    }

    /// The free variables of this type (type and row variables alike), in
    /// ascending order.
    pub fn free_vars(&self, out: &mut BTreeSet<TypeVar>) {
        match self {
            Ty::Var(v) => {
                out.insert(*v);
            }
            Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {}
            Ty::Func(args, ret) => {
                for a in args {
                    a.free_vars(out);
                }
                ret.free_vars(out);
            }
            Ty::Record(row) | Ty::Variant(row) => row.free_vars(out),
            Ty::Rec(binder, body) => {
                let mut inner = BTreeSet::new();
                body.free_vars(&mut inner);
                inner.remove(binder);
                out.extend(inner);
            }
        }
    }

    /// The binders of every `Rec` in this type.
    pub fn rec_binders(&self, out: &mut Vec<TypeVar>) {
        if let Ty::Rec(binder, _) = self {
            out.push(*binder);
        }
        for child in self.children() {
            child.rec_binders(out);
        }
    }

    /// Whether a `Rec` occurs anywhere in this type.
    pub fn is_recursive(&self) -> bool {
        matches!(self, Ty::Rec(..)) || self.children().into_iter().any(Ty::is_recursive)
    }

    /// The first function type in this type, looking inside records, variant
    /// payloads and recursive bodies, but not at a record field flagged
    /// [`METHOD`]: the model may hold those.
    pub fn find_plain_func(&self) -> Option<&Ty> {
        match self {
            Ty::Func(..) => Some(self),
            Ty::Record(row) | Ty::Variant(row) => row.find_plain_func(),
            Ty::Rec(_, body) => body.find_plain_func(),
            Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {
                None
            }
        }
    }

    /// The types directly inside this one.
    fn children(&self) -> Vec<&Ty> {
        match self {
            Ty::Func(args, ret) => args.iter().chain(std::iter::once(&**ret)).collect(),
            Ty::Record(row) | Ty::Variant(row) => row.fields().collect(),
            Ty::Rec(_, body) => vec![body],
            Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {
                Vec::new()
            }
        }
    }

    /// [`Self::children`] without collecting them.
    fn for_each_child<'a>(&'a self, mut f: impl FnMut(&'a Ty)) {
        match self {
            Ty::Func(args, ret) => {
                args.iter().for_each(&mut f);
                f(ret);
            }
            Ty::Record(row) | Ty::Variant(row) => row.fields().for_each(f),
            Ty::Rec(_, body) => f(body),
            Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {}
        }
    }

    pub fn map_children(&self, f: &impl Fn(&Ty) -> Ty) -> Ty {
        match self {
            Ty::Func(args, ret) => Ty::Func(args.iter().map(f).collect(), Arc::new(f(ret))),
            Ty::Record(row) => Ty::Record(row.map_fields(f)),
            Ty::Variant(row) => Ty::Variant(row.map_fields(f)),
            Ty::Rec(binder, body) => Ty::Rec(*binder, Arc::new(f(body))),
            Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit | Ty::Foreign(_) => {
                self.clone()
            }
        }
    }

    /// Replace the free occurrences of `Var(var)` with `with`.
    pub fn substitute(&self, var: TypeVar, with: &Ty) -> Ty {
        self.substituted(var, with).unwrap_or_else(|| self.clone())
    }

    /// [`Self::substitute`], or `None` when `var` does not occur free, so a
    /// part with no mention is shared with the original instead of rebuilt.
    fn substituted(&self, var: TypeVar, with: &Ty) -> Option<Ty> {
        match self {
            Ty::Var(v) if *v == var => Some(with.clone()),
            Ty::Rec(binder, _) if *binder == var => None,
            Ty::Func(args, ret) => {
                let new_args: Vec<Option<Ty>> =
                    args.iter().map(|a| a.substituted(var, with)).collect();
                let new_ret = ret.substituted(var, with);
                if new_ret.is_none() && new_args.iter().all(Option::is_none) {
                    return None;
                }
                let args = args
                    .iter()
                    .zip(new_args)
                    .map(|(old, new)| new.unwrap_or_else(|| old.clone()))
                    .collect();
                Some(Ty::Func(
                    args,
                    new_ret.map_or_else(|| Arc::clone(ret), Arc::new),
                ))
            }
            Ty::Record(row) => row.substituted(var, with).map(Ty::Record),
            Ty::Variant(row) => row.substituted(var, with).map(Ty::Variant),
            Ty::Rec(binder, body) => body
                .substituted(var, with)
                .map(|body| Ty::Rec(*binder, Arc::new(body))),
            _ => None,
        }
    }

    /// One unfolding of a recursive type: `μv. B` becomes `B[v := μv. B]`.
    pub fn unfold(&self) -> Ty {
        match self {
            Ty::Rec(binder, body) => body.substitute(*binder, self),
            other => other.clone(),
        }
    }

    /// Whether `target` is one unfolding of this type, `self.unfold() == target`
    /// without building the unfolding.
    fn unfolds_to(&self, target: &Ty) -> bool {
        match self {
            Ty::Rec(binder, body) => body.equals_with(*binder, self, target),
            _ => false,
        }
    }

    /// `self[var := with] == other`, without building the left side.
    fn equals_with(&self, var: TypeVar, with: &Ty, other: &Ty) -> bool {
        match (self, other) {
            (Ty::Var(v), _) if *v == var => with == other,
            (Ty::Rec(binder, _), _) if *binder == var => self == other,
            (Ty::Func(a_args, a_ret), Ty::Func(b_args, b_ret)) => {
                a_args.len() == b_args.len()
                    && a_args
                        .iter()
                        .zip(b_args)
                        .all(|(a, b)| a.equals_with(var, with, b))
                    && a_ret.equals_with(var, with, b_ret)
            }
            (Ty::Record(a), Ty::Record(b)) | (Ty::Variant(a), Ty::Variant(b)) => {
                a.equals_with(var, with, b)
            }
            (Ty::Rec(a_binder, a_body), Ty::Rec(b_binder, b_body)) => {
                a_binder == b_binder && a_body.equals_with(var, with, b_body)
            }
            _ => self == other,
        }
    }

    /// Unfold until the head is a constructor. A contractive type needs one
    /// unfolding per binder stacked at its head; a `Rec` still at the head after
    /// that is vacuous (`μv. v`) and stays folded.
    pub fn unfold_head(&self) -> Ty {
        let mut stacked = 0;
        let mut cursor = self;
        while let Ty::Rec(_, body) = cursor {
            stacked += 1;
            cursor = body;
        }
        let mut ty = self.clone();
        for _ in 0..=stacked {
            if !matches!(ty, Ty::Rec(..)) {
                break;
            }
            ty = ty.unfold();
        }
        ty
    }

    /// Re-fold every type that is the unfolding of a recursive type inside it,
    /// so a type reads `μl. [Empty, Link: {0: a, 1: l}]` rather than that
    /// unfolded once with the `μ` one level down.
    pub fn fold_rec(&self) -> Ty {
        self.clone().into_folded()
    }

    /// [`Self::fold_rec`], rebuilding the type only when something folds.
    pub fn into_folded(self) -> Ty {
        if !self.scan_folds(&mut Vec::new()) {
            return self;
        }
        if !matches!(self, Ty::Rec(..))
            && !self.children_fold()
            && let Some(rec) = self.find_unfolding_to(&self)
        {
            return rec;
        }
        self.fold_rec_noting().0
    }

    /// Whether some sub-term below this one, not this term itself, is the
    /// unfolding of a `Rec` inside it. When none is, the type is its own
    /// folding but for the term at its head.
    fn children_fold(&self) -> bool {
        let mut recs = Vec::new();
        let mut folds = false;
        self.for_each_child(|child| folds |= child.scan_folds(&mut recs));
        folds
    }

    /// Whether some sub-term of this type is the unfolding of a `Rec` inside
    /// it. Every `Rec` in the type is pushed on `recs`, so each sub-term
    /// is tested against the `Rec`s below it and none other.
    fn scan_folds<'a>(&'a self, recs: &mut Vec<&'a Ty>) -> bool {
        let below = recs.len();
        let mut folds = false;
        self.for_each_child(|child| folds |= child.scan_folds(recs));
        if matches!(self, Ty::Rec(..)) {
            recs.push(self);
        } else if !folds {
            folds = recs[below..].iter().any(|rec| match rec {
                Ty::Rec(_, body) => body.has_head_of(self) && rec.unfolds_to(self),
                _ => false,
            });
        }
        folds
    }

    /// [`Self::fold_rec`], and whether the result has a `Rec` anywhere in it:
    /// with none, no sub-term can be an unfolding of one, and the search for
    /// one is skipped.
    fn fold_rec_noting(&self) -> (Ty, bool) {
        let nested = std::cell::Cell::new(false);
        let folded = self.map_children(&|child| {
            let (child, has_rec) = child.fold_rec_noting();
            nested.set(nested.get() || has_rec);
            child
        });
        let is_rec = matches!(folded, Ty::Rec(..));
        if !is_rec
            && nested.get()
            && let Some(rec) = folded.find_unfolding_to(&folded)
        {
            return (rec, true);
        }
        (folded, is_rec || nested.get())
    }

    /// Whether this type and `other` start with the same constructor, over the
    /// same labels or arity: a cheap necessary condition for equality.
    fn has_head_of(&self, other: &Ty) -> bool {
        match (self, other) {
            (Ty::Record(a), Ty::Record(b)) | (Ty::Variant(a), Ty::Variant(b)) => {
                a.labels().eq(b.labels()) && a.tail() == b.tail()
            }
            (Ty::Func(a, _), Ty::Func(b, _)) => a.len() == b.len(),
            _ => std::mem::discriminant(self) == std::mem::discriminant(other),
        }
    }

    /// A `Rec` among this type's sub-terms whose unfolding is `target`.
    fn find_unfolding_to(&self, target: &Ty) -> Option<Ty> {
        for child in self.children() {
            if let Ty::Rec(_, body) = child
                && body.has_head_of(target)
                && child.unfolds_to(target)
            {
                return Some(child.clone());
            }
            if let Some(found) = child.find_unfolding_to(target) {
                return Some(found);
            }
        }
        None
    }
}

impl Row {
    pub fn free_vars(&self, out: &mut BTreeSet<TypeVar>) {
        match self {
            Row::Empty => {}
            Row::Var(v) => {
                out.insert(*v);
            }
            Row::Extend {
                field,
                method,
                rest,
                ..
            } => {
                field.free_vars(out);
                method.free_vars(out);
                rest.free_vars(out);
            }
            Row::Maybe {
                pres,
                field,
                method,
                rest,
                ..
            } => {
                out.insert(*pres);
                field.free_vars(out);
                method.free_vars(out);
                rest.free_vars(out);
            }
        }
    }

    /// [`Ty::fingerprint`] for a row: its first labels and what it ends in.
    fn fingerprint<H: Hasher>(&self, state: &mut H, depth: usize) {
        let mut cursor = self;
        for _ in 0..depth {
            std::mem::discriminant(cursor).hash(state);
            match cursor {
                Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } => {
                    label.hash(state);
                    cursor = rest;
                }
                Row::Var(v) => return v.hash(state),
                Row::Empty => return,
            }
        }
    }

    /// What the row ends in: [`Row::Empty`] or a row variable.
    fn tail(&self) -> &Row {
        match self {
            Row::Extend { rest, .. } | Row::Maybe { rest, .. } => rest.tail(),
            Row::Empty | Row::Var(_) => self,
        }
    }

    fn labels(&self) -> impl Iterator<Item = &str> {
        let mut cursor = Some(self);
        std::iter::from_fn(move || match cursor? {
            Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } => {
                cursor = Some(rest);
                Some(label.as_str())
            }
            Row::Empty | Row::Var(_) => None,
        })
    }

    pub fn fields(&self) -> impl Iterator<Item = &Ty> {
        let mut cursor = Some(self);
        std::iter::from_fn(move || match cursor? {
            Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } => {
                cursor = Some(rest);
                Some(&**field)
            }
            Row::Empty | Row::Var(_) => None,
        })
    }

    /// `self[var := with] == other`, as [`Ty::equals_with`].
    fn equals_with(&self, var: TypeVar, with: &Ty, other: &Row) -> bool {
        match (self, other) {
            (
                Row::Extend {
                    label: a_label,
                    field: a_field,
                    method: a_method,
                    rest: a_rest,
                    ..
                },
                Row::Extend {
                    label: b_label,
                    field: b_field,
                    method: b_method,
                    rest: b_rest,
                    ..
                },
            ) => {
                a_label == b_label
                    && a_field.equals_with(var, with, b_field)
                    && a_method.equals_with(var, with, b_method)
                    && a_rest.equals_with(var, with, b_rest)
            }
            (
                Row::Maybe {
                    label: a_label,
                    pres: a_pres,
                    field: a_field,
                    method: a_method,
                    rest: a_rest,
                },
                Row::Maybe {
                    label: b_label,
                    pres: b_pres,
                    field: b_field,
                    method: b_method,
                    rest: b_rest,
                },
            ) => {
                a_label == b_label
                    && a_pres == b_pres
                    && a_field.equals_with(var, with, b_field)
                    && a_method.equals_with(var, with, b_method)
                    && a_rest.equals_with(var, with, b_rest)
            }
            _ => self == other,
        }
    }

    /// [`Ty::substituted`] for the types in a row.
    fn substituted(&self, var: TypeVar, with: &Ty) -> Option<Row> {
        match self {
            Row::Extend {
                label,
                field,
                method,
                at,
                rest,
            } => {
                let (new_field, new_method, new_rest) = (
                    field.substituted(var, with),
                    method.substituted(var, with),
                    rest.substituted(var, with),
                );
                if new_field.is_none() && new_method.is_none() && new_rest.is_none() {
                    return None;
                }
                Some(Row::Extend {
                    label: label.clone(),
                    field: new_field.map_or_else(|| Arc::clone(field), Arc::new),
                    method: new_method.map_or_else(|| Arc::clone(method), Arc::new),
                    at: *at,
                    rest: new_rest.map_or_else(|| Arc::clone(rest), Arc::new),
                })
            }
            Row::Maybe {
                label,
                pres,
                field,
                method,
                rest,
            } => {
                let (new_field, new_method, new_rest) = (
                    field.substituted(var, with),
                    method.substituted(var, with),
                    rest.substituted(var, with),
                );
                if new_field.is_none() && new_method.is_none() && new_rest.is_none() {
                    return None;
                }
                Some(Row::Maybe {
                    label: label.clone(),
                    pres: *pres,
                    field: new_field.map_or_else(|| Arc::clone(field), Arc::new),
                    method: new_method.map_or_else(|| Arc::clone(method), Arc::new),
                    rest: new_rest.map_or_else(|| Arc::clone(rest), Arc::new),
                })
            }
            Row::Empty | Row::Var(_) => None,
        }
    }

    fn map_fields(&self, f: &impl Fn(&Ty) -> Ty) -> Row {
        match self {
            Row::Extend {
                label,
                field,
                method,
                at,
                rest,
            } => Row::Extend {
                label: label.clone(),
                field: Arc::new(f(field)),
                method: Arc::new(f(method)),
                at: *at,
                rest: Arc::new(rest.map_fields(f)),
            },
            Row::Maybe {
                label,
                pres,
                field,
                method,
                rest,
            } => Row::Maybe {
                label: label.clone(),
                pres: *pres,
                field: Arc::new(f(field)),
                method: Arc::new(f(method)),
                rest: Arc::new(rest.map_fields(f)),
            },
            other => other.clone(),
        }
    }
}

/// A type as written for a reader. `Display` calls both numeric types
/// `Number`, the kid-facing name; [`Ty::exact`] says `Int` or `Float`.
struct Shown<'a> {
    ty: &'a Ty,
    exact: bool,
    /// The variables that occur once in the whole type being shown. A tag
    /// whose payload is one of them prints as the bare tag: nothing else in
    /// the type constrains it, as for the tags of a group never given one.
    lone: &'a BTreeSet<TypeVar>,
}

/// The variables that occur exactly once in `ty`.
fn lone_vars(ty: &Ty) -> BTreeSet<TypeVar> {
    fn count(ty: &Ty, seen: &mut BTreeMap<TypeVar, usize>) {
        match ty {
            Ty::Var(v) => *seen.entry(*v).or_default() += 1,
            Ty::Func(args, ret) => {
                args.iter().for_each(|a| count(a, seen));
                count(ret, seen);
            }
            Ty::Record(row) | Ty::Variant(row) => row.fields().for_each(|t| count(t, seen)),
            Ty::Rec(binder, body) => {
                *seen.entry(*binder).or_default() += 1;
                count(body, seen);
            }
            _ => {}
        }
    }
    let mut seen = BTreeMap::new();
    count(ty, &mut seen);
    seen.into_iter()
        .filter(|(_, n)| *n == 1)
        .map(|(v, _)| v)
        .collect()
}

impl Ty {
    pub fn exact(&self) -> impl fmt::Display + '_ {
        ExactTy(self)
    }
}

struct ExactTy<'a>(&'a Ty);

impl fmt::Display for ExactTy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Shown {
            ty: self.0,
            exact: true,
            lone: &lone_vars(self.0),
        }
        .fmt(f)
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Shown {
            ty: self,
            exact: false,
            lone: &lone_vars(self),
        }
        .fmt(f)
    }
}

/// The name a program writes for the foreign type `module.name`.
pub fn foreign_short(qualified: &str) -> &str {
    qualified
        .rsplit_once('.')
        .map_or(qualified, |(_, name)| name)
}

impl fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let show = |ty| Shown {
            ty,
            exact: self.exact,
            lone: self.lone,
        };
        if let Some((group, args)) = named_group(self.ty) {
            write!(f, "{}", group.name)?;
            for (i, arg) in args.iter().enumerate() {
                write!(f, "{}{}", if i == 0 { "(" } else { ", " }, show(arg))?;
            }
            return write!(f, "{}", if args.is_empty() { "" } else { ")" });
        }
        match self.ty {
            Ty::Var(v) => write!(f, "{}", name_of(*v)),
            Ty::Int if self.exact => write!(f, "Int"),
            Ty::Float if self.exact => write!(f, "Float"),
            Ty::Int | Ty::Float => write!(f, "Number"),
            Ty::Str => write!(f, "String"),
            Ty::Bool => write!(f, "Bool"),
            Ty::Unit => write!(f, "Unit"),
            Ty::Foreign(name) => write!(f, "{}", foreign_short(name)),
            Ty::Func(args, ret) => {
                write!(f, "(")?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", show(a))?;
                }
                write!(f, ") -> {}", show(ret))
            }
            Ty::Record(row) if row.fields().any(has_structural_rec) => {
                write!(f, "{{")?;
                row.fmt_labels(f)?;
                write!(f, "}}")
            }
            Ty::Record(row) => {
                write!(f, "{{")?;
                row.fmt_fields(f, true, false, self)?;
                write!(f, "}}")
            }
            Ty::Variant(row) => {
                write!(f, "[")?;
                row.fmt_fields(f, true, true, self)?;
                write!(f, "]")
            }
            Ty::Rec(binder, body)
                if matches!(**body, Ty::Record(_) | Ty::Func(..))
                    && loops_without_variant(*binder, body) =>
            {
                match &**body {
                    Ty::Record(row) => {
                        write!(f, "{{")?;
                        row.fmt_labels(f)?;
                        write!(f, "}}")
                    }
                    _ => write!(f, "(…) -> …"),
                }
            }
            Ty::Rec(binder, body) => write!(f, "μ{}. {}", name_of(*binder), show(body)),
        }
    }
}

/// Whether `ty` holds a recursive record or function, which prints as its
/// labels alone.
fn has_structural_rec(ty: &Ty) -> bool {
    match ty {
        Ty::Rec(binder, body) => loops_without_variant(*binder, body) || has_structural_rec(body),
        Ty::Func(args, ret) => args.iter().any(has_structural_rec) || has_structural_rec(ret),
        Ty::Record(row) | Ty::Variant(row) => row.fields().any(has_structural_rec),
        _ => false,
    }
}

/// Whether `binder` is reachable in `ty` without crossing a variant: the cycle
/// of a recursive record or function, which has no finite way to print.
fn loops_without_variant(binder: TypeVar, ty: &Ty) -> bool {
    match ty {
        Ty::Var(v) => *v == binder,
        Ty::Func(args, ret) => {
            args.iter().any(|a| loops_without_variant(binder, a))
                || loops_without_variant(binder, ret)
        }
        Ty::Record(row) => row.fields().any(|t| loops_without_variant(binder, t)),
        Ty::Rec(_, body) => loops_without_variant(binder, body),
        _ => false,
    }
}

impl Row {
    /// The labels of a row with each value elided: `a: …, b: …`.
    fn fmt_labels(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut row = self;
        let mut first = true;
        while let Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } = row {
            if !first {
                write!(f, ", ")?;
            }
            write!(f, "{label}: …")?;
            first = false;
            row = rest;
        }
        Ok(())
    }

    /// Format the fields of a row inside its enclosing brackets. `first` tracks
    /// whether a separator is needed before the next field; `bare_unit` prints
    /// a `Unit` payload as just the tag name.
    fn fmt_fields(
        &self,
        f: &mut fmt::Formatter<'_>,
        first: bool,
        bare_unit: bool,
        shown: &Shown<'_>,
    ) -> fmt::Result {
        let exact = shown.exact;
        let show = |ty| Shown {
            ty,
            exact,
            lone: shown.lone,
        };
        match self {
            Row::Empty => Ok(()),
            Row::Var(_) if MESSAGE_NAMES.get() => {
                write!(f, "{}…", if first { "" } else { ", " })
            }
            Row::Var(v) => {
                if first {
                    write!(f, "{}", name_of(*v))
                } else {
                    write!(f, " | {}", name_of(*v))
                }
            }
            Row::Extend {
                label, field, rest, ..
            } => {
                if !first {
                    write!(f, ", ")?;
                }
                let unused = matches!(**field, Ty::Var(v) if shown.lone.contains(&v));
                if bare_unit && (**field == Ty::Unit || unused) {
                    write!(f, "{label}")?;
                } else {
                    write!(f, "{label}: {}", show(field))?;
                }
                rest.fmt_fields(f, false, bare_unit, shown)
            }
            Row::Maybe {
                label, field, rest, ..
            } => {
                if !first {
                    write!(f, ", ")?;
                }
                let mark = if exact { "?" } else { "" };
                write!(f, "{label}{mark}: {}", show(field))?;
                rest.fmt_fields(f, false, bare_unit, shown)
            }
        }
    }
}

/// Render a type variable as a short name (`t0`, `t1`, ...) so error messages
/// and inferred-type output stay readable.
fn name_of(v: TypeVar) -> String {
    if MESSAGE_NAMES.get() {
        format!("{MARK_OPEN}{v}{MARK_CLOSE}")
    } else {
        format!("t{v}")
    }
}

const MARK_OPEN: char = '\u{e000}';
const MARK_CLOSE: char = '\u{e001}';

thread_local! {
    static MESSAGE_NAMES: Cell<bool> = const { Cell::new(false) };
}

/// While alive, `Display` writes a type variable as a marker that
/// [`name_variables`] later turns into a letter, and an open row's tail as `…`,
/// so a diagnostic never shows a raw `t36`.
pub struct MessageNames(bool);

impl MessageNames {
    pub fn enter() -> MessageNames {
        MessageNames(MESSAGE_NAMES.replace(true))
    }
}

impl Drop for MessageNames {
    fn drop(&mut self) {
        MESSAGE_NAMES.set(self.0);
    }
}

thread_local! {
    static GROUPS: RefCell<Vec<Arc<Group>>> = const { RefCell::new(Vec::new()) };
}

/// While alive, `Display` writes a closed variant that is a declared group's
/// type by the group's name and its inferred parameters, `List(Number)`, in
/// place of its tags and its `μ` binder.
pub struct GroupNames(Vec<Arc<Group>>);

impl GroupNames {
    pub fn enter(groups: &[Arc<Group>]) -> GroupNames {
        GroupNames(GROUPS.replace(groups.to_vec()))
    }
}

impl Drop for GroupNames {
    fn drop(&mut self) {
        GROUPS.set(std::mem::take(&mut self.0));
    }
}

/// The declared group `ty` is the closed type of, with the types in its
/// parameter slots. A tag belongs to one group, so the tags identify it.
fn named_group(ty: &Ty) -> Option<(Arc<Group>, Vec<Ty>)> {
    let body = match ty {
        Ty::Rec(_, body) => &**body,
        other => other,
    };
    let Ty::Variant(row) = body else { return None };
    if !matches!(row.tail(), Row::Empty) {
        return None;
    }
    let group = GROUPS.with_borrow(|groups| {
        groups
            .iter()
            .find(|g| {
                g.tags.len() == row.labels().count()
                    && g.tags.iter().all(|(tag, _)| field_of(row, tag).is_some())
            })
            .cloned()
    })?;
    let mut slots = vec![None; group.params];
    for (tag, payload) in &group.tags {
        if let Some(actual) = field_of(row, tag) {
            read_slots(payload, actual, &mut slots);
        }
    }
    let args = slots
        .into_iter()
        .map(|slot| slot.cloned())
        .collect::<Option<Vec<_>>>()?;
    Some((group, args))
}

/// The parts of `actual` that stand where `pattern` holds a group parameter.
fn read_slots<'a>(pattern: &Ty, actual: &'a Ty, slots: &mut [Option<&'a Ty>]) {
    match (pattern, actual) {
        (&Ty::Var(v), _) if v < Group::SELF && Group::SELF - 1 - v < slots.len() as TypeVar => {
            slots[(Group::SELF - 1 - v) as usize].get_or_insert(actual);
        }
        (Ty::Record(wanted), Ty::Record(given)) => {
            for label in wanted.labels() {
                if let (Some(field), Some(part)) = (field_of(wanted, label), field_of(given, label))
                {
                    read_slots(field, part, slots);
                }
            }
        }
        _ => {}
    }
}

/// Replace each variable marker in `texts` with a letter (`a`, `b`, ... `z`,
/// `a1`, ...), the same letter for the same variable across all of them.
pub fn name_variables<'a>(texts: impl IntoIterator<Item = &'a mut String>) {
    let mut letters: BTreeMap<String, String> = BTreeMap::new();
    for text in texts {
        if !text.contains(MARK_OPEN) {
            continue;
        }
        let mut out = String::with_capacity(text.len());
        let mut rest = text.as_str();
        while let Some(start) = rest.find(MARK_OPEN) {
            out.push_str(&rest[..start]);
            let after = &rest[start + MARK_OPEN.len_utf8()..];
            let Some(end) = after.find(MARK_CLOSE) else {
                rest = after;
                continue;
            };
            let next = letters.len();
            let letter = letters
                .entry(after[..end].to_string())
                .or_insert_with(|| letter_name(next));
            out.push_str(letter);
            rest = &after[end + MARK_CLOSE.len_utf8()..];
        }
        out.push_str(rest);
        *text = out;
    }
}

fn letter_name(index: usize) -> String {
    let letter = (b'a' + (index % 26) as u8) as char;
    match index / 26 {
        0 => letter.to_string(),
        round => format!("{letter}{round}"),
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

pub fn field_of<'a>(row: &'a Row, label: &str) -> Option<&'a Ty> {
    match row {
        Row::Extend {
            label: l,
            field,
            rest,
            ..
        } => {
            if l == label {
                Some(field)
            } else {
                field_of(rest, label)
            }
        }
        Row::Maybe {
            label: l,
            field,
            rest,
            ..
        } => {
            if l == label {
                Some(field)
            } else {
                field_of(rest, label)
            }
        }
        Row::Var(_) | Row::Empty => None,
    }
}

pub fn subst_vars(ty: &Ty, mapping: &HashMap<TypeVar, TypeVar>) -> Ty {
    match ty {
        Ty::Var(v) => Ty::Var(mapping.get(v).copied().unwrap_or(*v)),
        Ty::Func(args, ret) => Ty::Func(
            args.iter().map(|a| subst_vars(a, mapping)).collect(),
            Arc::new(subst_vars(ret, mapping)),
        ),
        Ty::Record(row) => Ty::Record(subst_row(row, mapping)),
        Ty::Variant(row) => Ty::Variant(subst_row(row, mapping)),
        Ty::Rec(binder, body) => Ty::Rec(
            mapping.get(binder).copied().unwrap_or(*binder),
            Arc::new(subst_vars(body, mapping)),
        ),
        other => other.clone(),
    }
}

pub fn subst_row(row: &Row, mapping: &HashMap<TypeVar, TypeVar>) -> Row {
    match row {
        Row::Empty => Row::Empty,
        Row::Var(v) => Row::Var(mapping.get(v).copied().unwrap_or(*v)),
        Row::Extend {
            label,
            field,
            method,
            at,
            rest,
        } => Row::Extend {
            label: label.clone(),
            field: Arc::new(subst_vars(field, mapping)),
            method: Arc::new(subst_vars(method, mapping)),
            at: *at,
            rest: Arc::new(subst_row(rest, mapping)),
        },
        Row::Maybe {
            label,
            pres,
            field,
            method,
            rest,
        } => Row::Maybe {
            label: label.clone(),
            pres: mapping.get(pres).copied().unwrap_or(*pres),
            field: Arc::new(subst_vars(field, mapping)),
            method: Arc::new(subst_vars(method, mapping)),
            rest: Arc::new(subst_row(rest, mapping)),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn substituting_shares_the_parts_that_do_not_mention_the_variable() {
        let untouched = Ty::Record(Row::of([("n".to_string(), Ty::Int)]));
        let ty = Ty::Record(Row::of([
            ("a".to_string(), untouched.clone()),
            ("b".to_string(), Ty::Var(1)),
        ]));
        let replaced = ty.substitute(1, &Ty::Bool);
        let (
            Ty::Record(Row::Extend {
                field: kept, rest, ..
            }),
            Ty::Record(Row::Extend { field: old, .. }),
        ) = (&replaced, &ty)
        else {
            panic!("a record stays a record");
        };
        assert!(Arc::ptr_eq(kept, old));
        assert_eq!(
            replaced,
            Ty::Record(Row::of([
                ("a".to_string(), untouched),
                ("b".to_string(), Ty::Bool),
            ]))
        );
        assert_ne!(**rest, Row::Empty);
        assert_eq!(ty.substitute(2, &Ty::Bool), ty);
    }

    #[test]
    fn equal_types_have_equal_fingerprints() {
        let print = |ty: &Ty| {
            let mut hasher = std::hash::DefaultHasher::new();
            ty.fingerprint(&mut hasher, 8);
            hasher.finish()
        };
        let build = || {
            Ty::Rec(
                3,
                Arc::new(Ty::Record(Row::of([
                    ("x".to_string(), Ty::Int),
                    ("f".to_string(), Ty::func(vec![Ty::Var(3)], Ty::Var(3))),
                ]))),
            )
        };
        assert_eq!(print(&build()), print(&build()));
        assert_ne!(print(&build()), print(&Ty::Int));
    }

    #[test]
    fn a_group_parameter_is_replaced_at_each_instantiation() {
        let group = Group {
            name: "List".to_string(),
            tags: vec![
                ("Nil".to_string(), Ty::Unit),
                (
                    "Cons".to_string(),
                    Ty::Record(Row::of([
                        ("0".to_string(), Ty::Var(Group::param(0))),
                        ("1".to_string(), Ty::Var(Group::SELF)),
                    ])),
                ),
            ],
            recursive: true,
            params: 1,
        };
        let (first, second) = (
            group.instantiate_with(1, &[2]),
            group.instantiate_with(3, &[4]),
        );
        assert_eq!(first.to_string(), "μt1. [Nil, Cons: {0: t2, 1: t1}]");
        assert_ne!(first, second);
    }

    fn variant(tags: &[(&str, Ty)], tail: Row) -> Ty {
        let row = tags
            .iter()
            .rev()
            .fold(tail, |rest, (label, field)| Row::Extend {
                at: Default::default(),
                label: label.to_string(),
                field: Arc::new(field.clone()),
                method: Arc::new(PLAIN),
                rest: Arc::new(rest),
            });
        Ty::Variant(row)
    }

    fn list(binder: TypeVar) -> Ty {
        let link = Ty::Record(Row::Extend {
            at: Default::default(),
            label: "0".into(),
            field: Arc::new(Ty::Int),
            method: Arc::new(PLAIN),
            rest: Arc::new(Row::Extend {
                at: Default::default(),
                label: "1".into(),
                field: Arc::new(Ty::Var(binder)),
                method: Arc::new(PLAIN),
                rest: Arc::new(Row::Empty),
            }),
        });
        let body = variant(&[("Empty", Ty::Unit), ("Link", link)], Row::Empty);
        Ty::Rec(binder, Arc::new(body))
    }

    fn free(ty: &Ty) -> Vec<TypeVar> {
        let mut out = BTreeSet::new();
        ty.free_vars(&mut out);
        out.into_iter().collect()
    }

    #[test]
    fn a_recursive_type_prints_its_binder() {
        assert_eq!(
            list(7).to_string(),
            "μt7. [Empty, Link: {0: Number, 1: t7}]"
        );
        let func = Ty::func(vec![list(7)], list(8));
        assert_eq!(
            func.to_string(),
            "(μt7. [Empty, Link: {0: Number, 1: t7}]) -> μt8. [Empty, Link: {0: Number, 1: t8}]"
        );
    }

    #[test]
    fn degenerate_recursive_types_print_and_unfold_without_looping() {
        let vacuous = Ty::Rec(0, Arc::new(Ty::Int));
        assert_eq!(vacuous.to_string(), "μt0. Number");
        assert_eq!(vacuous.unfold_head(), Ty::Int);

        let empty = Ty::Rec(0, Arc::new(Ty::Variant(Row::Empty)));
        assert_eq!(empty.to_string(), "μt0. []");
        assert_eq!(empty.unfold_head(), Ty::Variant(Row::Empty));

        let bare = Ty::Rec(0, Arc::new(Ty::Var(0)));
        assert_eq!(bare.to_string(), "μt0. t0");
        assert_eq!(bare.unfold_head(), bare);

        let stacked = Ty::Rec(0, Arc::new(Ty::Rec(1, Arc::new(Ty::Var(0)))));
        assert!(matches!(stacked.unfold_head(), Ty::Rec(..)));
        assert_eq!(stacked.fold_rec().to_string(), stacked.to_string());
    }

    #[test]
    fn unfolding_exposes_the_constructor_and_keeps_the_back_edge() {
        let unfolded = list(3).unfold_head();
        assert_eq!(
            unfolded.to_string(),
            "[Empty, Link: {0: Number, 1: μt3. [Empty, Link: {0: Number, 1: t3}]}]"
        );
        assert_eq!(unfolded.fold_rec(), list(3));
    }

    #[test]
    fn folding_leaves_a_type_with_nothing_to_fold_alone() {
        let plain = Ty::func(vec![Ty::Int], variant(&[("A", Ty::Unit)], Row::Var(1)));
        assert_eq!(plain.fold_rec(), plain);
        assert_eq!(list(3).fold_rec(), list(3));
    }

    #[test]
    fn the_binder_is_not_a_free_variable() {
        assert_eq!(free(&list(5)), Vec::<TypeVar>::new());
        let open = Ty::Rec(5, Arc::new(variant(&[("Link", Ty::Var(5))], Row::Var(9))));
        assert_eq!(free(&open), vec![9]);
        let outside = Ty::func(vec![Ty::Var(5)], list(5));
        assert_eq!(free(&outside), vec![5]);
    }

    #[test]
    fn substitution_stops_at_a_rebinding() {
        let inner = list(5);
        assert_eq!(inner.substitute(5, &Ty::Bool), inner);
        let outside = Ty::func(vec![Ty::Var(5)], list(5));
        assert_eq!(
            outside.substitute(5, &Ty::Bool),
            Ty::func(vec![Ty::Bool], list(5))
        );
    }

    /// `μs. {x: Int | ρ9, m0: s -> s, m1: s -> s}`, a receiver's type.
    fn receiver(binder: TypeVar) -> Ty {
        let method = Ty::func(vec![Ty::Var(binder)], Ty::Var(binder));
        let row = ["m1", "m0"].into_iter().fold(
            Row::Extend {
                label: "x".into(),
                field: Arc::new(Ty::Int),
                method: Arc::new(PLAIN),
                at: Default::default(),
                rest: Arc::new(Row::Var(9)),
            },
            |rest, label| Row::Extend {
                label: label.into(),
                field: Arc::new(method.clone()),
                method: Arc::new(METHOD),
                at: Default::default(),
                rest: Arc::new(rest),
            },
        );
        Ty::Rec(binder, Arc::new(Ty::Record(row)))
    }

    #[test]
    fn unfolds_to_agrees_with_building_the_unfolding() {
        for rec in [list(3), receiver(7), Ty::Rec(1, Arc::new(Ty::Var(1)))] {
            assert!(rec.unfolds_to(&rec.unfold()), "{rec}");
            assert!(!rec.unfolds_to(&Ty::Int), "{rec}");
        }
        assert!(!list(3).unfolds_to(&list(4).unfold()));
        assert!(!receiver(7).unfolds_to(&receiver(7)));
        let stacked = Ty::Rec(0, Arc::new(Ty::Rec(1, Arc::new(Ty::Var(0)))));
        assert!(stacked.unfolds_to(&stacked.unfold()));
    }

    #[test]
    fn a_record_that_is_its_own_unfolding_folds_to_the_recursive_type() {
        let rec = receiver(7);
        let unfolded = rec.unfold();
        assert_ne!(unfolded, rec);
        assert_eq!(unfolded.clone().into_folded(), rec);
        assert_eq!(unfolded.fold_rec_noting().0, rec);
    }

    #[test]
    fn folding_inside_a_type_agrees_with_folding_everywhere() {
        let rec = receiver(7);
        for ty in [
            Ty::func(vec![rec.unfold()], rec.unfold()),
            Ty::func(vec![Ty::Int], rec.unfold()),
            Ty::func(vec![list(3).unfold_head()], Ty::Int),
            list(3).unfold_head(),
        ] {
            assert_eq!(ty.clone().into_folded(), ty.fold_rec_noting().0, "{ty}");
        }
    }

    #[test]
    fn a_type_is_recursive_when_a_rec_occurs_anywhere_in_it() {
        assert!(list(1).is_recursive());
        assert!(Ty::func(vec![Ty::Int], list(1)).is_recursive());
        assert!(!Ty::func(vec![Ty::Int], Ty::Var(1)).is_recursive());
        assert!(!Ty::Int.is_recursive());
    }

    #[test]
    fn binders_are_collected_through_nesting() {
        let nested = Ty::func(vec![list(1)], list(2));
        let mut binders = Vec::new();
        nested.rec_binders(&mut binders);
        assert_eq!(binders, vec![1, 2]);
    }
}
