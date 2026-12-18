//! Structural operations on types and rows: free variables, substitution, folding and unfolding
//! of recursive types, and walking a row's entries.

use super::ty::{METHOD, Row, Ty, TypeVar};
use std::collections::{BTreeSet, HashMap};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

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
    pub(super) fn tail(&self) -> &Row {
        match self {
            Row::Extend { rest, .. } | Row::Maybe { rest, .. } => rest.tail(),
            Row::Empty | Row::Var(_) => self,
        }
    }

    pub(super) fn labels(&self) -> impl Iterator<Item = &str> {
        let mut cursor = Some(self);
        std::iter::from_fn(move || match cursor? {
            Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } => {
                cursor = Some(rest);
                Some(label.as_str())
            }
            Row::Empty | Row::Var(_) => None,
        })
    }

    /// The labelled fields of a closed row, in order; `None` when it is open
    /// or has a presence entry.
    pub fn closed_fields(&self) -> Option<Vec<(&str, &Ty)>> {
        let mut fields = Vec::new();
        let mut at = self;
        loop {
            match at {
                Row::Empty => return Some(fields),
                Row::Extend {
                    label, field, rest, ..
                } => {
                    fields.push((label.as_str(), &**field));
                    at = rest;
                }
                Row::Var(_) | Row::Maybe { .. } => return None,
            }
        }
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
    use crate::types::ty::{Group, PLAIN};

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
