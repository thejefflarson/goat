//! Holding a type to the constraints its variables carry.

use super::resolve::{resolve, resolve_row, self_def};
use super::{Caches, Forced, ForcedAbsent, Held, KindMap, Unifier};
use crate::subst::store::Store;
use crate::types::kinds::{Kind, Kinds, Offender, Violation, is_list_tag};
use crate::types::ty::{ABSENT, Row, Ty, TypeVar};

impl Unifier {
    /// Require `ty` to satisfy every constraint in `kinds`. A variable inside
    /// `ty` takes on the constraint, to be checked when it is bound; a type that
    /// can never satisfy it is a [`Violation`].
    pub fn constrain(&mut self, ty: &Ty, kinds: Kinds) -> Result<(), Violation> {
        kinds
            .iter()
            .try_for_each(|kind| self.constrain_kind(ty, kind, &mut Vec::new()))
    }

    /// `bound` holds the `μ` binders around `ty`: they stand for the type being
    /// walked, which is already being checked.
    pub(super) fn constrain_kind(
        &mut self,
        ty: &Ty,
        kind: Kind,
        bound: &mut Vec<TypeVar>,
    ) -> Result<(), Violation> {
        let ty = resolve(&self.store, &self.caches, ty);
        let fail = |ty: &Ty| {
            Err(Violation {
                kind,
                offender: Offender::Type(ty.clone()),
            })
        };
        match (&ty, kind) {
            (Ty::Var(v), _) if bound.contains(v) => Ok(()),
            (Ty::Var(v), _) if self.store.self_defs.contains_key(v) => {
                let def = self
                    .store
                    .self_defs
                    .get(v)
                    .cloned()
                    .expect("checked just above");
                bound.push(*v);
                let result = self.constrain_kind(&def, kind, bound);
                bound.pop();
                result
            }
            (Ty::Var(v), _) => self.add_kind(KindMap::Ty, *v, kind),
            (Ty::Int, Kind::Quot) => fail(&ty),
            (
                Ty::Int | Ty::Float,
                Kind::Eq | Kind::Numeric | Kind::Ordered | Kind::Literal | Kind::Quot,
            ) => Ok(()),
            (Ty::Str, Kind::Eq | Kind::Appendable) => Ok(()),
            (Ty::Bool | Ty::Unit | Ty::Foreign(_), Kind::Eq) => Ok(()),
            (Ty::Record(row), Kind::Eq | Kind::Numeric | Kind::Quot) => {
                self.constrain_row(row, kind, bound, Some(row))
            }
            (Ty::Variant(row), Kind::Eq) => self.constrain_row(row, kind, bound, None),
            (Ty::Variant(row), Kind::Appendable) => self.constrain_list(row),
            (Ty::Rec(binder, body), Kind::Eq) => {
                bound.push(*binder);
                let result = self.constrain_kind(body, kind, bound);
                bound.pop();
                result
            }
            (Ty::Rec(..), Kind::Appendable) => match ty.unfold_head() {
                Ty::Variant(row) => self.constrain_list(&row),
                _ => fail(&ty),
            },
            _ => fail(&ty),
        }
    }

    /// A field whose presence is still open takes the constraint on its type,
    /// unless that type could never meet it: then the field is absent, the one
    /// way the record can satisfy the constraint. `whole` is the record's row
    /// when it is one that may be decided that way.
    pub(super) fn constrain_row(
        &mut self,
        row: &Row,
        kind: Kind,
        bound: &mut Vec<TypeVar>,
        whole: Option<&Row>,
    ) -> Result<(), Violation> {
        match resolve_row(&self.store, &self.caches, row) {
            Row::Empty => Ok(()),
            Row::Var(v) => self.add_kind(KindMap::Row, v, kind),
            Row::Maybe {
                label,
                pres,
                field,
                rest,
                ..
            } if whole.is_some()
                && (never_meets(&self.store, &self.caches, &field, kind)
                    || held_offender(&self.held, &self.store, &self.caches, pres, kind)
                        .is_some()) =>
            {
                if let Some(whole) = whole {
                    let offender = held_offender(&self.held, &self.store, &self.caches, pres, kind)
                        .unwrap_or_else(|| (*field).clone());
                    self.note_forced(&label, &offender, kind, whole);
                }
                self.bind_var(pres, ABSENT);
                self.constrain_row(&rest, kind, bound, whole)
            }
            Row::Extend { field, rest, .. } => {
                self.constrain_field(&field, kind, bound)?;
                self.constrain_row(&rest, kind, bound, whole)
            }
            Row::Maybe { field, rest, .. } => {
                self.constrain_kind(&field, kind, bound)?;
                self.constrain_row(&rest, kind, bound, whole)
            }
        }
    }

    /// A field that is a `Literal` variable meets `Quot` at `Float`, as two variables do in
    /// `unify_node`. The plain unifier's `float_fields` makes the same binds.
    pub(super) fn constrain_field(
        &mut self,
        field: &Ty,
        kind: Kind,
        bound: &mut Vec<TypeVar>,
    ) -> Result<(), Violation> {
        match resolve(&self.store, &self.caches, field) {
            Ty::Var(w)
                if !bound.contains(&w)
                    && self_def(&self.store, &Ty::Var(w)).is_none()
                    && self
                        .store
                        .kinds_of(&w)
                        .is_some_and(|k| k.meet_at_float(Some(Kinds::of(kind)))) =>
            {
                self.store.take_kinds(&w);
                self.bind_var(w, Ty::Float);
                self.bound.push(w);
                Ok(())
            }
            _ => self.constrain_kind(field, kind, bound),
        }
    }

    /// Remember why `label` was taken as absent: the error the constraint would
    /// have raised on a record with that field.
    pub(super) fn note_forced(&mut self, label: &str, field: &Ty, kind: Kind, whole: &Row) {
        let Some((span, op)) = self.report.sort_site else {
            return;
        };
        let violation = Violation {
            kind,
            offender: Offender::Type(field.clone()),
        };
        let whole = self.shown(&Ty::Record(whole.clone()));
        self.report.forced_absent.push(ForcedAbsent {
            label: label.to_string(),
            span,
            why: Forced::Violation {
                violation,
                whole,
                op,
            },
        });
    }

    /// A variant is a list when its tags are only `Empty` and `Link`. An open
    /// row may still grow, so its tail is held to the same tags.
    pub(super) fn constrain_list(&mut self, row: &Row) -> Result<(), Violation> {
        let mut cursor = resolve_row(&self.store, &self.caches, row);
        loop {
            match cursor {
                Row::Empty => return Ok(()),
                Row::Var(v) => return self.add_kind(KindMap::Row, v, Kind::Appendable),
                Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } => {
                    if !is_list_tag(&label) {
                        return Err(Violation {
                            kind: Kind::Appendable,
                            offender: Offender::Type(Ty::Variant(row.clone())),
                        });
                    }
                    cursor = resolve_row(&self.store, &self.caches, &rest);
                }
            }
        }
    }

    pub(super) fn add_kind(
        &mut self,
        map: KindMap,
        var: TypeVar,
        kind: Kind,
    ) -> Result<(), Violation> {
        let table = match map {
            KindMap::Ty => &self.store.kinds,
            KindMap::Row => &self.store.row_kinds,
        };
        let kinds = table.get(&var).copied().unwrap_or_default().with(kind);
        if kinds.conflicts() {
            return Err(Violation {
                kind,
                offender: Offender::Both,
            });
        }
        match map {
            KindMap::Ty => self.store.set_kinds(var, kinds),
            KindMap::Row => self.store.set_row_kinds(var, kinds),
        }
        Ok(())
    }
}

/// The type a spread wrote into an entry of presence `pres` that can never
/// meet `kind`: the entry can only be absent.
pub(super) fn held_offender(
    held: &[Held],
    store: &Store,
    caches: &Caches,
    pres: TypeVar,
    kind: Kind,
) -> Option<Ty> {
    if held.is_empty() {
        return None;
    }
    let pres = resolve(store, caches, &Ty::Var(pres));
    held.iter()
        .filter(|h| resolve(store, caches, &Ty::Var(h.pres)) == pres)
        .find(|h| never_meets(store, caches, &h.value, kind))
        .map(|h| h.value.clone())
}

/// Whether `ty` fails `kind` by its own shape, whatever its variables turn
/// out to be and whichever of its open fields end up present.
pub(super) fn never_meets(store: &Store, caches: &Caches, ty: &Ty, kind: Kind) -> bool {
    match (resolve(store, caches, ty), kind) {
        (Ty::Var(_) | Ty::Variant(_), _) => false,
        (Ty::Int, Kind::Quot) => true,
        (
            Ty::Int | Ty::Float,
            Kind::Eq | Kind::Numeric | Kind::Ordered | Kind::Literal | Kind::Quot,
        ) => false,
        (Ty::Str, Kind::Eq | Kind::Appendable) => false,
        (Ty::Bool | Ty::Unit | Ty::Foreign(_), Kind::Eq) => false,
        (Ty::Record(row), Kind::Eq | Kind::Numeric | Kind::Quot) => {
            row_never_meets(store, caches, &row, kind)
        }
        (Ty::Rec(_, body), Kind::Eq) => never_meets(store, caches, &body, kind),
        _ => true,
    }
}

pub(super) fn row_never_meets(store: &Store, caches: &Caches, row: &Row, kind: Kind) -> bool {
    match resolve_row(store, caches, row) {
        Row::Extend { field, rest, .. } => {
            never_meets(store, caches, &field, kind) || row_never_meets(store, caches, &rest, kind)
        }
        Row::Maybe { rest, .. } => row_never_meets(store, caches, &rest, kind),
        Row::Empty | Row::Var(_) => false,
    }
}
