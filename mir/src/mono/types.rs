use super::{Assumed, Family, FnCx, Imports, Layouts, Source, Subst, intern_index};
use crate::canon::{canonical, ground_fields, has_structural_rec};
use crate::mir::{DataId, HeapKind, Layout, LayoutId, MTy, Sig, SigId};
use goat_checker::hir::ExprId;
use goat_checker::lower::payload;
use goat_checker::ty::{ABSENT, PLAIN, PRESENT, Row, Scheme, Ty, TypePairs, TypeVar};
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

/// The walk of [`Source::ground`].
#[derive(Default)]
struct Grounding {
    /// The `μ` binders enclosing the part being read; they are not in the substitution and stay
    /// as variables.
    bound: Vec<TypeVar>,
    /// Each recursive body already ground, by its address.
    bodies: HashMap<*const Ty, Arc<Ty>>,
}

impl Source<'_> {
    pub(super) fn node_ty(&self, cx: &FnCx, id: ExprId) -> Ty {
        self.ground(&self.typed.node_types[&id], &cx.subst)
    }

    /// Apply `subst`, defaulting unconstrained type variables to `Unit` and
    /// row variables to the empty row. The result is canonical (see
    /// `canon::canonical`), so equal types are `==` and safe to key on.
    pub(super) fn ground(&self, ty: &Ty, subst: &Subst) -> Ty {
        canonical(&self.ground_in(ty, subst, &mut Grounding::default()))
    }

    fn ground_in(&self, ty: &Ty, subst: &Subst, at: &mut Grounding) -> Ty {
        match ty {
            Ty::Var(v) if at.bound.contains(v) => ty.clone(),
            Ty::Var(v) => subst.get(v).cloned().unwrap_or_else(|| {
                if self.typed.number_vars.contains(v) {
                    Ty::Int
                } else {
                    Ty::Unit
                }
            }),
            Ty::Func(args, ret) => Ty::Func(
                args.iter().map(|a| self.ground_in(a, subst, at)).collect(),
                Arc::new(self.ground_in(ret, subst, at)),
            ),
            Ty::Record(row) => Ty::Record(self.ground_row(row, subst, at)),
            Ty::Variant(row) => Ty::Variant(self.ground_row(row, subst, at)),
            Ty::Rec(binder, body) => {
                let key = Arc::as_ptr(body);
                if let Some(done) = at.bodies.get(&key) {
                    return Ty::Rec(*binder, Arc::clone(done));
                }
                at.bound.push(*binder);
                let ground = Arc::new(self.ground_in(body, subst, at));
                at.bound.pop();
                at.bodies.insert(key, Arc::clone(&ground));
                Ty::Rec(*binder, ground)
            }
            other => other.clone(),
        }
    }

    /// Ground `row` into a closed row with its fields stably sorted by label,
    /// the order of its layout slots.
    fn ground_row(&self, row: &Row, subst: &Subst, at: &mut Grounding) -> Row {
        let mut fields = Vec::new();
        self.flatten_row(row, subst, at, &mut fields);
        fields.sort_by(|a, b| a.0.cmp(&b.0));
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

    fn flatten_row(
        &self,
        row: &Row,
        subst: &Subst,
        at: &mut Grounding,
        out: &mut Vec<(String, Ty)>,
    ) {
        match row {
            Row::Empty => {}
            Row::Var(v) => {
                if let Some(Ty::Record(tail) | Ty::Variant(tail)) = subst.get(v) {
                    self.flatten_row(tail, subst, at, out);
                }
            }
            Row::Extend {
                label, field, rest, ..
            } => {
                out.push((label.clone(), self.ground_in(field, subst, at)));
                self.flatten_row(rest, subst, at, out);
            }
            Row::Maybe {
                label,
                pres,
                field,
                rest,
                ..
            } => {
                if subst.get(pres) == Some(&PRESENT) {
                    out.push((label.clone(), self.ground_in(field, subst, at)));
                }
                self.flatten_row(rest, subst, at, out);
            }
        }
    }
}

impl Layouts {
    pub(super) fn intern(&mut self, s: &str) -> DataId {
        DataId(intern_index(&mut self.data, s.as_bytes().to_vec()) as u32)
    }

    pub(super) fn lower_ty(&mut self, imports: &Imports, ty: &Ty) -> MTy {
        match ty {
            Ty::Foreign(name) => MTy::Ptr(HeapKind::Handle(imports.drops[name])),
            Ty::Int => MTy::Int,
            Ty::Float => MTy::Float,
            Ty::Bool => MTy::Bool,
            Ty::Unit => MTy::Unit,
            Ty::Func(..) | Ty::Record(_) if has_structural_rec(ty) => {
                self.lower_rec(imports, ty, ty.clone())
            }
            Ty::Func(args, ret) => {
                let sig = Sig {
                    params: args.iter().map(|a| self.lower_ty(imports, a)).collect(),
                    ret: self.lower_ty(imports, ret),
                };
                let id = intern_index(&mut self.sigs, sig);
                MTy::Ptr(HeapKind::Closure(SigId(id as u32)))
            }
            Ty::Record(row) => {
                let mut fields = Vec::new();
                for (_, field) in ground_fields(row) {
                    fields.push(self.lower_ty(imports, field));
                }
                let id = intern_index(&mut self.shapes, Layout::Record(fields));
                MTy::Ptr(HeapKind::Record(LayoutId(id as u32)))
            }
            Ty::Str => MTy::Ptr(HeapKind::Str),
            Ty::Variant(_) => MTy::Ptr(HeapKind::Variant(
                self.variant_layout(imports, canonical(ty)),
            )),
            Ty::Rec(..) => match ty.unfold_head() {
                Ty::Variant(_) => MTy::Ptr(HeapKind::Variant(
                    self.variant_layout(imports, canonical(ty)),
                )),
                Ty::Rec(..) => MTy::Unit,
                head if has_structural_rec(ty) => self.lower_rec(imports, ty, head),
                head => self.lower_ty(imports, &head),
            },
            Ty::Var(_) => unreachable!("type variable survived grounding"),
        }
    }

    /// A `μ` type whose head is a function or record. Its sig or layout id is
    /// reserved first, then filled, so the cycle back to `ty` finds the id.
    fn lower_rec(&mut self, imports: &Imports, ty: &Ty, head: Ty) -> MTy {
        let key = canonical(ty);
        if let Some(done) = self.rec_tys.get(&key) {
            return *done;
        }
        let poison = MTy::Ptr(HeapKind::Closure(SigId(u32::MAX)));
        match head {
            Ty::Func(args, ret) => {
                let id = self.sigs.len();
                self.sigs.push(Sig {
                    params: vec![poison],
                    ret: MTy::Unit,
                });
                let mty = MTy::Ptr(HeapKind::Closure(SigId(id as u32)));
                self.rec_tys.insert(key, mty);
                let sig = Sig {
                    params: args.iter().map(|a| self.lower_ty(imports, a)).collect(),
                    ret: self.lower_ty(imports, &ret),
                };
                self.sigs[id] = sig;
                mty
            }
            Ty::Record(row) => {
                let id = self.shapes.len();
                self.shapes.push(Layout::Record(vec![poison]));
                let mty = MTy::Ptr(HeapKind::Record(LayoutId(id as u32)));
                self.rec_tys.insert(key, mty);
                let mut fields = Vec::new();
                for (_, field) in ground_fields(&row) {
                    fields.push(self.lower_ty(imports, field));
                }
                self.shapes[id] = Layout::Record(fields);
                mty
            }
            other => self.lower_ty(imports, &other),
        }
    }

    /// The layout of the variant type `key` (canonical): that of the first
    /// family whose tags it agrees with, else a new one. Registered before its
    /// payloads are lowered, so a payload that mentions `key` again resolves to
    /// this id; every cycle in a type crosses a variant, so lowering ends.
    fn variant_layout(&mut self, imports: &Imports, key: Ty) -> LayoutId {
        if let Some(&id) = self.variants.get(&key) {
            return id;
        }
        let mut joined = None;
        for family in &self.families {
            let mut assumed = vec![(key.clone(), family.layout)];
            if self.agrees(&key, family, &mut assumed) {
                joined = Some(assumed);
                break;
            }
        }
        let members = joined.unwrap_or_else(|| {
            let id = LayoutId(self.shapes.len() as u32);
            self.shapes.push(Layout::Variant(BTreeMap::new()));
            self.families.push(Family {
                layout: id,
                payloads: HashMap::new(),
            });
            vec![(key.clone(), id)]
        });
        self.variants.extend(members.iter().cloned());
        for (member, id) in &members {
            let row = variant_row(member);
            let family = self
                .families
                .iter_mut()
                .find(|f| f.layout == *id)
                .expect("layout belongs to a family");
            for (label, payload) in ground_fields(&row) {
                family
                    .payloads
                    .entry(label.clone())
                    .or_insert_with(|| payload.clone());
            }
        }
        for (member, id) in &members {
            let row = variant_row(member);
            for (label, payload) in ground_fields(&row) {
                let fields = payload_fields(payload)
                    .iter()
                    .map(|t| self.lower_ty(imports, t))
                    .collect();
                let Layout::Variant(table) = &mut self.shapes[id.0 as usize] else {
                    unreachable!("a family's layout is a variant");
                };
                table.insert(self.tags[label], fields);
            }
        }
        self.variants[&key]
    }

    /// Whether the variant type `key` can join `family`: it shares a tag with
    /// the family, and every tag it shares has a compatible payload. Two uses
    /// of one value always share the value's own tag, so types with nothing in
    /// common stay apart. Nested variant types that must join a family for that
    /// to hold are added to `assumed`.
    fn agrees(&self, key: &Ty, family: &Family, assumed: &mut Assumed) -> bool {
        let row = variant_row(key);
        let mut shared = false;
        let agree = ground_fields(&row).all(|(label, payload)| {
            family.payloads.get(label).is_none_or(|have| {
                shared = true;
                self.compatible(payload, have, assumed)
            })
        });
        agree && shared
    }

    /// Whether two payload types lower to the same slots once the variants
    /// inside them are compared by family instead of by width. A variant not
    /// yet lowered is assumed to join the family of the one it is compared to.
    fn compatible(&self, a: &Ty, b: &Ty, assumed: &mut Assumed) -> bool {
        self.compatible_in(a, b, assumed, &mut TypePairs::default())
    }

    /// `seen` holds the pairs of `μ` types already being compared: a function or
    /// record cycle (a task handle's methods take the handle) unfolds back to
    /// the same pair, which is compatible coinductively. A cycle through a
    /// variant ends in `assumed` instead.
    fn compatible_in(&self, a: &Ty, b: &Ty, assumed: &mut Assumed, seen: &mut TypePairs) -> bool {
        if a == b {
            return true;
        }
        if matches!((a, b), (Ty::Rec(..), _) | (_, Ty::Rec(..))) && !seen.insert(a, b) {
            return true;
        }
        match (a.unfold_head(), b.unfold_head()) {
            (a @ Ty::Variant(_), b @ Ty::Variant(_)) => {
                let (a, b) = (canonical(&a), canonical(&b));
                let family_of = |ty: &Ty, assumed: &Assumed| {
                    assumed
                        .iter()
                        .find(|(t, _)| t == ty)
                        .map(|(_, id)| *id)
                        .or_else(|| self.variants.get(ty).copied())
                };
                match (family_of(&a, assumed), family_of(&b, assumed)) {
                    (Some(x), Some(y)) => x == y,
                    (None, Some(y)) => {
                        assumed.push((a.clone(), y));
                        self.families
                            .iter()
                            .find(|f| f.layout == y)
                            .is_some_and(|f| self.agrees(&a, f, assumed))
                    }
                    _ => false,
                }
            }
            (Ty::Record(a), Ty::Record(b)) => {
                let a: Vec<_> = ground_fields(&a).collect();
                let b: Vec<_> = ground_fields(&b).collect();
                a.len() == b.len()
                    && a.iter().zip(&b).all(|((la, ta), (lb, tb))| {
                        la == lb && self.compatible_in(ta, tb, assumed, seen)
                    })
            }
            (Ty::Func(pa, ra), Ty::Func(pb, rb)) => {
                pa.len() == pb.len()
                    && pa
                        .iter()
                        .zip(&pb)
                        .all(|(a, b)| self.compatible_in(a, b, assumed, seen))
                    && self.compatible_in(&ra, &rb, assumed, seen)
            }
            (a, b) => a == b,
        }
    }
}

/// The type variables of `scheme` as `use_ty` instantiates them.
pub(super) fn instance(scheme: &Scheme, use_ty: &Ty) -> Vec<(TypeVar, Ty)> {
    let mut found = Subst::new();
    match_ty(&scheme.ty, use_ty, &mut found);
    scheme
        .vars
        .iter()
        .filter_map(|v| found.remove(v).map(|ty| (*v, ty)))
        .collect()
}

/// Recover the substitution that makes `template` equal the ground `actual`.
pub(super) fn match_ty(template: &Ty, actual: &Ty, subst: &mut Subst) {
    match_ty_in(template, actual, subst, &mut TypePairs::default());
}

/// `seen` holds the pairs of recursive types already being matched: unfolding
/// a `μ` re-exposes the same `μ` one level down, so a repeated pair is
/// matched coinductively, as the checker unifies them.
pub(super) fn match_ty_in(template: &Ty, actual: &Ty, subst: &mut Subst, seen: &mut TypePairs) {
    match (template, actual) {
        (Ty::Var(v), t) => {
            let prev = subst.insert(*v, t.clone());
            debug_assert!(
                prev.is_none_or(|p| canonical(&p) == canonical(t)),
                "inconsistent instantiation"
            );
        }
        (Ty::Rec(..), _) | (_, Ty::Rec(..)) => {
            if seen.insert(template, actual) {
                match_ty_in(&template.unfold_head(), &actual.unfold_head(), subst, seen);
            }
        }
        (Ty::Func(ta, tr), Ty::Func(aa, ar)) => {
            for (t, a) in ta.iter().zip(aa) {
                match_ty_in(t, a, subst, seen);
            }
            match_ty_in(tr, ar, subst, seen);
        }
        (Ty::Record(template), Ty::Record(actual)) => {
            match_row(template, actual, subst, seen, Ty::Record);
        }
        (Ty::Variant(template), Ty::Variant(actual)) => {
            match_row(template, actual, subst, seen, Ty::Variant);
        }
        (t, a) => debug_assert_eq!(t, a, "template does not match use site"),
    }
}

/// Match the fields `template` names against those of `actual`; its tail
/// variable, if open, takes the rest, wrapped by `wrap` into the row's type.
pub(super) fn match_row(
    template: &Row,
    actual: &Row,
    subst: &mut Subst,
    seen: &mut TypePairs,
    wrap: fn(Row) -> Ty,
) {
    let mut rest: Vec<_> = ground_fields(actual).collect();
    let mut row = template;
    loop {
        match row {
            Row::Extend {
                label,
                field,
                rest: next,
                ..
            } => {
                if let Some(at) = rest.iter().position(|(l, _)| *l == label) {
                    match_ty_in(field, rest.remove(at).1, subst, seen);
                }
                row = next;
            }
            Row::Maybe {
                label,
                pres,
                field,
                rest: next,
                ..
            } => {
                let found = rest.iter().position(|(l, _)| *l == label);
                if let Some(at) = found {
                    match_ty_in(field, rest.remove(at).1, subst, seen);
                }
                subst.insert(*pres, if found.is_some() { PRESENT } else { ABSENT });
                row = next;
            }
            Row::Var(v) => {
                let tail = rest
                    .into_iter()
                    .rev()
                    .fold(Row::Empty, |r, (l, f)| Row::Extend {
                        at: Default::default(),
                        label: l.clone(),
                        field: Arc::new(f.clone()),
                        method: Arc::new(PLAIN),
                        rest: Arc::new(r),
                    });
                subst.insert(*v, wrap(tail));
                break;
            }
            Row::Empty => break,
        }
    }
}

/// The row of the variant type `key`, unfolded if it is recursive.
pub(super) fn variant_row(key: &Ty) -> Row {
    match key.unfold_head() {
        Ty::Variant(row) => row,
        _ => unreachable!("a variant key unfolds to a variant"),
    }
}

/// The layout slot of `label` in a ground record row.
pub(super) fn field_index(row: &Row, label: &str) -> usize {
    ground_fields(row)
        .position(|(l, _)| l == label)
        .expect("checked record has the field")
}

/// The fields of a multi-argument tag's payload record, in argument order.
pub(super) fn positional_fields(payload: &Ty) -> Option<Vec<Ty>> {
    // A payload record that mentions its own variant is itself a `μ`.
    let Ty::Record(row) = payload.unfold_head() else {
        return None;
    };
    let fields = payload::positional_fields(&row)?;
    Some(fields.into_iter().cloned().collect())
}

/// The slots a tag's payload occupies: none for `Unit`, one per argument for a
/// positional record (stored flat, not behind a record), else one.
pub(super) fn payload_fields(payload: &Ty) -> Vec<Ty> {
    match payload {
        Ty::Unit => Vec::new(),
        other => positional_fields(other).unwrap_or_else(|| vec![other.clone()]),
    }
}

#[cfg(test)]
mod payload_tests {
    use super::*;
    use crate::canon::row_from;

    fn record(labels: &[&str]) -> Ty {
        Ty::Record(row_from(
            labels.iter().map(|l| (l.to_string(), Ty::Int)).collect(),
        ))
    }

    #[test]
    fn a_payload_record_is_flat_slots_from_two_fields_up() {
        assert_eq!(payload_fields(&Ty::Unit), Vec::<Ty>::new());
        assert_eq!(payload_fields(&record(&["0"])), vec![record(&["0"])]);
        assert_eq!(payload_fields(&record(&["1", "0"])), vec![Ty::Int; 2]);
        assert_eq!(
            payload_fields(&record(&["a", "b"])),
            vec![record(&["a", "b"])]
        );
    }
}
