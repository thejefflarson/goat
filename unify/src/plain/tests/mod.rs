//! Tests of the plain fragment's unifier, grouped by what they exercise.

mod basics;
mod budget;
mod flags;
mod kinds;
mod lacks;
mod occurs;
mod presence;
mod receivers;
mod records;
mod recursive;
mod surface;

use crate::plain::{Assume, Head, OCCURS_DEPTH, OCCURS_WORK, Outside, head, unify_plain};
use crate::subst::store::Store;
use crate::types::kinds::{Kind, Kinds};
use crate::types::ty::{METHOD, Origin, PLAIN, Row, RowKind, Ty, TypeVar};
use crate::unifier::Unifier;
use crate::unifier::tests::{SPAN, extend, maybe, unifier};
use std::rc::Rc;
use std::sync::Arc;

struct Probe {
    escapes: usize,
    row_escapes: usize,
    variant_escapes: usize,
    method_flags: Vec<String>,
    row_budget: bool,
    clashes: usize,
    not_numbers: usize,
    arities: usize,
    too_complex: usize,
    bound: Vec<TypeVar>,
    within_budget: bool,
    entries: usize,
    assumed: Vec<(Ty, Ty)>,
    assumed_limit: usize,
    grown: Vec<(TypeVar, TypeVar)>,
    clashing_fields: bool,
    forced: Vec<String>,
    unexpected: Vec<String>,
    missing: Vec<String>,
}

impl Default for Probe {
    fn default() -> Self {
        Probe {
            escapes: 0,
            row_escapes: 0,
            variant_escapes: 0,
            method_flags: Vec::new(),
            row_budget: true,
            clashes: 0,
            not_numbers: 0,
            arities: 0,
            too_complex: 0,
            bound: Vec::new(),
            within_budget: true,
            entries: 0,
            assumed: Vec::new(),
            assumed_limit: usize::MAX,
            grown: Vec::new(),
            clashing_fields: false,
            forced: Vec::new(),
            unexpected: Vec::new(),
            missing: Vec::new(),
        }
    }
}

impl Outside for Probe {
    fn within_budget(&mut self, _: &mut Store, _: &Ty) -> bool {
        self.within_budget
    }
    fn within_row_budget(&mut self, _: &mut Store, _: &Row) -> bool {
        self.row_budget
    }
    fn binding(&mut self, _: &Store, _: TypeVar, _: &Ty) {}
    fn row_binding(&mut self, _: TypeVar) {}
    fn note_bound(&mut self, var: TypeVar) {
        self.bound.push(var);
    }
    fn too_complex(&mut self, _: &mut Store) {
        self.too_complex += 1;
    }
    fn clash(&mut self, _: &mut Store, _: &Ty, _: &Ty) {
        self.clashes += 1;
    }
    fn not_number(&mut self, _: &mut Store, _: &Ty, _: bool) {
        self.not_numbers += 1;
    }
    fn arity(&mut self, _: &mut Store, _: &Ty, _: &Ty) {
        self.arities += 1;
    }
    fn method_flag(&mut self, _: &mut Store, label: &str) {
        self.method_flags.push(label.to_string());
    }
    fn fields_clash(&mut self, _: &mut Store, _: &Ty, _: &Ty) -> bool {
        self.clashing_fields
    }
    fn forced_absent(&mut self, _: &mut Store, label: &str, _: &Ty, _: &Ty) {
        self.forced.push(label.to_string());
    }
    fn entry_start(&mut self) -> usize {
        self.entries
    }
    fn entry_done(&mut self, _: usize, _: &Origin, _: &Origin) {
        self.entries += 1;
    }
    fn escape(&mut self, _: &mut Store, _: &Ty, _: &Ty) {
        self.escapes += 1;
    }
    fn escape_row(&mut self, _: &mut Store, _: &Row, _: &Row, kind: RowKind) {
        self.row_escapes += 1;
        self.variant_escapes += usize::from(kind == RowKind::Variant);
    }
    fn unexpected_label(&mut self, _: &mut Store, label: &str, _: &Row, _: &Row, _: RowKind) {
        self.unexpected.push(label.to_string());
    }
    fn missing_label(&mut self, _: &mut Store, label: &str, _: &Row, _: &Row, _: RowKind) {
        self.missing.push(label.to_string());
    }
    fn surfaced(&mut self, grown: TypeVar, first: TypeVar) {
        self.grown.push((grown, first));
    }
    fn note_rows(&mut self, _: bool) {}
    fn assume(&mut self, a: &Ty, b: &Ty) -> Assume {
        if a == b {
            Assume::Same
        } else if self.assumed.len() > self.assumed_limit {
            Assume::TooMany
        } else if self.assumed.iter().any(|(x, y)| x == a && y == b) {
            Assume::Hit
        } else {
            self.assumed.push((a.clone(), b.clone()));
            Assume::New
        }
    }
}

fn store() -> Store {
    Store {
        next: 1000,
        ..Store::new()
    }
}

fn func(args: Vec<Ty>, ret: Ty) -> Ty {
    Ty::Func(args, Arc::new(ret))
}

fn read(store: &Store, ty: &Ty) -> Ty {
    match head(store, ty) {
        Head::Shared(rc) => (*rc).clone(),
        _ => ty.clone(),
    }
}

fn row_of(store: &Store, var: TypeVar) -> Option<Row> {
    store.row_subst.get(&var).map(|rc| (**rc).clone())
}

fn ban(s: &mut Store, var: TypeVar, labels: &[&str]) {
    s.ban_labels(var, labels.iter().map(|l| l.to_string()).collect());
}

fn lacked(s: &Store, var: TypeVar) -> Vec<String> {
    s.lacks
        .get(&var)
        .map_or_else(Vec::new, |set| set.iter().cloned().collect())
}
