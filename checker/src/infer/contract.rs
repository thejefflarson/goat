use super::diagnose::tag_list;
use super::{Inferer, Outputs};
use crate::error::GoatError;
use crate::hir::{ContractBinding, Interactive};
use crate::kinds::is_list_tag;
use crate::ty::{Row, Ty, field_of};
use crate::vocab::{Vocab, list};
use goat_unify::unifier::row_shape;
use std::rc::Rc;
pub(super) fn contract_ty(out: &Outputs, binding: &ContractBinding) -> Ty {
    out.node_types[&binding.use_id].clone()
}

impl Inferer {
    pub(super) fn contract_error(&mut self, binding: &ContractBinding, message: String) {
        self.solver
            .diag
            .errors
            .push(GoatError::new(binding.span, message));
    }

    /// `init : M`, `update : (M, E) -> M`, `draw : (M) -> List(S)`, with `M` a
    /// record and `E` and `S` variants. The three types are the uses the
    /// root's tail makes, so unifying them here fixes what mono specializes.
    pub(super) fn check_contract(&mut self, contract: &Interactive, vocab: &Vocab) {
        for decoder in &contract.decoders {
            if let Some(expected) = vocab.decoder_ty(&decoder.function) {
                let actual = contract_ty(&self.out, &decoder.binding);
                let what = format!(
                    "the host's `{}` decodes its events, so it must have the type",
                    decoder.function
                );
                self.unify_vocab(&decoder.binding, &actual, &expected, &what);
            }
        }
        let model = contract_ty(&self.out, &contract.init);
        if !matches!(self.solver.resolve_head(&model), Ty::Record(_)) {
            self.contract_error(
                &contract.init,
                format!(
                    "init must be a record, like {{x: 0, y: 0}}, not `{}`",
                    self.solver.shown_ty(&model)
                ),
            );
            return;
        }

        let update = contract_ty(&self.out, &contract.update);
        match self.solver.resolve_head(&update) {
            Ty::Func(args, ret) if args.len() == 2 => {
                self.unify_contract(&contract.update, &args[0], &model, "update's model");
                self.unify_contract(&contract.update, &ret, &model, "update's result");
                self.check_events(&contract.update, &args[1], vocab);
            }
            other => self.contract_error(&contract.update,
                format!(
                    "update must be a function of a model and an event, like program(model, event); this is `{}`",
                    self.solver.shown_ty(&other)
                ),
            ),
        }

        let draw = contract_ty(&self.out, &contract.draw);
        match self.solver.resolve_head(&draw) {
            Ty::Func(args, ret) if args.len() == 1 => {
                self.unify_contract(&contract.draw, &args[0], &model, "draw's model");
                if self.is_list_of_variants(&ret) {
                    self.check_shapes(&contract.draw, &ret, vocab);
                } else {
                    self.contract_error(&contract.draw,
                        format!(
                            "draw must return a list of shapes, like [Line({{x1: 0, y1: 0, x2: 5, y2: 5, color: \"black\"}})], not `{}`",
                            self.solver.shown_ty(&ret)
                        ),
                    );
                }
            }
            other => self.contract_error(
                &contract.draw,
                format!(
                    "draw must be a function of the model, like program(model); this is `{}`",
                    self.solver.shown_ty(&other)
                ),
            ),
        }

        if let Some(handle) = foreign_inside(&self.solver.u.finish(&model)) {
            self.contract_error(&contract.init,
                format!(
                    "the model can't hold `{handle}`: it belongs to the host, and a program that reloads can't keep it. \
                     Ask the host for it again when you need it."
                ),
            );
        }

        if let Some(function) = self.solver.u.finish(&model).find_plain_func() {
            let function = self.solver.shown_ty(function);
            self.contract_error(&contract.init,
                format!(
                    "the model can hold methods but not plain functions, and `{function}` has no `self`. \
                     Write `self` first to make it a method, or keep it at the top level."
                ),
            );
        }
    }

    /// The event type is exactly the tags `update` handles, each carrying what
    /// the host sends. Closing the row is what lets the backend build one
    /// constructor per handled tag (ADR 0015).
    pub(super) fn check_events(&mut self, binding: &ContractBinding, event: &Ty, vocab: &Vocab) {
        let Ty::Variant(row) = self.solver.resolve_head(event) else {
            self.contract_error(binding,
                format!(
                    "update's second argument must be an event, a tag like Tick(dt) or KeyDown(key), not `{}`",
                    self.solver.shown_ty(event)
                ),
            );
            return;
        };
        let (tags, tail) = row_shape(&row);
        let known: Vec<&str> = vocab.events.iter().map(|e| e.name.as_str()).collect();
        if self.reject_unknown(binding, &tags, &known, "the host doesn't send", "event") {
            return;
        }
        for tag in &tags {
            if let (Some(payload), Some(event)) = (field_of(&row, tag), vocab.event(tag)) {
                let what = format!("the host's `{tag}` event carries");
                self.unify_vocab(binding, payload, &event.payload, &what);
            }
        }
        if let Some(var) = tail {
            self.solver.u.store.bind_row(var, Rc::new(Row::Empty));
        }
    }

    /// `draw`'s shapes come from the host's vocabulary, each with the payload
    /// the host reads.
    pub(super) fn check_shapes(&mut self, binding: &ContractBinding, shapes: &Ty, vocab: &Vocab) {
        // A list literal types each element on its own; unifying with one list
        // type makes every element the same `Shape`.
        let (item, binder) = (self.solver.u.fresh(), self.solver.u.fresh_id());
        self.solver
            .unify(shapes, &list(binder, item.clone()), binding.span);
        let Ty::Variant(row) = self.solver.resolve_head(&item) else {
            return;
        };
        let (tags, tail) = row_shape(&row);
        let known: Vec<&str> = vocab.shapes.iter().map(|s| s.name.as_str()).collect();
        if self.reject_unknown(binding, &tags, &known, "the host can't draw", "shape") {
            return;
        }
        for tag in &tags {
            let binder = self.solver.u.fresh_id();
            if let (Some(payload), Some(expected)) =
                (field_of(&row, tag), vocab.shape_payload(tag, binder))
            {
                let what = format!("the host's `{tag}` shape needs");
                self.unify_vocab(binding, payload, &expected, &what);
            }
        }
        if let Some(var) = tail {
            self.solver.u.store.bind_row(var, Rc::new(Row::Empty));
        }
        // The host matches what `draw` returns.
        self.out.matched.extend(tags);
    }

    /// Report the tags outside `known`; true if there were any.
    pub(super) fn reject_unknown(
        &mut self,
        binding: &ContractBinding,
        tags: &[String],
        known: &[&str],
        verb: &str,
        noun: &str,
    ) -> bool {
        let unknown: Vec<String> = tags
            .iter()
            .filter(|t| !known.contains(&t.as_str()))
            .cloned()
            .collect();
        if unknown.is_empty() {
            return false;
        }
        let known: Vec<String> = known.iter().map(|t| t.to_string()).collect();
        let named = match unknown.as_slice() {
            [only] => format!("a `{only}` {noun}"),
            _ => format!("{} {noun}s", tag_list(&unknown, "or")),
        };
        self.contract_error(
            binding,
            format!("{verb} {named}; the host knows {}", tag_list(&known, "and")),
        );
        true
    }

    pub(super) fn unify_vocab(
        &mut self,
        binding: &ContractBinding,
        actual: &Ty,
        expected: &Ty,
        what: &str,
    ) {
        let before = self.solver.diag.errors.len();
        self.solver.unify(actual, expected, binding.span);
        let expected = self.solver.shown_ty(expected);
        for error in &mut self.solver.diag.errors[before..] {
            error.message = format!("{what} `{expected}`: {}", error.message);
        }
    }

    pub(super) fn unify_contract(
        &mut self,
        binding: &ContractBinding,
        actual: &Ty,
        model: &Ty,
        what: &str,
    ) {
        let before = self.solver.diag.errors.len();
        self.solver.unify(actual, model, binding.span);
        for error in &mut self.solver.diag.errors[before..] {
            error.message = format!(
                "{what} must have the type of init's value: {}",
                error.message
            );
        }
    }

    /// Whether `ty` is a list whose items are variants, or not yet known.
    pub(super) fn is_list_of_variants(&self, ty: &Ty) -> bool {
        let Ty::Variant(row) = self.solver.resolve_head(ty).unfold_head() else {
            return false;
        };
        let (labels, _) = row_shape(&row);
        if !labels.iter().all(|l| is_list_tag(l)) {
            return false;
        }
        let Some(link) = field_of(&row, "Link") else {
            return true;
        };
        let Ty::Record(link) = self.solver.resolve_head(link) else {
            return false;
        };
        field_of(&link, "0").is_some_and(|item| {
            matches!(self.solver.resolve_head(item), Ty::Variant(_) | Ty::Var(_))
        })
    }
}

/// The name of a foreign type held anywhere inside `ty`, outside any function.
pub(super) fn foreign_inside(ty: &Ty) -> Option<String> {
    match ty {
        Ty::Foreign(_) => Some(ty.to_string()),
        Ty::Record(row) | Ty::Variant(row) => row.fields().find_map(foreign_inside),
        Ty::Rec(_, body) => foreign_inside(body),
        Ty::Func(..) | Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit => None,
    }
}
