use super::numbers::default_numbers;
use super::settle::Unsolved;
use super::{
    Carried, Diagnostics, Inferer, LateTagTypes, Outputs, ProgramFacts, RESOLVE_DEPTHS, Refused,
    Scope, Solver, Typed, expr,
};
use crate::error::GoatError;
use crate::hir::{Expr, ExprKind, Interactive, Span, Symbol};
use crate::invariant::required;
use crate::ty;
use crate::ty::{Row, Scheme, Ty, TypeVar, subst_row, subst_vars};
use crate::vocab::Vocab;
use goat_unify::env::index::Env;
use goat_unify::env::track;
use goat_unify::env::track::Schemes;
use goat_unify::scheme::quantify::Withheld;
use goat_unify::scheme::{inst, quantify};
use goat_unify::stats::Stats;
use goat_unify::subst::table::Table;
use goat_unify::unifier::{Copied, Forced, Held, Unifier};
use std::collections::{BTreeSet, HashMap};

/// The environment as the index sees it: a symbol counts for a variable when it is bound and
/// does not quantify the variable itself.
pub(super) struct Environment<'a>(&'a HashMap<Symbol, Scheme>, &'a Stats);

impl Env for Environment<'_> {
    fn counts_exec(&self, symbol: u32, var: u32) -> bool {
        self.1.step();
        self.0.get(&symbol).is_some_and(|s| !s.vars.contains(&var))
    }
}

impl Schemes for Environment<'_> {
    fn ty_of(&self, symbol: u32) -> Option<&Ty> {
        self.1.step();
        self.0.get(&symbol).map(|scheme| &scheme.ty)
    }

    fn vars_of(&self, symbol: u32) -> Vec<u32> {
        self.0
            .get(&symbol)
            .map(|scheme| scheme.vars.clone())
            .unwrap_or_default()
    }
}

/// The variables a type may not quantify, as [`Inferer::generalize`] asks for them: a literal's
/// (unless literals are open), one the environment mentions, and one inside a receiver's record.
/// The environment index is brought up to date at the first question that needs
/// it, and each answer is kept.
pub(super) struct Unquantifiable<'a> {
    inferer: &'a mut Inferer,
    open_literals: bool,
    selves: Option<BTreeSet<TypeVar>>,
    answers: HashMap<TypeVar, bool>,
}

impl<'a> Unquantifiable<'a> {
    pub(super) fn new(inferer: &'a mut Inferer, open_literals: bool) -> Self {
        Unquantifiable {
            inferer,
            open_literals,
            selves: None,
            answers: HashMap::new(),
        }
    }

    pub(super) fn decide(&mut self, v: TypeVar) -> bool {
        if !self.open_literals && self.inferer.is_literal(v) {
            return true;
        }
        if self.selves.is_none() {
            self.inferer.scope.sync(&mut self.inferer.solver.u);
            let mut selves = self.inferer.self_def_vars();
            selves.extend(&self.inferer.flows.withheld);
            self.selves = Some(selves);
        }
        self.inferer.scope.mentions(&self.inferer.solver.u, v)
            || self
                .selves
                .as_ref()
                .is_some_and(|selves| selves.contains(&v))
    }
}

impl Withheld for Unquantifiable<'_> {
    fn is_withheld(&mut self, v: TypeVar) -> bool {
        if let Some(answer) = self.answers.get(&v) {
            return *answer;
        }
        let answer = self.decide(v);
        self.answers.insert(v, answer);
        answer
    }
}

pub(super) fn infer_with_variable_markers(
    root: &Expr,
    interactive: Option<&Interactive>,
    vocab: &Vocab,
    dots: &mut ProgramFacts,
    stats: &mut Stats,
    refused: Refused,
) -> (Option<Typed>, Vec<GoatError>, LateTagTypes) {
    let mut inf = Inferer {
        out: Outputs {
            matched: dots.pruned_matches.clone(),
            ..Outputs::default()
        },
        solver: Solver {
            diag: Diagnostics {
                names: ty::Names::for_messages(&dots.groups),
                replaced: dots.replaced.keys().cloned().collect(),
                tag_types: dots.tag_types.clone(),
                divided_fields: dots.divided_fields,
                ..Diagnostics::default()
            },
            ..Solver::default()
        },
        dots: std::mem::take(dots),
        ..Inferer::default()
    };
    inf.solver.u.stats = std::mem::take(stats);
    let ty = inf.infer(root);
    let mut recorded = Unsolved::default();
    for (_, own) in inf.flows.members.drain() {
        recorded.append(own);
    }
    inf.solver
        .settle(&mut inf.flows, Default::default(), recorded, None);
    inf.solver.decide_held(&mut inf.scope);
    inf.solver.sweep_held();
    if let (true, Some(contract)) = (inf.solver.diag.errors.is_empty(), interactive) {
        inf.check_contract(contract, vocab);
    }
    inf.report_spent_ids(root.span);
    default_numbers(&mut inf.solver.u, &inf.out);
    inf.check_takes();
    inf.report_outgrown_types();
    let typed =
        (refused == Refused::Typed || inf.solver.diag.errors.is_empty()).then(|| inf.typed(&ty));
    *stats = std::mem::take(&mut inf.solver.u.stats);
    *dots = inf.dots;
    let late = inf.solver.late_tag_types();
    (typed, inf.solver.diag.errors, late)
}

impl Inferer {
    /// The types of what was inferred, written out. `ty` is the program's own.
    fn typed(&self, ty: &Ty) -> Typed {
        let warnings = if self.solver.diag.errors.is_empty() {
            expr::unused_tag_warnings(&self.out)
        } else {
            Vec::new()
        };
        let root_ty = self.finish_within_budget(ty).unwrap_or(Ty::Unit);
        let reads = self.dots.reads.as_ref();
        let node_types = self
            .out
            .node_types
            .iter()
            .filter(|(id, _)| reads.is_none_or(|reads| reads.contains(id)))
            .filter_map(|(id, t)| Some((*id, self.finish_within_budget(t)?)))
            .collect();
        let schemes = self
            .out
            .schemes
            .iter()
            .filter_map(|(symbol, s)| {
                let scheme = Scheme {
                    vars: s.vars.clone(),
                    ty: self.finish_within_budget(&s.ty)?,
                };
                Some((*symbol, scheme))
            })
            .collect();
        let binder_types = self
            .out
            .binders
            .iter()
            .filter_map(|(symbol, t)| Some((*symbol, self.finish_within_budget(t)?)))
            .collect();
        let number_vars = self
            .solver
            .u
            .store
            .kinds
            .iter()
            .filter(|(_, kinds)| kinds.is_scalar())
            .map(|(var, _)| var)
            .collect();
        let var_kinds = self
            .solver
            .u
            .store
            .kinds
            .iter()
            .map(|(v, k)| (v, *k))
            .collect();
        let row_var_kinds = self
            .solver
            .u
            .store
            .row_kinds
            .iter()
            .map(|(v, k)| (v, *k))
            .collect();
        let row_lacks = self
            .solver
            .u
            .store
            .lacks
            .iter()
            .map(|(v, labels)| (v, labels.clone()))
            .collect();
        let cycle_cuts = self
            .solver
            .u
            .report
            .forced_absent
            .iter()
            .filter(|f| matches!(f.why, Forced::Cycle))
            .count();
        Typed {
            root_ty,
            node_types,
            schemes,
            binder_types,
            number_vars,
            var_kinds,
            row_var_kinds,
            row_lacks,
            warnings,
            groups: Vec::new(),
            cycle_cuts,
            untyped_use: self.out.untyped_use,
        }
    }
}

impl Scope {
    pub(super) fn bind(&mut self, u: &mut Unifier, symbol: Symbol, scheme: Scheme) {
        self.unbind(u, &symbol);
        self.tracker.open.push(symbol);
        u.quantify(&scheme.vars);
        self.env.insert(symbol, scheme);
    }

    pub(super) fn unbind(&mut self, u: &mut Unifier, symbol: &Symbol) -> Option<Scheme> {
        let scheme = self.env.remove(symbol)?;
        u.unquantify(&scheme.vars);
        self.tracker.index.unindex(*symbol);
        Some(scheme)
    }

    /// Whether an open environment symbol, other than as a quantified
    /// variable of its own, mentions `var`. Exact after [`Self::sync`].
    pub(super) fn mentions(&self, u: &Unifier, var: TypeVar) -> bool {
        let mentioned = self
            .tracker
            .mentioned(&u.store, &Environment(&self.env, &u.stats), var);
        u.stats.step_walked();
        mentioned
    }

    /// Bring the index up to date: read again the symbols that became open and those mentioning
    /// a variable bound since the last sync. A symbol's free variables change only when one of
    /// them is bound, so the work follows the bindings made, not the size of the environment.
    /// Panics on a type bound more than a million levels deep, or on a presence variable bound
    /// to anything but a presence, as resolving did.
    pub(super) fn sync(&mut self, u: &mut Unifier) {
        let done = self.tracker.sync(
            &mut u.store,
            &Environment(&self.env, &u.stats),
            &RESOLVE_DEPTHS,
        );
        u.stats.step_walked();
        assert!(
            done,
            "a type is bound more than a million levels deep, or a presence is not a presence"
        );
    }
}

impl Inferer {
    pub(super) fn instantiate(&mut self, scheme: &Scheme, symbol: Option<Symbol>) -> Ty {
        let mut binders = Vec::new();
        scheme.ty.rec_binders(&mut binders);
        let carried = symbol.and_then(|symbol| self.scope.carried.get(&symbol));
        let mut vars = scheme.vars.clone();
        vars.extend(carried.iter().flat_map(|c| &c.siblings));
        let (mapping, fresh) = self.solver.copy_vars(&vars, &binders, carried.is_some());
        let Some(carried) = carried else {
            return inst::rename_ty(&scheme.ty, &fresh.renaming);
        };
        let reheld = carried.reheld;
        for h in carried.held.clone() {
            self.solver.u.held.push(Held {
                field: subst_vars(&h.field, &mapping),
                value: subst_vars(&h.value, &mapping),
                rest: subst_row(&h.rest, &mapping),
                ..h
            });
        }
        if reheld {
            self.reheld_ty(&scheme.ty, &fresh.renaming)
        } else {
            inst::rename_ty(&scheme.ty, &fresh.renaming)
        }
    }

    /// `ty` renamed by `renaming`, with each entry whose presence the renaming
    /// renames given a field of its own and a held equation to the renamed
    /// field: a use of the scheme is as open as the entry was (ADR 0033).
    pub(super) fn reheld_ty(&mut self, ty: &Ty, renaming: &Table<TypeVar>) -> Ty {
        let mut made = Vec::new();
        let reheld = inst::reheld_ty(ty, renaming, &mut self.solver.u.store, &mut made);
        let span = self.solver.u.cursor.unwrap_or(Span::new(0, 0));
        for eq in made {
            self.solver.u.note_origin(eq.own);
            self.solver.u.held.push(Held {
                label: eq.label,
                pres: eq.pres,
                field: Ty::Var(eq.own),
                value: eq.field,
                rest: eq.rest,
                span,
                copied: Copied::Instance,
            });
        }
        reheld
    }

    /// Keep with each scheme what a use of it must hold again: the
    /// equations whose presence the environment owns and that mention its
    /// quantified variables, and whether its type has entries to open. While
    /// the scheme is in scope the solver holds them on a copy of those
    /// variables; see [`Self::hold_again`].
    pub(super) fn carry(&mut self, schemes: &[(Symbol, Scheme)]) {
        let quantified: BTreeSet<TypeVar> = schemes
            .iter()
            .flat_map(|(_, scheme)| scheme.vars.iter().copied())
            .collect();
        if quantified.is_empty() {
            return;
        }
        let mentioning: Vec<(Held, BTreeSet<TypeVar>)> = self
            .solver
            .u
            .held
            .iter()
            .filter_map(|h| {
                let (held, mut vars) = self.solver.resolved(h);
                vars.retain(|v| quantified.contains(v));
                (!vars.is_empty()).then_some((held, vars))
            })
            .collect();
        for (symbol, scheme) in schemes {
            let own: BTreeSet<TypeVar> = scheme.vars.iter().copied().collect();
            let mut held = Vec::new();
            let mut siblings = BTreeSet::new();
            for (h, vars) in &mentioning {
                if vars.iter().any(|v| own.contains(v)) {
                    held.push(h.clone());
                    siblings.extend(vars.iter().filter(|v| !own.contains(v)));
                }
            }
            let reheld = has_open_entry(&scheme.ty, &own);
            if !held.is_empty() || reheld {
                let carried = Carried {
                    held,
                    reheld,
                    siblings: siblings.into_iter().collect(),
                };
                self.scope.carried.insert(*symbol, carried);
            }
        }
        self.solver.detach_held(&mentioning);
    }

    /// The bindings that carried `held` are out of scope, so no use can need their quantified
    /// variables general any more: a presence that ends present pins them to the record's field.
    pub(super) fn hold_again(&mut self, held: Vec<Held>) {
        // A program already refused would only hear the same clash from the copy's twin.
        if !held.is_empty() && self.solver.diag.errors.is_empty() {
            self.solver.u.held.extend(held);
            self.solver.sweep_held();
        }
    }

    /// A value that is neither a function nor a bare numeral keeps its
    /// literals' types shared (still open to `Float`) rather than generalized:
    /// `{a: 1}` is one record, not a fresh one at every use. `open_literals`
    /// lets a literal's variable quantify (ADR 0039).
    pub(super) fn generalize(&mut self, ty: &Ty, open_literals: bool) -> Scheme {
        required(
            self.generalize_group(std::slice::from_ref(ty), open_literals)
                .pop(),
            "one type, one scheme",
        )
    }

    /// [`Self::generalize`] for the members of a recursive group, every member against the one
    /// environment (the caller has taken them all out of it) and the one answer to what is held.
    pub(super) fn generalize_group(&mut self, tys: &[Ty], open_literals: bool) -> Vec<Scheme> {
        let mut finished = Vec::new();
        let mut slots = Vec::new();
        for ty in tys {
            // A value that is the receiver of the literal being inferred (a method
            // call's result bound to a temporary) stays that variable: opening it
            // would copy the whole record type into every use.
            if let Ty::Var(var) = self.solver.u.resolve(ty)
                && self.solver.u.store.self_defs.contains_key(&var)
            {
                slots.push(Err(Scheme::mono(Ty::Var(var))));
            } else {
                slots.push(Ok(finished.len()));
                finished.push(self.finish_for_scheme(ty));
            }
        }
        let mentions: Vec<Ty> = finished.iter().map(mentions).collect();
        let quantified =
            quantify::quantify_group(&mentions, &mut Unquantifiable::new(self, open_literals));
        slots
            .into_iter()
            .map(|slot| match slot {
                Ok(at) => Scheme {
                    vars: quantified[at].iter().copied().collect(),
                    ty: finished[at].clone(),
                },
                Err(mono) => mono,
            })
            .collect()
    }

    /// The variables inside the records receiver variables stand for. A method
    /// reaches them through `self`, which the environment holds as one
    /// variable, so generalizing must leave them alone too.
    pub(super) fn self_def_vars(&self) -> BTreeSet<TypeVar> {
        required(
            track::receiver_vars(&self.solver.u.store, &RESOLVE_DEPTHS),
            "a type is bound more than a million levels deep, or a presence is not a presence",
        )
    }

    /// Give each function binding in the `Let` chain from `expr` a monomorphic
    /// type up front, so bodies can use bindings not yet inferred (self and
    /// mutual recursion). A group is generalized once all of it is inferred.
    pub(super) fn seed_function_group(&mut self, expr: &Expr) {
        let mut cursor = Some(expr);
        while let Some(Expr {
            kind:
                ExprKind::Let {
                    symbol,
                    value,
                    rest,
                    ..
                },
            ..
        }) = cursor
        {
            if matches!(value.kind, ExprKind::Func { .. }) && !self.scope.env.contains_key(symbol) {
                let ty = self.solver.u.fresh();
                self.scope
                    .bind(&mut self.solver.u, *symbol, Scheme::mono(ty));
            }
            cursor = rest.as_deref();
        }
    }
}

/// A type with the free variables of `ty` and one mention of each, for [`quantify`]. That looks
/// for each recursive body in a list of those it has added, and walks it again under other
/// binders, so a type with many copies of its bodies costs their number squared.
fn mentions(ty: &Ty) -> Ty {
    let mut vars = BTreeSet::new();
    ty.free_vars(&mut vars);
    Ty::func(vars.into_iter().map(Ty::Var).collect(), Ty::Unit)
}

/// Whether `ty` has an entry whose presence variable is in `vars`.
pub(super) fn has_open_entry(ty: &Ty, vars: &BTreeSet<TypeVar>) -> bool {
    fn in_row(row: &Row, vars: &BTreeSet<TypeVar>) -> bool {
        match row {
            Row::Empty | Row::Var(_) => false,
            Row::Extend { field, rest, .. } => has_open_entry(field, vars) || in_row(rest, vars),
            Row::Maybe {
                pres, field, rest, ..
            } => vars.contains(pres) || has_open_entry(field, vars) || in_row(rest, vars),
        }
    }
    match ty {
        Ty::Func(args, ret) => {
            args.iter().any(|a| has_open_entry(a, vars)) || has_open_entry(ret, vars)
        }
        Ty::Record(row) | Ty::Variant(row) => in_row(row, vars),
        Ty::Rec(_, body) => has_open_entry(body, vars),
        _ => false,
    }
}

impl Solver {
    /// `h` with the substitution applied, and the variables it then mentions.
    fn resolved(&self, h: &Held) -> (Held, BTreeSet<TypeVar>) {
        let held = Held {
            field: self.u.resolve(&h.field),
            value: self.u.resolve(&h.value),
            rest: self.u.resolve_row(&h.rest),
            ..h.clone()
        };
        let mut vars = BTreeSet::new();
        held.field.free_vars(&mut vars);
        held.value.free_vars(&mut vars);
        held.rest.free_vars(&mut vars);
        (held, vars)
    }

    /// A fresh variable for each of `vars` and `binders`, with the kinds, lacked labels and
    /// origin of the one it stands for.
    fn copy_vars(
        &mut self,
        vars: &[TypeVar],
        binders: &[TypeVar],
        skip_bound: bool,
    ) -> (HashMap<TypeVar, TypeVar>, inst::Minted) {
        let fresh = inst::instantiate(&mut self.u.store, vars, binders, skip_bound);
        let mapping: HashMap<TypeVar, TypeVar> = fresh
            .quantified
            .iter()
            .copied()
            .zip(fresh.minted.fresh.iter().copied())
            .collect();
        for new in &fresh.minted.fresh {
            self.u.note_origin(*new);
        }
        for (old, new) in &mapping {
            match self.u.origins.get(old).copied() {
                Some(origin) => self.u.origins.insert(*new, origin),
                None => self.u.origins.remove(new),
            };
        }
        (mapping, fresh.minted)
    }

    /// Rename the quantified variables in the solver's own held equations. A body must still
    /// type at one instance for the presences the environment owns, but no later statement may
    /// bind a variable a scheme quantifies.
    fn detach_held(&mut self, mentioning: &[(Held, BTreeSet<TypeVar>)]) {
        if mentioning.is_empty() {
            return;
        }
        let vars: BTreeSet<TypeVar> = mentioning
            .iter()
            .flat_map(|(_, vars)| vars.iter().copied())
            .collect();
        let mut binders = Vec::new();
        for (h, _) in mentioning {
            h.field.rec_binders(&mut binders);
            h.value.rec_binders(&mut binders);
        }
        let vars: Vec<TypeVar> = vars.into_iter().collect();
        let (mapping, _) = self.copy_vars(&vars, &binders, false);
        let mut held = std::mem::take(&mut self.u.held);
        for h in &mut held {
            let (resolved, free) = self.resolved(h);
            if free.iter().any(|v| mapping.contains_key(v)) {
                *h = Held {
                    field: subst_vars(&resolved.field, &mapping),
                    value: subst_vars(&resolved.value, &mapping),
                    rest: subst_row(&resolved.rest, &mapping),
                    ..resolved
                };
            }
        }
        self.u.held = held;
    }
}
