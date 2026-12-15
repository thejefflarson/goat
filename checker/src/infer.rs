//! Hindley-Milner type inference over the [`hir`].
//!
//! The inferer walks the tree, generating and immediately solving equality
//! constraints through [`Inferer::unify`] (which maintains a substitution from
//! type and row variables to types and rows). Declarations are generalized so
//! let-bound names are polymorphic; function parameters stay monomorphic within
//! the body.
//!
//! Records use row types with scoped-label unification (Leijen): to unify a
//! record carrying field `l` against another record, [`Inferer::rewrite_row`]
//! surfaces `l` in the other row — extending an open row (one ending in a row
//! variable) with `l` when needed — then the field types and the remaining rows
//! unify. Field access unifies the record against an open row `{l: t | rest}`,
//! so it accepts any record that has at least field `l`.
//!
//! Variants are the dual, on the same rows: a label is a tag and its field type
//! is the payload. Constructing a tag yields an open row `[Circle: Number | ρ]`;
//! each `match` arm extends the scrutinee's row with its tag, and a `match`
//! without `else` then closes it.
//!
//! A cycle in a type is allowed only when it passes through a variant payload
//! (`Link(1, rest)` where `rest` is the same list type). Binding a variable to
//! a type that mentions it then records a [`Ty::Rec`] instead of failing the
//! occurs check; any other cycle (`f(f)`) stays an error. The substitution
//! itself stays acyclic, so `Unifier::resolve` terminates structurally;
//! unification of two recursive types terminates through the assumed-equal set
//! on `Unifier::unify_ty`.

use crate::captures::for_each_node;
use crate::error::{ErrorKind, GoatError, Label};
use crate::flow::{self, Edge, End, Scalar};
use crate::hir::{
    BinOp, Builtin, ContractBinding, Expr, ExprId, ExprKind, Interactive, MatchArm, PatternPayload,
    Span, Symbol,
};
use crate::kinds::{Kind, Kinds, Violation, ViolationMessage, is_list_tag};
use crate::lower::{DotCall, SELF_NAME, Take};
use crate::ty::{
    self, ABSENT, Group, METHOD, PLAIN, PRESENT, Row, Scheme, Ty, TypeVar, field_of, subst_row,
    subst_vars,
};
use crate::vocab::{Vocab, list};
use goat_unify::budget::MAX_UNFOLDED_DEPTH;
use goat_unify::cycles;
use goat_unify::envindex::Env;
use goat_unify::envtrack::{self, EnvTracker, Schemes};
use goat_unify::inst;
use goat_unify::kinds::Leaf;
use goat_unify::quantify::{self, Withheld};
use goat_unify::rec;
use goat_unify::table::Table;
use goat_unify::unifier::{
    Copied, Forced, ForcedAbsent, Held, IdMap, Raised, RowKind, Unifier, UnifyFailure, row_shape,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

/// The environment as the index sees it: a symbol counts for a variable when it is bound and
/// does not quantify the variable itself.
struct Environment<'a>(&'a HashMap<Symbol, Scheme>);

impl Env for Environment<'_> {
    fn counts_exec(&self, symbol: u32, var: u32) -> bool {
        self.0.get(&symbol).is_some_and(|s| !s.vars.contains(&var))
    }
}

impl Schemes for Environment<'_> {
    fn ty_of(&self, symbol: u32) -> Option<&Ty> {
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
struct Unquantifiable<'a> {
    inferer: &'a mut Inferer,
    open_literals: bool,
    selves: Option<BTreeSet<TypeVar>>,
    answers: HashMap<TypeVar, bool>,
}

impl<'a> Unquantifiable<'a> {
    fn new(inferer: &'a mut Inferer, open_literals: bool) -> Self {
        Unquantifiable {
            inferer,
            open_literals,
            selves: None,
            answers: HashMap::new(),
        }
    }

    fn decide(&mut self, v: TypeVar) -> bool {
        if !self.open_literals && self.inferer.is_literal(v) {
            return true;
        }
        if self.selves.is_none() {
            self.inferer.sync_env_vars();
            self.selves = Some(self.inferer.self_def_vars());
        }
        self.inferer.env_mentions(v)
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

/// How many bindings deep the environment index follows a variable, tried in turn.
const RESOLVE_DEPTHS: [u32; 3] = [2_048, 65_536, 1_048_576];

/// A tag only the prelude's `Value` group has.
const VALUE_TAG: &str = "ValWhole";

const FLOAT_FOR_INT: &str =
    "this is a `Float`, but an `Int` is needed here; use `round`, `floor` or `truncate`";

/// The result of checking a program: the program's own type, plus the resolved
/// type of every node (keyed by [`ExprId`]) for later phases.
pub struct Typed {
    pub root_ty: Ty,
    pub node_types: HashMap<ExprId, Ty>,
    /// The generalized scheme of every `let`-bound symbol. A `Var` use site's
    /// node type is the scheme instantiated at that use; nodes inside the
    /// binding's value still mention the scheme's quantified variables.
    /// `Symbol`s are unique per binding site, so they key this map alone.
    pub schemes: HashMap<Symbol, Scheme>,
    /// The type of every `match` pattern binder, in terms of the type variables
    /// of the function it sits in (like a parameter's type).
    pub binder_types: HashMap<Symbol, Ty>,
    /// The type variables, left free in a generalized function, that can only
    /// be `Int` or `Float`. Where nothing instantiates one, it reads as `Int`.
    pub number_vars: HashSet<TypeVar>,
    /// The constraints of every type variable that has any, and of every row variable, as the
    /// store held them when inference ended; a certificate states the sort of each variable
    /// it generalizes.
    pub var_kinds: HashMap<TypeVar, Kinds>,
    pub row_var_kinds: HashMap<TypeVar, Kinds>,
    /// The labels each row variable must never gain.
    pub row_lacks: HashMap<TypeVar, BTreeSet<String>>,
    /// Diagnostics that do not stop compilation.
    pub warnings: Vec<GoatError>,
    /// The named groups, which call their types by name in [`Typed::show`].
    pub groups: Vec<Arc<Group>>,
    /// How many entries were decided absent because the record would have to
    /// contain itself (`Forced::Cycle`).
    pub cycle_cuts: usize,
}

impl Typed {
    /// `ty` as a kid reads it: a group by its name, a type variable as a letter.
    pub fn show(&self, ty: &Ty) -> String {
        let _names = ty::MessageNames::enter();
        let _groups = ty::GroupNames::enter(&self.groups);
        let mut text = ty.to_string();
        ty::name_variables([&mut text]);
        text
    }
}

pub fn infer(root: &Expr) -> Result<Typed, Vec<GoatError>> {
    infer_program(root, None, &Vocab::empty(), DotCalls::default())
}

/// What a message about a dot call quotes: the lowering's side table and the
/// user source its receiver spans point into.
#[derive(Default)]
pub struct DotCalls {
    pub calls: HashMap<ExprId, DotCall>,
    pub takes: HashMap<ExprId, Take>,
    pub source: String,
    /// The `Field` of each dot call's callee, whose method flag the call settles.
    callees: HashSet<ExprId>,
    /// Tags matched by prelude code the program never reaches, so left
    /// uninferred; they still count as matched.
    pub pruned_matches: HashSet<String>,
    /// The named groups, which a message calls their types by.
    pub groups: Vec<Arc<Group>>,
}

impl DotCalls {
    pub fn new(
        calls: HashMap<ExprId, DotCall>,
        takes: HashMap<ExprId, Take>,
        source: String,
    ) -> Self {
        let callees = calls.values().map(|call| call.callee).collect();
        DotCalls {
            calls,
            takes,
            source,
            callees,
            pruned_matches: HashSet::new(),
            groups: Vec::new(),
        }
    }
}

/// Like [`infer`], for a program that may be interactive: its three contract
/// bindings are then unified into the shape ADR 0015 gives them, over the
/// events and shapes of `vocab`.
pub fn infer_program(
    root: &Expr,
    interactive: Option<&Interactive>,
    vocab: &Vocab,
    dots: DotCalls,
) -> Result<Typed, Vec<GoatError>> {
    match infer_partial(root, interactive, vocab, dots) {
        (typed, errors) if errors.is_empty() => Ok(typed),
        (_, errors) => Err(errors),
    }
}

/// [`infer_program`] for editor tooling: the types of whatever the checker
/// could settle, beside the errors it found. A program with errors has types
/// for the parts that are fine, and none of its warnings.
pub fn infer_partial(
    root: &Expr,
    interactive: Option<&Interactive>,
    vocab: &Vocab,
    dots: DotCalls,
) -> (Typed, Vec<GoatError>) {
    let names = ty::MessageNames::enter();
    let groups = dots.groups.clone();
    let _group_names = ty::GroupNames::enter(&groups);
    let (mut typed, mut errors) = infer_with_variable_markers(root, interactive, vocab, dots);
    drop(names);
    typed.groups = groups;
    for error in &mut errors {
        let labels = error.labels.iter_mut().map(|label| &mut label.message);
        ty::name_variables(std::iter::once(&mut error.message).chain(labels));
    }
    (typed, errors)
}

/// The first place two function types disagree, so a message can name the
/// kinds that clash rather than the whole function.
fn first_difference(a: &Ty, b: &Ty) -> (Ty, Ty) {
    if let (Ty::Func(a_args, a_ret), Ty::Func(b_args, b_ret)) = (a, b)
        && a_args.len() == b_args.len()
    {
        let pairs = a_args.iter().zip(b_args).chain([(&**a_ret, &**b_ret)]);
        if let Some((x, y)) = pairs.into_iter().find(|(x, y)| x != y) {
            return first_difference(x, y);
        }
    }
    (a.clone(), b.clone())
}

/// A type as a kid reads it in a sentence: `a Number`, or the written type.
fn kind_of(ty: &Ty) -> String {
    match ty {
        Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit => format!("a {ty}"),
        _ => format!("`{ty}`"),
    }
}

/// How `var` sits inside `ty`, outermost step first: `its argument`,
/// `its `g` field`. Empty when `var` is `ty` itself, the route is unclear, or
/// it runs deeper than unification lets a type nest.
fn cycle_route(var: TypeVar, ty: &Ty) -> Vec<String> {
    fn in_row(var: TypeVar, row: &Row, route: &mut Vec<String>, noun: &str, depth: usize) -> bool {
        match row {
            _ if depth > MAX_UNFOLDED_DEPTH => false,
            Row::Extend {
                label, field, rest, ..
            }
            | Row::Maybe {
                label, field, rest, ..
            } => {
                route.push(format!("its `{label}` {noun}"));
                if in_ty(var, field, route, depth + 1) {
                    return true;
                }
                route.pop();
                in_row(var, rest, route, noun, depth + 1)
            }
            Row::Empty | Row::Var(_) => false,
        }
    }
    fn in_ty(var: TypeVar, ty: &Ty, route: &mut Vec<String>, depth: usize) -> bool {
        match ty {
            _ if depth > MAX_UNFOLDED_DEPTH => false,
            Ty::Var(v) => *v == var,
            Ty::Func(args, ret) => {
                for arg in args {
                    route.push("its argument".to_string());
                    if in_ty(var, arg, route, depth + 1) {
                        return true;
                    }
                    route.pop();
                }
                route.push("its result".to_string());
                if in_ty(var, ret, route, depth + 1) {
                    return true;
                }
                route.pop();
                false
            }
            Ty::Record(row) => in_row(var, row, route, "field", depth + 1),
            Ty::Variant(row) => in_row(var, row, route, "tag", depth + 1),
            Ty::Rec(_, body) => in_ty(var, body, route, depth + 1),
            _ => false,
        }
    }
    let mut route = Vec::new();
    if in_ty(var, ty, &mut route, 0) {
        route
    } else {
        Vec::new()
    }
}

fn infer_with_variable_markers(
    root: &Expr,
    interactive: Option<&Interactive>,
    vocab: &Vocab,
    dots: DotCalls,
) -> (Typed, Vec<GoatError>) {
    let mut inf = Inferer {
        matched: dots.pruned_matches.clone(),
        dots,
        ..Inferer::default()
    };
    let ty = inf.infer(root);
    inf.decide_held();
    inf.solve_all_flows();
    inf.sweep_held();
    if let (true, Some(contract)) = (inf.errors.is_empty(), interactive) {
        inf.check_contract(contract, vocab);
    }
    inf.report_spent_ids(root.span);
    inf.default_numbers();
    inf.check_takes();
    inf.report_outgrown_types();
    let warnings = if inf.errors.is_empty() {
        inf.unused_tag_warnings()
    } else {
        Vec::new()
    };
    let root_ty = inf.finish_within_budget(&ty).unwrap_or(Ty::Unit);
    let node_types = inf
        .node_types
        .iter()
        .filter_map(|(id, t)| Some((*id, inf.finish_within_budget(t)?)))
        .collect();
    let schemes = inf
        .schemes
        .iter()
        .filter_map(|(symbol, s)| {
            let scheme = Scheme {
                vars: s.vars.clone(),
                ty: inf.finish_within_budget(&s.ty)?,
            };
            Some((*symbol, scheme))
        })
        .collect();
    let binder_types = inf
        .binders
        .iter()
        .filter_map(|(symbol, t)| Some((*symbol, inf.finish_within_budget(t)?)))
        .collect();
    let number_vars = inf
        .u
        .kinds
        .iter()
        .filter(|(_, kinds)| kinds.is_scalar())
        .map(|(var, _)| var)
        .collect();
    let var_kinds = inf.u.kinds.iter().map(|(v, k)| (v, *k)).collect();
    let row_var_kinds = inf.u.row_kinds.iter().map(|(v, k)| (v, *k)).collect();
    let row_lacks = inf
        .u
        .lacks
        .iter()
        .map(|(v, labels)| (v, labels.clone()))
        .collect();
    let cycle_cuts = inf
        .u
        .forced_absent
        .iter()
        .filter(|f| matches!(f.why, Forced::Cycle))
        .count();
    let typed = Typed {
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
    };
    (typed, inf.errors)
}

/// A function binding being inferred, and the pending members of its block
/// its body mentions so far.
struct MemberFrame {
    block: u32,
    member: Symbol,
    uses: Vec<Symbol>,
    seen: HashSet<Symbol>,
}

/// The pending function bindings of one block, grouped. Two members are in one
/// group when one mentions the other, directly or through a third. A group
/// counts the members it has seen mentioned but not yet inferred, and is ready
/// to generalize when that count is zero.
#[derive(Default)]
struct Deferred {
    node: HashMap<Symbol, usize>,
    parent: Vec<usize>,
    /// Per group root: the members mentioned but not yet inferred.
    uninferred: Vec<usize>,
    /// Per group root: all its members.
    members: Vec<Vec<Symbol>>,
}

impl Deferred {
    fn find(&mut self, mut at: usize) -> usize {
        while self.parent[at] != at {
            self.parent[at] = self.parent[self.parent[at]];
            at = self.parent[at];
        }
        at
    }

    fn add(&mut self, member: Symbol, uninferred: usize) -> usize {
        let at = self.parent.len();
        self.parent.push(at);
        self.uninferred.push(uninferred);
        self.members.push(vec![member]);
        self.node.insert(member, at);
        at
    }

    fn union(&mut self, a: usize, b: usize) {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return;
        }
        let (big, small) = if self.members[a].len() >= self.members[b].len() {
            (a, b)
        } else {
            (b, a)
        };
        self.parent[small] = big;
        self.uninferred[big] += self.uninferred[small];
        let moved = std::mem::take(&mut self.members[small]);
        self.members[big].extend(moved);
    }
}

/// A scalar `producer` that a `slot` must accept, `Int` widening to `Float`.
struct Flow {
    producer: Ty,
    slot: Ty,
    span: Span,
}

/// What a scheme brings to each use besides its type.
struct Carried {
    held: Vec<Held>,
    reheld: bool,
}

#[derive(Default)]
struct Inferer {
    u: Unifier,
    /// The final shape of each variable's type, once inference is over and
    /// the substitution no longer changes: a receiver mentioned at every
    /// method is finished once and shared.
    finished: RefCell<IdMap<TypeVar, Option<Ty>>>,
    env: HashMap<Symbol, Scheme>,
    /// Which `env` symbols mention which variables, as of the last sync, and the symbols to
    /// read again at the next one. Generalizing asks about a handful of variables, so it
    /// looks them up here instead of collecting the whole environment's variables, which costs
    /// the environment's size at every binding.
    tracker: EnvTracker,
    params: HashMap<Symbol, String>,
    /// Where each parameter (or field path off one) was first used, for the
    /// message when a later use disagrees.
    first_uses: HashMap<(Symbol, String), Span>,
    /// A parameter given a function literal right at its call, by the text of
    /// that literal and of the body the call's function runs.
    literal_args: HashMap<Symbol, (String, String)>,
    /// Computed `=` bindings that keep a monotype where a value would have
    /// been generalized, by their name.
    restricted: HashMap<Symbol, String>,
    /// The function bindings of the blocks being inferred that are seeded but
    /// not generalized yet, by the block they belong to.
    pending_members: HashMap<Symbol, u32>,
    /// The blocks seeded so far, to name the next one.
    blocks: u32,
    /// The function bindings whose bodies are being inferred, innermost last.
    member_frames: Vec<MemberFrame>,
    dots: DotCalls,
    /// The type `self` takes in the method the next `Func` is, set just before
    /// inferring it.
    method_self: Option<Ty>,
    /// The method flag of each `Field` a dot call or a `::` names.
    field_flags: HashMap<ExprId, Ty>,
    /// The argument spans of the call whose callee is the `r::f` inferred next.
    take_args: Option<(ExprId, Vec<Span>)>,
    /// The `r::f` takes that named a method and were reported.
    method_takes: HashSet<ExprId>,
    /// The parameter names of the plain functions written in record literals,
    /// by field label, for the hint a dot call on one gives.
    plain_fns: HashMap<String, Vec<String>>,
    /// The scalar joins recorded and not yet solved (ADR 0040).
    flows: Vec<Flow>,
    /// The flows of each recursive-group member inferred but not generalized,
    /// solved with the group.
    member_flows: HashMap<Symbol, Vec<Flow>>,
    node_types: HashMap<ExprId, Ty>,
    node_spans: HashMap<ExprId, Span>,
    schemes: HashMap<Symbol, Scheme>,
    binders: HashMap<Symbol, Ty>,
    constructed: Vec<(String, Span)>,
    matched: HashSet<String>,
    /// The equations and open entries each generalized binding hands to its
    /// uses.
    carried: HashMap<Symbol, Carried>,
    errors: Vec<GoatError>,
    /// The call whose arguments are being unified, the only place an error
    /// borrows an origin. An origin inside the call adds nothing.
    call: Option<Span>,
}

/// Record `span` as where the item in field `index` of a payload was written.
fn mark_element(payload: &mut Ty, index: usize, span: Span) {
    let Ty::Record(row) = payload else {
        return;
    };
    let mut row = row;
    while let Row::Extend {
        label, at, rest, ..
    } = row
    {
        if *label == index.to_string() {
            *at = ty::Origin(Some(span));
            return;
        }
        row = Arc::make_mut(rest);
    }
}

/// Put `element` in place of field `index` of a payload, giving back the type
/// that was there.
fn swap_element(payload: &mut Ty, index: usize, element: Ty) -> Option<Ty> {
    let Ty::Record(row) = payload else {
        return None;
    };
    let mut row = row;
    while let Row::Extend {
        label, field, rest, ..
    } = row
    {
        if *label == index.to_string() {
            return Some(std::mem::replace(Arc::make_mut(field), element));
        }
        row = Arc::make_mut(rest);
    }
    None
}

/// Whether `text` names a record the way a receiver does: `ball`, `a.b`.
fn is_path(text: &str) -> bool {
    text.split('.').all(|part| {
        part.chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_')
            && part.chars().all(|c| c.is_alphanumeric() || c == '_')
    })
}

/// Whether `expr` is a function whose first parameter is `self`.
fn is_method(expr: &Expr) -> bool {
    matches!(&expr.kind, ExprKind::Func { params, .. } if params.first().is_some_and(|p| p.name == SELF_NAME))
}

/// The order a record literal's fields are inferred in: source order, except
/// that the methods take each other's places so a method comes after the
/// siblings it calls through `self`. A caller that reaches a sibling's result
/// before the sibling is typed cannot tell it is the receiver (see
/// [`Inferer::settle_updater`]). A method that hands `self` on whole (to a
/// helper, say) may reach any sibling, so it goes after all of them when it
/// can. Methods that call each other in a cycle keep source order.
fn inference_order(fields: &[(String, Expr)]) -> Vec<usize> {
    let methods: Vec<usize> = (0..fields.len())
        .filter(|&i| is_method(&fields[i].1))
        .collect();
    let is_self = |e: &Expr| matches!(&e.kind, ExprKind::Var { name, .. } if name == SELF_NAME);
    let mut hands_on_self = vec![false; methods.len()];
    let calls: Vec<Vec<usize>> = methods
        .iter()
        .enumerate()
        .map(|(m, &i)| {
            let mut called = Vec::new();
            let (mut uses, mut named) = (0, 0);
            for_each_node(&fields[i].1, &mut |e| match &e.kind {
                ExprKind::Var { .. } if is_self(e) => uses += 1,
                ExprKind::Spread { base, .. } if is_self(base) => named += 1,
                ExprKind::App { callee, args }
                    if matches!(&callee.kind, ExprKind::Field { record, .. } if is_self(record))
                        && args.first().is_some_and(is_self) =>
                {
                    named += 1
                }
                ExprKind::Field { record, label } if is_self(record) => {
                    named += 1;
                    if let Some(&j) = methods.iter().find(|&&j| fields[j].0 == *label)
                        && j != i
                        && !called.contains(&j)
                    {
                        called.push(j);
                    }
                }
                _ => {}
            });
            hands_on_self[m] = uses > named;
            called
        })
        .collect();
    let mut done = vec![false; fields.len()];
    let mut ordered = Vec::with_capacity(methods.len());
    while ordered.len() < methods.len() {
        let pending = || (0..methods.len()).filter(|&m| !done[methods[m]]);
        let after_calls = |m: &usize| calls[*m].iter().all(|&j| done[j]);
        let after_all = |m: &usize| !hands_on_self[*m] || ordered.len() + 1 == methods.len();
        let next = pending()
            .find(|m| after_calls(m) && after_all(m))
            .or_else(|| pending().find(after_calls))
            .or_else(|| pending().next())
            .expect("a method is left");
        done[methods[next]] = true;
        ordered.push(methods[next]);
    }
    let mut ordered = ordered.into_iter();
    (0..fields.len())
        .map(|i| {
            if is_method(&fields[i].1) {
                ordered.next().expect("one per method")
            } else {
                i
            }
        })
        .collect()
}

/// A whole-number literal, `-3` included: a negative literal is one number
/// (ADR 0039).
fn is_bare_numeral(expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::Int(_))
}

fn let_parts(binding: &Expr) -> (Symbol, &str, &Expr) {
    match &binding.kind {
        ExprKind::Let {
            symbol,
            name,
            value,
            ..
        } => (*symbol, name, value),
        _ => unreachable!("a chain holds only `Let`s"),
    }
}

/// The order a block's bindings are inferred in: source order, except that a
/// value binding that uses a function whose recursive group has members further
/// down first pulls those members up, with the values they read, so the group
/// is generalized before the value types its use. A pull that would need the
/// value itself (a member reading the value that calls the group) is a real
/// cycle; it is left in source order, and the order check reports it.
fn group_first_order(chain: &[&Expr]) -> Vec<usize> {
    let parts: Vec<(Symbol, &Expr)> = chain
        .iter()
        .map(|binding| {
            let (symbol, _, value) = let_parts(binding);
            (symbol, value)
        })
        .collect();
    let in_order = || (0..parts.len()).collect();
    let is_member = |at: usize| matches!(parts[at].1.kind, ExprKind::Func { .. });
    let Some(last_member) = (0..parts.len()).rev().find(|&at| is_member(at)) else {
        return in_order();
    };
    if (0..last_member).all(is_member) {
        return in_order();
    }
    let index: HashMap<Symbol, usize> = parts
        .iter()
        .enumerate()
        .map(|(at, (symbol, _))| (*symbol, at))
        .collect();
    let uses: Vec<Vec<usize>> = parts
        .iter()
        .map(|(_, value)| {
            let mut found = BTreeSet::new();
            for_each_node(value, &mut |e| {
                if let ExprKind::Var { symbol, .. } = &e.kind
                    && let Some(&at) = index.get(symbol)
                {
                    found.insert(at);
                }
            });
            found.into_iter().collect()
        })
        .collect();
    let mut group: Vec<usize> = (0..parts.len()).collect();
    for at in (0..parts.len()).filter(|&at| is_member(at)) {
        for &used in uses[at].iter().filter(|&&used| is_member(used)) {
            let (a, b) = (group_root(&mut group, at), group_root(&mut group, used));
            group[a] = b;
        }
    }

    let mut order = Vec::with_capacity(parts.len());
    let mut done = vec![false; parts.len()];
    for at in 0..parts.len() {
        if !done[at] && !is_member(at) {
            let mut wanted = BTreeSet::new();
            for &used in uses[at].iter().filter(|&&used| is_member(used)) {
                let root = group_root(&mut group, used);
                wanted
                    .extend((0..parts.len()).filter(|&m| {
                        is_member(m) && !done[m] && group_root(&mut group, m) == root
                    }));
            }
            let mut pulled = Vec::new();
            let mut visited = done.clone();
            if wanted
                .iter()
                .all(|&member| pull(member, at, &uses, &is_member, &mut visited, &mut pulled))
            {
                for at in pulled {
                    done[at] = true;
                    order.push(at);
                }
            }
        }
        if !done[at] {
            done[at] = true;
            order.push(at);
        }
    }
    order
}

fn group_root(group: &mut [usize], mut at: usize) -> usize {
    while group[at] != at {
        group[at] = group[group[at]];
        at = group[at];
    }
    at
}

/// Add `at`, after the values it reads that are still unfinished, to `pulled`.
/// `false` when one of those is `blocked` (the value that started the pull) or
/// a value that itself waits on an unfinished function.
fn pull(
    at: usize,
    blocked: usize,
    uses: &[Vec<usize>],
    is_member: &impl Fn(usize) -> bool,
    visited: &mut [bool],
    pulled: &mut Vec<usize>,
) -> bool {
    if visited[at] {
        return true;
    }
    visited[at] = true;
    for &used in &uses[at] {
        if used == at || (is_member(at) && is_member(used)) {
            continue;
        }
        if used == blocked || (is_member(used) && !visited[used]) {
            return false;
        }
        if !pull(used, blocked, uses, is_member, visited, pulled) {
            return false;
        }
    }
    pulled.push(at);
    true
}

/// Whether evaluating `expr` can do no work, so its binding may be generalized:
/// a function, a literal, a name, or a record or variant of such values.
/// Anything else is computed and keeps one type.
fn is_syntactic_value(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Var { .. }
        | ExprKind::Builtin(_)
        | ExprKind::Foreign { .. }
        | ExprKind::Func { .. } => true,
        ExprKind::Record { fields } => fields.iter().all(|(_, field)| is_syntactic_value(field)),
        ExprKind::Spread { base, fields } => {
            is_syntactic_value(base) && fields.iter().all(|(_, field)| is_syntactic_value(field))
        }
        ExprKind::Tag { payload, .. } => payload.as_deref().is_none_or(is_syntactic_value),
        _ => false,
    }
}

impl Inferer {
    fn report_spent_ids(&mut self, span: Span) {
        if self.u.store.report_spent() {
            self.errors.push(GoatError::too_complex(
                span,
                "program too complex: it needs more type variables than the checker can number",
            ));
        }
    }

    /// [`Self::resolve`] with a recursive type unfolded until its head is a
    /// constructor, for code that inspects the head (`match`, calls).
    fn resolve_head(&self, ty: &Ty) -> Ty {
        let head = self.u.resolve(ty).unfold_head();
        match self.u.self_def(&head) {
            Some(def) => self.u.resolve(def),
            None => self.undecided_as_int(head),
        }
    }

    /// A literal whose type is still open reads as `Int` to code that only
    /// inspects what kind of type it has.
    fn undecided_as_int(&self, ty: Ty) -> Ty {
        match ty {
            Ty::Var(v) if self.is_literal(v) => Ty::Int,
            ty => ty,
        }
    }

    fn is_literal(&self, var: TypeVar) -> bool {
        self.u.store.is_literal(&var)
    }

    /// For a parameter or a field chain off one, the parameter and the written
    /// path (`m`, `m.id`).
    fn param_path(&self, expr: &Expr) -> Option<(Symbol, String, String)> {
        match &expr.kind {
            ExprKind::Var { symbol, name } => self
                .params
                .contains_key(symbol)
                .then(|| (*symbol, name.clone(), name.clone())),
            ExprKind::Field { record, label } => {
                let (symbol, root, path) = self.param_path(record)?;
                Some((symbol, root, format!("{path}.{label}")))
            }
            _ => None,
        }
    }

    /// Unify the type of `used`, which the surrounding expression needs to be
    /// `expected`. When `used` is a parameter (or a field of one) that an
    /// earlier use already fixed, a failure is the monomorphic-parameter
    /// limitation, so say that instead of a bare mismatch.
    fn unify_use(&mut self, used: &Expr, actual: &Ty, expected: &Ty, span: Span) {
        let reused = match self.u.resolve(actual) {
            Ty::Var(v) => self.u.is_scalar(v),
            _ => true,
        };
        let param = self.param_path(used);
        let first = param
            .as_ref()
            .and_then(|(symbol, _, path)| self.first_uses.get(&(*symbol, path.clone())))
            .copied();
        self.note_first_use(used, span);
        let before = self.errors.len();
        self.unify(actual, expected, span);
        if reused
            && self.errors.len() > before
            && let Some((symbol, root, path)) = param
        {
            self.errors.truncate(before);
            let error =
                self.two_ways_error(symbol, (&root, &path), first, actual, (span, expected));
            self.errors.push(error);
        }
    }

    /// Remember where a parameter, or a field path off one, is first used.
    fn note_first_use(&mut self, used: &Expr, span: Span) {
        if let Some((symbol, _, path)) = self.param_path(used) {
            self.first_uses.entry((symbol, path)).or_insert(span);
        }
    }

    /// The error for a parameter used at two types: the two kinds found, a
    /// note on each use, and how to name the value so each use gets its own.
    /// `found` is the type the earlier use fixed, `second` what this use needs.
    fn two_ways_error(
        &self,
        symbol: Symbol,
        (root, path): (&str, &str),
        first: Option<Span>,
        found: &Ty,
        (span, needed): (Span, &Ty),
    ) -> GoatError {
        let (here, there) = first_difference(&self.u.shown(found), &self.u.shown(needed));
        let is_function = matches!(self.u.resolve(found), Ty::Func(..));
        let (here, there) = (kind_of(&here), kind_of(&there));
        let (thing, one_kind) = if is_function {
            ("a function", "take")
        } else {
            ("a value", "be")
        };
        let mut message = format!(
            "`{path}` gets {here} here and {there} there, but {thing} you pass in can only {one_kind} one kind of thing."
        );
        match self.literal_args.get(&symbol).filter(|_| path == root) {
            Some((literal, body)) => message.push_str(&format!(
                "\nGive the function a name first, then use it both ways:\n```\n{root} = {literal}\n{body}\n```"
            )),
            None if is_function => message.push_str(
                "\nPass a separate function for each kind, or give the function a name with `=` where you use it.",
            ),
            None => message.push_str(
                "\nPass a separate value for each kind, or give it a name with `=` where you use it.",
            ),
        }
        let mut error = GoatError::new(span, message);
        if let Some(first) = first {
            error = error.with_label(first, format!("`{path}` gets {here} here"));
        }
        error.with_label(span, format!("`{path}` gets {there} here"))
    }

    /// Remember the function literals passed straight to a function literal
    /// that is called on the spot, so a message can quote them.
    fn note_literal_args(&mut self, callee: &Expr, args: &[Expr]) {
        let ExprKind::Func { params, body } = &callee.kind else {
            return;
        };
        for (param, arg) in params.iter().zip(args) {
            if matches!(arg.kind, ExprKind::Func { .. }) {
                let body = self.quoted(body.span);
                let literal = self.quoted(arg.span);
                self.literal_args.insert(param.symbol, (literal, body));
            }
        }
    }

    /// The source text at `span`, kept to a short single line: a longer
    /// function literal reads `program(x) do … done`, anything else `…`.
    fn quoted(&self, span: Span) -> String {
        const SHORT: usize = 40;
        let text = self
            .dots
            .source
            .get(span.start..span.end)
            .unwrap_or("")
            .trim();
        if text.len() <= SHORT && !text.contains('\n') {
            return text.to_string();
        }
        match text.find(" do") {
            Some(at) if text.ends_with("done") => format!("{} do … done", &text[..at]),
            _ => "…".to_string(),
        }
    }

    fn unify(&mut self, a: &Ty, b: &Ty, span: Span) {
        self.u.unify(a, b, span);
        self.settle_unified();
    }

    /// Write the failures the unifier raised. The variables it bound reach the environment index
    /// through the substitution's own list of writes.
    fn settle_unified(&mut self) {
        self.u.bound.clear();
        self.flush_unify_errors();
    }

    fn unify_method(&mut self, label: &str, a: &Ty, b: &Ty, span: Span) {
        self.u.unify_method(label, a, b, span);
        self.settle_unified();
    }

    /// Turn the failures raised so far into diagnostics, in the order raised.
    fn flush_unify_errors(&mut self) {
        for raised in self.u.take_raised() {
            self.u.view(raised.mark);
            let mut error = self.render(&raised);
            self.u.view_now();
            if let Some((at, element)) = raised.element
                && error.span == at
            {
                error.span = element;
                error.labels.push(Label {
                    span: at,
                    message: "…and the list meets here".to_string(),
                });
            }
            self.errors.push(error);
        }
    }

    fn render(&self, raised: &Raised) -> GoatError {
        let span = raised.span;
        let shown = |ty: &Ty| self.u.shown_where(ty, |var| self.u.is_scalar(var));
        match &raised.failure {
            UnifyFailure::TooComplex => GoatError::too_complex(
                span,
                "program too complex: these types grow too large to unify",
            ),
            UnifyFailure::Cycle { var, ty } => {
                let route = cycle_route(*var, &self.u.resolve(ty)).join(", then ");
                let through = if route.is_empty() {
                    String::new()
                } else {
                    format!(" (through {route})")
                };
                GoatError::new(
                    span,
                    format!("this value would have to contain itself{through}, which can't be built"),
                )
            }
            UnifyFailure::RowCycle(kind) => GoatError::new(
                span,
                format!(
                    "this {} would have to contain itself, which can't be built",
                    kind.noun()
                ),
            ),
            UnifyFailure::NotNumber {
                ty,
                found_is_number,
            } => {
                let shown = shown(ty).to_string();
                let (found, expected) = if *found_is_number {
                    ("Number".to_string(), shown)
                } else {
                    (shown, "Number".to_string())
                };
                let message = format!("type mismatch: expected `{expected}`, found `{found}`");
                self.error_with_origin(span, message, [ty])
            }
            UnifyFailure::Violation { violation, whole } => {
                GoatError::new(span, violation.message(&shown(whole), None))
            }
            UnifyFailure::Arity { a, b } => {
                let (Ty::Func(a_args, _), Ty::Func(b_args, _)) = (a, b) else {
                    unreachable!("an arity clash is between two functions")
                };
                let message = format!(
                    "function expects {} argument(s) but got {}",
                    a_args.len(),
                    b_args.len()
                );
                self.error_with_origin(span, message, [a, b])
            }
            UnifyFailure::Mismatch { a, b } => {
                // Both numeric types read `Number`, so a clash between `Int`
                // and `Float` has to name them.
                let (a, b) = (shown(a), shown(b));
                let (found, expected) = match (a.to_string(), b.to_string()) {
                    (found, expected) if found == expected => {
                        (a.exact().to_string(), b.exact().to_string())
                    }
                    shown => shown,
                };
                let message = format!("type mismatch: expected `{expected}`, found `{found}`");
                self.error_with_origin(span, message, [&a, &b])
            }
            UnifyFailure::HiddenLabel { label, forced } => {
                self.hidden_label_error(span, label, *forced)
            }
            UnifyFailure::Unexpected { kind, label, rows } => {
                let message = match kind {
                    RowKind::Record => format!("record has an unexpected field `{label}`"),
                    RowKind::Variant => format!(
                        "the tag `{label}` is not allowed here; the other side never has it"
                    ),
                };
                self.error_with_row_origin(span, message, rows)
            }
            UnifyFailure::Missing { kind, label, rows } => {
                let message = match kind {
                    RowKind::Record => format!("record is missing field `{label}`"),
                    RowKind::Variant => format!(
                        "the tag `{label}` is expected here, but this value is never `{label}`"
                    ),
                };
                self.error_with_row_origin(span, message, rows)
            }
            UnifyFailure::Presence => {
                GoatError::new(span, "a field is here on one side and missing on the other")
            }
            UnifyFailure::MethodFlag { label } => GoatError::new(
                span,
                format!(
                    "`{label}` is a method in one record and a plain function in the other, so they don't have the same shape. \
                     Start both with `self`, or neither."
                ),
            )
            .of_kind(ErrorKind::MethodFlag),
        }
    }

    /// An error for a clash between two shapes. In a call, it also points at
    /// where the helper's side of the clash was required, unless that is
    /// inside the call itself or in the prelude.
    fn error_with_origin<const N: usize>(
        &self,
        span: Span,
        message: String,
        shapes: [&Ty; N],
    ) -> GoatError {
        let origin = shapes
            .into_iter()
            .find_map(|ty| self.origin_of(ty).filter(|o| !self.inside_call(*o)));
        self.error_at_origin(span, message, origin)
    }

    fn error_at_origin(&self, span: Span, message: String, origin: Option<Span>) -> GoatError {
        let error = GoatError::new(span, message);
        match origin {
            Some(origin) if self.call.is_some() => {
                error.with_label(origin, "this is the use the call has to satisfy")
            }
            _ => error,
        }
    }

    fn inside_call(&self, span: Span) -> bool {
        self.call
            .is_some_and(|call| call.start <= span.start && span.end <= call.end)
    }

    /// Where the open end of `ty` was created: a record or variant's row
    /// variable, or a function's result variable.
    fn origin_of(&self, ty: &Ty) -> Option<Span> {
        let var = match ty {
            Ty::Record(row) | Ty::Variant(row) => row_shape(row).1?,
            Ty::Func(_, ret) => match self.u.resolve(ret) {
                Ty::Var(v) => v,
                _ => return None,
            },
            _ => return None,
        };
        self.u.origins.get(&var).copied()
    }

    fn error_with_row_origin(&self, span: Span, message: String, rows: &[Row; 2]) -> GoatError {
        let origin = rows.iter().find_map(|row| {
            let origin = self.u.origins.get(&row_shape(row).1?).copied()?;
            Some(origin).filter(|o| !self.inside_call(*o))
        });
        self.error_at_origin(span, message, origin)
    }

    #[cold]
    fn report_hidden_label(&mut self, span: Span, label: &str) {
        let forced = self.u.forced_absent.iter().position(|f| f.label == label);
        let error = self.hidden_label_error(span, label, forced);
        self.errors.push(error);
    }

    fn forced_message(&self, why: &Forced, label: &str) -> String {
        match why {
            Forced::Clash { a, b } => format!(
                "`{label}` is a `{a}` in one record and a `{b}` in the other, so neither can have it"
            ),
            Forced::Cycle => {
                "this record would have to contain itself, which can't be built".to_string()
            }
            Forced::Violation {
                violation,
                whole,
                op,
            } => violation.message(whole, *op),
        }
    }

    fn hidden_label_error(&self, span: Span, label: &str, forced: Option<usize>) -> GoatError {
        match forced.map(|at| &self.u.forced_absent[at]) {
            Some(forced) => GoatError::new(forced.span, self.forced_message(&forced.why, label))
                .with_label(span, format!("`{label}` is needed here")),
            None => GoatError::new(
                span,
                format!(
                    "`{label}` was taken out of this record with `...`, so a record that has `{label}` can't be put back in its place"
                ),
            ),
        }
    }

    #[cold]
    fn report_violation(
        &mut self,
        span: Span,
        violation: &Violation,
        whole: &Ty,
        op: Option<&str>,
    ) {
        let whole = self.u.shown(whole);
        self.errors
            .push(GoatError::new(span, violation.message(&whole, op)));
    }

    /// Require `ty` to satisfy `kind` for the operator `op` at `span`. Returns
    /// whether it does.
    fn require(&mut self, ty: &Ty, kind: Kind, op: BinOp, span: Span) -> bool {
        self.u.sort_site = Some((span, Some(op.symbol())));
        let verdict = self.u.constrain(ty, Kinds::of(kind));
        self.u.sort_site = None;
        match verdict {
            Ok(()) => true,
            Err(violation) => {
                self.report_violation(span, &violation, ty, Some(op.symbol()));
                false
            }
        }
    }

    fn instantiate(&mut self, scheme: &Scheme, symbol: Option<Symbol>) -> Ty {
        let mut binders = Vec::new();
        scheme.ty.rec_binders(&mut binders);
        let carried = symbol.is_some_and(|symbol| self.carried.contains_key(&symbol));
        let fresh = inst::instantiate(&mut self.u.store, &scheme.vars, &binders, carried);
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
        let Some(carried) = symbol.and_then(|symbol| self.carried.get(&symbol)) else {
            return inst::rename_ty(&scheme.ty, &fresh.minted.renaming);
        };
        let reheld = carried.reheld;
        for h in carried.held.clone() {
            self.u.held.push(Held {
                field: subst_vars(&h.field, &mapping),
                value: subst_vars(&h.value, &mapping),
                rest: subst_row(&h.rest, &mapping),
                ..h
            });
        }
        if reheld {
            self.reheld_ty(&scheme.ty, &fresh.minted.renaming)
        } else {
            inst::rename_ty(&scheme.ty, &fresh.minted.renaming)
        }
    }

    /// `ty` renamed by `renaming`, with each entry whose presence the renaming
    /// renames given a field of its own and a held equation to the renamed
    /// field: a use of the scheme is as open as the entry was (ADR 0033).
    fn reheld_ty(&mut self, ty: &Ty, renaming: &Table<TypeVar>) -> Ty {
        let mut made = Vec::new();
        let reheld = inst::reheld_ty(ty, renaming, &mut self.u.store, &mut made);
        let span = self.u.cursor.unwrap_or(Span::new(0, 0));
        for eq in made {
            self.u.note_origin(eq.own);
            self.hold(
                &eq.label,
                eq.pres,
                &Ty::Var(eq.own),
                &eq.field,
                &eq.rest,
                span,
                &Copied::Instance,
            );
        }
        reheld
    }

    /// Keep with `symbol`'s scheme what a use of it must hold again: the
    /// equations whose presence the environment owns and that mention its
    /// quantified variables, and whether its type has entries to open.
    fn carry(&mut self, symbol: Symbol, scheme: &Scheme) {
        if scheme.vars.is_empty() {
            return;
        }
        let quantified: BTreeSet<TypeVar> = scheme.vars.iter().copied().collect();
        let mentions = |inf: &Inferer, ty: &Ty| {
            let mut vars = BTreeSet::new();
            inf.u.resolve(ty).free_vars(&mut vars);
            vars.iter().any(|v| quantified.contains(v))
        };
        let held: Vec<Held> = self
            .u
            .held
            .iter()
            .filter(|h| mentions(self, &h.field) || mentions(self, &h.value))
            .map(|h| Held {
                field: self.u.resolve(&h.field),
                value: self.u.resolve(&h.value),
                rest: self.u.resolve_row(&h.rest),
                ..h.clone()
            })
            .collect();
        let reheld = has_open_entry(&scheme.ty, &quantified);
        if !held.is_empty() || reheld {
            self.carried.insert(symbol, Carried { held, reheld });
        }
    }

    /// A value that is neither a function nor a bare numeral keeps its
    /// literals' types shared (still open to `Float`) rather than generalized:
    /// `{a: 1}` is one record, not a fresh one at every use. `open_literals`
    /// lets a literal's variable quantify (ADR 0039).
    fn generalize(&mut self, ty: &Ty, open_literals: bool) -> Scheme {
        self.generalize_group(std::slice::from_ref(ty), open_literals)
            .pop()
            .expect("one type, one scheme")
    }

    /// [`Self::generalize`] for the members of a recursive group, every member against the one
    /// environment (the caller has taken them all out of it) and the one answer to what is held.
    fn generalize_group(&mut self, tys: &[Ty], open_literals: bool) -> Vec<Scheme> {
        let mut finished = Vec::new();
        let mut slots = Vec::new();
        for ty in tys {
            // A value that is the receiver of the literal being inferred (a method
            // call's result bound to a temporary) stays that variable: opening it
            // would copy the whole record type into every use.
            if let Ty::Var(var) = self.u.resolve(ty)
                && self.u.self_defs.contains_key(&var)
            {
                slots.push(Err(Scheme::mono(Ty::Var(var))));
            } else {
                slots.push(Ok(finished.len()));
                finished.push(self.u.finish(ty));
            }
        }
        let quantified =
            quantify::quantify_group(&finished, &mut Unquantifiable::new(self, open_literals));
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
    fn self_def_vars(&self) -> BTreeSet<TypeVar> {
        envtrack::receiver_vars(&self.u.store, &RESOLVE_DEPTHS).expect(
            "a type is bound more than a million levels deep, or a presence is not a presence",
        )
    }

    fn bind_env(&mut self, symbol: Symbol, scheme: Scheme) {
        self.unbind_env(&symbol);
        self.tracker.open.push(symbol);
        self.u.quantify(&scheme.vars);
        self.env.insert(symbol, scheme);
    }

    fn unbind_env(&mut self, symbol: &Symbol) -> Option<Scheme> {
        let scheme = self.env.remove(symbol)?;
        self.u.unquantify(&scheme.vars);
        self.tracker.index.unindex(*symbol);
        Some(scheme)
    }

    /// Bind `var`.
    fn bind_var(&mut self, var: TypeVar, ty: Rc<Ty>) {
        self.u.bind_var(var, (*ty).clone());
    }

    /// Whether an open environment symbol, other than as a quantified
    /// variable of its own, mentions `var`. Exact after [`Self::sync_env_vars`].
    fn env_mentions(&self, var: TypeVar) -> bool {
        self.tracker
            .mentioned(&self.u.store, &Environment(&self.env), var)
    }

    /// Bring the index up to date: read again the symbols that became open and those mentioning
    /// a variable bound since the last sync. A symbol's free variables change only when one of
    /// them is bound, so the work follows the bindings made, not the size of the environment.
    /// Panics on a type bound more than a million levels deep, or on a presence variable bound
    /// to anything but a presence, as resolving did.
    fn sync_env_vars(&mut self) {
        let done = self
            .tracker
            .sync(&mut self.u.store, &Environment(&self.env), &RESOLVE_DEPTHS);
        assert!(
            done,
            "a type is bound more than a million levels deep, or a presence is not a presence"
        );
    }

    /// Give each function binding in the `Let` chain from `expr` a monomorphic
    /// type up front, so bodies can use bindings not yet inferred (self and
    /// mutual recursion). A member is generalized once every member it shares
    /// type variables with has been inferred: see [`Self::settle`].
    fn seed_function_group(&mut self, expr: &Expr) {
        let block = self.blocks;
        self.blocks += 1;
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
            if matches!(value.kind, ExprKind::Func { .. }) && !self.env.contains_key(symbol) {
                let ty = self.u.fresh();
                self.bind_env(*symbol, Scheme::mono(ty));
                self.pending_members.insert(*symbol, block);
            }
            cursor = rest.as_deref();
        }
    }

    /// `init : M`, `update : (M, E) -> M`, `draw : (M) -> List(S)`, with `M` a
    /// record and `E` and `S` variants. The three types are the uses the
    /// root's tail makes, so unifying them here fixes what mono specializes.
    fn check_contract(&mut self, contract: &Interactive, vocab: &Vocab) {
        for decoder in &contract.decoders {
            if let Some(expected) = vocab.decoder_ty(&decoder.function) {
                let actual = self.contract_ty(&decoder.binding);
                let what = format!(
                    "the host's `{}` decodes its events, so it must have the type",
                    decoder.function
                );
                self.unify_vocab(&decoder.binding, &actual, &expected, &what);
            }
        }
        let model = self.contract_ty(&contract.init);
        if !matches!(self.resolve_head(&model), Ty::Record(_)) {
            self.contract_error(
                &contract.init,
                format!(
                    "init must be a record, like {{x: 0, y: 0}}, not `{}`",
                    self.u.shown(&model)
                ),
            );
            return;
        }

        let update = self.contract_ty(&contract.update);
        match self.resolve_head(&update) {
            Ty::Func(args, ret) if args.len() == 2 => {
                self.unify_contract(&contract.update, &args[0], &model, "update's model");
                self.unify_contract(&contract.update, &ret, &model, "update's result");
                self.check_events(&contract.update, &args[1], vocab);
            }
            other => self.contract_error(
                &contract.update,
                format!(
                    "update must be a function of a model and an event, like program(model, event); this is `{}`",
                    self.u.shown(&other)
                ),
            ),
        }

        let draw = self.contract_ty(&contract.draw);
        match self.resolve_head(&draw) {
            Ty::Func(args, ret) if args.len() == 1 => {
                self.unify_contract(&contract.draw, &args[0], &model, "draw's model");
                if self.is_list_of_variants(&ret) {
                    self.check_shapes(&contract.draw, &ret, vocab);
                } else {
                    self.contract_error(
                        &contract.draw,
                        format!(
                            "draw must return a list of shapes, like [Line({{x1: 0, y1: 0, x2: 5, y2: 5, color: \"black\"}})], not `{}`",
                            self.u.shown(&ret)
                        ),
                    );
                }
            }
            other => self.contract_error(
                &contract.draw,
                format!(
                    "draw must be a function of the model, like program(model); this is `{}`",
                    self.u.shown(&other)
                ),
            ),
        }

        if let Some(handle) = foreign_inside(&self.u.finish(&model)) {
            self.contract_error(
                &contract.init,
                format!(
                    "the model can't hold `{handle}`: it belongs to the host, and a program that reloads can't keep it. \
                     Ask the host for it again when you need it."
                ),
            );
        }

        if let Some(function) = self.u.finish(&model).find_plain_func() {
            let function = self.u.shown(function);
            self.contract_error(
                &contract.init,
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
    fn check_events(&mut self, binding: &ContractBinding, event: &Ty, vocab: &Vocab) {
        let Ty::Variant(row) = self.resolve_head(event) else {
            self.contract_error(
                binding,
                format!(
                    "update's second argument must be an event, a tag like Tick(dt) or KeyDown(key), not `{}`",
                    self.u.shown(event)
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
            self.u.store.bind_row(var, Rc::new(Row::Empty));
        }
    }

    /// `draw`'s shapes come from the host's vocabulary, each with the payload
    /// the host reads.
    fn check_shapes(&mut self, binding: &ContractBinding, shapes: &Ty, vocab: &Vocab) {
        // A list literal types each element on its own; unifying with one list
        // type makes every element the same `Shape`.
        let (item, binder) = (self.u.fresh(), self.u.fresh_id());
        self.unify(shapes, &list(binder, item.clone()), binding.span);
        let Ty::Variant(row) = self.resolve_head(&item) else {
            return;
        };
        let (tags, tail) = row_shape(&row);
        let known: Vec<&str> = vocab.shapes.iter().map(|s| s.name.as_str()).collect();
        if self.reject_unknown(binding, &tags, &known, "the host can't draw", "shape") {
            return;
        }
        for tag in &tags {
            let binder = self.u.fresh_id();
            if let (Some(payload), Some(expected)) =
                (field_of(&row, tag), vocab.shape_payload(tag, binder))
            {
                let what = format!("the host's `{tag}` shape needs");
                self.unify_vocab(binding, payload, &expected, &what);
            }
        }
        if let Some(var) = tail {
            self.u.store.bind_row(var, Rc::new(Row::Empty));
        }
    }

    /// Report the tags outside `known`; true if there were any.
    fn reject_unknown(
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

    fn unify_vocab(&mut self, binding: &ContractBinding, actual: &Ty, expected: &Ty, what: &str) {
        let before = self.errors.len();
        self.unify(actual, expected, binding.span);
        let expected = self.u.shown(expected);
        for error in &mut self.errors[before..] {
            error.message = format!("{what} `{expected}`: {}", error.message);
        }
    }

    fn contract_ty(&self, binding: &ContractBinding) -> Ty {
        self.node_types[&binding.use_id].clone()
    }

    fn contract_error(&mut self, binding: &ContractBinding, message: String) {
        self.errors.push(GoatError::new(binding.span, message));
    }

    fn unify_contract(&mut self, binding: &ContractBinding, actual: &Ty, model: &Ty, what: &str) {
        let before = self.errors.len();
        self.unify(actual, model, binding.span);
        for error in &mut self.errors[before..] {
            error.message = format!(
                "{what} must have the type of init's value: {}",
                error.message
            );
        }
    }

    /// Whether `ty` is a list whose items are variants, or not yet known.
    fn is_list_of_variants(&self, ty: &Ty) -> bool {
        let Ty::Variant(row) = self.resolve_head(ty).unfold_head() else {
            return false;
        };
        let (labels, _) = row_shape(&row);
        if !labels.iter().all(|l| is_list_tag(l)) {
            return false;
        }
        let Some(link) = field_of(&row, "Link") else {
            return true;
        };
        let Ty::Record(link) = self.resolve_head(link) else {
            return false;
        };
        field_of(&link, "0")
            .is_some_and(|item| matches!(self.resolve_head(item), Ty::Variant(_) | Ty::Var(_)))
    }

    fn infer(&mut self, expr: &Expr) -> Ty {
        self.u.cursor = Some(expr.span);
        let mut ty = self.infer_kind(expr);
        self.report_spent_ids(expr.span);
        if !self.u.within_term_budget(&ty) {
            self.errors.push(GoatError::too_complex(
                expr.span,
                "program too complex: the type of this expression is larger than the checker handles",
            ));
            ty = self.u.fresh();
        }
        self.node_types.insert(expr.id, ty.clone());
        self.node_spans.insert(expr.id, expr.span);
        ty
    }

    /// Report the first expression whose type, with every variable
    /// substituted, has outgrown [`MAX_UNFOLDED_TERMS`], unless an error
    /// already stops the program. Each type was within
    /// [`MAX_TYPE_TERMS`] when inferred, but later bindings of the variables
    /// inside it can multiply it, and [`Self::finish`] walks the whole thing.
    fn report_outgrown_types(&mut self) {
        if !self.errors.is_empty() {
            return;
        }
        let outgrown = self
            .node_types
            .iter()
            .filter(|(_, ty)| !self.u.within_unfold_budget(ty))
            .filter_map(|(id, _)| self.node_spans.get(id).copied())
            .min_by_key(|span| (span.start, span.end));
        if let Some(span) = outgrown {
            self.errors.push(GoatError::too_complex(
                span,
                "program too complex: the type of this expression is larger than the checker handles",
            ));
        }
    }

    /// [`Self::finish`], or `None` for a type over [`MAX_UNFOLDED_TERMS`],
    /// which [`Self::report_outgrown_types`] has reported.
    fn finish_within_budget(&self, ty: &Ty) -> Option<Ty> {
        let finish = || self.u.within_finished_budget(ty).then(|| self.u.finish(ty));
        let Ty::Var(var) = ty else {
            return finish();
        };
        if let Some(done) = self.finished.borrow().get(var) {
            return done.clone();
        }
        let done = finish();
        self.finished.borrow_mut().insert(*var, done.clone());
        done
    }

    /// The chain of `Let`s from `first`, walked in a loop so a long block costs
    /// no stack. Every `Let` in it has the type of the chain's last expression.
    fn infer_spine(&mut self, first: &Expr) -> Ty {
        let mut chain = Vec::new();
        let mut cursor = first;
        while let ExprKind::Let { rest, .. } = &cursor.kind {
            chain.push(cursor);
            match rest {
                Some(rest) => cursor = rest,
                None => break,
            }
        }
        let tail = (!matches!(cursor.kind, ExprKind::Let { .. })).then_some(cursor);
        self.seed_function_group(first);
        let mut deferred = Deferred::default();
        for at in group_first_order(&chain) {
            self.infer_binding(chain[at], &mut deferred);
        }
        let ty = match tail {
            Some(tail) => self.infer(tail),
            None => {
                let rest: Vec<Symbol> = deferred.node.keys().copied().collect();
                self.generalize_members(rest);
                let (symbol, _, _) = let_parts(chain[chain.len() - 1]);
                let scheme = self.env[&symbol].clone();
                self.instantiate(&scheme, Some(symbol))
            }
        };
        for binding in chain.into_iter().rev() {
            self.unbind_env(&let_parts(binding).0);
            self.node_types.insert(binding.id, ty.clone());
        }
        ty
    }

    fn infer_binding(&mut self, binding: &Expr, deferred: &mut Deferred) {
        let (symbol, name, value) = let_parts(binding);
        let symbol = &symbol;
        let is_function = matches!(value.kind, ExprKind::Func { .. });
        match self.pending_members.get(symbol).copied() {
            Some(block) if is_function => {
                let flows_from = self.flows.len();
                self.member_frames.push(MemberFrame {
                    block,
                    member: *symbol,
                    uses: Vec::new(),
                    seen: HashSet::new(),
                });
                let value_ty = self.infer(value);
                let frame = self.member_frames.pop().expect("the frame pushed above");
                let seed = self.env[symbol].ty.clone();
                self.unify(&value_ty, &seed, value.span);
                let flows = self.flows.split_off(flows_from);
                self.member_flows.insert(*symbol, flows);
                self.settle(deferred, *symbol, &frame.uses);
            }
            _ => {
                let flows_from = self.flows.len();
                let value_ty = self.infer(value);
                let rec = match self.unbind_env(symbol) {
                    Some(seed) => {
                        self.unify(&value_ty, &seed.ty, value.span);
                        seed.ty
                    }
                    None => value_ty,
                };
                if is_function || is_syntactic_value(value) {
                    let flows = self.flows.split_off(flows_from);
                    self.solve_flows(flows);
                }
                let bare_numeral = is_bare_numeral(value);
                if is_function || bare_numeral || is_syntactic_value(value) {
                    self.decide_held();
                } else {
                    self.sweep_held();
                }
                let mut scheme = self.generalize(&rec, is_function || bare_numeral);
                if !scheme.vars.is_empty() && !bare_numeral && !is_syntactic_value(value) {
                    self.restricted.insert(*symbol, name.to_string());
                    scheme = Scheme::mono(scheme.ty);
                }
                self.carry(*symbol, &scheme);
                self.bind_env(*symbol, scheme.clone());
                self.schemes.insert(*symbol, scheme);
            }
        }
        self.sweep_held();
    }

    /// Record that the function binding `symbol`'s body mentions the pending
    /// member `used`, which its type then shares variables with.
    fn note_member_use(&mut self, used: Symbol) {
        let Some(&block) = self.pending_members.get(&used) else {
            return;
        };
        if let Some(frame) = self
            .member_frames
            .iter_mut()
            .rev()
            .find(|f| f.block == block)
            && frame.member != used
            && frame.seen.insert(used)
        {
            frame.uses.push(used);
        }
    }

    /// Record that the member `start`, whose body mentions `uses`, is inferred,
    /// and generalize its group if every member of it has been. A group is the
    /// members that mention each other, directly or through a third, among
    /// those not yet generalized: generalizing one of them before the rest
    /// would leave its type tied to the others' monotypes, so
    /// `f = program(x) do g(x) done` and `g = program(y) do y done` are
    /// generalized together, after both.
    fn settle(&mut self, deferred: &mut Deferred, start: Symbol, uses: &[Symbol]) {
        let at = match deferred.node.get(&start).copied() {
            Some(at) => {
                let root = deferred.find(at);
                deferred.uninferred[root] -= 1;
                at
            }
            None => deferred.add(start, 0),
        };
        for used in uses {
            if !self.pending_members.contains_key(used) {
                continue;
            }
            let other = match deferred.node.get(used).copied() {
                Some(other) => other,
                None => deferred.add(*used, 1),
            };
            deferred.union(at, other);
        }
        let root = deferred.find(at);
        if deferred.uninferred[root] == 0 {
            let group = std::mem::take(&mut deferred.members[root]);
            for member in &group {
                deferred.node.remove(member);
            }
            self.generalize_members(group);
        }
    }

    /// Generalize `members` together: take them all out of the environment
    /// first, so none holds back another's variables.
    fn generalize_members(&mut self, members: Vec<Symbol>) {
        let flows = members
            .iter()
            .filter_map(|m| self.member_flows.remove(m))
            .flatten()
            .collect();
        self.solve_flows(flows);
        let seeds: Vec<(Symbol, Ty)> = members
            .iter()
            .filter_map(|m| Some((*m, self.unbind_env(m)?.ty)))
            .collect();
        self.decide_held();
        let (symbols, tys): (Vec<Symbol>, Vec<Ty>) = seeds.into_iter().unzip();
        assert!(
            tys.iter().all(|ty| !matches!(
                self.u.resolve(ty),
                Ty::Var(var) if self.u.self_defs.contains_key(&var)
            )),
            "a recursive group's member is a literal's receiver"
        );
        let schemes = self.generalize_group(&tys, true);
        for (symbol, scheme) in symbols.into_iter().zip(schemes) {
            self.carry(symbol, &scheme);
            self.bind_env(symbol, scheme.clone());
            self.schemes.insert(symbol, scheme);
            self.pending_members.remove(&symbol);
        }
    }

    #[cold]
    fn report_not_callable(&mut self, span: Span, ty: &Ty) {
        self.errors.push(GoatError::new(
            span,
            format!(
                "`{ty}` is not a function and can't be called; a `(…)` right after an expression is read as a call"
            ),
        ));
    }

    /// `and`, `or` and `not` need Bool operands; a wrong one is blamed on the
    /// operand itself, naming the operator.
    fn infer_logic(&mut self, op: &str, first: &Expr, second: Option<&Expr>) -> Ty {
        let operands = std::iter::once((first, "left")).chain(second.map(|e| (e, "right")));
        for (operand, side) in operands {
            let ty = self.infer(operand);
            let before = self.errors.len();
            let found = self.undecided_as_int(self.u.resolve(&ty));
            self.unify_use(operand, &ty, &Ty::Bool, operand.span);
            if let Some(err) = self.errors[before..].first_mut()
                && err.message.starts_with("type mismatch")
            {
                let which = if second.is_some() {
                    format!("the {side} side of `{op}`")
                } else {
                    format!("the operand of `{op}`")
                };
                err.message = format!("{which} must be a Bool, found `{found}`");
            }
        }
        Ty::Bool
    }

    fn infer_kind(&mut self, expr: &Expr) -> Ty {
        match &expr.kind {
            ExprKind::Unit => Ty::Unit,
            ExprKind::Int(_) => self.literal(),
            ExprKind::Float(_) => Ty::Float,
            ExprKind::Str(_) => Ty::Str,
            ExprKind::Bool(_) => Ty::Bool,
            ExprKind::Var { symbol, .. } => {
                if !self.pending_members.is_empty() {
                    self.note_member_use(*symbol);
                }
                match self.env.get(symbol).cloned() {
                    Some(scheme) => self.instantiate(&scheme, Some(*symbol)),
                    None => self.u.fresh(),
                }
            }
            ExprKind::Foreign { params, ret, .. } => Ty::func(
                params.iter().cloned().map(Ty::from).collect(),
                Ty::from(ret.clone()),
            ),
            ExprKind::Func { params, body } => {
                // A parameter is not a requirement, so it has no origin.
                self.u.cursor = None;
                let mut arg_tys: Vec<Ty> = params.iter().map(|_| self.u.fresh()).collect();
                if let Some(receiver) = self.method_self.take() {
                    arg_tys[0] = receiver;
                }
                for (param, ty) in params.iter().zip(&arg_tys) {
                    self.bind_env(param.symbol, Scheme::mono(ty.clone()));
                    self.params.insert(param.symbol, param.name.clone());
                }
                let ret = self.infer(body);
                for param in params {
                    self.unbind_env(&param.symbol);
                    self.params.remove(&param.symbol);
                }
                Ty::func(arg_tys, ret)
            }
            ExprKind::App { callee, args } => self.infer_app(expr.id, expr.span, callee, args),
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_ty = self.infer(cond);
                self.unify_use(cond, &cond_ty, &Ty::Bool, cond.span);
                let then_ty = self.infer(then_branch);
                match else_branch {
                    Some(else_expr) => {
                        let else_ty = self.infer(else_expr);
                        let spans = [then_branch.span, else_expr.span];
                        let joined =
                            self.join([(&then_ty, spans[0]), (&else_ty, spans[1])], None, |this| {
                                this.unify(&else_ty, &then_ty, spans[1])
                            });
                        joined.unwrap_or(then_ty)
                    }
                    None => {
                        self.unify(&then_ty, &Ty::Unit, then_branch.span);
                        Ty::Unit
                    }
                }
            }
            ExprKind::And { lhs, rhs } => self.infer_logic("and", lhs, Some(rhs)),
            ExprKind::Or { lhs, rhs } => self.infer_logic("or", lhs, Some(rhs)),
            ExprKind::Not(operand) => self.infer_logic("not", operand, None),
            ExprKind::Let { .. } => self.infer_spine(expr),
            ExprKind::Bin { op, lhs, rhs } => {
                let lhs_ty = self.infer(lhs);
                let rhs_ty = self.infer(rhs);
                self.type_bin(expr, *op, (lhs, lhs_ty), (rhs, rhs_ty))
            }
            ExprKind::Builtin(Builtin::Describe) => self.describe_ty(expr),
            ExprKind::Builtin(Builtin::WriteText) => Ty::func(vec![Ty::Str], Ty::Unit),
            ExprKind::Builtin(Builtin::WriteNumber) => Ty::func(vec![Ty::Float], Ty::Unit),
            ExprKind::Builtin(Builtin::WriteWhole) => Ty::func(vec![Ty::Int], Ty::Unit),
            ExprKind::Builtin(Builtin::EndLine) => Ty::func(Vec::new(), Ty::Unit),
            ExprKind::Builtin(Builtin::Trap) => {
                self.errors.push(GoatError::new(
                    expr.span,
                    "`trap` stops the program, so call it with a message: `trap(\"...\")`",
                ));
                self.u.fresh()
            }
            ExprKind::Trap(_) => self.u.fresh(),
            ExprKind::Record { fields } => self.infer_record(fields, expr.span),
            ExprKind::Spread { base, fields } => self.infer_spread(base, fields),
            ExprKind::Restrict { record, labels } => self.infer_restrict(expr.span, record, labels),
            ExprKind::Field { record, label } => {
                let record_ty = self.infer(record);
                self.u.cursor = Some(expr.span);
                let field_ty = self.u.fresh();
                let method = self.u.fresh();
                if self.dots.callees.contains(&expr.id) || self.dots.takes.contains_key(&expr.id) {
                    self.field_flags.insert(expr.id, method.clone());
                }
                let rest = self.u.fresh_row();
                let expected = Ty::Record(Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: Arc::new(field_ty.clone()),
                    method: Arc::new(method.clone()),
                    rest: Arc::new(rest),
                });
                self.unify(&record_ty, &expected, expr.span);
                if let Some(take) = self.dots.takes.get(&expr.id).cloned() {
                    self.check_take(expr.id, &take, &method, &record_ty);
                }
                field_ty
            }
            ExprKind::Tag {
                name,
                payload,
                group,
            } => {
                let errors_before = self.errors.len();
                let mut payload_ty = match payload {
                    Some(p) => self.infer(p),
                    None => Ty::Unit,
                };
                self.constructed.push((name.clone(), expr.span));
                if let Some(group) = group {
                    let parts = match payload.as_deref() {
                        Some(Expr {
                            kind: ExprKind::Record { fields },
                            ..
                        }) if group.params > 0
                            && !fields.is_empty()
                            && fields
                                .iter()
                                .enumerate()
                                .all(|(i, (label, _))| *label == i.to_string()) =>
                        {
                            Some((
                                fields.iter().map(|(_, e)| e.span).collect::<Vec<Span>>(),
                                errors_before,
                            ))
                        }
                        _ => None,
                    };
                    if let Some((spans, _)) = &parts {
                        for slot in group.slots_of(name) {
                            if let Some(&span) = spans.get(slot) {
                                mark_element(&mut payload_ty, slot, span);
                                self.share_slot(&mut payload_ty, (group, name, slot), span);
                            }
                        }
                    }
                    return self.construct_grouped(group, name, &payload_ty, parts, expr.span);
                }
                Ty::Variant(Row::Extend {
                    at: Default::default(),
                    label: name.clone(),
                    field: Arc::new(payload_ty),
                    method: Arc::new(PLAIN),
                    rest: Arc::new(self.u.fresh_row()),
                })
            }
            ExprKind::Match {
                scrutinee,
                arms,
                else_branch,
            } => self.infer_match(scrutinee, arms, else_branch.as_deref()),
        }
    }

    /// Solve every flow still waiting, once the whole program is inferred.
    fn solve_all_flows(&mut self) {
        let mut flows: Vec<Flow> = self.member_flows.drain().flat_map(|(_, f)| f).collect();
        flows.append(&mut self.flows);
        self.solve_flows(flows);
    }

    /// The end of a flow `ty`, or `None` when it is neither a number nor a
    /// variable, so the flow is plain unification.
    fn flow_end(&self, ty: &Ty) -> Option<End> {
        match self.u.resolve(ty) {
            Ty::Int => Some(End::Fixed(Scalar::Int)),
            Ty::Float => Some(End::Fixed(Scalar::Float)),
            Ty::Var(v) if !self.u.self_defs.contains_key(&v) => Some(End::Var(v)),
            _ => None,
        }
    }

    /// Unify and drop every flow with an end that is neither a number nor a
    /// variable. Unifying can turn another flow's variable into such a type,
    /// so the flows on a variable are looked at again when it is bound; this
    /// visits each flow once per variable it waits on, not once per pass.
    fn unify_flows_without_numbers(&mut self, flows: &mut Vec<Flow>) {
        let mut removed = vec![false; flows.len()];
        let mut waiting: HashMap<TypeVar, Vec<usize>> = HashMap::new();
        let mut queue: Vec<usize> = (0..flows.len()).rev().collect();
        while let Some(i) = queue.pop() {
            if removed[i] {
                continue;
            }
            let (producer, slot) = (&flows[i].producer, &flows[i].slot);
            let ends = [self.flow_end(producer), self.flow_end(slot)];
            if let [Some(p), Some(s)] = ends {
                for end in [p, s] {
                    if let End::Var(v) = end {
                        waiting.entry(v).or_default().push(i);
                    }
                }
                continue;
            }
            removed[i] = true;
            let vars: Vec<TypeVar> = [producer, slot]
                .iter()
                .filter_map(|ty| match self.u.resolve(ty) {
                    Ty::Var(v) => Some(v),
                    _ => None,
                })
                .collect();
            let span = flows[i].span;
            let (producer, slot) = (flows[i].producer.clone(), flows[i].slot.clone());
            self.unify(&producer, &slot, span);
            for v in vars {
                queue.extend(waiting.remove(&v).into_iter().flatten());
            }
        }
        let mut index = 0;
        flows.retain(|_| {
            index += 1;
            !removed[index - 1]
        });
        // Binding a variable inside a type can reach flows not waiting on it.
        loop {
            let before = flows.len();
            let kept = std::mem::take(flows);
            *flows = kept
                .into_iter()
                .filter_map(|f| {
                    if self.flow_end(&f.producer).is_some() && self.flow_end(&f.slot).is_some() {
                        return Some(f);
                    }
                    self.unify(&f.producer, &f.slot, f.span);
                    None
                })
                .collect();
            if flows.len() == before {
                break;
            }
        }
    }

    /// Decide the flows of a binding about to be generalized (ADR 0040): each
    /// variable takes the join of what flows into it, variables nothing
    /// decides become one, and a `Float` that would become an `Int` is an
    /// error. An `Int` that widens needs nothing here: its node keeps its type
    /// and mono converts it where its slot is a `Float`.
    fn solve_flows(&mut self, flows: Vec<Flow>) {
        let mut flows = flows;
        self.unify_flows_without_numbers(&mut flows);
        let end = |this: &Self, ty: &Ty| {
            this.flow_end(ty)
                .expect("a kept flow ends in a number or a variable")
        };
        let edges: Vec<Edge> = flows
            .iter()
            .map(|f| Edge {
                producer: end(self, &f.producer),
                slot: end(self, &f.slot),
            })
            .collect();
        let solution = flow::solve(&edges);
        let mut spans: HashMap<TypeVar, Span> = HashMap::new();
        for (flow, edge) in flows.iter().zip(&edges) {
            for end in [edge.producer, edge.slot] {
                if let End::Var(v) = end {
                    spans.entry(v).or_insert(flow.span);
                }
            }
        }
        for (var, scalar) in solution.bound {
            let floor = self.u.kinds.get(&var).is_some_and(|kinds| kinds.is_quot());
            let ty = match scalar {
                Scalar::Int if floor => Ty::Float,
                Scalar::Int => Ty::Int,
                Scalar::Float => Ty::Float,
            };
            self.unify(&Ty::Var(var), &ty, spans[&var]);
        }
        for group in solution.joined {
            for pair in group.windows(2) {
                self.unify(&Ty::Var(pair[0]), &Ty::Var(pair[1]), spans[&pair[0]]);
            }
        }
        for at in solution.narrowed {
            self.errors
                .push(GoatError::new(flows[at].span, FLOAT_FOR_INT));
        }
    }

    /// A tag of a declared group builds the group's whole closed type, so a
    /// `match` over it needs every tag and no annotation. For a group with
    /// parameters, `parts` holds the spans of the payload's two fields and the
    /// error count before the payload was inferred: a list's `Link(item, rest)`
    /// unifies each field where it was written.
    fn construct_grouped(
        &mut self,
        group: &Group,
        tag: &str,
        payload: &Ty,
        parts: Option<(Vec<Span>, usize)>,
        span: Span,
    ) -> Ty {
        let binder = self.u.fresh_id();
        let args: Vec<TypeVar> = (0..group.params).map(|_| self.u.fresh_id()).collect();
        let whole = group.instantiate_with(binder, &args);
        if let Ty::Variant(row) = whole.unfold_head()
            && let Some(expected) = field_of(&row, tag)
        {
            match (payload, expected, parts) {
                (Ty::Record(given), Ty::Record(wanted), Some((spans, since))) => {
                    self.unify_fields(group, tag, [given, wanted], &whole, (&spans, since), span);
                }
                _ => self.unify(payload, expected, span),
            }
        }
        whole
    }

    /// A positional construction `Cons(item, rest)` of a group with parameters:
    /// each field is unified where it was written, and a field that holds the
    /// group itself must be the same group instance, so one value never mixes
    /// the types of its slots. The first item that differs from those before
    /// it is blamed, and a clash further along, which the same item caused, is
    /// dropped. Any other shape of payload is unified whole.
    fn unify_fields(
        &mut self,
        group: &Group,
        tag: &str,
        [given, wanted]: [&Row; 2],
        whole: &Ty,
        (spans, since): (&[Span], usize),
        span: Span,
    ) {
        let pairs: Option<Vec<(&Ty, &Ty)>> = (0..spans.len())
            .map(|i| {
                let label = i.to_string();
                Some((field_of(given, &label)?, field_of(wanted, &label)?))
            })
            .collect();
        let Some(pairs) = pairs.filter(|_| {
            given.fields().count() == spans.len() && wanted.fields().count() == spans.len()
        }) else {
            self.unify(
                &Ty::Record(given.clone()),
                &Ty::Record(wanted.clone()),
                spans.first().copied().unwrap_or(span),
            );
            return;
        };
        let slots = group.slots_of(tag);
        for (i, (have, want)) in pairs.into_iter().enumerate() {
            if want != whole {
                self.unify(have, want, spans[i]);
                continue;
            }
            let slot_pairs: Vec<(Ty, Ty)> = slots
                .iter()
                .filter_map(|j| {
                    let earlier = field_of(given, &j.to_string())?.clone();
                    Some((earlier, self.field_of_tag(have, tag, *j)?))
                })
                .collect();
            let before = self.errors.len();
            self.unify(have, whole, spans[i]);
            let Some(clash) = self.errors[before..].iter().position(|error| {
                error.span == spans[i] && error.message.starts_with("type mismatch")
            }) else {
                continue;
            };
            let prefix = group.clash();
            if let Some(message) = slot_pairs
                .iter()
                .find_map(|(earlier, later)| self.clash_message(&prefix, earlier, later))
            {
                self.errors[before + clash].message = message;
            }
            let mut index = 0;
            self.errors.retain(|error| {
                index += 1;
                !(since < index && index <= before && error.message.starts_with(&prefix))
            });
        }
    }

    /// The `index`th field of `tag`'s payload in `ty`, if `ty` is already known
    /// to be built with that tag.
    fn field_of_tag(&self, ty: &Ty, tag: &str, index: usize) -> Option<Ty> {
        let Ty::Variant(row) = self.resolve_head(ty).unfold_head() else {
            return None;
        };
        let Ty::Record(payload) = self.u.resolve(field_of(&row, tag)?) else {
            return None;
        };
        field_of(&payload, &index.to_string()).cloned()
    }

    /// The message for two scalar types, `None` when either is anything more
    /// involved.
    fn clash_message(&self, prefix: &str, earlier: &Ty, later: &Ty) -> Option<String> {
        let (earlier, later) = (
            self.u.shown(earlier).to_string(),
            self.u.shown(later).to_string(),
        );
        let simple = |name: &str| name.chars().all(char::is_alphabetic);
        if earlier == later || !simple(&earlier) || !simple(&later) {
            return None;
        }
        let article = if later.starts_with(['A', 'E', 'I', 'O', 'U']) {
            "an"
        } else {
            "a"
        };
        Some(format!(
            "{prefix}; this is {article} {later} but the earlier items are {earlier}s"
        ))
    }

    /// The type of `lhs op rhs` given its operands' types. Called after the
    /// operands are inferred, not around them, so it adds nothing to the stack
    /// depth of a long chain of operators.
    #[inline(never)]
    fn type_bin(
        &mut self,
        expr: &Expr,
        op: BinOp,
        (lhs, lhs_ty): (&Expr, Ty),
        (rhs, rhs_ty): (&Expr, Ty),
    ) -> Ty {
        self.note_first_use(lhs, lhs.span);
        let operands = ((lhs, lhs_ty), (rhs, rhs_ty));
        if op == BinOp::Div {
            self.type_division(op, operands)
        } else if op.is_arithmetic() {
            let (lhs, lhs_ty) = &operands.0;
            if self.require(lhs_ty, Kind::Numeric, op, lhs.span) {
                return self.join_operands(operands, Some(Kinds::of(Kind::Numeric)));
            }
            lhs_ty.clone()
        } else {
            let ty = self.join_operands(operands, None);
            if self.require(&ty, Kind::Eq, op, expr.span)
                && matches!(op, BinOp::Lt | BinOp::Lte | BinOp::Gt | BinOp::Gte)
                && matches!(self.u.resolve(&ty), Ty::Foreign(_))
            {
                self.errors.push(GoatError::new(
                    expr.span,
                    format!(
                        "`{}` can't order {}s, only compare them with `==` and `!=`",
                        op.symbol(),
                        self.u.resolve(&ty)
                    ),
                ));
            }
            Ty::Bool
        }
    }

    /// The type both operands share (ADR 0040).
    fn join_operands(
        &mut self,
        ((lhs, lhs_ty), (rhs, rhs_ty)): ((&Expr, Ty), (&Expr, Ty)),
        kinds: Option<Kinds>,
    ) -> Ty {
        self.note_first_use(rhs, rhs.span);
        let joined = self.join([(&lhs_ty, lhs.span), (&rhs_ty, rhs.span)], kinds, |this| {
            this.unify_use(rhs, &rhs_ty, &lhs_ty, rhs.span)
        });
        joined.unwrap_or(lhs_ty)
    }

    /// Whether `ty` is, or may turn out to be, an `Int` or a `Float`.
    fn may_be_number(&self, ty: &Ty) -> bool {
        match self.u.resolve(ty) {
            Ty::Int | Ty::Float => true,
            Ty::Var(v) => {
                !self.u.self_defs.contains_key(&v)
                    && self
                        .u
                        .kinds
                        .get(&v)
                        .is_some_and(|kinds| kinds.can_be_number())
            }
            _ => false,
        }
    }

    /// A number in a `_` slot of a payload flows into the slot the rest of the
    /// group value already uses, so one `Float` among `Int`s makes the whole
    /// value hold `Float`s and no item's type is left apart. A slot written
    /// with a type does not widen.
    fn share_slot(
        &mut self,
        payload: &mut Ty,
        (group, tag, slot): (&Group, &str, usize),
        span: Span,
    ) {
        let Some(item) = swap_element(payload, slot, Ty::Unit) else {
            return;
        };
        if !self.may_be_number(&item) {
            swap_element(payload, slot, item);
            return;
        }
        let rests: Vec<Ty> = match payload {
            Ty::Record(row) => group
                .tails_of(tag)
                .into_iter()
                .filter_map(|tail| field_of(row, &tail.to_string()).cloned())
                .collect(),
            _ => Vec::new(),
        };
        let known = rests
            .iter()
            .find_map(|rest| self.field_of_tag(rest, tag, slot));
        let slot_ty = match known {
            Some(element) if self.flow_end(&element).is_none() => {
                swap_element(payload, slot, item);
                return;
            }
            Some(element) => element,
            None => self.u.fresh(),
        };
        if self.is_certainly_number(&item) {
            self.require_number(&self.u.resolve(&slot_ty));
        }
        self.flows.push(Flow {
            producer: item,
            slot: slot_ty.clone(),
            span,
        });
        swap_element(payload, slot, slot_ty);
    }

    /// Whether `ty` is an `Int`, a `Float` or a variable that must be one, so
    /// whatever it flows into is a number and not a record of numbers.
    fn is_certainly_number(&self, ty: &Ty) -> bool {
        match self.u.resolve(ty) {
            Ty::Int | Ty::Float => true,
            Ty::Var(v) => self.u.is_scalar(v),
            _ => false,
        }
    }

    /// Narrow a variable that flows beside a number from `Numeric`, which a
    /// record also satisfies, to a number. A clash is reported when the flow
    /// is solved.
    fn require_number(&mut self, ty: &Ty) {
        if matches!(ty, Ty::Var(_)) {
            let _ = self.u.constrain(ty, Kinds::of(Kind::Ordered));
        }
    }

    /// The type two scalar operands, branches or elements share. `Int` beside
    /// `Float` is a `Float` and mono converts the `Int` side; a pair that is
    /// not decided yet becomes two flows into a fresh slot, solved when the
    /// binding is generalized; anything else is `unify_eagerly`, so the errors
    /// about it read as ever. `None` means the caller keeps the first type.
    fn join(
        &mut self,
        [(a, a_span), (b, b_span)]: [(&Ty, Span); 2],
        kinds: Option<Kinds>,
        unify_eagerly: impl FnOnce(&mut Self),
    ) -> Option<Ty> {
        let (ra, rb) = (self.u.resolve(a), self.u.resolve(b));
        match (&ra, &rb) {
            (Ty::Int, Ty::Int) | (Ty::Float, Ty::Float) => return None,
            (Ty::Int, Ty::Float) | (Ty::Float, Ty::Int) => return Some(Ty::Float),
            _ => {}
        }
        let is_var = |ty: &Ty| matches!(ty, Ty::Var(v) if !self.u.self_defs.contains_key(v));
        let decided = |ty: &Ty| matches!(ty, Ty::Int | Ty::Float);
        let numeric = self.may_be_number(&ra) || self.may_be_number(&rb);
        let open = (is_var(&ra) || decided(&ra)) && (is_var(&rb) || decided(&rb));
        if !(numeric && open) {
            unify_eagerly(self);
            return None;
        }
        let slot = self.u.fresh();
        if let Some(kinds) = kinds {
            let _ = self.u.constrain(&slot, kinds);
        }
        if self.is_certainly_number(&ra) || self.is_certainly_number(&rb) {
            for ty in [&slot, &ra, &rb] {
                self.require_number(ty);
            }
        }
        for (producer, span) in [(a, a_span), (b, b_span)] {
            self.flows.push(Flow {
                producer: producer.clone(),
                slot: slot.clone(),
                span,
            });
        }
        Some(slot)
    }

    /// `/` always yields a `Float`; a record of numbers divides field by field,
    /// so each field has to be a `Float`. Operands that are not yet known to be
    /// numbers or a record are joined as `+` joins them, at the kind `Quot`: the
    /// result is their shared type, and a scalar it settles to is a `Float`.
    fn type_division(
        &mut self,
        op: BinOp,
        ((lhs, lhs_ty), (rhs, rhs_ty)): ((&Expr, Ty), (&Expr, Ty)),
    ) -> Ty {
        let is_record = |ty: &Ty| matches!(self.resolve_head(ty), Ty::Record(_));
        if is_record(&lhs_ty) || is_record(&rhs_ty) {
            if self.require(&lhs_ty, Kind::Numeric, op, lhs.span) {
                self.unify_use(rhs, &rhs_ty, &lhs_ty, rhs.span);
                self.require_float_fields(&lhs_ty, lhs.span);
            }
            lhs_ty
        } else if self.is_certainly_number(&lhs_ty) || self.is_certainly_number(&rhs_ty) {
            self.require_quotient_operand(&lhs_ty, op, lhs.span);
            self.require_quotient_operand(&rhs_ty, op, rhs.span);
            Ty::Float
        } else if self.require(&lhs_ty, Kind::Quot, op, lhs.span) {
            self.join_operands(((lhs, lhs_ty), (rhs, rhs_ty)), Some(Kinds::of(Kind::Quot)))
        } else {
            lhs_ty
        }
    }

    /// A scalar operand of `/` that is still a variable is a `Quot`, as it is
    /// when joined beside another variable, so a function that divides its
    /// parameter by a numeral takes a `Float`; a settled `Int` or `Float` only
    /// has to be a number.
    fn require_quotient_operand(&mut self, ty: &Ty, op: BinOp, span: Span) {
        if self.require(ty, Kind::Ordered, op, span) && matches!(self.u.resolve(ty), Ty::Var(_)) {
            self.require(ty, Kind::Quot, op, span);
        }
    }

    /// Kept out of line so its locals stay out of the deeply recursed
    /// [`Inferer::infer_kind`] frame.
    #[inline(never)]
    fn infer_app(&mut self, id: ExprId, span: Span, callee: &Expr, args: &[Expr]) -> Ty {
        self.note_literal_args(callee, args);
        let before_callee = self.errors.len();
        if self.dots.takes.contains_key(&callee.id) {
            self.take_args = Some((callee.id, args.iter().map(|a| a.span).collect()));
        }
        let callee_ty = self.infer(callee);
        let mut arg_tys: Vec<Ty> = args.iter().map(|a| self.infer(a)).collect();
        self.u.cursor = Some(span);
        let ret = self.u.fresh();
        if self.method_takes.contains(&callee.id) {
            return ret;
        }
        if self.errors.len() > before_callee
            && let Some(message) = self.dropped_method_message(id, before_callee)
        {
            self.errors.truncate(before_callee);
            self.errors.push(GoatError::new(span, message));
            return ret;
        }
        if let Some(message) = self.misused_field_message(id, span, callee, args) {
            self.errors
                .push(GoatError::new(span, message).of_kind(ErrorKind::MethodFlag));
            return ret;
        }
        let head = self.resolve_head(&callee_ty);
        if let Ty::Func(params, _) = &head {
            self.widen_arguments(params, &mut arg_tys, args);
        }
        match head {
            Ty::Func(..) | Ty::Var(_) => {
                let receiver = (self.dots.calls.contains_key(&id) && !arg_tys.is_empty())
                    .then(|| std::mem::replace(&mut arg_tys[0], self.u.fresh()));
                let hole = receiver.as_ref().map(|_| arg_tys[0].clone());
                let expected = Ty::func(arg_tys, ret.clone());
                let before = self.errors.len();
                self.call = Some(span);
                self.unify_use(callee, &callee_ty, &expected, span);
                self.call = None;
                if let (Some(receiver), Some(hole)) = (receiver, hole)
                    && self.errors.len() == before
                {
                    self.unify(&hole, &receiver, args[0].span);
                }
                if self.errors.len() > before
                    && let Some(message) = self.dot_call_message(id, &head, args, before)
                {
                    self.errors.truncate(before);
                    self.errors.push(GoatError::new(span, message));
                } else if self.errors.len() > before
                    && let ExprKind::Var { symbol, name } = &callee.kind
                    && self.restricted.contains_key(symbol)
                {
                    self.errors.truncate(before);
                    self.errors.push(GoatError::new(
                        span,
                        format!(
                            "`{name}` is a computed value, so it has one type, and this call needs a different one than an earlier use; \
                             write it as a function so it re-specializes per use, like `{name} = program(…) do … done`"
                        ),
                    ));
                }
            }
            // A `(…)` immediately after an expression is read as a call, so
            // calling a non-function is often a sequencing mistake. Reporting
            // lives in a cold helper to keep this frame small.
            other => self.report_not_callable(callee.span, &other),
        }
        ret
    }

    /// The source text of `args`, after the first `skip`, joined by commas.
    fn args_text(&self, args: &[Expr], skip: usize) -> Option<String> {
        let parts: Option<Vec<&str>> = args
            .iter()
            .skip(skip)
            .map(|a| self.dots.source.get(a.span.start..a.span.end))
            .collect();
        Some(parts?.join(", "))
    }

    /// The error for a dot call on a plain function (ADR 0034). A dot call on
    /// a field whose flag is not yet known makes it a method.
    fn misused_field_message(
        &mut self,
        id: ExprId,
        span: Span,
        callee: &Expr,
        args: &[Expr],
    ) -> Option<String> {
        let flag = self.field_flags.get(&callee.id).cloned()?;
        let flag = self.u.resolve(&flag);
        if let Some(dot) = self.dots.calls.get(&id).cloned() {
            if flag == METHOD {
                return None;
            }
            if flag != PLAIN {
                self.unify_method(&dot.label, &flag, &METHOD, span);
                return None;
            }
            let source = &self.dots.source;
            let receiver = source.get(dot.receiver.start..dot.receiver.end)?;
            let call = source.get(dot.span.start..dot.span.end)?;
            let method = &dot.label;
            let rest = self.args_text(args, 1)?;
            let hint = match self.plain_fns.get(method) {
                Some(names) => names.iter().fold("program(self".to_string(), |text, name| {
                    format!("{text}, {name}")
                }),
                None => "program(self, …".to_string(),
            };
            return Some(format!(
                "`{method}` has no `self`, so `{call}` can't hand it `{receiver}`. \
                 Call it with `{receiver}::{method}({rest})`. \
                 If `{method}` is meant to work on `{receiver}`, make it a method by writing `self` first: `{hint})`."
            ));
        }
        None
    }

    /// `r.f(…)` where `r`'s record has no `f` because the method that made `r`
    /// built a new record instead of starting from `...self`.
    fn dropped_method_message(&self, id: ExprId, before: usize) -> Option<String> {
        let dot = self.dots.calls.get(&id)?;
        let missing = format!("record is missing field `{}`", dot.label);
        self.errors[before..]
            .iter()
            .any(|e| e.message == missing)
            .then_some(())?;
        let inner = self.dots.calls.values().find(|c| c.span == dot.receiver)?;
        let call = self.dots.source.get(dot.receiver.start..dot.receiver.end)?;
        Some(format!(
            "`{call}` gave back a record with no `{}`. If `{}` builds a new record, start it with `...self` so the methods come along.",
            dot.label, inner.label
        ))
    }

    /// The message for a dot call `r.f(…)` whose unification failed, naming
    /// the receiver the dot passed first. `None` leaves the errors from
    /// `before` as they are: a call that is not a dot call, or a type mismatch
    /// that is not about the receiver.
    fn dot_call_message(
        &self,
        id: ExprId,
        head: &Ty,
        args: &[Expr],
        before: usize,
    ) -> Option<String> {
        let dot = self.dots.calls.get(&id)?;
        let source = &self.dots.source;
        let receiver = source.get(dot.receiver.start..dot.receiver.end)?;
        let method = &dot.label;
        let passed = args.len();
        if let Ty::Func(params, _) = head
            && params.len() != passed
        {
            let takes = params.len();
            let again = args
                .get(1)
                .is_some_and(|a| source.get(a.span.start..a.span.end) == Some(receiver));
            return Some(if again && takes + 1 == passed {
                format!(
                    "`{receiver}.{method}({receiver})` already hands `{receiver}` over: the dot does it. \
                     Write `{receiver}.{method}()`."
                )
            } else {
                format!(
                    "`{receiver}.{method}(…)` hands `{receiver}` to `{method}` first, so it passes {}, but `{method}` takes {takes}.",
                    count(passed, "argument"),
                )
            });
        }
        self.errors[before..]
            .iter()
            .any(|e| e.message.contains("contain itself"))
            .then(|| {
                format!(
                    "`{receiver}.{method}(…)` hands `{receiver}` to `{method}`, but then the type of `{method}` would have to contain itself."
                )
            })
    }

    /// An argument to a parameter that is a `Float` or may be any number
    /// flows into the parameter, so an `Int` there is taken as the `Float` it
    /// widens to; mono converts it at the call. An argument that is not
    /// decided yet is solved with the binding (ADR 0040).
    fn widen_arguments(&mut self, params: &[Ty], arg_tys: &mut [Ty], args: &[Expr]) {
        for ((param, arg), expr) in params.iter().zip(arg_tys).zip(args) {
            let (resolved_param, resolved_arg) = (self.u.resolve(param), self.u.resolve(arg));
            if resolved_param == Ty::Int && resolved_arg == Ty::Float {
                self.errors.push(GoatError::new(expr.span, FLOAT_FOR_INT));
                *arg = param.clone();
                continue;
            }
            let takes_any_number =
                matches!(resolved_param, Ty::Var(_)) && self.may_be_number(param);
            if !(resolved_param == Ty::Float || takes_any_number) || !self.may_be_number(arg) {
                continue;
            }
            if resolved_param == Ty::Float || self.is_certainly_number(arg) {
                self.require_number(&resolved_arg);
                self.require_number(&resolved_param);
            }
            if resolved_arg != Ty::Int && resolved_arg != Ty::Float || takes_any_number {
                self.flows.push(Flow {
                    producer: arg.clone(),
                    slot: param.clone(),
                    span: expr.span,
                });
            }
            if resolved_arg != Ty::Float || takes_any_number {
                *arg = param.clone();
            }
        }
    }

    fn require_float_fields(&mut self, ty: &Ty, span: Span) {
        match self.resolve_head(ty) {
            Ty::Record(row) => {
                let mut cursor = row;
                while let Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } = cursor
                {
                    self.require_float_fields(&field, span);
                    cursor = Arc::unwrap_or_clone(rest);
                }
            }
            _ => self.unify(ty, &Ty::Float, span),
        }
    }

    /// The type of a whole-number literal: an unknown `Int` or `Float`. If
    /// nothing decides, [`Inferer::default_numbers`] makes it `Int`.
    fn literal(&mut self) -> Ty {
        let var = self.u.fresh_id();
        self.u.store.set_kinds(var, Kinds::of(Kind::Literal));
        Ty::Var(var)
    }

    /// Settle every number whose type nothing decided as `Int`, except one in
    /// a function's type, which stays free for each call to decide.
    fn default_numbers(&mut self) {
        let generalized: HashSet<TypeVar> = self
            .schemes
            .values()
            .flat_map(|scheme| scheme.vars.iter().copied())
            .collect();
        let undecided: Vec<TypeVar> = self
            .u
            .kinds
            .iter()
            .filter(|(var, kinds)| kinds.is_scalar() && !generalized.contains(var))
            .map(|(var, _)| var)
            .collect();
        for var in undecided {
            let floor = self.u.kinds.get(&var).is_some_and(|kinds| kinds.is_quot());
            self.bind_var(var, Rc::new(if floor { Ty::Float } else { Ty::Int }));
        }
    }

    /// `r::f` takes a function out of a record; a data field is read with
    /// `r.f`, so there is one way to read it. These errors come first: a call
    /// on the data field fails too, and that is the consequence.
    fn check_takes(&mut self) {
        let mut offenders: Vec<(Span, String)> = Vec::new();
        for (id, take) in &self.dots.takes {
            let Some(ty) = self.node_types.get(id) else {
                continue;
            };
            match self.undecided_as_int(self.u.resolve(ty).unfold_head()) {
                Ty::Func(..) | Ty::Var(_) => continue,
                _ => {}
            }
            let Some(receiver) = self.dots.source.get(take.receiver.start..take.receiver.end)
            else {
                continue;
            };
            let label = &take.label;
            let message =
                format!("`{label}` isn't a function, so read it with `{receiver}.{label}`");
            offenders.push((take.span, message));
        }
        offenders.sort_by_key(|(span, _)| (span.start, span.end));
        self.errors.splice(
            0..0,
            offenders.into_iter().map(|(span, message)| {
                GoatError::new(span, message).of_kind(ErrorKind::MethodFlag)
            }),
        );
    }

    /// `r::f` is for a function without `self`, so it settles an open flag as
    /// plain and reports a method, steering to the dot: to `r.f(…)`, or to
    /// `other.f(…)` when the first argument looks meant as the receiver.
    fn check_take(&mut self, id: ExprId, take: &Take, flag: &Ty, record: &Ty) {
        let args = match self.take_args.take() {
            Some((callee, spans)) if callee == id => spans,
            _ => Vec::new(),
        };
        match self.u.resolve(flag) {
            Ty::Var(v) => {
                self.u.bind_var(v, PLAIN);
                return;
            }
            flag if flag != METHOD => return,
            _ => {}
        }
        self.method_takes.insert(id);
        let example = self.plain_function_of(record).map_or_else(
            || "math::double(5)".to_string(),
            |(label, arity)| {
                let receiver = self.dots.source.get(take.receiver.start..take.receiver.end);
                let dots = if arity == 0 { "" } else { "…" };
                format!("{}::{label}({dots})", receiver.unwrap_or("r"))
            },
        );
        let source = &self.dots.source;
        let text = |span: &Span| source.get(span.start..span.end);
        let Some(receiver) = text(&take.receiver) else {
            return;
        };
        let Some(args) = args.iter().map(text).collect::<Option<Vec<&str>>>() else {
            return;
        };
        let label = &take.label;
        let call = match args.split_first() {
            Some((first, rest)) if is_path(first) => {
                format!("{first}.{label}({})", rest.join(", "))
            }
            _ => format!("{receiver}.{label}({})", args.join(", ")),
        };
        self.errors.push(
            GoatError::new(
                take.span,
                format!(
                    "`{label}` has `self`, so call it with a dot: `{call}`. \
                     `::` is for functions without `self`, like `{example}`."
                ),
            )
            .of_kind(ErrorKind::MethodFlag),
        );
    }

    /// A field of `record` that is a function without `self`, by label and
    /// arity, for an example of what `::` is for.
    fn plain_function_of(&self, record: &Ty) -> Option<(String, usize)> {
        let Ty::Record(row) = self.resolve_head(record) else {
            return None;
        };
        let mut next = row;
        loop {
            match next {
                Row::Extend {
                    label,
                    field,
                    method,
                    rest,
                    ..
                } => {
                    if self.u.resolve(&method) == PLAIN
                        && let Ty::Func(params, _) = self.resolve_head(&field)
                    {
                        return Some((label, params.len()));
                    }
                    next = Arc::unwrap_or_clone(rest);
                }
                Row::Maybe { rest, .. } => next = Arc::unwrap_or_clone(rest),
                Row::Empty | Row::Var(_) => return None,
            }
        }
    }

    /// `(a) -> Value`, where `Value` is the prelude group a described value
    /// is built from, found by its `ValWhole` tag.
    fn describe_ty(&mut self, expr: &Expr) -> Ty {
        let Some(group) = self
            .dots
            .groups
            .iter()
            .find(|group| group.tags.iter().any(|(tag, _)| tag == VALUE_TAG))
            .cloned()
        else {
            self.errors.push(GoatError::new(
                expr.span,
                "`describe` needs the prelude's `Value` group, which this program doesn't have",
            ));
            return self.u.fresh();
        };
        let binder = self.u.fresh_id();
        Ty::func(vec![self.u.fresh()], group.instantiate_with(binder, &[]))
    }

    /// A record literal. Its methods share one receiver type, `self`: the
    /// record's fields and a row `ρ` for whatever a later extension adds. The
    /// literal is typed like a `letrec` over its fields, so a method that
    /// returns `{...self, …}` returns that same type, and the one recursive
    /// type has one shape however many methods there are (ADR 0034).
    fn infer_record(&mut self, fields: &[(String, Expr)], span: Span) -> Ty {
        for (label, value) in fields {
            if let ExprKind::Func { params, .. } = &value.kind
                && !is_method(value)
            {
                let names = params.iter().map(|p| p.name.clone()).collect();
                self.plain_fns.insert(label.clone(), names);
            }
        }
        if !fields.iter().any(|(_, value)| is_method(value)) {
            let tys: Vec<Ty> = fields.iter().map(|(_, value)| self.infer(value)).collect();
            let row = fields
                .iter()
                .zip(tys)
                .rev()
                .fold(Row::Empty, |rest, ((label, _), field)| Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: Arc::new(field),
                    method: Arc::new(PLAIN),
                    rest: Arc::new(rest),
                });
            return Ty::Record(row);
        }
        let flags: Vec<Ty> = fields
            .iter()
            .map(|(_, value)| if is_method(value) { METHOD } else { PLAIN })
            .collect();
        let slots: Vec<Ty> = fields.iter().map(|_| self.u.fresh()).collect();
        let tail = self.u.fresh_row();
        let self_row = fields.iter().zip(&slots).zip(&flags).rev().fold(
            tail,
            |rest, (((label, _), slot), flag)| Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: Arc::new(slot.clone()),
                method: Arc::new(flag.clone()),
                rest: Arc::new(rest),
            },
        );
        let receiver = self.u.fresh_id();
        self.u
            .store
            .define_self(receiver, Rc::new(Ty::Record(self_row)));
        let mut tys = vec![Ty::Unit; fields.len()];
        for at in inference_order(fields) {
            let (value, slot) = (&fields[at].1, &slots[at]);
            if is_method(value) {
                self.method_self = Some(Ty::Var(receiver));
                tys[at] = self.infer(value);
                self.settle_updater(slot, &tys[at], receiver, value.span);
            } else {
                tys[at] = self.infer(value);
                self.unify(slot, &tys[at], value.span);
            }
        }
        let tied = self.tie_methods(fields, &slots, &flags, &tys, receiver, span);
        let row = fields.iter().zip(&flags).zip(tied).rev().fold(
            Row::Empty,
            |rest, (((label, _), flag), field)| Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: Arc::new(field),
                method: Arc::new(flag.clone()),
                rest: Arc::new(rest),
            },
        );
        Ty::Record(row)
    }

    /// A method that returns its own receiver (`{...self, …}`) has the type
    /// `s -> s`, which no later body can change. Unifying it with its field
    /// right away lets a sibling that calls it, even in a chain, see that the
    /// result is `s` instead of an unknown that each further call wraps in
    /// another layer of record type.
    fn settle_updater(&mut self, slot: &Ty, ty: &Ty, receiver: TypeVar, span: Span) {
        if let Ty::Func(params, ret) = self.u.resolve(ty)
            && params
                .first()
                .is_some_and(|p| self.u.resolve(p) == Ty::Var(receiver))
            && self.u.resolve(&ret) == Ty::Var(receiver)
        {
            self.unify(slot, ty, span);
        }
    }

    /// Settle the receiver of a literal with methods once its bodies are
    /// inferred. Each method's type is unified with its field's variable, with
    /// the receiver kept as the variable `receiver` and any result equal to
    /// the receiver's record written as that variable. The variable is then
    /// bound to `μs. {fields | ρ}`, the record with every `receiver` in it
    /// turned into the binder, so the one recursive type has one shape however
    /// many methods call each other through `self`. Returns the type of each
    /// field of the literal, which mentions the receiver by its variable.
    fn tie_methods(
        &mut self,
        fields: &[(String, Expr)],
        slots: &[Ty],
        flags: &[Ty],
        tys: &[Ty],
        receiver: TypeVar,
        span: Span,
    ) -> Vec<Ty> {
        let def = self
            .u
            .self_defs
            .get(&receiver)
            .cloned()
            .expect("a receiver under inference");
        if !self.u.within_unfold_budget(&def)
            || tys.iter().any(|ty| !self.u.within_unfold_budget(ty))
        {
            return self.abandon_receiver(receiver, slots, span);
        }
        let record = self.u.resolve(&def);
        let owns: Vec<Ty> = fields
            .iter()
            .zip(tys)
            .filter(|((_, value), _)| is_method(value))
            .map(|(_, ty)| abstract_receiver(&self.u.resolve(ty), &record, receiver))
            .collect();
        let methods = fields
            .iter()
            .zip(slots)
            .filter(|((_, value), _)| is_method(value));
        for (((_, value), slot), own) in methods.zip(&owns) {
            self.unify(slot, own, value.span);
        }
        if !self.u.within_unfold_budget(&def)
            || slots.iter().any(|ty| !self.u.within_unfold_budget(ty))
        {
            return self.abandon_receiver(receiver, slots, span);
        }
        let binder = self.u.fresh_id();
        let Ty::Record(receiver_row) = self.u.resolve(&def) else {
            unreachable!("a record's receiver is a record")
        };
        let body = fields.iter().zip(flags).zip(slots).rev().fold(
            self.u.resolve_row(&row_after(&receiver_row, fields.len())),
            |rest, (((label, _), flag), slot)| Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: Arc::new(self.u.resolve(slot)),
                method: Arc::new(flag.clone()),
                rest: Arc::new(rest),
            },
        );
        let recursive = rec::close_rec(binder, receiver, &Ty::Record(body));
        self.u.store.remove_self(&receiver);
        self.bind_var(receiver, Rc::new(recursive));
        slots.to_vec()
    }

    /// Give up on the receiver of a literal whose methods' types have grown
    /// past [`MAX_UNFOLDED_TERMS`] before they could be folded: resolving them
    /// would take longer than the program is worth.
    fn abandon_receiver(&mut self, receiver: TypeVar, slots: &[Ty], span: Span) -> Vec<Ty> {
        self.u.store.remove_self(&receiver);
        self.errors.push(GoatError::too_complex(
                span,
                "program too complex: the methods of this record have types larger than the checker handles",
        ));
        slots.to_vec()
    }

    /// `{...base, l: e}` updates a field `base` has, at that field's type, and
    /// adds one it lacks. When `base`'s row is not yet known, `l` is a
    /// presence-variable field in it (there or not, at `e`'s type) and a
    /// present one in the result, so the type is the same either way (ADR 0033).
    fn infer_spread(&mut self, base: &Expr, fields: &[(String, Expr)]) -> Ty {
        let base_ty = self.infer(base);
        let receiver = match &*self.u.head(&base_ty) {
            Ty::Var(var) if self.u.self_defs.contains_key(var) => Some(*var),
            _ => None,
        };
        let tail = match self.resolve_head(&base_ty) {
            Ty::Record(_) | Ty::Var(_) => {
                let tail = self.u.fresh_row();
                self.unify(&base_ty, &Ty::Record(tail.clone()), base.span);
                tail
            }
            other => {
                self.errors.push(GoatError::new(
                    base.span,
                    format!("`...` copies a record, but this is `{other}`"),
                ));
                // A fresh row here would be tied to nothing, so a binding of the copy would
                // quantify it, and a held equation could later bind it.
                Row::Empty
            }
        };
        let field_tys: Vec<(&str, (Ty, Ty), Span)> = fields
            .iter()
            .map(|(label, value)| {
                let flag = if is_method(value) { METHOD } else { PLAIN };
                (label.as_str(), (self.infer(value), flag), value.span)
            })
            .collect();
        // Resolved after the fields are inferred: reading `base.l` in a field
        // grows `base`'s row with `l`, which the override then updates.
        let copied = match &base.kind {
            ExprKind::Var { name, .. } => Copied::Named(name.clone()),
            _ => Copied::Anonymous,
        };
        let mut row = self.u.resolve_row(&tail);
        for (label, ty, span) in field_tys {
            row = self.override_field(row, label, ty, span, &copied);
        }
        let copy = Ty::Record(row);
        match receiver {
            Some(var)
                if self
                    .u
                    .self_defs
                    .get(&var)
                    .is_some_and(|def| self.u.resolve(def) == self.u.resolve(&copy)) =>
            {
                Ty::Var(var)
            }
            _ => copy,
        }
    }

    /// `row` with `label` set to a value of type `ty`, a method when `flag` is
    /// [`METHOD`]. An update keeps the field it replaces, flag included.
    fn override_field(
        &mut self,
        row: Row,
        label: &str,
        (ty, flag): (Ty, Ty),
        span: Span,
        copied: &Copied,
    ) -> Row {
        match self.u.resolve_row(&row) {
            Row::Extend {
                label: l,
                field,
                method,
                at,
                rest,
            } => {
                if l == label {
                    self.keep_field_type(label, &field, &ty, span, copied);
                    self.unify_method(label, &method, &flag, span);
                    Row::Extend {
                        label: l,
                        field,
                        method,
                        at,
                        rest,
                    }
                } else {
                    let rest = self.override_field(
                        Arc::unwrap_or_clone(rest),
                        label,
                        (ty, flag),
                        span,
                        copied,
                    );
                    Row::Extend {
                        label: l,
                        field,
                        method,
                        at,
                        rest: Arc::new(rest),
                    }
                }
            }
            Row::Maybe {
                label: l,
                pres,
                field,
                method,
                rest,
            } => {
                if l == label {
                    self.hold(label, pres, &field, &ty, &rest, span, copied);
                    self.unify_method(label, &method, &flag, span);
                    Row::Extend {
                        at: Default::default(),
                        label: l,
                        field: Arc::new(ty),
                        method,
                        rest,
                    }
                } else {
                    let rest = self.override_field(
                        Arc::unwrap_or_clone(rest),
                        label,
                        (ty, flag),
                        span,
                        copied,
                    );
                    Row::Maybe {
                        label: l,
                        pres,
                        field,
                        method,
                        rest: Arc::new(rest),
                    }
                }
            }
            Row::Empty => Row::Extend {
                at: Default::default(),
                label: label.to_string(),
                field: Arc::new(ty),
                method: Arc::new(flag),
                rest: Arc::new(Row::Empty),
            },
            Row::Var(v) => {
                let mut banned = self.u.lacks.get(&v).cloned().unwrap_or_default();
                if !banned.contains(label) {
                    let pres = self.u.fresh_id();
                    let rest = self.u.fresh_row();
                    let kinds = self.u.row_kinds.get(&v).copied().unwrap_or_default();
                    banned.insert(label.to_string());
                    self.u.lack(&rest, &banned);
                    if let Row::Var(r) = &rest {
                        self.u.store.set_row_kinds(*r, kinds);
                    }
                    let field = self.u.fresh();
                    self.hold(label, pres, &field, &ty, &rest, span, copied);
                    let maybe = Row::Maybe {
                        label: label.to_string(),
                        pres,
                        field: Arc::new(field),
                        method: Arc::new(flag.clone()),
                        rest: Arc::new(rest.clone()),
                    };
                    self.unify(&Ty::Record(Row::Var(v)), &Ty::Record(maybe), span);
                    return Row::Extend {
                        at: Default::default(),
                        label: label.to_string(),
                        field: Arc::new(ty),
                        method: Arc::new(flag),
                        rest: Arc::new(rest),
                    };
                }
                Row::Extend {
                    at: Default::default(),
                    label: label.to_string(),
                    field: Arc::new(ty),
                    method: Arc::new(flag),
                    rest: Arc::new(Row::Var(v)),
                }
            }
        }
    }

    /// A `...` override gives `label` a value of type `new` where the record
    /// already has it at `old`. A mismatch says so in the kid's terms when both
    /// types are known.
    fn keep_field_type(&mut self, label: &str, old: &Ty, new: &Ty, span: Span, copied: &Copied) {
        if matches!(copied, Copied::Instance) {
            return self.unify(old, new, span);
        }
        let (shown_old, shown_new) = (self.u.shown(old), self.u.shown(new));
        let before = self.errors.len();
        self.unify(old, new, span);
        let known = |ty: &Ty| {
            let mut vars = BTreeSet::new();
            ty.free_vars(&mut vars);
            vars.is_empty()
        };
        if self.errors.len() > before && known(&shown_old) && known(&shown_new) {
            self.errors.truncate(before);
            let (in_record, spread_of) = match copied {
                Copied::Named(name) => (format!("`{name}`"), name.as_str()),
                Copied::Anonymous | Copied::Instance => {
                    ("the record being copied".to_string(), "record")
                }
            };
            self.errors.push(GoatError::new(
                span,
                format!(
                    "`{label}` is a `{shown_old}` in {in_record}, and `{{...{spread_of}, {label}: …}}` keeps each field's type, so `{label}` can't become a `{shown_new}`. To keep the text too, give it its own field, like `{label}_text`."
                ),
            ));
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn hold(
        &mut self,
        label: &str,
        pres: TypeVar,
        field: &Ty,
        value: &Ty,
        rest: &Row,
        span: Span,
        copied: &Copied,
    ) {
        self.u.held.push(Held {
            label: label.to_string(),
            pres,
            field: field.clone(),
            value: value.clone(),
            rest: rest.clone(),
            span,
            copied: copied.clone(),
        });
    }

    /// Apply the held equations whose presence has settled present, drop the
    /// ones that settled absent, and decide absent each presence whose
    /// equations can never hold together. Repeats while that settles more.
    fn sweep_held(&mut self) {
        while !self.u.held.is_empty() {
            let mut open = Vec::new();
            let mut progressed = false;
            for mut h in std::mem::take(&mut self.u.held) {
                match self.u.resolve(&Ty::Var(h.pres)) {
                    present if present == PRESENT => {
                        progressed = true;
                        self.keep_field_type(&h.label, &h.field, &h.value, h.span, &h.copied);
                    }
                    absent if absent == ABSENT => progressed = true,
                    Ty::Var(q) => {
                        h.pres = q;
                        open.push(h);
                    }
                    _ => {}
                }
            }
            // Applying an equation can settle a presence already set aside in `open`; deciding
            // it absent then would bind it twice, so the next pass sorts it again first.
            if open
                .iter()
                .any(|h| self.u.resolve(&Ty::Var(h.pres)) != Ty::Var(h.pres))
            {
                self.u.held = open;
                continue;
            }
            progressed |= self.decide_clashing(&mut open);
            self.u.held = open;
            if !progressed {
                break;
            }
        }
    }

    /// Decide absent each presence in `open` whose equations clash: two of the
    /// types they equate can never be the same, so the entries can only be
    /// absent, which needs each rest to lack the label. The decided
    /// equations leave `open`.
    fn decide_clashing(&mut self, open: &mut Vec<Held>) -> bool {
        let mut groups: BTreeMap<TypeVar, Vec<usize>> = BTreeMap::new();
        for (at, h) in open.iter().enumerate() {
            groups.entry(h.pres).or_default().push(at);
        }
        let mut decided = Vec::new();
        for (pres, members) in groups {
            let items: Vec<&Ty> = members
                .iter()
                .flat_map(|&at| [&open[at].field, &open[at].value])
                .collect();
            let Some((a, b)) = self.clashing_pair(&items) else {
                continue;
            };
            let label = open[members[0]].label.clone();
            if !members
                .iter()
                .all(|&at| self.u.row_lacks(&open[at].rest, &open[at].label))
            {
                continue;
            }
            let (a, b) = (self.u.shown(&a), self.u.shown(&b));
            self.u.forced_absent.push(ForcedAbsent {
                label: label.clone(),
                span: open[members[0]].span,
                why: Forced::Clash { a, b },
            });
            self.u.bind_var(pres, ABSENT);
            decided.extend(members);
        }
        if decided.is_empty() {
            return false;
        }
        let mut at = 0;
        open.retain(|_| {
            let keep = !decided.contains(&at);
            at += 1;
            keep
        });
        true
    }

    /// Two of `items` that no substitution makes equal.
    fn clashing_pair(&self, items: &[&Ty]) -> Option<(Ty, Ty)> {
        for (i, a) in items.iter().enumerate() {
            for b in &items[i + 1..] {
                if self.u.fields_clash(a, b) {
                    return Some(((*a).clone(), (*b).clone()));
                }
            }
        }
        None
    }

    /// Decide what the held equations of presences still open mean at a
    /// binding that generalizes (ADR 0033, 2026-12-11 amendment). A presence
    /// the environment does not mention is first treated as possibly present:
    /// its equations are unified together, and the run fails if one cannot
    /// hold or applying them decides a presence absent, which would depend on
    /// the order they were applied in. When it fails, none of it is kept and
    /// every such presence is decided absent instead. The
    /// environment's own presences keep their equations for a later statement.
    fn decide_held(&mut self) {
        self.sweep_held();
        if self.u.held.is_empty() {
            return;
        }
        self.sync_env_vars();
        let held = std::mem::take(&mut self.u.held);
        let (kept, free): (Vec<Held>, Vec<Held>) =
            held.into_iter().partition(|h| self.env_mentions(h.pres));
        self.u.held = kept;
        if !free.is_empty() {
            self.decide_free(&free);
        }
        self.sweep_held();
    }

    /// Decide the held equations of presences this `let` frees: all present
    /// when the run that unifies them holds, else all absent. A failed run
    /// would leave its bindings behind, so the run is tried first on a copy of
    /// the part of the state it can reach ([`Self::reachable_unifier`]) and
    /// made for real only once it is known to hold. When the presences cannot
    /// all be absent the run is made for real at once, and its errors stand.
    fn decide_free(&mut self, free: &[Held]) {
        if self.cannot_fail(free) || !self.all_may_be_absent(free) || self.run_holds(free) {
            self.present_run(free);
        } else {
            self.decide_all_absent(free);
        }
    }

    /// Whether the present run of `free` cannot fail: each equation's field is
    /// an unconstrained variable that no value mentions and no other equation
    /// shares, so applying it only binds that variable. Checking more than a
    /// few equations costs more than trying the run, so a larger `let` is
    /// always tried.
    fn cannot_fail(&self, free: &[Held]) -> bool {
        const MOST: usize = 32;
        if free.len() > MOST {
            return false;
        }
        let mut fields = BTreeSet::new();
        let mut values = Vec::new();
        for h in free {
            let Ty::Var(field) = self.u.resolve(&h.field) else {
                return false;
            };
            let plain = self.u.kinds_of(&field).is_none() && !self.u.self_defs.contains_key(&field);
            if !plain || !fields.insert(field) {
                return false;
            }
            values.push(self.u.resolve(&h.value));
        }
        !values
            .iter()
            .any(|value| fields.iter().any(|&field| self.u.occurs_deep(field, value)))
    }

    /// The presences of `free` by the variable each still resolves to.
    fn open_groups<'a>(&self, free: &'a [Held]) -> BTreeMap<TypeVar, Vec<&'a Held>> {
        let mut groups: BTreeMap<TypeVar, Vec<&Held>> = BTreeMap::new();
        for h in free {
            if let Some(pres) = self.root_pres(h.pres) {
                groups.entry(pres).or_default().push(h);
            }
        }
        groups
    }

    /// Whether every presence of `free` may be decided absent: its sort allows
    /// `Bool` and each rest lacks the label.
    fn all_may_be_absent(&self, free: &[Held]) -> bool {
        self.open_groups(free).iter().all(|(&pres, members)| {
            self.u
                .kinds_of(&pres)
                .is_none_or(|kinds| kinds.allows(Leaf::Bool))
                && members.iter().all(|h| self.u.row_lacks(&h.rest, &h.label))
        })
    }

    /// Whether the present run of `free` holds, found on a copy of the state
    /// the run reaches: the real state is left as it was.
    fn run_holds(&mut self, free: &[Held]) -> bool {
        let before = self.errors.len();
        let mut trial = self.reachable_unifier(free);
        std::mem::swap(&mut self.u, &mut trial);
        let holds = self.present_run(free);
        std::mem::swap(&mut self.u, &mut trial);
        self.errors.truncate(before);
        holds
    }

    /// A unifier holding what the equations of `free` can read or change: the
    /// bindings, kinds, banned labels and receiver definitions of each variable
    /// they reach, through the bindings, and the equations still held for the
    /// presences they reach. Unification only visits such variables, so a run
    /// on it ends as it would on the whole state.
    fn reachable_unifier(&self, free: &[Held]) -> Unifier {
        let real = &self.u;
        let mut reached: BTreeSet<TypeVar> = BTreeSet::new();
        let mut todo: BTreeSet<TypeVar> = BTreeSet::new();
        let hold_vars = |h: &Held, out: &mut BTreeSet<TypeVar>| {
            out.insert(h.pres);
            h.field.free_vars(out);
            h.value.free_vars(out);
            h.rest.free_vars(out);
        };
        for h in free {
            hold_vars(h, &mut todo);
        }
        let mut kept: Vec<&Held> = Vec::new();
        let mut waiting: Vec<&Held> = real.held.iter().collect();
        loop {
            while let Some(var) = todo.pop_first() {
                if !reached.insert(var) {
                    continue;
                }
                if let Some(ty) = real.subst.get(&var).or_else(|| real.self_defs.get(&var)) {
                    ty.free_vars(&mut todo);
                }
                if let Some(row) = real.row_subst.get(&var) {
                    row.free_vars(&mut todo);
                }
            }
            let (now, later): (Vec<&Held>, Vec<&Held>) = waiting
                .into_iter()
                .partition(|h| matches!(real.resolve(&Ty::Var(h.pres)), Ty::Var(root) if reached.contains(&root)));
            waiting = later;
            if now.is_empty() {
                break;
            }
            for h in &now {
                hold_vars(h, &mut todo);
            }
            kept.extend(now);
        }
        let mut copy = Unifier::default();
        copy.store.skip_ids_to(real.store.next);
        copy.sort_site = real.sort_site;
        copy.held = kept.into_iter().cloned().collect();
        for &var in &reached {
            if let Some(ty) = real.subst.get(&var) {
                copy.store.bind_ty(var, ty.clone());
            }
            if let Some(row) = real.row_subst.get(&var) {
                copy.store.bind_row(var, row.clone());
            }
            if let Some(kinds) = real.kinds.get(&var) {
                copy.store.set_kinds(var, *kinds);
            }
            if let Some(kinds) = real.row_kinds.get(&var) {
                copy.store.set_row_kinds(var, *kinds);
            }
            if let Some(labels) = real.lacks.get(&var) {
                copy.store.ban_labels(var, labels.clone());
            }
            if let Some(ty) = real.self_defs.get(&var) {
                copy.store.define_self(var, ty.clone());
            }
        }
        copy
    }

    /// Unify the equations of the `free` presences together. It holds when no
    /// unification fails and no presence still open after the loop cuts
    /// (decided before any equation is applied) ends absent.
    fn present_run(&mut self, free: &[Held]) -> bool {
        let before = self.errors.len();
        self.cut_self_holding(free);
        self.cut_cycles(free);
        let open: BTreeSet<TypeVar> = free.iter().filter_map(|h| self.root_pres(h.pres)).collect();
        for h in free {
            if self.u.resolve(&Ty::Var(h.pres)) != ABSENT {
                self.keep_field_type(&h.label, &h.field, &h.value, h.span, &h.copied);
            }
        }
        self.errors.len() == before
            && open
                .iter()
                .all(|&pres| self.u.resolve(&Ty::Var(pres)) != ABSENT)
    }

    /// Decide every presence of `free` absent, naming two values of its
    /// equations that disagree for the message a later use of the field gets.
    fn decide_all_absent(&mut self, free: &[Held]) {
        for (pres, members) in self.open_groups(free) {
            let values: Vec<Ty> = members.iter().map(|h| self.u.resolve(&h.value)).collect();
            let why = match values.iter().find_map(|a| {
                values
                    .iter()
                    .find(|&b| b != a)
                    .map(|b| (self.u.shown(a), self.u.shown(b)))
            }) {
                Some((a, b)) => Forced::Clash { a, b },
                None => Forced::Cycle,
            };
            self.decide_absent(members[0], pres, why);
        }
    }

    /// Decide absent every entry that is an optional step on a loop the `free`
    /// equations close together, before any is applied, so the cut does not
    /// depend on the order they were held. The loop is read over the classes
    /// the equations and the substitution join: an entry's field is one with
    /// each value, a variable is one with what it is bound to, and a type
    /// steps into each variable it holds. A step through an entry still
    /// undecided is optional; cutting the optional steps of every loop lets
    /// the rest of the loop hold.
    fn cut_cycles(&mut self, free: &[Held]) {
        let open: Vec<&Held> = free
            .iter()
            .filter(|h| self.root_pres(h.pres).is_some())
            .collect();
        if open.is_empty() {
            return;
        }
        let mut graph = LoopGraph::default();
        let mut by_pres: BTreeMap<TypeVar, usize> = BTreeMap::new();
        for h in &open {
            let pres = self.root_pres(h.pres).expect("open entries are undecided");
            let field = self.loop_node(&mut graph, &h.field);
            let entry = *by_pres.entry(pres).or_insert(field);
            graph.join(entry, field);
            let value = self.loop_node(&mut graph, &h.value);
            graph.join(field, value);
        }
        while let Some(var) = graph.unexpanded.pop() {
            let at = graph.var(var);
            let Some(bound) = self.u.subst.get(&var).cloned() else {
                continue;
            };
            match &*bound {
                Ty::Var(next) => {
                    let next = graph.var(*next);
                    graph.join(at, next);
                }
                bound => self.loop_steps(&mut graph, at, bound, &mut Vec::new()),
            }
        }
        let cut = graph.optional_on_loops();
        for h in open {
            if let Some(pres) = self.root_pres(h.pres)
                && cut.contains(&pres)
                && self.u.row_lacks(&h.rest, &h.label)
            {
                self.decide_absent(h, pres, Forced::Cycle);
            }
        }
    }

    /// The node of `ty` in `graph`: its own when it is a variable (or a record that is only
    /// an open row variable), else a new
    /// one that steps into the variables it holds.
    fn loop_node(&self, graph: &mut LoopGraph, ty: &Ty) -> usize {
        match ty {
            Ty::Var(var) => return graph.var(*var),
            Ty::Record(Row::Var(var)) if !self.u.row_subst.contains_key(var) => {
                return graph.var(*var);
            }
            _ => {}
        }
        let at = graph.fresh();
        self.loop_steps(graph, at, ty, &mut Vec::new());
        at
    }

    /// Add a step from `from` to each variable `ty` holds, through the
    /// undecided entries on the way (`via`), outside the entries settled
    /// absent.
    fn loop_steps(&self, graph: &mut LoopGraph, from: usize, ty: &Ty, via: &mut Vec<TypeVar>) {
        match ty {
            Ty::Var(var) => graph.step(from, *var, via),
            Ty::Func(args, ret) => {
                for t in args.iter().chain([&**ret]) {
                    self.loop_steps(graph, from, t, via);
                }
            }
            Ty::Record(row) | Ty::Variant(row) => self.loop_row_steps(graph, from, row, via),
            Ty::Rec(_, body) => self.loop_steps(graph, from, body, via),
            _ => {}
        }
    }

    fn loop_row_steps(
        &self,
        graph: &mut LoopGraph,
        from: usize,
        row: &Row,
        via: &mut Vec<TypeVar>,
    ) {
        match row {
            Row::Empty => {}
            Row::Var(var) => match self.u.row_subst.get(var).cloned() {
                Some(bound) => self.loop_row_steps(graph, from, &bound, via),
                None => graph.step(from, *var, via),
            },
            Row::Extend { field, rest, .. } => {
                self.loop_steps(graph, from, field, via);
                self.loop_row_steps(graph, from, rest, via);
            }
            Row::Maybe {
                pres, field, rest, ..
            } => {
                match self.u.resolve(&Ty::Var(*pres)) {
                    Ty::Var(open) => {
                        via.push(open);
                        self.loop_steps(graph, from, field, via);
                        via.pop();
                    }
                    absent if absent == ABSENT => {}
                    _ => self.loop_steps(graph, from, field, via),
                }
                self.loop_row_steps(graph, from, rest, via);
            }
        }
    }

    /// The variable `pres` stands for, if it is still undecided.
    fn root_pres(&self, pres: TypeVar) -> Option<TypeVar> {
        match self.u.resolve(&Ty::Var(pres)) {
            Ty::Var(root) => Some(root),
            _ => None,
        }
    }

    /// Decide absent each entry of `free` whose types, its field and the
    /// values its equations give it, include a bare variable that another of
    /// them holds: present, the field would have to hold itself. Testing the
    /// types in pairs before any is applied keeps the decision the same in
    /// every statement order. The entry may be absent only when its rest
    /// lacks the label.
    fn cut_self_holding(&mut self, free: &[Held]) {
        let mut groups: BTreeMap<TypeVar, Vec<&Held>> = BTreeMap::new();
        for h in free {
            if let Some(pres) = self.root_pres(h.pres) {
                groups.entry(pres).or_default().push(h);
            }
        }
        for (pres, members) in groups {
            let mut items: Vec<Ty> = vec![self.u.resolve(&members[0].field)];
            items.extend(members.iter().map(|h| self.u.resolve(&h.value)));
            let holds_itself = items.iter().any(|a| {
                matches!(a, Ty::Var(var) if items
                    .iter()
                    .any(|b| b != a && self.u.occurs_deep(*var, b)))
            });
            if holds_itself && members.iter().all(|h| self.u.row_lacks(&h.rest, &h.label)) {
                self.decide_absent(members[0], pres, Forced::Cycle);
            }
        }
    }

    /// Decide `h`'s entry absent through `pres`, the undecided variable its presence resolves to.
    fn decide_absent(&mut self, h: &Held, pres: TypeVar, why: Forced) {
        self.u.forced_absent.push(ForcedAbsent {
            label: h.label.clone(),
            span: h.span,
            why,
        });
        envtrack::decide_absent(&mut self.u.store, pres);
    }

    /// `record` minus `labels`: the record must have each, and the result is
    /// the rest of its row.
    fn infer_restrict(&mut self, span: Span, record: &Expr, labels: &[String]) -> Ty {
        let record_ty = self.infer(record);
        let tail = self.u.fresh_row();
        let mut expected = tail.clone();
        for label in labels.iter().rev() {
            expected = Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: Arc::new(self.u.fresh()),
                method: Arc::new(self.u.fresh()),
                rest: Arc::new(expected),
            };
        }
        self.unify(&record_ty, &Ty::Record(expected), span);
        let banned = labels.iter().cloned().collect();
        if let Some(label) = self.u.lack(&tail, &banned) {
            self.report_hidden_label(span, &label);
        }
        Ty::Record(tail)
    }

    fn infer_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        else_branch: Option<&Expr>,
    ) -> Ty {
        let scrut_ty = self.infer(scrutinee);
        let is_variant = match self.resolve_head(&scrut_ty) {
            Ty::Variant(_) => true,
            Ty::Var(_) => {
                let open = Ty::Variant(self.u.fresh_row());
                self.unify(&scrut_ty, &open, scrutinee.span);
                true
            }
            other => {
                self.errors.push(GoatError::new(
                    scrutinee.span,
                    format!(
                        "`match` needs a value built from tags (like `Circle(5)`), but this is `{other}`"
                    ),
                ));
                false
            }
        };

        if is_variant
            && let Some(group) = arms.first().and_then(|arm| arm.pattern.group.as_ref())
            && !matches!(self.resolve_head(&scrut_ty), Ty::Variant(row) if row_shape(&row).1.is_none())
        {
            let binder = self.u.fresh_id();
            let args: Vec<TypeVar> = (0..group.params).map(|_| self.u.fresh_id()).collect();
            let whole = group.instantiate_with(binder, &args);
            self.unify(&scrut_ty, &whole, scrutinee.span);
        }

        let mut result: Option<(Ty, Span)> = None;
        let mut handled: Vec<&str> = Vec::new();
        for arm in arms {
            let pattern = &arm.pattern;
            self.matched.insert(pattern.tag.clone());
            let payload_ty = self.bind_payload(&pattern.payload);
            if is_variant {
                self.constrain_arm(
                    &scrut_ty,
                    pattern.span,
                    &pattern.tag,
                    payload_ty,
                    &mut handled,
                );
            }
            let body_ty = self.infer(&arm.body);
            for binder in pattern.payload.binders() {
                self.unbind_env(&binder.symbol);
            }
            self.join_branch(&mut result, body_ty, arm.body.span);
        }
        match else_branch {
            Some(else_expr) => {
                let else_ty = self.infer(else_expr);
                self.join_branch(&mut result, else_ty, else_expr.span);
            }
            None if is_variant => self.close_match(&scrut_ty, &handled, scrutinee.span),
            None => {}
        }
        result.map_or_else(|| self.u.fresh(), |(ty, _)| ty)
    }

    fn bind_binder(&mut self, symbol: Symbol, ty: &Ty) {
        self.bind_env(symbol, Scheme::mono(ty.clone()));
        self.binders.insert(symbol, ty.clone());
    }

    /// Type the binders of an arm's pattern, returning the payload type the
    /// arm expects.
    fn bind_payload(&mut self, payload: &PatternPayload) -> Ty {
        match payload {
            PatternPayload::None => Ty::Unit,
            PatternPayload::Whole(binder) => {
                let ty = self.u.fresh();
                self.bind_binder(binder.symbol, &ty);
                ty
            }
            PatternPayload::Fields(fields) => {
                let mut row = Row::Empty;
                for (label, binder) in fields.iter().rev() {
                    let ty = self.u.fresh();
                    self.bind_binder(binder.symbol, &ty);
                    row = Row::Extend {
                        at: Default::default(),
                        label: label.clone(),
                        field: Arc::new(ty),
                        method: Arc::new(self.u.fresh()),
                        rest: Arc::new(row),
                    };
                }
                Ty::Record(row)
            }
        }
    }

    /// Require the scrutinee to be able to carry `tag` with `payload_ty`.
    fn constrain_arm<'a>(
        &mut self,
        scrut_ty: &Ty,
        span: Span,
        tag: &'a str,
        payload_ty: Ty,
        handled: &mut Vec<&'a str>,
    ) {
        if handled.contains(&tag) {
            self.errors.push(GoatError::new(
                span,
                format!("this arm repeats `{tag}`; an earlier arm already handles it"),
            ));
            return;
        }
        handled.push(tag);
        let Ty::Variant(row) = self.resolve_head(scrut_ty) else {
            return;
        };
        let (tags, tail) = row_shape(&row);
        if tail.is_none() && !tags.iter().any(|t| t == tag) {
            self.errors.push(GoatError::new(
                span,
                format!(
                    "this arm matches `{tag}`, but the value is only ever {}",
                    tag_list(&tags, "or")
                ),
            ));
            return;
        }
        let expected = Ty::Variant(Row::Extend {
            at: Default::default(),
            label: tag.to_string(),
            field: Arc::new(payload_ty),
            method: Arc::new(PLAIN),
            rest: Arc::new(self.u.fresh_row()),
        });
        self.unify(scrut_ty, &expected, span);
    }

    /// A `match` with no `else` must cover every tag the scrutinee can be, and
    /// then the scrutinee can be no other.
    fn close_match(&mut self, scrut_ty: &Ty, handled: &[&str], span: Span) {
        let Ty::Variant(row) = self.resolve_head(scrut_ty) else {
            return;
        };
        let (tags, tail) = row_shape(&row);
        let missing: Vec<String> = tags
            .into_iter()
            .filter(|t| !handled.contains(&t.as_str()))
            .collect();
        if !missing.is_empty() {
            self.errors.push(GoatError::new(
                span,
                format!(
                    "`match` doesn't handle {}; add an arm for it or an `else`",
                    tag_list(&missing, "and")
                ),
            ));
        } else if let Some(var) = tail {
            self.u.store.bind_row(var, Rc::new(Row::Empty));
        }
    }

    /// Join a branch's type with the type of the branches before it.
    fn join_branch(&mut self, result: &mut Option<(Ty, Span)>, ty: Ty, span: Span) {
        match result {
            Some((first, first_span)) => {
                let joined = self.join([(first, *first_span), (&ty, span)], None, |this| {
                    this.unify(&ty, first, span)
                });
                if let Some(joined) = joined {
                    *first = joined;
                }
            }
            None => *result = Some((ty, span)),
        }
    }

    /// One warning per tag that is constructed but never named in a `match`
    /// arm: the usual sign of a misspelled tag.
    fn unused_tag_warnings(&self) -> Vec<GoatError> {
        let mut seen = HashSet::new();
        self.constructed
            .iter()
            .filter(|(name, span)| {
                !span.in_prelude() && !self.matched.contains(name) && seen.insert(name)
            })
            .map(|(name, span)| {
                GoatError::new(
                    *span,
                    format!("tag `{name}` is constructed but never matched anywhere"),
                )
            })
            .collect()
    }
}

/// `ty` with every part equal to the record type `receiver` replaced by the
/// variable `binder`.
fn abstract_receiver(ty: &Ty, receiver: &Ty, binder: TypeVar) -> Ty {
    if ty == receiver {
        Ty::Var(binder)
    } else {
        ty.map_children(&|part| abstract_receiver(part, receiver, binder))
    }
}

/// The classes a binding's held equations and the substitution join, and the
/// steps from each class into the variables its types hold.
#[derive(Default)]
struct LoopGraph {
    vars: BTreeMap<TypeVar, usize>,
    parent: Vec<usize>,
    steps: Vec<(usize, usize, Vec<TypeVar>)>,
    unexpanded: Vec<TypeVar>,
}

impl LoopGraph {
    fn fresh(&mut self) -> usize {
        self.parent.push(self.parent.len());
        self.parent.len() - 1
    }

    fn var(&mut self, var: TypeVar) -> usize {
        if let Some(&at) = self.vars.get(&var) {
            return at;
        }
        let at = self.fresh();
        self.vars.insert(var, at);
        self.unexpanded.push(var);
        at
    }

    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (
            group_root(&mut self.parent, a),
            group_root(&mut self.parent, b),
        );
        self.parent[a] = b;
    }

    fn step(&mut self, from: usize, to: TypeVar, via: &[TypeVar]) {
        let to = self.var(to);
        self.steps.push((from, to, via.to_vec()));
    }

    /// The undecided entries crossed by a step that lies on a loop.
    fn optional_on_loops(mut self) -> BTreeSet<TypeVar> {
        assert!(self.parent.len() < u32::MAX as usize);
        let steps = std::mem::take(&mut self.steps);
        let steps: Vec<(u32, u32, Vec<TypeVar>)> = steps
            .into_iter()
            .map(|(from, to, via)| {
                let from = group_root(&mut self.parent, from) as u32;
                let to = group_root(&mut self.parent, to) as u32;
                (from, to, via)
            })
            .collect();
        let mut graph: Vec<Vec<u32>> = vec![Vec::new(); self.parent.len()];
        for (from, to, _) in &steps {
            graph[*from as usize].push(*to);
        }
        let mut crossed: BTreeMap<(u32, u32), BTreeSet<TypeVar>> = BTreeMap::new();
        for (from, to, via) in steps.into_iter().filter(|(_, _, via)| !via.is_empty()) {
            crossed.entry((from, to)).or_default().extend(via);
        }
        crossed
            .into_iter()
            .filter(|&((from, to), _)| from == to || cycles::reaches(&graph, to, from))
            .flat_map(|(_, via)| via)
            .collect()
    }
}

/// `row` without its first `n` fields.
fn row_after(row: &Row, n: usize) -> Row {
    match row {
        Row::Extend { rest, .. } | Row::Maybe { rest, .. } if n > 0 => row_after(rest, n - 1),
        other => other.clone(),
    }
}

fn tag_list(tags: &[String], conjunction: &str) -> String {
    let quoted: Vec<String> = tags.iter().map(|t| format!("`{t}`")).collect();
    match quoted.as_slice() {
        [] => "nothing".to_string(),
        [only] => only.clone(),
        [init @ .., last] => format!("{} {conjunction} {last}", init.join(", ")),
    }
}

fn count(n: usize, noun: &str) -> String {
    format!("{n} {noun}{}", if n == 1 { "" } else { "s" })
}

/// Whether `ty` has an entry whose presence variable is in `vars`.
fn has_open_entry(ty: &Ty, vars: &BTreeSet<TypeVar>) -> bool {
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

/// The name of a foreign type held anywhere inside `ty`, outside any function.
fn foreign_inside(ty: &Ty) -> Option<String> {
    match ty {
        Ty::Foreign(_) => Some(ty.to_string()),
        Ty::Record(row) | Ty::Variant(row) => row.fields().find_map(foreign_inside),
        Ty::Rec(_, body) => foreign_inside(body),
        Ty::Func(..) | Ty::Var(_) | Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SPAN: Span = Span::new(0, 0);

    fn extend(label: &str, field: Ty, rest: Row) -> Row {
        Row::Extend {
            at: Default::default(),
            label: label.to_string(),
            field: Arc::new(field),
            method: Arc::new(PLAIN),
            rest: Arc::new(rest),
        }
    }

    /// `μbinder. [label: binder | tail]`
    fn chain(binder: TypeVar, label: &str, tail: Row) -> Ty {
        Ty::Rec(
            binder,
            Arc::new(Ty::Variant(extend(label, Ty::Var(binder), tail))),
        )
    }

    fn inferer() -> Inferer {
        inferer_at(1000)
    }

    fn inferer_at(next: TypeVar) -> Inferer {
        let mut inf = Inferer::default();
        inf.u.store.skip_ids_to(next);
        inf
    }

    #[test]
    fn resolve_leaves_a_variable_its_enclosing_binder_shadows() {
        let mut inf = inferer();
        inf.unify(&Ty::Var(7), &Ty::Str, SPAN);
        let shadowed = chain(7, "Link", Row::Empty);
        assert_eq!(inf.u.resolve(&shadowed), shadowed);
        let outside = Ty::func(vec![Ty::Var(7)], shadowed.clone());
        assert_eq!(
            inf.u.resolve(&outside),
            Ty::func(vec![Ty::Str], shadowed.clone())
        );
        let through = Ty::Rec(
            8,
            Arc::new(Ty::Variant(extend(
                "Cons",
                Ty::Record(extend("0", Ty::Var(7), Row::Empty)),
                extend("Link", Ty::Var(8), Row::Empty),
            ))),
        );
        let resolved = inf.u.resolve(&through);
        assert!(resolved.to_string().contains("String"), "{resolved}");
    }

    #[test]
    fn a_cycle_route_deeper_than_a_type_may_nest_is_left_out() {
        let mut ty = Ty::Var(1);
        for _ in 0..=MAX_UNFOLDED_DEPTH {
            ty = Ty::Func(vec![ty], Arc::new(Ty::Unit));
        }
        assert!(cycle_route(1, &ty).is_empty());
        let shallow = Ty::Func(vec![Ty::Var(1)], Arc::new(Ty::Unit));
        assert_eq!(cycle_route(1, &shallow), ["its argument"]);
    }

    #[test]
    fn running_out_of_type_variable_ids_is_a_spanned_resource_error() {
        let lowered = crate::lower::lower("id = program(x) do x done id(1)").unwrap();
        let mut inf = inferer_at(TypeVar::MAX - 3);
        inf.infer(&lowered.root);
        let spent: Vec<_> = inf
            .errors
            .iter()
            .filter(|e| e.message.starts_with("program too complex"))
            .collect();
        assert_eq!(spent.len(), 1, "{:?}", inf.errors);
        assert!(spent[0].span.end > spent[0].span.start);
    }

    #[test]
    fn type_variable_ids_stop_at_the_maximum_instead_of_wrapping() {
        let mut inf = inferer_at(TypeVar::MAX);
        assert_eq!(inf.u.fresh_id(), TypeVar::MAX);
        assert_eq!(inf.u.fresh_id(), TypeVar::MAX);
    }

    fn unify_ok(a: &Ty, b: &Ty) -> Inferer {
        let mut inf = inferer();
        inf.unify(a, b, SPAN);
        assert!(inf.errors.is_empty(), "{:?}", inf.errors);
        inf
    }

    #[test]
    fn recursive_types_that_unfold_to_each_other_unify() {
        let one = chain(100, "A", Row::Empty);
        let two = Ty::Rec(
            101,
            Arc::new(Ty::Variant(extend(
                "A",
                Ty::Variant(extend("A", Ty::Var(101), Row::Empty)),
                Row::Empty,
            ))),
        );
        unify_ok(&one, &two);
        unify_ok(&two, &one);
    }

    #[test]
    fn mutually_recursive_open_shapes_unify_and_share_their_tails() {
        let one = chain(100, "A", Row::Var(1));
        let two = Ty::Rec(
            101,
            Arc::new(Ty::Variant(extend(
                "A",
                Ty::Variant(extend("A", Ty::Var(101), Row::Var(2))),
                Row::Var(2),
            ))),
        );
        let inf = unify_ok(&one, &two);
        assert_eq!(
            inf.u.resolve_row(&Row::Var(1)),
            inf.u.resolve_row(&Row::Var(2))
        );
    }

    #[test]
    fn recursive_types_that_differ_are_an_error_not_a_loop() {
        let mut inf = inferer();
        inf.unify(
            &chain(100, "A", Row::Empty),
            &chain(101, "B", Row::Empty),
            SPAN,
        );
        assert!(!inf.errors.is_empty());

        let mut inf = inferer();
        let finite = Ty::Variant(extend(
            "A",
            Ty::Variant(extend("A", Ty::Int, Row::Empty)),
            Row::Empty,
        ));
        inf.unify(&chain(100, "A", Row::Empty), &finite, SPAN);
        assert!(!inf.errors.is_empty());
    }

    #[test]
    fn a_variable_bound_to_a_type_containing_it_under_a_tag_becomes_recursive() {
        let mut inf = inferer();
        let under_tag = Ty::Variant(extend("A", Ty::Var(1), Row::Empty));
        inf.unify(&Ty::Var(1), &under_tag, SPAN);
        assert!(inf.errors.is_empty());
        let resolved = inf.u.finish(&Ty::Var(1));
        let Ty::Rec(binder, body) = &resolved else {
            panic!("{resolved}");
        };
        assert_eq!(
            **body,
            Ty::Variant(extend("A", Ty::Var(*binder), Row::Empty))
        );
    }

    #[test]
    fn a_variable_bound_to_a_type_containing_it_outside_a_tag_is_an_error() {
        for ty in [
            Ty::func(vec![Ty::Var(1)], Ty::Int),
            Ty::Record(extend("a", Ty::Var(1), Row::Empty)),
            // one mention under a tag does not excuse another outside it
            Ty::Record(extend(
                "a",
                Ty::Var(1),
                extend(
                    "b",
                    Ty::Variant(extend("A", Ty::Var(1), Row::Empty)),
                    Row::Empty,
                ),
            )),
        ] {
            let mut inf = inferer();
            inf.unify(&Ty::Var(1), &ty, SPAN);
            assert_eq!(inf.errors.len(), 1, "{ty}");
            assert!(inf.errors[0].message.contains("contain itself"), "{ty}");
            assert!(!inf.u.subst.contains_key(&1));
        }
    }

    #[test]
    fn a_row_variable_mentioned_only_in_its_own_payload_becomes_recursive() {
        let mut inf = inferer();
        let row = extend("Link", Ty::Variant(Row::Var(1)), Row::Var(2));
        inf.u.unify_row(&Row::Var(1), &row, SPAN, RowKind::Variant);
        assert!(inf.errors.is_empty());
        let resolved = inf.u.finish(&Ty::Variant(Row::Var(1)));
        assert!(matches!(resolved, Ty::Rec(..)), "{resolved}");
    }

    #[test]
    fn an_error_reads_the_types_as_they_were_when_it_failed() {
        let record = Ty::Record(extend("x", Ty::Var(2), Row::Empty));
        let found = Ty::Func(vec![record, Ty::Var(2)], Arc::new(Ty::Unit));
        let expected = Ty::Func(vec![Ty::Int, Ty::Str], Arc::new(Ty::Unit));
        let mut inf = inferer();
        inf.unify(&found, &expected, SPAN);
        assert_eq!(inf.errors.len(), 1, "{:?}", inf.errors);
        assert!(inf.u.subst.contains_key(&2));
        assert!(
            !inf.errors[0].message.contains("Str"),
            "{}",
            inf.errors[0].message
        );
    }

    #[test]
    fn a_store_read_at_a_mark_ignores_later_and_replaced_bindings() {
        let mut inf = inferer();
        inf.u.store.bind_ty(1, Rc::new(Ty::Int));
        let mark = inf.u.mark();
        inf.u.store.bind_ty(2, Rc::new(Ty::Bool));
        // The table can replace a binding, though the store never does: this reads one back.
        inf.u.store.subst.insert(1, Rc::new(Ty::Str));
        inf.u.view(mark);
        assert_eq!(inf.u.resolve(&Ty::Var(1)), Ty::Int);
        assert_eq!(inf.u.resolve(&Ty::Var(2)), Ty::Var(2));
        inf.u.view_now();
        assert_eq!(inf.u.resolve(&Ty::Var(1)), Ty::Str);
        assert_eq!(inf.u.resolve(&Ty::Var(2)), Ty::Bool);
    }

    #[test]
    fn a_row_variable_that_is_its_own_tail_or_record_field_is_an_error() {
        for (kind, row) in [
            (RowKind::Variant, extend("A", Ty::Unit, Row::Var(1))),
            (
                RowKind::Record,
                extend("a", Ty::Record(Row::Var(1)), Row::Empty),
            ),
        ] {
            let mut inf = inferer();
            inf.u.unify_row(&Row::Var(1), &row, SPAN, kind);
            inf.settle_unified();
            assert_eq!(inf.errors.len(), 1);
            assert!(inf.errors[0].message.contains("contain itself"));
        }
    }

    #[test]
    fn instantiating_a_recursive_scheme_renames_its_binder() {
        let mut inf = inferer();
        let scheme = Scheme {
            vars: vec![7],
            ty: Ty::func(vec![chain(5, "A", Row::Var(7))], Ty::Var(7)),
        };
        let first = inf.instantiate(&scheme, None);
        let second = inf.instantiate(&scheme, None);
        let binder = |t: &Ty| match t {
            Ty::Func(args, _) => match &args[0] {
                Ty::Rec(b, body) => {
                    assert!(
                        matches!(&**body, Ty::Variant(Row::Extend { field, .. }) if **field == Ty::Var(*b))
                    );
                    *b
                }
                other => panic!("{other}"),
            },
            other => panic!("{other}"),
        };
        let (a, b) = (binder(&first), binder(&second));
        assert!(a != 5 && b != 5 && a != b);
    }

    #[test]
    fn resolving_substitutes_inside_a_recursive_body_only_for_free_variables() {
        let mut inf = inferer();
        inf.u.store.bind_ty(1, Rc::new(Ty::Int));
        let rec = Ty::Rec(
            5,
            Arc::new(Ty::Variant(extend(
                "A",
                Ty::Record(extend("0", Ty::Var(1), extend("1", Ty::Var(5), Row::Empty))),
                Row::Empty,
            ))),
        );
        let Ty::Rec(_, body) = inf.u.resolve(&rec) else {
            panic!("lost the binder");
        };
        assert_eq!(body.to_string(), "[A: {0: Number, 1: t5}]",);
    }

    /// `μbinder. [Empty, Link: {0: Number, 1: binder}]`
    fn list(binder: TypeVar) -> Ty {
        let link = Ty::Record(extend(
            "0",
            Ty::Int,
            extend("1", Ty::Var(binder), Row::Empty),
        ));
        Ty::Rec(
            binder,
            Arc::new(Ty::Variant(extend(
                "Empty",
                Ty::Unit,
                extend("Link", link, Row::Empty),
            ))),
        )
    }

    fn appendable(inf: &mut Inferer, ty: &Ty) -> Result<(), String> {
        inf.u
            .constrain(ty, Kinds::of(Kind::Appendable))
            .map_err(|v| v.message(ty, None))
    }

    #[test]
    fn strings_and_lists_are_appendable() {
        let mut inf = inferer();
        assert_eq!(appendable(&mut inf, &Ty::Str), Ok(()));
        assert_eq!(appendable(&mut inf, &list(100)), Ok(()));
        let open = Ty::Variant(extend("Empty", Ty::Unit, Row::Var(1)));
        assert_eq!(appendable(&mut inf, &open), Ok(()));
    }

    #[test]
    fn nothing_else_is_appendable_and_the_message_says_so() {
        let mut inf = inferer();
        assert_eq!(
            appendable(&mut inf, &Ty::Int),
            Err("`join` needs strings or lists, but this is `Number`".into())
        );
        assert_eq!(
            appendable(&mut inf, &Ty::Bool),
            Err("`join` needs strings or lists, but this is `Bool`".into())
        );
        assert_eq!(
            appendable(&mut inf, &Ty::Record(extend("x", Ty::Int, Row::Empty))),
            Err("`join` needs strings or lists, but this is `{x: Number}`".into())
        );
        let shape = Ty::Variant(extend("Circle", Ty::Int, Row::Empty));
        assert_eq!(
            appendable(&mut inf, &shape),
            Err("`join` needs strings or lists, but this is `[Circle: Number]`".into())
        );
        let func = Ty::func(vec![Ty::Int], Ty::Int);
        assert!(appendable(&mut inf, &func).is_err());
    }

    #[test]
    fn a_variable_is_checked_when_it_is_bound() {
        let mut inf = inferer();
        let v = inf.u.fresh();
        assert_eq!(appendable(&mut inf, &v), Ok(()));
        inf.unify(&v, &Ty::Str, SPAN);
        assert!(inf.errors.is_empty(), "{:?}", inf.errors);

        let w = inf.u.fresh();
        appendable(&mut inf, &w).unwrap();
        inf.unify(&w, &Ty::Int, SPAN);
        assert_eq!(
            inf.errors[0].message,
            "`join` needs strings or lists, but this is `Number`"
        );
    }

    #[test]
    fn two_constrained_variables_intersect_their_constraints() {
        let mut inf = inferer();
        let (a, b) = (inf.u.fresh(), inf.u.fresh());
        appendable(&mut inf, &a).unwrap();
        inf.u.constrain(&b, Kinds::of(Kind::Numeric)).unwrap();
        inf.unify(&a, &b, SPAN);
        assert_eq!(
            inf.errors[0].message,
            "this would have to be both a number and a string or list"
        );

        let mut inf = inferer();
        let (a, b) = (inf.u.fresh(), inf.u.fresh());
        inf.u.constrain(&a, Kinds::of(Kind::Eq)).unwrap();
        inf.u.constrain(&b, Kinds::of(Kind::Numeric)).unwrap();
        inf.unify(&a, &b, SPAN);
        inf.unify(&b, &Ty::Int, SPAN);
        assert!(inf.errors.is_empty(), "{:?}", inf.errors);
        let func = Ty::func(vec![Ty::Int], Ty::Int);
        let c = inf.u.fresh();
        inf.u.constrain(&c, Kinds::of(Kind::Eq)).unwrap();
        inf.unify(&c, &func, SPAN);
        assert_eq!(inf.errors[0].message, "can't compare functions");
    }

    #[test]
    fn an_open_list_row_refuses_a_tag_that_is_not_part_of_a_list() {
        let list_row = || Ty::Variant(extend("Empty", Ty::Unit, Row::Var(7)));
        let circle = Ty::Variant(extend("Circle", Ty::Int, Row::Var(8)));

        let mut inf = inferer();
        appendable(&mut inf, &list_row()).unwrap();
        inf.unify(&circle, &list_row(), SPAN);
        assert_eq!(
            inf.errors[0].message,
            "the tag `Circle` is not allowed here; the other side never has it"
        );

        let mut inf = inferer();
        appendable(&mut inf, &list_row()).unwrap();
        inf.unify(&list_row(), &circle, SPAN);
        assert_eq!(
            inf.errors[0].message,
            "`join` needs strings or lists, but this is `[Circle: Number | t1001]`"
        );
    }

    #[test]
    fn a_row_variable_hands_its_constraint_to_the_fields_it_gains() {
        let mut inf = inferer();
        let record = Ty::Record(extend("x", Ty::Int, Row::Var(7)));
        inf.u.constrain(&record, Kinds::of(Kind::Numeric)).unwrap();
        let grown = Ty::Record(extend("y", Ty::Bool, Row::Var(8)));
        inf.unify(&record, &grown, SPAN);
        assert_eq!(
            inf.errors[0].message,
            "arithmetic needs numbers or records of numbers, but this is `{y: Bool | t1001}`"
        );
    }

    /// `v_n = (v_{n-1}, v_{n-1})`: a type of 2^n terms that is n nodes as a
    /// graph.
    fn doubled(inf: &mut Inferer, depth: TypeVar) -> Ty {
        for var in 1..=depth {
            if inf.u.store.bound_ty(&var).is_some() {
                continue;
            }
            let below = Ty::Var(var - 1);
            inf.u
                .store
                .bind_ty(var, Rc::new(Ty::Func(vec![below.clone()], Arc::new(below))));
        }
        Ty::Var(depth)
    }

    #[test]
    fn types_are_send_and_sync() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<Ty>();
        assert_send_sync::<Row>();
    }

    #[test]
    fn measuring_a_type_follows_variables_once_however_often_they_are_mentioned() {
        let mut inf = inferer();
        let small = doubled(&mut inf, 12);
        let huge = doubled(&mut inf, 60);
        assert!(inf.u.within_unfold_budget(&small));
        assert!(!inf.u.within_unfold_budget(&huge));
        assert!(!inf.u.within_term_budget(&small));
    }

    #[test]
    fn finished_types_share_what_was_measured_without_changing_the_verdict() {
        let mut inf = inferer();
        let small = doubled(&mut inf, 12);
        let huge = doubled(&mut inf, 60);
        for _ in 0..2 {
            assert!(inf.u.within_finished_budget(&small));
            assert!(!inf.u.within_finished_budget(&huge));
            assert!(inf.u.within_finished_budget(&small));
        }
    }

    #[test]
    fn the_occurs_check_searches_a_shared_part_once() {
        let mut inf = inferer();
        let huge = doubled(&mut inf, 60);
        assert!(!inf.u.occurs_deep(999, &huge));
        inf.u.store.bind_ty(0, Rc::new(Ty::Var(999)));
        assert!(inf.u.occurs_deep(999, &huge));
    }

    #[test]
    fn resolving_keeps_the_parts_the_substitution_leaves_alone() {
        let mut inf = inferer();
        let receiver = Arc::new(Ty::Record(extend("n", Ty::Int, Row::Empty)));
        let before = Ty::Func(vec![Ty::Var(1)], Arc::clone(&receiver));
        inf.u.store.bind_ty(1, Rc::new(Ty::Bool));
        let Ty::Func(args, after) = inf.u.resolve(&Ty::Func(
            vec![Ty::Var(1)],
            Arc::new(Ty::Record(extend("m", before, Row::Empty))),
        )) else {
            panic!("a function resolves to a function");
        };
        assert_eq!(args, [Ty::Bool]);
        let Ty::Record(Row::Extend { field, .. }) = &*after else {
            panic!("the result stays a record");
        };
        let Ty::Func(_, kept) = &**field else {
            panic!("the field stays a function");
        };
        assert!(Arc::ptr_eq(kept, &receiver));
    }

    #[test]
    fn a_variable_resolves_afresh_after_it_is_bound_further() {
        let mut inf = inferer();
        inf.u
            .store
            .bind_ty(1, Rc::new(Ty::Func(vec![Ty::Var(2)], Arc::new(Ty::Int))));
        assert_eq!(
            inf.u.resolve(&Ty::Var(1)),
            Ty::Func(vec![Ty::Var(2)], Arc::new(Ty::Int))
        );
        inf.u.store.bind_ty(2, Rc::new(Ty::Str));
        assert_eq!(
            inf.u.resolve(&Ty::Var(1)),
            Ty::Func(vec![Ty::Str], Arc::new(Ty::Int))
        );
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn occurs_finds_its_own_variable() {
        let var: TypeVar = kani::any();
        assert!(occurs(var, &Ty::Var(var)));
        assert!(occurs_row(var, &Row::Var(var)));
        let other: TypeVar = kani::any();
        kani::assume(other != var);
        assert!(!occurs(var, &Ty::Var(other)));
        assert!(!occurs_row(var, &Row::Empty));
    }

    #[kani::proof]
    fn occurs_ignores_closed_leaves() {
        let var: TypeVar = kani::any();
        for ty in [Ty::Int, Ty::Str, Ty::Bool, Ty::Unit] {
            assert!(!occurs(var, &ty));
        }
    }
}
