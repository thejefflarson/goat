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
//! itself stays acyclic, so [`Inferer::resolve`] terminates structurally;
//! unification of two recursive types terminates through the assumed-equal set
//! on [`Inferer::unify_ty`].

use crate::captures::for_each_node;
use crate::error::{ErrorKind, GoatError, Label};
use crate::flow::{self, Edge, End, Scalar};
use crate::hir::{
    BinOp, Builtin, ContractBinding, Expr, ExprId, ExprKind, Interactive, MatchArm, PatternPayload,
    Span, Symbol,
};
use crate::kinds::{Kind, Kinds, Offender, Violation, is_list_tag};
use crate::lower::{DotCall, SELF_NAME, Take};
use crate::ty::{self, ABSENT, Group, METHOD, PLAIN, PRESENT, Row, Scheme, Ty, TypeVar};
use crate::vocab::{Vocab, list};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::Deref;
use std::rc::Rc;
use std::sync::Arc;

const FLOAT_FOR_INT: &str =
    "this is a `Float`, but an `Int` is needed here; use `round`, `floor` or `truncate`";

/// Most type terms (constructors, fields, variables) one expression's type may
/// hold. Composing generic functions with themselves doubles a type at every
/// level, and inference over a type that large is slower than quadratic, so a
/// crafted program would hang the checker; no hand-written type comes close.
/// A record literal's methods each hold the whole receiver type, so a literal
/// of n methods has a type of about n² terms, and the limit leaves room for
/// about thirty of them.
const MAX_TYPE_TERMS: usize = 8192;

/// How deep a type may nest, rows included: a row nests one level per field.
/// The checker recurses as deep as the type does, so this, not the number of
/// terms, keeps a type from overflowing the stack.
const MAX_TYPE_DEPTH: usize = 384;

/// A hash map for keys that are small integers or addresses, where the default
/// hasher's resistance to crafted keys buys nothing and costs a lookup most of
/// its time.
type IdMap<K, V> = HashMap<K, V, BuildHasherDefault<IdHasher>>;

#[derive(Default)]
struct IdHasher(u64);

/// A hasher that folds every write into its state, for hashing a structure
/// piece by piece at a fraction of the default hasher's cost per piece.
#[derive(Default)]
struct FoldHasher(u64);

impl Hasher for FoldHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.write_u64(u64::from(*byte));
        }
    }

    fn write_u64(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    fn write_u32(&mut self, word: u32) {
        self.write_u64(u64::from(word));
    }

    fn write_usize(&mut self, word: usize) {
        self.write_u64(word as u64);
    }
}

impl Hasher for IdHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x100_0000_01b3);
        }
    }

    fn write_u32(&mut self, id: u32) {
        self.write_u64(u64::from(id));
    }

    fn write_usize(&mut self, id: usize) {
        self.write_u64(id as u64);
    }

    fn write_u64(&mut self, id: u64) {
        self.0 = id.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(26);
    }
}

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
    /// Diagnostics that do not stop compilation.
    pub warnings: Vec<GoatError>,
    /// The named groups, which call their types by name in [`Typed::show`].
    pub groups: Vec<Arc<Group>>,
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
        .kinds
        .iter()
        .filter(|(_, kinds)| kinds.is_scalar())
        .map(|(var, _)| *var)
        .collect();
    let typed = Typed {
        root_ty,
        node_types,
        schemes,
        binder_types,
        number_vars,
        warnings,
        groups: Vec::new(),
    };
    (typed, inf.errors)
}

/// What an occurs check has already searched, which holds no match: a
/// variable or a shared recursive body is searched once however often it is
/// mentioned.
#[derive(Default)]
struct Seen {
    vars: HashSet<TypeVar>,
    row_vars: HashSet<TypeVar>,
    bodies: HashSet<*const Ty>,
}

/// Types and rows resolved since the substitution last changed.
#[derive(Default)]
struct Resolved {
    epoch: u64,
    vars: IdMap<TypeVar, Ty>,
    rows: IdMap<TypeVar, Row>,
}

/// A position on a store's trail: the number of bindings made so far.
type Trail = u32;

/// Where both substitutions stood at one moment.
#[derive(Clone, Copy)]
struct Mark {
    tys: Trail,
    rows: Trail,
}

/// A substitution that remembers which variables were bound since
/// [`Inferer::sync_env_vars`] last looked. Each binding records its trail
/// position and none is deleted, so the store can be read as it stood at an
/// earlier [`Mark`].
struct Bindings<T> {
    map: IdMap<TypeVar, (Trail, Rc<T>)>,
    /// The bindings a later one replaced, oldest first. A bound variable is
    /// rebound only where a presence already tied to another variable is
    /// settled.
    superseded: IdMap<TypeVar, Vec<(Trail, Rc<T>)>>,
    newly_bound: Vec<TypeVar>,
    epoch: u64,
    trail: Trail,
    /// Bindings at this trail position or later read as absent.
    horizon: Trail,
}

impl<T> Default for Bindings<T> {
    fn default() -> Self {
        Bindings {
            map: IdMap::default(),
            superseded: IdMap::default(),
            newly_bound: Vec::new(),
            epoch: 0,
            trail: 0,
            horizon: Trail::MAX,
        }
    }
}

impl<T> Bindings<T> {
    fn get(&self, var: &TypeVar) -> Option<&Rc<T>> {
        let (at, bound) = self.map.get(var)?;
        if *at < self.horizon {
            return Some(bound);
        }
        self.superseded
            .get(var)?
            .iter()
            .rev()
            .find(|(at, _)| *at < self.horizon)
            .map(|(_, bound)| bound)
    }

    fn contains_key(&self, var: &TypeVar) -> bool {
        self.get(var).is_some()
    }

    fn insert(&mut self, var: TypeVar, bound: Rc<T>) {
        self.epoch += 1;
        self.newly_bound.push(var);
        if let Some(old) = self.map.insert(var, (self.trail, bound)) {
            self.superseded.entry(var).or_default().push(old);
        }
        self.trail += 1;
    }

    /// Read the store as it stood at trail position `at`, or as it is now for
    /// [`Trail::MAX`]. The epoch moves so resolutions cached under another
    /// view are dropped.
    fn view(&mut self, at: Trail) {
        self.epoch += 1;
        self.horizon = at;
    }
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

/// A unification failure as data. The message is written after unifying has
/// gone on, by reading the substitutions as they stood at `mark`.
struct UnifyError {
    span: Span,
    mark: Mark,
    /// The variables of the shown types that are numbers at the mark.
    numbers: BTreeSet<TypeVar>,
    failure: UnifyFailure,
}

enum UnifyFailure {
    TooComplex,
    Cycle {
        var: TypeVar,
        ty: Ty,
    },
    RowCycle(RowKind),
    /// A number met a type that is not one. `found_is_number` says which side
    /// of the message the number is on.
    NotNumber {
        ty: Ty,
        found_is_number: bool,
    },
    Violation {
        violation: Violation,
        whole: Ty,
    },
    Arity {
        a: Ty,
        b: Ty,
    },
    Mismatch {
        a: Ty,
        b: Ty,
    },
    HiddenLabel {
        label: String,
        forced: Option<usize>,
    },
    Unexpected {
        kind: RowKind,
        label: String,
        rows: [Row; 2],
    },
    Missing {
        kind: RowKind,
        label: String,
        rows: [Row; 2],
    },
    Presence,
    MethodFlag {
        label: String,
    },
}

/// A scalar `producer` that a `slot` must accept, `Int` widening to `Float`.
struct Flow {
    producer: Ty,
    slot: Ty,
    span: Span,
}

/// A field taken as absent because its type can never meet a constraint (a
/// function in a record that is compared), with the error that constraint
/// would have raised had the field been present.
struct ForcedAbsent {
    label: String,
    span: Span,
    message: String,
}

/// A spread onto a record whose field is not known to be there: when the
/// presence `pres` of the open entry settles present, the entry's own field
/// type `field` must equal the type `value` the spread wrote; when it settles
/// absent the equation is dropped (ADR 0033).
#[derive(Clone)]
struct Held {
    label: String,
    pres: TypeVar,
    field: Ty,
    value: Ty,
    rest: Row,
    span: Span,
    copied: Copied,
}

/// What a scheme brings to each use besides its type.
struct Carried {
    held: Vec<Held>,
    reheld: bool,
}

#[derive(Default)]
struct Inferer {
    next: TypeVar,
    ids_spent: bool,
    subst: Bindings<Ty>,
    row_subst: Bindings<Row>,
    resolved: RefCell<Resolved>,
    /// The final shape of each variable's type, once inference is over and
    /// the substitution no longer changes: a receiver mentioned at every
    /// method is finished once and shared.
    finished: RefCell<IdMap<TypeVar, Option<Ty>>>,
    /// Sizes measured while finishing, kept across types for the same reason:
    /// a large `μ` mentioned by many nodes is measured once.
    finished_sizes: RefCell<Sizes>,
    /// The `Rec` binders [`Inferer::resolve`] is inside, whose variables the
    /// substitution must not touch.
    shadowed: RefCell<Vec<TypeVar>>,
    env: HashMap<Symbol, Scheme>,
    /// The `env` symbols whose types may still mention a variable that is
    /// neither quantified nor bound, other than those in `lone_vars`, and that
    /// [`Inferer::sync_env_vars`] has not indexed yet. It drops a symbol once
    /// its type is closed, which it stays.
    open_env: HashSet<Symbol>,
    /// The variables each indexed open symbol's resolved type mentions,
    /// quantified ones included, as of the last sync.
    open_vars: HashMap<Symbol, Vec<TypeVar>>,
    /// The inverse of `open_vars`: the open symbols mentioning each variable.
    /// Generalizing asks about a handful of variables, so it looks them up
    /// here instead of collecting the whole environment's variables, which
    /// costs the environment's size at every binding.
    var_users: HashMap<TypeVar, HashSet<Symbol>>,
    /// The `env` symbols whose type is exactly one unbound variable, by that
    /// variable. Such a symbol adds only its variable to the environment's, so
    /// generalizing looks the variable up instead of scanning the symbol.
    lone_vars: HashMap<TypeVar, HashSet<Symbol>>,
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
    /// The receiver variable of each record literal whose methods are being
    /// inferred, with the record it stands for: the literal's fields as
    /// variables, plus a row for whatever a later extension adds. The variable
    /// is never bound until the literal is done, so a method that calls a
    /// sibling through `self` mentions it without cycling through its own
    /// type; unifying it unifies its record instead.
    self_defs: IdMap<TypeVar, Rc<Ty>>,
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
    /// Pairs of types [`Inferer::unify_ty`] is already unifying or has unified,
    /// within one top-level [`Inferer::unify`].
    assumed: Assumed,
    /// Knots tied within the current top-level unify; see [`MAX_KNOTS_PER_UNIFY`].
    knots_tied: usize,
    /// Whether the current top-level unify already reported a spent budget.
    too_complex: bool,
    /// Row variables that must never gain these labels: `{x, ...rest} = m`
    /// takes only the front `x` out of `m`, so a second `x` behind it (left by a
    /// `...` override) would resurface in `rest`, while the runtime layout
    /// keeps one `x` per record.
    lacks: HashMap<TypeVar, BTreeSet<String>>,
    /// The operator and place of the constraint being applied, so a field it
    /// decides is absent can say why when a later use needs it.
    sort_site: Option<(Span, Option<&'static str>)>,
    /// Fields decided absent because their type can never meet a constraint.
    forced_absent: Vec<ForcedAbsent>,
    /// The equations spreads onto open entries hold until the entry's presence
    /// settles.
    held: Vec<Held>,
    /// The equations and open entries each generalized binding hands to its
    /// uses.
    carried: HashMap<Symbol, Carried>,
    /// The constraints each unbound type variable must satisfy once it is
    /// bound. Binding a variable checks them against its type and hands them
    /// on to the variables inside it.
    kinds: IdMap<TypeVar, Kinds>,
    /// The same for row variables: every field a row gains must satisfy them.
    row_kinds: IdMap<TypeVar, Kinds>,
    errors: Vec<GoatError>,
    /// Unification failures raised and not yet written as `errors`.
    unify_errors: Vec<UnifyError>,
    /// Whether a top-level unify is running, which writes its own failures
    /// when it is done.
    unifying: bool,
    /// The span of the expression being inferred, which a variable created now
    /// takes as its origin.
    cursor: Option<Span>,
    /// Where each variable was created, for the label a failed call carries.
    /// Instantiating a scheme copies its variables' origins, so a type that
    /// came from a helper still points into the helper.
    origins: IdMap<TypeVar, Span>,
    /// The call whose arguments are being unified, the only place an error
    /// borrows an origin. An origin inside the call adds nothing.
    call: Option<Span>,
}

/// How much of a type [`Assumed`] hashes. A pair is found again by equality,
/// so this only spreads the pairs over buckets.
const FINGERPRINT_DEPTH: usize = 8;

/// The pairs of types [`Inferer::unify_ty`] is already unifying or has
/// unified, within one top-level [`Inferer::unify`]. Pairs are kept as they are
/// met, not resolved, so binding a variable inside one does not make it a new
/// pair, and a pair is found by its hash without copying it.
#[derive(Default)]
struct Assumed {
    buckets: HashMap<u64, Vec<(Ty, Ty)>>,
    len: usize,
}

impl Assumed {
    /// Record the pair, and whether it was new.
    fn insert(&mut self, a: &Ty, b: &Ty) -> bool {
        let mut hasher = FoldHasher::default();
        a.fingerprint(&mut hasher, FINGERPRINT_DEPTH);
        b.fingerprint(&mut hasher, FINGERPRINT_DEPTH);
        let bucket = self.buckets.entry(hasher.finish()).or_default();
        if bucket.iter().any(|(x, y)| x == a && y == b) {
            return false;
        }
        bucket.push((a.clone(), b.clone()));
        self.len += 1;
        true
    }

    fn clear(&mut self) {
        self.buckets.clear();
        self.len = 0;
    }
}

/// A type seen through the substitution: borrowed when nothing was bound, or
/// the shared type a variable is bound to.
enum Head<'a> {
    Borrowed(&'a Ty),
    Shared(Rc<Ty>),
}

impl Deref for Head<'_> {
    type Target = Ty;
    fn deref(&self) -> &Ty {
        match self {
            Head::Borrowed(ty) => ty,
            Head::Shared(ty) => ty,
        }
    }
}

/// A budget ran out, and the error is reported.
struct Spent;

/// How [`Inferer::unify_row`] sees past the front of a row.
enum Peel<'r> {
    Done,
    Bound(Rc<Row>),
    Rest(&'r Row),
    /// A field known present, as a plain field, the rest left unresolved:
    /// resolving the whole row here would walk it with no budget.
    Present(Row),
}

/// Whether two types have different heads, so no substitution makes them
/// equal. A variable, a recursive type and a variant never clash by head.
fn heads_clash(a: &Ty, b: &Ty) -> bool {
    fn code(ty: &Ty) -> Option<u8> {
        match ty {
            Ty::Int => Some(0),
            Ty::Float => Some(1),
            Ty::Bool => Some(2),
            Ty::Unit => Some(3),
            Ty::Str => Some(4),
            Ty::Func(..) => Some(5),
            Ty::Record(_) => Some(6),
            Ty::Var(_) | Ty::Variant(_) | Ty::Rec(..) => None,
        }
    }
    matches!((code(a), code(b)), (Some(x), Some(y)) if x != y)
}

/// `row`'s first field when it is `label`: whether it is there (a presence),
/// its type, its method flag, and the rest of the row.
fn front<'r>(row: &'r Row, label: &str) -> Option<(Ty, &'r Ty, &'r Ty, &'r Row)> {
    match row {
        Row::Extend {
            label: l,
            field,
            method,
            rest,
            ..
        } if l == label => Some((PRESENT, field, method, rest)),
        Row::Maybe {
            label: l,
            pres,
            field,
            method,
            rest,
        } if l == label => Some((Ty::Var(*pres), field, method, rest)),
        _ => None,
    }
}

/// Where `row`'s first field, if it is `label`, was written.
fn origin_at(row: &Row, label: &str) -> Option<Span> {
    match row {
        Row::Extend { label: l, at, .. } if l == label => at.0,
        _ => None,
    }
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

/// Knots one top-level unify may tie. Each knot mints fresh binders, so the
/// assumed-equal set (see [`Inferer::unify_ty`]) cannot bound a unify that
/// keeps tying new ones; this does.
const MAX_KNOTS_PER_UNIFY: usize = 16;

/// Terms a type may have while unification unfolds it or binds a variable to
/// it. Unfolding copies the whole `μ` into its body, so mismatched recursive
/// types can double at every step.
const MAX_UNFOLDED_TERMS: usize = 4 * MAX_TYPE_TERMS;

/// The same for how deep the type nests.
const MAX_UNFOLDED_DEPTH: usize = 4 * MAX_TYPE_DEPTH;

/// How large a type may be: terms to count, and levels to descend.
struct Budget {
    terms: usize,
    levels: usize,
}

impl Budget {
    fn for_type() -> Budget {
        Budget {
            terms: MAX_TYPE_TERMS,
            levels: MAX_TYPE_DEPTH,
        }
    }

    fn for_unfolding() -> Budget {
        Budget {
            terms: MAX_UNFOLDED_TERMS,
            levels: MAX_UNFOLDED_DEPTH,
        }
    }
}

/// Measures a type with its variables followed through the substitution, as
/// the terms it has and the levels it nests, giving up past a [`Budget`]. A
/// large type a variable stands for is measured once however often it is
/// mentioned, since the substitution does not change during the walk, so a
/// record whose receiver appears at every method costs its size as a graph,
/// not as the tree it unfolds to.
struct Extent<'a> {
    inf: &'a Inferer,
    budget: &'a Budget,
    sizes: Sizes,
}

/// What an [`Extent`] has measured: the large types variables and `Rec` bodies
/// stand for. It is valid only while the substitution does not change.
#[derive(Default)]
struct Sizes {
    vars: IdMap<TypeVar, Size>,
    row_vars: IdMap<TypeVar, Size>,
    bodies: IdMap<*const Ty, Size>,
}

/// A measured type: its terms and the levels below its head.
#[derive(Clone, Copy)]
struct Size {
    terms: usize,
    height: usize,
}

/// Types smaller than this are measured again at each mention: remembering
/// one costs more than walking it.
const WORTH_REMEMBERING: usize = 24;

impl Size {
    const LEAF: Size = Size {
        terms: 1,
        height: 0,
    };

    /// This type with `child` below it.
    fn over(&mut self, child: Size) {
        self.terms += child.terms;
        self.height = self.height.max(child.height + 1);
    }
}

impl<'a> Extent<'a> {
    fn new(inf: &'a Inferer, budget: &'a Budget, sizes: Sizes) -> Self {
        Extent { inf, budget, sizes }
    }

    fn within(&self, size: Size, depth: usize) -> Option<Size> {
        (size.terms <= self.budget.terms && depth + size.height <= self.budget.levels)
            .then_some(size)
    }

    fn ty(&mut self, ty: &Ty, depth: usize) -> Option<Size> {
        (depth <= self.budget.levels).then_some(())?;
        let mut size = Size::LEAF;
        match ty {
            Ty::Var(v) => {
                if let Some(bound) = self.inf.subst.get(v) {
                    let below = match self.sizes.vars.get(v) {
                        Some(&known) => known,
                        None => {
                            let below = self.ty(bound, depth + 1)?;
                            if below.terms >= WORTH_REMEMBERING {
                                self.sizes.vars.insert(*v, below);
                            }
                            below
                        }
                    };
                    size.over(below);
                }
            }
            Ty::Func(args, ret) => {
                for part in args.iter().chain(std::iter::once(&**ret)) {
                    size.over(self.ty(part, depth + 1)?);
                }
            }
            Ty::Record(row) | Ty::Variant(row) => size.over(self.row(row, depth + 1)?),
            Ty::Rec(_, body) => {
                let key = Arc::as_ptr(body);
                let below = match self.sizes.bodies.get(&key) {
                    Some(&known) => known,
                    None => {
                        let below = self.ty(body, depth + 1)?;
                        if below.terms >= WORTH_REMEMBERING {
                            self.sizes.bodies.insert(key, below);
                        }
                        below
                    }
                };
                size.over(below);
            }
            Ty::Int | Ty::Float | Ty::Str | Ty::Bool | Ty::Unit => {}
        }
        self.within(size, depth)
    }

    fn row(&mut self, row: &Row, depth: usize) -> Option<Size> {
        (depth <= self.budget.levels).then_some(())?;
        let mut size = Size::LEAF;
        match row {
            Row::Var(v) => {
                if let Some(bound) = self.inf.row_subst.get(v) {
                    let below = match self.sizes.row_vars.get(v) {
                        Some(&known) => known,
                        None => {
                            let below = self.row(bound, depth + 1)?;
                            if below.terms >= WORTH_REMEMBERING {
                                self.sizes.row_vars.insert(*v, below);
                            }
                            below
                        }
                    };
                    size.over(below);
                }
            }
            Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } => {
                size.over(self.ty(field, depth + 1)?);
                size.over(self.row(rest, depth + 1)?);
            }
            Row::Empty => {}
        }
        self.within(size, depth)
    }
}

/// Distinct pairs of recursive types one top-level unify may compare. Growing
/// an open row while unfolding can mint a new pair at every step.
const MAX_UNFOLDINGS_PER_UNIFY: usize = 256;

/// Which table of constraints a variable's lives in.
#[derive(Clone, Copy)]
enum KindMap {
    Ty,
    Row,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RowKind {
    Record,
    Variant,
}

/// What a cycle-closing substitution replaces: a type variable, or every
/// record or variant type whose row is exactly this one (a row variable,
/// possibly behind a prefix of labels).
#[derive(Clone, PartialEq, Eq)]
enum Hole {
    Ty(TypeVar),
    Mention(RowKind, Row),
}

impl RowKind {
    fn noun(self) -> &'static str {
        match self {
            RowKind::Record => "record",
            RowKind::Variant => "variant",
        }
    }

    fn wrap(self, row: Row) -> Ty {
        match self {
            RowKind::Record => Ty::Record(row),
            RowKind::Variant => Ty::Variant(row),
        }
    }
}

impl Inferer {
    /// Ids stop at `TypeVar::MAX`, where `ids_spent` is raised once and every
    /// later variable aliases it; the caller reports that before codegen could
    /// see an unsound type.
    fn fresh_id(&mut self) -> TypeVar {
        let v = self.next;
        if v == TypeVar::MAX - 1 {
            self.ids_spent = true;
        }
        self.next = v.saturating_add(1);
        if let Some(span) = self.cursor
            && !span.in_prelude()
        {
            self.origins.insert(v, span);
        }
        v
    }

    fn report_spent_ids(&mut self, span: Span) {
        if std::mem::take(&mut self.ids_spent) {
            self.errors.push(GoatError::too_complex(
                span,
                "program too complex: it needs more type variables than the checker can number",
            ));
        }
    }

    fn fresh(&mut self) -> Ty {
        Ty::Var(self.fresh_id())
    }

    fn fresh_row(&mut self) -> Row {
        Row::Var(self.fresh_id())
    }

    /// `bound`, the type `var` is bound to, resolved. A variable's resolution
    /// is kept until the next binding, and its parts are shared by every type
    /// that mentions the variable, so a receiver mentioned at each method is
    /// built once.
    fn resolve_bound(&self, var: TypeVar, bound: &Ty) -> Ty {
        self.refresh_resolved();
        if let Some(hit) = self.resolved.borrow().vars.get(&var) {
            return hit.clone();
        }
        let resolved = self.unshadowed(|| self.resolve(bound));
        self.resolved
            .borrow_mut()
            .vars
            .insert(var, resolved.clone());
        resolved
    }

    /// Run `f` with no `Rec` binder shadowing: a binding's own type is
    /// resolved the same wherever the variable is mentioned.
    fn unshadowed<T>(&self, f: impl FnOnce() -> T) -> T {
        let outer = std::mem::take(&mut *self.shadowed.borrow_mut());
        let out = f();
        *self.shadowed.borrow_mut() = outer;
        out
    }

    fn resolve_row_bound(&self, var: TypeVar, bound: &Row) -> Row {
        self.refresh_resolved();
        if let Some(hit) = self.resolved.borrow().rows.get(&var) {
            return hit.clone();
        }
        let resolved = self.unshadowed(|| self.resolve_row(bound));
        self.resolved
            .borrow_mut()
            .rows
            .insert(var, resolved.clone());
        resolved
    }

    /// Forget resolutions the substitution has since changed.
    fn refresh_resolved(&self) {
        let epoch = self.subst.epoch + self.row_subst.epoch;
        let mut resolved = self.resolved.borrow_mut();
        if resolved.epoch != epoch {
            resolved.epoch = epoch;
            resolved.vars.clear();
            resolved.rows.clear();
        }
    }

    /// [`Self::resolve`], keeping `ty` itself when nothing in it changes.
    fn shared(&self, ty: &Arc<Ty>) -> Arc<Ty> {
        match self.resolved_ty(ty) {
            Some(resolved) => Arc::new(resolved),
            None => Arc::clone(ty),
        }
    }

    fn shared_row(&self, row: &Arc<Row>) -> Arc<Row> {
        match self.resolved_row(row) {
            Some(resolved) => Arc::new(resolved),
            None => Arc::clone(row),
        }
    }

    fn shared_spine(&self, row: &Arc<Row>) -> Arc<Row> {
        let resolved = self.resolve_spine(row);
        if resolved == **row {
            Arc::clone(row)
        } else {
            Arc::new(resolved)
        }
    }

    /// Follow the substitution to the type's current best-known form.
    fn resolve(&self, ty: &Ty) -> Ty {
        self.resolved_ty(ty).unwrap_or_else(|| ty.clone())
    }

    /// `ty` followed through the substitution, or `None` when nothing in it
    /// changes, so an unchanged part is shared instead of rebuilt and compared.
    fn resolved_ty(&self, ty: &Ty) -> Option<Ty> {
        match ty {
            Ty::Var(v) if self.shadowed.borrow().contains(v) => None,
            Ty::Var(v) => self.subst.get(v).map(|bound| self.resolve_bound(*v, bound)),
            Ty::Func(args, ret) => {
                let new_args: Vec<Option<Ty>> = args.iter().map(|a| self.resolved_ty(a)).collect();
                let new_ret = self.resolved_ty(ret);
                if new_ret.is_none() && new_args.iter().all(Option::is_none) {
                    return None;
                }
                let args = args
                    .iter()
                    .zip(new_args)
                    .map(|(old, new)| new.unwrap_or_else(|| old.clone()))
                    .collect();
                let ret = new_ret.map_or_else(|| Arc::clone(ret), Arc::new);
                Some(Ty::Func(args, ret))
            }
            Ty::Record(row) => self.resolved_row(row).map(Ty::Record),
            Ty::Variant(row) => self.resolved_row(row).map(Ty::Variant),
            Ty::Rec(binder, body) => {
                self.shadowed.borrow_mut().push(*binder);
                let body = self.resolved_ty(body);
                self.shadowed.borrow_mut().pop();
                body.map(|body| Ty::Rec(*binder, Arc::new(body)))
            }
            _ => None,
        }
    }

    /// [`Self::resolve`] with a recursive type unfolded until its head is a
    /// constructor, for code that inspects the head (`match`, calls).
    fn resolve_head(&self, ty: &Ty) -> Ty {
        let head = self.resolve(ty).unfold_head();
        match self.self_def(&head) {
            Some(def) => self.resolve(def),
            None => self.undecided_as_int(head),
        }
    }

    /// The record a receiver variable stands for while its literal is being
    /// inferred.
    fn self_def(&self, ty: &Ty) -> Option<&Ty> {
        match ty {
            Ty::Var(v) => self.self_defs.get(v).map(|def| &**def),
            _ => None,
        }
    }

    /// `ty` with each receiver variable in it replaced by the recursive type
    /// it stands for, for output a person reads.
    fn open_selves(&self, ty: Ty) -> Ty {
        if self.self_defs.is_empty() {
            return ty;
        }
        self.open_selves_except(ty, &mut Vec::new())
    }

    fn open_selves_except(&self, ty: Ty, opened: &mut Vec<TypeVar>) -> Ty {
        let mut vars = BTreeSet::new();
        ty.free_vars(&mut vars);
        vars.into_iter().fold(ty, |ty, var| {
            let Some(def) = self.self_defs.get(&var).filter(|_| !opened.contains(&var)) else {
                return ty;
            };
            opened.push(var);
            let body = self.open_selves_except(self.resolve(def), opened);
            opened.pop();
            ty.substitute(var, &Ty::Rec(var, Arc::new(body)))
        })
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
        self.kinds.get(&var).is_some_and(|kinds| kinds.is_literal())
    }

    fn is_scalar(&self, var: TypeVar) -> bool {
        self.kinds.get(&var).is_some_and(|kinds| kinds.is_scalar())
    }

    /// The resolved type in its final shape: every variable substituted, and
    /// recursive types folded back to their `μ` form.
    fn finish(&self, ty: &Ty) -> Ty {
        self.open_selves(self.resolve(ty)).into_folded()
    }

    /// [`Self::finish`] for a message: a literal whose type is still open
    /// reads as `Number`, not as a bare variable.
    fn shown(&self, ty: &Ty) -> Ty {
        self.shown_where(ty, |var| self.is_scalar(var))
    }

    fn shown_where(&self, ty: &Ty, is_number: impl Fn(TypeVar) -> bool) -> Ty {
        let resolved = self.finish(ty);
        let mut vars = BTreeSet::new();
        resolved.free_vars(&mut vars);
        vars.into_iter()
            .filter(|var| is_number(*var))
            .fold(resolved, |ty, var| ty.substitute(var, &Ty::Int))
    }

    /// [`Self::resolve_row`] down the row's own links only: the labels, the
    /// presence of each and the tail are settled, and field types are left as
    /// they are, for code that finds a label or unifies one field at a time and
    /// resolves a field when it reaches it.
    fn resolve_spine(&self, row: &Row) -> Row {
        match row {
            Row::Var(v) => match self.row_subst.get(v) {
                Some(r) => self.resolve_spine(r),
                None => Row::Var(*v),
            },
            Row::Extend {
                label,
                field,
                method,
                at,
                rest,
            } => Row::Extend {
                label: label.clone(),
                field: field.clone(),
                method: self.shared(method),
                at: *at,
                rest: self.shared_spine(rest),
            },
            Row::Maybe {
                label,
                pres,
                field,
                method,
                rest,
            } => match self.resolve(&Ty::Var(*pres)) {
                present if present == PRESENT => Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: field.clone(),
                    method: self.shared(method),
                    rest: self.shared_spine(rest),
                },
                absent if absent == ABSENT => self.resolve_spine(rest),
                Ty::Var(pres) => Row::Maybe {
                    label: label.clone(),
                    pres,
                    field: field.clone(),
                    method: self.shared(method),
                    rest: self.shared_spine(rest),
                },
                _ => unreachable!("a presence variable is bound to a presence or a variable"),
            },
            Row::Empty => Row::Empty,
        }
    }

    fn resolve_row(&self, row: &Row) -> Row {
        self.resolved_row(row).unwrap_or_else(|| row.clone())
    }

    /// [`Self::resolved_ty`] for a row.
    fn resolved_row(&self, row: &Row) -> Option<Row> {
        match row {
            Row::Var(v) => self
                .row_subst
                .get(v)
                .map(|bound| self.resolve_row_bound(*v, bound)),
            Row::Extend {
                label,
                field,
                method,
                at,
                rest,
            } => {
                let (new_field, new_method, new_rest) = (
                    self.resolved_ty(field),
                    self.resolved_ty(method),
                    self.resolved_row(rest),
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
            } => match self.resolve(&Ty::Var(*pres)) {
                present if present == PRESENT => Some(Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: self.shared(field),
                    method: self.shared(method),
                    rest: self.shared_row(rest),
                }),
                absent if absent == ABSENT => Some(self.resolve_row(rest)),
                Ty::Var(resolved) => {
                    let (new_field, new_method, new_rest) = (
                        self.resolved_ty(field),
                        self.resolved_ty(method),
                        self.resolved_row(rest),
                    );
                    if resolved == *pres
                        && new_field.is_none()
                        && new_method.is_none()
                        && new_rest.is_none()
                    {
                        return None;
                    }
                    Some(Row::Maybe {
                        label: label.clone(),
                        pres: resolved,
                        field: new_field.map_or_else(|| Arc::clone(field), Arc::new),
                        method: new_method.map_or_else(|| Arc::clone(method), Arc::new),
                        rest: new_rest.map_or_else(|| Arc::clone(rest), Arc::new),
                    })
                }
                _ => unreachable!("a presence variable is bound to a presence or a variable"),
            },
            Row::Empty => None,
        }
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
        let reused = match self.resolve(actual) {
            Ty::Var(v) => self.is_scalar(v),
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
        let (here, there) = first_difference(&self.shown(found), &self.shown(needed));
        let is_function = matches!(self.resolve(found), Ty::Func(..));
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
        self.unifying = true;
        self.unify_ty(a, b, span);
        self.unifying = false;
        self.flush_unify_errors();
        self.assumed.clear();
        self.knots_tied = 0;
        self.too_complex = false;
    }

    fn report_too_complex(&mut self, span: Span) {
        if !self.too_complex {
            self.too_complex = true;
            self.raise(span, UnifyFailure::TooComplex, &[]);
        }
    }

    fn mark(&self) -> Mark {
        Mark {
            tys: self.subst.trail,
            rows: self.row_subst.trail,
        }
    }

    /// Record a unification failure as data. Unifying goes on past it, so its
    /// message is written later, from the substitutions as they stand at the
    /// mark taken here. The variables of `shown` that are numbers are noted
    /// now: the constraint table is not on the trail.
    fn raise(&mut self, span: Span, failure: UnifyFailure, shown: &[&Ty]) {
        let numbers = shown
            .iter()
            .flat_map(|ty| {
                let mut vars = BTreeSet::new();
                self.finish(ty).free_vars(&mut vars);
                vars
            })
            .filter(|var| self.is_scalar(*var))
            .collect();
        self.unify_errors.push(UnifyError {
            span,
            mark: self.mark(),
            numbers,
            failure,
        });
        if !self.unifying {
            self.flush_unify_errors();
        }
    }

    /// Turn the failures raised so far into diagnostics, in the order raised.
    fn flush_unify_errors(&mut self) {
        for raised in std::mem::take(&mut self.unify_errors) {
            self.subst.view(raised.mark.tys);
            self.row_subst.view(raised.mark.rows);
            let error = self.render(&raised);
            self.subst.view(Trail::MAX);
            self.row_subst.view(Trail::MAX);
            self.errors.push(error);
        }
    }

    fn render(&self, raised: &UnifyError) -> GoatError {
        let span = raised.span;
        let shown = |ty: &Ty| self.shown_where(ty, |var| raised.numbers.contains(&var));
        match &raised.failure {
            UnifyFailure::TooComplex => GoatError::too_complex(
                span,
                "program too complex: these types grow too large to unify",
            ),
            UnifyFailure::Cycle { var, ty } => {
                let route = cycle_route(*var, &self.resolve(ty)).join(", then ");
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

    fn unify_ty(&mut self, a: &Ty, b: &Ty, span: Span) {
        let (a_held, b_held) = (self.head(a), self.head(b));
        let (mut a, mut b): (&Ty, &Ty) = (&a_held, &b_held);
        if self.unify_selves(a, b, span) {
            return;
        }
        // Between two variables the newer is bound to the older, so a variable
        // unified once per statement stays one link from its root.
        if self.self_def(a).is_some()
            || matches!((a, b), (Ty::Var(x), Ty::Var(y)) if x < y && self.self_def(b).is_none())
        {
            std::mem::swap(&mut a, &mut b);
        }
        match (a, b) {
            (Ty::Var(x), Ty::Var(y)) if x == y => {}
            (Ty::Var(x), t) | (t, Ty::Var(x)) => {
                if !self.within_unfold_budget(t) {
                    self.report_too_complex(span);
                    return;
                }
                let bound = if !self.occurs_deep(*x, t) {
                    t.clone()
                } else if let Some(rec) = self.tie_ty_knot(*x, &self.resolve(t)) {
                    if !self.within_unfold_budget(&rec) {
                        self.report_too_complex(span);
                        return;
                    }
                    rec
                } else {
                    let failure = UnifyFailure::Cycle {
                        var: *x,
                        ty: t.clone(),
                    };
                    self.raise(span, failure, &[]);
                    return;
                };
                let bound = Rc::new(bound);
                let kinds = self.kinds.remove(x);
                let verdict = kinds.map_or(Ok(()), |kinds| self.constrain(&bound, kinds));
                match (verdict, kinds) {
                    (Err(violation), Some(kinds))
                        if kinds.is_scalar() && violation.offender != Offender::Both =>
                    {
                        // The number stays a number, so one mismatch is not
                        // followed by others about the type it would have taken.
                        self.kinds.insert(*x, kinds);
                        let failure = UnifyFailure::NotNumber {
                            ty: (*bound).clone(),
                            found_is_number: matches!(a, Ty::Var(v) if v == x),
                        };
                        self.raise(span, failure, &[&bound]);
                    }
                    (verdict, _) => {
                        self.bind_var(*x, bound.clone());
                        if let Err(violation) = verdict {
                            let failure = UnifyFailure::Violation {
                                violation,
                                whole: (*bound).clone(),
                            };
                            self.raise(span, failure, &[&bound]);
                        }
                    }
                }
            }
            (Ty::Rec(..), _) | (_, Ty::Rec(..)) => {
                // Termination: unfolding a `Rec` re-exposes the same `Rec` at
                // every back-edge, so unifying two recursive types would
                // otherwise recurse forever. A pair already in `assumed` is
                // being unified further up (or already was), so it is taken as
                // equal and returns at once. The set only grows within one
                // top-level `unify`, and its pairs are drawn from the finitely
                // many distinct sub-terms of the two types and their
                // unfoldings (a regular tree has finitely many), so the
                // recursion depth is bounded.
                if a == b {
                    return;
                }
                if self.assumed.len > MAX_UNFOLDINGS_PER_UNIFY {
                    self.report_too_complex(span);
                    return;
                }
                if self.assumed.insert(a, b) {
                    if !self.within_unfold_budget(a) || !self.within_unfold_budget(b) {
                        self.report_too_complex(span);
                        return;
                    }
                    let unfold = |ty: &Ty| matches!(ty, Ty::Rec(..)).then(|| ty.unfold_head());
                    let (a_open, b_open) = (unfold(a), unfold(b));
                    self.unify_ty(
                        a_open.as_ref().unwrap_or(a),
                        b_open.as_ref().unwrap_or(b),
                        span,
                    );
                }
            }
            (Ty::Int, Ty::Int)
            | (Ty::Float, Ty::Float)
            | (Ty::Str, Ty::Str)
            | (Ty::Bool, Ty::Bool)
            | (Ty::Unit, Ty::Unit) => {}
            (Ty::Func(a_args, a_ret), Ty::Func(b_args, b_ret)) => {
                if a_args.len() != b_args.len() {
                    let failure = UnifyFailure::Arity {
                        a: a.clone(),
                        b: b.clone(),
                    };
                    self.raise(span, failure, &[]);
                    return;
                }
                for (x, y) in a_args.iter().zip(b_args) {
                    self.unify_ty(y, x, span);
                }
                self.unify_ty(a_ret, b_ret, span);
            }
            (Ty::Record(a_row), Ty::Record(b_row)) => {
                self.unify_row(a_row, b_row, span, RowKind::Record);
            }
            (Ty::Variant(a_row), Ty::Variant(b_row)) => {
                self.unify_row(a_row, b_row, span, RowKind::Variant);
            }
            _ => {
                let failure = UnifyFailure::Mismatch {
                    a: a.clone(),
                    b: b.clone(),
                };
                self.raise(span, failure, &[a, b]);
            }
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
            Ty::Func(_, ret) => match self.resolve(ret) {
                Ty::Var(v) => v,
                _ => return None,
            },
            _ => return None,
        };
        self.origins.get(&var).copied()
    }

    /// Unify where a side is a receiver variable. It is never bound: against a
    /// plain variable the plain one is bound to it (left to the caller), and
    /// against any other type its record is unified instead. Whether the pair
    /// is settled here.
    fn unify_selves(&mut self, a: &Ty, b: &Ty, span: Span) -> bool {
        if self.self_defs.is_empty() {
            return false;
        }
        let shared_def = |ty: &Ty| match ty {
            Ty::Var(v) => self.self_defs.get(v).cloned(),
            _ => None,
        };
        let (a_def, b_def) = (shared_def(a), shared_def(b));
        match (a_def, b_def) {
            (None, None) => false,
            (Some(_), Some(_)) if a == b => true,
            (Some(def), None) if !matches!(b, Ty::Var(_)) => {
                self.unify_through(a, b, &def, b, span);
                true
            }
            (None, Some(def)) if !matches!(a, Ty::Var(_)) => {
                self.unify_through(a, b, a, &def, span);
                true
            }
            (Some(a_def), Some(b_def)) => {
                self.unify_through(a, b, &a_def, &b_def, span);
                true
            }
            _ => false,
        }
    }

    fn unify_through(&mut self, a: &Ty, b: &Ty, left: &Ty, right: &Ty, span: Span) {
        if self.assumed.len > MAX_UNFOLDINGS_PER_UNIFY {
            self.report_too_complex(span);
        } else if self.assumed.insert(a, b) {
            self.unify_ty(left, right, span);
        }
    }

    /// Unify a field's types. A list element carries where it was written, so
    /// a clash inside it is reported there, with a note at the use.
    fn unify_element(&mut self, a: &Ty, b: &Ty, origin: Option<Span>, span: Span) {
        let before = self.errors.len();
        self.unify_ty(a, b, span);
        self.flush_unify_errors();
        let Some(element) = origin.filter(|o| *o != span && !o.in_prelude()) else {
            return;
        };
        for error in &mut self.errors[before..] {
            if error.span == span {
                error.span = element;
                error.labels.push(Label {
                    span,
                    message: "…and the list meets here".to_string(),
                });
            }
        }
    }

    fn unify_row(&mut self, a: &Row, b: &Row, span: Span, kind: RowKind) {
        match self.peel(a) {
            Peel::Done => {}
            Peel::Bound(row) => return self.unify_row(&row, b, span, kind),
            Peel::Rest(row) => return self.unify_row(row, b, span, kind),
            Peel::Present(row) => return self.unify_row(&row, b, span, kind),
        }
        match self.peel(b) {
            Peel::Done => {}
            Peel::Bound(row) => return self.unify_row(a, &row, span, kind),
            Peel::Rest(row) => return self.unify_row(a, row, span, kind),
            Peel::Present(row) => return self.unify_row(a, &row, span, kind),
        }
        match (a, b) {
            (Row::Empty, Row::Empty) => {}
            (Row::Var(x), Row::Var(y)) if x == y => {}
            (Row::Var(x), other) | (other, Row::Var(x)) => {
                if let Some(banned) = self.lacks.get(x).cloned()
                    && let Some(label) = self.lack(other, &banned)
                {
                    let failure = UnifyFailure::HiddenLabel {
                        forced: self.forced_absent.iter().position(|f| f.label == label),
                        label,
                    };
                    self.raise(span, failure, &[]);
                }
                if self.spend_on_row(other, &Budget::for_unfolding()).is_none() {
                    self.report_too_complex(span);
                    return;
                }
                let bound = if !self.occurs_row_deep(*x, other) {
                    other.clone()
                } else if let Some(rec) = self.tie_row_knot(*x, kind, &self.resolve_row(other)) {
                    if self.spend_on_row(&rec, &Budget::for_unfolding()).is_none() {
                        self.report_too_complex(span);
                        return;
                    }
                    rec
                } else {
                    self.raise(span, UnifyFailure::RowCycle(kind), &[]);
                    return;
                };
                let bound = Rc::new(bound);
                self.row_subst.insert(*x, bound.clone());
                if let Some(kinds) = self.row_kinds.remove(x) {
                    for kind_to_check in kinds.iter() {
                        let mut seen = Vec::new();
                        self.sort_site = Some((span, None));
                        let verdict = self.constrain_row(
                            &bound,
                            kind_to_check,
                            &mut seen,
                            matches!(kind, RowKind::Record).then_some(&*bound),
                        );
                        self.sort_site = None;
                        if let Err(violation) = verdict {
                            let whole = kind.wrap(Row::clone(&bound));
                            let failure = UnifyFailure::Violation {
                                violation,
                                whole: whole.clone(),
                            };
                            self.raise(span, failure, &[&whole]);
                            break;
                        }
                    }
                }
            }
            (
                Row::Maybe {
                    label,
                    pres,
                    field,
                    method,
                    rest,
                },
                _,
            ) => match front(b, label) {
                Some((b_pres, b_field, b_method, b_rest)) => {
                    let pres_ty = Ty::Var(*pres);
                    if self.must_be_absent(label, &pres_ty, field, rest, &b_pres, b_field, b_rest) {
                        self.settle_absent(label, (&pres_ty, field), (&b_pres, b_field), span);
                    } else {
                        self.unify_presence(&pres_ty, &b_pres, span);
                        self.unify_method(label, method, b_method, span);
                        self.unify_ty(field, b_field, span);
                    }
                    self.unify_row(rest, b_rest, span, kind);
                }
                None => match self.surface_bounded(label, b, true, span) {
                    Err(Spent) => {}
                    Ok(Some((b_pres, b_field, b_method, b_rest))) => {
                        let pres_ty = Ty::Var(*pres);
                        if self.must_be_absent(
                            label, &pres_ty, field, rest, &b_pres, &b_field, &b_rest,
                        ) {
                            self.settle_absent(label, (&pres_ty, field), (&b_pres, &b_field), span);
                        } else {
                            self.unify_presence(&pres_ty, &b_pres, span);
                            self.unify_method(label, method, &b_method, span);
                            self.unify_ty(field, &b_field, span);
                        }
                        self.unify_row(rest, &b_rest, span, kind);
                    }
                    Ok(None) => {
                        self.subst.insert(*pres, Rc::new(ABSENT));
                        self.unify_row(rest, b, span, kind);
                    }
                },
            },
            (
                Row::Extend {
                    label,
                    field,
                    method,
                    at,
                    rest,
                },
                _,
            ) => match front(b, label) {
                Some((b_pres, b_field, b_method, b_rest)) => {
                    self.unify_presence(&PRESENT, &b_pres, span);
                    self.unify_method(label, method, b_method, span);
                    let origin = at.0.or_else(|| origin_at(b, label));
                    self.unify_element(field, b_field, origin, span);
                    self.unify_row(rest, b_rest, span, kind);
                }
                None => match self.surface_bounded(label, b, false, span) {
                    Err(Spent) => {}
                    Ok(Some((b_pres, b_field, b_method, b_rest))) => {
                        self.unify_presence(&PRESENT, &b_pres, span);
                        self.unify_method(label, method, &b_method, span);
                        self.unify_element(field, &b_field, at.0, span);
                        self.unify_row(rest, &b_rest, span, kind);
                    }
                    Ok(None) => {
                        let failure = UnifyFailure::Unexpected {
                            kind,
                            label: label.clone(),
                            rows: [a.clone(), b.clone()],
                        };
                        self.raise(span, failure, &[]);
                    }
                },
            },
            (Row::Empty, Row::Maybe { pres, rest, .. }) => {
                self.subst.insert(*pres, Rc::new(ABSENT));
                self.unify_row(&Row::Empty, rest, span, kind);
            }
            (Row::Empty, Row::Extend { label, .. }) => {
                let failure = UnifyFailure::Missing {
                    kind,
                    label: label.clone(),
                    rows: [a.clone(), b.clone()],
                };
                self.raise(span, failure, &[]);
            }
        }
    }

    fn error_with_row_origin(&self, span: Span, message: String, rows: &[Row; 2]) -> GoatError {
        let origin = rows.iter().find_map(|row| {
            let origin = self.origins.get(&row_shape(row).1?).copied()?;
            Some(origin).filter(|o| !self.inside_call(*o))
        });
        self.error_at_origin(span, message, origin)
    }

    /// [`Self::surface`] on a row that is within [`MAX_UNFOLDED_TERMS`], for
    /// surfacing resolves the whole row.
    fn surface_bounded(
        &mut self,
        label: &str,
        row: &Row,
        optional: bool,
        span: Span,
    ) -> Result<Option<(Ty, Ty, Ty, Row)>, Spent> {
        if self.spend_on_row(row, &Budget::for_unfolding()).is_none() {
            self.report_too_complex(span);
            return Err(Spent);
        }
        Ok(self.surface(label, row, optional))
    }

    /// What stands between `row` and its first field: a row variable bound to
    /// a row, a field known to be absent, or a field known to be present.
    fn peel<'r>(&self, row: &'r Row) -> Peel<'r> {
        match row {
            Row::Var(v) => self
                .row_subst
                .get(v)
                .cloned()
                .map_or(Peel::Done, Peel::Bound),
            Row::Maybe {
                label,
                pres,
                field,
                method,
                rest,
            } => match self.resolve(&Ty::Var(*pres)) {
                absent if absent == ABSENT => Peel::Rest(rest),
                present if present == PRESENT => Peel::Present(Row::Extend {
                    at: Default::default(),
                    label: label.clone(),
                    field: field.clone(),
                    method: method.clone(),
                    rest: rest.clone(),
                }),
                _ => Peel::Done,
            },
            _ => Peel::Done,
        }
    }

    /// `ty`, followed through the substitution until its outermost
    /// constructor or an unbound variable shows, without copying anything.
    fn head<'a>(&self, ty: &'a Ty) -> Head<'a> {
        let Ty::Var(v) = ty else {
            return Head::Borrowed(ty);
        };
        let Some(mut bound) = self.subst.get(v).cloned() else {
            return Head::Borrowed(ty);
        };
        while let Ty::Var(next) = &*bound {
            let Some(deeper) = self.subst.get(next).cloned() else {
                break;
            };
            bound = deeper;
        }
        Head::Shared(bound)
    }

    fn occurs_deep(&self, var: TypeVar, ty: &Ty) -> bool {
        self.occurs_in(var, ty, &mut Seen::default())
    }

    fn occurs_row_deep(&self, var: TypeVar, row: &Row) -> bool {
        self.occurs_in_row(var, row, &mut Seen::default())
    }

    fn occurs_in(&self, var: TypeVar, ty: &Ty, seen: &mut Seen) -> bool {
        match ty {
            Ty::Var(v) => {
                *v == var
                    || self.subst.get(v).is_some_and(|bound| {
                        seen.vars.insert(*v) && self.occurs_in(var, bound, seen)
                    })
            }
            Ty::Func(args, ret) => {
                args.iter().any(|a| self.occurs_in(var, a, seen)) || self.occurs_in(var, ret, seen)
            }
            Ty::Record(row) | Ty::Variant(row) => self.occurs_in_row(var, row, seen),
            Ty::Rec(_, body) => {
                seen.bodies.insert(Arc::as_ptr(body)) && self.occurs_in(var, body, seen)
            }
            _ => false,
        }
    }

    fn occurs_in_row(&self, var: TypeVar, row: &Row, seen: &mut Seen) -> bool {
        match row {
            Row::Empty => false,
            Row::Var(v) => {
                *v == var
                    || self.row_subst.get(v).is_some_and(|bound| {
                        seen.row_vars.insert(*v) && self.occurs_in_row(var, bound, seen)
                    })
            }
            Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } => {
                self.occurs_in(var, field, seen) || self.occurs_in_row(var, rest, seen)
            }
        }
    }

    fn spend_knot(&mut self) -> Option<()> {
        self.knots_tied += 1;
        (self.knots_tied <= MAX_KNOTS_PER_UNIFY).then_some(())
    }

    /// `x = t` where `t` mentions `x`: the recursive type `μv. t[x := v]`, if
    /// every mention is guarded (see [`Guard`]).
    fn tie_ty_knot(&mut self, x: TypeVar, t: &Ty) -> Option<Ty> {
        self.spend_knot()?;
        let binder = self.fresh_id();
        let body = plug(
            t,
            &Hole::Ty(x),
            &Ty::Var(binder),
            Guard::default(),
            &mut Vec::new(),
        );
        (!occurs(x, &body)).then(|| Ty::Rec(binder, Arc::new(body)))
    }

    /// `x = row` where `row` mentions `x`. Allowed only when every mention is
    /// the same `kind` type, `[x]` or `[l: t | x]` (and likewise for records),
    /// guarded (see [`Guard`]): that type is then `row` behind the prefix, so
    /// it is the recursive type `μv. [prefix | row[mention := v]]`. `x` becomes
    /// `row` with that type in place of the mentions.
    fn tie_row_knot(&mut self, x: TypeVar, kind: RowKind, row: &Row) -> Option<Row> {
        self.spend_knot()?;
        let under_tag = match kind {
            RowKind::Variant => Guard::default().tag(),
            RowKind::Record => Guard::default().field(),
        };
        let mention = find_mention(row, x, kind, under_tag, &mut Vec::new())?;
        let hole = Hole::Mention(kind, mention.clone());
        let binder = self.fresh_id();
        let inner = plug_row(row, &hole, &Ty::Var(binder), under_tag, &mut Vec::new());
        if occurs_row(x, &inner) {
            return None;
        }
        let rec = Ty::Rec(binder, Arc::new(kind.wrap(replace_tail(&mention, inner))));
        if occurs(x, &rec) {
            return None;
        }
        Some(plug_row(row, &hole, &rec, under_tag, &mut Vec::new()))
    }

    /// Surface `label` in `row`, returning whether it is present, its field
    /// type, and the row without it. An open row (ending in a row variable) is
    /// grown with a fresh field, present unless `optional`; a closed row
    /// missing the label yields `None`. Fields ahead of `label` keep their
    /// position and their presence. The recursion is as deep as the row is
    /// long, which [`MAX_TYPE_TERMS`] caps: every row grows by one inferred
    /// expression at a time and each is checked.
    fn surface(&mut self, label: &str, row: &Row, optional: bool) -> Option<(Ty, Ty, Ty, Row)> {
        let resolved = self.resolve_spine(row);
        self.surface_resolved(label, resolved, optional)
    }

    /// [`Self::surface`] on a row already resolved, which its tail is too, so
    /// the walk down it resolves nothing again.
    fn surface_resolved(
        &mut self,
        label: &str,
        row: Row,
        optional: bool,
    ) -> Option<(Ty, Ty, Ty, Row)> {
        match row {
            Row::Empty => None,
            Row::Extend {
                label: l2,
                field,
                method,
                at,
                rest,
            } => {
                if l2 == label {
                    Some((
                        PRESENT,
                        Arc::unwrap_or_clone(field),
                        Arc::unwrap_or_clone(method),
                        Arc::unwrap_or_clone(rest),
                    ))
                } else {
                    let (p, f, m, r) =
                        self.surface_resolved(label, Arc::unwrap_or_clone(rest), optional)?;
                    Some((
                        p,
                        f,
                        m,
                        Row::Extend {
                            label: l2,
                            field,
                            method,
                            at,
                            rest: Arc::new(r),
                        },
                    ))
                }
            }
            Row::Maybe {
                label: l2,
                pres,
                field,
                method,
                rest,
            } => {
                if l2 == label {
                    Some((
                        Ty::Var(pres),
                        Arc::unwrap_or_clone(field),
                        Arc::unwrap_or_clone(method),
                        Arc::unwrap_or_clone(rest),
                    ))
                } else {
                    let (p, f, m, r) =
                        self.surface_resolved(label, Arc::unwrap_or_clone(rest), optional)?;
                    Some((
                        p,
                        f,
                        m,
                        Row::Maybe {
                            label: l2,
                            pres,
                            field,
                            method,
                            rest: Arc::new(r),
                        },
                    ))
                }
            }
            Row::Var(v) => {
                let mut banned = self.lacks.get(&v).cloned().unwrap_or_default();
                if banned.contains(label) {
                    return None;
                }
                let kinds = self.row_kinds.get(&v).copied().unwrap_or_default();
                if kinds.appendable() && !is_list_tag(label) {
                    return None;
                }
                let field = self.fresh();
                let rest = self.fresh_row();
                if let Some(origin) = self.origins.get(&v).copied()
                    && let Row::Var(r) = &rest
                {
                    self.origins.insert(*r, origin);
                }
                let method = self.fresh();
                banned.insert(label.to_string());
                self.lack(&rest, &banned);
                if let (Ty::Var(f), Row::Var(r)) = (&field, &rest) {
                    self.kinds.insert(*f, kinds.for_fields());
                    self.row_kinds.insert(*r, kinds);
                }
                let (pres, grown) = if optional {
                    let pres = self.fresh_id();
                    (
                        Ty::Var(pres),
                        Row::Maybe {
                            label: label.to_string(),
                            pres,
                            field: Arc::new(field.clone()),
                            method: Arc::new(method.clone()),
                            rest: Arc::new(rest.clone()),
                        },
                    )
                } else {
                    (
                        PRESENT,
                        Row::Extend {
                            at: Default::default(),
                            label: label.to_string(),
                            field: Arc::new(field.clone()),
                            method: Arc::new(method.clone()),
                            rest: Arc::new(rest.clone()),
                        },
                    )
                };
                self.row_subst.insert(v, Rc::new(grown));
                Some((pres, field, method, rest))
            }
        }
    }

    /// Make two method flags agree: a variable takes the other side, and a
    /// field cannot be a method in one record and a plain value in the other.
    fn unify_method(&mut self, label: &str, a: &Ty, b: &Ty, span: Span) {
        let (a, b) = (self.resolve(a), self.resolve(b));
        match (&a, &b) {
            _ if a == b => {}
            (Ty::Var(v), other) | (other, Ty::Var(v)) => {
                self.subst.insert(*v, Rc::new(other.clone()));
            }
            _ => {
                let failure = UnifyFailure::MethodFlag {
                    label: label.to_string(),
                };
                self.raise(span, failure, &[]);
            }
        }
    }

    /// Whether two entries of `label` whose presences are both still open can
    /// only be absent: their field types have different heads, so a present
    /// entry would need two types that never unify, and an absent entry is no
    /// field because each rest lacks the label. Field types that could still
    /// become the same are unified as before.
    #[allow(clippy::too_many_arguments)]
    fn must_be_absent(
        &self,
        label: &str,
        a_pres: &Ty,
        a_field: &Ty,
        a_rest: &Row,
        b_pres: &Ty,
        b_field: &Ty,
        b_rest: &Row,
    ) -> bool {
        matches!(self.head(a_pres).deref(), Ty::Var(_))
            && matches!(self.head(b_pres).deref(), Ty::Var(_))
            && self.fields_clash(a_field, b_field)
            && self.row_lacks(a_rest, label)
            && self.row_lacks(b_rest, label)
    }

    /// Whether no substitution makes two field types equal, by their heads or
    /// by a variable's constraints a scalar cannot meet (a numeral's type is not
    /// a `String`).
    fn fields_clash(&self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.head(a), self.head(b));
        match (&*a, &*b) {
            (Ty::Var(v), Ty::Var(w)) => match (self.kinds.get(v), self.kinds.get(w)) {
                (Some(x), Some(y)) if v != w => {
                    let mut joined = *x;
                    for kind in y.iter() {
                        joined = joined.with(kind);
                    }
                    joined.conflicts()
                }
                _ => false,
            },
            (Ty::Var(v), t) | (t, Ty::Var(v)) => self
                .kinds
                .get(v)
                .is_some_and(|kinds| kinds.iter().any(|kind| self.never_meets(t, kind))),
            (x, y) => heads_clash(x, y),
        }
    }

    /// Join two open presences and decide them absent, remembering why for a
    /// later use of the field.
    fn settle_absent(
        &mut self,
        label: &str,
        (a_pres, a_field): (&Ty, &Ty),
        (b_pres, b_field): (&Ty, &Ty),
        span: Span,
    ) {
        let (shown_a, shown_b) = (self.shown(a_field), self.shown(b_field));
        self.forced_absent.push(ForcedAbsent {
            label: label.to_string(),
            span,
            message: format!(
                "`{label}` is a `{shown_a}` in one record and a `{shown_b}` in the other, so neither can have it"
            ),
        });
        self.unify_presence(a_pres, b_pres, span);
        if let Ty::Var(pres) = self.resolve(a_pres) {
            self.subst.insert(pres, Rc::new(ABSENT));
        }
    }

    /// Whether `row` has no field `label`, by a closed end or by a row
    /// variable that never gains it.
    fn row_lacks(&self, row: &Row, label: &str) -> bool {
        match self.resolve_spine(row) {
            Row::Empty => true,
            Row::Var(v) => self
                .lacks
                .get(&v)
                .is_some_and(|banned| banned.contains(label)),
            Row::Extend { label: l, rest, .. } | Row::Maybe { label: l, rest, .. } => {
                l != label && self.row_lacks(&rest, label)
            }
        }
    }

    /// Make two presences agree: a variable takes the other side, and a field
    /// cannot be both there and not.
    fn unify_presence(&mut self, a: &Ty, b: &Ty, span: Span) {
        let (a, b) = (self.resolve(a), self.resolve(b));
        match (&a, &b) {
            _ if a == b => {}
            (Ty::Var(v), other) | (other, Ty::Var(v)) => {
                self.subst.insert(*v, Rc::new(other.clone()));
            }
            _ => self.raise(span, UnifyFailure::Presence, &[]),
        }
    }

    /// Record that `row` may never gain `labels`: pin them on its tail
    /// variable. A label `row` already has makes this impossible, and is
    /// returned.
    fn lack(&mut self, row: &Row, labels: &BTreeSet<String>) -> Option<String> {
        let resolved = self.resolve_spine(row);
        self.lack_resolved(resolved, labels)
    }

    /// [`Self::lack`] on a row already resolved, which its tail is too.
    fn lack_resolved(&mut self, row: Row, labels: &BTreeSet<String>) -> Option<String> {
        match row {
            Row::Empty => None,
            Row::Var(v) => {
                if !labels.is_empty() {
                    self.lacks
                        .entry(v)
                        .or_default()
                        .extend(labels.iter().cloned());
                }
                None
            }
            Row::Extend { label, rest, .. } => {
                if labels.contains(&label) {
                    Some(label)
                } else {
                    self.lack_resolved(Arc::unwrap_or_clone(rest), labels)
                }
            }
            Row::Maybe {
                label, pres, rest, ..
            } => {
                if labels.contains(&label) {
                    self.subst.insert(pres, Rc::new(ABSENT));
                }
                self.lack_resolved(Arc::unwrap_or_clone(rest), labels)
            }
        }
    }

    #[cold]
    fn report_hidden_label(&mut self, span: Span, label: &str) {
        let forced = self.forced_absent.iter().position(|f| f.label == label);
        let error = self.hidden_label_error(span, label, forced);
        self.errors.push(error);
    }

    fn hidden_label_error(&self, span: Span, label: &str, forced: Option<usize>) -> GoatError {
        match forced.map(|at| &self.forced_absent[at]) {
            Some(forced) => GoatError::new(forced.span, forced.message.clone())
                .with_label(span, format!("`{label}` is needed here")),
            None => GoatError::new(
                span,
                format!(
                    "`{label}` was taken out of this record with `...`, so a record that has `{label}` can't be put back in its place"
                ),
            ),
        }
    }

    /// Require `ty` to satisfy every constraint in `kinds`. A variable inside
    /// `ty` takes on the constraint, to be checked when it is bound; a type that
    /// can never satisfy it is a [`Violation`].
    fn constrain(&mut self, ty: &Ty, kinds: Kinds) -> Result<(), Violation> {
        kinds
            .iter()
            .try_for_each(|kind| self.constrain_kind(ty, kind, &mut Vec::new()))
    }

    /// `bound` holds the `μ` binders around `ty`: they stand for the type being
    /// walked, which is already being checked.
    fn constrain_kind(
        &mut self,
        ty: &Ty,
        kind: Kind,
        bound: &mut Vec<TypeVar>,
    ) -> Result<(), Violation> {
        let ty = self.resolve(ty);
        let fail = |ty: &Ty| {
            Err(Violation {
                kind,
                offender: Offender::Type(ty.clone()),
            })
        };
        match (&ty, kind) {
            (Ty::Var(v), _) if bound.contains(v) => Ok(()),
            (Ty::Var(v), _) if self.self_defs.contains_key(v) => {
                let def = self.self_defs[v].clone();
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
            (Ty::Bool | Ty::Unit, Kind::Eq) => Ok(()),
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
    fn constrain_row(
        &mut self,
        row: &Row,
        kind: Kind,
        bound: &mut Vec<TypeVar>,
        whole: Option<&Row>,
    ) -> Result<(), Violation> {
        match self.resolve_row(row) {
            Row::Empty => Ok(()),
            Row::Var(v) => self.add_kind(KindMap::Row, v, kind),
            Row::Maybe {
                label,
                pres,
                field,
                rest,
                ..
            } if whole.is_some()
                && (self.never_meets(&field, kind) || self.held_offender(pres, kind).is_some()) =>
            {
                if let Some(whole) = whole {
                    let offender = self
                        .held_offender(pres, kind)
                        .unwrap_or_else(|| (*field).clone());
                    self.note_forced(&label, &offender, kind, whole);
                }
                self.subst.insert(pres, Rc::new(ABSENT));
                self.constrain_row(&rest, kind, bound, whole)
            }
            Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } => {
                self.constrain_kind(&field, kind, bound)?;
                self.constrain_row(&rest, kind, bound, whole)
            }
        }
    }

    /// The type a spread wrote into an entry of presence `pres` that can never
    /// meet `kind`: the entry can only be absent.
    fn held_offender(&self, pres: TypeVar, kind: Kind) -> Option<Ty> {
        if self.held.is_empty() {
            return None;
        }
        let pres = self.resolve(&Ty::Var(pres));
        self.held
            .iter()
            .filter(|h| self.resolve(&Ty::Var(h.pres)) == pres)
            .find(|h| self.never_meets(&h.value, kind))
            .map(|h| h.value.clone())
    }

    /// Remember why `label` was taken as absent: the error the constraint would
    /// have raised on a record with that field.
    fn note_forced(&mut self, label: &str, field: &Ty, kind: Kind, whole: &Row) {
        let Some((span, op)) = self.sort_site else {
            return;
        };
        let violation = Violation {
            kind,
            offender: Offender::Type(field.clone()),
        };
        let shown = self.shown(&Ty::Record(whole.clone()));
        self.forced_absent.push(ForcedAbsent {
            label: label.to_string(),
            span,
            message: violation.message(&shown, op),
        });
    }

    /// Whether `ty` fails `kind` by its own shape, whatever its variables turn
    /// out to be and whichever of its open fields end up present.
    fn never_meets(&self, ty: &Ty, kind: Kind) -> bool {
        match (self.resolve(ty), kind) {
            (Ty::Var(_) | Ty::Variant(_), _) => false,
            (Ty::Int, Kind::Quot) => true,
            (
                Ty::Int | Ty::Float,
                Kind::Eq | Kind::Numeric | Kind::Ordered | Kind::Literal | Kind::Quot,
            ) => false,
            (Ty::Str, Kind::Eq | Kind::Appendable) => false,
            (Ty::Bool | Ty::Unit, Kind::Eq) => false,
            (Ty::Record(row), Kind::Eq | Kind::Numeric | Kind::Quot) => {
                self.row_never_meets(&row, kind)
            }
            (Ty::Rec(_, body), Kind::Eq) => self.never_meets(&body, kind),
            _ => true,
        }
    }

    fn row_never_meets(&self, row: &Row, kind: Kind) -> bool {
        match self.resolve_row(row) {
            Row::Extend { field, rest, .. } => {
                self.never_meets(&field, kind) || self.row_never_meets(&rest, kind)
            }
            Row::Maybe { rest, .. } => self.row_never_meets(&rest, kind),
            Row::Empty | Row::Var(_) => false,
        }
    }

    /// A variant is a list when its tags are only `Empty` and `Link`. An open
    /// row may still grow, so its tail is held to the same tags.
    fn constrain_list(&mut self, row: &Row) -> Result<(), Violation> {
        let mut cursor = self.resolve_row(row);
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
                    cursor = self.resolve_row(&rest);
                }
            }
        }
    }

    fn add_kind(&mut self, map: KindMap, var: TypeVar, kind: Kind) -> Result<(), Violation> {
        let table = match map {
            KindMap::Ty => &mut self.kinds,
            KindMap::Row => &mut self.row_kinds,
        };
        let kinds = table.entry(var).or_default().with(kind);
        if kinds.conflicts() {
            return Err(Violation {
                kind,
                offender: Offender::Both,
            });
        }
        table.insert(var, kinds);
        Ok(())
    }

    #[cold]
    fn report_violation(
        &mut self,
        span: Span,
        violation: &Violation,
        whole: &Ty,
        op: Option<&str>,
    ) {
        let whole = self.shown(whole);
        self.errors
            .push(GoatError::new(span, violation.message(&whole, op)));
    }

    /// Require `ty` to satisfy `kind` for the operator `op` at `span`. Returns
    /// whether it does.
    fn require(&mut self, ty: &Ty, kind: Kind, op: BinOp, span: Span) -> bool {
        self.sort_site = Some((span, Some(op.symbol())));
        let verdict = self.constrain(ty, Kinds::of(kind));
        self.sort_site = None;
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
        let quantified: Vec<TypeVar> = scheme
            .vars
            .iter()
            .chain(&binders)
            .copied()
            .filter(|v| !carried || !(self.subst.contains_key(v) || self.row_subst.contains_key(v)))
            .collect();
        let mapping: HashMap<TypeVar, TypeVar> = quantified
            .into_iter()
            .map(|v| (v, self.fresh_id()))
            .collect();
        for (old, new) in &mapping {
            match self.origins.get(old).copied() {
                Some(origin) => self.origins.insert(*new, origin),
                None => self.origins.remove(new),
            };
            if let Some(banned) = self.lacks.get(old).cloned() {
                self.lacks.insert(*new, banned);
            }
            if let Some(kinds) = self.kinds.get(old).copied() {
                self.kinds.insert(*new, kinds);
            }
            if let Some(kinds) = self.row_kinds.get(old).copied() {
                self.row_kinds.insert(*new, kinds);
            }
        }
        let Some(carried) = symbol.and_then(|symbol| self.carried.get(&symbol)) else {
            return subst_vars(&scheme.ty, &mapping);
        };
        let reheld = carried.reheld;
        for h in carried.held.clone() {
            self.held.push(Held {
                field: subst_vars(&h.field, &mapping),
                value: subst_vars(&h.value, &mapping),
                rest: subst_row(&h.rest, &mapping),
                ..h
            });
        }
        if reheld {
            self.reheld_ty(&scheme.ty, &mapping)
        } else {
            subst_vars(&scheme.ty, &mapping)
        }
    }

    /// `ty` renamed by `mapping`, with each entry whose presence the mapping
    /// renames given a field of its own and a held equation to the renamed
    /// field: a use of the scheme is as open as the entry was (ADR 0033).
    fn reheld_ty(&mut self, ty: &Ty, mapping: &HashMap<TypeVar, TypeVar>) -> Ty {
        match ty {
            Ty::Var(v) => Ty::Var(mapping.get(v).copied().unwrap_or(*v)),
            Ty::Func(args, ret) => Ty::Func(
                args.iter().map(|a| self.reheld_ty(a, mapping)).collect(),
                Arc::new(self.reheld_ty(ret, mapping)),
            ),
            Ty::Record(row) => Ty::Record(self.reheld_row(row, mapping)),
            Ty::Variant(row) => Ty::Variant(self.reheld_row(row, mapping)),
            Ty::Rec(binder, body) => Ty::Rec(
                mapping.get(binder).copied().unwrap_or(*binder),
                Arc::new(self.reheld_ty(body, mapping)),
            ),
            other => other.clone(),
        }
    }

    fn reheld_row(&mut self, row: &Row, mapping: &HashMap<TypeVar, TypeVar>) -> Row {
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
                field: Arc::new(self.reheld_ty(field, mapping)),
                method: Arc::new(self.reheld_ty(method, mapping)),
                at: *at,
                rest: Arc::new(self.reheld_row(rest, mapping)),
            },
            Row::Maybe {
                label,
                pres,
                field,
                method,
                rest,
            } => {
                let renamed = mapping.get(pres).copied();
                let pres = renamed.unwrap_or(*pres);
                let field = self.reheld_ty(field, mapping);
                let method = Arc::new(self.reheld_ty(method, mapping));
                let rest = Arc::new(self.reheld_row(rest, mapping));
                let field = if renamed.is_some() {
                    let own = self.fresh();
                    let span = self.cursor.unwrap_or(Span::new(0, 0));
                    self.hold(label, pres, &own, &field, &rest, span, &Copied::Instance);
                    own
                } else {
                    field
                };
                Row::Maybe {
                    label: label.clone(),
                    pres,
                    field: Arc::new(field),
                    method,
                    rest,
                }
            }
        }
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
            inf.resolve(ty).free_vars(&mut vars);
            vars.iter().any(|v| quantified.contains(v))
        };
        let held: Vec<Held> = self
            .held
            .iter()
            .filter(|h| mentions(self, &h.field) || mentions(self, &h.value))
            .map(|h| Held {
                field: self.resolve(&h.field),
                value: self.resolve(&h.value),
                rest: self.resolve_row(&h.rest),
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
        // A value that is the receiver of the literal being inferred (a method
        // call's result bound to a temporary) stays that variable: opening it
        // would copy the whole record type into every use.
        if let Ty::Var(var) = self.resolve(ty)
            && self.self_defs.contains_key(&var)
        {
            return Scheme::mono(Ty::Var(var));
        }
        let resolved = self.finish(ty);
        let mut in_ty = BTreeSet::new();
        resolved.free_vars(&mut in_ty);
        in_ty.retain(|v| open_literals || !self.is_literal(*v));
        if !in_ty.is_empty() {
            self.sync_env_vars();
            let in_selves = self.self_def_vars();
            in_ty.retain(|v| {
                !self.env_mentions(*v) && !in_selves.contains(v) && !self.lone_vars.contains_key(v)
            });
        }
        Scheme {
            vars: in_ty.into_iter().collect(),
            ty: resolved,
        }
    }

    /// The variables inside the records receiver variables stand for. A method
    /// reaches them through `self`, which the environment holds as one
    /// variable, so generalizing must leave them alone too.
    fn self_def_vars(&self) -> BTreeSet<TypeVar> {
        let mut out = BTreeSet::new();
        for (var, def) in &self.self_defs {
            self.resolve(def).free_vars(&mut out);
            out.insert(*var);
        }
        out
    }

    fn bind_env(&mut self, symbol: Symbol, scheme: Scheme) {
        self.unbind_env(&symbol);
        match &scheme.ty {
            Ty::Var(v) if scheme.vars.is_empty() && !self.subst.contains_key(v) => {
                self.lone_vars.entry(*v).or_default().insert(symbol);
            }
            _ => {
                self.open_env.insert(symbol);
            }
        }
        self.env.insert(symbol, scheme);
    }

    fn unbind_env(&mut self, symbol: &Symbol) -> Option<Scheme> {
        let scheme = self.env.remove(symbol)?;
        self.open_env.remove(symbol);
        self.unindex(symbol);
        if let Ty::Var(v) = &scheme.ty
            && let Some(symbols) = self.lone_vars.get_mut(v)
        {
            symbols.remove(symbol);
            if symbols.is_empty() {
                self.lone_vars.remove(v);
            }
        }
        Some(scheme)
    }

    /// Bind `var`, which moves any symbol of exactly that type out of
    /// `lone_vars`: its type is no longer just the variable.
    fn bind_var(&mut self, var: TypeVar, ty: Rc<Ty>) {
        self.subst.insert(var, ty);
        if let Some(symbols) = self.lone_vars.remove(&var) {
            self.open_env.extend(symbols);
        }
    }

    /// Whether an open environment symbol, other than as a quantified
    /// variable of its own, mentions `var`. Exact after [`Self::sync_env_vars`].
    fn env_mentions(&self, var: TypeVar) -> bool {
        self.var_users.get(&var).is_some_and(|users| {
            users
                .iter()
                .any(|symbol| self.env.get(symbol).is_some_and(|s| !s.vars.contains(&var)))
        })
    }

    /// Bring `var_users` up to date: index symbols that became open, and
    /// re-resolve those mentioning a variable bound since the last sync. A
    /// symbol's free variables change only when one of them is bound, so the
    /// work follows the bindings made, not the size of the environment.
    fn sync_env_vars(&mut self) {
        let mut stale: HashSet<Symbol> = std::mem::take(&mut self.open_env);
        let newly_bound = std::mem::take(&mut self.subst.newly_bound)
            .into_iter()
            .chain(std::mem::take(&mut self.row_subst.newly_bound));
        for var in newly_bound {
            if let Some(users) = self.var_users.get(&var) {
                stale.extend(users.iter().copied());
            }
        }
        for symbol in stale {
            self.unindex(&symbol);
            let Some(scheme) = self.env.get(&symbol) else {
                continue;
            };
            let mut free = BTreeSet::new();
            self.resolve(&scheme.ty).free_vars(&mut free);
            let quantified: HashSet<&TypeVar> = scheme.vars.iter().collect();
            if free.iter().all(|v| quantified.contains(v)) {
                continue;
            }
            for var in &free {
                self.var_users.entry(*var).or_default().insert(symbol);
            }
            self.open_vars.insert(symbol, free.into_iter().collect());
        }
    }

    fn unindex(&mut self, symbol: &Symbol) {
        for var in self.open_vars.remove(symbol).unwrap_or_default() {
            if let Some(users) = self.var_users.get_mut(&var) {
                users.remove(symbol);
                if users.is_empty() {
                    self.var_users.remove(&var);
                }
            }
        }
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
                let ty = self.fresh();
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
                    self.shown(&model)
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
                    self.shown(&other)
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
                            self.shown(&ret)
                        ),
                    );
                }
            }
            other => self.contract_error(
                &contract.draw,
                format!(
                    "draw must be a function of the model, like program(model); this is `{}`",
                    self.shown(&other)
                ),
            ),
        }

        if let Some(function) = self.finish(&model).find_plain_func() {
            let function = self.shown(function);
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
                    self.shown(event)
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
            self.row_subst.insert(var, Rc::new(Row::Empty));
        }
    }

    /// `draw`'s shapes come from the host's vocabulary, each with the payload
    /// the host reads.
    fn check_shapes(&mut self, binding: &ContractBinding, shapes: &Ty, vocab: &Vocab) {
        // A list literal types each element on its own; unifying with one list
        // type makes every element the same `Shape`.
        let (item, binder) = (self.fresh(), self.fresh_id());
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
            let binder = self.fresh_id();
            if let (Some(payload), Some(expected)) =
                (field_of(&row, tag), vocab.shape_payload(tag, binder))
            {
                let what = format!("the host's `{tag}` shape needs");
                self.unify_vocab(binding, payload, &expected, &what);
            }
        }
        if let Some(var) = tail {
            self.row_subst.insert(var, Rc::new(Row::Empty));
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
        let expected = self.shown(expected);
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
        self.cursor = Some(expr.span);
        let mut ty = self.infer_kind(expr);
        self.report_spent_ids(expr.span);
        if !self.within_term_budget(&ty) {
            self.errors.push(GoatError::too_complex(
                expr.span,
                "program too complex: the type of this expression is larger than the checker handles",
            ));
            ty = self.fresh();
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
            .filter(|(_, ty)| !self.within_unfold_budget(ty))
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
        let finish = || self.within_finished_budget(ty).then(|| self.finish(ty));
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

    /// [`Self::within_unfold_budget`] for a type of the final substitution,
    /// sharing what earlier calls measured.
    fn within_finished_budget(&self, ty: &Ty) -> bool {
        let budget = Budget::for_unfolding();
        let sizes = std::mem::take(&mut *self.finished_sizes.borrow_mut());
        let mut extent = Extent::new(self, &budget, sizes);
        let within = extent.ty(ty, 0).is_some();
        *self.finished_sizes.borrow_mut() = extent.sizes;
        within
    }

    fn within_unfold_budget(&self, ty: &Ty) -> bool {
        self.spend_on_ty(ty, &Budget::for_unfolding()).is_some()
    }

    /// Whether `ty`, followed through the substitution, has at most
    /// [`MAX_TYPE_TERMS`] terms and nests at most [`MAX_TYPE_DEPTH`] deep.
    /// Counting stops once the budget is spent, so the cost is bounded however
    /// large the type is.
    fn within_term_budget(&self, ty: &Ty) -> bool {
        self.spend_on_ty(ty, &Budget::for_type()).is_some()
    }

    fn spend_on_ty(&self, ty: &Ty, budget: &Budget) -> Option<()> {
        Extent::new(self, budget, Sizes::default())
            .ty(ty, 0)
            .map(drop)
    }

    fn spend_on_row(&self, row: &Row, budget: &Budget) -> Option<()> {
        Extent::new(self, budget, Sizes::default())
            .row(row, 0)
            .map(drop)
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
        for (symbol, ty) in seeds {
            let scheme = self.generalize(&ty, true);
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
            let found = self.undecided_as_int(self.resolve(&ty));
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
                    None => self.fresh(),
                }
            }
            ExprKind::Foreign { params, ret, .. } => Ty::func(
                params.iter().copied().map(Ty::from).collect(),
                Ty::from(*ret),
            ),
            ExprKind::Func { params, body } => {
                // A parameter is not a requirement, so it has no origin.
                self.cursor = None;
                let mut arg_tys: Vec<Ty> = params.iter().map(|_| self.fresh()).collect();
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
            ExprKind::Builtin(Builtin::Print) => self.print_ty(),
            ExprKind::Builtin(Builtin::Trap) => {
                self.errors.push(GoatError::new(
                    expr.span,
                    "`trap` stops the program, so call it with a message: `trap(\"...\")`",
                ));
                self.fresh()
            }
            ExprKind::Trap(_) => self.fresh(),
            ExprKind::Record { fields } => self.infer_record(fields, expr.span),
            ExprKind::Spread { base, fields } => self.infer_spread(base, fields),
            ExprKind::Restrict { record, labels } => self.infer_restrict(expr.span, record, labels),
            ExprKind::Field { record, label } => {
                let record_ty = self.infer(record);
                self.cursor = Some(expr.span);
                let field_ty = self.fresh();
                let method = self.fresh();
                if self.dots.callees.contains(&expr.id) || self.dots.takes.contains_key(&expr.id) {
                    self.field_flags.insert(expr.id, method.clone());
                }
                let rest = self.fresh_row();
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
                    rest: Arc::new(self.fresh_row()),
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
        match self.resolve(ty) {
            Ty::Int => Some(End::Fixed(Scalar::Int)),
            Ty::Float => Some(End::Fixed(Scalar::Float)),
            Ty::Var(v) if !self.self_defs.contains_key(&v) => Some(End::Var(v)),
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
                .filter_map(|ty| match self.resolve(ty) {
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
            let floor = self.kinds.get(&var).is_some_and(|kinds| kinds.is_quot());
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
        let binder = self.fresh_id();
        let args: Vec<TypeVar> = (0..group.params).map(|_| self.fresh_id()).collect();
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
        let Ty::Record(payload) = self.resolve(field_of(&row, tag)?) else {
            return None;
        };
        field_of(&payload, &index.to_string()).cloned()
    }

    /// The message for two scalar types, `None` when either is anything more
    /// involved.
    fn clash_message(&self, prefix: &str, earlier: &Ty, later: &Ty) -> Option<String> {
        let (earlier, later) = (
            self.shown(earlier).to_string(),
            self.shown(later).to_string(),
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
            self.require(&ty, Kind::Eq, op, expr.span);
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
        match self.resolve(ty) {
            Ty::Int | Ty::Float => true,
            Ty::Var(v) => {
                !self.self_defs.contains_key(&v)
                    && self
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
            None => self.fresh(),
        };
        if self.is_certainly_number(&item) {
            self.require_number(&self.resolve(&slot_ty));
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
        match self.resolve(ty) {
            Ty::Int | Ty::Float => true,
            Ty::Var(v) => self.is_scalar(v),
            _ => false,
        }
    }

    /// Narrow a variable that flows beside a number from `Numeric`, which a
    /// record also satisfies, to a number. A clash is reported when the flow
    /// is solved.
    fn require_number(&mut self, ty: &Ty) {
        if matches!(ty, Ty::Var(_)) {
            let _ = self.constrain(ty, Kinds::of(Kind::Ordered));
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
        let (ra, rb) = (self.resolve(a), self.resolve(b));
        match (&ra, &rb) {
            (Ty::Int, Ty::Int) | (Ty::Float, Ty::Float) => return None,
            (Ty::Int, Ty::Float) | (Ty::Float, Ty::Int) => return Some(Ty::Float),
            _ => {}
        }
        let is_var = |ty: &Ty| matches!(ty, Ty::Var(v) if !self.self_defs.contains_key(v));
        let decided = |ty: &Ty| matches!(ty, Ty::Int | Ty::Float);
        let numeric = self.may_be_number(&ra) || self.may_be_number(&rb);
        let open = (is_var(&ra) || decided(&ra)) && (is_var(&rb) || decided(&rb));
        if !(numeric && open) {
            unify_eagerly(self);
            return None;
        }
        let slot = self.fresh();
        if let Some(kinds) = kinds {
            let _ = self.constrain(&slot, kinds);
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
        if self.require(ty, Kind::Ordered, op, span) && matches!(self.resolve(ty), Ty::Var(_)) {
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
        self.cursor = Some(span);
        let ret = self.fresh();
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
                    .then(|| std::mem::replace(&mut arg_tys[0], self.fresh()));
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
        let flag = self.resolve(&flag);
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
            let (resolved_param, resolved_arg) = (self.resolve(param), self.resolve(arg));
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
        let var = self.fresh_id();
        self.kinds.insert(var, Kinds::of(Kind::Literal));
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
            .kinds
            .iter()
            .filter(|(var, kinds)| kinds.is_scalar() && !generalized.contains(var))
            .map(|(var, _)| *var)
            .collect();
        for var in undecided {
            let floor = self.kinds.get(&var).is_some_and(|kinds| kinds.is_quot());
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
            match self.undecided_as_int(self.resolve(ty).unfold_head()) {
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
        match self.resolve(flag) {
            Ty::Var(v) => {
                self.subst.insert(v, Rc::new(PLAIN));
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
                    if self.resolve(&method) == PLAIN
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

    fn print_ty(&mut self) -> Ty {
        Ty::func(vec![self.fresh()], Ty::Unit)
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
        let slots: Vec<Ty> = fields.iter().map(|_| self.fresh()).collect();
        let tail = self.fresh_row();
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
        let receiver = self.fresh_id();
        self.self_defs
            .insert(receiver, Rc::new(Ty::Record(self_row)));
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
        if let Ty::Func(params, ret) = self.resolve(ty)
            && params
                .first()
                .is_some_and(|p| self.resolve(p) == Ty::Var(receiver))
            && self.resolve(&ret) == Ty::Var(receiver)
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
        let def = self.self_defs[&receiver].clone();
        if !self.within_unfold_budget(&def) || tys.iter().any(|ty| !self.within_unfold_budget(ty)) {
            return self.abandon_receiver(receiver, slots, span);
        }
        let record = self.resolve(&def);
        let owns: Vec<Ty> = fields
            .iter()
            .zip(tys)
            .filter(|((_, value), _)| is_method(value))
            .map(|(_, ty)| abstract_receiver(&self.resolve(ty), &record, receiver))
            .collect();
        let methods = fields
            .iter()
            .zip(slots)
            .filter(|((_, value), _)| is_method(value));
        for (((_, value), slot), own) in methods.zip(&owns) {
            self.unify(slot, own, value.span);
        }
        if !self.within_unfold_budget(&def) || slots.iter().any(|ty| !self.within_unfold_budget(ty))
        {
            return self.abandon_receiver(receiver, slots, span);
        }
        let binder = self.fresh_id();
        let Ty::Record(receiver_row) = self.resolve(&def) else {
            unreachable!("a record's receiver is a record")
        };
        let body = fields.iter().zip(flags).zip(slots).rev().fold(
            self.resolve_row(&row_after(&receiver_row, fields.len())),
            |rest, (((label, _), flag), slot)| Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: Arc::new(self.resolve(slot)),
                method: Arc::new(flag.clone()),
                rest: Arc::new(rest),
            },
        );
        let recursive = Ty::Rec(
            binder,
            Arc::new(Ty::Record(body).substitute(receiver, &Ty::Var(binder))),
        );
        self.self_defs.remove(&receiver);
        self.bind_var(receiver, Rc::new(recursive));
        slots.to_vec()
    }

    /// Give up on the receiver of a literal whose methods' types have grown
    /// past [`MAX_UNFOLDED_TERMS`] before they could be folded: resolving them
    /// would take longer than the program is worth.
    fn abandon_receiver(&mut self, receiver: TypeVar, slots: &[Ty], span: Span) -> Vec<Ty> {
        self.self_defs.remove(&receiver);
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
        let receiver = match &*self.head(&base_ty) {
            Ty::Var(var) if self.self_defs.contains_key(var) => Some(*var),
            _ => None,
        };
        let tail = self.fresh_row();
        match self.resolve_head(&base_ty) {
            Ty::Record(_) | Ty::Var(_) => {
                self.unify(&base_ty, &Ty::Record(tail.clone()), base.span)
            }
            other => self.errors.push(GoatError::new(
                base.span,
                format!("`...` copies a record, but this is `{other}`"),
            )),
        }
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
        let mut row = self.resolve_row(&tail);
        for (label, ty, span) in field_tys {
            row = self.override_field(row, label, ty, span, &copied);
        }
        let copy = Ty::Record(row);
        match receiver {
            Some(var) if self.resolve(&self.self_defs[&var]) == self.resolve(&copy) => Ty::Var(var),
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
        match self.resolve_row(&row) {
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
                let mut banned = self.lacks.get(&v).cloned().unwrap_or_default();
                if !banned.contains(label) {
                    let pres = self.fresh_id();
                    let rest = self.fresh_row();
                    let kinds = self.row_kinds.get(&v).copied().unwrap_or_default();
                    banned.insert(label.to_string());
                    self.lack(&rest, &banned);
                    if let Row::Var(r) = &rest {
                        self.row_kinds.insert(*r, kinds);
                    }
                    // Through unify, not a bare bind: `{...s, next: s}` puts
                    // `s`'s own row variable in the field, which needs a knot.
                    // A field that mentions its own record's row would need a
                    // knot the moment the entry exists, not when it turns out
                    // present.
                    let field = if self.occurs_deep(v, &ty) {
                        ty.clone()
                    } else {
                        let field = self.fresh();
                        self.hold(label, pres, &field, &ty, &rest, span, copied);
                        field
                    };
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
        let (shown_old, shown_new) = (self.shown(old), self.shown(new));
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
        self.held.push(Held {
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
        while !self.held.is_empty() {
            let mut open = Vec::new();
            let mut progressed = false;
            for mut h in std::mem::take(&mut self.held) {
                match self.resolve(&Ty::Var(h.pres)) {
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
            progressed |= self.decide_clashing(&mut open);
            self.held = open;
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
                .all(|&at| self.row_lacks(&open[at].rest, &open[at].label))
            {
                continue;
            }
            let (shown_a, shown_b) = (self.shown(&a), self.shown(&b));
            self.forced_absent.push(ForcedAbsent {
                label: label.clone(),
                span: open[members[0]].span,
                message: format!(
                    "`{label}` is a `{shown_a}` in one record and a `{shown_b}` in the other, so neither can have it"
                ),
            });
            self.subst.insert(pres, Rc::new(ABSENT));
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
                if self.fields_clash(a, b) {
                    return Some(((*a).clone(), (*b).clone()));
                }
            }
        }
        None
    }

    /// Decide what the held equations of presences still open mean at a
    /// binding that generalizes: a presence the environment does not mention
    /// is treated as possibly present, so its equations are unified together
    /// (an equation that cannot hold is an error). The environment's own
    /// presences keep theirs for a later statement.
    fn decide_held(&mut self) {
        self.sweep_held();
        if self.held.is_empty() {
            return;
        }
        self.sync_env_vars();
        let held = std::mem::take(&mut self.held);
        let (kept, free): (Vec<Held>, Vec<Held>) =
            held.into_iter().partition(|h| self.env_mentions(h.pres));
        self.held = kept;
        for h in free {
            self.keep_field_type(&h.label, &h.field, &h.value, h.span, &h.copied);
        }
        self.sweep_held();
    }

    /// `record` minus `labels`: the record must have each, and the result is
    /// the rest of its row.
    fn infer_restrict(&mut self, span: Span, record: &Expr, labels: &[String]) -> Ty {
        let record_ty = self.infer(record);
        let tail = self.fresh_row();
        let mut expected = tail.clone();
        for label in labels.iter().rev() {
            expected = Row::Extend {
                at: Default::default(),
                label: label.clone(),
                field: Arc::new(self.fresh()),
                method: Arc::new(self.fresh()),
                rest: Arc::new(expected),
            };
        }
        self.unify(&record_ty, &Ty::Record(expected), span);
        let banned = labels.iter().cloned().collect();
        if let Some(label) = self.lack(&tail, &banned) {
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
                let open = Ty::Variant(self.fresh_row());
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
            let binder = self.fresh_id();
            let args: Vec<TypeVar> = (0..group.params).map(|_| self.fresh_id()).collect();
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
        result.map_or_else(|| self.fresh(), |(ty, _)| ty)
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
                let ty = self.fresh();
                self.bind_binder(binder.symbol, &ty);
                ty
            }
            PatternPayload::Fields(fields) => {
                let mut row = Row::Empty;
                for (label, binder) in fields.iter().rev() {
                    let ty = self.fresh();
                    self.bind_binder(binder.symbol, &ty);
                    row = Row::Extend {
                        at: Default::default(),
                        label: label.clone(),
                        field: Arc::new(ty),
                        method: Arc::new(self.fresh()),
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
            rest: Arc::new(self.fresh_row()),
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
            self.row_subst.insert(var, Rc::new(Row::Empty));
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

fn occurs(var: TypeVar, ty: &Ty) -> bool {
    match ty {
        Ty::Var(v) => *v == var,
        Ty::Func(args, ret) => args.iter().any(|a| occurs(var, a)) || occurs(var, ret),
        Ty::Record(row) | Ty::Variant(row) => occurs_row(var, row),
        Ty::Rec(_, body) => occurs(var, body),
        _ => false,
    }
}

/// Where a mention sits, as the cycle through it would see it. A cycle is
/// guarded when it passes through a variant payload, or through both a record
/// field and a function type (parameter or result).
#[derive(Clone, Copy, Default)]
struct Guard {
    tag: bool,
    field: bool,
    func: bool,
}

impl Guard {
    fn tag(self) -> Self {
        Self { tag: true, ..self }
    }
    fn field(self) -> Self {
        Self {
            field: true,
            ..self
        }
    }
    fn func(self) -> Self {
        Self { func: true, ..self }
    }
    fn guarded(self) -> bool {
        self.tag || (self.field && self.func)
    }
}

/// `row`, which sits under the recursive types `bound` (outermost first), with
/// each of their binders replaced by the type it names. A mention under a
/// binder carries that binder in its prefix; unfolding makes it comparable to
/// the same mention outside.
fn unfolded(row: &Row, kind: RowKind, bound: &[&Ty]) -> Row {
    if bound.is_empty() {
        return row.clone();
    }
    let closed = bound.iter().rev().fold(kind.wrap(row.clone()), |ty, rec| {
        let Ty::Rec(binder, _) = rec else { return ty };
        ty.substitute(*binder, rec)
    });
    match closed {
        Ty::Record(row) | Ty::Variant(row) => row,
        _ => unreachable!("substitution keeps the constructor"),
    }
}

/// Whether `ty` is the mention `hole` names, up to unfolding the enclosing
/// recursive types `bound`.
fn is_mention(ty: &Ty, hole: &Hole, bound: &[&Ty]) -> bool {
    match (hole, ty) {
        (Hole::Mention(kind @ RowKind::Record, m), Ty::Record(row))
        | (Hole::Mention(kind @ RowKind::Variant, m), Ty::Variant(row)) => {
            row_shape(row) == row_shape(m) && unfolded(row, *kind, bound) == *m
        }
        _ => false,
    }
}

/// Replace the mentions of `hole` in `ty` with `with`, but only the guarded
/// ones (see [`Guard`]); `at` says where `ty` already sits and `bound` which
/// recursive types enclose it. A mention left behind is a cycle that is not
/// guarded.
fn plug<'a>(ty: &'a Ty, hole: &Hole, with: &Ty, at: Guard, bound: &mut Vec<&'a Ty>) -> Ty {
    if at.guarded()
        && (matches!(ty, Ty::Var(v) if *hole == Hole::Ty(*v)) || is_mention(ty, hole, bound))
    {
        return with.clone();
    }
    match ty {
        Ty::Func(args, ret) => Ty::Func(
            args.iter()
                .map(|a| plug(a, hole, with, at.func(), bound))
                .collect(),
            Arc::new(plug(ret, hole, with, at.func(), bound)),
        ),
        Ty::Record(row) => Ty::Record(plug_row(row, hole, with, at.field(), bound)),
        Ty::Variant(row) => Ty::Variant(plug_row(row, hole, with, at.tag(), bound)),
        Ty::Rec(binder, body) => {
            bound.push(ty);
            let body = plug(body, hole, with, at, bound);
            bound.pop();
            Ty::Rec(*binder, Arc::new(body))
        }
        other => other.clone(),
    }
}

/// [`plug`] over the fields of a row, which already sit at `at`.
fn plug_row<'a>(row: &'a Row, hole: &Hole, with: &Ty, at: Guard, bound: &mut Vec<&'a Ty>) -> Row {
    match row {
        Row::Extend {
            label,
            field,
            method,
            at: origin,
            rest,
        } => Row::Extend {
            label: label.clone(),
            field: Arc::new(plug(field, hole, with, at, bound)),
            method: method.clone(),
            at: *origin,
            rest: Arc::new(plug_row(rest, hole, with, at, bound)),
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
            field: Arc::new(plug(field, hole, with, at, bound)),
            method: method.clone(),
            rest: Arc::new(plug_row(rest, hole, with, at, bound)),
        },
        other => other.clone(),
    }
}

/// The row, unfolded (see [`unfolded`]), of the first `kind` type at a guarded
/// position whose row ends in the row variable `x`.
fn find_mention<'a>(
    row: &'a Row,
    x: TypeVar,
    kind: RowKind,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
) -> Option<Row> {
    let (Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. }) = row else {
        return None;
    };
    find_mention_in(field, x, kind, at, bound).or_else(|| find_mention(rest, x, kind, at, bound))
}

fn find_mention_in<'a>(
    ty: &'a Ty,
    x: TypeVar,
    kind: RowKind,
    at: Guard,
    bound: &mut Vec<&'a Ty>,
) -> Option<Row> {
    match ty {
        Ty::Func(args, ret) => args
            .iter()
            .find_map(|t| find_mention_in(t, x, kind, at.func(), bound))
            .or_else(|| find_mention_in(ret, x, kind, at.func(), bound)),
        Ty::Record(row) | Ty::Variant(row) => {
            let is_variant = matches!(ty, Ty::Variant(_));
            if at.guarded()
                && is_variant == (kind == RowKind::Variant)
                && row_shape(row).1 == Some(x)
            {
                return Some(unfolded(row, kind, bound));
            }
            let inner = if is_variant { at.tag() } else { at.field() };
            find_mention(row, x, kind, inner, bound)
        }
        Ty::Rec(_, body) => {
            bound.push(ty);
            let found = find_mention_in(body, x, kind, at, bound);
            bound.pop();
            found
        }
        _ => None,
    }
}

/// `row` with its tail replaced by `tail`.
fn replace_tail(row: &Row, tail: Row) -> Row {
    match row {
        Row::Extend {
            label,
            field,
            method,
            at,
            rest,
        } => Row::Extend {
            label: label.clone(),
            field: field.clone(),
            method: method.clone(),
            at: *at,
            rest: Arc::new(replace_tail(rest, tail)),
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
            field: field.clone(),
            method: method.clone(),
            rest: Arc::new(replace_tail(rest, tail)),
        },
        _ => tail,
    }
}

/// The labels of a resolved row, and its tail variable if the row is open.
fn row_shape(row: &Row) -> (Vec<String>, Option<TypeVar>) {
    let mut labels = Vec::new();
    let mut cursor = row;
    loop {
        match cursor {
            Row::Extend { label, rest, .. } | Row::Maybe { label, rest, .. } => {
                labels.push(label.clone());
                cursor = rest;
            }
            Row::Var(v) => return (labels, Some(*v)),
            Row::Empty => return (labels, None),
        }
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

/// `row` without its first `n` fields.
fn row_after(row: &Row, n: usize) -> Row {
    match row {
        Row::Extend { rest, .. } | Row::Maybe { rest, .. } if n > 0 => row_after(rest, n - 1),
        other => other.clone(),
    }
}

pub(crate) fn field_of<'a>(row: &'a Row, label: &str) -> Option<&'a Ty> {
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

fn tag_list(tags: &[String], conjunction: &str) -> String {
    let quoted: Vec<String> = tags.iter().map(|t| format!("`{t}`")).collect();
    match quoted.as_slice() {
        [] => "nothing".to_string(),
        [only] => only.clone(),
        [init @ .., last] => format!("{} {conjunction} {last}", init.join(", ")),
    }
}

/// What a spread copies, for the message when it would change a field's type.
#[derive(Clone)]
enum Copied {
    Named(String),
    Anonymous,
    /// An open entry of a scheme's type, held again at a use of the scheme:
    /// the mismatch is the plain one.
    Instance,
}

fn count(n: usize, noun: &str) -> String {
    format!("{n} {noun}{}", if n == 1 { "" } else { "s" })
}

fn occurs_row(var: TypeVar, row: &Row) -> bool {
    match row {
        Row::Empty => false,
        Row::Var(v) => *v == var,
        Row::Extend { field, rest, .. } | Row::Maybe { field, rest, .. } => {
            occurs(var, field) || occurs_row(var, rest)
        }
    }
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

pub(crate) fn subst_vars(ty: &Ty, mapping: &HashMap<TypeVar, TypeVar>) -> Ty {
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

fn subst_row(row: &Row, mapping: &HashMap<TypeVar, TypeVar>) -> Row {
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

/// A bare unifier for timing harnesses: the checker's own `unify_ty`, with no
/// program around it.
#[doc(hidden)]
pub struct UnifyHarness(Inferer);

#[doc(hidden)]
impl UnifyHarness {
    /// `first_free` must exceed every type variable id the caller will use.
    pub fn new(first_free: TypeVar) -> UnifyHarness {
        UnifyHarness(Inferer {
            next: first_free,
            ..Inferer::default()
        })
    }

    pub fn unify(&mut self, a: &Ty, b: &Ty) {
        self.0.unify(a, b, Span::new(0, 0));
    }

    pub fn error_count(&self) -> usize {
        self.0.errors.len()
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
        Inferer {
            next: 1000,
            ..Inferer::default()
        }
    }

    #[test]
    fn resolve_leaves_a_variable_its_enclosing_binder_shadows() {
        let mut inf = inferer();
        inf.unify(&Ty::Var(7), &Ty::Str, SPAN);
        let shadowed = chain(7, "Link", Row::Empty);
        assert_eq!(inf.resolve(&shadowed), shadowed);
        let outside = Ty::func(vec![Ty::Var(7)], shadowed.clone());
        assert_eq!(
            inf.resolve(&outside),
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
        let resolved = inf.resolve(&through);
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
        let mut inf = Inferer {
            next: TypeVar::MAX - 3,
            ..Inferer::default()
        };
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
        let mut inf = Inferer {
            next: TypeVar::MAX,
            ..Inferer::default()
        };
        assert_eq!(inf.fresh_id(), TypeVar::MAX);
        assert_eq!(inf.fresh_id(), TypeVar::MAX);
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
        assert_eq!(inf.resolve_row(&Row::Var(1)), inf.resolve_row(&Row::Var(2)));
        assert_eq!(inf.assumed.len, 0);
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
        let resolved = inf.finish(&Ty::Var(1));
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
            assert!(!inf.subst.contains_key(&1));
        }
    }

    #[test]
    fn a_row_variable_mentioned_only_in_its_own_payload_becomes_recursive() {
        let mut inf = inferer();
        let row = extend("Link", Ty::Variant(Row::Var(1)), Row::Var(2));
        inf.unify_row(&Row::Var(1), &row, SPAN, RowKind::Variant);
        assert!(inf.errors.is_empty());
        let resolved = inf.finish(&Ty::Variant(Row::Var(1)));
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
        assert!(inf.subst.contains_key(&2));
        assert!(
            !inf.errors[0].message.contains("Str"),
            "{}",
            inf.errors[0].message
        );
    }

    #[test]
    fn a_store_read_at_a_mark_ignores_later_and_replaced_bindings() {
        let mut inf = inferer();
        inf.subst.insert(1, Rc::new(Ty::Int));
        let mark = inf.mark();
        inf.subst.insert(2, Rc::new(Ty::Bool));
        inf.subst.insert(1, Rc::new(Ty::Str));
        inf.subst.view(mark.tys);
        assert_eq!(inf.resolve(&Ty::Var(1)), Ty::Int);
        assert_eq!(inf.resolve(&Ty::Var(2)), Ty::Var(2));
        inf.subst.view(Trail::MAX);
        assert_eq!(inf.resolve(&Ty::Var(1)), Ty::Str);
        assert_eq!(inf.resolve(&Ty::Var(2)), Ty::Bool);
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
            inf.unify_row(&Row::Var(1), &row, SPAN, kind);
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
        inf.subst.insert(1, Rc::new(Ty::Int));
        let rec = Ty::Rec(
            5,
            Arc::new(Ty::Variant(extend(
                "A",
                Ty::Record(extend("0", Ty::Var(1), extend("1", Ty::Var(5), Row::Empty))),
                Row::Empty,
            ))),
        );
        let Ty::Rec(_, body) = inf.resolve(&rec) else {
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
        inf.constrain(ty, Kinds::of(Kind::Appendable))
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
        let v = inf.fresh();
        assert_eq!(appendable(&mut inf, &v), Ok(()));
        inf.unify(&v, &Ty::Str, SPAN);
        assert!(inf.errors.is_empty(), "{:?}", inf.errors);

        let w = inf.fresh();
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
        let (a, b) = (inf.fresh(), inf.fresh());
        appendable(&mut inf, &a).unwrap();
        inf.constrain(&b, Kinds::of(Kind::Numeric)).unwrap();
        inf.unify(&a, &b, SPAN);
        assert_eq!(
            inf.errors[0].message,
            "this would have to be both a number and a string or list"
        );

        let mut inf = inferer();
        let (a, b) = (inf.fresh(), inf.fresh());
        inf.constrain(&a, Kinds::of(Kind::Eq)).unwrap();
        inf.constrain(&b, Kinds::of(Kind::Numeric)).unwrap();
        inf.unify(&a, &b, SPAN);
        inf.unify(&b, &Ty::Int, SPAN);
        assert!(inf.errors.is_empty(), "{:?}", inf.errors);
        let func = Ty::func(vec![Ty::Int], Ty::Int);
        let c = inf.fresh();
        inf.constrain(&c, Kinds::of(Kind::Eq)).unwrap();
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
        inf.constrain(&record, Kinds::of(Kind::Numeric)).unwrap();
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
            let below = Ty::Var(var - 1);
            inf.subst
                .insert(var, Rc::new(Ty::Func(vec![below.clone()], Arc::new(below))));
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
        assert!(inf.within_unfold_budget(&small));
        assert!(!inf.within_unfold_budget(&huge));
        assert!(!inf.within_term_budget(&small));
    }

    #[test]
    fn finished_types_share_what_was_measured_without_changing_the_verdict() {
        let mut inf = inferer();
        let small = doubled(&mut inf, 12);
        let huge = doubled(&mut inf, 60);
        for _ in 0..2 {
            assert!(inf.within_finished_budget(&small));
            assert!(!inf.within_finished_budget(&huge));
            assert!(inf.within_finished_budget(&small));
        }
    }

    #[test]
    fn the_occurs_check_searches_a_shared_part_once() {
        let mut inf = inferer();
        let huge = doubled(&mut inf, 60);
        assert!(!inf.occurs_deep(999, &huge));
        inf.subst.insert(0, Rc::new(Ty::Var(999)));
        assert!(inf.occurs_deep(999, &huge));
    }

    #[test]
    fn resolving_keeps_the_parts_the_substitution_leaves_alone() {
        let mut inf = inferer();
        let receiver = Arc::new(Ty::Record(extend("n", Ty::Int, Row::Empty)));
        let before = Ty::Func(vec![Ty::Var(1)], Arc::clone(&receiver));
        inf.subst.insert(1, Rc::new(Ty::Bool));
        let Ty::Func(args, after) = inf.resolve(&Ty::Func(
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
        inf.subst
            .insert(1, Rc::new(Ty::Func(vec![Ty::Var(2)], Arc::new(Ty::Int))));
        assert_eq!(
            inf.resolve(&Ty::Var(1)),
            Ty::Func(vec![Ty::Var(2)], Arc::new(Ty::Int))
        );
        inf.subst.insert(2, Rc::new(Ty::Str));
        assert_eq!(
            inf.resolve(&Ty::Var(1)),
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
