//! Hindley-Milner type inference over the [`hir`].
//!
//! The inferer walks the tree, generating equality constraints and solving each at once through
//! `goat_unify`'s `Unifier::unify`, which maintains a substitution from type and row variables to
//! types and rows. Declarations are generalized so let-bound names are polymorphic; function
//! parameters stay monomorphic within the body.
//!
//! Records use row types with scoped-label unification (Leijen): unifying a record carrying field
//! `l` against another surfaces `l` in the other row, extending an open row (one ending in a row
//! variable) when needed, then unifies the field types and the remaining rows. Field access
//! unifies the record against an open row `{l: t | rest}`, so it accepts any record that has at
//! least field `l`.
//!
//! Variants are the dual, on the same rows: a label is a tag and its field type is the payload.
//! Constructing a tag yields an open row `[Circle: Number | ρ]`; each `match` arm extends the
//! scrutinee's row with its tag, and a `match` without `else` then closes it.
//!
//! A cycle in a type is allowed only when it passes through a variant payload (`Link(1, rest)`
//! where `rest` is the same list type). Binding a variable to a type that mentions it then
//! records a [`Ty::Rec`] instead of failing the occurs check; any other cycle (`f(f)`) stays an
//! error. The substitution itself stays acyclic, so `Unifier::resolve` terminates structurally.

mod bindings;
mod calls;
mod contract;
mod diagnose;
mod expr;
mod held;
mod numbers;
mod quotient;
mod records;
mod scheme;
mod tasks;

use crate::error::GoatError;
use crate::hir::{Expr, ExprId, Interactive, Span, Symbol};
use crate::kinds::Kinds;
use crate::lower::{DotCall, Take};
use crate::partition::Partition;
use crate::ty::{self, Group, Scheme, Ty, TypeVar};
use crate::vocab::Vocab;
use goat_unify::env::track::EnvTracker;
use goat_unify::stats::Stats;
use goat_unify::unifier::{Held, IdMap, Unifier};
use quotient::{Division, Quotients};
use scheme::infer_with_variable_markers;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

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
        let mut text = ty::show(ty, &ty::Names::for_messages(&self.groups));
        ty::name_variables([&mut text]);
        text
    }
}

/// What inference reads of the lowering and the source: the dot-call side tables, the
/// user source their spans point into, the named groups and the pruned prelude's matches.
#[derive(Default)]
pub struct ProgramFacts {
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

impl ProgramFacts {
    pub fn new(
        calls: HashMap<ExprId, DotCall>,
        takes: HashMap<ExprId, Take>,
        source: String,
    ) -> Self {
        let callees = calls.values().map(|call| call.callee).collect();
        ProgramFacts {
            calls,
            takes,
            source,
            callees,
            pruned_matches: HashSet::new(),
            groups: Vec::new(),
        }
    }
}

/// Infer `root`. A program that may be interactive has its three contract
/// bindings unified into the shape ADR 0015 gives them, over the
/// events and shapes of `vocab`.
pub fn infer_program(
    root: &Expr,
    interactive: Option<&Interactive>,
    vocab: &Vocab,
    dots: ProgramFacts,
    stats: &mut Stats,
) -> Result<Typed, Vec<GoatError>> {
    match infer_partial(root, interactive, vocab, dots, stats) {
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
    dots: ProgramFacts,
    stats: &mut Stats,
) -> (Typed, Vec<GoatError>) {
    let groups = dots.groups.clone();
    let now = Quotients::deciding(Division::Now, false);
    let mut pass = infer_with_variable_markers(root, interactive, vocab, dots, now, stats);
    if !pass.errors.is_empty() && pass.forced_at_a_division {
        let divisions_wait = Quotients::deciding(Division::Later, false);
        pass = pass.again(root, interactive, vocab, divisions_wait, stats);
    }
    if !pass.errors.is_empty() && pass.forced_at_a_call {
        let all_wait = Quotients::deciding(Division::Later, true);
        pass = pass.again(root, interactive, vocab, all_wait, stats);
    }
    let Pass {
        mut typed,
        mut errors,
        ..
    } = pass;
    typed.groups = groups;
    for error in &mut errors {
        let labels = error.labels.iter_mut().map(|label| &mut label.message);
        ty::name_variables(std::iter::once(&mut error.message).chain(labels));
    }
    (typed, errors)
}

/// What one run of inference over a program found.
struct Pass {
    typed: Typed,
    errors: Vec<GoatError>,
    forced_at_a_division: bool,
    forced_at_a_call: bool,
    dots: ProgramFacts,
}

impl Pass {
    /// Infer the program over, keeping the new answer when its errors are fewer of these.
    fn again(
        mut self,
        root: &Expr,
        interactive: Option<&Interactive>,
        vocab: &Vocab,
        quotients: Quotients,
        stats: &mut Stats,
    ) -> Pass {
        let next =
            infer_with_variable_markers(root, interactive, vocab, self.dots, quotients, stats);
        let is_fewer = next.errors.len() < self.errors.len();
        if is_fewer && next.errors.iter().all(|e| self.errors.contains(e)) {
            (self.typed, self.errors) = (next.typed, next.errors);
        }
        self.forced_at_a_call |= next.forced_at_a_call;
        self.dots = next.dots;
        self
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
    groups: Partition,
    /// Per group root: the members mentioned but not yet inferred.
    uninferred: Vec<usize>,
    /// Per group root: all its members.
    members: Vec<Vec<Symbol>>,
}

impl Deferred {
    fn add(&mut self, member: Symbol, uninferred: usize) -> usize {
        let at = self.groups.push();
        self.uninferred.push(uninferred);
        self.members.push(vec![member]);
        self.node.insert(member, at);
        at
    }

    fn union(&mut self, a: usize, b: usize) {
        let (a, b) = (self.groups.find(a), self.groups.find(b));
        if a == b {
            return;
        }
        let (big, small) = if self.members[a].len() >= self.members[b].len() {
            (a, b)
        } else {
            (b, a)
        };
        self.groups.attach(small, big);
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
    /// Variables of `held` that another scheme of the same recursive group quantifies.
    siblings: Vec<TypeVar>,
}

/// The unifier and the diagnostics its failures become: the pair every unification writes to,
/// so they travel together. A method on [`Solver`] borrows only this field, leaving `scope` and
/// `flows` free beside it.
#[derive(Default)]
struct Solver {
    u: Unifier,
    diag: Diagnostics,
    quotients: Quotients,
}

/// The inferer's state, one part per responsibility. A function takes the parts it reads or
/// writes, so its signature shows what it touches.
#[derive(Default)]
struct Inferer {
    solver: Solver,
    /// The final shape of each variable's type, once inference is over and
    /// the substitution no longer changes: a receiver mentioned at every
    /// method is finished once and shared.
    finished: RefCell<IdMap<TypeVar, Option<Ty>>>,
    scope: Scope,
    blocks: Blocks,
    flows: Flows,
    dots: ProgramFacts,
    methods: Methods,
    out: Outputs,
}

/// The names in scope and what each is bound to.
#[derive(Default)]
struct Scope {
    env: HashMap<Symbol, Scheme>,
    /// Which `env` symbols mention which variables, as of the last sync, and the symbols to
    /// read again at the next one. Generalizing asks about a handful of variables, so it
    /// looks them up here instead of collecting the whole environment's variables, which costs
    /// the environment's size at every binding.
    tracker: EnvTracker,
    /// The equations and open entries each generalized binding hands to its
    /// uses.
    carried: HashMap<Symbol, Carried>,
    /// Computed `=` bindings that keep a monotype where a value would have
    /// been generalized, by their name.
    restricted: HashMap<Symbol, String>,
}

/// The function bindings of a block that are inferred together.
#[derive(Default)]
struct Blocks {
    /// The function bindings of the blocks being inferred that are seeded but
    /// not generalized yet, by the block they belong to.
    pending: HashMap<Symbol, u32>,
    /// The blocks seeded so far, to name the next one.
    seeded: u32,
    /// The function bindings whose bodies are being inferred, innermost last.
    frames: Vec<MemberFrame>,
}

/// The scalar joins (ADR 0040).
#[derive(Default)]
struct Flows {
    /// Recorded and not yet solved.
    pending: Vec<Flow>,
    /// The flows of each recursive-group member inferred but not generalized,
    /// solved with the group.
    members: HashMap<Symbol, Vec<Flow>>,
}

/// What a dot call or a `::` take settles about the method it names.
#[derive(Default)]
struct Methods {
    /// The type `self` takes in the method the next `Func` is, set just before
    /// inferring it.
    self_ty: Option<Ty>,
    /// The method flag of each `Field` a dot call or a `::` names.
    field_flags: HashMap<ExprId, Ty>,
    /// The argument spans of the call whose callee is the `r::f` inferred next.
    take_args: Option<(ExprId, Vec<Span>)>,
    /// The `r::f` takes that named a method and were reported.
    reported_takes: HashSet<ExprId>,
}

/// Everything a message needs: the errors so far, and the context that words them.
#[derive(Default)]
struct Diagnostics {
    errors: Vec<GoatError>,
    /// How a message writes a type: variables as markers [`ty::name_variables`] later
    /// turns into letters, and groups by name.
    names: ty::Names,
    /// The call whose arguments are being unified, the only place an error
    /// borrows an origin. An origin inside the call adds nothing.
    call: Option<Span>,
    params: HashMap<Symbol, String>,
    /// Where each parameter (or field path off one) was first used, for the
    /// message when a later use disagrees.
    first_uses: HashMap<(Symbol, String), Span>,
    /// A parameter given a function literal right at its call, by the text of
    /// that literal and of the body the call's function runs.
    literal_args: HashMap<Symbol, (String, String)>,
    /// The parameter names of the plain functions written in record literals,
    /// by field label, for the hint a dot call on one gives.
    plain_fns: HashMap<String, Vec<String>>,
}

/// What inference hands to later phases.
#[derive(Default)]
struct Outputs {
    node_types: HashMap<ExprId, Ty>,
    node_spans: HashMap<ExprId, Span>,
    schemes: HashMap<Symbol, Scheme>,
    binders: HashMap<Symbol, Ty>,
    constructed: Vec<(String, Span)>,
    matched: HashSet<String>,
}

#[cfg(test)]
mod tests;
