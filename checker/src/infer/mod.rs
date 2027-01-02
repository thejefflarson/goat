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
mod flowed;
mod held;
mod hints;
mod numbers;
mod quotient;
mod records;
mod scheme;
mod settle;
mod shadow;
mod stand_in;
mod tasks;
mod tries;
mod wrapped;

use crate::error::{ErrorKind, GoatError};
use crate::hir::{Expr, ExprId, Interactive, Span, Symbol};
use crate::invariant::required;
use crate::kinds::Kinds;
use crate::lower::{DotCall, Known, Take};
use crate::ty::{self, Group, Scheme, Ty, TypeVar};
use crate::vocab::Vocab;
use flowed::Flowed;
use goat_unify::env::track::EnvTracker;
use goat_unify::stats::Stats;
use goat_unify::unifier::{Held, IdMap, Unifier};
use scheme::infer_with_variable_markers;
use settle::{Flows, Unsolved};
use std::cell::{OnceCell, RefCell};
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
    /// A use of a name that had no type to read, which only a program that
    /// did not lower cleanly has.
    untyped_use: Option<Span>,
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
    /// Each prelude tag the program replaces, with the program's group.
    pub replaced: HashMap<String, Arc<Group>>,
    /// What the lowered tree's symbols and generated nodes are.
    pub known: Known,
    /// The tag values whose type is known before they are reached.
    tag_types: HashMap<At, TagValue>,
    divided_fields: DividedFields,
    /// The expressions whose types the caller reads, so no other is written out. `None` reads
    /// every one.
    pub reads: Option<HashSet<ExprId>>,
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
            replaced: HashMap::new(),
            known: Known::default(),
            tag_types: HashMap::new(),
            divided_fields: DividedFields::default(),
            reads: None,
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
    match infer_reworded(root, interactive, vocab, dots, stats, Refused::Untyped) {
        (Some(typed), errors) if errors.is_empty() => {
            debug_assert_eq!(typed.untyped_use, None, "a use is typed before its binding");
            Ok(typed)
        }
        (_, errors) => Err(errors),
    }
}

/// Whether a refused program's types are wanted beside its errors. Writing them out can cost
/// far more than finding the errors did.
#[derive(Clone, Copy, PartialEq)]
enum Refused {
    Typed,
    Untyped,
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
    let (typed, errors) = infer_reworded(root, interactive, vocab, dots, stats, Refused::Typed);
    (required(typed, "the types that were asked for"), errors)
}

/// Infer `root`, and again where that words a refusal better. The types are `None` only for a
/// refused program under [`Refused::Untyped`].
fn infer_reworded(
    root: &Expr,
    interactive: Option<&Interactive>,
    vocab: &Vocab,
    mut dots: ProgramFacts,
    stats: &mut Stats,
    refused: Refused,
) -> (Option<Typed>, Vec<GoatError>) {
    let groups = dots.groups.clone();
    let (mut typed, mut errors, mut late) =
        infer_with_variable_markers(root, interactive, vocab, &mut dots, stats, refused);
    // A method or a text found in a field `/` had already made a `Float` reads as a mismatch.
    // Leaving the field unknown words it as the other operators do. It can also accept the
    // program, so only the words of another refusal are taken.
    if late.divided_unknown_field && !errors.is_empty() {
        dots.divided_fields = DividedFields::Numeric;
        let (_, reworded, again) =
            infer_with_variable_markers(root, interactive, vocab, &mut dots, stats, refused);
        if !reworded.is_empty() && !gives_up_more(&reworded, &errors) {
            (errors, late) = (reworded, again);
        } else {
            dots.divided_fields = DividedFields::Float;
        }
    }
    // Only a refused program is inferred again, for its messages: a tag value's type that was
    // known too late to explain its other uses is known from the start.
    let LateTagTypes { sure, guessed, .. } = late;
    let mut reinfer = |known: &[TagType]| {
        dots.tag_types.clear();
        for known in known {
            let at = place(known.at);
            dots.tag_types
                .entry(at)
                .or_insert_with(|| known.value.clone());
        }
        let (retyped, reworded, _) =
            infer_with_variable_markers(root, interactive, vocab, &mut dots, stats, refused);
        (!reworded.is_empty()).then_some((retyped, reworded))
    };
    if !sure.is_empty()
        && let Some(again) = reinfer(&sure)
    {
        (typed, errors) = again;
    }
    // A guess can make what follows read worse, a record's fields being unknown the next time,
    // so those words are kept only where they explain more.
    if !guessed.is_empty()
        && let Some(again) = reinfer(&[sure, guessed].concat())
        && explains_more(&again.1, &errors)
    {
        (typed, errors) = again;
    }
    if let Some(typed) = &mut typed {
        typed.groups = groups;
    }
    for error in &mut errors {
        let labels = error.labels.iter_mut().map(|label| &mut label.message);
        ty::name_variables(std::iter::once(&mut error.message).chain(labels));
    }
    errors
        .iter_mut()
        .chain(typed.iter_mut().flat_map(|typed| &mut typed.warnings))
        .for_each(GoatError::unmark_tags);
    (typed, errors)
}

/// Whether fewer errors of `new` than of `old` are bare mismatches, and `new` gives up on no
/// more of the program.
fn explains_more(new: &[GoatError], old: &[GoatError]) -> bool {
    count(new, ErrorKind::Mismatch) < count(old, ErrorKind::Mismatch) && !gives_up_more(new, old)
}

fn gives_up_more(new: &[GoatError], old: &[GoatError]) -> bool {
    count(new, ErrorKind::ResourceLimit) > count(old, ErrorKind::ResourceLimit)
}

fn count(errors: &[GoatError], kind: ErrorKind) -> usize {
    errors.iter().filter(|e| e.kind == kind).count()
}

/// A scalar `producer` that a `slot` must accept, `Int` widening to `Float`.
struct Flow {
    producer: Ty,
    slot: Ty,
    span: Span,
    /// Whether `/` asked for it, so a parameter behind it that nothing makes whole is a `Float`.
    divided: bool,
}

impl Flow {
    fn types(&self) -> [&Ty; 2] {
        [&self.producer, &self.slot]
    }
}

/// What the slot of the tag value at a span has to hold.
#[derive(Clone)]
struct TagType {
    at: Span,
    value: TagValue,
}

/// A [`Span`] as a map key.
type At = (usize, usize, bool);

fn place(span: Span) -> At {
    (span.start, span.end, span.in_prelude())
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum TagValue {
    /// A number, a text or a truth value.
    Scalar(Ty),
    /// A number that may be whole or a fraction.
    Number,
    /// The labels of a record. The types of its fields belong to the inference that found it.
    Record(Vec<String>),
}

/// What `/` makes of a record's field that nothing has typed yet.
#[derive(Clone, Copy, Default, PartialEq)]
enum DividedFields {
    #[default]
    Float,
    /// A number or a record of numbers, only to word a refusal.
    Numeric,
}

/// What an inference found that another one can put into better words.
#[derive(Default)]
struct LateTagTypes {
    /// Of the values whose own flow failed, against a plain type.
    sure: Vec<TagType>,
    /// Of records, and of values that only share the type some other flow failed on.
    guessed: Vec<TagType>,
    divided_unknown_field: bool,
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
    /// What every stand-in scheme type returns.
    filler: OnceCell<Arc<Ty>>,
    scope: Scope,
    flows: Flows,
    dots: ProgramFacts,
    methods: Methods,
    /// The `?`s of each program being inferred, innermost last.
    answers: Vec<Vec<tries::Try>>,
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
    /// The prelude's tag names the program has replaced.
    replaced: HashSet<String>,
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
    /// The flows of unknowns, for a clash that one explains.
    flowed: Flowed,
    /// From [`ProgramFacts`].
    tag_types: HashMap<At, TagValue>,
    /// From [`ProgramFacts`].
    divided_fields: DividedFields,
    /// Whether `/` met a field that nothing had typed yet.
    divided_unknown_field: bool,
    /// Where the value of each one-value tag stands, and its type.
    tag_values: Vec<(Span, Ty)>,
    /// Those found to be an option or result after their slot had a plain type.
    late_tag_types: Vec<TagType>,
    /// The types a flow failed to join to an option or result, for the tag values that became
    /// one of them before that.
    late_shapes: HashSet<TagValue>,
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
    untyped_use: Option<Span>,
}

#[cfg(test)]
mod tests;
