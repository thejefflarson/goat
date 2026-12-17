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

mod bindings;
mod calls;
mod contract;
mod diagnose;
mod expr;
mod held;
mod numbers;
mod records;
mod scheme;

use crate::error::{ErrorKind, GoatError, Label};
use crate::flow::{self, Edge, End, Scalar};
use crate::hir::walk::for_each_node;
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
use goat_unify::cut;
use goat_unify::env::index::Env;
use goat_unify::env::track::{self, EnvTracker, Schemes};
use goat_unify::rec;
use goat_unify::scheme::inst;
use goat_unify::scheme::quantify::{self, Withheld};
use goat_unify::stats::Stats;
use goat_unify::subst::table::Table;
use goat_unify::types::kinds::Leaf;
use goat_unify::unifier::{
    Copied, Forced, ForcedAbsent, Held, IdMap, Raised, RowKind, Unifier, UnifyFailure, row_shape,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use bindings::*;
use diagnose::*;
use scheme::*;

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

pub fn infer(root: &Expr) -> Result<Typed, Vec<GoatError>> {
    infer_program(
        root,
        None,
        &Vocab::empty(),
        DotCalls::default(),
        &mut Stats::default(),
    )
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
    dots: DotCalls,
    stats: &mut Stats,
) -> (Typed, Vec<GoatError>) {
    let groups = dots.groups.clone();
    let (mut typed, mut errors) =
        infer_with_variable_markers(root, interactive, vocab, dots, stats);
    typed.groups = groups;
    for error in &mut errors {
        let labels = error.labels.iter_mut().map(|label| &mut label.message);
        ty::name_variables(std::iter::once(&mut error.message).chain(labels));
    }
    (typed, errors)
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
    /// How a message writes a type: variables as markers [`ty::name_variables`] later
    /// turns into letters, and groups by name.
    names: ty::Names,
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
        let names = ty::Names::default();
        inf.u
            .constrain(ty, Kinds::of(Kind::Appendable))
            .map_err(|v| v.message(ty, &names, None))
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
