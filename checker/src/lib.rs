#![cfg_attr(not(test), deny(clippy::unwrap_used, clippy::expect_used))]
//! The goat type checker: parse → lower (name resolution) → Hindley-Milner
//! inference. The entry point is [`check`].

pub mod captures;
pub mod error;
pub mod export;
pub mod flow;
pub mod hir;
pub mod infer;
mod invariant;
pub mod kinds;
pub mod lower;
mod order;
pub(crate) mod partition;
pub mod query;
pub mod ty;
pub mod vocab;

pub use captures::Target;
pub use error::{ErrorKind, GoatError, Label};
pub use hir::Expr;
pub use infer::Typed;
pub use ty::Ty;
pub use vocab::Vocab;

use goat_unify::stats::Stats;
use hir::Symbol;
use std::collections::{BTreeSet, HashMap, HashSet};

/// A successfully checked program: its name-resolved tree and inferred types.
pub struct Checked {
    pub root: Expr,
    pub typed: Typed,
    /// What each function literal captures, in `Capture` index order.
    pub captures: HashMap<Target, Vec<Symbol>>,
    /// Set when the program defines `init`, `update` and `draw`; its root then
    /// ends in the record of those three values.
    pub interactive: Option<hir::Interactive>,
    /// The host vocabulary the program was checked against.
    pub vocab: Vocab,
    /// Each tag's place in declaration order, which the derived `<` follows.
    pub tag_ranks: HashMap<String, u32>,
    /// The tags of each declared group.
    pub tag_groups: Vec<Vec<String>>,
    /// Tags named only by prelude definitions the program never reaches, which
    /// are not in `root` but still take a number.
    pub pruned_tags: BTreeSet<String>,
}

/// The standard library: the definitions every program starts with, whatever its host.
pub const STDLIB: &str = include_str!("../../prelude/prelude.goat");

/// How [`check`] runs: against which lowered prelude, and whether to infer
/// only the part of it a program reaches.
pub struct CheckOptions<'a> {
    pub prelude: &'a lower::PreludeLowered,
    /// Infer only the prelude a program reaches. A run-once program whose final
    /// value is not a number, boolean, string or unit is shown by the prelude's
    /// `print`, which pruning would otherwise drop, so such a program is checked
    /// again with `print` kept.
    pub prune: bool,
}

impl<'a> CheckOptions<'a> {
    /// Pruning options over `prelude`.
    pub fn new(prelude: &'a lower::PreludeLowered) -> Self {
        CheckOptions {
            prelude,
            prune: true,
        }
    }
}

/// Parse, name-resolve, and type-check `source` against the prelude and host
/// vocabulary of `options`, adding what the unifier counted to `stats`, accepted
/// or not. Every accepted program is also shown to certification shadowing
/// ([`export::shadow`]).
///
/// Returns every diagnostic found. Lowering (name resolution) and inference
/// errors are reported together; parse errors are returned without the rest. The
/// binding-order check runs only on a program that type-checks.
pub fn check(
    source: &str,
    options: &CheckOptions,
    stats: &mut Stats,
) -> Result<Checked, Vec<GoatError>> {
    let prelude = options.prelude;
    validate(prelude.vocab())?;
    let mut checked = check_keeping(prelude, source, options.prune, &[], stats)?;
    let shown = checked.interactive.is_none()
        && matches!(
            checked.typed.root_ty,
            Ty::Record(_) | Ty::Variant(_) | Ty::Func(..) | Ty::Rec(..)
        );
    if options.prune && shown {
        checked = check_keeping(prelude, source, options.prune, &["print"], stats)?;
    }
    export::shadow(&checked);
    Ok(checked)
}

/// Validate `vocab` and lower `prelude` against it, once, for [`check`]. `prelude`
/// must already hold the goat source of `vocab`'s decoders.
pub fn lower_prelude(
    prelude: &str,
    vocab: &Vocab,
) -> Result<lower::PreludeLowered, Vec<GoatError>> {
    validate(vocab)?;
    lower::lower_prelude(prelude, vocab)
}

fn validate(vocab: &Vocab) -> Result<(), Vec<GoatError>> {
    vocab.validate().map_err(|message| {
        vec![GoatError::new(
            hir::Span::new(0, 0),
            format!("the host's vocabulary is invalid: {message}"),
        )]
    })
}

fn check_keeping(
    prelude: &lower::PreludeLowered,
    source: &str,
    prune: bool,
    keep: &[&str],
    stats: &mut Stats,
) -> Result<Checked, Vec<GoatError>> {
    let vocab = prelude.vocab();
    let lowered = prelude.lower_user(source)?;
    if !lowered.errors.is_empty() {
        return Err(lowered.errors);
    }
    let lower::Pruned {
        root,
        matched,
        tags: pruned_tags,
    } = if prune {
        lower::prune_unreached_prelude(
            lowered.root,
            lowered.interactive.as_ref().map_or(&[], |i| &i.decoders),
            &vocab.decoders(),
            keep,
        )
    } else {
        lower::Pruned {
            root: lowered.root,
            matched: HashSet::new(),
            tags: BTreeSet::new(),
        }
    };
    let mut facts = infer::ProgramFacts::new(lowered.dot_calls, lowered.takes, source.to_string());
    facts.pruned_matches = matched;
    facts.groups = lowered.groups;
    let mut typed = infer::infer_program(&root, lowered.interactive.as_ref(), vocab, facts, stats)?;
    typed.warnings.splice(0..0, lowered.warnings);
    let generalized = typed
        .schemes
        .iter()
        .filter(|(_, scheme)| !scheme.vars.is_empty())
        .map(|(symbol, _)| *symbol)
        .collect();
    let captures = captures::capture_sets(&root, &generalized);
    // Order is judged on the names the source writes: a function still uses a
    // generalized value it names, however mono later lowers that value.
    let named = captures::capture_sets(&root, &HashSet::new());
    let errors = order::check(&root, &named);
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(Checked {
        root,
        typed,
        captures,
        interactive: lowered.interactive,
        vocab: vocab.clone(),
        tag_ranks: lowered.tag_ranks,
        tag_groups: lowered.tag_groups,
        pruned_tags,
    })
}
