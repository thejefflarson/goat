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

/// The `foreign` declarations of the turtle host.
pub const TURTLE_VOCAB: &str = include_str!("../../prelude/turtle.goat");

/// The built-in definitions every program starts with under the turtle host.
pub const PRELUDE: &str = concat!(
    include_str!("../../prelude/prelude.goat"),
    "\n",
    include_str!("../../prelude/turtle.goat"),
    "\n",
    include_str!("../../prelude/turtle_keys.goat"),
);

/// Parse, name-resolve, and type-check `source` with the prelude in scope.
///
/// Returns every diagnostic found. Lowering (name resolution) and inference
/// errors are reported together; parse errors are returned without the rest. The
/// binding-order check runs only on a program that type-checks.
pub fn check(source: &str) -> Result<Checked, Vec<GoatError>> {
    check_with_prelude(PRELUDE, source)
}

/// Like [`check`], with `prelude` standing in for the built-in one. The program
/// is checked against the turtle's vocabulary, so a prelude that offers
/// interactive programs must define its decoders, as [`PRELUDE`] does.
pub fn check_with_prelude(prelude: &str, source: &str) -> Result<Checked, Vec<GoatError>> {
    check_with_vocab(prelude, &Vocab::turtle(), source)
}

/// Like [`check_with_prelude`], against the vocabulary of a host: the events
/// `update` may handle, the shapes `draw` may return and the keys they carry.
/// `prelude` must already hold the goat source of `vocab`'s decoders.
pub fn check_with_vocab(
    prelude: &str,
    vocab: &Vocab,
    source: &str,
) -> Result<Checked, Vec<GoatError>> {
    check_with_stats(prelude, vocab, source, &mut Stats::default())
}

/// [`check_with_vocab`] that adds what the unifier counted to `stats`, accepted or not.
pub fn check_with_stats(
    prelude: &str,
    vocab: &Vocab,
    source: &str,
    stats: &mut Stats,
) -> Result<Checked, Vec<GoatError>> {
    let checked = check_pruning(prelude, vocab, source, true, stats)?;
    export::shadow(&checked);
    Ok(checked)
}

/// [`check_with_vocab`], inferring the whole prelude unless `prune`. A
/// run-once program whose final value is not a number, boolean, string or unit
/// is shown by the prelude's `print`, which pruning would otherwise drop, so
/// such a program is checked again with `print` kept.
fn check_pruning(
    prelude: &str,
    vocab: &Vocab,
    source: &str,
    prune: bool,
    stats: &mut Stats,
) -> Result<Checked, Vec<GoatError>> {
    let checked = check_keeping(prelude, vocab, source, prune, &[], stats)?;
    let shown = checked.interactive.is_none()
        && matches!(
            checked.typed.root_ty,
            Ty::Record(_) | Ty::Variant(_) | Ty::Func(..) | Ty::Rec(..)
        );
    if prune && shown {
        return check_keeping(prelude, vocab, source, prune, &["print"], stats);
    }
    Ok(checked)
}

fn check_keeping(
    prelude: &str,
    vocab: &Vocab,
    source: &str,
    prune: bool,
    keep: &[&str],
    stats: &mut Stats,
) -> Result<Checked, Vec<GoatError>> {
    vocab.validate().map_err(|message| {
        vec![GoatError::new(
            hir::Span::new(0, 0),
            format!("the host's vocabulary is invalid: {message}"),
        )]
    })?;
    let lowered = lower::lower_with_vocab(prelude, vocab, source)?;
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
    let mut dots = infer::DotCalls::new(lowered.dot_calls, lowered.takes, source.to_string());
    dots.pruned_matches = matched;
    dots.groups = lowered.groups;
    let mut typed = infer::infer_program(&root, lowered.interactive.as_ref(), vocab, dots, stats)?;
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

#[cfg(test)]
mod pruning {
    use super::*;
    use crate::hir::walk::for_each_node;
    use std::time::Instant;

    fn full(source: &str) -> Result<Checked, Vec<GoatError>> {
        check_pruning(
            PRELUDE,
            &Vocab::turtle(),
            source,
            false,
            &mut Stats::default(),
        )
    }

    fn pruned(source: &str) -> Result<Checked, Vec<GoatError>> {
        check_pruning(
            PRELUDE,
            &Vocab::turtle(),
            source,
            true,
            &mut Stats::default(),
        )
    }

    fn bound_names(checked: &Checked) -> Vec<String> {
        let mut names = Vec::new();
        for_each_node(&checked.root, &mut |e| {
            if let hir::ExprKind::Let { name, .. } = &e.kind {
                names.push(name.clone());
            }
        });
        names
    }

    /// `ty` with its type variables renumbered by first appearance: pruning
    /// leaves fewer variables in play, so their ids shift.
    fn canonical(ty: Option<&Ty>) -> Option<String> {
        let text = ty?.to_string();
        let mut out = String::new();
        let mut seen: Vec<String> = Vec::new();
        let mut rest = text.as_str();
        while let Some(at) = rest.find('t') {
            let (before, after) = rest.split_at(at);
            let digits: String = after[1..]
                .chars()
                .take_while(char::is_ascii_digit)
                .collect();
            let boundary =
                !before.ends_with(|c: char| (c.is_alphanumeric() && c != 'μ') || c == '_');
            out.push_str(before);
            if boundary && !digits.is_empty() {
                let at = seen.iter().position(|d| *d == digits).unwrap_or_else(|| {
                    seen.push(digits.clone());
                    seen.len() - 1
                });
                out.push_str(&format!("t{at}"));
                rest = &after[1 + digits.len()..];
            } else {
                out.push('t');
                rest = &after[1..];
            }
        }
        out.push_str(rest);
        Some(out)
    }

    fn assert_same_result(label: &str, source: &str) {
        match (full(source), pruned(source)) {
            (Ok(full), Ok(pruned)) => {
                assert_eq!(full.typed.warnings, pruned.typed.warnings, "{label}");
                assert_eq!(
                    canonical(Some(&full.typed.root_ty)),
                    canonical(Some(&pruned.typed.root_ty)),
                    "{label}"
                );
                let mut compared = 0;
                for_each_node(&pruned.root, &mut |e| {
                    if e.span.file == hir::FileId::User {
                        compared += 1;
                        assert_eq!(
                            canonical(full.typed.node_types.get(&e.id)),
                            canonical(pruned.typed.node_types.get(&e.id)),
                            "{label}: node at {:?}",
                            e.span
                        );
                    }
                });
                assert!(compared > 0 || source.trim().is_empty(), "{label}");
            }
            (Err(full), Err(pruned)) => assert_eq!(full, pruned, "{label}"),
            (full, pruned) => panic!(
                "{label}: full {:?}, pruned {:?}",
                full.map(|_| ()),
                pruned.map(|_| ())
            ),
        }
    }

    #[test]
    fn pruning_changes_nothing_a_program_checks_to() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples");
        let mut sources = Vec::new();
        for dir in [dir.clone(), dir.join("canvas")] {
            for entry in std::fs::read_dir(dir).expect("examples dir") {
                let path = entry.expect("entry").path();
                if path.extension().is_some_and(|ext| ext == "goat") {
                    sources.push((
                        path.display().to_string(),
                        std::fs::read_to_string(&path).expect("example reads"),
                    ));
                }
            }
        }
        assert!(sources.len() > 20, "found {} examples", sources.len());
        for (label, source) in sources {
            assert_same_result(&label, &source);
        }
    }

    #[test]
    fn pruning_changes_no_diagnostic() {
        let cases = [
            ("unused tag", "Typo"),
            (
                "matched tag",
                "tag T = A | B\nmatch A do A then 1 B then 2 done",
            ),
            ("prelude tag", "Some(1)"),
            ("type error", "1 + \"a\""),
            ("type error through the prelude", "map(1, 2)"),
            ("unbound", "nope(1)"),
            ("shadowed prelude name", "dict = 5\ndict + 1"),
            (
                "shadowed prelude function",
                "map = program(x) do x done\nmap(2)",
            ),
            ("dict", "d = dict()\nd.set(1, 2).get(1)"),
        ];
        for (label, source) in cases {
            assert_same_result(label, source);
        }
    }

    #[test]
    fn a_tag_only_unreached_prelude_code_matches_is_not_reported_unused() {
        let source = "Found(1)";
        let warnings = pruned(source).unwrap().typed.warnings;
        assert!(warnings.is_empty(), "{warnings:?}");
        assert_eq!(full(source).unwrap().typed.warnings, warnings);
    }

    #[test]
    fn a_program_infers_only_the_prelude_it_reaches() {
        let hello = pruned("\"hello\"").unwrap();
        assert!(!bound_names(&hello).iter().any(|n| n == "dict"));
        let with_dict = pruned("dict()").unwrap();
        assert!(bound_names(&with_dict).iter().any(|n| n == "dict"));
        assert!(
            hello.typed.node_types.len() * 4 < full("\"hello\"").unwrap().typed.node_types.len()
        );
    }

    #[test]
    fn a_program_that_reaches_nothing_checks_faster_than_the_whole_prelude() {
        let best = |prune: bool| {
            (0..5)
                .map(|_| {
                    let start = Instant::now();
                    check_pruning(
                        PRELUDE,
                        &Vocab::turtle(),
                        "\"hello\"",
                        prune,
                        &mut Stats::default(),
                    )
                    .unwrap();
                    start.elapsed()
                })
                .min()
                .unwrap()
        };
        let (whole, reached) = (best(false), best(true));
        assert!(reached < whole, "pruned {reached:?}, whole {whole:?}");
    }
}
