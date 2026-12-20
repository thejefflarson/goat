//! The turtle host, which every test that names no host of its own runs under.

use goat_checker::lower::{Lowered, PreludeLowered, lower_with_vocab};
use goat_checker::{CheckOptions, Checked, GoatError, Vocab};
use goat_interface::turtle;
use goat_interface::{HostInterface, HostKind};
use goat_unify::stats::{CallClass, Stats};
use std::sync::LazyLock;

/// The turtle's complete prelude: the standard library, its `foreign`
/// declarations and its key decoder.
pub const PRELUDE: &str = turtle::PRELUDE;

pub fn vocab() -> Vocab {
    turtle::vocab()
}

pub fn interface() -> HostInterface {
    HostInterface::of(HostKind::Turtle)
}

/// The turtle's [`PRELUDE`], lowered once for every check that uses it.
static LOWERED: LazyLock<Result<PreludeLowered, Vec<GoatError>>> =
    LazyLock::new(|| goat_checker::lower_prelude(PRELUDE, &vocab()));

/// Check `source` under `prelude` against the turtle's vocabulary.
pub fn check_with_prelude(prelude: &str, source: &str) -> Result<Checked, Vec<GoatError>> {
    check_with_stats(prelude, source, &mut Stats::default())
}

/// [`check_with_prelude`] that adds what the unifier counted to `stats`.
pub fn check_with_stats(
    prelude: &str,
    source: &str,
    stats: &mut Stats,
) -> Result<Checked, Vec<GoatError>> {
    if prelude == PRELUDE {
        goat_checker::check(
            source,
            &CheckOptions::new(LOWERED.as_ref().map_err(Clone::clone)?),
            stats,
        )
    } else {
        check_with_vocab_stats(prelude, &vocab(), source, stats)
    }
}

/// Check `source` under `prelude` and `vocab`, lowering the prelude for this check alone.
pub fn check_with_vocab(
    prelude: &str,
    vocab: &Vocab,
    source: &str,
) -> Result<Checked, Vec<GoatError>> {
    check_with_vocab_stats(prelude, vocab, source, &mut Stats::default())
}

fn check_with_vocab_stats(
    prelude: &str,
    vocab: &Vocab,
    source: &str,
    stats: &mut Stats,
) -> Result<Checked, Vec<GoatError>> {
    let lowered = goat_checker::lower_prelude(prelude, vocab)?;
    goat_checker::check(source, &CheckOptions::new(&lowered), stats)
}

/// The unifier work `stats` counted, which does not depend on the machine: the top-level
/// unifications plus the record pairs they unified. Zero in a release build, whose unifier does
/// not count. `stats` must come from [`Stats::classing_calls`].
pub fn unify_work_of(stats: &Stats) -> u64 {
    let calls: u64 = [
        CallClass::Covered,
        CallClass::Maybe,
        CallClass::Rec,
        CallClass::Large,
    ]
    .into_iter()
    .map(|class| stats.calls(class))
    .sum();
    calls + stats.rows().0
}

/// Check `source` and count the [`unify_work_of`] it took.
pub fn unify_work(prelude: &str, source: &str) -> (Result<Checked, Vec<GoatError>>, u64) {
    let mut stats = Stats::classing_calls();
    let checked = check_with_stats(prelude, source, &mut stats);
    (checked, unify_work_of(&stats))
}

/// Check `source` under the turtle's prelude and vocabulary.
pub fn check(source: &str) -> Result<Checked, Vec<GoatError>> {
    check_with_prelude(PRELUDE, source)
}

/// Lower `prelude` and `source` against the turtle's vocabulary.
pub fn lower_with_prelude(prelude: &str, source: &str) -> Result<Lowered, Vec<GoatError>> {
    lower_with_vocab(prelude, &vocab(), source)
}

/// Lower `source` on its own against the turtle's vocabulary.
pub fn lower(source: &str) -> Result<Lowered, Vec<GoatError>> {
    lower_with_prelude("", source)
}
