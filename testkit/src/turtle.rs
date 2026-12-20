//! The turtle host, which every test that names no host of its own runs under.

use goat_checker::lower::{Lowered, PreludeLowered, lower_with_vocab};
use goat_checker::{Checked, GoatError, Vocab, check_lowered, check_with_stats as check_stats};
use goat_interface::turtle;
use goat_interface::{HostInterface, HostKind};
use goat_unify::stats::Stats;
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
        check_lowered(LOWERED.as_ref().map_err(Clone::clone)?, source, stats)
    } else {
        check_stats(prelude, &vocab(), source, stats)
    }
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
