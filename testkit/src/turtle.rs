//! The turtle host, which every test that names no host of its own runs under.

use goat_checker::lower::{Lowered, lower_with_vocab};
use goat_checker::{Checked, GoatError, Vocab, check_with_vocab};
use goat_interface::turtle;
use goat_interface::{HostInterface, HostKind};

/// The turtle's complete prelude: the standard library, its `foreign`
/// declarations and its key decoder.
pub const PRELUDE: &str = turtle::PRELUDE;

pub fn vocab() -> Vocab {
    turtle::vocab()
}

pub fn interface() -> HostInterface {
    HostInterface::of(HostKind::Turtle)
}

/// Check `source` under `prelude` against the turtle's vocabulary.
pub fn check_with_prelude(prelude: &str, source: &str) -> Result<Checked, Vec<GoatError>> {
    check_with_vocab(prelude, &vocab(), source)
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
