//! The turtle host's vocabulary and `foreign` declarations. The checker holds
//! both, because it checks against the turtle when no host is named.

use crate::Vocab;

pub use goat_checker::TURTLE_VOCAB as DECLARATIONS;

pub fn vocab() -> Vocab {
    Vocab::turtle()
}
