use crate::turtle::lower_with_prelude;
use goat_checker::Expr;

/// The lowered tree of a program that lowers without errors.
pub fn lowered_root(prelude: &str, source: &str) -> Expr {
    let lowered = lower_with_prelude(prelude, source)
        .unwrap_or_else(|e| panic!("{source:?} does not parse: {e:?}"));
    assert!(
        lowered.errors.is_empty(),
        "{source:?} lowers with errors: {:?}",
        lowered.errors
    );
    lowered.root
}
