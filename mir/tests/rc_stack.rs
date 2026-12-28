//! A browser compiles on the caller's stack, which holds a few thousand frames.

use goat_mir::*;
use goat_testkit::mir_build::*;
use goat_testkit::stack::{BUILDING_STACK, on_a_stack};

/// Enough for the recursive drop of the body that reference counting replaces, and less than
/// one call a link needs to rewrite it.
const SMALL_STACK: usize = 4 << 20;

#[test]
fn a_long_block_is_reference_counted_on_a_small_stack() {
    on_a_stack(BUILDING_STACK, || {
        let mut p = program(vec![func(MTy::Int, long_block(10_000))]);
        on_a_stack(SMALL_STACK, || insert_rc(&mut p));
        assert_eq!(verify(&p), Ok(()));
    });
}
