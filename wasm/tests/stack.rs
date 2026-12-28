//! A browser compiles on the caller's stack, which holds a few thousand frames.

use goat_mir::*;
use goat_testkit::mir_build::*;
use goat_testkit::stack::{BUILDING_STACK, on_a_stack};
use goat_wasm::emit;

/// Less than one call a link needs for the block here.
const SMALL_STACK: usize = 512 << 10;

#[test]
fn a_long_block_emits_on_a_small_stack() {
    on_a_stack(BUILDING_STACK, || {
        let p = program(vec![func(MTy::Int, long_block(10_000))]);
        assert_eq!(verify(&p), Ok(()));
        on_a_stack(SMALL_STACK, || emit(&p)).expect("program emits");
    });
}
