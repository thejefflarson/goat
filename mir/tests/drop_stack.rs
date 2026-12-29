//! A long block is a chain as deep as it is long, wherever it sits, and dropping a program must
//! not take native stack for each link.

use goat_mir::*;
use goat_testkit::mir_build::*;
use goat_testkit::stack::{BUILDING_STACK, on_a_stack};

/// Less than one call a link needs for the blocks here.
const SMALL_STACK: usize = 256 << 10;

fn drops_on_a_small_stack(around: impl FnOnce(Expr) -> Expr + Send) {
    on_a_stack(BUILDING_STACK, || {
        let p = program(vec![func(MTy::Int, around(long_block(10_000)))]);
        on_a_stack(SMALL_STACK, || drop(p));
    });
}

#[test]
fn a_long_block_that_is_a_bindings_value_drops() {
    drops_on_a_small_stack(|block| let_(0, block, local(0)));
}

#[test]
fn a_long_block_inside_a_branch_drops() {
    drops_on_a_small_stack(|block| if_(boolean(true), block, int(0)));
}

#[test]
fn a_long_block_under_an_unpacking_drops() {
    drops_on_a_small_stack(|block| Expr::Unpack(Local(0), 1, vec![Local(1)], Box::new(block)));
}
