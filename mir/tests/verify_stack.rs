//! A browser compiles on the caller's stack, which holds a few thousand frames. These hold the
//! verifier to a small stack on a long block, and to the order it reports a block's leaks in.

use goat_mir::*;
use goat_testkit::mir_build::*;
use goat_testkit::stack::{BUILDING_STACK, on_a_stack};

/// Less than one call a binding needs for the block here.
const SMALL_STACK: usize = 256 << 10;

const LINKS: u32 = 10_000;

const RECORD: LayoutId = LayoutId(0);
const PAIR: LayoutId = LayoutId(2);

fn record() -> Expr {
    Expr::AllocRecord(RECORD, vec![int(1)])
}

#[test]
fn a_long_block_verifies_on_a_small_stack() {
    on_a_stack(BUILDING_STACK, || {
        let p = program(vec![func(MTy::Int, long_block(LINKS))]);
        assert_eq!(on_a_stack(SMALL_STACK, || verify(&p)), Ok(()));
    });
}

#[test]
fn leaks_are_reported_from_the_innermost_scope_out() {
    let pair = Expr::AllocRecord(PAIR, vec![record(), record()]);
    let take = Expr::TakeFields(
        Local(1),
        vec![(0, Local(9)), (1, Local(5))],
        Box::new(let_(2, record(), int(0))),
    );
    let mut p = program(vec![func(MTy::Int, let_(0, record(), let_(1, pair, take)))]);
    let field = MTy::Ptr(HeapKind::Record(RECORD));
    p.layouts.push(Layout::Record(vec![field, field]));
    let leaked: Vec<ErrorKind> = verify(&p)
        .expect_err("every cell leaks")
        .into_iter()
        .map(|e| e.kind)
        .collect();
    assert_eq!(leaked, [2, 5, 9, 1, 0].map(|x| ErrorKind::Leak(Local(x))));
}
