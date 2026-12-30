use goat_mir::*;
use goat_testkit::mir_build::*;
use std::collections::BTreeMap;

fn kinds(p: &Program) -> Vec<ErrorKind> {
    verify(p)
        .expect_err("expected verification to fail")
        .into_iter()
        .map(|e| e.kind)
        .collect()
}

fn main_returning_int(body: Expr) -> Program {
    program(vec![func(MTy::Int, body)])
}

#[test]
fn accepts_well_formed_program() {
    // let r = {1}; let v = r.0; drop r; v
    let body = let_(
        0,
        alloc_record(1),
        let_(
            1,
            Expr::Field(Local(0), 0),
            let_(2, Expr::Drop(Local(0)), local(1)),
        ),
    );
    assert_eq!(verify(&main_returning_int(body)), Ok(()));
}

#[test]
fn accepts_dup_then_two_consumes_and_balanced_branches() {
    let body = let_(
        0,
        alloc_record(1),
        let_(
            1,
            Expr::Dup(Local(0)),
            let_(
                2,
                Expr::Drop(Local(0)),
                Expr::If(
                    Box::new(Expr::Const(Const::Bool(true))),
                    Box::new(let_(3, Expr::Drop(Local(0)), int(1))),
                    Box::new(let_(4, Expr::Drop(Local(0)), int(2))),
                ),
            ),
        ),
    );
    assert_eq!(verify(&main_returning_int(body)), Ok(()));
}

#[test]
fn rejects_type_mismatch() {
    let body = add(int(1), Expr::Const(Const::Bool(true)));
    assert_eq!(
        kinds(&main_returning_int(body)),
        [ErrorKind::TypeMismatch {
            expected: MTy::Int,
            found: MTy::Bool
        }]
    );
}

#[test]
fn rejects_double_consumed_owned_pointer() {
    // Moving r into a, then moving it again into b.
    let body = let_(
        0,
        alloc_record(1),
        let_(
            1,
            local(0),
            let_(2, local(0), let_(3, Expr::Drop(Local(1)), int(0))),
        ),
    );
    let errors = kinds(&main_returning_int(body));
    assert!(
        errors.contains(&ErrorKind::UseAfterMove(Local(0))),
        "{errors:?}"
    );
}

#[test]
fn rejects_use_after_drop() {
    let body = let_(
        0,
        alloc_record(1),
        let_(1, Expr::Drop(Local(0)), Expr::Field(Local(0), 0)),
    );
    assert_eq!(
        kinds(&main_returning_int(body)),
        [ErrorKind::UseAfterDrop(Local(0))]
    );
}

#[test]
fn rejects_leaked_pointer() {
    let body = let_(0, alloc_record(1), int(0));
    assert_eq!(
        kinds(&main_returning_int(body)),
        [ErrorKind::Leak(Local(0))]
    );
}

#[test]
fn rejects_tail_call_outside_tail_position() {
    let callee = func(MTy::Int, int(0));
    let caller = func(
        MTy::Int,
        add(Expr::TailCall(Callee::Direct(FuncId(1)), vec![]), int(1)),
    );
    let errors = kinds(&program(vec![caller, callee]));
    assert!(errors.contains(&ErrorKind::TailCallNotInTail), "{errors:?}");
}

#[test]
fn rejects_branch_that_consumes_on_one_path_only() {
    let body = let_(
        0,
        alloc_record(1),
        Expr::If(
            Box::new(Expr::Const(Const::Bool(true))),
            Box::new(let_(1, Expr::Drop(Local(0)), int(1))),
            Box::new(int(2)),
        ),
    );
    let errors = kinds(&main_returning_int(body));
    assert!(
        errors.contains(&ErrorKind::BranchOwnershipMismatch(Local(0))),
        "{errors:?}"
    );
}

#[test]
fn rejects_duplicate_and_out_of_range_switch_arms() {
    let body = let_(
        0,
        Expr::AllocVariant(VARIANT, 0, vec![]),
        let_(
            1,
            Expr::Switch(
                Local(0),
                vec![
                    (0, Expr::Const(Const::Unit)),
                    (0, Expr::Const(Const::Unit)),
                    (7, Expr::Const(Const::Unit)),
                ],
                Box::new(Expr::Const(Const::Unit)),
            ),
            let_(2, Expr::Drop(Local(0)), int(0)),
        ),
    );
    let errors = kinds(&main_returning_int(body));
    assert!(
        errors.contains(&ErrorKind::DuplicateSwitchArm(0)),
        "{errors:?}"
    );
    assert!(errors.contains(&ErrorKind::BadTag(7)), "{errors:?}");
}

#[test]
fn rejects_non_bool_condition_and_mismatched_branches() {
    let body = Expr::If(
        Box::new(int(1)),
        Box::new(int(1)),
        Box::new(Expr::Const(Const::Unit)),
    );
    let errors = kinds(&main_returning_int(body));
    assert_eq!(errors.len(), 2, "{errors:?}");
}

fn unpack_then(body: Expr) -> Program {
    let unpack = Expr::Unpack(Local(0), 1, vec![Local(1)], Box::new(body));
    main_returning_int(let_(
        0,
        Expr::AllocVariant(VARIANT, 1, vec![int(5)]),
        unpack,
    ))
}

#[test]
fn unpack_token_must_be_consumed_by_free_or_reuse() {
    let freed = let_(2, Expr::Free(Local(0)), local(1));
    assert_eq!(verify(&unpack_then(freed)), Ok(()));

    let reused = let_(
        2,
        Expr::ReuseVariant(Local(0), VARIANT, 1, vec![int(9)]),
        let_(3, Expr::Drop(Local(2)), local(1)),
    );
    assert_eq!(verify(&unpack_then(reused)), Ok(()));

    assert_eq!(
        kinds(&unpack_then(local(1))),
        vec![ErrorKind::Leak(Local(0))]
    );
}

#[test]
fn unpack_token_cannot_be_used_as_a_value() {
    let errors = kinds(&unpack_then(let_(2, Expr::Drop(Local(0)), local(1))));
    assert!(
        errors.contains(&ErrorKind::UseAfterMove(Local(0))),
        "{errors:?}"
    );
}

#[test]
fn reuse_and_free_require_a_token() {
    let body = let_(
        0,
        Expr::AllocVariant(VARIANT, 1, vec![int(5)]),
        let_(1, Expr::Free(Local(0)), int(0)),
    );
    assert!(kinds(&main_returning_int(body)).contains(&ErrorKind::NotAToken(Local(0))));
}

#[test]
fn unpack_requires_sole_ownership() {
    let body = let_(
        0,
        Expr::AllocVariant(VARIANT, 1, vec![int(5)]),
        let_(
            2,
            Expr::Dup(Local(0)),
            Expr::Unpack(
                Local(0),
                1,
                vec![Local(1)],
                Box::new(let_(3, Expr::Free(Local(0)), local(1))),
            ),
        ),
    );
    assert!(kinds(&main_returning_int(body)).contains(&ErrorKind::NotUnique(Local(0))));
}

/// A record holding one list, taken apart into local 1 by `taken` under `body`.
fn take_then(held_twice: bool, taken: Vec<(usize, Local)>, body: Expr) -> Vec<ErrorKind> {
    let mut take = Expr::TakeFields(Local(0), taken, Box::new(body));
    if held_twice {
        take = let_(2, Expr::Dup(Local(0)), take);
    }
    let record = Expr::AllocRecord(LayoutId(1), vec![int(1), int(2)]);
    let mut p = main_returning_int(let_(0, record, take));
    p.layouts.resize(1, p.layouts[0].clone());
    p.layouts.push(Layout::Record(vec![MTy::Int, MTy::Int]));
    verify(&p)
        .err()
        .into_iter()
        .flatten()
        .map(|e| e.kind)
        .collect()
}

#[test]
fn taking_fields_requires_sole_ownership_distinct_fields_and_a_spent_token() {
    let freed = || let_(3, Expr::Free(Local(0)), int(0));
    let fields = vec![(0, Local(1))];
    assert_eq!(take_then(false, fields.clone(), freed()), Vec::new());
    assert!(take_then(true, fields.clone(), freed()).contains(&ErrorKind::NotUnique(Local(0))));
    assert!(take_then(false, fields, int(0)).contains(&ErrorKind::Leak(Local(0))));
    assert!(
        take_then(false, vec![(0, Local(1)), (0, Local(4))], freed())
            .contains(&ErrorKind::BadFieldIndex(0))
    );
    assert!(take_then(false, vec![(2, Local(1))], freed()).contains(&ErrorKind::BadFieldIndex(2)));
}

#[test]
fn reuse_rejects_a_differently_sized_cell() {
    let mut p = unpack_then(let_(
        2,
        Expr::ReuseVariant(Local(0), LayoutId(2), 0, vec![int(1), int(2)]),
        let_(3, Expr::Drop(Local(2)), local(1)),
    ));
    p.layouts.push(Layout::Variant(BTreeMap::from([(
        0,
        vec![MTy::Int, MTy::Int],
    )])));
    assert_eq!(
        kinds(&p),
        vec![ErrorKind::ReuseSizeMismatch {
            from: VARIANT,
            to: LayoutId(2)
        }]
    );
}

fn with_foreign(body: Expr) -> Program {
    let mut p = main_returning_int(body);
    p.foreign = vec![foreign_fn("double", vec![MTy::Float], MTy::Float)];
    p
}

#[test]
fn accepts_a_well_typed_foreign_call() {
    let body = let_(
        0,
        float(1.0),
        let_(1, Expr::CallForeign(ForeignId(0), vec![Local(0)]), int(1)),
    );
    assert_eq!(verify(&with_foreign(body)), Ok(()));
}

#[test]
fn rejects_a_malformed_foreign_call() {
    let unknown = Expr::CallForeign(ForeignId(3), vec![]);
    assert_eq!(
        kinds(&with_foreign(let_(0, unknown, int(1)))),
        [ErrorKind::UnknownForeign(ForeignId(3))]
    );
    let arity = let_(0, Expr::CallForeign(ForeignId(0), vec![]), int(1));
    assert_eq!(
        kinds(&with_foreign(arity)),
        [ErrorKind::ArityMismatch {
            expected: 1,
            found: 0
        }]
    );
    let wrong = let_(
        0,
        boolean(true),
        let_(1, Expr::CallForeign(ForeignId(0), vec![Local(0)]), int(1)),
    );
    assert_eq!(
        kinds(&with_foreign(wrong)),
        [ErrorKind::TypeMismatch {
            expected: MTy::Float,
            found: MTy::Bool
        }]
    );
}

/// `main` holds a record in local 0 and runs `body`; function 1 borrows its one parameter and
/// function 2 takes its own, each with the body given.
fn lending(body: Expr, lender: Expr, taker: Expr) -> Program {
    let record = MTy::Ptr(HeapKind::Record(RECORD));
    let mut borrows = func_with(vec![(0, record)], MTy::Int, lender);
    borrows.borrowed.insert(Local(0));
    let takes = func_with(vec![(0, record), (1, record)], MTy::Int, taker);
    let main = func(MTy::Int, let_(0, alloc_record(1), body));
    program(vec![main, borrows, takes])
}

fn read() -> Expr {
    Expr::Field(Local(0), 0)
}

fn release_then(x: u32, then: Expr) -> Expr {
    let_(8, Expr::Drop(Local(x)), then)
}

fn takes_both() -> Expr {
    release_then(0, let_(9, Expr::Drop(Local(1)), int(0)))
}

#[test]
fn accepts_a_lent_record_the_caller_releases_after_the_call() {
    let body = let_(1, call(1, vec![local(0)]), release_then(0, local(1)));
    assert_eq!(verify(&lending(body, read(), takes_both())), Ok(()));
}

#[test]
fn a_borrowed_parameter_is_never_consumed() {
    let body = || let_(1, call(1, vec![local(0)]), release_then(0, local(1)));
    let consumed = vec![ErrorKind::ConsumedBorrow(Local(0))];
    assert_eq!(
        kinds(&lending(body(), release_then(0, int(0)), takes_both())),
        consumed
    );
    let moved = let_(1, local(0), release_then(1, int(0)));
    assert_eq!(kinds(&lending(body(), moved, takes_both())), consumed);
}

/// A borrowed function gives its parameter to function 2, which owns both of its own.
fn handing_on(refs: u32) -> Program {
    let give = call(2, vec![local(0), local(0)]);
    let lender = (0..refs).fold(give, |then, i| let_(10 + i, Expr::Dup(Local(0)), then));
    lending(
        let_(1, call(1, vec![local(0)]), release_then(0, local(1))),
        lender,
        takes_both(),
    )
}

#[test]
fn a_borrowed_local_is_given_away_only_as_often_as_it_is_retained() {
    assert_eq!(verify(&handing_on(2)), Ok(()));
    assert_eq!(kinds(&handing_on(1)), [ErrorKind::ConsumedBorrow(Local(0))]);
    assert_eq!(
        kinds(&handing_on(0)),
        [
            ErrorKind::ConsumedBorrow(Local(0)),
            ErrorKind::ConsumedBorrow(Local(0))
        ]
    );
    assert_eq!(kinds(&handing_on(3)), [ErrorKind::Leak(Local(0))]);
}

#[test]
fn a_lent_argument_is_a_local_the_caller_still_holds() {
    let temporary = let_(1, call(1, vec![alloc_record(2)]), release_then(0, local(1)));
    assert_eq!(
        kinds(&lending(temporary, read(), takes_both())),
        [ErrorKind::LentTemporary(FuncId(1))]
    );
    let gone = release_then(0, call(1, vec![local(0)]));
    assert_eq!(
        kinds(&lending(gone, read(), takes_both())),
        [ErrorKind::UseAfterDrop(Local(0))]
    );
    let unreleased = call(1, vec![local(0)]);
    assert_eq!(
        kinds(&lending(unreleased, read(), takes_both())),
        [ErrorKind::Leak(Local(0))]
    );
}

#[test]
fn a_tail_call_cannot_lend_what_its_frame_owns() {
    let tail = Expr::TailCall(Callee::Direct(FuncId(1)), vec![local(0)]);
    assert_eq!(
        kinds(&lending(tail, read(), takes_both())),
        [ErrorKind::TailCallBorrows(FuncId(1))]
    );
}

#[test]
fn a_tail_call_passes_on_what_is_already_borrowed() {
    let body = let_(1, call(1, vec![local(0)]), release_then(0, local(1)));
    let onward = Expr::TailCall(Callee::Direct(FuncId(1)), vec![local(0)]);
    assert_eq!(verify(&lending(body, onward, takes_both())), Ok(()));
}

/// Function 1 borrows a list and runs `body`, whose binder 1 is borrowed too.
fn peeking(body: Expr) -> Program {
    let list = MTy::Ptr(HeapKind::List(LayoutId(0)));
    let mut walk = func_with(vec![(0, list)], MTy::Int, body);
    walk.borrowed.extend([Local(0), Local(1)]);
    walk.locals.insert(Local(1), list);
    let main = func(MTy::Int, int(0));
    let mut p = program(vec![main, walk]);
    p.layouts = vec![Layout::Variant(
        [(0, vec![]), (1, vec![MTy::Int, list])].into(),
    )];
    p
}

fn peek(x: u32) -> Expr {
    Expr::Peek(Box::new(Expr::Payload(Local(x), 1, 1)))
}

#[test]
fn a_peek_reads_out_of_a_borrowed_local_into_one() {
    assert_eq!(verify(&peeking(let_(1, peek(0), int(0)))), Ok(()));
    let owned = let_(1, Expr::Payload(Local(0), 1, 1), int(0));
    assert_eq!(kinds(&peeking(owned)), [ErrorKind::BadBorrow(Local(1))]);
    let loose = let_(2, peek(0), int(0));
    assert_eq!(kinds(&peeking(loose))[0], ErrorKind::BadBorrow(Local(0)));
    let dropped = let_(1, peek(0), release_then(1, int(0)));
    assert_eq!(
        kinds(&peeking(dropped)),
        [ErrorKind::ConsumedBorrow(Local(1))]
    );
}

#[test]
fn a_function_the_host_calls_borrows_nothing() {
    let body = let_(1, call(1, vec![local(0)]), release_then(0, local(1)));
    let mut p = lending(body, read(), takes_both());
    p.task_main = Some(FuncId(1));
    assert_eq!(kinds(&p), [ErrorKind::BadBorrow(Local(0))]);
}
