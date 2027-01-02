//! `ReuseRecord` and `TakeFields` drop a shared record. On a counted module another thread can drop
//! its own reference after the uniqueness test, so that drop must free the record when it is the
//! last one.

use goat_mir::*;
use goat_wasm::{emit, emit_locked, emit_threaded};

const REUSE: &str = "step = program(p) do {...p, n: p.n + 1} done
step({n: 1, xs: link(1, [])}).n";

const TAKE: &str = "bump = program(p) do {n: p.n + 1, xs: p.xs} done
bump({n: 1, xs: link(1, [])}).n";

fn lowered(src: &str, is_path: fn(&Expr) -> bool) -> Program {
    let checked = goat_testkit::turtle::check(src).expect("program type-checks");
    let program = mono(&checked).expect("program monomorphizes");
    let mut found = false;
    for func in &program.funcs {
        func.body.for_each_node(&mut |e| found |= is_path(e));
    }
    assert!(found, "the path under test is not in {program:#?}");
    program
}

fn print(module: Vec<u8>) -> String {
    wasmprinter::print_bytes(module).expect("prints")
}

/// The instruction that uses what each `decrement` returned.
fn after_each<'a>(text: &'a str, decrement: &str) -> Vec<&'a str> {
    text.lines()
        .map(str::trim)
        .zip(text.lines().skip(1).map(str::trim))
        .filter_map(|(line, next)| (line == decrement).then_some(next))
        .collect()
}

/// A decrement frees at zero when it compares the old count with 1. Trapping on a count already
/// at zero instead would leave a dead record allocated.
fn assert_every_decrement_can_free(text: &str, decrement: &str) {
    let after = after_each(text, decrement);
    assert!(!after.is_empty(), "no `{decrement}` in {text}");
    assert!(
        after.iter().all(|&next| next == "i32.const 1"),
        "{after:?}\n{text}"
    );
}

fn assert_counted_modules_release_in_full(program: &Program) {
    let atomic = print(emit_threaded(program).expect("emits"));
    assert_every_decrement_can_free(&atomic, "i32.atomic.rmw.sub");

    let locked = print(emit_locked(program).expect("emits"));
    let import = locked
        .lines()
        .find(|line| line.contains("\"rc-sub\""))
        .expect("imports rc-sub");
    let index = import
        .split("(func (;")
        .nth(1)
        .and_then(|rest| rest.split(';').next())
        .expect("a function index");
    assert_every_decrement_can_free(&locked, &format!("call {index}"));
}

/// A plain module has one holder at a time, so dropping a shared record only stores the count.
fn assert_plain_module_only_decrements(program: &Program) {
    let text = print(emit(program).expect("emits"));
    let lines: Vec<&str> = text.lines().map(str::trim).collect();
    // The store is closed at once: nothing tests the count it left.
    let only_stores = ["i32.sub", "i32.store", "end"];
    let after_else = (0..lines.len())
        .filter(|&at| lines[at] == "else")
        .any(|at| {
            lines[at..]
                .windows(only_stores.len())
                .take(40)
                .any(|window| window == only_stores)
        });
    assert!(after_else, "{text}");
    assert!(!text.contains("atomic"), "{text}");
}

fn reuses(e: &Expr) -> bool {
    matches!(e, Expr::ReuseRecord(..))
}

fn takes(e: &Expr) -> bool {
    matches!(e, Expr::TakeFields(..))
}

#[test]
fn a_counted_reuse_of_a_shared_record_releases_it_in_full() {
    assert_counted_modules_release_in_full(&lowered(REUSE, reuses));
}

#[test]
fn a_counted_take_from_a_shared_record_releases_it_in_full() {
    assert_counted_modules_release_in_full(&lowered(TAKE, takes));
}

#[test]
fn a_plain_reuse_of_or_take_from_a_shared_record_only_decrements() {
    assert_plain_module_only_decrements(&lowered(REUSE, reuses));
    assert_plain_module_only_decrements(&lowered(TAKE, takes));
}
