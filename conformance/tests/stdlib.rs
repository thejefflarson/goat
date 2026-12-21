//! The list functions in the prelude: every program runs through the
//! interpreter and through wasm under wasmtime, which must print the same
//! lines and leave no heap object live. The MIR verifier runs on every program
//! too (see `conformance::interpret`).

use conformance::Runtime;
use goat_mir::interp::{self, InterpError};

use conformance::run;

const DOUBLE: &str = "double = program(n) do n * 2 done ";
const BIG: &str = "big = program(n) do n > 2 done ";

/// A list of `1..=n` built in constant stack.
const BUILD: &str = "build = program(n, acc) do \
                       if n < 1 then acc else build(n - 1, Link(n, acc)) done \
                     done ";

fn interp_error(src: &str) -> InterpError {
    let checked = goat_testkit::turtle::check(src).expect("type-checks");
    let program = goat_mir::mono(&checked).expect("monomorphizes");
    assert_eq!(goat_mir::verify(&program), Ok(()), "{src}");
    interp::run(&program).expect_err("the program should trap")
}

fn wasm_error(runtime: Runtime, src: &str) -> String {
    conformance::trap_text(runtime, src)
}

fn assert_traps(runtime: Runtime, src: &str, message: &str) {
    assert_eq!(
        interp_error(src),
        InterpError::Trap(message.into()),
        "{src}"
    );
    assert_eq!(
        wasm_error(runtime, src),
        format!("trap: {message}"),
        "{src}"
    );
}

fn link_puts_an_item_in_front(runtime: Runtime) {
    assert_eq!(run(runtime, "print(link(0, [1, 2]))"), "[0, 1, 2]");
    assert_eq!(run(runtime, "print(link(\"a\", []))"), "[\"a\"]");
    assert_eq!(run(runtime, "print(link([1], [[2]]))"), "[[1], [2]]");
}

fn add_puts_an_item_at_the_end(runtime: Runtime) {
    assert_eq!(run(runtime, "print(add([1, 2], 3))"), "[1, 2, 3]");
    assert_eq!(run(runtime, "print(add([], 1))"), "[1]");
    assert_eq!(run(runtime, "print(add([\"a\"], \"b\"))"), "[\"a\", \"b\"]");
}

fn join_appends_two_lists(runtime: Runtime) {
    assert_eq!(run(runtime, "print(join([1, 2], [3, 4]))"), "[1, 2, 3, 4]");
    assert_eq!(run(runtime, "print(join([], [3]))"), "[3]");
    assert_eq!(run(runtime, "print(join([1], []))"), "[1]");
    assert_eq!(run(runtime, "print(length(join([], [])))"), "0");
    assert_eq!(
        run(runtime, "print(join([\"a\"], [\"b\"]))"),
        "[\"a\", \"b\"]"
    );
}

fn length_counts_items(runtime: Runtime) {
    assert_eq!(run(runtime, "length([])"), "0");
    assert_eq!(run(runtime, "length([5])"), "1");
    assert_eq!(run(runtime, "length([1, 2, 3])"), "3");
    assert_eq!(run(runtime, "length([\"a\", \"b\"])"), "2");
    assert_eq!(run(runtime, "length([[1, 2], []])"), "2");
}

fn item_counts_from_zero(runtime: Runtime) {
    assert_eq!(run(runtime, "item([10, 20, 30], 0)"), "10");
    assert_eq!(run(runtime, "item([10, 20, 30], 1)"), "20");
    assert_eq!(run(runtime, "item([10, 20, 30], 2)"), "30");
    assert_eq!(run(runtime, "item([\"a\", \"b\"], 1)"), "b");
    assert_eq!(run(runtime, "item([true], 0)"), "true");
}

fn item_counts_a_negative_position_from_the_end(runtime: Runtime) {
    assert_eq!(run(runtime, "item([10, 20, 30], -1)"), "30");
    assert_eq!(run(runtime, "item([10, 20, 30], -2)"), "20");
    assert_eq!(run(runtime, "item([10, 20, 30], -3)"), "10");
    assert_eq!(run(runtime, "item([\"a\"], -1)"), "a");
    assert_eq!(run(runtime, "n = 0 - 1\nitem([10, 20, 30], n)"), "30");
}

fn first_and_rest_take_a_list_apart(runtime: Runtime) {
    assert_eq!(run(runtime, "first([7, 8, 9])"), "7");
    assert_eq!(run(runtime, "print(rest([7, 8, 9]))"), "[8, 9]");
    assert_eq!(run(runtime, "print(rest([7]))"), "[]");
    assert_eq!(run(runtime, "first(rest(rest([7, 8, 9])))"), "9");
    assert_eq!(run(runtime, "first([\"x\"])"), "x");
}

fn each_runs_the_function_on_every_item_in_order(runtime: Runtime) {
    assert_eq!(run(runtime, "each([1, 2, 3], print)"), "1\n2\n3");
    assert_eq!(run(runtime, "each([\"a\", \"b\"], print)"), "a\nb");
    assert_eq!(run(runtime, "each([], print)"), "");
    let doubled = format!("{DOUBLE} each([1, 2, 3], program(n) do print(double(n)) done)");
    assert_eq!(run(runtime, &doubled), "2\n4\n6");
    let src = "a = each([1, 2], print)\nb = print(0)\nc = each([3], print)";
    assert_eq!(run(runtime, src), "1\n2\n0\n3");
}

fn change_each_transforms_every_item(runtime: Runtime) {
    let src = format!("{DOUBLE} print(change_each([1, 2, 3], double))");
    assert_eq!(run(runtime, &src), "[2, 4, 6]");
    assert_eq!(
        run(
            runtime,
            "print(change_each([1, 5], program(n) do n > 2 done))"
        ),
        "[false, true]"
    );
    assert_eq!(run(runtime, "print(change_each([], print))"), "[]");
}

fn keep_filters_in_order(runtime: Runtime) {
    let src = format!("{BIG} print(keep([1, 5, 2, 7, 3], big))");
    assert_eq!(run(runtime, &src), "[5, 7, 3]");
    let src = format!("{BIG} print(keep([1, 2], big))");
    assert_eq!(run(runtime, &src), "[]");
    assert_eq!(
        run(
            runtime,
            "print(keep([\"a\", \"b\", \"a\"], program(s) do s == \"a\" done))"
        ),
        "[\"a\", \"a\"]"
    );
}

fn count_counts_the_items_that_pass(runtime: Runtime) {
    let src = format!("{BIG} count([1, 5, 2, 7, 3], big)");
    assert_eq!(run(runtime, &src), "3");
    assert_eq!(run(runtime, &format!("{BIG} count([], big)")), "0");
}

fn sum_biggest_and_smallest(runtime: Runtime) {
    assert_eq!(run(runtime, "sum([1, 2, 3, 4])"), "10");
    assert_eq!(run(runtime, "sum([])"), "0");
    assert_eq!(run(runtime, "sum([0.5, 0.25])"), "0.75");
    assert_eq!(run(runtime, "biggest([3, 9, 2])"), "9");
    assert_eq!(run(runtime, "biggest([4])"), "4");
    assert_eq!(run(runtime, "biggest([-3, -9])"), "-3");
    assert_eq!(run(runtime, "smallest([3, 9, 2])"), "2");
    assert_eq!(run(runtime, "smallest([4])"), "4");
    assert_eq!(run(runtime, "smallest([-3, -9])"), "-9");
}

fn has_compares_with_equals(runtime: Runtime) {
    assert_eq!(run(runtime, "has([1, 2, 3], 2)"), "true");
    assert_eq!(run(runtime, "has([1, 2, 3], 4)"), "false");
    assert_eq!(run(runtime, "has([], 1)"), "false");
    assert_eq!(run(runtime, "has([\"a\", \"b\"], \"b\")"), "true");
    assert_eq!(run(runtime, "has([\"a\", \"b\"], \"c\")"), "false");
    assert_eq!(run(runtime, "has([{x: 1}, {x: 2}], {x: 2})"), "true");
    assert_eq!(run(runtime, "has([[1], [2, 3]], [2, 3])"), "true");
    assert_eq!(run(runtime, "has([[1], [2, 3]], [2])"), "false");
}

fn reverse_flips_a_list(runtime: Runtime) {
    assert_eq!(run(runtime, "print(reverse([1, 2, 3]))"), "[3, 2, 1]");
    assert_eq!(run(runtime, "print(reverse([]))"), "[]");
    assert_eq!(run(runtime, "print(reverse([\"a\"]))"), "[\"a\"]");
}

fn sort_orders_numbers_smallest_first(runtime: Runtime) {
    assert_eq!(run(runtime, "print(sort([3, 1, 2]))"), "[1, 2, 3]");
    assert_eq!(
        run(runtime, "print(sort([5, 4, 3, 2, 1]))"),
        "[1, 2, 3, 4, 5]"
    );
    assert_eq!(run(runtime, "print(sort([1, 2, 3]))"), "[1, 2, 3]");
    assert_eq!(run(runtime, "print(sort([2, 1, 2, 1]))"), "[1, 1, 2, 2]");
    assert_eq!(run(runtime, "print(sort([-1, 0.5, -3]))"), "[-3, -1, 0.5]");
    assert_eq!(run(runtime, "print(sort([]))"), "[]");
    assert_eq!(run(runtime, "print(sort([7]))"), "[7]");
}

fn the_functions_compose(runtime: Runtime) {
    let src = format!(
        "{DOUBLE} {BIG} \
         print(sort(change_each(keep(join([5, 1], [4, 3]), big), double)))"
    );
    assert_eq!(run(runtime, &src), "[6, 8, 10]");
    assert_eq!(
        run(runtime, "item(reverse(add(link(0, [1, 2]), 3)), 0)"),
        "3"
    );
    assert_eq!(run(runtime, "length(rest(rest(join([1], [2, 3]))))"), "1");
}

fn long_lists_do_not_overflow_the_stack(runtime: Runtime) {
    let n = 100000;
    let cases = [
        (format!("length(build({n}, []))"), "100000"),
        (format!("sum(build({n}, []))"), "5000050000"),
        (format!("biggest(build({n}, []))"), "100000"),
        (format!("smallest(build({n}, []))"), "1"),
        (format!("first(reverse(build({n}, [])))"), "100000"),
        (format!("length(add(build({n}, []), 0))"), "100001"),
        (format!("item(add(build({n}, []), 0), {n})"), "0"),
        (
            format!("length(join(build({n}, []), build({n}, [])))"),
            "200000",
        ),
        (
            format!("length(keep(build({n}, []), program(k) do k > 50000 done))"),
            "50000",
        ),
        (
            format!("count(build({n}, []), program(k) do k > 50000 done)"),
            "50000",
        ),
        (
            format!("sum(change_each(build({n}, []), program(k) do 1 done))"),
            "100000",
        ),
        (format!("has(build({n}, []), {n})"), "true"),
        (format!("has(build({n}, []), 0)"), "false"),
        (format!("item(build({n}, []), {})", n - 1), "100000"),
        (format!("item(build({n}, []), -1)"), "100000"),
    ];
    for (body, expected) in cases {
        assert_eq!(run(runtime, &format!("{BUILD} {body}")), expected, "{body}");
    }
}

fn each_walks_a_long_list_in_constant_stack(runtime: Runtime) {
    let src = format!("{BUILD} each(build(20000, []), program(k) do 0 done)");
    assert_eq!(run(runtime, &src), "");
}

fn sort_handles_a_few_hundred_items(runtime: Runtime) {
    let src = format!(
        "{BUILD} xs = sort(reverse(build(400, []))) \
         first(xs) + item(xs, 199) + item(xs, 399) + length(xs)"
    );
    assert_eq!(run(runtime, &src), "1001");
}

fn an_empty_list_has_no_first_or_rest(runtime: Runtime) {
    assert_traps(runtime, "first([]) + 1", "first of an empty list");
    assert_traps(runtime, "rest([]) == []", "rest of an empty list");
    assert_traps(runtime, "first(rest([1])) + 1", "first of an empty list");
    assert_traps(
        runtime,
        "first(keep([1], program(n) do n > 1 done)) + 1",
        "first of an empty list",
    );
}

fn item_outside_the_list_is_a_trap(runtime: Runtime) {
    let message = "item past the end of the list";
    assert_traps(runtime, "item([1, 2], 2)", message);
    assert_traps(runtime, "item([1, 2], 3)", message);
    assert_traps(runtime, "item([], 0)", message);
    let before = "item before the start of the list";
    assert_traps(runtime, "item([1, 2], -3)", before);
    assert_traps(runtime, "item([], -1)", before);
}

fn biggest_and_smallest_of_nothing_are_traps(runtime: Runtime) {
    assert_traps(runtime, "biggest([])", "biggest of an empty list");
    assert_traps(runtime, "smallest([])", "smallest of an empty list");
}

fn a_trap_after_output_still_ends_the_program(runtime: Runtime) {
    assert_traps(
        runtime,
        "shown = print(1)\nfirst([]) + 1",
        "first of an empty list",
    );
}

fn trap_is_only_taken_when_reached(runtime: Runtime) {
    assert_eq!(run(runtime, "if 1 < 2 then 5 else trap(\"no\") done"), "5");
    assert_eq!(run(runtime, "if 2 < 1 then trap(\"no\") else 6 done"), "6");
    assert_eq!(
        run(
            runtime,
            "tag Ring(_) | Square(_) match Ring(2) do Ring(r) then r Square(s) then trap(\"no\") done"
        ),
        "2"
    );
}

fn a_user_written_trap_stops_the_program(runtime: Runtime) {
    assert_traps(runtime, "trap(\"boom\") + 1", "boom");
    assert_traps(
        runtime,
        "f = program(n) do if n > 1 then trap(\"too big\") else n done done f(2)",
        "too big",
    );
}

#[test]
fn unused_list_functions_add_no_code() {
    let with = goat_testkit::turtle::check("1 + 2").unwrap();
    let without = goat_testkit::turtle::check_with_prelude("", "1 + 2").unwrap();
    assert_eq!(
        goat_mir::mono(&with).unwrap().funcs.len(),
        goat_mir::mono(&without).unwrap().funcs.len()
    );
}

fn a_user_may_replace_a_list_function(runtime: Runtime) {
    let src = "length = program(xs) do 42 done length([1, 2])";
    assert_eq!(run(runtime, src), "42");
    let src = "item = program(xs, n) do n done item([1], 0)";
    assert_eq!(run(runtime, src), "0");
}

conformance::suite!(Wasmtime Wamr Native; link_puts_an_item_in_front add_puts_an_item_at_the_end join_appends_two_lists length_counts_items item_counts_from_zero item_counts_a_negative_position_from_the_end first_and_rest_take_a_list_apart each_runs_the_function_on_every_item_in_order change_each_transforms_every_item keep_filters_in_order count_counts_the_items_that_pass sum_biggest_and_smallest has_compares_with_equals reverse_flips_a_list sort_orders_numbers_smallest_first the_functions_compose long_lists_do_not_overflow_the_stack each_walks_a_long_list_in_constant_stack sort_handles_a_few_hundred_items an_empty_list_has_no_first_or_rest item_outside_the_list_is_a_trap biggest_and_smallest_of_nothing_are_traps a_trap_after_output_still_ends_the_program trap_is_only_taken_when_reached a_user_written_trap_stops_the_program a_user_may_replace_a_list_function);
