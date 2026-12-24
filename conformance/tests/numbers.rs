//! The Int/Float split end to end (ADR 0017): every program runs through the
//! interpreter and through wasm under wasmtime, which must print the same
//! lines, make the same host calls, and leave no heap object live. An `Int` is
//! an `i64` that traps instead of wrapping.

use conformance::Runtime;
use goat_mir::interp::{self, InterpError};

use conformance::{run, run_foreign};

const OVERFLOW: &str = "this number got too big";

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

fn an_int_is_a_64_bit_integer(runtime: Runtime) {
    assert_eq!(run(runtime, "print(3000000000 * 3)"), "9000000000");
    // 2^53 + 1 is the first whole number a float cannot hold.
    assert_eq!(
        run(runtime, "print(9007199254740993 - 9007199254740992)"),
        "1"
    );
    assert_eq!(run(runtime, "print(7 * 6)"), "42");
    assert_eq!(run(runtime, "print(2 + 3 - 10)"), "-5");
}

fn an_int_past_2_to_the_53_prints_every_digit(runtime: Runtime) {
    assert_eq!(run(runtime, "print(9007199254740993)"), "9007199254740993");
    assert_eq!(
        run(runtime, "print(9007199254740992 + 1)"),
        "9007199254740993"
    );
    assert_eq!(
        run(runtime, "print(9223372036854775807)"),
        "9223372036854775807"
    );
    assert_eq!(
        run(runtime, "print(0 - 9223372036854775807 - 1)"),
        "-9223372036854775808"
    );
    assert_eq!(run(runtime, "9007199254740993"), "9007199254740993");
    assert_eq!(
        run(runtime, "print([9007199254740993, 1])"),
        "[9007199254740993, 1]"
    );
    assert_eq!(
        run(runtime, "print({big: 9007199254740993, f: 0.5})"),
        "{big: 9007199254740993, f: 0.5}"
    );
}

fn a_float_still_prints_as_a_float_beside_a_large_int(runtime: Runtime) {
    assert_eq!(
        run(runtime, "print(9007199254740993 + 0.5)"),
        "9007199254740992"
    );
    assert_eq!(run(runtime, "print(1e18)"), "1e+18");
}

fn division_is_a_float(runtime: Runtime) {
    assert_eq!(run(runtime, "print(7 / 2)"), "3.5");
    assert_eq!(run(runtime, "print(4 / 2)"), "2");
    assert_eq!(run(runtime, "print(1 / 4 + 1)"), "1.25");
    assert_eq!(run(runtime, "print(1 / 0 > 1000)"), "true");
}

fn an_int_beside_a_float_widens(runtime: Runtime) {
    assert_eq!(run(runtime, "print(3 + 1.5)"), "4.5");
    assert_eq!(run(runtime, "n = 3\nprint(n + 1.5)"), "4.5");
    assert_eq!(run(runtime, "print(3 < 3.5)"), "true");
    assert_eq!(run(runtime, "print(2 == 2.0)"), "true");
    assert_eq!(run(runtime, "print(2 * 0.25)"), "0.5");
}

fn an_int_in_a_division_is_converted_first(runtime: Runtime) {
    let half = "half = program(n) do n / 2 done\n";
    assert_eq!(run(runtime, &format!("{half}print(half(5))")), "2.5");
    assert_eq!(run(runtime, &format!("{half}print(half(5.0))")), "2.5");
    assert_eq!(
        run(
            runtime,
            "ratio = program(a, b) do a / b done\nprint(ratio(1, 4))"
        ),
        "0.25"
    );
}

fn a_numeric_function_runs_at_both_types(runtime: Runtime) {
    let add = "add = program(a, b) do a + b done\n";
    assert_eq!(
        run(
            runtime,
            &format!("{add}print(add(1, 2));\nprint(add(1.5, 2))")
        ),
        "3\n3.5"
    );
    let scale = "scale = program(x) do x * 2 done\nprint(scale(21));\nprint(scale(0.25))";
    assert_eq!(run(runtime, scale), "42\n0.5");
}

fn numbers_inside_values_keep_their_type(runtime: Runtime) {
    assert_eq!(run(runtime, "print([1, 2, 3])"), "[1, 2, 3]");
    assert_eq!(run(runtime, "print({x: 1, y: 2.5})"), "{x: 1, y: 2.5}");
    assert_eq!(
        run(runtime, "print({x: 1, y: 2} + {x: 10, y: 20})"),
        "{x: 11, y: 22}"
    );
    assert_eq!(
        run(runtime, "print({x: 9, y: 8} / {x: 3, y: 2})"),
        "{x: 3, y: 4}"
    );
    let adder = "adder = program(n) do program(x) do x + n done done\nprint(adder(1)(2))";
    assert_eq!(run(runtime, adder), "3");
    assert_eq!(
        run(runtime, "print(sum([1, 2, 3]) + sum([0.5, 0.25]))"),
        "6.75"
    );
}

fn a_loop_counts_in_whole_numbers(runtime: Runtime) {
    assert_eq!(
        run(runtime, "for i from 1 to 3 do print(i * i) done"),
        "1\n4\n9"
    );
    assert_eq!(
        run(runtime, "for i from 1 to 2 do print(i / 2) done"),
        "0.5\n1"
    );
}

fn a_host_int_widens_beside_a_float(runtime: Runtime) {
    let count = "count = foreign \"test\" \"count\" () -> Int\n";
    let bump = "bump = foreign \"test\" \"bump\" (Int) -> Int\n";
    let (printed, log) = run_foreign(runtime, &format!("{count}print(count() + 1.5)"));
    assert_eq!(
        (printed.as_str(), log),
        ("8.5", vec!["count()".to_string()])
    );
    let (printed, log) = run_foreign(runtime, &format!("{count}{bump}print(bump(count()) * 2)"));
    assert_eq!(printed, "16");
    assert_eq!(log, ["count()", "bump(7)"]);
    let (printed, _) = run_foreign(runtime, &format!("{count}print(count() / 2)"));
    assert_eq!(printed, "3.5");
}

fn an_int_that_overflows_traps_in_both_backends(runtime: Runtime) {
    assert_traps(runtime, "9223372036854775807 + 1", OVERFLOW);
    assert_traps(runtime, "x = 0 - 9223372036854775807\nx - 2", OVERFLOW);
    assert_traps(runtime, "4611686018427387904 * 2", OVERFLOW);
    assert_traps(runtime, "3037000500 * 3037000500", OVERFLOW);
    assert_traps(runtime, "3037000500 * (0 - 3037000500) * 4", OVERFLOW);
    // MIN * -1 and 0 - MIN are one past the largest Int.
    let min = "min = 0 - 9223372036854775807 - 1\n";
    assert_traps(runtime, &format!("{min}min * (0 - 1)"), OVERFLOW);
    assert_traps(runtime, &format!("{min}0 - min"), OVERFLOW);
    assert_traps(
        runtime,
        "add = program(a, b) do a + b done\nadd(9223372036854775807, 1)",
        OVERFLOW,
    );
    assert_traps(runtime, "sum([9223372036854775807, 1])", OVERFLOW);
}

fn an_int_at_the_edge_does_not_trap(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "print(9223372036854775806 + 1 == 9223372036854775807)"
        ),
        "true"
    );
    assert_eq!(
        run(
            runtime,
            "print(4611686018427387903 * 2 == 9223372036854775806)"
        ),
        "true"
    );
    let min = "min = 0 - 9223372036854775807 - 1\n";
    assert_eq!(run(runtime, &format!("{min}print(min * 1 == min)")), "true");
    assert_eq!(run(runtime, &format!("{min}print(min + 1 < 0)")), "true");
    assert_eq!(run(runtime, "print(0 * 9223372036854775807)"), "0");
}

fn a_float_follows_ieee_and_never_traps(runtime: Runtime) {
    assert_eq!(run(runtime, "print(1e300 * 1e300 > 1e308)"), "true");
    assert_eq!(
        run(runtime, "x = 9223372036854775807.0\nprint(x + x > x)"),
        "true"
    );
    assert_eq!(run(runtime, "print(0.0 / 0.0 == 0.0 / 0.0)"), "false");
}

const DIVISION_BY_ZERO: &str = "division by zero";
const NOT_WHOLE: &str = "this number can't be made a whole number";

fn floor_division_rounds_toward_negative_infinity(runtime: Runtime) {
    for (sum, expected) in [
        ("7 // 2", "3"),
        ("-7 // 2", "-4"),
        ("7 // -2", "-4"),
        ("-7 // -2", "3"),
        ("6 // 3", "2"),
        ("-6 // 3", "-2"),
        ("0 // 5", "0"),
        ("1 // 5", "0"),
        ("-1 // 5", "-1"),
    ] {
        assert_eq!(run(runtime, &format!("print({sum})")), expected, "{sum}");
    }
}

fn remainder_takes_the_sign_of_the_divisor(runtime: Runtime) {
    for (sum, expected) in [
        ("7 % 3", "1"),
        ("-7 % 3", "2"),
        ("7 % -3", "-2"),
        ("-7 % -3", "-1"),
        ("6 % 3", "0"),
        ("-6 % 3", "0"),
        ("0 % 5", "0"),
        ("-1 % 360", "359"),
    ] {
        assert_eq!(run(runtime, &format!("print({sum})")), expected, "{sum}");
    }
}

fn floor_division_and_remainder_rebuild_the_dividend(runtime: Runtime) {
    let program = "check = program(a, b) do (a // b) * b + a % b == a done
for a from -9 to 9 do
  for b from 1 to 4 do print(check(a, b) and check(a, 0 - b)) done
done";
    let printed = run(runtime, program);
    assert!(printed.lines().all(|line| line == "true"), "{printed}");
    assert_eq!(printed.lines().count(), 19 * 4);
}

fn floor_division_and_remainder_work_through_functions_and_loops(runtime: Runtime) {
    let digits = "digit = program(n, place) do n // place % 10 done
print(digit(4096, 1));
print(digit(4096, 10));
print(digit(4096, 100));
print(digit(4096, 1000))";
    assert_eq!(run(runtime, digits), "6\n9\n0\n4");
    assert_eq!(
        run(runtime, "for i from 1 to 6 do print(i % 3 == 0) done"),
        "false\nfalse\ntrue\nfalse\nfalse\ntrue"
    );
    assert_eq!(run(runtime, "print(7 // 2 + 0.5)"), "3.5");
}

/// Each row is `a`, `b`, `a // b` and `a % b` as CPython computes them, written
/// so every value reads back exactly; the program compares rather than prints,
/// so a wrong last digit fails.
const FLOAT_DIVISIONS: [(&str, &str, &str, &str); 14] = [
    ("7.5", "2.0", "3.0", "1.5"),
    ("-7.5", "2.0", "-4.0", "0.5"),
    ("7.5", "-2.0", "-4.0", "-0.5"),
    ("-7.5", "-2.0", "3.0", "-1.5"),
    ("1.0", "0.1", "9.0", "0.09999999999999995"),
    ("0.3", "0.1", "2.0", "0.09999999999999998"),
    ("5.5", "0.5", "11.0", "0.0"),
    ("6.5", "-2.5", "-3.0", "-1.0"),
    ("2.5", "2.5", "1.0", "0.0"),
    ("1.0", "3.0", "0.0", "1.0"),
    ("-1.0", "3.0", "-1.0", "2.0"),
    ("1e300", "3.0", "3.3333333333333335e+299", "0.0"),
    (
        "5.0",
        "1e-300",
        "4.9999999999999997e+300",
        "4.8159326401985574e-301",
    ),
    ("1000000000000000.5", "0.25", "4000000000000002.0", "0.0"),
];

fn a_float_floor_divides_and_takes_a_remainder_exactly_as_python_does(runtime: Runtime) {
    for (a, b, quotient, remainder) in FLOAT_DIVISIONS {
        let program = format!("print({a} // {b} == {quotient});\nprint({a} % {b} == {remainder})");
        assert_eq!(run(runtime, &program), "true\ntrue", "{a} {b}");
    }
}

fn a_float_quotient_prints_like_any_float(runtime: Runtime) {
    for (sum, expected) in [
        ("7.5 // 2", "3"),
        ("-7.5 // 2", "-4"),
        ("7.5 % 2", "1.5"),
        ("-7.5 % 2", "0.5"),
        ("7.5 % -2", "-0.5"),
        ("1 // 0.1", "9"),
        ("1 % 0.1 < 0.1", "true"),
        ("7 // 2.0", "3"),
        ("7.5 // 2 + 0.5", "3.5"),
    ] {
        assert_eq!(run(runtime, &format!("print({sum})")), expected, "{sum}");
    }
}

fn a_float_division_by_zero_follows_ieee(runtime: Runtime) {
    let program = "zero = 0.0;
inf = 1.0 / zero;
print(5.5 // zero == inf);
print(-5.5 // zero == 0.0 - inf);
print(zero // zero == zero // zero);
print(5.5 % zero == 5.5 % zero);
print(inf % 3.0 == inf % 3.0);
print(5.0 % inf == 5.0);
print(-5.0 % inf == inf);
print(-5.0 // inf == -1.0);
print(5.0 // inf == 0.0)";
    assert_eq!(
        run(runtime, program),
        "true\ntrue\nfalse\nfalse\nfalse\ntrue\ntrue\ntrue\ntrue"
    );
}

fn an_int_beside_a_float_divides_as_a_float(runtime: Runtime) {
    assert_eq!(run(runtime, "print(7 // 2.5)"), "2");
    assert_eq!(run(runtime, "print(7.5 % 2)"), "1.5");
    assert_eq!(
        run(
            runtime,
            "half = program(x) do x // 2 done;\nprint(half(7.5)); print(half(7))"
        ),
        "3\n3"
    );
    assert_traps(
        runtime,
        "half = program(x) do x // 2 done;\nhalf(7);\nhalf(1) // (3 - 3)",
        DIVISION_BY_ZERO,
    );
}

fn floor_division_and_remainder_work_on_records_of_numbers(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "print({x: 7.5, y: 9.0} // {x: 2.0, y: 4.0});\nprint({x: 7.5, y: -9.0} % {x: 2.0, y: 4.0})"
        ),
        "{x: 3, y: 2}\n{x: 1.5, y: 3}"
    );
    assert_eq!(
        run(runtime, "print({a: 7, b: 9} % {a: 4, b: 4})"),
        "{a: 3, b: 1}"
    );
}

fn floor_division_and_remainder_trap_on_a_zero_divisor(runtime: Runtime) {
    assert_traps(runtime, "1 // 0", DIVISION_BY_ZERO);
    assert_traps(runtime, "1 % 0", DIVISION_BY_ZERO);
    assert_traps(runtime, "zero = 3 - 3\n5 // zero", DIVISION_BY_ZERO);
    assert_traps(runtime, "zero = 3 - 3\n0 - 5 % zero", DIVISION_BY_ZERO);
    assert_traps(
        runtime,
        "split = program(a, b) do a // b done\nsplit(10, 0)",
        DIVISION_BY_ZERO,
    );
}

fn the_most_negative_int_floor_divides_by_minus_one_only_as_a_remainder(runtime: Runtime) {
    let min = "min = 0 - 9223372036854775807 - 1\n";
    assert_traps(runtime, &format!("{min}min // (0 - 1)"), OVERFLOW);
    assert_eq!(run(runtime, &format!("{min}print(min % (0 - 1))")), "0");
    assert_eq!(
        run(runtime, &format!("{min}print(min // 1 == min)")),
        "true"
    );
    assert_eq!(run(runtime, &format!("{min}print(min % 2)")), "0");
    assert_eq!(
        run(
            runtime,
            &format!("{min}print((min + 1) // 2 == 0 - 4611686018427387904)")
        ),
        "true"
    );
}

fn round_floor_ceil_and_truncate_turn_a_float_into_an_int(runtime: Runtime) {
    for (call, expected) in [
        ("round(2.4)", "2"),
        ("round(2.5)", "3"),
        ("round(-2.4)", "-2"),
        ("round(-2.5)", "-3"),
        ("round(0.49999999999999994)", "0"),
        ("round(7)", "7"),
        ("floor(2.7)", "2"),
        ("floor(-2.1)", "-3"),
        ("floor(-2.0)", "-2"),
        ("floor(5)", "5"),
        ("ceil(2.1)", "3"),
        ("ceil(-2.7)", "-2"),
        ("ceil(2.0)", "2"),
        ("truncate(2.9)", "2"),
        ("truncate(-2.9)", "-2"),
        ("truncate(1e15)", "1000000000000000"),
        ("round(-0.4) == 0", "true"),
    ] {
        assert_eq!(run(runtime, &format!("print({call})")), expected, "{call}");
    }
}

fn the_result_of_a_rounding_function_is_an_int(runtime: Runtime) {
    let whole = "n = round(9007199254740993 / 1)\nprint(n // 2)";
    assert_eq!(run(runtime, whole), "4503599627370496");
    assert_eq!(run(runtime, "print(round(7.6) // 2 + round(1.4))"), "5");
    assert_eq!(
        run(runtime, "print(change_each([1.5, 2.5, -2.5], round))"),
        "[2, 3, -3]"
    );
    assert_eq!(
        run(runtime, "print(change_each([1.5, 2.5], floor))"),
        "[1, 2]"
    );
}

fn rounding_a_float_with_no_int_traps(runtime: Runtime) {
    assert_traps(runtime, "round(1 / 0)", NOT_WHOLE);
    assert_traps(runtime, "floor(0.0 / 0.0)", NOT_WHOLE);
    assert_traps(runtime, "truncate(1e19)", NOT_WHOLE);
    assert_traps(runtime, "ceil(0 - 1e19)", NOT_WHOLE);
    assert_eq!(
        run(
            runtime,
            "print(truncate(9223372036854774784.0) == 9223372036854774784)"
        ),
        "true"
    );
}

fn sqrt_is_exact_where_it_can_be(runtime: Runtime) {
    assert_eq!(run(runtime, "print(sqrt(16))"), "4");
    assert_eq!(run(runtime, "print(sqrt(2.25))"), "1.5");
    assert_eq!(run(runtime, "print(sqrt(0))"), "0");
    assert_eq!(run(runtime, "print(sqrt(2) * sqrt(2) > 1.99999)"), "true");
    assert_eq!(run(runtime, "print(sqrt(0 - 1) == sqrt(0 - 1))"), "false");
    assert_eq!(run(runtime, "n = 49 // 1\nprint(sqrt(n))"), "7");
}

fn trig_takes_degrees_and_is_exact_at_the_quarter_turns(runtime: Runtime) {
    for (call, expected) in [
        ("sin(0)", "0"),
        ("sin(90)", "1"),
        ("sin(180)", "0"),
        ("sin(270)", "-1"),
        ("sin(360)", "0"),
        ("sin(-90)", "-1"),
        ("cos(0)", "1"),
        ("cos(90)", "0"),
        ("cos(180)", "-1"),
        ("cos(270)", "0"),
        ("cos(-180)", "-1"),
        ("sin(30)", "0.5"),
        ("cos(60)", "0.5"),
        ("sin(-30)", "-0.5"),
        ("sin(1000)", "-0.984807753012208"),
        ("tan(45)", "1"),
        ("tan(0)", "0"),
    ] {
        assert_eq!(run(runtime, &format!("print({call})")), expected, "{call}");
    }
}

fn trig_keeps_the_pythagorean_identity_all_the_way_round(runtime: Runtime) {
    let program = "wobble = program(d) do sin(d) * sin(d) + cos(d) * cos(d) - 1 done
for d from -400 to 400 do
  print(wobble(d) < 0.000000000001 and wobble(d) > -0.000000000001)
done";
    let printed = run(runtime, program);
    assert_eq!(printed.lines().count(), 801);
    assert!(printed.lines().all(|line| line == "true"), "{printed}");
}

fn an_int_counter_feeds_trig_and_sqrt(runtime: Runtime) {
    let program = "for i from 0 to 4 do print(round(100 * sin(i * 90)) + round(sqrt(i * i))) done";
    assert_eq!(run(runtime, program), "0\n101\n2\n-97\n4");
}

fn an_int_widens_at_a_call_to_a_float_parameter(runtime: Runtime) {
    let note = "note = foreign \"test\" \"note\" (Number) -> Unit\n";
    let (_, log) = run_foreign(runtime, &format!("{note}note(7 // 2)"));
    assert_eq!(log, ["note(3)"]);
    let scale = "scale = program(x) do x * 1.5 done\nprint(scale(7 // 2))";
    assert_eq!(run(runtime, scale), "4.5");
}

fn a_number_bound_with_equals_runs_at_int_and_at_float(runtime: Runtime) {
    let both = "n = 3  print({a: n + 1.5, b: n // 2})";
    let swapped = "n = 3  print({b: n // 2, a: n + 1.5})";
    assert_eq!(run(runtime, both), "{a: 4.5, b: 1}");
    assert_eq!(run(runtime, swapped), "{a: 4.5, b: 1}");
    let indexed = "n = 3  xs = [10, 20, 30, 40]  print(n + 0.5);  print(unwrap_or(item(xs, n), 0))";
    assert_eq!(run(runtime, indexed), "3.5\n40");
}

fn a_bound_number_is_an_int_where_a_float_is_not_needed(runtime: Runtime) {
    let src = "n = 4611686018427387904  a = n + 1.5  b = n * 2  print(a);  print(b)";
    assert_traps(runtime, src, OVERFLOW);
    assert_eq!(
        run(runtime, "n = 5  m = n + 1.5  print(m);  print(n * 2)"),
        "6.5\n10"
    );
}

fn a_zero_divisor_traps_where_the_bound_number_is_an_int(runtime: Runtime) {
    let src = "n = 5  m = n + 1.5  print(m);  print(n // 0)";
    assert_traps(runtime, src, "division by zero");
}

fn a_computed_number_stays_one_shared_number(runtime: Runtime) {
    assert_eq!(run(runtime, "n = 2 * 3  print(n + 1.5)"), "7.5");
}

fn a_negated_number_runs_at_int_and_at_float(runtime: Runtime) {
    assert_eq!(
        run(runtime, "n = -3  print({a: n + 1.5, b: n // 2})"),
        "{a: -1.5, b: -2}"
    );
    assert_eq!(
        run(runtime, "n = -3  print(n * 2);  print(n - 0.5)"),
        "-6\n-3.5"
    );
}

fn the_most_negative_whole_number_is_a_literal(runtime: Runtime) {
    assert_eq!(
        run(runtime, "n = -9223372036854775808  print(n)"),
        "-9223372036854775808"
    );
}

fn a_negated_zero_float_is_zero(runtime: Runtime) {
    assert_eq!(run(runtime, "print(1 / -0.0 > 0)"), "true");
}

fn a_divided_whole_number_prints_the_same_in_either_statement_order(runtime: Runtime) {
    let taken = "a = unwrap_or(item([1, 2], x), 0)";
    for (division, result, printed) in [
        ("b = x / 2", "a + b", "2.5"),
        ("b = 2 / x", "a + b", "4"),
        ("b = x / x", "a + b", "3"),
        ("g = program() do x / 2 done", "a + g()", "2.5"),
        ("g = program(y) do y / x done", "a + g(2.0)", "4"),
        ("b = x / y", "a + b", "2.5"),
        ("b = x / y\nc = b + 1", "a + c", "3.5"),
    ] {
        for (first, second) in [(division, taken), (taken, division)] {
            let params = if division.contains("x / y") {
                ("x, y", "1, 2")
            } else {
                ("x", "1")
            };
            let source = format!(
                "f = program({}) do\n{first}\n{second}\n{result}\ndone\nprint(f({}))",
                params.0, params.1
            );
            assert_eq!(run(runtime, &source), printed, "{source}");
        }
    }
}

/// `x // 2` flows into a sum with a quotient, so the sum must be a `Float` though every flow into
/// it that is already decided is an `Int`.
fn a_sum_of_a_quotient_and_whole_numbers_is_a_float_in_either_statement_order(runtime: Runtime) {
    let (division, taken) = ("b = x / x", "a = x // 2 + unwrap_or(item([5, 6, 7], x), 0)");
    for (first, second) in [(division, taken), (taken, division)] {
        let source = format!("f = program(x) do\n{first}\n{second}\na + b\ndone\nprint(f(1))");
        assert_eq!(run(runtime, &source), "7", "{source}");
    }
}

fn an_inline_function_divides_the_whole_numbers_it_is_given(runtime: Runtime) {
    let source = "f = program(g) do g(floor(1.5), floor(2.5)) done;\n\
                  print(f(program(x, y) do x / y done))";
    assert_eq!(run(runtime, source), "0.5");
}

/// `head`, then the statements in the order given and reversed, then `tail`.
fn in_both_orders(head: &str, statements: &[&str], tail: &str) -> [String; 2] {
    let reversed: Vec<&str> = statements.iter().rev().copied().collect();
    [statements.join("\n"), reversed.join("\n")].map(|body| format!("{head}\n{body}\n{tail}"))
}

fn assert_prints_in_both_orders(
    runtime: Runtime,
    head: &str,
    statements: &[&str],
    tail: &str,
    printed: &str,
) {
    for source in in_both_orders(head, statements, tail) {
        assert_eq!(run(runtime, &source), printed, "{source}");
    }
}

fn numbers_joined_before_anything_is_known_print_the_same_in_either_order(runtime: Runtime) {
    assert_prints_in_both_orders(
        runtime,
        "g = program(x, y) do",
        &[
            "a = unwrap_or(item([1, 2], y), 0)",
            "b = sqrt(x)",
            "r = [x, y]",
        ],
        "r\ndone\nprint(g(2.5, 1))",
        "[2.5, 1]",
    );
    assert_prints_in_both_orders(
        runtime,
        "w = round(2.5)\ng = program(x) do",
        &["q = sqrt(x)", "r = [x, w]"],
        "r\ndone\nprint([g(2.5)])",
        "[[2.5, 3]]",
    );
}

fn a_divisor_used_as_an_index_prints_the_same_in_either_order(runtime: Runtime) {
    for (statements, call, printed) in [
        (
            ["b = x / y", "a = unwrap_or(item([1, 2], y), 0)"],
            "f(3, 1)",
            "5",
        ),
        (
            ["b = y / x", "a = unwrap_or(item([1, 2], y), 0)"],
            "f(4, 1)",
            "2.25",
        ),
        (
            [
                "g = program() do x / y done\nb = g()",
                "a = unwrap_or(item([1, 2], y), 0)",
            ],
            "f(3, 1)",
            "5",
        ),
    ] {
        assert_prints_in_both_orders(
            runtime,
            "f = program(x, y) do",
            &statements,
            &format!("a + b\ndone\nprint({call})"),
            printed,
        );
    }
}

fn a_list_of_a_divided_parameter_holds_floats_in_either_order(runtime: Runtime) {
    for (statements, call, printed) in [
        (["f1 = x / y", "h2 = [x, w]"], "f(2.5, 1.5)", "[2.5, 3]"),
        (["f1 = x / y", "h2 = [x, w]"], "f(1, 2)", "[1, 3]"),
        (["s = x / 2", "h2 = [x, w]"], "f(2.5, 0)", "[2.5, 3]"),
    ] {
        assert_prints_in_both_orders(
            runtime,
            "w = round(2.5)\nf = program(x, y) do",
            &statements,
            &format!("h2\ndone\nprint({call})"),
            printed,
        );
    }
}

fn a_tag_with_one_value_widens_in_either_order(runtime: Runtime) {
    let decl = "tag Boxed = Box(_)\nw = floor(2.5)\n";
    for (source, printed) in [
        ("print([Box(w), Box(2.5)])", "[Box(2), Box(2.5)]"),
        ("print([Box(2.5), Box(w)])", "[Box(2.5), Box(2)]"),
        ("print(Box(w) == Box(2.0))", "true"),
        (
            "half = program(b) do match b do Box(v) then v / 2 done done\n\
             print(half(expect(first([Box(w), Box(2.5)]), \"w\")))",
            "1",
        ),
    ] {
        assert_eq!(
            run(runtime, &format!("{decl}{source}")),
            printed,
            "{source}"
        );
    }
}

fn a_tag_with_one_value_prints_what_a_tag_with_two_does(runtime: Runtime) {
    for (tag, built, read, unread) in [
        ("Box(_)", "Box(round(f))", "Box(v)", "Box(u)"),
        (
            "Pair(_, _)",
            "Pair(round(f), 1)",
            "Pair(v, m)",
            "Pair(u, n)",
        ),
    ] {
        assert_prints_in_both_orders(
            runtime,
            &format!("tag B = {tag}\nf = 2.5\nw = floor(f)\nb = {built}"),
            &[
                &format!("s = match b do {read} then if true then v else w done done"),
                &format!("t = match b do {unread} then u / 2 done"),
            ],
            "r = [s, t]\nprint(r)",
            "[3, 1.5]",
        );
    }
}

fn an_index_taken_from_a_box_widens_where_it_meets_a_float(runtime: Runtime) {
    let source = "tag Boxed = Box(_) | Gone\n\
                  h = program(p) do\n\
                  b = Box(p)\n\
                  c = Box(p)\n\
                  s = match b do Box(v) then if true then v else 0.5 done Gone then 0.5 done\n\
                  t = match c do Box(u) then expect(item([5, 7], u), \"u\") Gone then 0 done\n\
                  [s, t]\n\
                  done\n\
                  print(h(1))";
    assert_eq!(run(runtime, source), "[1, 7]");
}

fn goats_own_one_value_tags_widen_in_either_order(runtime: Runtime) {
    for (source, printed) in [
        ("print([Some(w), Some(2.5)])", "[Some(3), Some(2.5)]"),
        ("print([Some(2.5), Some(w)])", "[Some(2.5), Some(3)]"),
        ("print([Ok(w), Ok(2.5)])", "[Ok(3), Ok(2.5)]"),
        ("print([Ok(2.5), Ok(w)])", "[Ok(2.5), Ok(3)]"),
        (
            "show = program(r) do match r do Ok(v) then v Err(e) then e done done\n\
             print([show(Err(w)), show(Err(2.5)), show(Ok(1))])",
            "[3, 2.5, 1]",
        ),
        (
            "pick = program(c) do if c then Some(w) else Some(2.5) done done\n\
             print([pick(true), pick(false)])",
            "[Some(3), Some(2.5)]",
        ),
        (
            "pick = program(c) do match c do true then Some(2.5) else Some(w) done done\n\
             print([pick(true), pick(false)])",
            "[Some(2.5), Some(3)]",
        ),
        ("print(unwrap_or(Some(w), 2.5) / 2)", "1.5"),
    ] {
        assert_eq!(
            run(runtime, &format!("w = round(2.5)\n{source}")),
            printed,
            "{source}"
        );
    }
}

conformance::suite!(Wasmtime Wamr Native; an_int_is_a_64_bit_integer an_int_past_2_to_the_53_prints_every_digit a_float_still_prints_as_a_float_beside_a_large_int division_is_a_float an_int_beside_a_float_widens an_int_in_a_division_is_converted_first a_numeric_function_runs_at_both_types numbers_inside_values_keep_their_type a_loop_counts_in_whole_numbers a_host_int_widens_beside_a_float an_int_that_overflows_traps_in_both_backends an_int_at_the_edge_does_not_trap a_float_follows_ieee_and_never_traps floor_division_rounds_toward_negative_infinity remainder_takes_the_sign_of_the_divisor floor_division_and_remainder_rebuild_the_dividend floor_division_and_remainder_work_through_functions_and_loops a_float_floor_divides_and_takes_a_remainder_exactly_as_python_does a_float_quotient_prints_like_any_float a_float_division_by_zero_follows_ieee an_int_beside_a_float_divides_as_a_float floor_division_and_remainder_work_on_records_of_numbers floor_division_and_remainder_trap_on_a_zero_divisor the_most_negative_int_floor_divides_by_minus_one_only_as_a_remainder round_floor_ceil_and_truncate_turn_a_float_into_an_int the_result_of_a_rounding_function_is_an_int rounding_a_float_with_no_int_traps sqrt_is_exact_where_it_can_be trig_takes_degrees_and_is_exact_at_the_quarter_turns trig_keeps_the_pythagorean_identity_all_the_way_round an_int_counter_feeds_trig_and_sqrt an_int_widens_at_a_call_to_a_float_parameter a_number_bound_with_equals_runs_at_int_and_at_float a_bound_number_is_an_int_where_a_float_is_not_needed a_zero_divisor_traps_where_the_bound_number_is_an_int a_computed_number_stays_one_shared_number a_negated_number_runs_at_int_and_at_float the_most_negative_whole_number_is_a_literal a_negated_zero_float_is_zero a_divided_whole_number_prints_the_same_in_either_statement_order a_sum_of_a_quotient_and_whole_numbers_is_a_float_in_either_statement_order an_inline_function_divides_the_whole_numbers_it_is_given numbers_joined_before_anything_is_known_print_the_same_in_either_order a_divisor_used_as_an_index_prints_the_same_in_either_order a_list_of_a_divided_parameter_holds_floats_in_either_order a_tag_with_one_value_widens_in_either_order a_tag_with_one_value_prints_what_a_tag_with_two_does an_index_taken_from_a_box_widens_where_it_meets_a_float goats_own_one_value_tags_widen_in_either_order);
