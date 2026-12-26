//! An `Int` widens to a `Float` where two scalars must agree (ADR 0040),
//! end to end: each program runs through the interpreter and through wasm,
//! which must print the same lines.

use conformance::Runtime;
use conformance::run;

fn a_generic_function_takes_an_int_and_a_float(runtime: Runtime) {
    let add = "f = program(a, b) do a + b done\n";
    assert_eq!(run(runtime, &format!("{add}print(f(7 // 2, 2.5))")), "5.5");
    assert_eq!(run(runtime, &format!("{add}print(f(2.5, 7 // 2))")), "5.5");
    assert_eq!(
        run(runtime, &format!("{add}print(f(truncate(3.7), 2.5))")),
        "5.5"
    );
    assert_eq!(
        run(runtime, &format!("{add}print(f(2.5, truncate(3.7)))")),
        "5.5"
    );
    assert_eq!(
        run(
            runtime,
            &format!("{add}print(f(truncate(3.7), truncate(4.2)))")
        ),
        "7"
    );
}

fn the_branches_of_an_if_widen(runtime: Runtime) {
    let src = |branches: &str| format!("c = true\nprint(if c then {branches} done)");
    assert_eq!(run(runtime, &src("7 // 2 else 2.5")), "3");
    assert_eq!(run(runtime, &src("2.5 else 7 // 2")), "2.5");
    let int = "truncate(3.7)";
    assert_eq!(run(runtime, &src(&format!("{int} else 2.5"))), "3");
    let other = "c = false\nprint(if c then truncate(3.7) else 2.5 done)";
    assert_eq!(run(runtime, other), "2.5");
}

fn a_widened_branch_ends_a_tail_call_correctly(runtime: Runtime) {
    let src = "count = program(n, acc) do
  if n == 0 then acc else count(n - 1, acc + 1) done
done
f = program(n) do if n == 0 then truncate(2.0) else 0.5 done done
print(count(3, f(0)) + f(1))";
    assert_eq!(run(runtime, src), "5.5");
}

fn the_arms_of_a_match_widen(runtime: Runtime) {
    let one = "print(match [truncate(3.7)] do [x, ...r] then x [] then 2.5 done)";
    assert_eq!(run(runtime, one), "3");
    let other = "print(match [] do [x, ...r] then truncate(3.7) [] then 2.5 done)";
    assert_eq!(run(runtime, other), "2.5");
}

fn the_elements_of_a_list_literal_widen(runtime: Runtime) {
    assert_eq!(
        run(runtime, "i = truncate(3.7)\nprint([i, 2.5])"),
        "[3, 2.5]"
    );
    assert_eq!(
        run(runtime, "i = truncate(3.7)\nprint([2.5, i])"),
        "[2.5, 3]"
    );
    assert_eq!(
        run(runtime, "i = truncate(3.7)\nprint(sum([2.5, i, 4]))"),
        "9.5"
    );
    assert_eq!(run(runtime, "i = truncate(3.7)\nprint(sum([i, 4]))"), "7");
    assert_eq!(
        run(
            runtime,
            "xs = [1.5, 2.5]\nprint(sum(Link(truncate(3.7), xs)))"
        ),
        "7"
    );
}

fn comparisons_widen(runtime: Runtime) {
    assert_eq!(run(runtime, "print(truncate(3.7) == 3.0)"), "true");
    assert_eq!(run(runtime, "print(truncate(3.7) < 3.5)"), "true");
    assert_eq!(run(runtime, "print(2.5 < truncate(3.7))"), "true");
}

fn an_argument_widens_to_a_float_parameter(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "g = program(x) do sqrt(x) done\nprint(g(truncate(9.5)))"
        ),
        "3"
    );
    assert_eq!(
        run(
            runtime,
            "h = program(x) do x * 1.5 done\nprint(h(truncate(3.7)))"
        ),
        "4.5"
    );
}

fn a_recursive_group_widens_through_both_members(runtime: Runtime) {
    let src = "f = program(a, n) do if n == 0 then a else g(a, n - 1) + 1.5 done done
g = program(b, n) do if n == 0 then b else f(b, n - 1) done done
print(f(truncate(3.7), 3))";
    assert_eq!(run(runtime, src), "6");
}

fn the_order_of_the_uses_does_not_change_the_answer(runtime: Runtime) {
    let a = "n = 2 * 3\nprint({a: n + 1.5, b: n // 2})";
    let b = "n = 2 * 3\nprint({b: n // 2, a: n + 1.5})";
    assert_eq!(run(runtime, a), "{a: 7.5, b: 3}");
    assert_eq!(run(runtime, b), "{a: 7.5, b: 3}");
}

fn an_arithmetic_result_a_later_join_makes_a_float_is_computed_on_floats(runtime: Runtime) {
    let head = "f = program(c, x) do\n  p = if c then truncate(x) else 0 done\n";
    let bodies = [
        "r = if c then {x: p + p} else {x: 1.5} done\n  r.x",
        "if c then p + p else 1.5 done",
        "sum([p * p, 1.5])",
        "g = program(y) do y + 0.5 done\n  g(p - 1)",
        "p // 2 + 1.5",
    ];
    for (body, expected) in bodies.iter().zip(["6", "6", "10.5", "2.5", "2.5"]) {
        let src = format!("{head}  {body}\ndone\nprint(f(true, 3.5))");
        assert_eq!(run(runtime, &src), expected, "{body}");
    }
}

fn a_user_list_widens_its_items_like_a_built_in_one(runtime: Runtime) {
    let pile = "tag Pile = Nil | Cons(_, Pile)\n";
    assert_eq!(
        run(
            runtime,
            &format!("{pile}print(Cons(7 // 2, Cons(2.5, Nil)));")
        ),
        "Cons(3, Cons(2.5, Nil))"
    );
    assert_eq!(
        run(
            runtime,
            &format!("{pile}print(Cons(2.5, Cons(7 // 2, Nil)));")
        ),
        "Cons(2.5, Cons(3, Nil))"
    );
    assert_eq!(run(runtime, "print([7 // 2, 2.5]);"), "[3, 2.5]");
}

fn only_the_slot_that_mixes_widens(runtime: Runtime) {
    let pairs = "tag P = End | More(_, _, P)\n";
    assert_eq!(
        run(
            runtime,
            &format!("{pairs}print(More(7 // 2, 1, More(2.5, 5 // 2, End)));")
        ),
        "More(3, 1, More(2.5, 2, End))"
    );
}

fn a_quotient_of_records_does_not_round_an_unnamed_field(runtime: Runtime) {
    let f = "f = program(x, y) do {...x, v: 1.5} / {...y, v: 2.5} done\n";
    assert_eq!(
        run(runtime, &format!("{f}print(f({{w: 7}}, {{w: 2}}))")),
        "{v: 0.6, w: 3.5}"
    );
    assert_eq!(
        run(
            runtime,
            &format!("{f}print(f({{w: {{a: 7}}}}, {{w: {{a: 2}}}}))")
        ),
        "{v: 0.6, w: {a: 3.5}}"
    );
}

conformance::suite!(Wasmtime Native; a_generic_function_takes_an_int_and_a_float the_branches_of_an_if_widen a_widened_branch_ends_a_tail_call_correctly the_arms_of_a_match_widen the_elements_of_a_list_literal_widen comparisons_widen an_argument_widens_to_a_float_parameter a_recursive_group_widens_through_both_members the_order_of_the_uses_does_not_change_the_answer an_arithmetic_result_a_later_join_makes_a_float_is_computed_on_floats a_user_list_widens_its_items_like_a_built_in_one only_the_slot_that_mixes_widens a_quotient_of_records_does_not_round_an_unnamed_field);
