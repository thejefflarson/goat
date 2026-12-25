//! `e?` (ADR 0051). It is a `match` before any backend sees it, so each case checks that the
//! rewrite runs: the same output as the interpreter and no heap object left live.

use conformance::{Runtime, run};

/// Answers, reasons and payloads that live on the heap, so a lost or repeated reference shows.
const SETUP: &str = "word = join_text(\"g\", \"oat\")\n\
                     get = program(n) do if n > 0 then Ok([word]) else Err(join_text(\"no \", word)) done done\n\
                     maybe = program(n) do if n > 0 then Some([n]) else None done done\n\
                     say = program(x) do print(x); x done\n";

fn prints(runtime: Runtime, definitions: &str, cases: &[(&str, &str)]) {
    for (expression, printed) in cases {
        let src = format!("{SETUP}{definitions}\nprint({expression})");
        assert_eq!(run(runtime, &src), *printed, "{src}");
    }
}

fn a_result_gives_its_value_or_hands_its_reason_back(runtime: Runtime) {
    prints(
        runtime,
        "both = program(a, b) do x = get(a)?; y = get(b)?; Ok([x, y]) done",
        &[
            ("both(1, 1)", "Ok([[\"goat\"], [\"goat\"]])"),
            ("both(0, 1)", "Err(\"no goat\")"),
            ("both(1, 0)", "Err(\"no goat\")"),
        ],
    );
}

fn an_option_gives_its_value_or_hands_none_back(runtime: Runtime) {
    prints(
        runtime,
        "both = program(a, b) do Some([maybe(a)?, maybe(b)?]) done",
        &[
            ("both(1, 2)", "Some([[1], [2]])"),
            ("both(0, 2)", "None"),
            ("both(1, 0)", "None"),
        ],
    );
}

fn what_runs_before_a_question_mark_still_runs_and_what_follows_does_not(runtime: Runtime) {
    prints(
        runtime,
        "f = program(a) do Some([say([0]), maybe(a)?, say([9])]) done",
        &[
            ("f(1)", "[0]\n[9]\nSome([[0], [1], [9]])"),
            ("f(0)", "[0]\nNone"),
        ],
    );
}

fn a_question_mark_in_a_branch_goes_on_to_the_rest(runtime: Runtime) {
    prints(
        runtime,
        "f = program(a, take) do\n\
           kept = say([7]);\n\
           x = if take then maybe(a)? else [5] done;\n\
           y = match x do [n, ...more] then if n > 1 then maybe(n - 2)? else x done [] then x done;\n\
           Some([kept, x, y])\n\
         done",
        &[
            ("f(1, true)", "[7]\nSome([[7], [1], [1]])"),
            ("f(3, true)", "[7]\nSome([[7], [3], [1]])"),
            ("f(2, true)", "[7]\nNone"),
            ("f(0, true)", "[7]\nNone"),
            ("f(0, false)", "[7]\nSome([[7], [5], [3]])"),
        ],
    );
}

fn a_question_mark_after_and_or_or_runs_only_when_that_side_does(runtime: Runtime) {
    prints(
        runtime,
        "f = program(c, o) do a = c and o?; b = c or o?; Some([a, b, not o?]) done",
        &[
            ("f(true, Some(true))", "Some([true, true, false])"),
            ("f(true, None)", "None"),
            ("f(false, None)", "None"),
            ("f(false, Some(false))", "Some([false, false, true])"),
        ],
    );
}

fn question_marks_nest(runtime: Runtime) {
    prints(
        runtime,
        "f = program(x) do Some([x?]) done\n\
         g = program(a) do Some(f(a?)?) done",
        &[
            ("g(Some(Some(word)))", "Some([\"goat\"])"),
            ("g(Some(None))", "None"),
            ("g(None)", "None"),
        ],
    );
}

fn a_question_mark_answers_for_the_nearest_program_only(runtime: Runtime) {
    prints(
        runtime,
        "f = program(a) do\n\
           inner = program(p) do Some([maybe(p)?]) done;\n\
           print(inner(0));\n\
           Some(maybe(a)?)\n\
         done",
        &[("f(1)", "None\nSome([1])"), ("f(0)", "None\nNone")],
    );
}

fn a_method_a_pattern_and_functions_on_either_side_work(runtime: Runtime) {
    prints(
        runtime,
        "box = {base: [3], add: program(self, o) do Some([self.base, o?]) done}\n\
         f = program(o) do\n\
           early = helper(o)?;\n\
           helper = program(x) do x done;\n\
           base = [word];\n\
           [a, ...more] = early;\n\
           late = held(a)?;\n\
           held = program(z) do Some([base, [join_text(z, word)]]) done;\n\
           Some(late)\n\
         done",
        &[
            ("box.add(Some([4]))", "Some([[3], [4]])"),
            ("box.add(None)", "None"),
            ("f(Some([word]))", "Some([[\"goat\"], [\"goatgoat\"]])"),
            ("f(None)", "None"),
        ],
    );
}

fn a_tasks_program_takes_apart_what_it_receives(runtime: Runtime) {
    let src = format!(
        "{SETUP}job = spawn(program() do x = get(1)?; Ok([x, x]) done)\n\
         f = program() do y = job.receive()?; z = y?; Ok(z) done\n\
         print(f())"
    );
    assert_eq!(run(runtime, &src), "Ok([[\"goat\"], [\"goat\"]])");
}

fn the_order_of_definitions_and_statements_changes_nothing(runtime: Runtime) {
    let definitions = [
        "top = program(o) do Ok(mid(o)?) done",
        "mid = program(o) do x = o?; low(x) done",
        "low = program(x) do Ok([x]) done",
    ];
    for order in [[0, 1, 2], [2, 1, 0], [1, 0, 2]] {
        let body: Vec<&str> = order.iter().map(|&at| definitions[at]).collect();
        let src = format!(
            "{}\nprint(top(Ok(\"a\")));\nprint(top(Err(\"b\")))",
            body.join("\n")
        );
        assert_eq!(run(runtime, &src), "Ok([\"a\"])\nErr(\"b\")", "{src}");
    }
}

// The three below are the shapes where the proofs' model of the rewrite builds another term
// than the checker does (differential/README.md), so what runs, and in what order, is pinned
// here.

fn an_argument_after_a_question_mark_waits_for_it(runtime: Runtime) {
    prints(
        runtime,
        "three = program(x, y, z) do [x, y, z] done\n\
         f = program(a, b) do Some(three(say([0]), maybe(a)?, say(maybe(b)?))) done",
        &[
            ("f(1, 2)", "[0]\n[2]\nSome([[0], [1], [2]])"),
            ("f(0, 2)", "[0]\nNone"),
            ("f(1, 0)", "[0]\nNone"),
        ],
    );
}

fn a_spread_field_after_a_question_mark_waits_for_it(runtime: Runtime) {
    prints(
        runtime,
        "f = program(a, b) do\n\
           r = {...say({w: [0]}), x: say(maybe(a)?), y: say(maybe(b)?)};\n\
           Some([r.w, r.x, r.y])\n\
         done",
        &[
            ("f(1, 2)", "{w: [0]}\n[1]\n[2]\nSome([[0], [1], [2]])"),
            ("f(0, 2)", "{w: [0]}\nNone"),
            ("f(1, 0)", "{w: [0]}\n[1]\nNone"),
        ],
    );
}

fn a_function_after_a_value_leaves_the_order_of_effects(runtime: Runtime) {
    prints(
        runtime,
        "f = program(a) do\n\
           first = say([1]);\n\
           x = maybe(a)?;\n\
           wrap = program(l) do [say(l), first] done;\n\
           last = say([2]);\n\
           Some([wrap(x), [last]])\n\
         done",
        &[
            ("f(3)", "[1]\n[2]\n[3]\nSome([[[3], [1]], [[2]]])"),
            ("f(0)", "[1]\nNone"),
        ],
    );
}

conformance::suite!(Interp Wasmtime Wamr Native; a_result_gives_its_value_or_hands_its_reason_back an_option_gives_its_value_or_hands_none_back what_runs_before_a_question_mark_still_runs_and_what_follows_does_not a_question_mark_in_a_branch_goes_on_to_the_rest a_question_mark_after_and_or_or_runs_only_when_that_side_does question_marks_nest a_question_mark_answers_for_the_nearest_program_only a_method_a_pattern_and_functions_on_either_side_work a_tasks_program_takes_apart_what_it_receives the_order_of_definitions_and_statements_changes_nothing an_argument_after_a_question_mark_waits_for_it a_spread_field_after_a_question_mark_waits_for_it a_function_after_a_value_leaves_the_order_of_effects);
