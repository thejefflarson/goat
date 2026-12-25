//! A `match` on list patterns runs an arm that several lengths reach from one
//! place. Each runtime prints, stops and frees as the interpreter does.

use conformance::{Runtime, run, trap_text};

/// `f` applied to a list of each length up to five, one result a line.
fn each_length(function: &str) -> String {
    let calls: String = (0..=5)
        .map(|length| {
            let items: Vec<String> = (1..=length).map(|i| format!("\"w{i}\"")).collect();
            format!(";\nprint(f([{}]))", items.join(", "))
        })
        .collect();
    format!("{function}{calls}")
}

fn the_arm_that_fits_runs(runtime: Runtime) {
    let source = each_length(
        "f = program(xs) do match xs do [a, b] then join_text(a, b) \
         [first, ...rest] then if length(rest) > 0 then first else join_text(first, \"!\") done [] then \"none\" done done",
    );
    assert_eq!(run(runtime, &source), "none\nw1!\nw1w2\nw1\nw1\nw1");
}

fn a_shared_else_runs_and_prints_once(runtime: Runtime) {
    let source = each_length(
        "other = program() do print(\"else\"); \"other\" done;\n\
         f = program(xs) do match xs do [a, b, c] then join_text(a, c) [a] then a \
         else other() done done",
    );
    assert_eq!(
        run(runtime, &source),
        "else\nother\nw1\nelse\nother\nw1w3\nelse\nother\nelse\nother"
    );
}

fn overlapping_arms_take_the_first_that_fits(runtime: Runtime) {
    let source = each_length(
        "f = program(xs) do match xs do [a, b, c, d] then d [a, b] then b \
         [a, b, c, ...r] then c [a, ...r] then a [...r] then \"all\" done done",
    );
    assert_eq!(run(runtime, &source), "all\nw1\nw2\nw3\nw4\nw3");
}

fn an_arm_using_a_question_mark_under_nested_catch_alls_runs(runtime: Runtime) {
    let source = "f = program(xs, o) do v = match xs do [a, b, c] then 1 \
                  [...r] then match r do [a, b, c] then 7 else match xs do [a] then o? \
                  [a, b, c] then 7 [...r] then o? done done done; Some(v) done;\n\
                  print(f([1], Some(2)));\nprint(f([1, 2], None))";
    assert_eq!(run(runtime, source), "Some(2)\nNone");
}

fn a_scrutinee_that_is_not_a_name_is_evaluated_once(runtime: Runtime) {
    let source = "make = program() do print(\"made\"); [1, 2, 3] done;\n\
                  print(match make() do [a] then a else 7 done);\n\
                  print(match make() do [a, b] then a [...r] then length(r) done)";
    assert_eq!(run(runtime, source), "made\n7\nmade\n3");
}

fn a_shared_arm_holds_its_own_matches_and_functions(runtime: Runtime) {
    let source = each_length(
        "f = program(xs) do match xs do [a, b] then b \
         [first, ...rest] then program() do match rest do [c] then join_text(first, c) \
         [c, ...more] then join_text(c, first) [] then first done done() \
         [] then \"none\" done done",
    );
    assert_eq!(run(runtime, &source), "none\nw1\nw2\nw2w1\nw2w1\nw2w1");
}

fn a_question_mark_in_a_shared_arm_answers_the_program(runtime: Runtime) {
    let source = "note = program(v) do print(\"before\"); v done;\n\
         f = program(xs, o) do\n  \
         x = match xs do [a, b] then b [a, ...r] then note(a) + o? \
         [] then 0 done;\n  print(\"after\");\n  Some(x)\ndone;\n\
         print(f([], None));\nprint(f([1], None));\nprint(f([1], Some(10)));\n\
         print(f([1, 2], None));\nprint(f([1, 2, 3], Some(20)))";
    assert_eq!(
        run(runtime, source),
        "after\nSome(0)\nbefore\nNone\nbefore\nafter\nSome(11)\nafter\nSome(2)\nbefore\nafter\nSome(21)"
    );
}

fn a_trap_in_a_shared_arm_stops_the_program(runtime: Runtime) {
    for list in ["[1]", "[1, 2, 3]"] {
        let source = format!(
            "f = program(xs) do match xs do [a, b] then 0 [a, ...r] then trap(\"odd\") \
             [] then 0 done done;\nprint(f({list}))"
        );
        assert_eq!(trap_text(runtime, &source), "trap: odd", "{source}");
    }
}

fn a_long_loop_over_shared_arms_frees_every_list(runtime: Runtime) {
    let source = "build = program(i, out) do if i == 0 then out else build(i - 1, link([i], out)) \
                  done done;\n\
                  walk = program(xs, sum) do match xs do [a, b] then sum + length(a) + length(b) \
                  [head, ...tail] then walk(tail, sum + length(head)) [] then sum done done;\n\
                  print(walk(build(500, []), 0))";
    assert_eq!(run(runtime, source), "500");
}

/// The most matches the checker accepts, each inside the arm `inside` puts it in.
fn deepest(inside: impl Fn(&str) -> String) -> String {
    let nested = |depth: usize| {
        let body = (0..depth).fold("1".to_string(), |body, _| inside(&body));
        format!("f = program(xs) do {body} done;\nprint(f([1]))")
    };
    let depth = (1..)
        .take_while(|&depth| goat_testkit::turtle::check(&nested(depth)).is_ok())
        .last()
        .expect("one match is accepted");
    assert!(depth >= 8, "{depth}");
    nested(depth)
}

fn the_deepest_nesting_accepted_runs(runtime: Runtime) {
    let short = |body: &str| format!("match xs do [a] then 0 [...r] then {body} done");
    assert_eq!(run(runtime, &deepest(short)), "0");
    let long = |body: &str| {
        let arms: String = (2..=12)
            .rev()
            .map(|n| {
                let names: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
                format!("[{}] then 0 ", names.join(", "))
            })
            .collect();
        format!("match xs do {arms}[] then 0 [...r] then {body} done")
    };
    assert_eq!(run(runtime, &deepest(long)), "1");
    let other = |body: &str| format!("match xs do [a, b] then 0 [] then 0 else {body} done");
    assert_eq!(run(runtime, &deepest(other)), "1");
    // An arm for every length runs after the tree, in one test after another.
    assert_eq!(run(runtime, &an_arm_for_every_length(120)), "1");
}

fn an_arm_for_every_length(longest: usize) -> String {
    let arms: String = (1..=longest)
        .map(|n| {
            let names: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
            format!("[{}] then a0 ", names.join(", "))
        })
        .collect();
    format!("f = program(xs) do match xs do {arms}else 7 done done;\nprint(f([1, 2]))")
}

conformance::suite!(Wasmtime Native; the_arm_that_fits_runs a_shared_else_runs_and_prints_once overlapping_arms_take_the_first_that_fits a_scrutinee_that_is_not_a_name_is_evaluated_once an_arm_using_a_question_mark_under_nested_catch_alls_runs a_shared_arm_holds_its_own_matches_and_functions a_question_mark_in_a_shared_arm_answers_the_program a_trap_in_a_shared_arm_stops_the_program a_long_loop_over_shared_arms_frees_every_list the_deepest_nesting_accepted_runs);

fn wasm_bytes(source: &str) -> usize {
    let checked = goat_testkit::turtle::check(source).expect("checks");
    let program = goat_mir::mono_with(&checked, goat::Profile::Desktop, goat_mir::Tasks::Caught)
        .expect("monomorphizes");
    goat_wasm::emit(&program).expect("emits").len()
}

#[test]
fn a_shared_arm_adds_little_to_the_module() {
    let names = |length: usize| {
        let names: Vec<String> = (0..length).map(|i| format!("a{i}")).collect();
        names.join(", ")
    };
    let program = |first: &str, longest: usize, last: &str| {
        let arms: String = (1..longest)
            .map(|length| format!("[{}] then a0 ", names(length)))
            .collect();
        format!("f = program(xs) do match xs do {first} {arms}{last} done done;\nprint(f([1]))")
    };
    for longest in [15, 30] {
        let catch_all = format!("[{}, ...r] then 7", names(longest));
        let without = wasm_bytes(&program("[] then 7", longest, &catch_all));
        let with = wasm_bytes(&program("", longest, "else 7"));
        assert!(with < without * 2, "{longest}: {without} then {with}");
    }
}
