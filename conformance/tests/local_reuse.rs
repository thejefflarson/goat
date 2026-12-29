//! The wasm backend gives bindings that are never in use together one local. These run shapes
//! where a wrong answer to "is it still in use" would change what a program prints or leak.

use conformance::Runtime;
use conformance::run;

/// The lines as one program, a `;` after each `print` that another line follows.
fn program(lines: &[&str]) -> String {
    let last = lines.len() - 1;
    lines
        .iter()
        .enumerate()
        .map(|(i, line)| {
            let sep = if i < last && line.starts_with("print(") {
                ";"
            } else {
                ""
            };
            format!("{line}{sep}\n")
        })
        .collect()
}

fn a_value_used_in_one_branch_survives_the_other(runtime: Runtime) {
    let src = program(&[
        "f = program(n) do",
        "  kept = [n, n + 1]",
        "  once = n * 10",
        "  a = if n > 1 then",
        "    other = [once]",
        "    other",
        "  else",
        "    late = [7, 8, 9]",
        "    late",
        "  done",
        "  {a: a, kept: kept}",
        "done",
        "print(f(1))",
        "print(f(2))",
    ]);
    assert_eq!(
        run(runtime, &src),
        "{a: [7, 8, 9], kept: [1, 2]}\n{a: [20], kept: [2, 3]}"
    );
}

fn a_reuse_token_that_turns_null_does_not_reach_a_later_value(runtime: Runtime) {
    let src = program(&[
        "bump = program(p) do {...p, x: p.x + 1} done",
        "a = {x: 1, name: \"a\"}",
        "b = bump(a)",
        "c = bump(b)",
        "d = bump({x: 10, name: \"d\"})",
        "print(a)",
        "print(b)",
        "print(c)",
        "print(d)",
    ]);
    assert_eq!(
        run(runtime, &src),
        "{name: \"a\", x: 1}\n{name: \"a\", x: 2}\n{name: \"a\", x: 3}\n{name: \"d\", x: 11}"
    );
}

fn a_string_loop_keeps_what_is_read_after_it(runtime: Runtime) {
    let src = program(&[
        "f = program(s) do",
        "  first = char_at(s, 0)",
        "  count = char_count(s)",
        "  last = char_at(s, count - 1)",
        "  same = first == last",
        "  third = char_at(s, 2)",
        "  {count: count, first: first, last: last, same: same, third: third}",
        "done",
        "print(f(\"héllo wörld h\"))",
    ]);
    assert_eq!(
        run(runtime, &src),
        "{count: 13, first: Some(\"h\"), last: Some(\"h\"), same: true, third: Some(\"l\")}"
    );
}

fn a_closure_keeps_its_captures_after_their_names_are_done(runtime: Runtime) {
    let src = program(&[
        "f = program(n) do",
        "  a = n + 1",
        "  add = program(x) do x + a done",
        "  b = n * 2",
        "  c = b + 3",
        "  add(c) + add(b)",
        "done",
        "print(f(5))",
    ]);
    assert_eq!(run(runtime, &src), "35");
}

fn a_long_block_runs(runtime: Runtime) {
    let mut lines = vec!["x = 0".to_owned()];
    lines.extend((0..3000).map(|i| format!("a{i} = x + {i}")));
    lines.push("print(a2999)".to_owned());
    let lines: Vec<&str> = lines.iter().map(String::as_str).collect();
    assert_eq!(run(runtime, &program(&lines)), "2999");
}

conformance::suite!(Wasmtime Native; a_value_used_in_one_branch_survives_the_other a_reuse_token_that_turns_null_does_not_reach_a_later_value a_string_loop_keeps_what_is_read_after_it a_closure_keeps_its_captures_after_their_names_are_done a_long_block_runs);
