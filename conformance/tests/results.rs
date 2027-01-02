//! Results (ADR 0050). Every case agrees with the interpreter and leaves no heap object live.

use conformance::{Runtime, run, trap_text};

/// An answer and a reason that both live on the heap, so a lost or repeated reference shows.
const SETUP: &str = "word = join_text(\"g\", \"oat\")\n\
                     ok = ok_or(first([[word]]), join_text(\"no \", word))\n\
                     bad = ok_or(first(expect(rest([[word]]), \"a rest\")), join_text(\"no \", word))";

fn prints(runtime: Runtime, cases: &[(&str, &str)]) {
    for (expression, printed) in cases {
        let src = format!("{SETUP}\nprint({expression})");
        assert_eq!(run(runtime, &src), *printed, "{src}");
    }
}

fn ok_or_adds_the_reason(runtime: Runtime) {
    prints(
        runtime,
        &[
            ("ok", "Ok([\"goat\"])"),
            ("bad", "Err(\"no goat\")"),
            ("[ok, bad]", "[Ok([\"goat\"]), Err(\"no goat\")]"),
            ("ok == Ok([word])", "true"),
            ("bad == Err(join_text(\"no \", word))", "true"),
        ],
    );
}

fn unwrap_and_to_option_take_a_result_apart(runtime: Runtime) {
    prints(
        runtime,
        &[
            ("unwrap(ok)", "[\"goat\"]"),
            ("to_option(ok)", "Some([\"goat\"])"),
            ("to_option(bad)", "None"),
            ("unwrap_or(to_option(bad), [word])", "[\"goat\"]"),
        ],
    );
}

fn unwrap_stops_with_the_reason_unchanged(runtime: Runtime) {
    for (src, reason) in [
        (format!("{SETUP}\nunwrap(bad)"), "no goat"),
        (
            "f = program(why) do unwrap(Err(why)) + 1 done\n\
             f(join_text(\"né 日本 \", \"🐐\"))"
                .to_string(),
            "né 日本 🐐",
        ),
        ("unwrap(Err(\"\")) + 1".to_string(), ""),
    ] {
        assert_eq!(trap_text(runtime, &src), format!("trap: {reason}"), "{src}");
    }
}

fn a_named_or_matched_result_is_freed(runtime: Runtime) {
    let src = "word = join_text(\"g\", \"oat\")\n\
               make = program(n) do if n == 0 then Ok([word]) else Err(word) done done\n\
               talk = channel(); talk.send(make(1));\n\
               for n in [0, 1] do ignored = make(n) done;\n\
               ignored = talk.try_receive();\n\
               match make(0) do Ok(xs) then print(xs) Err(why) then print(why) done;\n\
               ignored = make(1)\n\
               print(word)";
    assert_eq!(run(runtime, src), "[\"goat\"]\ngoat");
}

fn the_results_example(runtime: Runtime) {
    let src = include_str!("../../examples/results.goat");
    assert_eq!(run(runtime, src), "8\nno price for pie\n3\n0\ndone");
}

conformance::suite!(Interp Wasmtime Wamr Native; ok_or_adds_the_reason unwrap_and_to_option_take_a_result_apart unwrap_stops_with_the_reason_unchanged a_named_or_matched_result_is_freed the_results_example);
