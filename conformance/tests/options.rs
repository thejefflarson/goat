//! Lookups answer an option (ADR 0050). Every case agrees with the interpreter and leaves no
//! heap object live.

use conformance::{Runtime, run, trap_text};

/// Runs each `lookup` as a program over the same `setup`, wanting what it prints.
fn prints(runtime: Runtime, setup: &str, cases: &[(&str, &str)]) {
    for (lookup, printed) in cases {
        let src = format!("{setup}\nprint({lookup})");
        assert_eq!(run(runtime, &src), *printed, "{src}");
    }
}

/// Lists of heap values, so a lookup that loses or repeats a reference shows.
const LISTS: &str = "word = join_text(\"g\", \"oat\")\n\
                     xs = [[word], [join_text(word, \"s\")]]\n\
                     no = rest([[word]])\n\
                     empty = expect(no, \"a rest\")";

fn item_answers_none_outside_the_list(runtime: Runtime) {
    prints(
        runtime,
        LISTS,
        &[
            ("item(xs, 0)", "Some([\"goat\"])"),
            ("item(xs, -1)", "Some([\"goats\"])"),
            ("item(xs, -2)", "Some([\"goat\"])"),
            ("item(xs, 2)", "None"),
            ("item(xs, -3)", "None"),
            ("item(empty, 0)", "None"),
            ("item(empty, -1)", "None"),
        ],
    );
}

fn first_and_rest_answer_none_for_an_empty_list(runtime: Runtime) {
    prints(
        runtime,
        LISTS,
        &[
            ("first(xs)", "Some([\"goat\"])"),
            ("rest(xs)", "Some([[\"goats\"]])"),
            ("first(empty)", "None"),
            ("rest(empty)", "None"),
        ],
    );
}

fn biggest_and_smallest_answer_none_for_an_empty_list(runtime: Runtime) {
    prints(
        runtime,
        LISTS,
        &[
            ("biggest(xs)", "Some([\"goats\"])"),
            ("smallest(xs)", "Some([\"goat\"])"),
            ("biggest(empty)", "None"),
            ("smallest(empty)", "None"),
        ],
    );
}

fn char_at_answers_none_outside_the_text(runtime: Runtime) {
    prints(
        runtime,
        "word = join_text(\"é\", \"日\")\nempty = byte_slice(word, 0, 0)",
        &[
            ("char_at(word, 0)", "Some(\"é\")"),
            ("char_at(word, -1)", "Some(\"日\")"),
            ("char_at(word, -2)", "Some(\"é\")"),
            ("char_at(word, 2)", "None"),
            ("char_at(word, -3)", "None"),
            ("char_at(empty, 0)", "None"),
            ("char_at(empty, -1)", "None"),
        ],
    );
}

fn the_helpers_take_an_option_apart(runtime: Runtime) {
    let setup = "word = join_text(\"g\", \"oat\")\n\
                 words = [[word]]\n\
                 inside = program(row) do first(row) done";
    prints(
        runtime,
        setup,
        &[
            ("unwrap_or(first(words), [])", "[\"goat\"]"),
            (
                "unwrap_or(item(words, 4), [join_text(word, \"!\")])",
                "[\"goat!\"]",
            ),
            (
                "expect(first(words), join_text(\"no \", word))",
                "[\"goat\"]",
            ),
            ("and_then(first(words), inside)", "Some(\"goat\")"),
            ("and_then(item(words, 4), inside)", "None"),
            ("first(words) == Some([word])", "true"),
            ("biggest([None, Some(word), None])", "Some(Some(\"goat\"))"),
            ("smallest([Some(word), None])", "Some(None)"),
        ],
    );
}

fn expect_stops_with_a_text_the_program_builds(runtime: Runtime) {
    for src in [
        "expect(item([], 0), join_text(\"no \", \"item\"))",
        "expect(and_then(first([1]), program(n) do None done), \"no item\")",
    ] {
        assert_eq!(trap_text(runtime, src), "trap: no item", "{src}");
    }
}

fn an_option_dropped_as_a_statement_is_freed(runtime: Runtime) {
    let src = "word = join_text(\"g\", \"oat\")\n\
               item([word], 0);\n\
               char_at(word, 1);\n\
               dict().set(word, [word]).get(word);\n\
               print(word)";
    assert_eq!(run(runtime, src), "goat");
}

/// The queues of channels, the handles of tasks, `dict` and `agent` look inside their own lists
/// and options.
fn the_preludes_own_lookups_still_work(runtime: Runtime) {
    let src = "talk = channel();
talk.send(join_text(\"a\", \"b\"));
talk.send(\"c\");
job = spawn(program() do talk.receive() done);
print(unwrap(job.receive()));
print(talk.receive());
print(talk.try_receive());
d = dict().set(2, [\"two\"]).set(1, [\"one\"]).remove(2)
print(d.get(1));
print(d.get(2));
print(d.has(1));
inbox = channel();
inbox.send(3);
inbox.send(0);
count = program(total, n) do if n == 0 then None else Some(total + n) done done
done_job = agent(inbox, 0, count);
print(unwrap(done_job.receive()))";
    assert_eq!(
        run(runtime, src),
        "ab\nc\nNone\nSome([\"one\"])\nNone\ntrue\n3"
    );
}

conformance::suite!(Interp Wasmtime Wamr Native; item_answers_none_outside_the_list first_and_rest_answer_none_for_an_empty_list biggest_and_smallest_answer_none_for_an_empty_list char_at_answers_none_outside_the_text the_helpers_take_an_option_apart expect_stops_with_a_text_the_program_builds an_option_dropped_as_a_statement_is_freed the_preludes_own_lookups_still_work);
