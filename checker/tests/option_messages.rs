//! What the checker says about goat's `Option` (ADR 0050): the words, and what they underline.

use goat_checker::GoatError;
use goat_testkit::turtle::check;

fn errors(source: &str) -> Vec<GoatError> {
    check(source).err().unwrap_or_default()
}

fn messages(source: &str) -> Vec<String> {
    errors(source).into_iter().map(|e| e.message).collect()
}

/// The one error of `source`, with the text it underlines.
fn one_error(source: &str) -> (String, &str) {
    let errors = errors(source);
    assert_eq!(errors.len(), 1, "{source}: {errors:?}");
    let error = &errors[0];
    (
        error.message.clone(),
        &source[error.span.start..error.span.end],
    )
}

fn assert_says(source: &str, underlined: &str, message: &str) {
    assert_eq!(
        one_error(source),
        (message.to_string(), underlined),
        "{source}"
    );
}

/// The template for an option used as a plain value, with a fallback.
fn plain(opening: &str, call: &str, not: &str, fallback: &str) -> String {
    format!(
        "{opening} `Some(…)` or `None`, not {not}. Write `unwrap_or({call}, {fallback})` to use \
         {fallback} when it's `None`, or `expect({call}, \"why it's there\")` to stop the program."
    )
}

fn no_item(call: &str) -> String {
    format!("The list may have no item there, so `{call}` answers")
}

fn maybe_empty(call: &str) -> String {
    format!("The list may be empty, so `{call}` answers")
}

#[test]
fn arithmetic_and_comparison_say_the_same_on_the_same_range() {
    let message = plain(
        &no_item("item(scores, 0)"),
        "item(scores, 0)",
        "a number",
        "0",
    );
    for use_of_it in [
        "item(scores, 0) + 1",
        "1 + item(scores, 0)",
        "item(scores, 0) > 1",
        "1 < item(scores, 0)",
    ] {
        let source = format!("scores = [1]\n{use_of_it}");
        assert_says(&source, "item(scores, 0)", &message);
    }
}

#[test]
fn each_lookup_says_why_it_may_find_nothing() {
    for call in ["first(xs)", "biggest(xs)", "smallest(xs)"] {
        let source = format!("xs = [1]\n{call} * 2");
        let message = plain(&maybe_empty(call), call, "a number", "0");
        assert_says(&source, call, &message);
    }
    assert_says(
        "xs = [1]\nsum(rest(xs))",
        "rest(xs)",
        &plain(&maybe_empty("rest(xs)"), "rest(xs)", "a list", "[]"),
    );
    assert_says(
        "word = \"a\"\njoin_text(\"a\", char_at(word, 0))",
        "char_at(word, 0)",
        &plain(
            "The text may have no letter there, so `char_at(word, 0)` answers",
            "char_at(word, 0)",
            "a text",
            "\"\"",
        ),
    );
    let get = "scores.get(\"ana\")";
    assert_says(
        "scores = dict().set(\"ana\", 1)\nscores.get(\"ana\") + 1",
        get,
        &plain(
            &format!("The dictionary may not have that key, so `{get}` answers"),
            get,
            "a number",
            "0",
        ),
    );
    let receive = "talk.try_receive()";
    assert_says(
        "talk = channel()\ntalk.send(1);\ntalk.try_receive() + 1",
        receive,
        &plain(
            &format!("There may be no message yet, so `{receive}` answers"),
            receive,
            "a number",
            "0",
        ),
    );
}

#[test]
fn a_users_function_and_a_name_have_no_reason_to_give() {
    assert_says(
        "half = program(n) do if n > 0 then Some(n) else None done done\nhalf(4) + 1",
        "half(4)",
        &plain("`half(4)` answers", "half(4)", "a number", "0"),
    );
    assert_says(
        "x = first([1])\nx + 1",
        "x",
        &plain("`x` is", "x", "a number", "0"),
    );
}

#[test]
fn the_fallback_follows_what_is_inside() {
    assert_says(
        "xs = [true]\nfirst(xs) and true",
        "first(xs)",
        &plain(&maybe_empty("first(xs)"), "first(xs)", "a Bool", "false"),
    );
    assert_says(
        "xs = [\"a\"]\nfirst(xs) + \"b\"",
        "first(xs)",
        &plain(&maybe_empty("first(xs)"), "first(xs)", "a text", "\"\""),
    );
    assert_says(
        "xs = [{a: 1}]\nfirst(xs).a",
        "first(xs)",
        "The list may be empty, so `first(xs)` answers `Some(…)` or `None`, not a record. \
         `match` it, or write `expect(first(xs), \"why it's there\")` to stop the program.",
    );
}

#[test]
fn a_long_or_multi_line_call_is_written_as_dots() {
    let long = "item(a_rather_long_name_for_a_list, 0 + 0 + 0)";
    for call in [long, "item(a_rather_long_name_for_a_list,\n  0)"] {
        let source = format!("a_rather_long_name_for_a_list = [1]\n{call} + 1");
        let message = plain(&no_item("…"), "…", "a number", "0");
        assert_says(&source, call, &message);
    }
}

#[test]
fn the_underline_is_on_the_option_wherever_a_plain_value_is_needed() {
    let number = |call: &str| plain(&maybe_empty(call), call, "a number", "0");
    for (source, call) in [
        (
            "xs = [1]\nmove = program(n) do n + 1 done\nmove(first(xs))",
            "first(xs)",
        ),
        ("xs = [1]\nitem(xs, first(xs))", "first(xs)"),
        ("xs = [1]\nhas(xs, first(xs))", "first(xs)"),
        (
            "xs = [1]\nfor i from 0 to first(xs) do print(i) done",
            "first(xs)",
        ),
        (
            "xs = [1]\nfor i from first(xs) to 3 do print(i) done",
            "first(xs)",
        ),
        (
            "xs = [1]\nrepeat first(xs) times do print(1) done",
            "first(xs)",
        ),
    ] {
        assert_says(source, call, &number(call));
    }
    let list = plain(&no_item("item(xs, 0)"), "item(xs, 0)", "a list", "[]");
    assert_says(
        "xs = [[1]]\nfor x in item(xs, 0) do print(x) done",
        "item(xs, 0)",
        &list,
    );
    assert_says(
        "xs = [[1]]\nmatch item(xs, 0) do [a] then a else 0 done",
        "item(xs, 0)",
        &list,
    );
    assert_says(
        "xs = [true]\nif first(xs) then 1 else 2 done",
        "first(xs)",
        &plain(&maybe_empty("first(xs)"), "first(xs)", "a Bool", "false"),
    );
    assert_says(
        "xs = [true]\nnot first(xs)",
        "first(xs)",
        &plain(&maybe_empty("first(xs)"), "first(xs)", "a Bool", "false"),
    );
}

#[test]
fn an_option_compared_with_a_plain_value_is_told_to_wrap_it() {
    for (source, underlined, message) in [
        (
            "xs = [1]\nitem(xs, 0) == 1",
            "item(xs, 0)",
            "`item(xs, 0)` answers `Some(…)` or `None`. To compare it with 1, write \
             `item(xs, 0) == Some(1)`.",
        ),
        (
            "xs = [1]\n1 != item(xs, 0)",
            "item(xs, 0)",
            "`item(xs, 0)` answers `Some(…)` or `None`. To compare it with 1, write \
             `item(xs, 0) != Some(1)`.",
        ),
        (
            "xs = [1]\ny = first(xs)\ny == 1",
            "y",
            "`y` is `Some(…)` or `None`. To compare it with 1, write `y == Some(1)`.",
        ),
        (
            "xs = [1]\nmatch first(xs) do 1 then 2 else 3 done",
            "first(xs)",
            "`first(xs)` answers `Some(…)` or `None`. To compare it with 1, write \
             `first(xs) == Some(1)`.",
        ),
    ] {
        assert_says(source, underlined, message);
    }
}

#[test]
fn a_lookup_inside_a_lookup_is_shown_and_then() {
    for (source, underlined, inner) in [
        (
            "grid = [[1]]\ny = 0\nx = 0\nitem(item(grid, y), x)",
            "item(grid, y)",
            "program(row) do item(row, x) done",
        ),
        (
            "grid = [[1]]\ny = 0\nfirst(item(grid, y))",
            "item(grid, y)",
            "program(row) do first(row) done",
        ),
    ] {
        let message = format!(
            "`{underlined}` answers `Some(…)` or `None`, not a list. To look inside it, write \
             `and_then({underlined}, {inner})`."
        );
        assert_says(source, underlined, &message);
    }
    assert_says(
        "words = [\"a\"]\nchar_at(first(words), 0)",
        "first(words)",
        "`first(words)` answers `Some(…)` or `None`, not a text. To look inside it, write \
         `and_then(first(words), program(word) do char_at(word, 0) done)`.",
    );
}

#[test]
fn and_thens_program_must_answer_an_option() {
    let message = "The program you give `and_then` must answer `Some(…)` or `None`. Put \
                   `Some(…)` around its answer.";
    assert_says(
        "and_then(first([1]), program(n) do n + 1 done)",
        "n + 1",
        message,
    );
    assert_says("and_then(first([1]), sqrt)", "sqrt", message);
}

#[test]
fn the_plain_branch_is_told_to_say_some() {
    let message = "The other branch answers `Some(…)` or `None`. Write `Some(0)` here, or `None` \
                   for nothing.";
    for source in [
        "if true then first([1]) else 0 done",
        "if true then 0 else first([1]) done",
        "match first([1]) do Some(n) then first([1]) None then 0 done",
        "match first([1]) do Some(n) then 0 None then first([1]) done",
    ] {
        assert_says(source, "0", message);
    }
}

#[test]
fn a_helper_given_a_plain_value_says_to_use_it() {
    for source in [
        "unwrap_or(5, 0)",
        "expect(5, \"x\")",
        "and_then(5, program(n) do Some(n) done)",
    ] {
        assert_says(
            source,
            "5",
            "`5` is already a plain value, so there is nothing to take out. Use it as it is.",
        );
    }
}

#[test]
fn expect_needs_words_and_they_are_text() {
    assert_says(
        "xs = [1]\nexpect(item(xs, 0))",
        "expect(item(xs, 0))",
        "`expect` also needs the words to stop with: `expect(item(xs, 0), \"why it's there\")`.",
    );
    assert_says(
        "xs = [1]\nexpect(item(xs, 0), 5)",
        "5",
        "The second part of `expect` is the message to stop with, so it must be text.",
    );
}

#[test]
fn the_old_names_say_the_new_ones_and_nothing_else() {
    let some = "`Found` is called `Some` now.";
    let none = "`Missing` is called `None` now.";
    for source in ["x = Found(1)\nx", "x = Found\nx"] {
        assert_says(source, "Found", some);
    }
    assert_says("x = Missing\nx", "Missing", none);
    assert_says("x = Missing(1)\nx", "Missing", none);
    for source in [
        "match first([1]) do Found(x) then x Missing then 0 done",
        "match first([1]) do Missing then 0 Found(x) then x done",
        "match first([1]) do Found then 1 Missing then 0 done",
    ] {
        let mut said = messages(source);
        said.sort();
        assert_eq!(said, [some, none], "{source}");
    }
}

#[test]
fn a_program_that_declares_the_old_names_keeps_them() {
    let source = "tag Prize = Found(_) | Missing\n\
                  match Found(1) do Found(x) then x Missing then 0 done";
    assert_eq!(messages(source), [] as [&str; 0]);
}

#[test]
fn a_missing_arm_says_what_to_add() {
    assert_says(
        "match first([1]) do Some(x) then x done",
        "first([1])",
        "`match` doesn't handle `None`; add an arm for it, like `None then …`, or an `else`",
    );
    assert_says(
        "match first([1]) do None then 0 done",
        "first([1])",
        "`match` doesn't handle `Some`; add an arm for it, like `Some(x) then …`, or an `else`",
    );
}

#[test]
fn a_programs_own_option_gets_none_of_these() {
    for source in [
        "tag Maybe = None | Some(_)\nSome(1) + 1",
        "tag Option = None | Some(_)\nx = Some(1)\nx == 1",
        "tag Maybe = None | Some(_)\nmatch Some(1) do Some(x) then x done",
        "tag Maybe = None | Some(_)\nif true then Some(1) else 0 done",
        "tag Weapon = None | Sword\nfirst([1]) + 1",
        "tag Weapon = None | Sword\nmatch first([1]) do Some(x) then x done",
    ] {
        let said = messages(source);
        assert!(!said.is_empty(), "{source}");
        for message in said {
            for ours in ["`Some(…)` or `None`", "like `"] {
                assert!(!message.contains(ours), "{source}: {message}");
            }
        }
    }
}

#[test]
fn statement_order_decides_neither_the_verdict_nor_these_messages() {
    let parameter = |body: &str| format!("f = program(x) do\n{body}\n1\ndone\nf");
    for body in [
        "a = x + 1\nb = unwrap_or(x, 0)",
        "b = unwrap_or(x, 0)\na = x + 1",
    ] {
        let said = messages(&parameter(body));
        assert_eq!(said.len(), 1, "{body}: {said:?}");
        assert!(!said[0].contains("`Some(…)`"), "{body}: {said:?}");
        assert!(
            !said[0].contains("already a plain value"),
            "{body}: {said:?}"
        );
    }
    let statements = ["print(first(xs) + 1);", "print(sum(rest(xs)));"];
    let said = |order: [&str; 2]| {
        let mut said = messages(&format!("xs = [1]\n{}\n{}", order[0], order[1]));
        said.sort();
        said
    };
    assert_eq!(said(statements), said([statements[1], statements[0]]));
    assert_eq!(said(statements).len(), 2);
}

#[test]
fn an_option_dropped_as_a_statement_is_accepted() {
    for source in [
        "d = dict()\nd.get(\"b\");",
        "xs = [1]\nitem(xs, 9);",
        "for i from 1 to 2 do first([i]) done",
        "talk = channel()\ntalk.send(1);\ntalk.try_receive();",
    ] {
        assert_eq!(messages(source), [] as [&str; 0], "{source}");
    }
}
