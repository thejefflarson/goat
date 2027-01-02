//! The mistakes a first program makes, by what the message says and where it points.

use goat_testkit::turtle::check;

/// Each error as its message and the source it points at.
fn said(source: &str) -> Vec<(String, String)> {
    let Err(errors) = check(source) else {
        return Vec::new();
    };
    errors
        .iter()
        .map(|e| {
            let at = source[e.span.start..e.span.end].to_string();
            (e.message.clone(), at)
        })
        .collect()
}

#[track_caller]
fn says(source: &str, message: &str, at: &str) {
    assert_eq!(said(source), [(message.into(), at.into())], "{source}");
}

#[track_caller]
fn unknown(source: &str, name: &str, meant: &str) {
    let message = format!("unknown name `{name}`, did you mean `{meant}`?");
    says(source, &message, name);
}

#[track_caller]
fn no_guess(source: &str, name: &str) {
    says(source, &format!("unknown name `{name}`"), name);
}

#[test]
fn a_misspelled_function_variable_or_capital_is_suggested() {
    unknown("forwad(50)", "forwad", "forward");
    unknown("speed = 5; print(sped)", "sped", "speed");
    unknown("Forward(50)", "Forward", "forward");
    unknown("Prnt(1)", "Prnt", "print");
    unknown("size = 2; forward(szie)", "szie", "size");
    unknown("trpa(\"stop\")", "trpa", "trap");
    unknown(
        "walk = program(distance) do forward(distanse) done",
        "distanse",
        "distance",
    );
}

#[test]
fn nothing_is_suggested_when_two_names_are_equally_close_in_either_order() {
    for source in [
        "size1 = 1; size2 = 2; print(size3)",
        "size2 = 2; size1 = 1; print(size3)",
    ] {
        no_guess(source, "size3");
    }
}

#[test]
fn a_short_name_or_one_not_usable_there_is_not_suggested() {
    no_guess("x = 1; print(y)", "y");
    no_guess("print(sped); speed = 5", "sped");
    no_guess("f = program(distance) do 1 done; print(distanc)", "distanc");
}

#[test]
fn the_preludes_own_helpers_are_never_suggested() {
    no_guess("sort_ont([1])", "sort_ont");
    no_guess("dict_rotate_lef(1)", "dict_rotate_lef");
    no_guess("key_o(\"a\")", "key_o");
}

#[test]
fn a_helpers_name_the_program_takes_is_suggested() {
    unknown("sum_from = 1; print(sum_form)", "sum_form", "sum_from");
}

#[test]
fn a_misspelled_field_is_suggested() {
    let typo = "record is missing field `nmae`, but it has `name`. Check the spelling.";
    says("a = {name: \"Bo\"}; print(a.nmae)", typo, "a.nmae");
    says(
        "greet = program(p) do print(p.name) done; greet({nmae: \"Bo\"})",
        "record is missing field `name`, but it has `nmae`. Check the spelling.",
        "{nmae: \"Bo\"}",
    );
    says(
        "d = dict(); d.sett(1, 2)",
        "record is missing field `sett`, but it has `set`. Check the spelling.",
        "d.sett",
    );
    says(
        "a = {nose: 1, note: 2}; print(a.nope)",
        "record is missing field `nope`",
        "a.nope",
    );
}

#[test]
fn a_binding_where_a_question_belongs_says_how_to_compare() {
    let compare = "`=` gives `x` a value, so this is a Number, not true or false. \
                   To compare, write `x == 3`.";
    says("x = 3; if x = 3 then print(1) done", compare, "x = 3");
    says("print(not x = 3)", compare, "x = 3");
    says("print(true and x = 3)", compare, "x = 3");
    assert_eq!(said("if done_already = true then print(1) done"), []);
}

#[test]
fn a_call_without_brackets_says_to_add_them() {
    for (source, written, at) in [
        ("forward 50", "forward(50)", "50"),
        ("repeat 4 times do forward 50 done", "forward(50)", "50"),
        ("forward 50\nright 90", "forward(50)", "50\nright 90"),
        ("print \"hi\"", "print(\"hi\")", "\"hi\""),
        ("size = 2; forward size", "forward(size)", "size"),
        ("print [1]", "print(…)", "[1]"),
    ] {
        let message = format!("parse error: calls need brackets: write `{written}`");
        says(source, &message, at);
    }
}

#[test]
fn unfinished_and_unseparated_statements_are_not_taken_for_calls() {
    for source in [
        "forward(",
        "print(1,",
        "x =",
        "forward(50) forward(50)",
        "for i form 1 to 3 do print(i) done",
        "y = 1; x = y print\n(x",
        "a = 1; a a = 2",
        "job 5 = 6",
        "q {a} = p",
    ] {
        let messages = said(source);
        assert!(
            messages.iter().all(|(m, _)| !m.contains("brackets")),
            "{source}: {messages:?}"
        );
    }
}

#[test]
fn text_without_a_closing_quote_is_one_error_at_the_quote() {
    for source in [
        "print(\"hi",
        "print(\"hi)",
        "y = \"a\"; print(\"b)\nforward(1)",
    ] {
        let quote = source.rfind('"').unwrap();
        let errors = check(source).err().unwrap();
        assert_eq!(errors.len(), 1, "{source}: {errors:?}");
        assert_eq!(
            errors[0].message,
            "parse error: this text has no closing `\"`"
        );
        assert_eq!(errors[0].span.start, quote, "{source}");
    }
}

#[test]
fn a_wrong_argument_is_pointed_at() {
    let text = "type mismatch: expected `Number`, found `String`";
    let boolean = "type mismatch: expected `Number`, found `Bool`";
    says("forward(\"50\")", text, "\"50\"");
    says(
        "f = program(a, b) do a == b done; f(1, \"x\")",
        text,
        "\"x\"",
    );
    says(
        "turn = program(a, b) do forward(a); right(b) done; turn(1, true)",
        boolean,
        "true",
    );
    says("d = dict(); d.set(1, 2).set(\"a\", 3)", text, "\"a\"");
    says("item([1], \"0\")", text, "\"0\"");
}

#[test]
fn pointing_at_an_argument_stays_cheap_for_a_record_that_mentions_itself_often() {
    let methods: String = (0..40)
        .map(|i| format!("m{i}: program(self, x) do {{...self, v: x}} done, "))
        .collect();
    let source = format!(
        "make = program(v) do {{{methods}v: v}} done;\n\
         f = program(d) do d.v + 1 done; f(make(\"s\"))"
    );
    let text = "type mismatch: expected `Number`, found `String`";
    says(&source, text, "make(\"s\")");
}

#[test]
fn a_word_that_cannot_be_called_there_is_not_asked_for_brackets() {
    for source in [
        "while true do print(1) done",
        "loop 4 do right(90) done",
        "import math",
        "foo 5",
        "speed = 5; speed 6",
        "name = \"Bo\"; name \"x\"",
        "forward = 1; forward 6",
        "tag Dot; Dot 5",
        "sort_onto 5",
        "go = program() do done; f = program() do inner = 1 done; inner 5",
    ] {
        let messages = said(source);
        assert!(!messages.is_empty(), "{source}");
        let asked = messages.iter().any(|(m, _)| m.contains("brackets"));
        assert!(!asked, "{source}: {messages:?}");
    }
}

#[test]
fn a_name_that_can_be_called_there_is_asked_for_brackets() {
    for (source, written, at) in [
        ("print hello", "print(hello)", "hello"),
        ("forward speed", "forward(speed)", "speed"),
        ("d = dict(); d.set 1", "d.set(1)", "1"),
        (
            "math = {double: program(n) do n done}; math::double 5",
            "math::double(5)",
            "5",
        ),
        ("hop = program(n) do forward(n) done; hop 5", "hop(5)", "5"),
        ("f = program(g) do g 5 done", "g(5)", "5"),
        ("go = program(n) do go n done", "go(n)", "n"),
        ("tag Box(_)\nBox 5", "Box(5)", "5"),
        ("Some 5", "Some(5)", "5"),
        ("trap \"stop\"", "trap(\"stop\")", "\"stop\""),
    ] {
        let message = format!("parse error: calls need brackets: write `{written}`");
        says(source, &message, at);
    }
}
