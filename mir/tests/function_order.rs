//! Functions are generalized with the ones they call in a cycle and no others, so no order of
//! a set of definitions changes its verdict, types or output (ADR 0003).

use goat_checker::export::certify;
use goat_mir::interp::{Piece, run};
use goat_mir::{mono, verify};
use goat_testkit::turtle::check;

fn permutations(items: &[&str]) -> Vec<Vec<String>> {
    if items.is_empty() {
        return vec![Vec::new()];
    }
    let mut all = Vec::new();
    for at in 0..items.len() {
        let mut rest = items.to_vec();
        let first = rest.remove(at);
        for mut tail in permutations(&rest) {
            tail.insert(0, first.to_string());
            all.push(tail);
        }
    }
    all
}

fn certified(source: &str) {
    let checked = check(source).unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    if let Err(failure) = certify(&checked) {
        panic!("{source}\ndoes not certify: {failure}");
    }
}

/// The lines `source` prints, once it has checked, lowered and verified.
fn printed(source: &str) -> Vec<String> {
    let checked = check(source).unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    let program = mono(&checked).unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    assert_eq!(verify(&program), Ok(()), "{source}");
    let outcome = run(&program).unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    assert_eq!(outcome.live_allocations, 0, "{source}");
    outcome
        .printed
        .iter()
        .map(|line| {
            line.iter()
                .map(|piece| match piece {
                    Piece::Number(n) => n.to_string(),
                    Piece::Int(n) => n.to_string(),
                    Piece::Text(text) => String::from_utf8_lossy(text).into_owned(),
                })
                .collect()
        })
        .collect()
}

fn type_of(source: &str) -> String {
    let checked = check(source).unwrap_or_else(|e| panic!("{source}\n{e:?}"));
    checked.typed.show(&checked.typed.root_ty)
}

/// Every order of `definitions`, between `before` and each of the two tails, gives `ty` for
/// the record `types` and prints `output` from `uses`.
fn assert_every_order(
    before: &str,
    definitions: &[&str],
    (types, ty): (&str, &str),
    (uses, output): (&str, &[&str]),
) {
    for order in permutations(definitions) {
        let block = format!("{before}{}\n", order.join("\n"));
        assert_eq!(type_of(&format!("{block}{types}")), ty, "{block}{types}");
        let source = format!("{block}{uses}");
        certified(&source);
        assert_eq!(printed(&source), output, "{source}");
    }
}

#[test]
fn a_function_used_before_a_later_helper_is_still_used_at_two_types() {
    assert_every_order(
        "",
        &[
            "show = program(v) do frame(v) done",
            "greet = program() do show(\"hello\") done",
            "frame = program(v) do [v] done",
        ],
        (
            "{show: show, greet: greet, frame: frame}",
            "{show: (a) -> List(a), greet: () -> List(String), frame: (b) -> List(b)}",
        ),
        ("greet();\nprint(show(3))", &["[3]"]),
    );
}

#[test]
fn a_chain_is_generalized_from_its_far_end() {
    assert_every_order(
        "",
        &[
            "a = program(v) do b(v) done",
            "b = program(v) do c(v) done",
            "c = program(v) do {v: v} done",
            "d = program() do {n: a(1), s: a(\"x\"), t: b(true)} done",
        ],
        ("d", "() -> {n: {v: Number}, s: {v: String}, t: {v: Bool}}"),
        (
            "print(d());\nprint(c(2))",
            &["{n: {v: 1}, s: {v: \"x\"}, t: {v: true}}", "{v: 2}"],
        ),
    );
}

#[test]
fn a_diamond_shares_its_base_at_two_types() {
    assert_every_order(
        "",
        &[
            "top = program(v) do {l: left(v), r: right()} done",
            "left = program(v) do base(v) done",
            "right = program() do base(\"r\") done",
            "base = program(v) do [v] done",
        ],
        ("top", "(a) -> {l: List(a), r: List(String)}"),
        ("print(top(1))", &["{l: [1], r: [\"r\"]}"]),
    );
}

#[test]
fn a_cycle_is_one_group_and_its_users_wait_for_it() {
    assert_every_order(
        "",
        &[
            "ping = program(v, n) do if n < 1 then v else pong(v, n - 1) done done",
            "pong = program(v, n) do if n < 1 then v else ping(v, n - 1) done done",
            "words = program() do ping(\"w\", 3) done",
            "count = program() do pong(7, 2) done",
        ],
        ("{w: words, c: count}", "{w: () -> String, c: () -> Number}"),
        ("print(words());\nprint(count())", &["w", "7"]),
    );
}

#[test]
fn functions_inside_a_function_are_ordered_the_same_way() {
    for inner in permutations(&[
        "show = program(v) do frame(v) done",
        "greet = program() do show(\"hello\") done",
        "frame = program(v) do [v, v] done",
    ]) {
        let source = format!(
            "outer = program(k) do\n{}\ngreet();\nshow(k) done\nprint(outer(3))",
            inner.join("\n")
        );
        assert_eq!(printed(&source), ["[3, 3]"], "{source}");
    }
}

#[test]
fn a_method_using_a_later_function_leaves_it_generic() {
    for order in permutations(&[
        "make = program(n) do {v: n, get: program(self) do wrap(self.v) done} done",
        "name = program() do wrap(\"n\") done",
        "wrap = program(v) do [v] done",
    ]) {
        let block = order.join("\n");
        let types = format!("{block}\n{{m: make(1).get(), n: name()}}");
        assert_eq!(
            type_of(&types),
            "{m: List(Number), n: List(String)}",
            "{types}"
        );
        let source = format!("{block}\nprint(make(2).get());\nprint(name())");
        assert_eq!(printed(&source), ["[2]", "[\"n\"]"], "{source}");
    }
}

#[test]
fn a_value_that_calls_a_function_first_types_what_it_calls() {
    let before = "show = program(v) do frame(v) done\n";
    for order in permutations(&[
        "n = show(5)",
        "greet = program() do show(\"hello\") done",
        "frame = program(v) do [v] done",
    ]) {
        let source = format!("{before}{}\nprint(greet());\nprint(n)", order.join("\n"));
        assert_eq!(printed(&source), ["[\"hello\"]", "[5]"], "{source}");
    }
}
