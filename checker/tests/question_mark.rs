//! `e?` (ADR 0050, ADR 0051): what it accepts, each message about one, that the order of
//! statements and definitions doesn't change the verdict, and that what it accepts certifies.

use goat_checker::export::certify;
use goat_testkit::turtle::check;

/// Each error of `source`, with the text it underlines.
fn said(source: &str) -> Vec<(String, String)> {
    check(source)
        .err()
        .unwrap_or_default()
        .into_iter()
        .map(|e| (source[e.span.start..e.span.end].to_string(), e.message))
        .collect()
}

fn assert_says(source: &str, underlined: &str, message: &str) {
    assert_eq!(
        said(source),
        [(underlined.to_string(), message.to_string())],
        "{source}"
    );
}

fn accepted(source: &str) {
    if let Err(errors) = check(source) {
        panic!("{source}: {errors:?}");
    }
}

fn certified(source: &str) {
    let checked = check(source).unwrap_or_else(|errors| panic!("{source}: {errors:?}"));
    if let Err(failure) = certify(&checked) {
        panic!("{source} does not certify: {failure}");
    }
}

const PRICE: &str =
    "price = program(thing) do ok_or(dict().set(\"tea\", 3).get(thing), \"no price\") done;\n";

const UNTOLD: &str = "goat can't tell whether this is an option or a result. Use `match` here.";

const TOP: &str = "`?` hands a failure back to whoever called, and nobody called this. Use `match`, \
                   or `unwrap(…)` to stop the program.";

const LOOP: &str = "`?` doesn't work inside a loop yet. Use `match` here.";

#[test]
fn a_question_mark_on_a_result_or_an_option_is_accepted_and_certifies() {
    for body in [
        "total = program(a, b) do Ok(price(a)? + price(b)?) done;\nprint(total(\"tea\", \"tea\"))",
        "f = program(xs) do Some(item(xs, 0)? * 2) done;\nprint(f([1]))",
        "f = program(o) do Some(o? * 10) done;\nprint(f(f(Some(1))))",
        "f = program(x) do Some(x? * 10) done;\ng = program(a) do Some(f(a?)?) done;\nprint(g(Some(Some(1))))",
        "f = program(o, c) do y = if c then o? else 7 done; Some(y + 1) done;\nprint(f(None, true))",
        "f = program(o, c) do if c then Some(o? + 1) else None done done;\nprint(f(None, true))",
        "f = program(o, c) do y = match c do 0 then o? 1 then 5 else o? + o? done; Some(y) done;\n\
         print(f(Some(3), 2))",
        "f = program(c, o) do Some([c and o?, c or o?, not o?]) done;\nprint(f(true, None))",
        "f = program(o) do if o? then print(1) done; Some(2) done;\nprint(f(Some(true)))",
        "f = program(o) do [a, ...more] = o?; {x, y} = a; for m in more do print(m) done; Some(x + y) done;\n\
         print(f(Some([{x: 1, y: 2}])))",
        "a = {base: 1, add: program(self, o) do Some(self.base + o?) done};\nprint(a.add(None))",
        "job = spawn(program() do x = price(\"tea\")?; Ok(x + 1) done);\nprint(job.receive())",
        "outer = program(o) do inner = program(p) do Some(p? + 1) done; v = inner(None); print(v); \
         Some(o?) done;\nprint(outer(Some(2)))",
        "f = program(o) do a = helper(o)?; helper = program(x) do x done; base = 100; \
         b = add(a)?; add = program(z) do Some(z + base) done; Some(b) done;\nprint(f(Some(1)))",
        "f = program(o) do Some(o? / 2) done;\nprint(f(Some(5)))",
        "f = program(o, c) do y = if c then o? + 0.5 else 2 done; Some(y) done;\n\
         print(f(Some(1), false))",
        "f = program(o) do x = o?; for i in x do print(i) done; Some(0) done;\nprint(f(Some([1])))",
        "f = program(o) do g(o?) done; g = program(x) do Some(x) done;\nprint(f(Some(1)))",
        "count = program(n, o) do x = o?; if n == 0 then Some(x) else again(n - 1, o) done done;\n\
         again = program(n, o) do count(n, o) done;\nprint(count(1, Some(2)))",
        "f = program(o) do job = spawn(program() do 1 done); n = job.receive()?; \
         Ok(n + o?) done;\nprint(f(Ok(2)))",
    ] {
        certified(&format!("{PRICE}{body}"));
    }
}

#[test]
fn a_program_that_shadows_the_tags_still_takes_goats_apart() {
    certified(
        "tag Weapon = None | Sword\nf = program(xs) do Some(item(xs, 0)?) done\n\
         match f([Sword, None]) do Some(w) then print(w) else print(\"nothing\") done",
    );
}

#[test]
fn a_question_mark_at_the_top_level_is_refused() {
    assert_says("x = Some(1)?\nprint(x)", "Some(1)?", TOP);
}

#[test]
fn a_question_mark_in_a_loop_is_refused() {
    for body in [
        "for x in [1] do Some(x)? done",
        "repeat 2 times do o? done",
        "for i from 1 to 2 do o? done",
    ] {
        let source = format!("f = program(o) do {body}; Some(1) done\nprint(f(Some(1)))");
        let written = if body.contains("Some(x)") {
            "Some(x)?"
        } else {
            "o?"
        };
        assert_says(&source, written, LOOP);
    }
    accepted("f = program(o) do for x in o? do print(x) done; Some(1) done\nprint(f(None))");
    accepted(
        "f = program(xs) do for x in xs do g = program(o) do Some(o?) done; print(g(x)) done done\n\
         f([None])",
    );
}

#[test]
fn a_question_mark_in_update_or_draw_is_refused() {
    let program = |update: &str, draw: &str| {
        format!("init = program() do Some(1) done\nupdate = {update}\ndraw = {draw}")
    };
    let keeps = "program(model, event) do model done";
    let blank = "program(model) do [] done";
    let answers = |name: &str, what: &str| {
        format!("`?` can't be used in `{name}`, which has to answer {what}. Use `match`.")
    };
    assert_says(
        &program("program(model, event) do Some(model?) done", blank),
        "model?",
        &answers("update", "a model"),
    );
    assert_says(
        &program(keeps, "program(model) do x = model?; [] done"),
        "model?",
        &answers("draw", "a picture"),
    );
    let destructured = program("program(model, event) do Some(model?) done", blank);
    assert_says(
        &format!("[a] = [1];\n{destructured}"),
        "model?",
        &answers("update", "a model"),
    );
}

#[test]
fn mixing_an_option_and_a_result_says_how_to_cross_over() {
    assert_says(
        "f = program(xs) do Ok(item(xs, 0)?) done\nprint(f([1]))",
        "item(xs, 0)?",
        "This `program` answers a result, and `item(xs, 0)` is an option. Give it a reason \
         first: `ok_or(item(xs, 0), \"why\")?`.",
    );
    assert_says(
        &format!("{PRICE}f = program(x) do Some(price(x)?) done\nprint(f(\"tea\"))"),
        "price(x)?",
        "This `program` answers an option, and `price(x)` is a result. Drop the reason first: \
         `to_option(price(x))?`.",
    );
    accepted("f = program(xs) do Ok(ok_or(item(xs, 0), \"none\")?) done\nprint(f([1]))");
    accepted(&format!(
        "{PRICE}f = program(x) do Some(to_option(price(x))?) done\nprint(f(\"tea\"))"
    ));
}

#[test]
fn a_question_mark_nothing_can_settle_asks_for_a_match() {
    assert_says("f = program(o) do o? done\nprint(1)", "o?", UNTOLD);
    assert_says(
        "f = program(o) do x = o?.name; x done\nprint(1)",
        "o?",
        UNTOLD,
    );
}

#[test]
fn a_question_mark_on_something_else_is_refused() {
    assert_says(
        "f = program(n) do m = n + 1; Some(m?) done\nprint(1)",
        "m?",
        "`?` takes the value out of an option or a result, but `m` is a number. Take the `?` off.",
    );
    assert_says(
        "f = program() do Some(\"a\"?) done\nprint(1)",
        "\"a\"?",
        "`?` takes the value out of an option or a result, but `\"a\"` is a text. Take the `?` off.",
    );
}

#[test]
fn a_program_that_answers_something_plain_is_told_to_wrap_it() {
    assert_says(
        "f = program(xs) do item(xs, 0)? + 1 done\nprint(1)",
        "item(xs, 0)?",
        "`item(xs, 0)?` hands a failure back from this `program`, so the `program` has to answer \
         an option, but it answers a number. Answer `Some(…)` there.",
    );
    assert_says(
        &format!("{PRICE}f = program() do x = price(\"tea\")?; print(x) done\nf()"),
        "price(\"tea\")?",
        "`price(\"tea\")?` hands a failure back from this `program`, so the `program` has to \
         answer a result, but it answers nothing. Answer `Ok(…)` there.",
    );
}

#[test]
fn both_sides_have_to_hold_the_same_kind_of_err() {
    assert_says(
        "f = program(r) do u = unwrap(r); x = r?; if x then Err(1) else Ok(x) done done\nprint(1)",
        "r?",
        "`r?` hands back an `Err` that holds a text, but this `program`'s `Err` holds a number. \
         Both have to hold the same kind of thing.",
    );
}

#[test]
fn a_result_taken_out_by_a_question_mark_still_has_to_be_handled() {
    let errors =
        said("f = program(o) do x = unwrap_or(o, Ok(1)); o?; Some(x) done\nprint(f(None))");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].1.starts_with("`o?` can fail"), "{errors:?}");
}

#[test]
fn a_program_may_not_hold_so_many_question_marks_that_it_nests_too_deeply() {
    let program = |count: usize| {
        let steps = "x = o?; ".repeat(count);
        format!("f = program(o) do {steps}Some(x) done\nprint(f(Some(1)))")
    };
    certified(&program(60));
    let errors = said(&program(65));
    assert_eq!(errors[0].1, "expression nested too deeply", "{errors:?}");
}

/// Every order of `statements`, each between `before` and `after`.
fn orders(statements: &[&str]) -> Vec<String> {
    if statements.is_empty() {
        return vec![String::new()];
    }
    (0..statements.len())
        .flat_map(|first| {
            let mut others = statements.to_vec();
            let taken = others.remove(first);
            orders(&others)
                .into_iter()
                .map(move |rest| format!("{taken}\n{rest}"))
        })
        .collect()
}

fn same_in_every_order(before: &str, statements: &[&str], after: &str, accepts: bool) {
    for body in orders(statements) {
        let source = format!("{before}\n{body}{after}");
        match check(&source) {
            Ok(checked) => {
                assert!(accepts, "accepted: {source}");
                if let Err(failure) = certify(&checked) {
                    panic!("{source} does not certify: {failure}");
                }
            }
            Err(errors) => assert!(!accepts, "{source}: {errors:?}"),
        }
    }
}

/// A program inside `h` whose `?` takes `o`, which only `h`'s other statements say anything of.
fn learnt_outside(inner: &str, other: &str, accepts: bool) {
    let question = format!("q = program() do x = o?; {inner} done;");
    same_in_every_order(
        "h = program(o) do",
        &[&question, other],
        "0 done\nprint(0)",
        accepts,
    );
}

#[test]
fn the_order_of_statements_does_not_change_what_is_accepted() {
    for (inner, use_) in [
        ("Some({...x, z: 1})", "u = unwrap_or(o, {a: 1});"),
        ("Some(x.a)", "u = unwrap_or(o, {a: 1});"),
        (
            "Some(x.get())",
            "u = unwrap_or(o, {get: program(self) do 1 done});",
        ),
        ("Some(x + 1.5)", "u = unwrap_or(o, 1);"),
        ("Some(x + 1)", "u = unwrap_or(o, 1.5);"),
        ("Some(x / 2)", "u = unwrap_or(o, 1);"),
        ("Some(sqrt(x))", "u = unwrap_or(o, 1);"),
        (
            "match x do Some(y) then Some(y) None then None done",
            "u = unwrap_or(o, Some(1));",
        ),
        (
            "for y in x do print(y) done; Some(0)",
            "u = unwrap_or(o, [1]);",
        ),
        ("Some(x(1))", "u = unwrap_or(o, program(n) do n done);"),
        (
            "if x > 0 then Some(x) else Some(2.5) done",
            "u = unwrap_or(o, 1);",
        ),
        (
            "Ok(x)",
            "match o do Ok(v) then print(v + 1) Err(w) then print(w + 1) done;",
        ),
    ] {
        learnt_outside(inner, use_, true);
    }
    learnt_outside("Some(x + 1)", "u = unwrap_or(o, \"s\");", false);
    learnt_outside("x", "u = unwrap_or(o, 0);", false);
    same_in_every_order(
        "h = program(a, b) do",
        &[
            "x = a?;",
            "y = b?;",
            "z = unwrap_or(a, 1);",
            "w = unwrap(b);",
        ],
        "Some(1) done\nprint(0)",
        false,
    );
    same_in_every_order(
        "h = program(a) do",
        &["x = a?; y = x + 1;", "z = unwrap_or(a, 1.5);", "w = 2;"],
        "Some(y) done\nprint(0)",
        true,
    );
    same_in_every_order(
        "h = program(o, p) do",
        &["q = program() do x = o?; p done;", "w = p;"],
        "0 done\nprint(0)",
        false,
    );
}

#[test]
fn the_order_of_definitions_does_not_change_what_is_accepted() {
    same_in_every_order(
        "",
        &[
            "top = program(o) do Ok(mid(o)?) done;",
            "mid = program(o) do x = o?; low(x) done;",
            "low = program(x) do Ok(x) done;",
        ],
        "print(top(Ok(1)))",
        true,
    );
    same_in_every_order(
        "",
        &[
            "a = program(n, o) do x = o?; b(n, x) done;",
            "b = program(n, x) do a(n, x) done;",
        ],
        "print(0)",
        false,
    );
}
