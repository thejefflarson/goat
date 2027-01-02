//! What the checker says about goat's `Result` (ADR 0050): a result may not be dropped, and
//! each message about one, with what it underlines.

use goat_checker::GoatError;
use goat_testkit::turtle::check;

/// A function that answers a result, at the top of every program here.
const PRICE: &str =
    "price = program(thing) do ok_or(dict().set(\"tea\", 3).get(thing), \"no price\") done\n";

fn errors(body: &str) -> Vec<GoatError> {
    check(&format!("{PRICE}{body}")).err().unwrap_or_default()
}

/// Each error of `body`, with the text it underlines.
fn said(body: &str) -> Vec<(String, String)> {
    let source = format!("{PRICE}{body}");
    errors(body)
        .into_iter()
        .map(|e| (source[e.span.start..e.span.end].to_string(), e.message))
        .collect()
}

fn assert_says(body: &str, underlined: &str, message: &str) {
    assert_eq!(
        said(body),
        [(underlined.to_string(), message.to_string())],
        "{body}"
    );
}

fn accepted(body: &str) {
    if let Err(errors) = check(&format!("{PRICE}{body}")) {
        panic!("{body}: {errors:?}");
    }
}

fn dropped(call: &str) -> String {
    format!(
        "`{call}` can fail, and nothing checks whether it did. `match` it, or write \
         `unwrap({call})` to stop the program if it failed. To ignore it on purpose, give it a \
         name: `ignored = {call}`."
    )
}

fn held(call: &str) -> String {
    format!(
        "`{call}` may hold a failure, and nothing checks it. `match` it, or give it a name to \
         ignore it: `ignored = {call}`."
    )
}

const UNQUOTED: &str = "This can fail, and nothing checks whether it did. `match` it, or put \
                        `unwrap(…)` around it to stop the program if it failed. To ignore it on \
                        purpose, give it a name: `ignored = …`.";

#[test]
fn a_dropped_result_is_refused_wherever_it_is_dropped() {
    for body in [
        "price(\"pie\"); print(1)",
        "price(\"pie\");",
        "price(\"pie\")",
        "x = 1\nprice(\"pie\")",
        "repeat 2 times do price(\"pie\") done",
        "repeat 2 times do price(\"pie\"); done",
        "repeat 2 times do x = 1; price(\"pie\") done",
        "for i from 0 to 2 do price(\"pie\") done",
        "for x in [1] do price(\"pie\") done",
        "f = program() do price(\"pie\"); 1 done\nf()",
    ] {
        assert_says(body, "price(\"pie\")", &dropped("price(\"pie\")"));
    }
}

#[test]
fn an_if_with_no_else_says_to_name_the_result_and_end_the_line() {
    assert_says(
        "if true then price(\"pie\") done; 1",
        "price(\"pie\")",
        "`price(\"pie\")` can fail, and nothing checks whether it did. `match` it, or write \
         `unwrap(price(\"pie\"));` to stop the program if it failed. To ignore it on purpose, \
         give it a name: `ignored = price(\"pie\"); nothing()`.",
    );
    accepted("if true then unwrap(price(\"pie\")); done; 1");
    accepted("if true then ignored = price(\"pie\"); nothing() done; 1");
}

#[test]
fn a_dropped_result_is_refused_inside_update_and_draw() {
    let body = "init = {n: 0}\n\
                update = program(n, event) do match event do Tick(dt) then price(\"a\"); n else n done done\n\
                draw = program(n) do price(\"b\"); blank() done\n\
                price(\"c\")";
    let source = format!("blank = program() do [] done\n{body}");
    let underlined: Vec<String> = said(&source).into_iter().map(|(text, _)| text).collect();
    assert_eq!(underlined, ["price(\"a\")", "price(\"b\")", "price(\"c\")"]);
}

#[test]
fn a_loop_item_that_is_a_result_is_refused_too() {
    for (body, call) in [
        ("for x in [price(\"a\")] do x done", "x"),
        (
            "for row in [[price(\"a\")]] do for x in row do x done done",
            "x",
        ),
        (
            "d = {give: program(self) do price(\"a\") done}\nfor o in [d] do o.give() done",
            "o.give()",
        ),
    ] {
        assert_says(body, call, &dropped(call));
    }
    let tries = "talk = channel(); talk.send(price(\"a\"));\n\
                 for c in [talk] do c.try_receive() done";
    assert_says(tries, "c.try_receive()", &held("c.try_receive()"));
}

#[test]
fn an_option_holding_a_result_is_refused_and_a_plain_one_is_not() {
    assert_says(
        "job = spawn(program() do price(\"a\") done); job.try_receive(); 1",
        "job.try_receive()",
        &held("job.try_receive()"),
    );
    assert_says(
        "xs = [price(\"a\")]\nfirst(xs); 1",
        "first(xs)",
        &held("first(xs)"),
    );
    assert_says(
        "xs = [first([price(\"a\")])]\nfirst(xs); 1",
        "first(xs)",
        &held("first(xs)"),
    );
    accepted("item([1], 0); print(1)");
    accepted("talk = channel(); talk.send(1); talk.try_receive();");
    accepted("first([1])");
}

#[test]
fn a_named_result_is_accepted_everywhere() {
    for body in [
        "ignored = price(\"pie\")",
        "ignored = price(\"pie\");",
        "ignored = price(\"pie\"); 1",
        "repeat 2 times do ignored = price(\"pie\") done",
        "for x in [1] do ignored = price(\"pie\") done",
        "if true then a = price(\"a\") else b = price(\"b\") done; 1",
        "if true then a = price(\"a\") else if true then b = price(\"b\") else c = price(\"c\") done done",
        "match 1 do 1 then a = price(\"a\") else b = price(\"b\") done; 1",
        "f = program() do ignored = price(\"a\"); 1 done\nf()",
        "init = {n: 0}\nupdate = program(n, event) do match event do Tick(dt) then ignored = price(\"a\"); n else n done done\n\
         draw = program(n) do [] done\nignored = price(\"c\")",
    ] {
        accepted(body);
    }
}

#[test]
fn a_branch_that_leaves_its_result_unnamed_is_refused_once() {
    for body in [
        "if true then a = price(\"a\") else price(\"b\") done; 1",
        "if true then price(\"a\") else price(\"b\") done; 1",
        "match 1 do 1 then price(\"a\") else price(\"b\") done",
        "match price(\"a\") do Ok(x) then price(\"b\") Err(why) then Err(why) done",
    ] {
        let messages: Vec<String> = errors(body).into_iter().map(|e| e.message).collect();
        assert_eq!(messages, [UNQUOTED], "{body}");
    }
}

#[test]
fn each_drop_is_reported_once_and_the_order_of_statements_changes_nothing() {
    let twice = said("price(\"a\"); price(\"b\"); 1");
    let underlined: Vec<&str> = twice.iter().map(|(text, _)| text.as_str()).collect();
    assert_eq!(underlined, ["price(\"a\")", "price(\"b\")"]);
    // A final record makes the checker check a second time for `print`.
    assert_eq!(said("price(\"a\"); {n: 1}").len(), 1);

    let drop = "for i in [1] do talk.try_receive() done;\n";
    let send = "talk.send(price(\"a\"));\n";
    for (first, second) in [(drop, send), (send, drop)] {
        let body = format!("talk = channel();\n{first}{second}1");
        assert_eq!(
            said(&body),
            [("talk.try_receive()".to_string(), held("talk.try_receive()"))],
            "{body}"
        );
    }
}

#[test]
fn the_accepted_gaps() {
    // Inside a general function the value's type is still unknown.
    accepted("lose = program(x) do x; 1 done\nlose(price(\"a\"))");
    accepted("lose = program(xs) do for x in xs do x done done\nlose([price(\"a\")])");
    // `each` names what its function answers.
    accepted("each([\"a\"], price)");
}

#[test]
fn a_programs_own_result_is_not_goats() {
    for source in [
        "tag Result = Ok(_) | Err(_)\nOk(1);\nErr(\"x\");\nOk(2)",
        "tag Mine = Ok(_) | Nope\nOk(1); 3",
        "tag Mine = Err | Nope\nErr; 3",
        "tag Result = Good | Bad\nGood; 3",
        "unwrap = program(x) do x done\nok_or = 2\nto_option = unwrap(ok_or)",
        "tag Mine = Ok(_) | Nope\nx = ok_or(first([1]), \"x\")\nprint(x);",
    ] {
        check(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
    }
    // goat's own `ok_or` still answers goat's result.
    let source = "tag Mine = Ok(_) | Nope\nok_or(first([1]), \"x\"); 3";
    assert!(check(source).is_err(), "{source}");
}

#[test]
fn a_result_used_as_a_plain_value() {
    let call = "price(\"tea\")";
    let message = |not: &str| {
        format!(
            "`{call}` answers `Ok(…)` or `Err(why)`, not {not}. Write `unwrap({call})` to stop \
             the program if it failed, or `match` it."
        )
    };
    for (body, not) in [
        ("price(\"tea\") + 1", "a number"),
        ("1 < price(\"tea\")", "a number"),
        ("price(\"tea\").name", "a record"),
        ("item(price(\"tea\"), 0)", "a list"),
        ("if price(\"tea\") then 1 else 2 done", "a Bool"),
        ("not price(\"tea\")", "a Bool"),
        ("for i from 0 to price(\"tea\") do i done", "a number"),
        ("match price(\"tea\") do [] then 1 else 2 done", "a list"),
    ] {
        assert_says(body, call, &message(not));
    }
    assert_says(
        "x = price(\"tea\")\nx + 1",
        "x",
        "`x` is `Ok(…)` or `Err(why)`, not a number. Write `unwrap(x)` to stop the program if it \
         failed, or `match` it.",
    );
    assert_says(
        "price(\"tea\") == 3",
        call,
        "`price(\"tea\")` answers `Ok(…)` or `Err(why)`. To compare it with 3, write \
         `price(\"tea\") == Ok(3)`.",
    );
    assert_says(
        "if true then price(\"tea\") else 3 done",
        "3",
        "The other branch answers `Ok(…)` or `Err(why)`. Write `Ok(3)` here, or `Err(why)` for \
         a failure.",
    );
}

#[test]
fn an_err_that_is_not_text_is_not_offered_unwrap() {
    let r = "r = if true then Ok(1) else Err(2) done\n";
    assert_says(
        &format!("{r}r; 1"),
        "r",
        "`r` can fail, and nothing checks whether it did. `match` it. To ignore it on purpose, \
         give it a name: `ignored = r`.",
    );
    assert_says(
        &format!("{r}r + 1"),
        "r",
        "`r` is `Ok(…)` or `Err(why)`, not a number. `match` it.",
    );
    for (carried, words) in [
        ("2", "a number"),
        ("true", "a Bool"),
        ("[2]", "a list"),
        ("{n: 2}", "a record"),
        ("None", "something else"),
    ] {
        let value = format!("if true then Ok(1) else Err({carried}) done");
        assert_says(
            &format!("r = {value}\nunwrap(r)"),
            "r",
            &format!(
                "`unwrap` stops with the reason in words, but this `Err` carries {words}. Use \
                 `match` instead."
            ),
        );
    }
}

#[test]
fn a_short_unknown_name_is_not_taken_for_ok() {
    for name in ["k", "mk", "on"] {
        assert_eq!(said(name)[0].1, format!("unknown name `{name}`"));
    }
    assert_eq!(
        said("ok")[0].1,
        "unknown name `ok`, did you mean the tag `Ok`?"
    );
}

#[test]
fn each_helper_says_which_type_it_is_for() {
    assert_says(
        "unwrap(item([1], 0))",
        "item([1], 0)",
        "`unwrap` is for results. `item([1], 0)` answers `Some(…)` or `None`, and `None` has no \
         reason to stop with, so say one yourself: `expect(item([1], 0), \"why it's there\")`.",
    );
    let expected = "`expect` is for options. `price(\"tea\")` answers `Ok(…)` or `Err(why)`, \
                    which has its own reason, so write `unwrap(price(\"tea\"))`.";
    assert_says(
        "expect(price(\"tea\"), \"why\")",
        "price(\"tea\")",
        expected,
    );
    assert_says("expect(price(\"tea\"))", "price(\"tea\")", expected);
    assert_says(
        "unwrap_or(price(\"pie\"), 0)",
        "price(\"pie\")",
        "`unwrap_or` is for options, and `price(\"pie\")` answers a result. Write \
         `unwrap_or(to_option(price(\"pie\")), 0)`.",
    );
    assert_says(
        "and_then(price(\"pie\"), program(x) do Some(x) done)",
        "price(\"pie\")",
        "`and_then` is for options, and `price(\"pie\")` answers a result. Write \
         `and_then(to_option(price(\"pie\")), program(x) do Some(x) done)`.",
    );
    assert_says(
        "ok_or(price(\"pie\"), \"x\")",
        "price(\"pie\")",
        "`ok_or` turns an option into a result, and `price(\"pie\")` answers a result already. \
         Use it as it is.",
    );
    assert_says(
        "to_option(first([1]))",
        "first([1])",
        "`to_option` is for results. `first([1])` answers `Some(…)` or `None` already, so use \
         it as it is.",
    );
    for body in ["unwrap(5)", "to_option(5)"] {
        assert_says(
            body,
            "5",
            "`5` is already a plain value, so there is nothing to take out. Use it as it is.",
        );
    }
}

#[test]
fn a_match_on_a_result_names_the_arm_to_add() {
    for (arm, missing, add) in [
        ("Ok(x) then x", "Err", "Err(why)"),
        ("Err(why) then why", "Ok", "Ok(x)"),
    ] {
        assert_says(
            &format!("match price(\"tea\") do {arm} done"),
            "price(\"tea\")",
            &format!(
                "`match` doesn't handle `{missing}`; add an arm for it, like `{add} then …`, or \
                 an `else`"
            ),
        );
    }
}
