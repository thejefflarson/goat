//! `foreign` functions run under wasmtime and the interpreter against one test
//! host (`conformance::TestHost`). Each program is checked for the same output, the
//! same host calls in the same order, and nothing left allocated on either side.

use conformance::Runtime;
use conformance::run_foreign;
use wasmtime::{Engine, Module};

const DECLS: &str = "\
note = foreign \"test\" \"note\" (Number) -> Unit
double = foreign \"test\" \"double\" (Number) -> Number
negate = foreign \"test\" \"negate\" (Bool) -> Bool
say = foreign \"test\" \"say\" (String) -> Unit
shout = foreign \"test\" \"shout\" (String) -> String
greeting = foreign \"test\" \"greeting\" () -> String
nothing = foreign \"test\" \"nothing\" () -> String
mix = foreign \"test\" \"mix\" (Number, Bool, String) -> Number
afterunit = foreign \"test\" \"afterunit\" (Unit, Number, String) -> Number
";

fn go(runtime: Runtime, body: &str) -> (String, Vec<String>) {
    run_foreign(runtime, &format!("{DECLS}{body}"))
}

fn a_number_round_trips(runtime: Runtime) {
    let (printed, log) = go(runtime, "print(double(21))");
    assert_eq!(printed, "42");
    assert_eq!(log, ["double(21)"]);
}

fn a_bool_round_trips(runtime: Runtime) {
    let (printed, log) = go(runtime, "print(negate(true)); print(negate(false))");
    assert_eq!(printed, "false\ntrue");
    assert_eq!(log, ["negate(true)", "negate(false)"]);
}

fn unit_calls_in_discard_positions_run_once_each_in_order(runtime: Runtime) {
    let (printed, log) = go(runtime, "note(1); note(2); r = note(3); note(4); print(0)");
    assert_eq!(printed, "0");
    assert_eq!(log, ["note(1)", "note(2)", "note(3)", "note(4)"]);

    let (_, log) = go(runtime, "x = note(5)\nnote(6); 0");
    assert_eq!(log, ["note(5)", "note(6)"]);
}

fn a_unit_call_whose_value_is_the_program_runs(runtime: Runtime) {
    let (printed, log) = go(runtime, "note(9)");
    assert_eq!(printed, "");
    assert_eq!(log, ["note(9)"]);
}

fn a_string_goes_to_the_host_and_a_string_comes_back(runtime: Runtime) {
    let (printed, log) = go(runtime, "print(shout(\"hi\"))");
    assert_eq!(printed, "HI!");
    assert_eq!(log, ["shout(\"hi\")"]);
}

fn a_returned_string_is_owned_borrowed_by_calls_and_then_freed(runtime: Runtime) {
    let (printed, log) = go(runtime, "s = greeting()\nsay(s); say(s); print(s)");
    assert_eq!(printed, "hello from the host");
    let said = "say(\"hello from the host\")";
    assert_eq!(log, ["greeting()", said, said]);
}

fn strings_returned_by_the_host_free_whether_or_not_they_are_used(runtime: Runtime) {
    go(runtime, "greeting(); 0");
    go(runtime, "s = greeting()\n0");
    go(runtime, "print(shout(shout(shout(\"a\"))))");
    go(runtime, "print(nothing())");
    go(
        runtime,
        "repeat 50 times do say(shout(greeting())) done;\n0",
    );
}

fn an_empty_string_crosses_the_boundary(runtime: Runtime) {
    let (printed, log) = go(runtime, "print(nothing()); say(nothing()); 0");
    assert_eq!(printed, "\n0");
    assert_eq!(log, ["nothing()", "nothing()", "say(\"\")"]);
}

fn mixed_parameters_arrive_in_order(runtime: Runtime) {
    let (printed, log) = go(
        runtime,
        "print(mix(double(1), negate(false), shout(\"a\")))",
    );
    assert_eq!(printed, "5");
    assert_eq!(
        log,
        [
            "double(1)",
            "negate(false)",
            "shout(\"a\")",
            "mix(2, true, \"A!\")"
        ]
    );
}

fn arguments_after_a_unit_parameter_arrive_in_their_own_slots(runtime: Runtime) {
    let (printed, log) = go(runtime, "print(afterunit(note(1), 40, \"ab\"))");
    assert_eq!(printed, "42");
    assert_eq!(log, ["note(1)", "afterunit(unit, 40, \"ab\")"]);
}

fn a_foreign_function_is_a_value(runtime: Runtime) {
    let (printed, log) = go(runtime, "g = double\nprint(g(4))");
    assert_eq!(printed, "8");
    assert_eq!(log, ["double(4)"]);

    let (printed, _) = go(
        runtime,
        "apply = program(f, x) do f(x) done\nprint(apply(double, 5))",
    );
    assert_eq!(printed, "10");

    let (printed, _) = go(
        runtime,
        "apply = program(f, x) do f(x) done\nprint(apply(shout, \"a\"))",
    );
    assert_eq!(printed, "A!");

    let (_, log) = go(runtime, "h = note\nh(1); h(2); 0");
    assert_eq!(log, ["note(1)", "note(2)"]);

    let (_, log) = go(
        runtime,
        "fs = {a: say, b: note};\n(fs.a)(\"x\"); (fs.b)(2); 0",
    );
    assert_eq!(log, ["say(\"x\")", "note(2)"]);
}

fn calls_inside_functions_closures_and_loops_run_every_time(runtime: Runtime) {
    let src = "speak = program(s) do say(s) done\n\
               speak(\"a\"); speak(shout(\"b\"))\n";
    let (_, log) = go(runtime, &format!("{src}; 0"));
    assert_eq!(log, ["say(\"a\")", "shout(\"b\")", "say(\"B!\")"]);

    let (_, log) = go(
        runtime,
        "repeat 3 times do note(7) done;\nfor i from 1 to 2 do note(i) done;\n0",
    );
    assert_eq!(log.len(), 5);

    let (_, log) = go(
        runtime,
        "n = 3\nlater = program(k) do note(n + k) done\nlater(1); later(2); 0",
    );
    assert_eq!(log, ["note(4)", "note(5)"]);
}

#[test]
fn only_the_foreign_functions_a_program_uses_are_imported() {
    let engine = Engine::default();
    let imports = |src: &str| -> Vec<String> {
        let wasm = goat::compile(
            src,
            goat::Target::Wasm(goat::Profile::Desktop),
            &goat::HostInterface::of(goat::HostKind::Turtle),
        )
        .map(|c| c.code)
        .expect("compiles");
        let module = Module::new(&engine, wasm).expect("valid");
        module
            .imports()
            .filter(|i| i.module() == "test")
            .map(|i| i.name().to_string())
            .collect()
    };
    assert!(imports(&format!("{DECLS}print(1)")).is_empty());
    assert_eq!(imports(&format!("{DECLS}print(double(1))")), ["double"]);
    let twice = format!("{DECLS}print(double(double(1)))");
    assert_eq!(imports(&twice), ["double"]);
    let two = format!("{DECLS}note(1); print(double(1))");
    assert_eq!(imports(&two), ["note", "double"]);
}

#[test]
fn programs_without_foreign_functions_import_nothing_of_the_hosts() {
    let wasm = goat::compile(
        "print(1)",
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let module = Module::new(&Engine::default(), wasm).expect("valid");
    assert!(module.imports().all(|i| i.module() == "goat"));
}

fn a_program_run_without_its_host_function_fails_to_link(runtime: Runtime) {
    let wasm = goat::compile(
        &format!("{DECLS}print(double(1))"),
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let error = conformance::execute(runtime, &wasm).err().expect("no host");
    assert!(
        error.contains("provides no function test.double"),
        "{error}"
    );
}

const TOKENS: &str = "\
token = foreign type \"test\" \"token\"
open = foreign \"test\" \"open\" () -> token
number = foreign \"test\" \"number\" (token) -> Number
";

fn tokens(runtime: Runtime, body: &str) -> (String, Vec<String>) {
    run_foreign(runtime, &format!("{TOKENS}{body}"))
}

fn drops(log: &[String]) -> Vec<&String> {
    log.iter().filter(|l| l.starts_with("token-drop")).collect()
}

fn a_handle_goes_to_the_host_and_is_released_once_when_goat_lets_go(runtime: Runtime) {
    let (printed, log) = tokens(runtime, "t = open()\nprint(number(t))");
    assert_eq!(printed, "1");
    assert_eq!(log, ["open()", "number(handle 1)", "token-drop(handle 1)"]);
}

fn a_handle_nothing_uses_is_still_released(runtime: Runtime) {
    let (_, log) = tokens(runtime, "open(); 0");
    assert_eq!(log, ["open()", "token-drop(handle 1)"]);
    let (_, log) = tokens(runtime, "t = open()\n0");
    assert_eq!(log, ["open()", "token-drop(handle 1)"]);
}

fn every_handle_made_in_a_loop_is_released_once(runtime: Runtime) {
    let (_, log) = tokens(runtime, "repeat 5 times do open() done;\n0");
    assert_eq!(log.iter().filter(|l| *l == "open()").count(), 5);
    assert_eq!(drops(&log).len(), 5);
}

fn handles_of_one_type_compare_for_identity(runtime: Runtime) {
    let (printed, log) = tokens(
        runtime,
        "a = open()\nb = open()\nprint(a == a); print(a == b); print(a != b); print(a != a)",
    );
    assert_eq!(printed, "true\nfalse\ntrue\nfalse");
    assert_eq!(drops(&log).len(), 2);
}

fn a_shared_handle_is_released_after_its_last_reference(runtime: Runtime) {
    let (printed, log) = tokens(
        runtime,
        "a = open()\nr = {x: a, y: a}\nprint(r.x == r.y); print(number(a))",
    );
    assert_eq!(printed, "true\n1");
    assert_eq!(drops(&log), ["token-drop(handle 1)"]);
}

fn records_holding_handles_compare_by_them(runtime: Runtime) {
    let (printed, log) = tokens(
        runtime,
        "a = open()\nb = open()\nprint({h: a, n: 1} == {h: a, n: 1}); print({h: a, n: 1} == {h: b, n: 1})",
    );
    assert_eq!(printed, "true\nfalse");
    assert_eq!(drops(&log).len(), 2);
}

fn print_shows_the_type_name_never_the_number(runtime: Runtime) {
    let (printed, log) = tokens(runtime, "print(open())");
    assert_eq!(printed, "<token>");
    assert_eq!(drops(&log).len(), 1);
    let (printed, _) = tokens(runtime, "print({h: open(), n: 1})");
    assert_eq!(printed, "{h: <token>, n: 1}");
}

#[test]
fn a_program_that_names_a_foreign_type_imports_its_drop() {
    let source = format!("{TOKENS}print(number(open()))");
    let wasm = goat::compile(
        &source,
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("compiles");
    let module = Module::new(&Engine::default(), wasm).expect("valid");
    let imports: Vec<String> = module
        .imports()
        .filter(|i| i.module() == "test")
        .map(|i| i.name().to_string())
        .collect();
    assert!(imports.contains(&"token-drop".to_string()), "{imports:?}");
}

#[test]
fn the_foreign_types_example_imports_its_functions_and_the_drop() {
    let wasm = goat::compile(
        include_str!("../../examples/foreign_types.goat"),
        goat::Target::Wasm(goat::Profile::Desktop),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("the example compiles");
    let module = Module::new(&Engine::default(), wasm).expect("valid");
    let mut imports: Vec<String> = module
        .imports()
        .filter(|i| i.module() == "canvas")
        .map(|i| i.name().to_string())
        .collect();
    imports.sort();
    assert_eq!(imports, ["draw_image", "image-drop", "load_image"]);
}

conformance::suite!(Wasmtime Wamr Native; a_number_round_trips a_bool_round_trips unit_calls_in_discard_positions_run_once_each_in_order a_unit_call_whose_value_is_the_program_runs a_string_goes_to_the_host_and_a_string_comes_back a_returned_string_is_owned_borrowed_by_calls_and_then_freed strings_returned_by_the_host_free_whether_or_not_they_are_used an_empty_string_crosses_the_boundary mixed_parameters_arrive_in_order arguments_after_a_unit_parameter_arrive_in_their_own_slots a_foreign_function_is_a_value calls_inside_functions_closures_and_loops_run_every_time a_program_run_without_its_host_function_fails_to_link a_handle_goes_to_the_host_and_is_released_once_when_goat_lets_go a_handle_nothing_uses_is_still_released every_handle_made_in_a_loop_is_released_once handles_of_one_type_compare_for_identity a_shared_handle_is_released_after_its_last_reference records_holding_handles_compare_by_them print_shows_the_type_name_never_the_number);
