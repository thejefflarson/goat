//! End-to-end tests of the `goat` binary: source to wasm to wasmtime.

use std::fs;
use std::process::{Command, Output};

fn goat(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_goat"))
        .args(args)
        .output()
        .expect("run goat")
}

fn run_source(name: &str, source: &str) -> Output {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join(name);
    fs::write(&path, source).unwrap();
    goat(&["run", path.to_str().unwrap()])
}

/// A finite loop that takes far longer than a few milliseconds.
const LONG_LOOP: &str =
    "count = program(n) do if n >= 300000000 then n else count(n + 1) done done\nprint(count(0))";

fn run_with_args(source: &str, args: &[&str]) -> Output {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("p.goat");
    fs::write(&path, source).unwrap();
    goat(&[&["run", path.to_str().unwrap()], args].concat())
}

#[test]
fn a_long_program_runs_to_the_end() {
    let out = run_with_args(LONG_LOOP, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "300000000");
}

#[test]
fn goat_run_refuses_a_flag_it_does_not_know() {
    let out = run_with_args("1", &["--timeout", "200"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("unknown flag --timeout"));
}

fn stdout_of(source: &str) -> String {
    let out = run_source("p.goat", source);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

#[test]
fn runs_the_examples() {
    let fib = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/fib.goat"),
    ]);
    assert_eq!(String::from_utf8(fib.stdout).unwrap(), "55\n");
    let higher = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/higher_order.goat"),
    ]);
    assert_eq!(String::from_utf8(higher.stdout).unwrap(), "42\n");
    let records = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/records.goat"),
    ]);
    assert_eq!(String::from_utf8(records.stdout).unwrap(), "7\n");
    let lists = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/lists.goat"),
    ]);
    assert_eq!(String::from_utf8(lists.stdout).unwrap(), "15\n");
}

#[test]
fn runs_the_widening_example() {
    let out = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/widening.goat"),
    ]);
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "5.5\n3\n[3, 2.5]\ntrue\n"
    );
}

#[test]
fn runs_the_whole_numbers_example() {
    let out = goat(&[
        "run",
        concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../examples/whole_numbers.goat"
        ),
    ]);
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "3\n2\n-4\n3\n3\n0.5\n3\n-3\n-2\n-2\n0.5\n4\n50\n"
    );
}

#[test]
fn run_prints_an_int_past_2_to_the_53_exactly() {
    assert_eq!(
        stdout_of("print(9007199254740993);\nprint(9007199254740992 + 1);\nprint(0.5)"),
        "9007199254740993\n9007199254740993\n0.5"
    );
}

#[test]
fn a_division_by_zero_is_blamed_on_the_slash_slash() {
    let out = run_source("p.goat", "print(5 // 0)");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("trap: 1:7: division by zero"), "{stderr}");
}

#[test]
fn runs_the_tags_example() {
    let out = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/tags.goat"),
    ]);
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "12\n9\n1\n");
}

#[test]
fn runs_the_groups_example() {
    let out = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/groups.goat"),
    ]);
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "25\n2\n");
}

#[test]
fn runs_the_function_groups_example() {
    let out = goat(&[
        "run",
        concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../examples/function_groups.goat"
        ),
    ]);
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "7\nseven\n1\ntwo\n");
}

#[test]
fn runs_the_literals_example() {
    let out = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/literals.goat"),
    ]);
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "2\n10\nno\n");
}

#[test]
fn a_missing_arm_in_a_grouped_match_is_a_spanned_error_on_stderr() {
    let out = run_source(
        "p.goat",
        "tag Light = Red | Green match Red do Red then 1 done",
    );
    assert!(!out.status.success());
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(stderr.contains("doesn't handle `Green`"), "{stderr}");
    assert!(stderr.contains("^^^"), "span caret missing: {stderr}");
}

#[test]
fn a_function_matching_a_group_without_every_tag_fails_at_the_match() {
    let out = run_source(
        "p.goat",
        "tag Light = Red | Green f = program(l) do match l do Red then 1 done done f(Red)",
    );
    assert!(!out.status.success());
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(stderr.contains("doesn't handle `Green`"), "{stderr}");
}

#[test]
fn an_else_after_every_tag_warns_but_still_runs() {
    let out = run_source(
        "p.goat",
        "tag Ping f = program(p) do match p do Ping then 1 else 2 done done print(f(Ping))",
    );
    assert!(out.status.success());
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.contains("`else` can't happen here; `Ping` is the only tag"),
        "{stderr}"
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "1\n");
}

#[test]
fn a_helpers_failed_requirement_is_a_second_location_on_stderr() {
    let (_, stderr) = failure_of(
        "step = program(p) do q = p.moved(); q.x done\n\
         ball = {x: 1, moved: program(self) do self.x done}\n\
         step(ball)",
    );
    assert!(stderr.contains("3:1: type mismatch"), "{stderr}");
    assert!(stderr.contains("1:37: note: "), "{stderr}");
    assert!(
        stderr.contains("  step = program(p) do q = p.moved(); q.x done"),
        "{stderr}"
    );
}

#[test]
fn a_function_used_two_ways_is_two_notes_and_a_suggestion_on_stderr() {
    let (_, stderr) =
        failure_of("(program(f) do {a: f(1), b: f(true)} done)(program(x) do x done)");
    assert!(
        stderr.contains("1:29: `f` gets a Number here and a Bool there"),
        "{stderr}"
    );
    assert!(stderr.contains("f = program(x) do x done"), "{stderr}");
    assert!(
        stderr.contains("1:20: note: `f` gets a Number here"),
        "{stderr}"
    );
    assert!(
        stderr.contains("1:29: note: `f` gets a Bool here"),
        "{stderr}"
    );
}

#[test]
fn an_undeclared_tag_is_a_spanned_error_on_stderr() {
    let out = run_source("p.goat", "match Empty do Dwon then 1 else 0 done");
    assert!(!out.status.success());
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(stderr.contains("unknown tag `Dwon`"), "{stderr}");
    assert!(stderr.contains("^^^^"), "span caret missing: {stderr}");
}

#[test]
fn runs_the_constraints_example() {
    let out = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/constraints.goat"),
    ]);
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "{x: 21, y: 42}\n[true, true, false]\ntrue\n"
    );
}

#[test]
fn print_writes_a_line_per_call_before_the_result() {
    let src = "a = print(1)  b = print(\"two\")  c = print({n: [3]})  4";
    assert_eq!(stdout_of(src), "1\ntwo\n{n: [3]}\n4");
}

#[test]
fn comparing_functions_exits_non_zero_and_says_why() {
    let out = run_source("bad.goat", "f = program(x) do x done  f == f");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("can't compare functions with `==`"),
        "{stderr}"
    );
}

#[test]
fn arithmetic_on_a_non_numeric_record_exits_non_zero_and_says_why() {
    let out = run_source("bad.goat", "{x: 1, y: true} + {x: 1, y: true}");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("needs numbers or records of numbers"),
        "{stderr}"
    );
}

#[test]
fn record_arithmetic_and_equality_run_end_to_end() {
    assert_eq!(
        stdout_of("{x: 1, y: 2} + {x: 3, y: 4} == {x: 4, y: 6}"),
        "true"
    );
    assert_eq!(stdout_of("\"a\" == \"b\""), "false");
    assert_eq!(stdout_of("[1, 2] == [1, 2]"), "true");
}

#[test]
fn runs_the_hello_example() {
    let hello = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/hello.goat"),
    ]);
    assert!(hello.status.success());
    assert_eq!(String::from_utf8(hello.stdout).unwrap(), "hello, world\n");
    assert_eq!(stdout_of("\"hi\""), "hi");
}

#[test]
fn the_target_flag_picks_the_number_widths() {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("p.goat");
    fs::write(&path, "print(2147483647 + 1)").unwrap();
    let file = path.to_str().unwrap();
    let run = |target: &[&str]| goat(&[&["run", file], target].concat());

    let desktop = run(&["--target", "desktop"]);
    assert_eq!(desktop.stdout, b"2147483648\n");
    assert_eq!(run(&[]).stdout, desktop.stdout);
    let embedded = run(&["--target", "embedded"]);
    assert!(!embedded.status.success());
    assert!(String::from_utf8_lossy(&embedded.stderr).contains("this number got too big"));
    let unknown = run(&["--target", "arm"]);
    assert!(String::from_utf8_lossy(&unknown.stderr).contains("desktop or embedded"));

    let out = dir.path().join("p.wasm");
    let build = goat(&[
        "build",
        "--wasm",
        file,
        "--target",
        "embedded",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert!(build.status.success());
    assert!(goat_cli::run(&fs::read(out).unwrap()).is_err());
}

#[test]
fn number_formatting_matches_the_old_runtime() {
    assert_eq!(stdout_of("1 + 2 * 3"), "7");
    assert_eq!(stdout_of("1000000"), "1000000");
    assert_eq!(stdout_of("10 / 4"), "2.5");
    assert_eq!(stdout_of("0.1 + 0.2"), "0.3");
    assert_eq!(stdout_of("1 < 2"), "true");
}

#[test]
fn function_is_a_synonym_for_program() {
    let with_program =
        "apply = program(f, x) do f(x) done\ndbl = program(n) do n * 2 done\napply(dbl, 21)";
    let with_function =
        "apply = function(f, x) do f(x) done\ndbl = function(n) do n * 2 done\napply(dbl, 21)";
    assert_eq!(stdout_of(with_program), "42");
    assert_eq!(stdout_of(with_function), "42");
}

#[test]
fn a_trap_exits_non_zero() {
    let out = run_source("trap.goat", "f = program(n) do f(n) + 1 done\n\nf(1)");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("trap"));
}

fn failure_of(source: &str) -> (String, String) {
    let out = run_source("t.goat", source);
    assert!(!out.status.success());
    (
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

#[test]
fn a_trap_names_its_message_and_the_users_call() {
    let (_, stderr) = failure_of("x = 1\nexpect(first([]), \"no scores\") + x");
    assert!(stderr.contains("trap: 2:1: no scores"), "{stderr}");
    assert!(stderr.contains("expect(first([])"), "{stderr}");
    assert!(!stderr.contains("in the prelude"), "{stderr}");
}

#[test]
fn a_nested_call_is_blamed_on_the_call_that_trapped() {
    let (_, stderr) = failure_of("x = 1\nexpect(and_then(rest([1]), first), \"none left\")");
    assert!(stderr.contains("trap: 2:1: none left"), "{stderr}");
    let (_, stderr) = failure_of("x = 1\nbyte_at(\"ab\", 3)");
    assert!(stderr.contains("trap: 2:1: "), "{stderr}");
}

#[test]
fn a_users_own_trap_is_blamed_where_it_is_written() {
    let (_, stderr) = failure_of("x = 1\ntrap(\"stop here\")");
    assert!(stderr.contains("trap: 2:1: stop here"), "{stderr}");
}

#[test]
fn a_list_that_does_not_fit_is_blamed_on_the_pattern_of_a_program_that_calls_across_it() {
    let (_, stderr) = failure_of(
        "a = program() do b() done\nxs = [3]\n[m, n] = xs\nb = program() do 2 done\nprint(a())",
    );
    assert!(
        stderr.contains("trap: 3:1: this list has 1 item but the pattern takes 2"),
        "{stderr}"
    );
}

#[test]
fn a_number_that_gets_too_big_is_blamed_on_the_operation() {
    let (_, stderr) = failure_of("x = 9223372036854775807\nprint(x + 1)");
    assert!(
        stderr.contains("trap: 2:7: this number got too big"),
        "{stderr}"
    );
    assert!(stderr.contains("x + 1"), "{stderr}");
    let (_, stderr) = failure_of("f = program(n) do n * n done\nx = 1\nf(4611686018427387904)");
    assert!(
        stderr.contains("trap: 1:19: this number got too big"),
        "{stderr}"
    );
}

#[test]
fn a_comparison_of_values_nested_too_deeply_is_blamed_on_the_comparison() {
    let src = "nest = program(n, acc) do if n < 1 then acc else nest(n - 1, [acc]) done done\n\
               a = nest(300000, [])\nb = nest(300000, [])\nprint(a == b)";
    let (_, stderr) = failure_of(src);
    assert!(
        stderr.contains("trap: 4:7: the program called itself too deeply"),
        "{stderr}"
    );
    assert!(stderr.contains("a == b"), "{stderr}");
}

#[test]
fn lines_printed_before_a_trap_survive() {
    let (stdout, stderr) =
        failure_of("a = print(1)\nb = print(\"two\")\nexpect(first([]), \"nothing there\") + 1");
    assert_eq!(stdout, "1\ntwo\n");
    assert!(stderr.contains("nothing there"), "{stderr}");
}

#[test]
fn type_errors_exit_non_zero() {
    let out = run_source("bad.goat", "1 + true");
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("error"));
}

#[test]
fn build_writes_a_wasm_module() {
    let dir = tempfile::tempdir().expect("temp dir");
    let src = dir.path().join("f.goat");
    let out = dir.path().join("f.wasm");
    fs::write(&src, "1 + 2").unwrap();
    let result = goat(&[
        "build",
        "--wasm",
        src.to_str().unwrap(),
        "-o",
        out.to_str().unwrap(),
    ]);
    assert!(result.status.success());
    assert_eq!(&fs::read(&out).unwrap()[..4], b"\0asm");
}

#[test]
fn runs_the_loops_example() {
    let out = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/loops.goat"),
    ]);
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        "hello\nhello\n1\n4\n9\n16\n25\nfalse\nfalse\ntrue\n2\n4\n6\n5\n10\n15\n"
    );
}

#[test]
fn sequencing_and_loops_run_from_the_command_line() {
    assert_eq!(stdout_of("print(1); print(2); 3"), "1\n2\n3");
    assert_eq!(
        stdout_of("for i from 1 to 3 do print(i) done; false or not false"),
        "1\n2\n3\ntrue"
    );
}

#[test]
fn run_writes_the_turtle_drawing_to_the_o_path() {
    let dir = tempfile::tempdir().expect("temp dir");
    let svg = dir.path().join("spiral.svg");
    let out = goat(&[
        "run",
        concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/spiral.goat"),
        "-o",
        svg.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let golden = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../conformance/tests/golden/spiral.svg"
    );
    assert_eq!(fs::read(&svg).unwrap(), fs::read(golden).unwrap());
}

#[test]
fn a_turtle_program_without_o_runs_and_writes_nothing() {
    let out = run_source("t.goat", "print(1); forward(10); print(2)");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "1\n2\n");
    assert!(String::from_utf8_lossy(&out.stderr).contains("-o"));
}

#[test]
fn o_on_a_program_that_never_draws_is_an_error_and_writes_nothing() {
    let dir = tempfile::tempdir().expect("temp dir");
    let src = dir.path().join("n.goat");
    let svg = dir.path().join("n.svg");
    fs::write(&src, "1 + 2").unwrap();
    let out = goat(&["run", src.to_str().unwrap(), "-o", svg.to_str().unwrap()]);
    assert!(!out.status.success());
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "3\n");
    assert!(!svg.exists());
}

const TYPO_TAG: &str = "match Rng(5) do Ring(r) then r else 0 done";
const TYPO_TAG_DECLS: &str = "tag Rng(_) | Ring(_) ";

#[test]
fn run_warns_on_stderr_and_still_succeeds() {
    let out = run_source(
        "p.goat",
        &format!("{TYPO_TAG_DECLS}p = print(1)\n{TYPO_TAG}"),
    );
    assert!(out.status.success());
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(stderr.contains("warning in "), "{stderr}");
    assert!(stderr.contains("tag `Rng` is constructed but never matched"));
    assert!(stderr.contains("^^^^^^"), "span caret missing: {stderr}");
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "1\n0\n");
}

#[test]
fn check_and_build_warn_on_stderr_and_succeed() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("p.goat");
    fs::write(&path, format!("{TYPO_TAG_DECLS}{TYPO_TAG}")).unwrap();
    let path = path.to_str().unwrap();
    for command in ["check", "build"] {
        let out = goat(&[command, path, "--wasm"]);
        assert!(out.status.success(), "{command}");
        let stderr = String::from_utf8(out.stderr).unwrap();
        assert!(stderr.contains("warning in "), "{command}: {stderr}");
        assert!(!String::from_utf8_lossy(&out.stdout).contains("warning"));
    }
}

const TURTLE_WINDOW: &str = "tag Rng
x = Rng
init = {n: 1}
update = program(m, event) do match event do Tick(dt) then m else m done done
draw = program(m) do [Circle({x: 0, y: 0, r: 5, color: \"red\"})] done
";

const CANVAS_WINDOW: &str = "tag Rng
x = Rng
init = {n: 1}
update = program(m, event) do match event do Frame(dt) then m else m done done
draw = program(m) do [Dot({x: 0, y: 0, r: 5, fill: \"red\"})] done
";

fn assert_warns_of_rng_alone(out: &Output, what: &str) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{what}: {stderr}");
    assert_eq!(stderr.matches("warning in ").count(), 1, "{what}: {stderr}");
    assert!(stderr.contains("tag `Rng`"), "{what}: {stderr}");
    assert!(!String::from_utf8_lossy(&out.stdout).contains("warning"));
}

#[test]
fn run_warns_on_stderr_for_a_window_program() {
    for source in [TURTLE_WINDOW, CANVAS_WINDOW] {
        assert_warns_of_rng_alone(&run_source("p.goat", source), source);
    }
}

#[test]
fn check_does_not_warn_about_the_shapes_a_window_draws() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("p.goat");
    fs::write(&path, TURTLE_WINDOW).unwrap();
    let path = path.to_str().unwrap();
    assert_warns_of_rng_alone(&goat(&["check", path]), "check");
}

#[test]
fn clean_program_prints_no_warnings() {
    let out = run_source("p.goat", "print(1)");
    assert!(out.status.success());
    assert!(!String::from_utf8(out.stderr).unwrap().contains("warning"));
}

#[test]
fn error_program_still_fails() {
    let out = run_source("p.goat", "1 + true");
    assert!(!out.status.success());
    assert!(
        String::from_utf8(out.stderr)
            .unwrap()
            .contains("error(s) in")
    );
}

fn fmt_file(source: &str, args: &[&str]) -> (Output, String) {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("p.goat");
    fs::write(&path, source).unwrap();
    let out = goat(&[&["fmt"], args, &[path.to_str().unwrap()]].concat());
    (out, fs::read_to_string(&path).unwrap())
}

#[test]
fn fmt_rewrites_a_file_in_the_house_style() {
    let (out, text) = fmt_file("f = program(x) do\nx+1\ndone\n", &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(text, "f = program(x) do\n  x + 1\ndone\n");
}

#[test]
fn fmt_check_fails_on_an_unformatted_file_and_leaves_it_alone() {
    let source = "x=1\n";
    let (out, text) = fmt_file(source, &["--check"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("is not formatted"));
    assert_eq!(text, source);
}

#[test]
fn fmt_check_passes_on_a_formatted_file() {
    let (out, text) = fmt_file("x = 1\n", &["--check"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(text, "x = 1\n");
}

#[test]
fn fmt_without_a_file_says_how_to_use_it() {
    let out = goat(&["fmt"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("usage: goat fmt"));
}

#[test]
fn wit_prints_the_foreign_declarations_of_a_world() {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("host.wit");
    fs::write(
        &path,
        "package a:b;\nworld host {\n  import beep: func(times: f64);\n  import blob: func(bytes: list<u8>);\n}\n",
    )
    .unwrap();
    let out = goat(&["wit", path.to_str().unwrap()]);
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("beep = foreign \"host\" \"beep\" (Number) -> Unit"),
        "{stdout}"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("skipped blob"), "{stderr}");
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn run_with_env(source: &str, key: &str, value: &str) -> Output {
    run_in_env(source, &[(key, Some(value))])
}

/// `goat run` on `source` with each variable set to its value, or unset for `None`.
fn run_in_env(source: &str, vars: &[(&str, Option<&str>)]) -> Output {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join("p.goat");
    fs::write(&path, source).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_goat"));
    command.args(["run", path.to_str().unwrap()]);
    for &(key, value) in vars {
        match value {
            Some(value) => command.env(key, value),
            None => command.env_remove(key),
        };
    }
    command.output().expect("run goat")
}

const TASKS_THAT_PRINT: &str = "a = spawn(program() do print(\"task a\") done);
b = spawn(program() do print(\"task b\") done);
print(\"root\");
ignored = a.receive();
also = b.receive();
print(\"root again\")";

#[test]
fn a_task_runs_on_a_thread_under_goat_run() {
    let out = run_source(
        "tasks.goat",
        "job = spawn(program() do 6 * 7 done);\nprint(job.receive())",
    );
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), "Ok(42)\n");
}

#[test]
fn goat_run_reports_a_receive_nobody_can_answer() {
    let out = run_source("stuck.goat", "talk = channel();\ntalk.receive()");
    assert!(!out.status.success());
    assert!(
        stderr(&out).contains("waiting for a message nobody can send"),
        "{}",
        stderr(&out)
    );
}

#[test]
fn goat_run_reports_the_trap_of_a_task_nobody_holds() {
    let out = run_source(
        "trap.goat",
        "spawn(program() do trap(\"boom\") done);\ntalk = channel();\ntalk.receive()",
    );
    assert!(!out.status.success());
    assert!(stderr(&out).contains("boom"), "{}", stderr(&out));
}

#[test]
fn goat_deterministic_prints_the_tasks_in_a_fixed_order() {
    for _ in 0..5 {
        // Pulley, which CI's Pulley lane selects, runs each task at spawn and has no scheduler.
        let out = run_in_env(
            TASKS_THAT_PRINT,
            &[("GOAT_DETERMINISTIC", Some("1")), ("GOAT_RUNTIME", None)],
        );
        assert!(out.status.success(), "{}", stderr(&out));
        assert_eq!(stdout(&out), "root\ntask a\ntask b\nroot again\n");
    }
}

#[test]
fn the_pulley_runtime_runs_each_task_at_spawn() {
    let out = run_with_env(
        "job = spawn(program() do print(\"working\");\n6 * 7 done);\nprint(\"spawned\");\nprint(job.receive())",
        "GOAT_RUNTIME",
        "pulley",
    );
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), "working\nspawned\nOk(42)\n");
}

#[test]
fn the_task_examples_print_the_same_on_pulley_with_locked_counts() {
    for name in ["creatures", "tasks_stress", "channels"] {
        let path = format!("{}/../examples/{name}.goat", env!("CARGO_MANIFEST_DIR"));
        let run = |runtime: &str| {
            let out = Command::new(env!("CARGO_BIN_EXE_goat"))
                .args(["run", &path])
                .env("GOAT_RUNTIME", runtime)
                .env("GOAT_DETERMINISTIC", "1")
                .output()
                .expect("run goat");
            assert!(out.status.success(), "{name}: {}", stderr(&out));
            stdout(&out)
        };
        assert_eq!(run("pulley"), run("cranelift"), "{name}");
    }
}

#[test]
fn interpret_runs_a_program_on_the_mir_interpreter() {
    let out = run_with_args("print(1 + 2);\nprint(\"done\")", &["--interpret"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "3\ndone\n");
}

// bench/run.py tells an old binary, which ignores the flag, from a new one by this difference.
#[test]
fn interpret_has_no_host_so_a_turtle_command_stops_it() {
    assert!(run_with_args("forward(10)", &[]).status.success());
    assert!(
        !run_with_args("forward(10)", &["--interpret"])
            .status
            .success()
    );
}

#[test]
fn every_benchmark_workload_type_checks() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../bench/workloads");
    let mut checked = 0;
    for entry in fs::read_dir(dir).expect("bench/workloads") {
        let path = entry.unwrap().path();
        let out = goat(&["check", path.to_str().unwrap()]);
        assert!(
            out.status.success(),
            "{}: {}",
            path.display(),
            String::from_utf8_lossy(&out.stderr)
        );
        checked += 1;
    }
    assert!(checked >= 3, "found {checked} workloads");
}

/// A window program whose frame is named `tick`, printing from all three parts.
fn window_program(tick: &str, update: &str, draw: &str) -> String {
    format!(
        "print(\"init\");
init = {{n: 0}};
update = program(m, e) do match e do {tick}(dt) then {update}; {{n: m.n + 1}} done done
draw = program(m) do {draw} done"
    )
}

fn frames(last: u32) -> String {
    let each: String = (0..last)
        .map(|n| format!("update\n{n}\ndraw\n{}\n", n + 1))
        .collect();
    format!("init\ndraw\n0\n{each}")
}

const PRINTS_N: &str = "print(\"update\"); print(m.n)";
const DRAWS_N: &str = "print(\"draw\"); print(m.n); []";

#[test]
fn goat_run_prints_what_a_window_program_prints_as_the_frames_pass() {
    for tick in ["Tick", "Frame"] {
        let out = run_source("w.goat", &window_program(tick, PRINTS_N, DRAWS_N));
        assert!(out.status.success(), "{tick}: {}", stderr(&out));
        assert_eq!(stdout(&out), frames(60), "{tick}");
        assert_eq!(stderr(&out), "goat: ran 60 frames\n", "{tick}");
    }
}

#[test]
fn goat_run_keeps_what_a_window_program_printed_before_it_stopped() {
    for tick in ["Tick", "Frame"] {
        let update = format!("{PRINTS_N}; print(10 // (2 - m.n))");
        let out = run_source("w.goat", &window_program(tick, &update, DRAWS_N));
        assert_eq!(out.status.code(), Some(1), "{tick}");
        assert_eq!(
            stdout(&out),
            "init\ndraw\n0\nupdate\n0\n5\ndraw\n1\nupdate\n1\n10\ndraw\n2\nupdate\n2\n",
            "{tick}"
        );
        assert!(
            stderr(&out).starts_with("goat: trap: 3:") && stderr(&out).contains("division by zero"),
            "{tick}: {}",
            stderr(&out)
        );
    }
}

#[test]
fn goat_run_reports_where_setup_and_draw_stopped() {
    let setup = "print(\"first\");
x = 1 // 0;
init = {n: x};
update = program(m, e) do match e do Tick(dt) then m done done
draw = program(m) do [] done";
    let out = run_source("w.goat", setup);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "first\n");
    assert!(
        stderr(&out).starts_with("goat: trap: 2:5: division by zero"),
        "{}",
        stderr(&out)
    );

    let draw = window_program("Tick", "0", "print(\"drawing\"); print(1 // m.n); []");
    let out = run_source("w.goat", &draw);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "init\ndrawing\n");
    assert!(
        stderr(&out).starts_with("goat: trap: 4:"),
        "{}",
        stderr(&out)
    );
}

#[test]
fn goat_run_draws_a_window_program_that_takes_no_frames_once() {
    let source = "init = {n: 0};
update = program(m, e) do match e do KeyDown(key) then m done done
draw = program(m) do print(\"drawn\"); [] done";
    let out = run_source("w.goat", source);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), "drawn\n");
    assert_eq!(stderr(&out), "goat: ran 0 frames\n");
}

#[test]
fn a_task_that_fails_in_a_window_program_answers_err() {
    let source =
        "init = {job: spawn(program() do trap(\"boom\") done), good: spawn(program() do 7 done)};
update = program(m, e) do match e do Tick(dt) then m done done
draw = program(m) do print(m.job.receive()); print(m.good.receive()); [] done";
    for runtime in ["cranelift", "pulley"] {
        let out = run_with_env(source, "GOAT_RUNTIME", runtime);
        assert!(out.status.success(), "{runtime}: {}", stderr(&out));
        assert_eq!(
            stdout(&out),
            "Err(\"boom\")\nOk(7)\n".repeat(61),
            "{runtime}"
        );
    }
}

#[test]
fn a_window_program_stops_for_a_failed_task_nobody_hears() {
    let source = "init = {job: spawn(program() do trap(\"boom\") done)};
update = program(m, e) do match e do Tick(dt) then m done done
draw = program(m) do print(\"drawn\"); [] done";
    let out = run_source("w.goat", source);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "drawn\n".repeat(61));
    assert!(
        stderr(&out).starts_with("goat: trap: 1:") && stderr(&out).contains("boom"),
        "{}",
        stderr(&out)
    );
}

#[test]
fn goat_run_saves_the_last_picture_of_a_window_program() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (path, svg) = (dir.path().join("w.goat"), dir.path().join("w.svg"));
    let source = "init = {x: 0};
update = program(m, e) do match e do Tick(dt) then {x: m.x + 1} done done
draw = program(m) do
  [Line({x1: 0, y1: 0, x2: m.x, y2: 2, color: \"red\"}),
   Polyline({points: [{x: 1, y: 2}, {x: m.x, y: 4}], color: \"blue\"})]
done";
    fs::write(&path, source).unwrap();
    let out = goat(&["run", path.to_str().unwrap(), "-o", svg.to_str().unwrap()]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(stdout(&out), "");
    assert!(
        stderr(&out).contains("goat: ran 60 frames\ngoat: wrote "),
        "{}",
        stderr(&out)
    );
    let svg = fs::read_to_string(svg).unwrap();
    assert!(
        svg.contains("<line x1=\"0\" y1=\"0\" x2=\"60\" y2=\"2\" stroke=\"red\"/>"),
        "{svg}"
    );
    assert!(
        svg.contains("<polyline fill=\"none\" stroke=\"blue\" points=\"1,2 60,4 \"/>"),
        "{svg}"
    );
}

#[test]
fn goat_run_interpret_refuses_a_window_program() {
    let dir = tempfile::tempdir().expect("temp dir");
    for tick in ["Tick", "Frame"] {
        let path = dir.path().join(format!("{tick}.goat"));
        fs::write(&path, window_program(tick, PRINTS_N, DRAWS_N)).unwrap();
        let out = goat(&["run", path.to_str().unwrap(), "--interpret"]);
        assert_eq!(out.status.code(), Some(1), "{tick}");
        assert_eq!(stdout(&out), "", "{tick}");
        assert_eq!(
            stderr(&out),
            "goat: --interpret runs a program once through: drop it to run an interactive program\n",
            "{tick}"
        );
    }
}
