//! `[a, b] = xs` and `program([a, b])` take apart any list. A length the
//! pattern doesn't fit stops the program at the pattern, with the same
//! message from the interpreter and from wasm.

use conformance::Runtime;
use goat_mir::interp::{self, InterpError};

use conformance::run;

fn interp_error(src: &str) -> InterpError {
    let checked = goat_testkit::turtle::check(src).expect("type-checks");
    let program = goat_mir::mono(&checked).expect("monomorphizes");
    assert_eq!(goat_mir::verify(&program), Ok(()), "{src}");
    interp::run(&program).expect_err("the program should trap")
}

fn wasm_error(runtime: Runtime, src: &str) -> String {
    conformance::trap_text(runtime, src)
}

fn assert_traps(runtime: Runtime, src: &str, message: &str) {
    assert_eq!(
        interp_error(src),
        InterpError::Trap(message.into()),
        "{src}"
    );
    assert_eq!(
        wasm_error(runtime, src),
        format!("trap: {message}"),
        "{src}"
    );
}

fn a_list_of_the_right_length_is_taken_apart(runtime: Runtime) {
    assert_eq!(run(runtime, "xs = [3, 4]\n[a, b] = xs\nprint(a * b)"), "12");
    assert_eq!(
        run(
            runtime,
            "xs = [1, 2, 3, 4]\n[first, ...rest] = xs\nprint(first);\nprint(rest)"
        ),
        "1\n[2, 3, 4]"
    );
    assert_eq!(run(runtime, "xs = [1]\n[a, ...r] = xs\nprint(r)"), "[]");
    assert_eq!(
        run(runtime, "xs = reverse([1, 2])\n[a, b] = xs\nprint(a)"),
        "2"
    );
}

fn a_list_parameter_pattern_is_taken_apart(runtime: Runtime) {
    assert_eq!(
        run(
            runtime,
            "f = program([x, y]) do x - y done\nprint(f([9, 4]))"
        ),
        "5"
    );
    assert_eq!(
        run(
            runtime,
            "f = program([x], [y, ...r]) do x + y done\nprint(f([1], [2, 3]))"
        ),
        "3"
    );
}

fn a_list_that_is_too_long_stops_the_program(runtime: Runtime) {
    assert_traps(
        runtime,
        "xs = [1, 2, 3]\n[a, b] = xs\nprint(a)",
        "this list has more than 2 items but the pattern takes 2",
    );
}

fn a_list_that_is_too_short_stops_the_program(runtime: Runtime) {
    assert_traps(
        runtime,
        "xs = [1]\n[a, b] = xs\nprint(a)",
        "this list has 1 item but the pattern takes 2",
    );
    assert_traps(
        runtime,
        "xs = [1, 2]\n[a, b, c, ...r] = xs\nprint(a)",
        "this list has 2 items but the pattern takes at least 3",
    );
}

fn an_empty_list_stops_the_program(runtime: Runtime) {
    assert_traps(
        runtime,
        "xs = keep([1], program(n) do n > 5 done)\n[a, b] = xs\nprint(a)",
        "this list is empty but the pattern takes 2",
    );
    assert_traps(
        runtime,
        "xs = keep([1], program(n) do n > 5 done)\n[a, ...r] = xs\nprint(a)",
        "this list is empty but the pattern takes at least 1",
    );
}

fn a_list_parameter_pattern_stops_the_program_on_a_wrong_length(runtime: Runtime) {
    assert_traps(
        runtime,
        "f = program([x, y]) do x done\nprint(f([1, 2, 3]))",
        "this list has more than 2 items but the pattern takes 2",
    );
    assert_traps(
        runtime,
        "f = program([x, y]) do x done\nprint(f([1]))",
        "this list has 1 item but the pattern takes 2",
    );
}

fn a_function_is_called_across_a_destructuring(runtime: Runtime) {
    for source in [
        "a = program() do b() done\nxs = [3]\n[m] = xs\nb = program() do 2 done\nprint(a())",
        "o = program() do\n  a = program() do b() done\n  xs = [3]\n  [m] = xs\n  \
         b = program() do 2 done\n  a()\ndone\nprint(o())",
        "a = program() do b() done\nxs = [3, 4]\n[m, ...r] = xs\nb = program() do 2 done\nprint(a())",
        "a = program() do f = b\n f() done\nxs = [2]\n[m] = xs\nb = program() do m done\nprint(a())",
    ] {
        assert_eq!(run(runtime, source), "2", "{source}");
    }
    assert_eq!(
        run(
            runtime,
            "a = program() do b() done\nxs = [3]\n[m] = xs\nprint(m);\n\
             b = program() do 2 done\nprint(a())"
        ),
        "3\n2"
    );
    for (answer, printed) in [("\"two\"", "two"), ("[2, 3]", "[2, 3]")] {
        let source = format!(
            "a = program() do b() done\nxs = [\"x\", \"y\"]\n[m, ...r] = xs\n\
             b = program() do c() done\nys = [r, r]\n[p, q] = ys\n\
             c = program() do {answer} done\nprint(a())"
        );
        assert_eq!(run(runtime, &source), printed, "{source}");
    }
    assert_eq!(
        run(
            runtime,
            "a = program() do b() done\nxs = [[1], [2]]\n[m, n] = xs\n\
             b = program() do [m, n] done\nprint(a())"
        ),
        "[[1], [2]]"
    );
}

fn a_list_that_does_not_fit_stops_a_program_that_calls_across_it(runtime: Runtime) {
    let across = |list: &str, pattern: &str| {
        format!(
            "a = program() do b() done\nxs = {list}\n{pattern} = xs\n\
             b = program() do 2 done\nprint(a())"
        )
    };
    assert_traps(
        runtime,
        &across("[\"x\", \"y\"]", "[m]"),
        "this list has more than 1 items but the pattern takes 1",
    );
    assert_traps(
        runtime,
        &across("[\"x\"]", "[m, n]"),
        "this list has 1 item but the pattern takes 2",
    );
    assert_traps(
        runtime,
        &across("keep([1], program(n) do n > 5 done)", "[m, ...r]"),
        "this list is empty but the pattern takes at least 1",
    );
}

/// One program twice: with the function that `early` calls written above the
/// destructuring, so the pattern lowers to one `match` around the rest of the
/// block, and written below it, so the list is taken apart cell by cell.
/// `make` prints, so a list expression evaluated twice shows.
fn both_forms(list: &str, pattern: &str, shown: &str) -> [String; 2] {
    const LATE: &str = "late = program() do print(\"late\"); 0 done\n";
    let early = "early = program() do late() done\n";
    let taken = format!("make = program() do print(\"made\"); {list} done\n{pattern} = make()\n");
    let after = format!("{shown}\nprint(early())");
    [
        format!("{LATE}{early}{taken}{after}"),
        format!("{early}{taken}{LATE}{after}"),
    ]
}

const EMPTY: &str = "keep([1], program(n) do n > 5 done)";

fn both_forms_of_a_destructuring_give_the_same_values(runtime: Runtime) {
    for (list, pattern, shown, printed) in [
        (EMPTY, "[]", "print(0);", "0"),
        ("[1]", "[a]", "print(a);", "1"),
        ("[1, 2]", "[a, b]", "print([b, a]);", "[2, 1]"),
        ("[1, 2, 3]", "[a, b, c]", "print([c, b, a]);", "[3, 2, 1]"),
        (EMPTY, "[...r]", "print(r);", "[]"),
        ("[1]", "[a, ...r]", "print(a);\nprint(r);", "1\n[]"),
        (
            "[1, 2, 3, 4]",
            "[a, b, ...r]",
            "print([a, b]);\nprint(r);",
            "[1, 2]\n[3, 4]",
        ),
    ] {
        for source in both_forms(list, pattern, shown) {
            assert_eq!(
                run(runtime, &source),
                format!("made\n{printed}\nlate\n0"),
                "{source}"
            );
        }
    }
}

fn both_forms_of_a_destructuring_stop_alike_on_a_wrong_length(runtime: Runtime) {
    for (list, pattern, message) in [
        (
            "[1]",
            "[]",
            "this list has more than 0 items but the pattern takes 0",
        ),
        (EMPTY, "[a]", "this list is empty but the pattern takes 1"),
        (
            "[1]",
            "[a, b]",
            "this list has 1 item but the pattern takes 2",
        ),
        (
            "[1, 2]",
            "[a, b, c]",
            "this list has 2 items but the pattern takes 3",
        ),
        (
            "[1, 2, 3]",
            "[a, b]",
            "this list has more than 2 items but the pattern takes 2",
        ),
        (
            EMPTY,
            "[a, ...r]",
            "this list is empty but the pattern takes at least 1",
        ),
        (
            "[1]",
            "[a, b, ...r]",
            "this list has 1 item but the pattern takes at least 2",
        ),
    ] {
        for source in both_forms(list, pattern, "print(0);") {
            assert_traps(runtime, &source, message);
        }
    }
}

conformance::suite!(Wasmtime Native; a_list_of_the_right_length_is_taken_apart a_list_parameter_pattern_is_taken_apart a_list_that_is_too_long_stops_the_program a_list_that_is_too_short_stops_the_program an_empty_list_stops_the_program a_list_parameter_pattern_stops_the_program_on_a_wrong_length a_function_is_called_across_a_destructuring a_list_that_does_not_fit_stops_a_program_that_calls_across_it both_forms_of_a_destructuring_give_the_same_values both_forms_of_a_destructuring_stop_alike_on_a_wrong_length);
