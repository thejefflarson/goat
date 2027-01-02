//! A whole number passed to a `Float` parameter is accepted, typed and printed alike in either
//! statement order (ADR 0012).

use goat_checker::export::certify;
use goat_mir::interp::{Piece, run};
use goat_mir::{mono, verify};
use goat_testkit::turtle::check;

const HELPERS: &str = "half_root = program(v) do sqrt(v) done\n\
                       roots = program(u, v) do sqrt(u) + sqrt(v) done\n";

const WHOLE_X: &str = "a = unwrap_or(item([1, 2], x), 0)";

fn printed(source: &str) -> String {
    let checked = check(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
    let program = mono(&checked).unwrap_or_else(|e| panic!("{source}: {e:?}"));
    assert_eq!(verify(&program), Ok(()), "{source}");
    let outcome = run(&program).unwrap_or_else(|e| panic!("{source}: {e:?}"));
    assert_eq!(outcome.live_allocations, 0, "{source}");
    outcome
        .printed
        .iter()
        .flatten()
        .map(|piece| match piece {
            Piece::Number(n) => n.to_string(),
            Piece::Int(n) => n.to_string(),
            Piece::Text(text) => String::from_utf8_lossy(text).into_owned(),
        })
        .collect()
}

fn assert_both_orders(
    params: &str,
    [first, second]: [&str; 2],
    result: &str,
    shown: &str,
    (args, output): (&str, &str),
) {
    for (a, b) in [(first, second), (second, first)] {
        let function = format!("{HELPERS}f = program({params}) do\n{a}\n{b}\n{result}\ndone\n");
        let source = format!("{function}f");
        let checked = check(&source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        assert_eq!(checked.typed.root_ty.exact().to_string(), shown, "{source}");
        assert!(certify(&checked).is_ok(), "{source}");
        let call = format!("{function}print(f({args}))");
        assert_eq!(printed(&call), output, "{call}");
    }
}

#[test]
fn every_float_parameter_takes_a_whole_number_in_either_order() {
    for (taking, shown, output) in [
        ("b = sqrt(x)", "(Int) -> Float", "3"),
        ("b = sqrt(sqrt(x))", "(Int) -> Float", "3"),
        ("b = half_root(x)", "(Int) -> Float", "3"),
        ("b = roots(x, x)", "(Int) -> Float", "4"),
        ("b = sin(x) * 0 + 1", "(Int) -> Float", "3"),
        ("b = cos(x) * 0 + 1", "(Int) -> Float", "3"),
        ("b = tan(x) * 0 + 1", "(Int) -> Float", "3"),
        ("b = floor(x)", "(Int) -> Int", "3"),
        ("b = ceil(x)", "(Int) -> Int", "3"),
        ("b = round(x)", "(Int) -> Int", "3"),
        (
            "g = program() do sqrt(x) done\nb = g()",
            "(Int) -> Float",
            "3",
        ),
        (
            "g = program(v) do sqrt(v) + sqrt(x) done\nb = g(4)",
            "(Int) -> Float",
            "5",
        ),
        ("p = {go: sqrt}\nb = p::go(x)", "(Int) -> Float", "3"),
        ("b = sqrt(x)\nc = x + 1", "(Int) -> Float", "3"),
        ("b = sqrt(x)\nc = x == x", "(Int) -> Float", "3"),
    ] {
        assert_both_orders("x", [taking, WHOLE_X], "a + b", shown, ("1", output));
    }
}

#[test]
fn two_arguments_take_whole_numbers_in_either_order() {
    assert_both_orders(
        "x, y",
        [
            "c = roots(x, y)",
            "a = unwrap_or(item([1, 2], x), 0) + unwrap_or(item([3], y), 0)",
        ],
        "a + c",
        "(Int, Int) -> Float",
        ("1, 0", "6"),
    );
    assert_both_orders(
        "x, y",
        ["c = roots(x, y)", WHOLE_X],
        "a + c",
        "(Int, Float) -> Float",
        ("1, 6.25", "5.5"),
    );
}

#[test]
fn a_function_already_seen_to_need_a_number_still_waits_for_its_caller() {
    let inner = "g = program() do sqrt(x) done\nb = g()";
    assert_both_orders(
        "x",
        [&format!("c = x + 1\n{inner}"), WHOLE_X],
        "a + b + c",
        "(Int) -> Float",
        ("1", "5"),
    );
}
