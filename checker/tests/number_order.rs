//! Whether a number is whole or has a fraction is decided once a function is whole, so the order
//! of its statements changes neither a verdict, a type nor a message (ADR 0012, ADR 0040).
//! `conformance/tests/numbers.rs` holds what these programs print.

use goat_checker::export::certify;
use goat_checker::hir::ExprKind;
use goat_checker::ty;
use goat_testkit::turtle::check;

/// `f` with `statements` in the order given and in every other order.
fn every_order(params: &str, statements: &[&str], result: &str) -> Vec<String> {
    fn permutations<'a>(left: &[&'a str]) -> Vec<Vec<&'a str>> {
        if left.is_empty() {
            return vec![Vec::new()];
        }
        (0..left.len())
            .flat_map(|at| {
                let mut rest = left.to_vec();
                let first = rest.remove(at);
                permutations(&rest).into_iter().map(move |mut order| {
                    order.insert(0, first);
                    order
                })
            })
            .collect()
    }
    permutations(statements)
        .into_iter()
        .map(|order| {
            format!(
                "w = round(2.5)\nf = program({params}) do\n{}\n{result}\ndone\n",
                order.join("\n")
            )
        })
        .collect()
}

/// The type of `f` as bound, before any use of it settles its numbers.
fn type_of_f(source: &str) -> String {
    let checked = check(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
    let mut at = &checked.root;
    while let ExprKind::Let {
        name, value, rest, ..
    } = &at.kind
    {
        if name == "f" {
            let names = ty::Names::for_messages(&checked.typed.groups);
            let mut text = ty::show_exact(&checked.typed.node_types[&value.id], &names);
            ty::name_variables([&mut text]);
            return text;
        }
        at = rest
            .as_deref()
            .unwrap_or_else(|| panic!("no `f`: {source}"));
    }
    panic!("no `f`: {source}")
}

fn assert_typed_in_every_order(params: &str, statements: &[&str], result: &str, shown: &str) {
    for function in every_order(params, statements, result) {
        let source = format!("{function}f");
        assert_eq!(type_of_f(&source), shown, "{source}");
    }
}

#[test]
fn two_parameters_put_in_one_list_keep_their_own_types() {
    assert_typed_in_every_order(
        "x, y",
        &[
            "a = unwrap_or(item([1, 2], y), 0)",
            "b = sqrt(x)",
            "r = [x, y]",
        ],
        "r",
        "(Float, Int) -> List(Float)",
    );
}

#[test]
fn a_named_value_does_not_settle_an_outer_parameter_early() {
    for statements in [
        ["q = sqrt(x)", "r = [x, w]"],
        ["q = x / 2", "r = [x, w]"],
        ["g = program() do x / 2 done", "r = [x, w]"],
        ["g = program() do sqrt(x) done", "r = [x, w]"],
    ] {
        assert_typed_in_every_order("x", &statements, "r", "(Float) -> List(Float)");
    }
}

/// A parameter that nothing but `/` uses shows as a letter; it can only be a `Float`.
#[test]
fn a_divisor_that_is_also_an_index_is_a_whole_number() {
    for (statements, shown) in [
        (
            ["b = x / y", "a = unwrap_or(item([1, 2], y), 0)"],
            "(a, Int) -> Float",
        ),
        (
            ["b = y / x", "a = unwrap_or(item([1, 2], y), 0)"],
            "(a, Int) -> Float",
        ),
        (
            [
                "g = program() do x / y done\nb = g()",
                "a = unwrap_or(item([1, 2], y), 0)",
            ],
            "(a, Int) -> Float",
        ),
    ] {
        assert_typed_in_every_order("x, y", &statements, "a + b", shown);
    }
}

#[test]
fn a_quotient_beside_a_list_of_a_parameter_and_a_whole_number_checks() {
    for statements in [
        ["f1 = x / y", "h2 = [x, w]"],
        ["q = x / y", "r = [x, w]"],
        ["f1 = x / 2", "h2 = [x, w]"],
    ] {
        for function in every_order("x, y", &statements, "0") {
            let source = format!("{function}print(f(2.5, 1.5))");
            check(&source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        }
    }
}

/// `x` shares a list with a whole number and is divided, so it is a `Float`, and so is what the
/// list holds.
#[test]
fn an_item_of_a_divided_parameters_list_is_not_a_whole_number_in_either_order() {
    for function in every_order("x", &["r = [x, w]", "s = x / 2"], "r") {
        let source = format!("{function}print(item([7, 8, 9], unwrap_or(item(f(1), 0), 0)))");
        let errors = check(&source).map(|_| ()).expect_err(&source);
        let [error] = errors.as_slice() else {
            panic!("{source}: {errors:?}");
        };
        assert_eq!(
            error.message,
            "this is a `Float`, but an `Int` is needed here; use `round`, `floor` or `truncate`"
        );
        assert_eq!(
            &source[error.span.start..error.span.end],
            "unwrap_or(item(f(1), 0), 0)"
        );
        let taken = format!("{function}print(f(2.5))");
        check(&taken).unwrap_or_else(|e| panic!("{taken}: {e:?}"));
    }
}

/// `x` and `y` are compared, listed and divided: whether `y` is yet known to be a number when
/// `x` is divided by itself depends on the order, and their types must not.
#[test]
fn how_a_division_learns_its_operands_are_numbers_does_not_change_their_types() {
    let statements = ["a = 2 / y", "b = [x, y]", "c = x == y", "d = x / x"];
    let shown: Vec<String> = every_order("x, y", &statements, "x")
        .into_iter()
        .map(|function| type_of_f(&format!("{function}0")))
        .collect();
    assert!(shown.iter().all(|ty| *ty == shown[0]), "{shown:?}");
}

/// The second checker agrees that `x`, divided and listed with a whole number, is a `Float`.
#[test]
fn a_divided_parameter_listed_with_a_whole_number_certifies() {
    for function in every_order("x, y", &["a = [x, y]", "b = x / y", "c = [x, w]"], "x") {
        let source = format!("{function}print(0)");
        let checked = check(&source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        certify(&checked).unwrap_or_else(|e| panic!("{source}: {e}"));
    }
}
