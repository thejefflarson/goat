//! A block may unpack any number of times: what follows an unpacking is the rest of the block,
//! not a level of nesting.

use goat_checker::export::certify;
use goat_testkit::stack::on_a_stack;
use goat_testkit::turtle::check;

/// Less than one call an unpacking needs, for the counts here.
const SMALL_STACK: usize = 2 << 20;

const EACH_WAY: [&str; 6] = [
    "[a, b] = xs;",
    "[a, ...b] = xs;",
    "[...a] = xs;",
    "[a, b] = [1, 2];",
    "[a, ...b] = [1, 2, 3];",
    "{x, ...b} = p;",
];

fn block(count: usize, unpacking: &str) -> String {
    format!("{}\nprint(1)", vec![unpacking; count].join("\n"))
}

fn at_top(count: usize, unpacking: &str) -> String {
    format!(
        "xs = [3, 4]\np = {{x: 1, y: 2}}\n{}",
        block(count, unpacking)
    )
}

fn in_a_function(count: usize, unpacking: &str) -> String {
    format!(
        "f = program(xs, p) do\n{}\ndone\nf([3, 4], {{x: 1, y: 2}});",
        block(count, unpacking)
    )
}

fn assert_certifies_on_a_small_stack(source: &str) {
    on_a_stack(SMALL_STACK, || {
        let checked = check(source).unwrap_or_else(|e| panic!("{}", e[0].message));
        certify(&checked).expect("the program certifies");
    });
}

fn first_message(source: &str) -> String {
    on_a_stack(64 << 20, || {
        check(source)
            .map(|_| ())
            .expect_err("the program is refused")[0]
            .message
            .clone()
    })
}

#[test]
fn a_long_run_of_each_kind_of_unpacking_certifies() {
    for unpacking in EACH_WAY {
        assert_certifies_on_a_small_stack(&at_top(600, unpacking));
    }
    for unpacking in &EACH_WAY[..5] {
        assert_certifies_on_a_small_stack(&in_a_function(600, unpacking));
    }
}

#[test]
fn thousands_of_unpackings_are_accepted() {
    for unpacking in ["[a, b] = xs;", "[a, b] = [1, 2];"] {
        assert_certifies_on_a_small_stack(&in_a_function(4_000, unpacking));
    }
}

#[test]
fn a_run_of_any_length_around_the_old_limit_is_accepted() {
    for count in 30..45 {
        assert_certifies_on_a_small_stack(&in_a_function(count, "[a, b] = xs;"));
    }
}

#[test]
fn bindings_and_functions_may_stand_between_unpackings() {
    let block = (0..200)
        .map(|i| {
            format!("[a{i}, b] = xs;\nf{i} = program(n) do n + a{i} done\n{{x}} = {{x: f{i}(b)}};")
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert_certifies_on_a_small_stack(&format!("xs = [3, 4]\n{block}\nprint(x)"));
}

#[test]
fn a_long_run_still_reports_what_is_wrong_with_it() {
    let source = format!("{};\nprint(nope)", at_top(600, "[a, b] = xs;"));
    assert!(first_message(&source).starts_with("unknown name `nope`"));
}

#[test]
fn what_is_nested_after_a_long_run_is_still_refused() {
    let nested = format!(
        "{}1{}",
        "if true then ".repeat(300),
        " else 2 done".repeat(300)
    );
    for count in [1, 600] {
        let source = format!("{};\n{nested}", at_top(count, "[a, b] = xs;"));
        assert_eq!(first_message(&source), "expression nested too deeply");
    }
}

#[test]
fn a_pattern_of_too_many_names_is_still_refused() {
    let names = (0..200).map(|i| format!("a{i}")).collect::<Vec<_>>();
    let source = format!("f = program(xs) do\n[{}] = xs\ndone\n1", names.join(", "));
    assert_eq!(first_message(&source), "list pattern nested too deeply");
}

#[test]
fn unpackings_nested_in_one_another_are_still_refused() {
    let source = format!("x = 1\n{}x", "1 + [a] = [x]; ".repeat(300));
    assert_eq!(first_message(&source), "expression nested too deeply");
}
