//! Certifying an accepted program (what every check does before it accepts) takes time
//! that grows linearly with the program. Certification counts no work of its own, so the
//! bound is one coarse wall-clock ceiling on the large program, set well above what it takes
//! unloaded; the checker's own growth is held to counted work in `scale.rs`.

use goat_checker::export::{Work, certify, certify_counting};
use goat_testkit::turtle::check;
use std::time::{Duration, Instant};

const LARGE: usize = 8_000;

const CEILING: Duration = Duration::from_secs(3);

/// Time to certify `source` once it is checked, on a stack big enough for the parser's nesting.
fn time_to_certify(source: String) -> Duration {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let checked = check(&source).expect("the program is accepted");
            let start = Instant::now();
            certify(&checked).expect("the program certifies");
            start.elapsed()
        })
        .unwrap()
        .join()
        .unwrap()
}

fn repeated(count: usize, statement: impl Fn(usize) -> String) -> String {
    (0..count).map(statement).collect::<Vec<_>>().join("\n")
}

fn assert_certifies_linearly(shape: impl Fn(usize) -> String) {
    let time = time_to_certify(shape(LARGE));
    assert!(time < CEILING, "{LARGE} statements took {time:?}");
}

#[test]
fn a_chain_of_bindings_certifies_linearly() {
    assert_certifies_linearly(|n| {
        let chain = repeated(n, |i| format!("a{} = a{i} + 1", i + 1));
        format!("a0 = 0\n{chain}\na{n}")
    });
}

#[test]
fn a_run_of_functions_certifies_linearly() {
    assert_certifies_linearly(|n| {
        format!(
            "{}\n1",
            repeated(n, |i| format!("f{i} = program(x) do x + 1 done"))
        )
    });
}

#[test]
fn many_bindings_that_share_one_variable_certify_linearly() {
    assert_certifies_linearly(|n| {
        let bindings = repeated(n, |i| format!("  a{i} = {{v: x}}"));
        format!("f = fn(x) do\n{bindings}\n  x\ndone\nf(1)")
    });
}

#[test]
fn many_functions_that_spread_onto_a_parameter_certify_linearly() {
    assert_certifies_linearly(|n| {
        let functions = repeated(n, |i| format!("f{i} = fn(r) do {{...r, a: {i}}} done"));
        format!("{functions}\nf0({{a: 1}})")
    });
}

#[test]
fn a_run_of_recursive_functions_certifies_linearly() {
    assert_certifies_linearly(|n| {
        let functions = repeated(n, |i| {
            format!("f{i} = program(x) do if x > 0 then f{i}(x - 1) else 0 done done")
        });
        format!("{functions}\nf0(1)")
    });
}

/// The types and rows listed to certify `source`.
fn listed_to_certify(source: String) -> usize {
    let checked = check(&source).expect("the program is accepted");
    let mut work = Work::default();
    certify_counting(&checked, &mut work).expect("the program certifies");
    work.listed
}

/// A projection writes the group's row with its member first, so writing each of those rows out
/// would list half the square of the group.
#[test]
fn a_group_of_functions_that_call_each_other_lists_rows_in_proportion_to_its_size() {
    let ring = |n: usize| {
        let functions = repeated(n, |i| {
            format!("f{i} = program(x) do f{}(x) done", (i + 1) % n)
        });
        format!("{functions}\n1")
    };
    let (small, large) = (listed_to_certify(ring(250)), listed_to_certify(ring(1_000)));

    assert!(large < 6 * small, "{small} rows at 250, {large} at 1000");
}
