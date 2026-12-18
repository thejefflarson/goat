//! Certifying an accepted program (what `GOAT_CERT_SHADOW` does after every check) takes time
//! that grows linearly with the program, under the same bounds `scale.rs` holds the checker to.

use goat_checker::export::certify;
use goat_testkit::turtle::check;
use std::time::{Duration, Instant};

const SMALL: usize = 2_000;
const LARGE: usize = 8_000;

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
    let small = time_to_certify(shape(SMALL));
    let large = time_to_certify(shape(LARGE));
    assert!(
        large < small.max(Duration::from_millis(50)) * 10,
        "{SMALL} statements took {small:?}, {LARGE} took {large:?}"
    );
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
