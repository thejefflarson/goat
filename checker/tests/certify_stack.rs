//! A browser certifies on the caller's stack, which holds a few thousand frames. These hold the
//! exporter and the verifier to a small stack on programs that are long or wide.

use goat_checker::export::{STACK_BYTES, certify, certify_on_this_stack};
use goat_testkit::turtle::check;

const CHECKING_STACK: usize = 256 << 20;

/// Less than one call a statement or a parameter needs for the shapes here.
const CERTIFYING_STACK: usize = 2 << 20;

/// Less than one call a field needs for a row of 2,000.
const STACK_TOO_SMALL_FOR_A_CALL_A_FIELD: usize = 256 << 10;

/// Less than one call an argument needs for a call of 8,000.
const STACK_TOO_SMALL_FOR_A_CALL_AN_ARGUMENT: usize = 128 << 10;

fn on_a_stack<T: Send>(bytes: usize, run: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(bytes)
            .spawn_scoped(scope, run)
            .unwrap()
            .join()
            .unwrap()
    })
}

fn assert_certifies_on_a_small_stack(source: String) {
    assert_certifies_on_a_stack_of(CERTIFYING_STACK, source);
}

fn assert_certifies_on_a_stack_of(bytes: usize, source: String) {
    on_a_stack(CHECKING_STACK, || {
        let checked = check(&source).expect("the program is accepted");
        on_a_stack(bytes, || {
            certify_on_this_stack(&checked).expect("the program certifies")
        });
    });
}

fn repeated(count: usize, part: impl Fn(usize) -> String, between: &str) -> String {
    (0..count).map(part).collect::<Vec<_>>().join(between)
}

#[test]
fn a_long_chain_of_bindings_certifies_on_a_small_stack() {
    let chain = repeated(8_000, |i| format!("a{} = a{i} + 1", i + 1), "\n");
    assert_certifies_on_a_small_stack(format!("a0 = 0\n{chain}\na8000"));
}

#[test]
fn a_long_run_of_recursive_functions_certifies_on_a_small_stack() {
    let functions = repeated(
        8_000,
        |i| format!("f{i} = program(x) do if x > 0 then f{i}(x - 1) else 0 done done"),
        "\n",
    );
    assert_certifies_on_a_small_stack(format!("{functions}\nf0(1)"));
}

#[test]
fn a_function_of_many_parameters_certifies_on_a_small_stack() {
    let names = repeated(4_000, |i| format!("p{i}"), ", ");
    let arguments = repeated(4_000, |i| i.to_string(), ", ");
    assert_certifies_on_a_small_stack(format!(
        "f = program({names}) do p0 + p3999 done\nf({arguments})"
    ));
}

#[test]
fn a_call_of_many_arguments_inside_a_call_certifies_on_a_small_stack() {
    let names = repeated(8_000, |i| format!("p{i}"), ", ");
    let arguments = repeated(8_000, |i| i.to_string(), ", ");
    assert_certifies_on_a_stack_of(
        STACK_TOO_SMALL_FOR_A_CALL_AN_ARGUMENT,
        format!("f = program({names}) do p0 + p7999 done\nprint(f({arguments}))"),
    );
}

#[test]
fn a_long_run_of_statements_certifies_on_a_small_stack() {
    let statements = repeated(8_000, |i| format!("print({i});"), "\n");
    assert_certifies_on_a_small_stack(format!("{statements}\n1"));
}

/// Each use of a group's member moves that member to the front of the group's row, so both
/// writing and reading that row go as deep as the group is long.
#[test]
fn a_large_group_of_functions_that_call_each_other_certifies_on_a_small_stack() {
    let functions = repeated(
        2_000,
        |i| {
            let next = (i + 1) % 2_000;
            format!("f{i} = program(x) do if x > 0 then f{next}(x - 1) else 0 done done")
        },
        "\n",
    );
    assert_certifies_on_a_stack_of(
        STACK_TOO_SMALL_FOR_A_CALL_A_FIELD,
        format!("{functions}\nf0(1)"),
    );
}

/// The programs that nest deepest, at or near the largest sizes that check.
fn deepest_programs() -> [(&'static str, String); 5] {
    let loops = repeated(252, |i| format!("for i{i} in [1] do"), "\n");
    let rebinding = format!(
        "s = 0\n{loops}\ns = s + i0\n{}\nprint(s)",
        repeated(252, |_| "done;".to_string(), "\n")
    );
    let ring = |name: &str, n: usize| {
        repeated(
            n,
            |i| {
                let next = (i + 1) % n;
                format!("{name}{i} = program(x) do {{next: {name}{next}, v: x}} done")
            },
            "\n",
        )
    };
    let unlike_periods = format!("{}\n{}\nprint([f0, g0])", ring("f", 61), ring("g", 62));
    let records = format!("r = {}1{}\nprint(r)", "{a: ".repeat(192), "}".repeat(192));
    let methods = format!(
        "o = {{inc: program(self) do self done, v: 1}}\nprint(o{}.v)",
        ".inc()".repeat(252)
    );
    let calls = format!(
        "f = program(x) do x done\nprint({}1{})",
        "f(".repeat(126),
        ")".repeat(126)
    );
    [
        ("nested loops", rebinding),
        ("recursive types of unlike periods", unlike_periods),
        ("nested records", records),
        ("a chain of methods", methods),
        ("nested calls", calls),
    ]
}

#[test]
fn the_deepest_programs_certify_with_stack_to_spare() {
    for (what, source) in deepest_programs() {
        on_a_stack(CHECKING_STACK, || {
            let checked = check(&source).expect(what);
            certify(&checked).expect(what);
            on_a_stack(STACK_BYTES / 4, || {
                certify_on_this_stack(&checked).expect(what)
            });
        });
    }
}
