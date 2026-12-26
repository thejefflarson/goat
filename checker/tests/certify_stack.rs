//! A browser certifies on the caller's stack, which holds a few thousand frames. These hold the
//! exporter and the verifier to a small stack on programs that are long or wide.

use goat_checker::export::certify_on_this_stack;
use goat_testkit::turtle::check;

const CHECKING_STACK: usize = 256 << 20;

/// Less than one call a statement or a parameter needs for the shapes here.
const CERTIFYING_STACK: usize = 2 << 20;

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
    on_a_stack(CHECKING_STACK, || {
        let checked = check(&source).expect("the program is accepted");
        on_a_stack(CERTIFYING_STACK, || {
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
fn a_long_run_of_statements_certifies_on_a_small_stack() {
    let statements = repeated(8_000, |i| format!("print({i});"), "\n");
    assert_certifies_on_a_small_stack(format!("{statements}\n1"));
}
