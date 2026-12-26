//! A browser runs the exporter on the caller's stack, which holds a few thousand frames. These
//! hold it to a small stack on programs that are long or wide, without the verifier, which calls
//! itself as deep as the program.

use goat_checker::export::{certify, export_unverified};
use goat_testkit::turtle::check;

const CHECKING_STACK: usize = 256 << 20;

/// Less than one call a statement or a parameter needs for the shapes here.
const EXPORTING_STACK: usize = 2 << 20;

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

fn assert_exports_on_a_small_stack(source: String) {
    on_a_stack(CHECKING_STACK, || {
        let checked = check(&source).expect("the program is accepted");
        on_a_stack(EXPORTING_STACK, || {
            export_unverified(&checked).expect("the certificate is written")
        });
        certify(&checked).expect("the program certifies");
    });
}

fn repeated(count: usize, part: impl Fn(usize) -> String, between: &str) -> String {
    (0..count).map(part).collect::<Vec<_>>().join(between)
}

#[test]
fn a_long_chain_of_bindings_is_exported_on_a_small_stack() {
    let chain = repeated(8_000, |i| format!("a{} = a{i} + 1", i + 1), "\n");
    assert_exports_on_a_small_stack(format!("a0 = 0\n{chain}\na8000"));
}

#[test]
fn a_long_run_of_recursive_functions_is_exported_on_a_small_stack() {
    let functions = repeated(
        8_000,
        |i| format!("f{i} = program(x) do if x > 0 then f{i}(x - 1) else 0 done done"),
        "\n",
    );
    assert_exports_on_a_small_stack(format!("{functions}\nf0(1)"));
}

#[test]
fn a_function_of_many_parameters_is_exported_on_a_small_stack() {
    let names = repeated(4_000, |i| format!("p{i}"), ", ");
    let arguments = repeated(4_000, |i| i.to_string(), ", ");
    assert_exports_on_a_small_stack(format!(
        "f = program({names}) do p0 + p3999 done\nf({arguments})"
    ));
}
