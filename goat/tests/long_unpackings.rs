//! The web editor compiles on its caller's stack, so no stage may use some for each unpacking.

use goat::{HostInterface, Profile, Target};
use goat_testkit::stack::on_a_stack;

/// Less than one call a `Let` needs for this many unpackings.
const STACK: usize = 1 << 20;

#[test]
fn a_long_run_of_unpackings_compiles_on_a_small_stack() {
    let source = format!(
        "f = program(xs) do\n{}print(a + b)\ndone\nf([1, 2])",
        "[a, b] = xs;\n".repeat(4_000)
    );
    for target in [
        Target::Wasm(Profile::Desktop),
        Target::Llvm(Profile::Desktop),
    ] {
        on_a_stack(STACK, || {
            goat::compile(&source, target, &HostInterface::with_stdlib("")).expect("compiles");
        });
    }
}
