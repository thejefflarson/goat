//! Run a program on a runtime and on the interpreter, and assert that the two agree.

use crate::Runtime;
use crate::host::TestHost;
use crate::interp::{default_profile, interpret, interpret_hosted, interpret_with_prelude};
use crate::run::{compiled, compiled_with_prelude, execute_with_host, trap_text, wasm_target};
use goat_mir::interp::{self, InterpError};

/// Run `src` against the test host on `runtime` and on the interpreter and assert that the two agree on
/// what the program printed, on the host calls made (and their order), and on
/// leaving nothing allocated. Returns the printed output joined by newlines
/// and the host's log.
pub fn run_foreign(runtime: Runtime, src: &str) -> (String, Vec<String>) {
    let mut oracle = TestHost::default();
    let (expected, live) = interpret_hosted(goat::hosts::turtle::PRELUDE, src, &mut oracle);
    assert_eq!(live, 0, "interpreter leaked allocations for: {src}");
    let wasm = goat::compile(
        src,
        wasm_target(runtime, default_profile()),
        &goat::HostInterface::of(goat::HostKind::Turtle),
    )
    .map(|c| c.code)
    .expect("program compiles");
    let (run, compiled) =
        execute_with_host(runtime, &wasm, TestHost::default()).expect("wasm runs");
    assert_eq!(run.live_allocs, 0, "wasm leaked allocations for: {src}");
    assert_eq!(run.printed, expected, "wasm differs from interp: {src}");
    assert_eq!(compiled.log, oracle.log, "host calls differ for: {src}");
    (expected.join("\n"), oracle.log)
}

/// Run `src` on `runtime` and on the interpreter, assert they agree and neither side leaks, and return
/// the printed output joined by newlines.
pub fn run(runtime: Runtime, src: &str) -> String {
    run_with(runtime, src, |printed| printed)
}

/// Like `run`, except that a program the interpreter traps on (an `Int` that
/// overflows) must trap in wasm with the same message.
pub fn agree_or_trap(runtime: Runtime, src: &str) {
    let checked = crate::interp::check_turtle(src).expect("program type-checks");
    let program = crate::interp::mono(&checked, default_profile()).expect("program monomorphizes");
    match interp::run(&program) {
        Err(InterpError::Trap(message)) => {
            assert_eq!(trap_text(runtime, src), format!("trap: {message}"), "{src}");
        }
        _ => {
            run(runtime, src);
        }
    }
}

/// Like `run`, with `prelude` in scope in place of the built-in one.
pub fn run_with_prelude(runtime: Runtime, prelude: &str, src: &str) -> String {
    let (expected, live) = interpret_with_prelude(prelude, src);
    assert_eq!(live, 0, "interpreter leaked allocations for: {src}");
    let (printed, wasm_live) = compiled_with_prelude(runtime, prelude, src);
    assert_eq!(wasm_live, 0, "wasm leaked allocations for: {src}");
    assert_eq!(printed, expected, "wasm differs from interp: {src}");
    expected.join("\n")
}

/// Like `run`, but `tamper` rewrites the wasm output before comparison, so a
/// test can plant a divergence.
pub fn run_with(
    runtime: Runtime,
    src: &str,
    tamper: impl FnOnce(Vec<String>) -> Vec<String>,
) -> String {
    run_observed(runtime, src, |(printed, live)| (tamper(printed), live))
}

/// Like `run_with`, but `tamper` sees the wasm output and live-allocation
/// count, so a test can plant a leak the oracle must report.
pub fn run_observed(
    runtime: Runtime,
    src: &str,
    tamper: impl FnOnce((Vec<String>, u32)) -> (Vec<String>, u32),
) -> String {
    let (expected, live) = interpret(src);
    assert_eq!(live, 0, "interpreter leaked allocations for: {src}");
    let (printed, wasm_live) = tamper(compiled(runtime, src));
    assert_eq!(wasm_live, 0, "wasm leaked allocations for: {src}");
    assert_eq!(printed, expected, "wasm differs from interp: {src}");
    expected.join("\n")
}
