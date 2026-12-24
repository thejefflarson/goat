//! Run a program on one runtime: compiled wasm under wasmtime or WAMR, the native backend, or the
//! interpreter.

use crate::Runtime;
use crate::interp::{default_profile, interpret_on};
use goat::{Host, NoHost, Profile};
use goat_mir::interp::{self, InterpError};

/// What `src` prints and leaves allocated when built by the native backend, or
/// `None` (after saying why on stderr) when the backend does not cover it yet or
/// there is no clang, so the caller runs it on wasm instead.
fn run_native(
    profile: Profile,
    src: &str,
    host: &goat::HostInterface,
) -> Option<(Vec<String>, u32)> {
    if !goat_native_driver::clang_available() {
        eprintln!("native: skipped, clang is not available: {src:?}");
        return None;
    }
    let library = match goat_native_driver::build(profile, src, host) {
        Ok(library) => library,
        Err(error) => match error.unsupported() {
            Some(reason) => {
                eprintln!("native: skipped, {reason}: {src:?}");
                return None;
            }
            None => panic!("native build failed for {src:?}: {error}"),
        },
    };
    // Deep recursion in the program needs more stack than a test thread has.
    let run = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(scope, || library.run(NoHost).expect("native program runs"))
            .expect("a run thread")
            .join()
            .expect("the native run does not panic")
    });
    if let Err(stopped) = run.result {
        panic!("native program stopped for {src:?}: {}", stopped.message);
    }
    Some((run.printed, run.live_allocs))
}

/// The text of the halt `src` ends in, as `goat_cli::run` words it
/// (`trap: message`), on `runtime`. A program that does not halt is a
/// failure. The native run keeps the test thread's own stack, so a runaway
/// recursion ends in the stack-overflow trap.
pub fn trap_text(runtime: Runtime, src: &str) -> String {
    let host = goat::HostInterface::of(goat::HostKind::Turtle);
    match runtime {
        Runtime::Native if goat_native_driver::clang_available() => {
            let library = goat_native_driver::build(Profile::Desktop, src, &host)
                .unwrap_or_else(|e| panic!("native build failed for {src:?}: {e}"));
            let run = library.run(NoHost).expect("native program runs");
            match run.result {
                Ok(()) => panic!("the program should halt: {src}"),
                Err(stopped) => format!("trap: {}", stopped.message),
            }
        }
        Runtime::Interp => {
            let checked = crate::interp::check_turtle(src).expect("program type-checks");
            let program =
                crate::interp::mono(&checked, default_profile()).expect("program monomorphizes");
            match interp::run(&program) {
                Err(InterpError::Trap(message)) => format!("trap: {message}"),
                _ => panic!("the program should halt: {src}"),
            }
        }
        Runtime::Wasmtime | Runtime::Wamr | Runtime::Native => {
            let wasm = goat::compile(src, wasm_target(runtime, Profile::Desktop), &host)
                .map(|c| c.code)
                .expect("compiles");
            match execute(runtime, &wasm) {
                Ok(_) => panic!("the program should halt: {src}"),
                Err(error) => error,
            }
        }
    }
}

/// The wasm target `runtime` runs: under the Pulley lane wasmtime gets the module whose counts go
/// through the mutex-taking host routines, so the whole suite exercises them.
pub fn wasm_target(runtime: Runtime, profile: Profile) -> goat::Target {
    if runtime == Runtime::Wasmtime
        && profile == Profile::Desktop
        && goat_wasmtime::pulley_selected()
    {
        goat::Target::Pulley
    } else if runtime == Runtime::Wamr && profile == Profile::Desktop {
        goat::Target::Wamr
    } else {
        goat::Target::Wasm(profile)
    }
}

/// Run `wasm` under `runtime`. The native backend does not run wasm, so
/// the suites that hand it wasm check it under wasmtime; the interpreter has no
/// wasm to run at all.
pub fn execute(runtime: Runtime, wasm: &[u8]) -> Result<goat_cli::Run, String> {
    match runtime {
        Runtime::Wamr => goat_wamr::run(wasm),
        Runtime::Wasmtime | Runtime::Native => goat_cli::run(wasm),
        Runtime::Interp => Err("the interpreter does not run wasm".into()),
    }
}

/// Like `execute`, answering foreign calls from `host`, which comes back.
pub fn execute_with_host<H: Host + 'static>(
    runtime: Runtime,
    wasm: &[u8],
    host: H,
) -> Result<(goat_cli::Run, H), String> {
    match runtime {
        Runtime::Wamr => goat_wamr::run_with_host(wasm, host),
        Runtime::Wasmtime | Runtime::Native => goat_cli::run_with_host(wasm, host),
        Runtime::Interp => Err("the interpreter does not run wasm".into()),
    }
}

/// What `runtime` prints for the program, and its live allocations after `goat_entry`.
pub fn compiled(runtime: Runtime, src: &str) -> (Vec<String>, u32) {
    compiled_with_prelude(runtime, goat::hosts::turtle::PRELUDE, src)
}

pub fn compiled_with_prelude(runtime: Runtime, prelude: &str, src: &str) -> (Vec<String>, u32) {
    compiled_on(runtime, default_profile(), prelude, src)
}

pub fn compiled_on(
    runtime: Runtime,
    profile: Profile,
    prelude: &str,
    src: &str,
) -> (Vec<String>, u32) {
    let host = goat::HostInterface::new(prelude);
    match runtime {
        Runtime::Interp => {
            let (printed, live) = interpret_on(profile, prelude, src, &mut NoHost);
            (printed, live as u32)
        }
        Runtime::Native => {
            run_native(profile, src, &host).unwrap_or_else(|| wasm(runtime, profile, src, &host))
        }
        Runtime::Wasmtime | Runtime::Wamr => wasm(runtime, profile, src, &host),
    }
}

fn wasm(
    runtime: Runtime,
    profile: Profile,
    src: &str,
    host: &goat::HostInterface,
) -> (Vec<String>, u32) {
    let wasm = goat::compile(src, wasm_target(runtime, profile), host)
        .map(|c| c.code)
        .expect("program compiles");
    let run = execute(runtime, &wasm).expect("wasm runs");
    (run.printed, run.live_allocs)
}
