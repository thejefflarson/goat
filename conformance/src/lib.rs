//! The conformance suite (ADR 0018): each case is a goat program run on a [`Runtime`] and
//! checked against the interpreter for what it prints, the host calls it makes, where it traps,
//! and that nothing is left allocated. The cases live in `tests/`; a runtime is a value passed to
//! each, and [`suite!`] registers a test per runtime.

mod agree;
pub mod failures;
mod generate;
mod host;
mod interp;
mod run;

pub use agree::{agree_or_trap, run, run_foreign, run_observed, run_with, run_with_prelude};
pub use generate::generate;
pub use host::TestHost;
pub use interp::{
    default_profile, interpret, interpret_hosted, interpret_on, interpret_with_prelude,
};
pub use run::{
    compiled, compiled_on, compiled_with_prelude, execute, execute_with_host, trap_text,
    wasm_target,
};

/// Where a case runs. The interpreter is the oracle; the others are compared against it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Runtime {
    Interp,
    Wasmtime,
    Wamr,
    Native,
}

/// Where a program's tasks run, as far as a task that fails goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaskHost {
    Interp,
    Native,
    WasmtimeThreads,
    /// Wasmtime running each task at `spawn`.
    Wasmtime,
    Pulley,
    Wamr,
}

/// What a task that fails does to its program (ADR 0050).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OnFailure {
    /// Its `receive()` answers `Err` and the program carries on.
    Contains,
    /// The program stops with the task's words.
    Stops,
}

pub fn on_failure(host: TaskHost) -> OnFailure {
    match host {
        TaskHost::Interp
        | TaskHost::Native
        | TaskHost::WasmtimeThreads
        | TaskHost::Wasmtime
        | TaskHost::Pulley => OnFailure::Contains,
        TaskHost::Wamr => OnFailure::Stops,
    }
}

/// The host the suite's `runtime` runs a task on.
pub fn task_host(runtime: Runtime) -> TaskHost {
    match runtime {
        Runtime::Interp => TaskHost::Interp,
        Runtime::Native => TaskHost::Native,
        Runtime::Wasmtime if goat_wasmtime::pulley_selected() => TaskHost::Pulley,
        Runtime::Wasmtime => TaskHost::Wasmtime,
        Runtime::Wamr => TaskHost::Wamr,
    }
}

/// Whether the cases registered for `runtime` run here. The native backend runs only under
/// `GOAT_RUNTIME=native` and when clang is available, as the native CI lanes set up; a case it
/// skips says so on stderr.
pub fn enabled(runtime: Runtime) -> bool {
    match runtime {
        Runtime::Interp | Runtime::Wasmtime | Runtime::Wamr => true,
        Runtime::Native => {
            let on = std::env::var("GOAT_RUNTIME").as_deref() == Ok("native");
            let available = goat_native_driver::clang_available();
            if on && !available {
                eprintln!("native: skipped, clang is not available");
            }
            on && available
        }
    }
}

/// Registers a test per runtime for each case, a function of a [`Runtime`] defined beside it:
/// `suite!(Wasmtime Wamr; some_case other_case)` adds `on_wasmtime::some_case` and
/// `on_wamr::some_case`, each calling the case with that runtime.
#[macro_export]
macro_rules! suite {
    ($($runtime:ident)+; $($case:ident)*) => {
        $crate::suite!(@each [$($case)*] $($runtime)+);
    };
    (@each $cases:tt $($runtime:ident)+) => {
        $( $crate::suite!(@on $runtime $cases); )+
    };
    (@on Interp $cases:tt) => { $crate::suite!(@module on_interp Interp $cases); };
    (@on Wasmtime $cases:tt) => { $crate::suite!(@module on_wasmtime Wasmtime $cases); };
    (@on Wamr $cases:tt) => { $crate::suite!(@module on_wamr Wamr $cases); };
    (@on Native $cases:tt) => { $crate::suite!(@module on_native Native $cases); };
    (@module $module:ident $runtime:ident [$($case:ident)*]) => {
        mod $module {
            use super::*;
            $(
                #[test]
                fn $case() {
                    if $crate::enabled($crate::Runtime::$runtime) {
                        super::$case($crate::Runtime::$runtime);
                    }
                }
            )*
        }
    };
}
