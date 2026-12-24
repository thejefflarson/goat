//! The `goat` binary's library half: the turtle host, the WIT reader, plus the
//! wasmtime driver (`goat_wasmtime`) re-exported for the differential tests.

pub use goat_wasmtime::{Finished, Guest, Run, Stopped, execute, run, run_to_end, run_with_host};

pub use goat_native::turtle;

pub mod board_build;
pub mod interpret;
#[cfg(target_os = "macos")]
pub mod ios_project;
pub mod native_build;
pub mod program;
pub mod wit;
