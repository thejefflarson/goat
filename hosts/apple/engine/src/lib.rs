//! The goat engine the Apple apps embed (ADR 0043): a program is compiled and
//! run in-process on wasmtime's Pulley interpreter, behind the C header
//! `include/goat_engine.h`. Native only; the compiler crates stay wasm32-clean
//! and this one is not among them.

mod completion;
mod editor;
mod engine;
mod events;
mod ffi;
#[cfg(target_os = "macos")]
mod native_export;
mod protocol;
mod style;
mod turtle;
mod worker;

pub use editor::{EditorBudgets, EditorEngine};
pub use engine::{Budgets, Engine, Sink};
pub use events::Pointer;
pub use ffi::*;
#[cfg(target_os = "macos")]
pub use native_export::{NativeExportError, Runtimes, Toolchain, export_native, export_xcode};
pub use style::{Highlighter, StyleEngine};
