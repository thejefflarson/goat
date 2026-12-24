//! The native runtime a goat binary links (ADR 0042). It depends on the host
//! contract (`goat_abi`) and the turtle host, never on the compiler, so a
//! binary for the CLI, macOS, an iOS app or a board links the same small
//! archive. The clang driver and the tests that compile programs live in
//! `goat_native_driver`.
//!
//! - [`abi`] mirrors the `goat_host` table and the `goat_instance` the
//!   generated code reads.
//! - [`adapter`] serves a table from any Rust [`goat_abi::Host`].
//! - [`appkit`] holds the Swift and AppKit window host of an interactive
//!   binary on macOS.
//! - [`uikit`] holds the Swift and UIKit window host of an interactive iOS app.
//! - [`session`] runs an interactive program for a window host: a worker
//!   thread, a frame clock and the input it forwards.
//! - [`stack`] finds the calling thread's stack, so a runaway recursion ends in
//!   goat's stack-overflow trap.
//! - [`standalone`] is the `main` of a binary built by `goat build`,
//!   linked from this crate's staticlib.
//! - [`tasks`] runs a program's tasks on threads and its channels as locks and counts.
//! - [`thread`] runs a goat closure on a new thread over the shared heap.
//! - [`turtle`] is the headless turtle host that binary and `goat run` share.

pub mod abi;
pub mod adapter;
pub mod appkit;
mod leave;
pub mod session;
pub mod stack;
pub mod standalone;
pub mod tasks;
pub mod thread;
pub mod turtle;
pub mod uikit;
