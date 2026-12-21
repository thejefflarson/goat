//! The contract between a compiled goat module and whatever runs it: the
//! layout of an object and the allocator's size classes, the imports every
//! module may have, the `goat.sites` section, how a number prints, and, behind
//! the `alloc` feature, the frame wire format, the `foreign` boundary and what a
//! run leaves behind.
//! Every backend and every runtime reads these from here, so they cannot
//! drift apart (ADR 0046).
#![no_std]

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "alloc")]
pub mod frame;
#[cfg(feature = "alloc")]
mod host;
pub mod host_abi;
#[cfg(feature = "alloc")]
mod host_value;
pub mod imports;
pub mod layout;
pub mod number;
#[cfg(feature = "alloc")]
mod outcome;
pub mod pacing;
#[cfg(feature = "alloc")]
pub mod render;
pub mod sites;
pub mod tasks;

#[cfg(feature = "alloc")]
pub use host::{
    Boundary, Host, INTRINSICS, NoHost, check_color, is_intrinsic, is_intrinsic_module,
};
#[cfg(feature = "alloc")]
pub use host_value::HostValue;
#[cfg(feature = "alloc")]
pub use outcome::{Finished, Run, STACK_OVERFLOW, Stopped};
