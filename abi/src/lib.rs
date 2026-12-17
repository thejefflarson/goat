//! The contract between a compiled goat module and whatever runs it: the
//! layout of a string object, the imports every module may have, the
//! `goat.sites` section, and how a number prints. Every backend and every
//! runtime reads these from here, so they cannot drift apart (ADR 0046).
#![no_std]

pub mod imports;
pub mod layout;
pub mod number;
pub mod sites;
