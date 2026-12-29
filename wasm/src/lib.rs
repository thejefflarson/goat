use std::collections::HashMap;

use goat_abi as abi;
use goat_abi::imports::{RuntimeImport, scene_frame};
use goat_mir::*;
use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, CustomSection, DataCountSection, DataSection,
    ElementSection, Elements, EntityType, ExportKind, ExportSection, Function, FunctionSection,
    GlobalSection, GlobalType, ImportSection, Instruction, MemArg, MemArgTarget, MemorySection,
    MemoryType, Module, RefType, StartSection, TableSection, TableType, TypeSection, ValType,
};

mod allocator;
mod float;
mod frame;
mod func;
mod locals;
mod module;
mod numeric;
mod runtime;
mod slices;
mod strings;

use allocator::FreeList;
use func::*;
use module::*;
use runtime::*;

pub const DATA_BASE: u32 = 8;
const PAGE_BYTES: u32 = 65536;
const PRINT_NUMBER: u32 = 0;
const PRINT_BOOL: u32 = 1;
const PRINT_INT: u32 = 2;
const PRINT_STRING: u32 = 3;
/// The imports `Write` needs, after `print-number`, `print-bool`, `print-int`
/// and (for a string root) `print-string`: `write-number`, `write-string`,
/// `write-end`, `write-int`.
const WRITE_IMPORTS: u32 = 4;
const WRITE_NUMBER: u32 = 0;
const WRITE_STRING: u32 = 1;
const WRITE_END: u32 = 2;
const WRITE_INT: u32 = 3;
const IMMORTAL: i32 = goat_abi::layout::IMMORTAL as i32;
/// The widths numbers have where they cross into the host: imports and
/// `print-number` takes an `f64` and `print-int` an `i64` whatever the
/// program's profile, so one host serves every profile and the module converts
/// at the boundary.
const HOST_PROFILE: Profile = Profile::Desktop;
/// The global a call into the prelude sets to its site number (1-based, 0 for
/// none), and the custom section that maps each number to a source range. A
/// host reads both when `goat.trap` fires to blame the user's call.
const SITE_GLOBAL: u32 = 2;
/// The embedded profile's count of calls waiting on a result, which follows the
/// site in a run-once module and the frame buffer's globals in an interactive
/// one.
const DEPTH_GLOBAL: u32 = 3;
const INTERACTIVE_DEPTH_GLOBAL: u32 = frame::CAP_GLOBAL + 1;
/// The module globals that hold an interactive program's `update` and `draw`
/// closures, after the site.
const UPDATE_GLOBAL: u32 = 3;
const DRAW_GLOBAL: u32 = 4;
/// The record of closures `setup` builds for a refresh to rebind methods to,
/// the reason the last refresh failed, and (in a reloadable module) the
/// address its static data was copied to.
const SITES_GLOBAL: u32 = 5;
const REASON_GLOBAL: u32 = 6;
const DATA_BASE_GLOBAL: u32 = 7;
/// Where a reloadable module expects the host's heap to begin: the free-list
/// table sits at `DATA_BASE`, the heap right after it.
pub const HOSTED_HEAP_START: u32 = DATA_BASE + allocator::TABLE_BYTES;
/// Bytes of one instance's free-list heads, which a threaded module's host gives each thread.
pub const TABLE_BYTES: u32 = allocator::TABLE_BYTES;
/// The most pages a threaded module's shared memory may grow to: all of wasm32's 4 GiB, of
/// which a host reserves address space and commits only what the program uses.
pub const SHARED_MAX_PAGES: u64 = 65536;

/// wasm32 object layout (`docs/mir.md`); every offset below derives from these.
mod layout {
    const POINTER: u32 = 4;
    pub const SLOT: u32 = 8;
    pub const RC: u32 = goat_abi::layout::RC;
    pub const CLASS: u32 = goat_abi::layout::CLASS;
    pub const HEADER: u32 = goat_abi::layout::HEADER;
    pub const LINK: u32 = HEADER;
    pub const DROP_FN: u32 = HEADER;
    pub const CODE: u32 = DROP_FN + POINTER;
    pub const CAPTURES: u32 = (CODE + POINTER).next_multiple_of(SLOT);
    pub const STATIC_CLOSURE: u32 = CAPTURES;
    pub const STR_LEN: u32 = goat_abi::layout::STR_LEN;
    pub const STR_BYTES: u32 = goat_abi::layout::STR_BYTES;
    const _: () = assert!(STR_LEN == HEADER && STR_BYTES == STR_LEN + 4);
    pub const TAG: u32 = HEADER;
    pub const HANDLE: u32 = HEADER;
    pub const PAYLOAD: u32 = (TAG + 4).next_multiple_of(SLOT);

    pub fn slot(base: u32, index: usize) -> u32 {
        base + SLOT * index as u32
    }

    pub fn object_size(base: u32, slots: usize) -> u32 {
        slot(base, slots).next_multiple_of(8)
    }
}

pub use goat_mir::EmitError;

type Code = Vec<Instruction<'static>>;

/// `None` is a diverging expression (a trap), which has every type.
type Ty = Option<MTy>;

/// `Int` and `Float` are as wide as `profile` says (ADR 0017); `Unit` is erased.
fn val_type(profile: Profile, ty: MTy) -> Option<ValType> {
    match (ty, profile) {
        (MTy::Bool | MTy::Ptr(_), _) => Some(ValType::I32),
        (MTy::Int, Profile::Desktop) => Some(ValType::I64),
        (MTy::Int, Profile::Embedded) => Some(ValType::I32),
        (MTy::Float, Profile::Desktop) => Some(ValType::F64),
        (MTy::Float, Profile::Embedded) => Some(ValType::F32),
        (MTy::Unit, _) => None,
    }
}

fn i32_cell() -> GlobalType {
    GlobalType {
        val_type: ValType::I32,
        mutable: true,
        shared: false,
    }
}

fn hosted_memory() -> MemoryType {
    MemoryType {
        minimum: 1,
        maximum: None,
        memory64: false,
        shared: false,
        page_size_log2: None,
    }
}

fn val_types(profile: Profile, tys: impl IntoIterator<Item = MTy>) -> Vec<ValType> {
    tys.into_iter()
        .filter_map(|ty| val_type(profile, ty))
        .collect()
}

/// The memory discipline of the embedded profile (ADR 0026): the heap is a
/// fixed arena that never grows, and calls nest only so deep. Running past
/// either is a spanned runtime trap, like `trap` (ADR 0023).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EmbeddedLimits {
    /// Bytes of heap the program may use, beyond its static data.
    pub heap_bytes: u32,
    /// Calls that may be waiting on a result at once. A tail call waits on
    /// nothing, so it does not count.
    pub call_depth: u32,
}

/// Bytes of a board's memory the static data and allocator table may take, so
/// that heap plus statics still fill a whole number of pages.
const STATIC_RESERVE: u32 = 8 << 10;

impl EmbeddedLimits {
    const fn in_pages(pages: u32, call_depth: u32) -> Self {
        EmbeddedLimits {
            heap_bytes: pages * PAGE_BYTES - STATIC_RESERVE,
            call_depth,
        }
    }

    /// ESP32-C6: 512 KB of SRAM holds a 4-page (256 KiB) arena.
    pub const C6: EmbeddedLimits = Self::in_pages(4, 1024);
    /// ESP32-C3: the same 4-page arena as the C6. Measured on an ESP32-C3-DevKit-RUST-2
    /// (2026-12-06): a 4-page module peaks at 271272 bytes of the firmware's 280 KiB pool
    /// (286720), and the C stack at 2072 of its 23888 bytes.
    pub const C3: EmbeddedLimits = Self::in_pages(4, 1024);
    /// RP2040: measured on an Adafruit Feather RP2040, a 2-page module peaks at
    /// 140200 bytes of the firmware's 160 KiB pool; a third page would not fit.
    pub const RP2040: EmbeddedLimits = Self::in_pages(2, 256);
}

impl Default for EmbeddedLimits {
    fn default() -> Self {
        EmbeddedLimits {
            heap_bytes: 256 << 10,
            call_depth: 1024,
        }
    }
}

pub use goat_mir::{HEAP_BUDGET_EXHAUSTED, STACK_OVERFLOW};

/// Knobs on the emitted module that do not change what a program means.
#[derive(Clone, Copy, Debug)]
pub struct EmitOptions {
    /// Embedded budgets; a desktop program has none and ignores them.
    pub limits: EmbeddedLimits,
    /// `free` fills a released block with `0xFE`, so a compiler reference-count
    /// bug reads poison instead of stale data. The fill costs about a quarter
    /// of an update's time and needs `memory.fill`, so it defaults to debug
    /// builds (which includes the test and fuzz profiles).
    pub poison_freed: bool,
    /// Counts references with atomic instructions, imports a shared memory instead of owning
    /// one, and keeps each instance's free lists apart, so several instances (one per thread)
    /// can run over the memory (ADR 0048). A desktop run-once program only. The host needs
    /// wasm threads, which the Pulley runtime lacks.
    pub threads: bool,
    /// Counts references through the `goat.rc-*` imports, which the host serves under a mutex,
    /// for the Pulley interpreter, which has no wasm atomics. Tasks run at `spawn`, so it cannot
    /// combine with `threads`.
    pub locked_counts: bool,
}

impl Default for EmitOptions {
    fn default() -> Self {
        EmitOptions {
            limits: EmbeddedLimits::default(),
            poison_freed: cfg!(debug_assertions),
            threads: false,
            locked_counts: false,
        }
    }
}

pub fn emit(program: &Program) -> Result<Vec<u8>, EmitError> {
    emit_with_options(program, EmitOptions::default())
}

/// Like [`emit`], with the embedded limits spelled out. A desktop program has
/// none, and ignores them.
pub fn emit_with_limits(program: &Program, limits: EmbeddedLimits) -> Result<Vec<u8>, EmitError> {
    emit_with_options(
        program,
        EmitOptions {
            limits,
            ..EmitOptions::default()
        },
    )
}

pub fn emit_with_options(program: &Program, options: EmitOptions) -> Result<Vec<u8>, EmitError> {
    emit_module(program, false, options)
}

/// Like [`emit`] for a module that several threads run over one shared memory, with atomic
/// reference counts. Lower the program with `Tasks::Threads` to give `spawn` a thread.
pub fn emit_threaded(program: &Program) -> Result<Vec<u8>, EmitError> {
    emit_with_options(
        program,
        EmitOptions {
            threads: true,
            ..EmitOptions::default()
        },
    )
}

/// Like [`emit`] for the Pulley interpreter: every reference-count operation calls a host routine
/// that takes a mutex (ADR 0048), so counts stay correct if a host runs the module's code from
/// more than one thread.
pub fn emit_locked(program: &Program) -> Result<Vec<u8>, EmitError> {
    emit_with_options(
        program,
        EmitOptions {
            locked_counts: true,
            ..EmitOptions::default()
        },
    )
}

/// Like [`emit_reloadable`] with locked counts, for a live editor on Pulley.
pub fn emit_reloadable_locked(program: &Program) -> Result<Vec<u8>, EmitError> {
    if program.interactive.is_none() {
        return Err(EmitError::Unsupported(
            Backend::Wasm,
            "a reloadable run-once program",
        ));
    }
    emit_module(
        program,
        true,
        EmitOptions {
            locked_counts: true,
            ..EmitOptions::default()
        },
    )
}

/// Like [`emit`] for an interactive program, but the module imports its
/// `memory` and the allocator's `heap` and `live` globals from `goat` instead
/// of owning them, so a host can instantiate a recompiled module over the same
/// heap and keep the model (ADR 0015, addendum). The host starts the heap
/// pointer at [`HOSTED_HEAP_START`] and the live count at zero; each module
/// copies its static data into the heap when it starts.
pub fn emit_reloadable(program: &Program) -> Result<Vec<u8>, EmitError> {
    if program.interactive.is_none() {
        return Err(EmitError::Unsupported(
            Backend::Wasm,
            "a reloadable run-once program",
        ));
    }
    emit_module(program, true, EmitOptions::default())
}
