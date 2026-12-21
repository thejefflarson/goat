//! The wasm allocator: size-class free lists over a bump region.
//!
//! The functions are `alloc(size) -> ptr`, `free(ptr)`, the live-allocation count, and
//! `refill(class) -> block`. `alloc` calls `refill` whenever a class's free list is
//! empty; it is the only code that touches the bump region, so a shared heap swaps in
//! a refill that takes blocks from shared lists under a lock without changing `alloc`. On the embedded profile the bump region is a fixed arena that traps
//! when full instead of growing memory (ADR 0026).
//!
//! Invariants:
//! - Every block is a multiple of 8 bytes and at least `MIN_BLOCK`, so a freed
//!   block can hold its free-list link just past the header.
//! - `alloc` stores `rc = 1` and the block's size class in the header's `_pad`
//!   word; `free` reads the class back, so it needs no size from the caller.
//! - A freed block has `rc == 0` and its link in the first payload word. A second
//!   release of the same block meets `rc == 0` and traps. When `poison_freed`
//!   is set (debug, test and fuzz builds) every other payload byte is also set
//!   to `POISON`, so a read through a dangling pointer sees `0xFEFEFEFE` (or the
//!   link) rather than stale data; release modules skip the fill and need no
//!   `memory.fill`.
//! - `alloc` traps if a block it pops off a free list has `rc != 0`, which
//!   catches a write that reached a block after it was freed.
//! - The live count moves only here. Immortal objects (`rc == u32::MAX`)
//!   live in the data segment, never pass through `alloc` or `free`, and so
//!   are never counted.

use wasm_encoder::{BlockType, Function, Instruction, ValType};

use crate::{layout, memarg, rc_load};

const HEAP_GLOBAL: u32 = 0;
pub const LIVE_GLOBAL: u32 = 1;
/// Where a threaded module keeps the address of this instance's free-list heads.
pub const TABLE_GLOBAL: u32 = 3;
pub const FUNCTIONS: u32 = 4;
/// `refill`'s offset from `alloc` in the runtime's function indices.
const REFILL_OFFSET: u32 = 3;

use goat_abi::layout::{CLASSES, LARGE_BASE, MAX_REQUEST, MIN_BLOCK, SMALL_CLASSES, SMALL_MAX};

const POISON: i32 = goat_abi::layout::POISON as i32;
const PAGE_BITS: i32 = 16;

pub const TABLE_BYTES: u32 = (CLASSES * 4).next_multiple_of(8);

type Code = Vec<Instruction<'static>>;

/// Free-list heads, one word per size class, at `table` in linear memory.
pub struct FreeList {
    pub table: u32,
    /// The function index of `alloc`; `refill` follows `live_allocs`.
    pub alloc_fn: u32,
    /// Fill a freed block with `POISON`; off in release modules.
    pub poison_freed: bool,
    /// A fixed arena that ends at `end` and never grows, for the embedded
    /// profile; `None` grows memory a page at a time.
    pub budget: Option<Budget>,
    /// Several instances over one memory: each keeps its free-list heads at the address in
    /// `TABLE_GLOBAL` and gets fresh blocks from the host's `goat.refill` import, which takes
    /// them under a lock.
    pub threads: Option<Threads>,
}

pub struct Threads {
    pub refill_import: u32,
}

/// Where the arena ends, and how `alloc` reports running past it: a call to
/// the `goat.trap` import with the string object at `message`.
pub struct Budget {
    pub end: u32,
    pub trap_import: u32,
    pub message: u32,
}

fn guard(cond: Code) -> Code {
    let mut out = cond;
    out.extend([
        Instruction::If(BlockType::Empty),
        Instruction::Unreachable,
        Instruction::End,
    ]);
    out
}

fn finish(locals: &[(u32, ValType)], code: Code) -> Function {
    let mut f = Function::new(locals.iter().copied());
    for instr in &code {
        f.instruction(instr);
    }
    f.instruction(&Instruction::End);
    f
}

/// Leaves the byte size of the block class held in `class` on the stack.
fn class_bytes(class: u32) -> Code {
    use Instruction::*;
    vec![
        LocalGet(class),
        I32Const(SMALL_CLASSES as i32),
        I32LeU,
        If(BlockType::Result(ValType::I32)),
        LocalGet(class),
        I32Const(3),
        I32Shl,
        Else,
        I32Const(1),
        LocalGet(class),
        I32Const(LARGE_BASE as i32),
        I32Sub,
        I32Shl,
        End,
    ]
}

impl FreeList {
    /// Leaves the address of the head slot for the class held in `class`, to which the
    /// memory access adds [`FreeList::head_offset`].
    fn head_slot(&self, class: u32) -> Code {
        use Instruction::*;
        let mut code = Code::new();
        if self.threads.is_some() {
            code.push(GlobalGet(TABLE_GLOBAL));
        }
        code.extend([LocalGet(class), I32Const(2), I32Shl]);
        if self.threads.is_some() {
            code.push(I32Add);
        }
        code
    }

    fn head_offset(&self) -> u32 {
        if self.threads.is_some() {
            0
        } else {
            self.table
        }
    }

    /// `alloc(size: i32) -> i32`: a block with `rc = 1`, from the class's free
    /// list when it has one and from `refill` otherwise.
    pub fn alloc(&self) -> Function {
        use Instruction::*;
        let (size, class, block, bytes) = (0, 1, 2, 3);
        let mut code = guard(vec![LocalGet(size), I32Const(MAX_REQUEST as i32), I32GtU]);
        code.extend([
            LocalGet(size),
            I32Const(7),
            I32Add,
            I32Const(-8),
            I32And,
            LocalSet(bytes),
            LocalGet(bytes),
            I32Const(MIN_BLOCK as i32),
            I32LtU,
            If(BlockType::Empty),
            I32Const(MIN_BLOCK as i32),
            LocalSet(bytes),
            End,
            // class = bytes / 8 up to SMALL_MAX, else LARGE_BASE + ceil(log2(bytes)).
            LocalGet(bytes),
            I32Const(SMALL_MAX as i32),
            I32LeU,
            If(BlockType::Result(ValType::I32)),
            LocalGet(bytes),
            I32Const(3),
            I32ShrU,
            Else,
            I32Const((LARGE_BASE + 32) as i32),
            LocalGet(bytes),
            I32Const(1),
            I32Sub,
            I32Clz,
            I32Sub,
            End,
            LocalSet(class),
        ]);
        code.extend(self.head_slot(class));
        code.extend([
            I32Load(memarg(self.head_offset(), 2)),
            LocalTee(block),
            If(BlockType::Empty),
        ]);
        code.extend(guard(vec![LocalGet(block), rc_load()]));
        code.extend(self.head_slot(class));
        code.extend([
            LocalGet(block),
            I32Load(memarg(layout::LINK, 2)),
            I32Store(memarg(self.head_offset(), 2)),
            Else,
            LocalGet(class),
            Call(self.alloc_fn + REFILL_OFFSET),
            LocalSet(block),
            End,
            LocalGet(block),
            I32Const(1),
            I32Store(memarg(layout::RC, 2)),
            LocalGet(block),
            LocalGet(class),
            I32Store(memarg(layout::CLASS, 2)),
            GlobalGet(LIVE_GLOBAL),
            I32Const(1),
            I32Add,
            GlobalSet(LIVE_GLOBAL),
            LocalGet(block),
        ]);
        finish(&[(3, ValType::I32)], code)
    }

    /// `refill(class: i32) -> i32`: a fresh block of `class` carved from the
    /// bump region, called when the class's free list is empty.
    pub fn refill(&self) -> Function {
        use Instruction::*;
        let (class, block, bytes, end) = (0, 1, 2, 3);
        let mut code = class_bytes(class);
        if let Some(threads) = &self.threads {
            code.push(Call(threads.refill_import));
            return finish(&[], code);
        }
        code.extend([
            LocalSet(bytes),
            GlobalGet(HEAP_GLOBAL),
            LocalTee(block),
            LocalGet(bytes),
            I32Add,
            LocalTee(end),
        ]);
        code.extend(self.fit(end));
        code.extend([LocalGet(end), GlobalSet(HEAP_GLOBAL), LocalGet(block)]);
        finish(&[(3, ValType::I32)], code)
    }

    /// Makes room for a block ending at `end`, which is also on the stack:
    /// grows memory, or traps past the budget's end.
    fn fit(&self, end: u32) -> Code {
        use Instruction::*;
        if let Some(budget) = &self.budget {
            return vec![
                I32Const(budget.end as i32),
                I32GtU,
                If(BlockType::Empty),
                I32Const(budget.message as i32),
                Call(budget.trap_import),
                Unreachable,
                End,
            ];
        }
        vec![
            MemorySize(0),
            I32Const(PAGE_BITS),
            I32Shl,
            I32GtU,
            If(BlockType::Empty),
            LocalGet(end),
            MemorySize(0),
            I32Const(PAGE_BITS),
            I32Shl,
            I32Sub,
            I32Const((1 << PAGE_BITS) - 1),
            I32Add,
            I32Const(PAGE_BITS),
            I32ShrU,
            MemoryGrow(0),
            I32Const(-1),
            I32Eq,
            If(BlockType::Empty),
            Unreachable,
            End,
            End,
        ]
    }

    /// `free(ptr: i32)`: takes a block whose count just reached zero, poisons
    /// it if `poison_freed`, and pushes it on its class's free list.
    pub fn free(&self) -> Function {
        use Instruction::*;
        let (ptr, class, bytes) = (0, 1, 2);
        let mut code = guard(vec![LocalGet(ptr), rc_load()]);
        code.extend([
            LocalGet(ptr),
            I32Load(memarg(layout::CLASS, 2)),
            LocalSet(class),
        ]);
        if self.poison_freed {
            code.extend(class_bytes(class));
            code.extend([
                LocalSet(bytes),
                LocalGet(ptr),
                I32Const(layout::HEADER as i32),
                I32Add,
                I32Const(POISON),
                LocalGet(bytes),
                I32Const(layout::HEADER as i32),
                I32Sub,
                MemoryFill(0),
            ]);
        }
        code.push(LocalGet(ptr));
        code.extend(self.head_slot(class));
        code.extend([
            I32Load(memarg(self.head_offset(), 2)),
            I32Store(memarg(layout::LINK, 2)),
        ]);
        code.extend(self.head_slot(class));
        code.extend([
            LocalGet(ptr),
            I32Store(memarg(self.head_offset(), 2)),
            GlobalGet(LIVE_GLOBAL),
            I32Const(1),
            I32Sub,
            GlobalSet(LIVE_GLOBAL),
        ]);
        finish(&[(2, ValType::I32)], code)
    }

    /// `goat_live_allocs() -> i32`: blocks allocated and not yet freed.
    pub fn live_allocs(&self) -> Function {
        finish(&[], vec![Instruction::GlobalGet(LIVE_GLOBAL)])
    }
}
