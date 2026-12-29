use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Helper {
    /// The `drop_fn` of a closure that owns nothing.
    Noop,
    ClosureDrop(FuncId),
    RecordDrop(LayoutId),
    VariantDrop(LayoutId),
    /// The `drop_fn` of a host handle: tells the host its number.
    HandleDrop(ForeignId),
    /// `Float` `fmod`, `//` and `%` over `f64`; see `float`.
    Fmod,
    FloorDiv,
    FloorMod,
    /// The frame buffer's functions; see `frame`.
    FrameReserve,
    FrameReset,
    FramePresent,
    /// `join_text` and `byte_slice`; see `slices`.
    StrJoin,
    StrSlice,
}

/// The embedded profile's bound on waiting calls, and the global that counts them.
#[derive(Clone, Copy)]
pub(crate) struct CallDepth {
    pub(crate) limit: u32,
    pub(crate) global: u32,
}

pub(crate) struct Shared<'a> {
    pub(crate) program: &'a Program,
    pub(crate) types: Types,
    /// Imported functions precede the program's own in the index space.
    pub(crate) imports: u32,
    /// The index of the first `write_*` import, when the program has any.
    pub(crate) writes_base: u32,
    /// The index of the `scene.frame` import, when the program has frames.
    pub(crate) frame_import: u32,
    /// The index of the import for `ForeignId(0)`; the rest follow in order.
    pub(crate) foreign_base: u32,
    /// The index of the `goat.trap` import, when the program can trap.
    pub(crate) trap_import: u32,
    /// Absolute address of the string object holding each trap message.
    pub(crate) trap_messages: HashMap<String, u32>,
    /// The source range of each site, in site-number order.
    pub(crate) sites: Vec<(usize, usize)>,
    /// Absolute address of each `Program.data` string object.
    pub(crate) strings: Vec<u32>,
    pub(crate) helpers: Vec<Helper>,
    pub(crate) helper_base: u32,
    pub(crate) alloc_fn: u32,
    pub(crate) free_fn: u32,
    /// Function indices, in table order.
    pub(crate) table: Vec<u32>,
    pub(crate) statics: Vec<FuncId>,
    pub(crate) static_base: u32,
    /// The tags built without a payload, in the order of their immortal cells
    /// from `nullary_base`.
    pub(crate) nullary_base: u32,
    pub(crate) nullary: Vec<u32>,
    /// The immortal cells of records built from constants alone, each with the
    /// bytes it holds and its address.
    pub(crate) record_cells: Vec<(Vec<u8>, u32)>,
    pub(crate) indirect: bool,
    /// The bound on nested calls, when the profile has one.
    pub(crate) call_depth: Option<CallDepth>,
    pub(crate) drop_loop_fn: Option<u32>,
    /// Static data sits wherever the module's start function copied it, so
    /// its addresses are offsets from a global.
    pub(crate) hosted: bool,
    pub(crate) counting: Counting,
}

pub(crate) fn intern<T: PartialEq>(items: &mut Vec<T>, item: T) -> usize {
    items.iter().position(|i| *i == item).unwrap_or_else(|| {
        items.push(item);
        items.len() - 1
    })
}

impl Shared<'_> {
    pub(crate) fn helper(&mut self, helper: Helper) -> u32 {
        self.helper_base + intern(&mut self.helpers, helper) as u32
    }

    pub(crate) fn table_slot(&mut self, func_index: u32) -> u32 {
        intern(&mut self.table, func_index) as u32
    }

    pub(crate) fn noop_slot(&mut self) -> u32 {
        let noop = self.helper(Helper::Noop);
        self.table_slot(noop)
    }

    /// Pushes the address of the static datum at `address`.
    pub(crate) fn push_data_address(&self, address: u32, out: &mut Code) {
        if self.hosted {
            out.extend([
                Instruction::GlobalGet(DATA_BASE_GLOBAL),
                Instruction::I32Const((address - DATA_BASE) as i32),
                Instruction::I32Add,
            ]);
        } else {
            out.push(Instruction::I32Const(address as i32));
        }
    }

    pub(crate) fn record_cell(&self, bytes: &[u8]) -> Option<u32> {
        let cell = self.record_cells.iter().find(|(cell, _)| cell == bytes);
        cell.map(|&(_, address)| address)
    }

    pub(crate) fn nullary_cell(&self, tag: u32) -> Result<u32, EmitError> {
        let index = self.nullary.iter().position(|t| *t == tag);
        let index = index.ok_or(EmitError::Malformed("unscanned nullary tag"))?;
        Ok(self.nullary_base + index as u32 * layout::object_size(layout::PAYLOAD, 0))
    }

    pub(crate) fn static_closure(&mut self, f: FuncId) -> u32 {
        let index = intern(&mut self.statics, f);
        self.helper(Helper::Noop);
        self.static_base + index as u32 * layout::STATIC_CLOSURE
    }

    pub(crate) fn closure_type(&mut self, sig: SigId) -> Result<(u32, MTy), EmitError> {
        let sig = self
            .program
            .sigs
            .get(sig.0 as usize)
            .ok_or(EmitError::Malformed("unknown signature"))?;
        let mut params = vec![ValType::I32];
        let profile = self.program.profile;
        params.extend(val_types(profile, sig.params.iter().copied()));
        self.indirect = true;
        Ok((
            self.types.intern(params, val_types(profile, [sig.ret])),
            sig.ret,
        ))
    }

    /// The type of a drop function: `(object, pending) -> pending`.
    pub(crate) fn drop_type(&mut self) -> u32 {
        self.types
            .intern(vec![ValType::I32, ValType::I32], vec![ValType::I32])
    }

    /// The funcref-table slot of the drop function for objects of `kind`; a
    /// closure carries its own, so it has none.
    pub(crate) fn dropper_slot(&mut self, kind: HeapKind) -> Option<u32> {
        let helper = match kind {
            HeapKind::Closure(_) => return None,
            HeapKind::Record(l) => Helper::RecordDrop(l),
            HeapKind::Variant(l) | HeapKind::List(l) => Helper::VariantDrop(l),
            HeapKind::Str => Helper::Noop,
            HeapKind::Handle(drop) => Helper::HandleDrop(drop),
        };
        let function = self.helper(helper);
        Some(self.table_slot(function))
    }
}

/// The messages `Expr::StrSlice` traps with, in the order `slices::Runtime` takes them.
const SLICE_TRAPS: [&str; 4] = [
    SLICE_NEGATIVE_COUNT,
    SLICE_BEFORE_START,
    SLICE_PAST_END,
    SLICE_CUTS_CHARACTER,
];

/// What the program's code needs the module to carry, found before lowering
/// because it fixes the function and data layout.
#[derive(Default)]
pub(crate) struct Uses {
    /// Some `Drop` exists, so the module needs the `drop_loop` runtime.
    pub(crate) drops: bool,
    /// Some `Unpack` exists, which needs `drop_loop` when other threads hold cells.
    pub(crate) unpacks: bool,
    /// Some `Write` exists, so the module imports the host's `write_*`.
    pub(crate) writes: bool,
    /// Some `Frame` exists, so the module imports the host's `scene.frame`.
    pub(crate) frames: bool,
    /// Tags built without a payload, each served by one immortal cell.
    pub(crate) nullary: Vec<u32>,
    /// The cell of each distinct record built from constants alone: such a
    /// record is one immortal object in the data section, not an allocation.
    pub(crate) records: Vec<Vec<u8>>,
    /// Each distinct `Trap` message, so the module imports `goat.trap`.
    pub(crate) traps: Vec<String>,
    /// Some `TrapText` exists, which imports `goat.trap` with no message of its own.
    pub(crate) text_traps: bool,
    /// Each distinct `Site` range, numbered from 1 in this order.
    pub(crate) sites: Vec<(usize, usize)>,
}

impl Uses {
    pub(crate) fn calls_trap(&self) -> bool {
        self.text_traps || !self.traps.is_empty()
    }

    pub(crate) fn scan(&mut self, program: &Program, root: &Expr) {
        root.for_each_node(&mut |e| match e {
            Expr::Drop(_) | Expr::ReuseRecord(..) | Expr::TakeFields(..) | Expr::SetField(..) => {
                self.drops = true;
            }
            Expr::Unpack(..) => self.unpacks = true,
            Expr::Write(_) => self.writes = true,
            Expr::Frame(_) => {
                self.frames = true;
                self.note_trap(goat_mir::frame::TOO_BIG);
            }
            Expr::Trap(message) => self.note_trap(message),
            Expr::TrapText(_) => self.text_traps = true,
            Expr::BinInt(op, ..) => {
                self.note_trap(INT_OVERFLOW);
                if matches!(op, IntOp::Div | IntOp::FloorDiv | IntOp::Mod) {
                    self.note_trap(DIVISION_BY_ZERO);
                }
            }
            Expr::FloatFn(FloatFn::Truncate, _) => self.note_trap(NOT_A_WHOLE_NUMBER),
            Expr::StrByte(..) | Expr::StrChar(..) => self.note_trap(BYTE_OUT_OF_RANGE),
            Expr::StrSlice(..) => {
                for message in SLICE_TRAPS {
                    self.note_trap(message);
                }
            }
            Expr::Site(start, end) => self.note_site(*start, *end),
            Expr::AllocVariant(_, tag, fields) if fields.is_empty() => {
                if let Err(at) = self.nullary.binary_search(tag) {
                    self.nullary.insert(at, *tag);
                }
            }
            Expr::AllocRecord(l, fields) => {
                if let Some(bytes) = constant_record(program, *l, fields) {
                    intern(&mut self.records, bytes);
                }
            }
            _ => {}
        });
    }

    #[inline(never)]
    pub(crate) fn note_trap(&mut self, message: &str) {
        intern(&mut self.traps, message.to_string());
    }

    #[inline(never)]
    pub(crate) fn note_site(&mut self, start: usize, end: usize) {
        intern(&mut self.sites, (start, end));
    }
}

/// A drop function releases the references an object holds and returns the
/// pending list: a child whose count reaches zero is pushed rather than
/// dropped, so no drop function recurses. See `drop_loop`.
pub(crate) fn helper_body(shared: &mut Shared, helper: Helper) -> Result<Function, EmitError> {
    match helper {
        Helper::Fmod => return Ok(float::fmod()),
        Helper::FloorDiv => return Ok(float::floored(shared.helper(Helper::Fmod), true)),
        Helper::FloorMod => return Ok(float::floored(shared.helper(Helper::Fmod), false)),
        Helper::FrameReserve | Helper::FrameReset | Helper::FramePresent => {
            let mut too_big = Code::new();
            if let Some(&address) = shared.trap_messages.get(goat_mir::frame::TOO_BIG) {
                shared.push_data_address(address, &mut too_big);
                too_big.extend([
                    Instruction::Call(shared.trap_import),
                    Instruction::Unreachable,
                ]);
            }
            let rt = frame::Runtime {
                alloc: shared.alloc_fn,
                free: shared.free_fn,
                import: shared.frame_import,
                too_big,
            };
            return Ok(match helper {
                Helper::FrameReserve => frame::reserve(&rt),
                Helper::FrameReset => frame::reset(&rt),
                _ => frame::present(&rt),
            });
        }
        Helper::StrJoin | Helper::StrSlice => {
            let trap = |message: &str| {
                let mut code = Code::new();
                if let Some(&address) = shared.trap_messages.get(message) {
                    shared.push_data_address(address, &mut code);
                    code.extend([
                        Instruction::Call(shared.trap_import),
                        Instruction::Unreachable,
                    ]);
                }
                code
            };
            let rt = slices::Runtime {
                alloc: shared.alloc_fn,
                counting: shared.counting,
                slice_traps: SLICE_TRAPS.map(trap),
            };
            return Ok(match helper {
                Helper::StrJoin => slices::join(&rt),
                _ => slices::slice(&rt, shared.program.profile == Profile::Desktop),
            });
        }
        _ => {}
    }
    let (object, pending) = (0, 1);
    let layout_slots = |tys: &[MTy], base| -> Vec<(MTy, u32)> {
        tys.iter()
            .enumerate()
            .map(|(i, &ty)| (ty, layout::slot(base, i)))
            .collect()
    };
    let mut code = Code::new();
    match helper {
        Helper::Noop => {}
        Helper::Fmod
        | Helper::FloorDiv
        | Helper::FloorMod
        | Helper::FrameReserve
        | Helper::FrameReset
        | Helper::FramePresent
        | Helper::StrJoin
        | Helper::StrSlice => unreachable!("built above"),
        Helper::ClosureDrop(f) => {
            let env = shared.program.funcs[f.0 as usize].env.as_ref();
            let captures = env.map_or(&[][..], |e| &e.captures[..]);
            for (ty, offset) in layout_slots(captures, layout::CAPTURES) {
                push_child(shared, ty, offset, &mut code)?;
            }
        }
        Helper::RecordDrop(l) => {
            let Some(Layout::Record(fields)) = shared.program.layouts.get(l.0 as usize) else {
                return Err(EmitError::Malformed("record layout"));
            };
            for (ty, offset) in layout_slots(fields, layout::HEADER) {
                push_child(shared, ty, offset, &mut code)?;
            }
        }
        Helper::HandleDrop(drop) => {
            code.extend([
                Instruction::LocalGet(object),
                Instruction::I32Load(memarg(layout::HANDLE, 2)),
                Instruction::Call(shared.foreign_base + drop.0),
            ]);
        }
        Helper::VariantDrop(l) => {
            let Some(Layout::Variant(tags)) = shared.program.layouts.get(l.0 as usize) else {
                return Err(EmitError::Malformed("variant layout"));
            };
            let mut arms = Vec::new();
            for (&tag, fields) in tags {
                let mut arm = Code::new();
                for (ty, offset) in layout_slots(fields, layout::PAYLOAD) {
                    push_child(shared, ty, offset, &mut arm)?;
                }
                if !arm.is_empty() {
                    arms.push((tag, arm));
                }
            }
            let tag = load_tag(object);
            code.extend(branch_on_tag(tag, arms, Code::new(), BlockType::Empty));
        }
    }
    code.push(Instruction::LocalGet(pending));
    // One scratch local, past the two parameters, holds the child being released.
    Ok(assemble(Function::new([(1, ValType::I32)]), &code))
}

/// Release the field of type `ty` at `offset` of the object being dropped
/// (local 0). A pointer whose count reaches zero is pushed on the pending list
/// (local 1) instead of being dropped here: its count word, dead from now on,
/// links to the previous head, and the high bits of its `_pad` word hold the
/// table slot of its own drop function until `drop_loop` pops it.
pub(crate) fn push_child(
    shared: &mut Shared,
    ty: MTy,
    offset: u32,
    out: &mut Code,
) -> Result<(), EmitError> {
    use Instruction::*;
    let MTy::Ptr(kind) = ty else {
        return Ok(());
    };
    let (object, pending, child) = (0, 1, 2);
    out.extend([
        LocalGet(object),
        I32Load(memarg(offset, 2)),
        LocalSet(child),
    ]);
    release_and_test(shared.counting, child, out);
    out.extend([
        LocalGet(child),
        LocalGet(pending),
        rc_store(),
        LocalGet(child),
        LocalGet(child),
        I32Load(memarg(layout::CLASS, 2)),
    ]);
    match shared.dropper_slot(kind) {
        Some(slot) => {
            if slot >= 1 << (32 - DROP_SLOT_SHIFT) {
                return Err(EmitError::Unsupported(
                    Backend::Wasm,
                    "more than 2^24 table entries",
                ));
            }
            out.push(I32Const((slot << DROP_SLOT_SHIFT) as i32));
        }
        None => out.extend([
            LocalGet(child),
            I32Load(memarg(layout::DROP_FN, 2)),
            I32Const(DROP_SLOT_SHIFT as i32),
            I32Shl,
        ]),
    }
    out.extend([
        I32Or,
        I32Store(memarg(layout::CLASS, 2)),
        LocalGet(child),
        LocalSet(pending),
        End,
        End,
    ]);
    Ok(())
}

/// `_pad` keeps the allocator's size class in its low `DROP_SLOT_SHIFT` bits.
pub(crate) const DROP_SLOT_SHIFT: u32 = 8;

/// `drop_loop(object: i32, drop_fn: i32)`: tear down an object whose count just
/// reached zero, and everything that dies with it, in constant stack. Each
/// object's drop function pushes its dying children on a list threaded through
/// the dead objects themselves (see `push_child`); this loop frees the object,
/// pops the next, and repeats until the list is empty. Teardown of a
/// million-element chain therefore costs one call frame, not a million.
pub(crate) fn drop_loop(shared: &mut Shared) -> Function {
    use Instruction::*;
    let (object, drop_fn, pending) = (0, 1, 2);
    let drop_type = shared.drop_type();
    let class = memarg(layout::CLASS, 2);
    let code = [
        Block(BlockType::Empty),
        Loop(BlockType::Empty),
        LocalGet(object),
        LocalGet(pending),
        LocalGet(drop_fn),
        CallIndirect {
            type_index: drop_type,
            table_index: 0,
        },
        LocalSet(pending),
        LocalGet(object),
        Call(shared.free_fn),
        LocalGet(pending),
        I32Eqz,
        BrIf(1),
        // Pop: the dead object's count word links to the next one, and is
        // zero again once read, as `free` requires.
        LocalGet(pending),
        LocalSet(object),
        LocalGet(object),
        rc_load(),
        LocalSet(pending),
        LocalGet(object),
        I32Const(0),
        rc_store(),
        LocalGet(object),
        I32Load(class),
        I32Const(DROP_SLOT_SHIFT as i32),
        I32ShrU,
        LocalSet(drop_fn),
        LocalGet(object),
        LocalGet(object),
        I32Load(class),
        I32Const((1 << DROP_SLOT_SHIFT) - 1),
        I32And,
        I32Store(class),
        Br(0),
        End,
        End,
    ];
    assemble(Function::new([(1, ValType::I32)]), &code)
}

/// `block` leaving the value of `arms[i]`'s code, where `tag` leaves the
/// variant's tag on the stack: a `br_table` over nested blocks, arm `i`
/// outside block `i`. A tag with no arm, or one past the table, runs `default`.
pub(crate) fn branch_on_tag(
    tag: Code,
    arms: Vec<(u32, Code)>,
    default: Code,
    block: BlockType,
) -> Code {
    use Instruction::*;
    let n = arms.len() as u32;
    let mut out = vec![Block(block), Block(BlockType::Empty)];
    out.extend((0..n).map(|_| Block(BlockType::Empty)));
    out.extend(tag);
    let width = arms.iter().map(|(tag, _)| tag + 1).max().unwrap_or(0);
    let mut table = vec![n; width as usize];
    for (i, (tag, _)) in arms.iter().enumerate().rev() {
        table[*tag as usize] = i as u32;
    }
    out.push(BrTable(table.into(), n));
    for (i, (_, code)) in arms.into_iter().enumerate() {
        out.push(End);
        out.extend(code);
        out.push(Br(n - i as u32));
    }
    out.push(End);
    out.extend(default);
    out.push(End);
    out
}

pub(crate) fn load_tag(object: u32) -> Code {
    vec![
        Instruction::LocalGet(object),
        Instruction::I32Load(memarg(layout::TAG, 2)),
    ]
}

pub(crate) fn memarg(offset: u32, align: u32) -> MemArg {
    MemArg {
        offset: offset.into(),
        align,
        target: MemArgTarget::Memory(0),
        ordering: None,
    }
}

pub(crate) fn load(profile: Profile, ty: MTy, offset: u32) -> Option<Instruction<'static>> {
    match (ty, profile) {
        (MTy::Float, Profile::Desktop) => Some(Instruction::F64Load(memarg(offset, 3))),
        (MTy::Float, Profile::Embedded) => Some(Instruction::F32Load(memarg(offset, 2))),
        (MTy::Int, Profile::Desktop) => Some(Instruction::I64Load(memarg(offset, 3))),
        (MTy::Unit, _) => None,
        (MTy::Int | MTy::Bool | MTy::Ptr(_), _) => Some(Instruction::I32Load(memarg(offset, 2))),
    }
}

pub(crate) fn store(profile: Profile, ty: MTy, offset: u32) -> Option<Instruction<'static>> {
    match (ty, profile) {
        (MTy::Float, Profile::Desktop) => Some(Instruction::F64Store(memarg(offset, 3))),
        (MTy::Float, Profile::Embedded) => Some(Instruction::F32Store(memarg(offset, 2))),
        (MTy::Int, Profile::Desktop) => Some(Instruction::I64Store(memarg(offset, 3))),
        (MTy::Unit, _) => None,
        (MTy::Int | MTy::Bool | MTy::Ptr(_), _) => Some(Instruction::I32Store(memarg(offset, 2))),
    }
}

pub(crate) fn rc_load() -> Instruction<'static> {
    Instruction::I32Load(memarg(layout::RC, 2))
}

pub(crate) fn rc_store() -> Instruction<'static> {
    Instruction::I32Store(memarg(layout::RC, 2))
}

/// How a module counts references. A module whose objects other threads can reach counts with
/// wasm's atomic read-modify-write, which is sequentially consistent: a stronger order than the
/// native backend's `monotonic` retain and `release` decrement followed by an `acquire` fence
/// (ADR 0048), so the same guarantees hold, and each load of a count that another thread may be
/// changing is an atomic load. A module for the Pulley interpreter, which has no atomics, makes the
/// same three operations calls to host routines that take a mutex.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Counting {
    Plain,
    Atomic,
    Locked(LockedCalls),
}

/// The function indices of a locked module's imports ([`abi::imports::rc`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct LockedCalls {
    pub(crate) add: u32,
    pub(crate) sub: u32,
    pub(crate) load: u32,
}

impl Counting {
    /// Reads the count of the object on the stack.
    pub(crate) fn load(self) -> Instruction<'static> {
        match self {
            Counting::Plain => rc_load(),
            Counting::Atomic => Instruction::I32AtomicLoad(memarg(layout::RC, 2)),
            Counting::Locked(calls) => Instruction::Call(calls.load),
        }
    }

    /// Adds the `i32` on the stack to the count of the object below it, leaving the old count.
    /// Not for a plain module, which stores the sum itself.
    fn add(self) -> Instruction<'static> {
        match self {
            Counting::Locked(calls) => Instruction::Call(calls.add),
            _ => Instruction::I32AtomicRmwAdd(memarg(layout::RC, 2)),
        }
    }

    /// Like [`Counting::add`], subtracting.
    fn sub(self) -> Instruction<'static> {
        match self {
            Counting::Locked(calls) => Instruction::Call(calls.sub),
            _ => Instruction::I32AtomicRmwSub(memarg(layout::RC, 2)),
        }
    }
}

/// Opens an `if` that adds `delta` to the count of the object in wasm local
/// `p`, skipping immortal objects; the caller closes it. A decrement of a
/// count already at zero traps: only a freed block has `rc == 0`.
pub(crate) fn adjust_rc(
    count: Counting,
    p: u32,
    delta: Instruction<'static>,
    traps_at_zero: bool,
    out: &mut Code,
) {
    out.extend([
        Instruction::LocalGet(p),
        count.load(),
        Instruction::I32Const(IMMORTAL),
        Instruction::I32Ne,
        Instruction::If(BlockType::Empty),
    ]);
    if count != Counting::Plain {
        let adding = matches!(delta, Instruction::I32Add);
        out.extend([
            Instruction::LocalGet(p),
            Instruction::I32Const(1),
            if adding { count.add() } else { count.sub() },
        ]);
        if adding {
            out.push(Instruction::Drop);
        } else if traps_at_zero {
            out.extend([
                Instruction::I32Eqz,
                Instruction::If(BlockType::Empty),
                Instruction::Unreachable,
                Instruction::End,
            ]);
        } else {
            out.push(Instruction::Drop);
        }
        return;
    }
    if traps_at_zero {
        out.extend([
            Instruction::LocalGet(p),
            rc_load(),
            Instruction::I32Eqz,
            Instruction::If(BlockType::Empty),
            Instruction::Unreachable,
            Instruction::End,
        ]);
    }
    out.extend([
        Instruction::LocalGet(p),
        Instruction::LocalGet(p),
        rc_load(),
        Instruction::I32Const(1),
        delta,
        rc_store(),
    ]);
}

/// Opens two `if`s, which the caller closes: the object in local `p` is not immortal, and
/// dropping this reference took its count to zero. A module that counts atomically or through a
/// lock takes that from the value its decrement returned, since reading the count again could see
/// another thread's release. It cannot also trap on a count already at zero without a scratch
/// local, so a double release there wraps the count to immortal and `free`'s own check is the
/// only catch.
pub(crate) fn release_and_test(count: Counting, p: u32, out: &mut Code) {
    if count != Counting::Plain {
        out.extend([
            Instruction::LocalGet(p),
            count.load(),
            Instruction::I32Const(IMMORTAL),
            Instruction::I32Ne,
            Instruction::If(BlockType::Empty),
            Instruction::LocalGet(p),
            Instruction::I32Const(1),
            count.sub(),
            Instruction::I32Const(1),
            Instruction::I32Eq,
            Instruction::If(BlockType::Empty),
        ]);
        return;
    }
    adjust_rc(count, p, Instruction::I32Sub, true, out);
    out.extend([
        Instruction::LocalGet(p),
        rc_load(),
        Instruction::I32Eqz,
        Instruction::If(BlockType::Empty),
    ]);
}

pub(crate) fn retain(count: Counting, p: u32, out: &mut Code) {
    adjust_rc(count, p, Instruction::I32Add, false, out);
    out.push(Instruction::End);
}

/// A count that reaches zero hands the object to `drop_loop`, which releases
/// what it holds and frees it. A count already at zero is a double release and
/// traps.
pub(crate) fn release(
    shared: &mut Shared,
    p: u32,
    kind: HeapKind,
    out: &mut Code,
) -> Result<(), EmitError> {
    let drop_loop = shared
        .drop_loop_fn
        .ok_or(EmitError::Malformed("drop without a drop runtime"))?;
    let slot = shared.dropper_slot(kind);
    release_and_test(shared.counting, p, out);
    out.push(Instruction::LocalGet(p));
    match slot {
        Some(slot) => out.push(Instruction::I32Const(slot as i32)),
        None => out.extend([
            Instruction::LocalGet(p),
            Instruction::I32Load(memarg(layout::DROP_FN, 2)),
        ]),
    }
    out.extend([
        Instruction::Call(drop_loop),
        Instruction::End,
        Instruction::End,
    ]);
    Ok(())
}
