use super::*;

const RC_IMPORTS: u32 = 3;

pub(crate) fn emit_module(
    program: &Program,
    hosted: bool,
    options: EmitOptions,
) -> Result<Vec<u8>, EmitError> {
    let limits = options.limits;
    let profile = program.profile;
    let bounded = profile == Profile::Embedded;
    let threads = options.threads;
    if threads && (hosted || bounded || program.interactive.is_some()) {
        return Err(EmitError::Unsupported(
            Backend::Wasm,
            "threads outside a run-once desktop program",
        ));
    }
    let locked = options.locked_counts;
    if locked && threads {
        return Err(EmitError::Unsupported(
            Backend::Wasm,
            "locked counts with threads",
        ));
    }
    let mut uses = Uses::default();
    for func in &program.funcs {
        uses.scan(program, &func.body);
    }
    if profile == Profile::Embedded && program.foreign.iter().any(|f| f.ret == MTy::Int) {
        uses.note_trap(INT_OVERFLOW);
    }
    if bounded {
        uses.note_trap(HEAP_BUDGET_EXHAUSTED);
        uses.note_trap(STACK_OVERFLOW);
    }
    let needs_drop =
        uses.drops || (uses.unpacks && (threads || locked)) || program.interactive.is_some();
    let mut types = Types::default();
    let print_number = types.intern(vec![ValType::F64], vec![]);
    let print_bool = types.intern(vec![ValType::I32], vec![]);
    let entry_ty = types.intern(vec![], vec![]);
    let frame_ty = uses
        .frames
        .then(|| types.intern(vec![ValType::I32; 2], vec![]));

    let mut func_types = Vec::new();
    for func in &program.funcs {
        let (params, results) = func_signature(profile, func);
        func_types.push(types.intern(params, results));
    }
    func_types.push(entry_ty);
    let alloc_ty = types.intern(vec![ValType::I32], vec![ValType::I32]);
    let live_ty = types.intern(vec![], vec![ValType::I32]);
    let free_ty = types.intern(vec![ValType::I32], vec![]);
    let rc_rmw_ty = locked.then(|| types.intern(vec![ValType::I32; 2], vec![ValType::I32]));
    func_types.extend([alloc_ty, free_ty, live_ty, alloc_ty]);
    if needs_drop {
        func_types.push(types.intern(vec![ValType::I32, ValType::I32], vec![]));
    }

    let prints_string = program
        .funcs
        .get(program.entry.0 as usize)
        .is_some_and(|root| root.ret == MTy::Ptr(HeapKind::Str));
    let writes_base = PRINT_STRING + prints_string as u32;
    let frame_import = writes_base + if uses.writes { WRITE_IMPORTS } else { 0 };
    let foreign_base = frame_import + uses.frames as u32;
    let trap_import = foreign_base + program.foreign.len() as u32;
    let calls_trap = uses.calls_trap();
    let refill_import = trap_import + calls_trap as u32;
    let rc_import = refill_import + threads as u32;
    let imports = rc_import + if locked { RC_IMPORTS } else { 0 };
    let foreign_types: Vec<u32> = program
        .foreign
        .iter()
        .map(|f| {
            let params = val_types(HOST_PROFILE, f.params.iter().copied());
            types.intern(params, val_types(HOST_PROFILE, [f.ret]))
        })
        .collect();

    let mut data = Vec::new();
    let mut strings = Vec::new();
    for bytes in &program.data {
        strings.push(DATA_BASE + data.len() as u32);
        data.extend(string_object(bytes));
    }
    let mut trap_messages = HashMap::new();
    for message in &uses.traps {
        trap_messages.insert(message.clone(), DATA_BASE + data.len() as u32);
        data.extend(string_object(message.as_bytes()));
    }
    let nullary_base = DATA_BASE + data.len() as u32;
    for &tag in &uses.nullary {
        for word in [IMMORTAL as u32, 0, tag, 0] {
            data.extend(word.to_le_bytes());
        }
    }
    let mut record_cells = Vec::new();
    for bytes in uses.records {
        record_cells.push((bytes.clone(), DATA_BASE + data.len() as u32));
        data.extend(bytes);
    }
    let static_base = DATA_BASE + data.len() as u32;
    let runtime_base = imports + program.funcs.len() as u32 + 1;
    let runtime_len = allocator::FUNCTIONS + needs_drop as u32;
    let helper_base = runtime_base + runtime_len;
    let mut shared = Shared {
        program,
        types,
        imports,
        writes_base,
        frame_import,
        foreign_base,
        trap_import,
        trap_messages,
        sites: uses.sites,
        strings,
        helpers: Vec::new(),
        helper_base,
        free_fn: runtime_base + 1,
        table: Vec::new(),
        statics: Vec::new(),
        static_base,
        nullary_base,
        nullary: uses.nullary,
        record_cells,
        indirect: needs_drop,
        call_depth: bounded.then_some(CallDepth {
            limit: limits.call_depth,
            global: match program.interactive {
                Some(_) => INTERACTIVE_DEPTH_GLOBAL,
                None => DEPTH_GLOBAL,
            },
        }),
        alloc_fn: runtime_base,
        drop_loop_fn: needs_drop.then_some(runtime_base + allocator::FUNCTIONS),
        hosted,
        counting: if threads {
            Counting::Atomic
        } else if locked {
            Counting::Locked(LockedCalls {
                add: rc_import,
                sub: rc_import + 1,
                load: rc_import + 2,
            })
        } else {
            Counting::Plain
        },
    };

    let mut bodies = lower_funcs(&mut shared, program)?;
    bodies.push(entry_wrapper(program, imports)?);

    let export_bodies = match &program.interactive {
        Some(interactive) => interactive_exports(&mut shared, interactive, imports)?,
        None => Vec::new(),
    };

    let mut next_helper = 0;
    while next_helper < shared.helpers.len() {
        let helper = shared.helpers[next_helper];
        bodies.push(helper_body(&mut shared, helper)?);
        func_types.push(match helper {
            Helper::Fmod | Helper::FloorDiv | Helper::FloorMod => shared
                .types
                .intern(vec![ValType::F64; 2], vec![ValType::F64]),
            Helper::FrameReserve => shared.types.intern(vec![ValType::I64], vec![ValType::I32]),
            Helper::FrameReset | Helper::FramePresent => shared.types.intern(vec![], vec![]),
            Helper::StrJoin => shared
                .types
                .intern(vec![ValType::I32; 2], vec![ValType::I32]),
            Helper::StrSlice => {
                let int = val_types(program.profile, [MTy::Int]);
                let params = [vec![ValType::I32], int.clone(), int].concat();
                shared.types.intern(params, vec![ValType::I32])
            }
            _ => shared.drop_type(),
        });
        next_helper += 1;
    }

    let exports_base = runtime_base + runtime_len + shared.helpers.len() as u32;
    if !export_bodies.is_empty() {
        let (one, two) = (vec![ValType::I32], vec![ValType::I32; 2]);
        for (params, results) in [
            (vec![], one.clone()),
            (two.clone(), one.clone()),
            (one.clone(), vec![]),
            (one.clone(), vec![]),
            (vec![], vec![]),
            (one.clone(), one.clone()),
            (two, one.clone()),
            (one.clone(), one),
            (vec![], vec![]),
        ] {
            func_types.push(shared.types.intern(params, results));
        }
        bodies.extend(export_bodies);
    }

    if !shared.statics.is_empty() {
        let noop = shared.noop_slot();
        for f in shared.statics.clone() {
            let code = shared.table_slot(imports + f.0);
            for word in [IMMORTAL as u32, 0, noop, code] {
                data.extend(word.to_le_bytes());
            }
        }
    }
    let table = if hosted {
        DATA_BASE
    } else {
        (DATA_BASE + data.len() as u32).next_multiple_of(8)
    };
    let heap_start = table + allocator::TABLE_BYTES;
    let heap_end = heap_start.saturating_add(limits.heap_bytes);
    let free_lists = FreeList {
        table,
        alloc_fn: shared.alloc_fn,
        poison_freed: options.poison_freed,
        threads: threads.then_some(allocator::Threads { refill_import }),
        budget: bounded.then(|| allocator::Budget {
            end: heap_end,
            trap_import,
            message: shared.trap_messages[HEAP_BUDGET_EXHAUSTED],
        }),
    };
    let mut runtime = vec![
        free_lists.alloc(),
        free_lists.free(),
        free_lists.live_allocs(),
        free_lists.refill(),
    ];
    if needs_drop {
        runtime.push(drop_loop(&mut shared));
    }
    if hosted {
        func_types.push(entry_ty);
        bodies.push(load_data(shared.alloc_fn, data.len() as u32));
    }
    if threads {
        func_types.push(entry_ty);
        bodies.push(load_shared_data(data.len() as u32));
    }
    let entry_index = program.funcs.len();
    bodies.splice(entry_index + 1..entry_index + 1, runtime);

    let print_int = shared.types.intern(vec![ValType::I64], vec![]);
    let mut module = Module::new();
    module.section(&shared.types.section());

    let mut import_section = ImportSection::new();
    runtime_import(
        &mut import_section,
        RuntimeImport::PrintNumber,
        print_number,
    );
    runtime_import(&mut import_section, RuntimeImport::PrintBool, print_bool);
    runtime_import(&mut import_section, RuntimeImport::PrintInt, print_int);
    if prints_string {
        runtime_import(&mut import_section, RuntimeImport::PrintString, print_bool);
    }
    if uses.writes {
        runtime_import(
            &mut import_section,
            RuntimeImport::WriteNumber,
            print_number,
        );
        runtime_import(&mut import_section, RuntimeImport::WriteString, print_bool);
        runtime_import(&mut import_section, RuntimeImport::WriteEnd, entry_ty);
        runtime_import(&mut import_section, RuntimeImport::WriteInt, print_int);
    }
    if let Some(frame_ty) = frame_ty {
        import_section.import(
            scene_frame::MODULE,
            scene_frame::NAME,
            EntityType::Function(frame_ty),
        );
    }
    for (foreign, ty) in program.foreign.iter().zip(&foreign_types) {
        import_section.import(&foreign.module, &foreign.name, EntityType::Function(*ty));
    }
    if calls_trap {
        runtime_import(&mut import_section, RuntimeImport::Trap, print_bool);
    }
    if threads {
        import_section.import(
            abi::imports::refill::MODULE,
            abi::imports::refill::NAME,
            EntityType::Function(alloc_ty),
        );
        let pages = u64::from(heap_start.div_ceil(PAGE_BYTES)).max(1);
        import_section.import(
            "goat",
            "memory",
            MemoryType {
                minimum: pages,
                maximum: Some(SHARED_MAX_PAGES),
                shared: true,
                ..hosted_memory()
            },
        );
    }
    if let Some(rc_rmw_ty) = rc_rmw_ty {
        for name in [abi::imports::rc::ADD, abi::imports::rc::SUB] {
            import_section.import(
                abi::imports::rc::MODULE,
                name,
                EntityType::Function(rc_rmw_ty),
            );
        }
        import_section.import(
            abi::imports::rc::MODULE,
            abi::imports::rc::LOAD,
            EntityType::Function(alloc_ty),
        );
    }
    if hosted {
        import_section.import("goat", "memory", hosted_memory());
        import_section.import("goat", "heap", i32_cell());
        import_section.import("goat", "live", i32_cell());
    }
    module.section(&import_section);

    let mut functions = FunctionSection::new();
    for ty in &func_types {
        functions.function(*ty);
    }
    module.section(&functions);

    let table_len = shared.table.len() as u64;
    if shared.indirect || table_len > 0 {
        let mut tables = TableSection::new();
        tables.table(TableType {
            element_type: RefType::FUNCREF,
            table64: false,
            minimum: table_len,
            maximum: Some(table_len),
            shared: false,
        });
        module.section(&tables);
    }

    if !hosted && !threads {
        let mut memory = MemorySection::new();
        let pages = u64::from(if bounded { heap_end } else { heap_start }.div_ceil(PAGE_BYTES));
        memory.memory(MemoryType {
            minimum: pages.max(1),
            maximum: bounded.then_some(pages.max(1)),
            ..hosted_memory()
        });
        module.section(&memory);
    }

    let mut globals = GlobalSection::new();
    let allocator_globals: &[i32] = if hosted { &[] } else { &[heap_start as i32, 0] };
    let first_table = [table as i32];
    // An interactive module's globals run on through `DATA_BASE_GLOBAL`
    // (unused unless hosted) to the three of the frame buffer.
    let site_and_closure_globals = match (&program.interactive, bounded) {
        (Some(_), true) => 10,
        (Some(_), false) => 9,
        (None, true) => 2,
        (None, false) => 1,
    };
    let site_globals = std::iter::repeat_n(0, site_and_closure_globals);
    let table_global = if threads { &first_table[..] } else { &[] };
    for init in allocator_globals
        .iter()
        .copied()
        .chain(site_globals)
        .chain(table_global.iter().copied())
    {
        globals.global(i32_cell(), &ConstExpr::i32_const(init));
    }
    module.section(&globals);

    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    if program.interactive.is_none() {
        exports.export(
            "goat_entry",
            ExportKind::Func,
            imports + program.funcs.len() as u32,
        );
    }
    exports.export("goat_site", ExportKind::Global, SITE_GLOBAL);
    if threads {
        exports.export(
            abi::imports::threads::TABLE,
            ExportKind::Global,
            allocator::TABLE_GLOBAL,
        );
        exports.export(
            abi::imports::threads::LOAD_DATA,
            ExportKind::Func,
            imports + bodies.len() as u32 - 1,
        );
    }
    if let Some(main) = program.task_main {
        exports.export(
            abi::imports::threads::TASK_MAIN,
            ExportKind::Func,
            imports + main.0,
        );
    }
    exports.export("goat_alloc", ExportKind::Func, shared.alloc_fn);
    exports.export("goat_live_allocs", ExportKind::Func, shared.alloc_fn + 2);
    if let Some(interactive) = &program.interactive {
        for (name, index) in INTERACTIVE_EXPORTS.iter().zip(exports_base..) {
            exports.export(name, ExportKind::Func, index);
        }
        for event in &interactive.events {
            let name = format!("goat_event_{}", event.label);
            exports.export(&name, ExportKind::Func, imports + event.func.0);
        }
    }
    module.section(&exports);

    if hosted {
        let start = imports + bodies.len() as u32 - 1;
        module.section(&StartSection {
            function_index: start,
        });
    }

    if table_len > 0 {
        let mut elements = ElementSection::new();
        elements.active(
            Some(0),
            &ConstExpr::i32_const(0),
            Elements::Functions(shared.table.clone().into()),
        );
        module.section(&elements);
    }

    if hosted || threads {
        module.section(&DataCountSection { count: 1 });
    }

    let mut code = CodeSection::new();
    for body in &bodies {
        code.function(body);
    }
    module.section(&code);

    let mut segments = DataSection::new();
    if hosted || threads {
        segments.passive(data);
    } else {
        segments.active(0, &ConstExpr::i32_const(DATA_BASE as i32), data);
    }
    module.section(&segments);

    if !shared.sites.is_empty() {
        let table: Vec<u8> = abi::sites::encode(&shared.sites).collect();
        module.section(&CustomSection {
            name: abi::sites::SECTION.into(),
            data: table.into(),
        });
    }

    Ok(module.finish())
}

fn runtime_import(section: &mut ImportSection, import: RuntimeImport, ty: u32) {
    section.import(
        abi::imports::MODULE,
        import.name(),
        EntityType::Function(ty),
    );
}

/// A reloadable module's start function: it takes a block from the shared
/// allocator for its static data, hands the block's count back (the data is
/// immortal, not a live object), and copies the data in.
pub(crate) fn load_data(alloc_fn: u32, len: u32) -> Function {
    use Instruction::*;
    let live = allocator::LIVE_GLOBAL;
    let code = [
        I32Const((layout::HEADER + len) as i32),
        Call(alloc_fn),
        GlobalGet(live),
        I32Const(1),
        I32Sub,
        GlobalSet(live),
        I32Const(layout::HEADER as i32),
        I32Add,
        GlobalSet(DATA_BASE_GLOBAL),
        GlobalGet(DATA_BASE_GLOBAL),
        I32Const(0),
        I32Const(len as i32),
        MemoryInit {
            mem: 0,
            data_index: 0,
        },
        DataDrop(0),
    ];
    assemble(Function::new([]), &code)
}

/// A threaded module's `goat_load_data`: copies the static data into the shared memory, once,
/// from the host's first instance.
pub(crate) fn load_shared_data(len: u32) -> Function {
    use Instruction::*;
    let code = [
        I32Const(DATA_BASE as i32),
        I32Const(0),
        I32Const(len as i32),
        MemoryInit {
            mem: 0,
            data_index: 0,
        },
        DataDrop(0),
    ];
    assemble(Function::new([]), &code)
}

/// Appends `code` and the closing `End` to `f`.
pub(crate) fn assemble(mut f: Function, code: &[Instruction]) -> Function {
    for instr in code {
        f.instruction(instr);
    }
    f.instruction(&Instruction::End);
    f
}

/// The exports an interactive program adds, in the order `interactive_exports`
/// builds their bodies.
pub(crate) const INTERACTIVE_EXPORTS: [&str; 9] = [
    "goat_setup",
    "goat_update",
    "goat_draw",
    "goat_release_model",
    "goat_shutdown",
    "goat_snapshot",
    "goat_refresh",
    "goat_reason_part",
    "goat_free_static",
];

/// The host-facing functions of an interactive program (ADR 0015). The host
/// owns the model (count 1 from `goat_setup`); `goat_update` consumes it and
/// the event, `goat_draw` keeps the host's reference, and the stored closures
/// stay owned by the module's globals until `goat_shutdown`.
pub(crate) fn interactive_exports(
    shared: &mut Shared,
    interactive: &Interactive,
    imports: u32,
) -> Result<Vec<Function>, EmitError> {
    let program = shared.program;
    let func = |id: FuncId| {
        program
            .funcs
            .get(id.0 as usize)
            .ok_or(EmitError::UnknownFunc(id))
    };
    let kind = |ty: Option<&(Local, MTy)>| match ty {
        Some((_, MTy::Ptr(kind))) => Ok(*kind),
        _ => Err(EmitError::Malformed("interactive entry takes no pointer")),
    };
    let root = func(program.entry)?;
    let (update, draw) = (func(interactive.update)?, func(interactive.draw)?);
    let root_kind = match root.ret {
        MTy::Ptr(kind) => kind,
        _ => return Err(EmitError::Malformed("interactive root is not a record")),
    };
    let (update_kind, model_kind) = (kind(update.params.first())?, kind(update.params.get(1))?);
    let draw_kind = kind(draw.params.first())?;
    let sites_kind = match program.layouts.get(match root_kind {
        HeapKind::Record(l) => l.0 as usize,
        _ => return Err(EmitError::Malformed("interactive root is not a record")),
    }) {
        Some(Layout::Record(fields)) => match fields.get(interactive.sites_slot) {
            Some(MTy::Ptr(kind)) => *kind,
            _ => return Err(EmitError::Malformed("interactive root has no sites")),
        },
        _ => return Err(EmitError::Malformed("interactive root is not a record")),
    };
    let node_kind = interactive
        .reload
        .as_ref()
        .map(|reload| HeapKind::Variant(reload.node));

    let mut setup = Code::new();
    setup.extend([
        Instruction::Call(imports + program.entry.0),
        Instruction::LocalSet(0),
    ]);
    for (slot, local) in [
        (interactive.draw_slot, 1),
        (interactive.init_slot, 2),
        (interactive.update_slot, 3),
        (interactive.sites_slot, 4),
    ] {
        setup.extend([
            Instruction::LocalGet(0),
            Instruction::I32Load(memarg(layout::slot(layout::HEADER, slot), 2)),
            Instruction::LocalSet(local),
        ]);
        retain(shared.counting, local, &mut setup);
    }
    release(shared, 0, root_kind, &mut setup)?;
    setup.extend([
        Instruction::LocalGet(1),
        Instruction::GlobalSet(DRAW_GLOBAL),
        Instruction::LocalGet(3),
        Instruction::GlobalSet(UPDATE_GLOBAL),
        Instruction::LocalGet(4),
        Instruction::GlobalSet(SITES_GLOBAL),
        Instruction::LocalGet(2),
    ]);

    let mut update_code = Code::new();
    update_code.extend([
        Instruction::GlobalGet(UPDATE_GLOBAL),
        Instruction::LocalSet(2),
    ]);
    retain(shared.counting, 2, &mut update_code);
    update_code.extend([
        Instruction::LocalGet(2),
        Instruction::LocalGet(0),
        Instruction::LocalGet(1),
        Instruction::Call(imports + interactive.update.0),
    ]);

    let mut draw_code = Code::new();
    retain(shared.counting, 0, &mut draw_code);
    draw_code.extend([
        Instruction::GlobalGet(DRAW_GLOBAL),
        Instruction::LocalSet(1),
    ]);
    retain(shared.counting, 1, &mut draw_code);
    draw_code.extend([
        Instruction::LocalGet(1),
        Instruction::LocalGet(0),
        Instruction::Call(imports + interactive.draw.0),
    ]);

    let mut release_code = Code::new();
    release(shared, 0, model_kind, &mut release_code)?;

    let mut shutdown = Code::new();
    for (global, kind) in [
        (UPDATE_GLOBAL, update_kind),
        (DRAW_GLOBAL, draw_kind),
        (SITES_GLOBAL, sites_kind),
    ] {
        release_global(shared, global, kind, &mut shutdown)?;
    }
    if let Some(kind) = node_kind {
        release_global(shared, REASON_GLOBAL, kind, &mut shutdown)?;
    }

    let [snapshot, refresh, part] = match &interactive.reload {
        Some(reload) => reload_bodies(shared, reload, imports)?,
        // A board keeps the program it started with, so nothing calls these.
        None => std::array::from_fn(|_| vec![Instruction::Unreachable]),
    };

    // Frees the block this module copied its strings, nullary cells and static
    // closures into. Once a refresh has rebuilt the model nothing points there.
    let mut free_static = Code::new();
    if shared.hosted {
        free_static.extend([
            Instruction::GlobalGet(DATA_BASE_GLOBAL),
            Instruction::I32Const(layout::HEADER as i32),
            Instruction::I32Sub,
            Instruction::LocalSet(0),
            Instruction::LocalGet(0),
            Instruction::I32Const(0),
            Instruction::I32Store(memarg(layout::RC, 2)),
            Instruction::GlobalGet(allocator::LIVE_GLOBAL),
            Instruction::I32Const(1),
            Instruction::I32Add,
            Instruction::GlobalSet(allocator::LIVE_GLOBAL),
            Instruction::LocalGet(0),
            Instruction::Call(shared.free_fn),
            Instruction::I32Const(0),
            Instruction::GlobalSet(DATA_BASE_GLOBAL),
        ]);
    }

    Ok([
        (5, setup),
        (1, update_code),
        (1, draw_code),
        (0, release_code),
        (1, shutdown),
        (0, snapshot),
        (5, refresh),
        (3, part),
        (1, free_static),
    ]
    .into_iter()
    .map(|(locals, code)| assemble(Function::new([(locals, ValType::I32)]), &code))
    .collect())
}

/// The bodies of `goat_snapshot`, `goat_refresh` and `goat_reason_part`.
fn reload_bodies(
    shared: &mut Shared,
    reload: &Reload,
    imports: u32,
) -> Result<[Code; 3], EmitError> {
    let outcome_kind = HeapKind::Variant(reload.outcome);

    // Consumes the model (ADR 0035): the snapshot takes it apart as it goes,
    // so the host must not release it afterwards.
    let mut snapshot = Code::new();
    snapshot.extend([
        Instruction::LocalGet(0),
        Instruction::Call(imports + reload.snapshot.0),
    ]);

    // Borrows `image` no more than it must: the rebuilt model shares what it
    // can, and the host keeps its own `fresh` for a reset.
    let mut refresh = Code::new();
    retain(shared.counting, 1, &mut refresh);
    refresh.extend([
        Instruction::GlobalGet(SITES_GLOBAL),
        Instruction::LocalSet(2),
    ]);
    retain(shared.counting, 2, &mut refresh);
    refresh.extend([
        Instruction::LocalGet(0),
        Instruction::LocalGet(1),
        Instruction::LocalGet(2),
        Instruction::Call(imports + reload.refresh.0),
        Instruction::LocalSet(3),
        Instruction::LocalGet(3),
        Instruction::I32Load(memarg(layout::TAG, 2)),
        Instruction::I32Eqz,
        Instruction::If(BlockType::Result(ValType::I32)),
        Instruction::LocalGet(3),
        Instruction::I32Load(memarg(layout::slot(layout::PAYLOAD, 0), 2)),
        Instruction::LocalSet(4),
    ]);
    retain(shared.counting, 4, &mut refresh);
    release(shared, 3, outcome_kind, &mut refresh)?;
    refresh.extend([Instruction::LocalGet(4), Instruction::Else]);
    release_global(
        shared,
        REASON_GLOBAL,
        HeapKind::Variant(reload.node),
        &mut refresh,
    )?;
    refresh.extend([
        Instruction::LocalGet(3),
        Instruction::I32Load(memarg(layout::slot(layout::PAYLOAD, 0), 2)),
        Instruction::LocalSet(4),
    ]);
    retain(shared.counting, 4, &mut refresh);
    refresh.extend([
        Instruction::LocalGet(4),
        Instruction::GlobalSet(REASON_GLOBAL),
    ]);
    release(shared, 3, outcome_kind, &mut refresh)?;
    refresh.extend([Instruction::I32Const(0), Instruction::End]);

    // The `index`th part of the last failed refresh's reason, valid until the
    // next refresh: the reason holds it.
    let mut part = Code::new();
    let wide = shared.program.profile == Profile::Desktop;
    part.extend([
        Instruction::GlobalGet(REASON_GLOBAL),
        Instruction::LocalSet(1),
        Instruction::LocalGet(1),
        Instruction::If(BlockType::Result(ValType::I32)),
    ]);
    retain(shared.counting, 1, &mut part);
    part.push(Instruction::LocalGet(1));
    part.push(Instruction::LocalGet(0));
    if wide {
        part.push(Instruction::I64ExtendI32U);
    }
    part.extend([
        Instruction::Call(imports + reload.part.0),
        Instruction::LocalSet(2),
    ]);
    release(shared, 2, HeapKind::Str, &mut part)?;
    part.extend([
        Instruction::LocalGet(2),
        Instruction::Else,
        Instruction::I32Const(0),
        Instruction::End,
    ]);

    Ok([snapshot, refresh, part])
}

/// Releases the reference a module global holds, if it holds one, and clears it.
pub(crate) fn release_global(
    shared: &mut Shared,
    global: u32,
    kind: HeapKind,
    out: &mut Code,
) -> Result<(), EmitError> {
    out.extend([
        Instruction::GlobalGet(global),
        Instruction::LocalSet(0),
        Instruction::LocalGet(0),
        Instruction::If(BlockType::Empty),
    ]);
    release(shared, 0, kind, out)?;
    out.extend([
        Instruction::End,
        Instruction::I32Const(0),
        Instruction::GlobalSet(global),
    ]);
    Ok(())
}

/// The immortal cell of a record whose fields are all constants, or `None`
/// when some field is computed or does not fit a slot. Records are immutable
/// and a reuse overwrites only a cell whose count is 1, so one cell can stand
/// for every evaluation of the literal.
pub(crate) fn constant_record(program: &Program, l: LayoutId, fields: &[Expr]) -> Option<Vec<u8>> {
    let Some(Layout::Record(types)) = program.layouts.get(l.0 as usize) else {
        return None;
    };
    if types.len() != fields.len() {
        return None;
    }
    let mut cell = vec![0; layout::object_size(layout::HEADER, fields.len()) as usize];
    cell[layout::RC as usize..][..4].copy_from_slice(&IMMORTAL.to_le_bytes());
    for (i, (ty, field)) in types.iter().zip(fields).enumerate() {
        let Expr::Const(value) = field else {
            return None;
        };
        let at = layout::slot(layout::HEADER, i) as usize;
        let word: &[u8] = match (*ty, *value, program.profile) {
            (MTy::Float, Const::Float(x), Profile::Desktop) => &x.to_le_bytes(),
            (MTy::Float, Const::Float(x), Profile::Embedded) => &(x as f32).to_le_bytes(),
            (MTy::Int, Const::Int(n), Profile::Desktop) => &n.to_le_bytes(),
            (MTy::Int, Const::Int(n), Profile::Embedded) => &i32::try_from(n).ok()?.to_le_bytes(),
            (MTy::Bool, Const::Bool(b), _) => &(b as i32).to_le_bytes(),
            (MTy::Unit, Const::Unit, _) => &[],
            _ => return None,
        };
        cell[at..][..word.len()].copy_from_slice(word);
    }
    Some(cell)
}

/// An immortal string: the count never reaches zero, so it is never freed.
pub(crate) fn string_object(bytes: &[u8]) -> Vec<u8> {
    let start = layout::STR_BYTES as usize;
    let mut object = vec![0; (start + bytes.len()).next_multiple_of(8)];
    let mut put =
        |offset: u32, word: &[u8]| object[offset as usize..][..word.len()].copy_from_slice(word);
    put(layout::RC, &IMMORTAL.to_le_bytes());
    put(layout::STR_LEN, &(bytes.len() as u32).to_le_bytes());
    put(layout::STR_BYTES, bytes);
    object
}

/// A closure body takes its environment as an extra leading `i32` parameter.
pub(crate) fn func_signature(profile: Profile, func: &Func) -> (Vec<ValType>, Vec<ValType>) {
    let mut params = Vec::new();
    if func.env.is_some() {
        params.push(ValType::I32);
    }
    params.extend(val_types(profile, func.params.iter().map(|&(_, ty)| ty)));
    (params, val_types(profile, [func.ret]))
}

#[derive(Default)]
pub(crate) struct Types(Vec<(Vec<ValType>, Vec<ValType>)>);

impl Types {
    pub(crate) fn intern(&mut self, params: Vec<ValType>, results: Vec<ValType>) -> u32 {
        let sig = (params, results);
        let index = self.0.iter().position(|s| *s == sig).unwrap_or_else(|| {
            self.0.push(sig);
            self.0.len() - 1
        });
        index as u32
    }

    pub(crate) fn section(&self) -> TypeSection {
        let mut section = TypeSection::new();
        for (params, results) in &self.0 {
            section
                .ty()
                .function(params.iter().copied(), results.iter().copied());
        }
        section
    }
}

pub(crate) fn entry_wrapper(program: &Program, imports: u32) -> Result<Function, EmitError> {
    let root = program
        .funcs
        .get(program.entry.0 as usize)
        .ok_or(EmitError::UnknownFunc(program.entry))?;
    if !root.params.is_empty() {
        return Err(EmitError::Malformed("entry function takes parameters"));
    }
    let mut f = Function::new([]);
    if program.interactive.is_some() {
        f.instruction(&Instruction::End);
        return Ok(f);
    }
    f.instruction(&Instruction::Call(imports + program.entry.0));
    match root.ret {
        MTy::Float => {
            if let Some(widen) = to_print_number(program.profile) {
                f.instruction(&widen);
            }
            f.instruction(&Instruction::Call(PRINT_NUMBER));
        }
        MTy::Int => {
            if let Some(widen) = to_print_int(program.profile) {
                f.instruction(&widen);
            }
            f.instruction(&Instruction::Call(PRINT_INT));
        }
        MTy::Bool => {
            f.instruction(&Instruction::Call(PRINT_BOOL));
        }
        MTy::Unit => {}
        MTy::Ptr(HeapKind::Str) => {
            f.instruction(&Instruction::Call(PRINT_STRING));
        }
        MTy::Ptr(_) => return Err(EmitError::Unsupported(Backend::Wasm, "heap-valued root")),
    }
    f.instruction(&Instruction::End);
    Ok(f)
}

/// Widens the `Float` on the stack to the `f64` `print_number` takes.
pub(crate) fn to_print_number(profile: Profile) -> Option<Instruction<'static>> {
    match profile {
        Profile::Embedded => Some(Instruction::F64PromoteF32),
        Profile::Desktop => None,
    }
}

/// Widens the `Int` on the stack to the `i64` `print_int` takes, so every
/// digit reaches the host.
pub(crate) fn to_print_int(profile: Profile) -> Option<Instruction<'static>> {
    match profile {
        Profile::Embedded => Some(Instruction::I64ExtendI32S),
        Profile::Desktop => None,
    }
}

/// Every function's body. Of several too big to load, the first in the source is reported.
fn lower_funcs(shared: &mut Shared, program: &Program) -> Result<Vec<Function>, EmitError> {
    let mut bodies = Vec::new();
    let mut too_big: Option<EmitError> = None;
    for (id, func) in program.funcs.iter().enumerate() {
        match lower_func(shared, func) {
            Ok(body) => bodies.push(body),
            Err(EmitError::TooBig(why, _)) => {
                let origin = program.origins.get(&FuncId(id as u32)).copied();
                let found = EmitError::TooBig(why, origin);
                let rank = |e: &EmitError| (e.site().is_none(), e.site());
                if too_big
                    .as_ref()
                    .is_none_or(|have| rank(&found) < rank(have))
                {
                    too_big = Some(found);
                }
            }
            Err(other) => return Err(other),
        }
    }
    too_big.map_or(Ok(bodies), Err)
}
