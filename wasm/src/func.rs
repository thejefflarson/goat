use super::*;

/// The most bytes of locals and code an engine loads in one function
/// (wasmparser's `MAX_WASM_FUNCTION_SIZE`; V8 and JavaScriptCore agree).
const MAX_BODY_BYTES: usize = 7_654_321;

pub(crate) fn lower_func(shared: &mut Shared, func: &Func) -> Result<Function, EmitError> {
    let mut cx = FuncCx {
        program: shared.program,
        shared,
        scope: HashMap::new(),
        next_local: 0,
        declared: Vec::new(),
        env: None,
    };
    if let Some(env) = &func.env {
        let index = cx.bind(env.local, MTy::Ptr(HeapKind::Closure(env.sig)));
        cx.env = index.map(|i| (i, env.captures.clone()));
    }
    for &(local, ty) in &func.params {
        cx.bind(local, ty);
    }
    cx.declared.clear();
    let params = cx.next_local;
    let mut code = Code::new();
    cx.lower(&func.body, &mut code)?;
    let slots = locals::share(params, &cx.declared, &mut code)?;
    let function = assemble(Function::new_with_locals_types(slots), &code);
    if function.byte_len() > MAX_BODY_BYTES {
        return Err(EmitError::Unsupported(
            Backend::Wasm,
            "a function or top level too long to load (over 7654321 bytes of code): \
             move parts of it into smaller functions",
        ));
    }
    Ok(function)
}

pub(crate) struct FuncCx<'a, 'p> {
    pub(crate) program: &'p Program,
    pub(crate) shared: &'a mut Shared<'p>,
    pub(crate) scope: HashMap<Local, (Option<u32>, MTy)>,
    pub(crate) next_local: u32,
    /// Wasm locals beyond the parameters; parameters are declared by the signature.
    pub(crate) declared: Vec<ValType>,
    /// The wasm local holding `env`, and the types of its captures.
    pub(crate) env: Option<(u32, Vec<MTy>)>,
}

pub(crate) type Temps = Option<Vec<Option<u32>>>;

pub(crate) fn expect_operand(found: Ty, want: MTy) -> Result<(), EmitError> {
    match found {
        Some(ty) if ty != want => Err(EmitError::Malformed("operand type")),
        _ => Ok(()),
    }
}

struct Slot {
    ptr: u32,
    ty: MTy,
    offset: u32,
}

impl<'p> FuncCx<'_, 'p> {
    pub(crate) fn scratch(&mut self, vt: ValType) -> u32 {
        let index = self.next_local;
        self.next_local += 1;
        self.declared.push(vt);
        index
    }

    pub(crate) fn bind(&mut self, local: Local, ty: MTy) -> Option<u32> {
        let index = val_type(self.program.profile, ty).map(|vt| self.scratch(vt));
        self.scope.insert(local, (index, ty));
        index
    }

    pub(crate) fn block_type(&self, ty: Ty) -> BlockType {
        match ty.and_then(|ty| val_type(self.program.profile, ty)) {
            Some(vt) => BlockType::Result(vt),
            None => BlockType::Empty,
        }
    }

    pub(crate) fn record_fields(&self, l: LayoutId, count: usize) -> Result<&'p [MTy], EmitError> {
        match self.program.layouts.get(l.0 as usize) {
            Some(Layout::Record(types)) if types.len() == count => Ok(types),
            Some(Layout::Record(_)) => Err(EmitError::Malformed("record field count")),
            _ => Err(EmitError::Malformed("record layout")),
        }
    }

    pub(crate) fn pointer(&self, local: Local) -> Result<(u32, HeapKind), EmitError> {
        match self.scope.get(&local) {
            Some(&(Some(index), MTy::Ptr(kind))) => Ok((index, kind)),
            Some(_) => Err(EmitError::Malformed("expected a pointer")),
            None => Err(EmitError::UnboundLocal(local)),
        }
    }

    /// Lowers each operand into a wasm local so a later allocation cannot interleave with them.
    pub(crate) fn evaluate(&mut self, exprs: &[Expr], out: &mut Code) -> Result<Temps, EmitError> {
        let mut temps = Vec::new();
        for expr in exprs {
            let Some(ty) = self.lower(expr, out)? else {
                return Ok(None);
            };
            let temp = val_type(self.program.profile, ty).map(|vt| self.scratch(vt));
            if let Some(temp) = temp {
                out.push(Instruction::LocalSet(temp));
            }
            temps.push(temp);
        }
        Ok(Some(temps))
    }

    /// Allocates an object with `rc = 1` and returns the local holding it.
    pub(crate) fn allocate(&mut self, size: u32, out: &mut Code) -> u32 {
        let ptr = self.scratch(ValType::I32);
        out.extend([
            Instruction::I32Const(size as i32),
            Instruction::Call(self.shared.alloc_fn),
            Instruction::LocalSet(ptr),
        ]);
        ptr
    }

    pub(crate) fn fill(&self, ptr: u32, slots: &[(MTy, Option<u32>)], base: u32, out: &mut Code) {
        for (i, &(ty, temp)) in slots.iter().enumerate() {
            let store = store(self.program.profile, ty, layout::slot(base, i));
            if let (Some(temp), Some(store)) = (temp, store) {
                out.extend([
                    Instruction::LocalGet(ptr),
                    Instruction::LocalGet(temp),
                    store,
                ]);
            }
        }
    }

    /// Where the value a `Field` or `Payload` node reads is held.
    fn slot_of(&mut self, e: &Expr) -> Result<Slot, EmitError> {
        match e {
            Expr::Field(x, i) => {
                let (ptr, kind) = self.pointer(*x)?;
                let HeapKind::Record(l) = kind else {
                    return Err(EmitError::Malformed("field of a non-record"));
                };
                let Some(Layout::Record(types)) = self.program.layouts.get(l.0 as usize) else {
                    return Err(EmitError::Malformed("record layout"));
                };
                let ty = *types.get(*i).ok_or(EmitError::Malformed("field index"))?;
                let offset = layout::slot(layout::HEADER, *i);
                Ok(Slot { ptr, ty, offset })
            }
            Expr::Payload(x, tag, i) => {
                let (ptr, kind) = self.pointer(*x)?;
                let (HeapKind::Variant(l) | HeapKind::List(l)) = kind else {
                    return Err(EmitError::Malformed("payload of a non-variant"));
                };
                let ty = *self
                    .payload_types(l, *tag)?
                    .get(*i)
                    .ok_or(EmitError::Malformed("payload index"))?;
                let offset = layout::slot(layout::PAYLOAD, *i);
                Ok(Slot { ptr, ty, offset })
            }
            _ => Err(EmitError::Malformed("peek of no load")),
        }
    }

    /// Loads a slot, leaving a fresh owned reference when it holds a pointer.
    pub(crate) fn load_slot(&mut self, ptr: u32, ty: MTy, offset: u32, out: &mut Code) {
        let Some(load) = load(self.program.profile, ty, offset) else {
            return;
        };
        out.extend([Instruction::LocalGet(ptr), load]);
        if ty.is_ptr() {
            let temp = self.scratch(ValType::I32);
            out.push(Instruction::LocalTee(temp));
            retain(self.shared.counting, temp, out);
        }
    }

    /// Overwrites the record's cell when the count is 1, releasing the fields
    /// it held; otherwise drops this reference and allocates.
    pub(crate) fn reuse_record(
        &mut self,
        x: Local,
        l: LayoutId,
        fields: &[Expr],
        out: &mut Code,
    ) -> Result<Ty, EmitError> {
        let types = self.record_fields(l, fields.len())?;
        let (base, kind) = self.pointer(x)?;
        if kind != HeapKind::Record(l) {
            return Err(EmitError::Malformed("reuse of a different layout"));
        }
        let Some(temps) = self.evaluate(fields, out)? else {
            return Ok(None);
        };
        let slots: Vec<_> = types.iter().copied().zip(temps).collect();
        let result = self.scratch(ValType::I32);
        out.extend([
            Instruction::LocalGet(base),
            self.shared.counting.load(),
            Instruction::I32Const(1),
            Instruction::I32Eq,
            Instruction::If(BlockType::Empty),
        ]);
        let mut olds = Vec::new();
        for (i, &(ty, _)) in slots.iter().enumerate() {
            let load = load(self.program.profile, ty, layout::slot(layout::HEADER, i));
            if let (MTy::Ptr(kind), Some(load)) = (ty, load) {
                let old = self.scratch(ValType::I32);
                out.extend([
                    Instruction::LocalGet(base),
                    load,
                    Instruction::LocalSet(old),
                ]);
                olds.push((old, kind));
            }
        }
        self.fill(base, &slots, layout::HEADER, out);
        for (old, kind) in olds {
            release(self.shared, old, kind, out)?;
        }
        out.extend([Instruction::LocalGet(base), Instruction::LocalSet(result)]);
        out.push(Instruction::Else);
        self.drop_shared(base, HeapKind::Record(l), out)?;
        let ptr = self.allocate(layout::object_size(layout::HEADER, fields.len()), out);
        self.fill(ptr, &slots, layout::HEADER, out);
        out.extend([
            Instruction::LocalGet(ptr),
            Instruction::LocalSet(result),
            Instruction::End,
            Instruction::LocalGet(result),
        ]);
        Ok(Some(MTy::Ptr(HeapKind::Record(l))))
    }

    /// Binds each `(local, type, offset)` to what the cell holds there, and
    /// returns the wasm locals that now hold a pointer.
    fn load_binds(
        &mut self,
        cell: u32,
        slots: impl IntoIterator<Item = (Local, MTy, u32)>,
        out: &mut Code,
    ) -> Vec<u32> {
        let mut pointers = Vec::new();
        for (bind, ty, offset) in slots {
            let Some(index) = self.bind(bind, ty) else {
                continue;
            };
            if let Some(load) = load(self.program.profile, ty, offset) {
                out.extend([
                    Instruction::LocalGet(cell),
                    load,
                    Instruction::LocalSet(index),
                ]);
                if ty.is_ptr() {
                    pointers.push(index);
                }
            }
        }
        pointers
    }

    /// Moves the taken fields out of the record `x` holds. A cell held once
    /// releases the fields not taken and stays in `x` as the reuse token; a
    /// shared one has each taken pointer retained and this reference dropped,
    /// and the token is 0.
    pub(crate) fn take_fields(
        &mut self,
        x: Local,
        taken: &[(usize, Local)],
        out: &mut Code,
    ) -> Result<(), EmitError> {
        let (cell, kind) = self.pointer(x)?;
        let HeapKind::Record(l) = kind else {
            return Err(EmitError::Malformed("take from a non-record"));
        };
        let Some(Layout::Record(types)) = self.program.layouts.get(l.0 as usize) else {
            return Err(EmitError::Malformed("record layout"));
        };
        let mut slots = Vec::with_capacity(taken.len());
        for &(i, bind) in taken {
            let ty = *types.get(i).ok_or(EmitError::Malformed("field index"))?;
            slots.push((bind, ty, layout::slot(layout::HEADER, i)));
        }
        let pointers = self.load_binds(cell, slots, out);
        out.extend([
            Instruction::LocalGet(cell),
            self.shared.counting.load(),
            Instruction::I32Const(1),
            Instruction::I32Eq,
            Instruction::If(BlockType::Empty),
        ]);
        for (i, &ty) in types.iter().enumerate() {
            if taken.iter().any(|&(t, _)| t == i) {
                continue;
            }
            if let (MTy::Ptr(kind), Some(load)) = (
                ty,
                load(self.program.profile, ty, layout::slot(layout::HEADER, i)),
            ) {
                let old = self.scratch(ValType::I32);
                out.extend([
                    Instruction::LocalGet(cell),
                    load,
                    Instruction::LocalSet(old),
                ]);
                release(self.shared, old, kind, out)?;
            }
        }
        out.push(Instruction::Else);
        for index in pointers {
            retain(self.shared.counting, index, out);
        }
        self.drop_shared(cell, kind, out)?;
        out.extend([
            Instruction::I32Const(0),
            Instruction::LocalSet(cell),
            Instruction::End,
        ]);
        Ok(())
    }

    /// Drops one reference to an object whose count was not 1. Another thread can drop its own
    /// after that test, so a counted module must free the object if this drop was the last.
    fn drop_shared(&mut self, p: u32, kind: HeapKind, out: &mut Code) -> Result<(), EmitError> {
        if self.shared.counting != Counting::Plain {
            return release(self.shared, p, kind, out);
        }
        adjust_rc(self.shared.counting, p, Instruction::I32Sub, true, out);
        out.push(Instruction::End);
        Ok(())
    }

    /// Overwrites a field of the record `x` holds and releases the value it
    /// held. The new value is evaluated before the old one is read.
    pub(crate) fn set_field(
        &mut self,
        x: Local,
        i: usize,
        value: &Expr,
        out: &mut Code,
    ) -> Result<Ty, EmitError> {
        let Some(found) = self.lower(value, out)? else {
            return Ok(None);
        };
        let temp = val_type(self.program.profile, found).map(|vt| self.scratch(vt));
        if let Some(temp) = temp {
            out.push(Instruction::LocalSet(temp));
        }
        let (base, kind) = self.pointer(x)?;
        let HeapKind::Record(l) = kind else {
            return Err(EmitError::Malformed("set of a non-record"));
        };
        let Some(Layout::Record(types)) = self.program.layouts.get(l.0 as usize) else {
            return Err(EmitError::Malformed("record layout"));
        };
        let ty = *types.get(i).ok_or(EmitError::Malformed("field index"))?;
        let offset = layout::slot(layout::HEADER, i);
        let old = match (ty, load(self.program.profile, ty, offset)) {
            (MTy::Ptr(kind), Some(load)) => {
                let old = self.scratch(ValType::I32);
                out.extend([
                    Instruction::LocalGet(base),
                    load,
                    Instruction::LocalSet(old),
                ]);
                Some((old, kind))
            }
            _ => None,
        };
        if let (Some(temp), Some(store)) = (temp, store(self.program.profile, ty, offset)) {
            out.extend([
                Instruction::LocalGet(base),
                Instruction::LocalGet(temp),
                store,
            ]);
        }
        if let Some((old, kind)) = old {
            release(self.shared, old, kind, out)?;
        }
        Ok(Some(MTy::Unit))
    }

    /// Writes the record into the token's cell, or allocates when the token
    /// is 0.
    pub(crate) fn refill_record(
        &mut self,
        token: Local,
        l: LayoutId,
        fields: &[Expr],
        out: &mut Code,
    ) -> Result<Ty, EmitError> {
        let types = self.record_fields(l, fields.len())?;
        let (cell, kind) = self.pointer(token)?;
        if kind != HeapKind::Record(l) {
            return Err(EmitError::Malformed("refill of a different layout"));
        }
        let Some(temps) = self.evaluate(fields, out)? else {
            return Ok(None);
        };
        let slots: Vec<_> = types.iter().copied().zip(temps).collect();
        out.extend([
            Instruction::LocalGet(cell),
            Instruction::If(BlockType::Empty),
        ]);
        self.fill(cell, &slots, layout::HEADER, out);
        out.push(Instruction::Else);
        let ptr = self.allocate(layout::object_size(layout::HEADER, fields.len()), out);
        self.fill(ptr, &slots, layout::HEADER, out);
        out.extend([
            Instruction::LocalGet(ptr),
            Instruction::LocalSet(cell),
            Instruction::End,
            Instruction::LocalGet(cell),
        ]);
        Ok(Some(MTy::Ptr(HeapKind::Record(l))))
    }

    /// Moves the payload out of the cell `x` solely owns. A cell held once is
    /// left hollow and stays in `x` as the reuse token; a shared one has each
    /// pointer field retained and this reference dropped, and the token is 0.
    /// Another thread can drop its reference between the test and the drop, so
    /// a counted module releases in full.
    pub(crate) fn unpack(
        &mut self,
        x: Local,
        tag: u32,
        binds: &[Local],
        out: &mut Code,
    ) -> Result<(), EmitError> {
        let (cell, kind) = self.pointer(x)?;
        let (HeapKind::Variant(l) | HeapKind::List(l)) = kind else {
            return Err(EmitError::Malformed("unpack of a non-variant"));
        };
        let types = self.payload_types(l, tag)?;
        if types.len() != binds.len() {
            return Err(EmitError::Malformed("unpack arity"));
        }
        let slots = binds
            .iter()
            .zip(types)
            .enumerate()
            .map(|(i, (&bind, &ty))| (bind, ty, layout::slot(layout::PAYLOAD, i)));
        let pointers = self.load_binds(cell, slots, out);
        out.extend([
            Instruction::LocalGet(cell),
            self.shared.counting.load(),
            Instruction::I32Const(1),
            Instruction::I32Ne,
            Instruction::If(BlockType::Empty),
        ]);
        for index in pointers {
            retain(self.shared.counting, index, out);
        }
        self.drop_shared(cell, kind, out)?;
        out.extend([
            Instruction::I32Const(0),
            Instruction::LocalSet(cell),
            Instruction::End,
        ]);
        Ok(())
    }

    /// Writes the variant into the token's cell, or allocates when the token
    /// is 0.
    pub(crate) fn reuse_variant(
        &mut self,
        token: Local,
        l: LayoutId,
        tag: u32,
        fields: &[Expr],
        out: &mut Code,
    ) -> Result<Ty, EmitError> {
        let types = self.payload_types(l, tag)?;
        if types.len() != fields.len() {
            return Err(EmitError::Malformed("variant field count"));
        }
        let (cell, _) = self.pointer(token)?;
        let Some(temps) = self.evaluate(fields, out)? else {
            return Ok(None);
        };
        let slots: Vec<_> = types.iter().copied().zip(temps).collect();
        out.extend([
            Instruction::LocalGet(cell),
            Instruction::I32Eqz,
            Instruction::If(BlockType::Empty),
        ]);
        let fresh = self.allocate(layout::object_size(layout::PAYLOAD, fields.len()), out);
        out.extend([
            Instruction::LocalGet(fresh),
            Instruction::LocalSet(cell),
            Instruction::End,
            Instruction::LocalGet(cell),
            Instruction::I32Const(tag as i32),
            Instruction::I32Store(memarg(layout::TAG, 2)),
        ]);
        self.fill(cell, &slots, layout::PAYLOAD, out);
        out.push(Instruction::LocalGet(cell));
        Ok(Some(MTy::Ptr(HeapKind::Variant(l))))
    }

    pub(crate) fn make_closure(
        &mut self,
        f: FuncId,
        captures: &[Expr],
        out: &mut Code,
    ) -> Result<Ty, EmitError> {
        let env = self
            .program
            .funcs
            .get(f.0 as usize)
            .ok_or(EmitError::UnknownFunc(f))?
            .env
            .as_ref()
            .ok_or(EmitError::Malformed("closure target has no env"))?;
        if env.captures.len() != captures.len() {
            return Err(EmitError::Malformed("capture count"));
        }
        let ty = MTy::Ptr(HeapKind::Closure(env.sig));
        if captures.is_empty() {
            let address = self.shared.static_closure(f);
            self.shared.push_data_address(address, out);
            return Ok(Some(ty));
        }
        let Some(temps) = self.evaluate(captures, out)? else {
            return Ok(None);
        };
        let ptr = self.allocate(layout::object_size(layout::CAPTURES, captures.len()), out);
        let drop_helper = if env.captures.iter().any(|c| c.is_ptr()) {
            Helper::ClosureDrop(f)
        } else {
            Helper::Noop
        };
        let drop_fn = self.shared.helper(drop_helper);
        let drop_slot = self.shared.table_slot(drop_fn);
        let code_slot = self.shared.table_slot(self.shared.imports + f.0);
        for (offset, slot) in [(layout::DROP_FN, drop_slot), (layout::CODE, code_slot)] {
            out.extend([
                Instruction::LocalGet(ptr),
                Instruction::I32Const(slot as i32),
                Instruction::I32Store(memarg(offset, 2)),
            ]);
        }
        let slots: Vec<_> = env.captures.iter().copied().zip(temps).collect();
        self.fill(ptr, &slots, layout::CAPTURES, out);
        out.push(Instruction::LocalGet(ptr));
        Ok(Some(ty))
    }

    /// Pushes `env`, the arguments, then the code index; returns the callee's wasm type and return type.
    pub(crate) fn closure_call(
        &mut self,
        closure: &Expr,
        args: &[Expr],
        out: &mut Code,
    ) -> Result<Option<(u32, MTy)>, EmitError> {
        let Some(callee) = self.lower(closure, out)? else {
            return Ok(None);
        };
        let MTy::Ptr(HeapKind::Closure(sig)) = callee else {
            return Err(EmitError::Malformed("callee is not a closure"));
        };
        if self
            .program
            .sigs
            .get(sig.0 as usize)
            .map(|s| s.params.len())
            != Some(args.len())
        {
            return Err(EmitError::Malformed("closure call arity"));
        }
        let env = self.scratch(ValType::I32);
        out.extend([Instruction::LocalSet(env), Instruction::LocalGet(env)]);
        for arg in args {
            self.lower(arg, out)?;
        }
        out.extend([
            Instruction::LocalGet(env),
            Instruction::I32Load(memarg(layout::CODE, 2)),
        ]);
        self.shared.closure_type(sig).map(Some)
    }

    /// Lowers `expr` with an explicit stack of the nodes waiting on an operand,
    /// so a long chain of operators takes no more stack than a short one. A
    /// left-associative chain nests down its leading operands (and, once
    /// lowered to let-bindings, down each `Let`'s right-hand side), and a right
    /// operand is pushed the same way, so no operator recurses. The code comes
    /// out as it would from lowering each node's operands before its operator.
    pub(crate) fn lower(&mut self, expr: &Expr, out: &mut Code) -> Result<Ty, EmitError> {
        let mut waiting = Vec::new();
        let mut node = expr;
        loop {
            while let Some(first) = node.leading_operand() {
                waiting.push(OperandWait::First(node));
                node = first;
            }
            match node {
                Expr::TakeFields(x, taken, body) => {
                    self.take_fields(*x, taken, out)?;
                    node = body;
                    continue;
                }
                Expr::Unpack(x, tag, binds, body) => {
                    self.unpack(*x, *tag, binds, out)?;
                    node = body;
                    continue;
                }
                _ => {}
            }
            let mut ty = self.lower_leaf(node, out)?;
            loop {
                let Some(wait) = waiting.pop() else {
                    return Ok(ty);
                };
                match self.resume(wait, ty, out)? {
                    OperandStep::Next(next) => {
                        node = next;
                        break;
                    }
                    OperandStep::Right(wait, next) => {
                        waiting.push(wait);
                        node = next;
                        break;
                    }
                    OperandStep::Done(done) => ty = done,
                }
            }
        }
    }

    /// A node with no operand to wait on first and no body that carries on the
    /// block: everything `lower` does not walk itself.
    pub(crate) fn lower_leaf(&mut self, expr: &Expr, out: &mut Code) -> Result<Ty, EmitError> {
        match expr {
            Expr::Const(c) => Ok(Some(match *c {
                Const::Int(n) => {
                    out.push(match self.program.profile {
                        Profile::Desktop => Instruction::I64Const(n),
                        Profile::Embedded => Instruction::I32Const(
                            i32::try_from(n)
                                .map_err(|_| EmitError::Malformed("int constant out of range"))?,
                        ),
                    });
                    MTy::Int
                }
                Const::Float(x) => {
                    out.push(match self.program.profile {
                        Profile::Desktop => Instruction::F64Const(x.into()),
                        Profile::Embedded => Instruction::F32Const((x as f32).into()),
                    });
                    MTy::Float
                }
                Const::Bool(b) => {
                    out.push(Instruction::I32Const(b as i32));
                    MTy::Bool
                }
                Const::Unit => MTy::Unit,
            })),
            Expr::Local(l) => {
                let &(index, ty) = self.scope.get(l).ok_or(EmitError::UnboundLocal(*l))?;
                if let Some(index) = index {
                    out.push(Instruction::LocalGet(index));
                }
                Ok(Some(ty))
            }
            Expr::Let(..)
            | Expr::BinInt(..)
            | Expr::IntToFloat(_)
            | Expr::FloatFn(..)
            | Expr::BinFloat(..)
            | Expr::Cmp(..)
            | Expr::If(..)
            | Expr::Unpack(..)
            | Expr::TakeFields(..) => unreachable!("`lower` walks these itself"),
            Expr::CallDirect(f, args) => {
                let callee = self
                    .program
                    .funcs
                    .get(f.0 as usize)
                    .ok_or(EmitError::UnknownFunc(*f))?;
                self.direct_args(*f, args, out)?;
                self.bound_call(Instruction::Call(self.shared.imports + f.0), out)?;
                Ok(Some(callee.ret))
            }
            Expr::CallClosure(closure, args) => {
                let Some((type_index, ret)) = self.closure_call(closure, args, out)? else {
                    return Ok(None);
                };
                let call = Instruction::CallIndirect {
                    type_index,
                    table_index: 0,
                };
                self.bound_call(call, out)?;
                Ok(Some(ret))
            }
            Expr::TailCall(Callee::Direct(f), args) => {
                self.direct_args(*f, args, out)?;
                out.push(Instruction::ReturnCall(self.shared.imports + f.0));
                Ok(None)
            }
            Expr::TailCall(Callee::Closure(closure), args) => {
                if let Some((type_index, _)) = self.closure_call(closure, args, out)? {
                    out.push(Instruction::ReturnCallIndirect {
                        type_index,
                        table_index: 0,
                    });
                }
                Ok(None)
            }
            Expr::MakeClosure(f, captures) => self.make_closure(*f, captures, out),
            Expr::Capture(i) => {
                let (env, captures) = self
                    .env
                    .clone()
                    .ok_or(EmitError::Malformed("capture outside a closure"))?;
                let ty = *captures
                    .get(*i)
                    .ok_or(EmitError::Malformed("capture index"))?;
                self.load_slot(env, ty, layout::slot(layout::CAPTURES, *i), out);
                Ok(Some(ty))
            }
            Expr::AllocRecord(l, fields) => {
                let types = self.record_fields(*l, fields.len())?;
                let result = Some(MTy::Ptr(HeapKind::Record(*l)));
                if let Some(bytes) = constant_record(self.program, *l, fields)
                    && let Some(address) = self.shared.record_cell(&bytes)
                {
                    self.shared.push_data_address(address, out);
                    return Ok(result);
                }
                let Some(temps) = self.evaluate(fields, out)? else {
                    return Ok(None);
                };
                let ptr = self.allocate(layout::object_size(layout::HEADER, fields.len()), out);
                let slots: Vec<_> = types.iter().copied().zip(temps).collect();
                self.fill(ptr, &slots, layout::HEADER, out);
                out.push(Instruction::LocalGet(ptr));
                Ok(result)
            }
            Expr::ReuseRecord(x, l, fields) => self.reuse_record(*x, *l, fields, out),
            Expr::RefillRecord(x, l, fields) => self.refill_record(*x, *l, fields, out),
            Expr::SetField(x, i, value) => self.set_field(*x, *i, value, out),
            Expr::Field(..) | Expr::Payload(..) => {
                let slot = self.slot_of(expr)?;
                self.load_slot(slot.ptr, slot.ty, slot.offset, out);
                Ok(Some(slot.ty))
            }
            Expr::Peek(load_of) => {
                let slot = self.slot_of(load_of)?;
                if let Some(load) = load(self.program.profile, slot.ty, slot.offset) {
                    out.extend([Instruction::LocalGet(slot.ptr), load]);
                }
                Ok(Some(slot.ty))
            }
            Expr::Dup(x) => {
                let (ptr, _) = self.pointer(*x)?;
                retain(self.shared.counting, ptr, out);
                Ok(Some(MTy::Unit))
            }
            Expr::Drop(x) => {
                let (ptr, kind) = self.pointer(*x)?;
                release(self.shared, ptr, kind, out)?;
                Ok(Some(MTy::Unit))
            }
            Expr::Trap(message) => self.trap(message, out),
            Expr::TrapText(s) => self.trap_text(*s, out),
            Expr::Site(start, end) => self.site(*start, *end, out),
            Expr::Switch(x, arms, default) => {
                let (ptr, kind) = self.pointer(*x)?;
                if !matches!(kind, HeapKind::Variant(_) | HeapKind::List(_)) {
                    return Err(EmitError::Malformed("switch on a non-variant"));
                }
                let mut ty = None;
                let mut lowered = Vec::new();
                for (tag, block) in arms {
                    let mut code = Code::new();
                    ty = ty.or(self.lower(block, &mut code)?);
                    lowered.push((*tag, code));
                }
                let mut default_code = Code::new();
                ty = ty.or(self.lower(default, &mut default_code)?);
                let block = self.block_type(ty);
                out.extend(branch_on_tag(load_tag(ptr), lowered, default_code, block));
                if ty.is_none() {
                    out.push(Instruction::Unreachable);
                }
                Ok(ty)
            }
            Expr::AllocVariant(l, tag, fields) => {
                let types = self.payload_types(*l, *tag)?;
                if types.len() != fields.len() {
                    return Err(EmitError::Malformed("variant field count"));
                }
                let result = Some(MTy::Ptr(HeapKind::Variant(*l)));
                if fields.is_empty() {
                    let address = self.shared.nullary_cell(*tag)?;
                    self.shared.push_data_address(address, out);
                    return Ok(result);
                }
                let Some(temps) = self.evaluate(fields, out)? else {
                    return Ok(None);
                };
                let ptr = self.allocate(layout::object_size(layout::PAYLOAD, fields.len()), out);
                out.extend([
                    Instruction::LocalGet(ptr),
                    Instruction::I32Const(*tag as i32),
                    Instruction::I32Store(memarg(layout::TAG, 2)),
                ]);
                let slots: Vec<_> = types.iter().copied().zip(temps).collect();
                self.fill(ptr, &slots, layout::PAYLOAD, out);
                out.push(Instruction::LocalGet(ptr));
                Ok(result)
            }
            Expr::ReuseVariant(x, l, tag, fields) => self.reuse_variant(*x, *l, *tag, fields, out),
            Expr::Free(token) => {
                let (cell, _) = self.pointer(*token)?;
                out.extend([
                    Instruction::LocalGet(cell),
                    Instruction::If(BlockType::Empty),
                    Instruction::LocalGet(cell),
                    Instruction::I32Const(0),
                    rc_store(),
                    Instruction::LocalGet(cell),
                    Instruction::Call(self.shared.free_fn),
                    Instruction::End,
                ]);
                Ok(Some(MTy::Unit))
            }
            Expr::StrLit(d) => {
                self.shared.push_data_address(self.string_address(*d)?, out);
                Ok(Some(MTy::Ptr(HeapKind::Str)))
            }
            Expr::StrEq(a, b) => {
                let (a, b) = (self.string(*a)?, self.string(*b)?);
                self.string_equal(a, b, out);
                Ok(Some(MTy::Bool))
            }
            Expr::HandleEq(a, b) => {
                let (a, b) = (self.handle(*a)?, self.handle(*b)?);
                out.extend([
                    Instruction::LocalGet(a),
                    Instruction::I32Load(memarg(layout::HANDLE, 2)),
                    Instruction::LocalGet(b),
                    Instruction::I32Load(memarg(layout::HANDLE, 2)),
                    Instruction::I32Eq,
                ]);
                Ok(Some(MTy::Bool))
            }
            Expr::StrLen(s) => {
                let s = self.string(*s)?;
                out.extend([
                    Instruction::LocalGet(s),
                    Instruction::I32Load(memarg(layout::STR_LEN, 2)),
                ]);
                self.widen_unsigned(out);
                Ok(Some(MTy::Int))
            }
            Expr::StrByte(s, i) => {
                let s = self.string(*s)?;
                self.string_byte(s, *i, out)?;
                Ok(Some(MTy::Int))
            }
            Expr::StrChars(s) => {
                let s = self.string(*s)?;
                self.string_chars(s, out);
                Ok(Some(MTy::Int))
            }
            Expr::StrChar(s, i) => {
                let s = self.string(*s)?;
                self.string_char(s, *i, out)?;
                Ok(Some(MTy::Ptr(HeapKind::Str)))
            }
            Expr::StrJoin(a, b) => {
                let (a, b) = (self.string(*a)?, self.string(*b)?);
                let join = self.shared.helper(Helper::StrJoin);
                out.extend([
                    Instruction::LocalGet(a),
                    Instruction::LocalGet(b),
                    Instruction::Call(join),
                ]);
                Ok(Some(MTy::Ptr(HeapKind::Str)))
            }
            Expr::StrSlice(s, start, count) => {
                let s = self.string(*s)?;
                let (start, count) = (self.int_local(*start)?, self.int_local(*count)?);
                let slice = self.shared.helper(Helper::StrSlice);
                out.extend([
                    Instruction::LocalGet(s),
                    Instruction::LocalGet(start),
                    Instruction::LocalGet(count),
                    Instruction::Call(slice),
                ]);
                Ok(Some(MTy::Ptr(HeapKind::Str)))
            }
            Expr::Addr(x) => {
                let (ptr, _) = self.pointer(*x)?;
                out.push(Instruction::LocalGet(ptr));
                self.widen_unsigned(out);
                Ok(Some(MTy::Int))
            }
            Expr::Shared(x) => {
                let (ptr, _) = self.pointer(*x)?;
                out.extend([
                    Instruction::LocalGet(ptr),
                    self.shared.counting.load(),
                    Instruction::I32Const(2),
                    Instruction::I32Sub,
                    Instruction::I32Const(-3),
                    Instruction::I32LtU,
                ]);
                Ok(Some(MTy::Bool))
            }
            Expr::Retain(x, ty) => {
                let &(address, held) = self.scope.get(x).ok_or(EmitError::UnboundLocal(*x))?;
                let (Some(address), MTy::Int) = (address, held) else {
                    return Err(EmitError::Malformed("retain of a non-address"));
                };
                let ptr = self.scratch(ValType::I32);
                out.push(Instruction::LocalGet(address));
                if self.program.profile == Profile::Desktop {
                    out.push(Instruction::I32WrapI64);
                }
                out.push(Instruction::LocalSet(ptr));
                retain(self.shared.counting, ptr, out);
                out.push(Instruction::LocalGet(ptr));
                Ok(Some(*ty))
            }
            Expr::KeepStr(s) => {
                let s = self.string(*s)?;
                let (len, ptr) = (self.scratch(ValType::I32), self.scratch(ValType::I32));
                out.extend([
                    Instruction::LocalGet(s),
                    self.shared.counting.load(),
                    Instruction::I32Const(IMMORTAL),
                    Instruction::I32Eq,
                    Instruction::If(BlockType::Result(ValType::I32)),
                    Instruction::LocalGet(s),
                    Instruction::I32Load(memarg(layout::STR_LEN, 2)),
                    Instruction::LocalSet(len),
                    Instruction::LocalGet(len),
                    Instruction::I32Const(layout::STR_BYTES as i32),
                    Instruction::I32Add,
                    Instruction::Call(self.shared.alloc_fn),
                    Instruction::LocalSet(ptr),
                    Instruction::LocalGet(ptr),
                    Instruction::LocalGet(len),
                    Instruction::I32Store(memarg(layout::STR_LEN, 2)),
                    Instruction::LocalGet(ptr),
                    Instruction::I32Const(layout::STR_BYTES as i32),
                    Instruction::I32Add,
                    Instruction::LocalGet(s),
                    Instruction::I32Const(layout::STR_BYTES as i32),
                    Instruction::I32Add,
                    Instruction::LocalGet(len),
                    Instruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    },
                    Instruction::LocalGet(ptr),
                    Instruction::Else,
                ]);
                retain(self.shared.counting, s, out);
                out.extend([Instruction::LocalGet(s), Instruction::End]);
                Ok(Some(MTy::Ptr(HeapKind::Str)))
            }
            Expr::MethodKey(closure) => {
                let (ptr, _) = self.pointer(*closure)?;
                let code = self.scratch(ValType::I32);
                out.extend([
                    Instruction::LocalGet(ptr),
                    Instruction::I32Load(memarg(layout::CODE, 2)),
                    Instruction::LocalSet(code),
                ]);
                let program = self.program;
                for site in &program.method_sites {
                    let slot = self.shared.table_slot(self.shared.imports + site.func.0);
                    out.extend([
                        Instruction::LocalGet(code),
                        Instruction::I32Const(slot as i32),
                        Instruction::I32Eq,
                        Instruction::If(BlockType::Result(ValType::I32)),
                    ]);
                    self.shared
                        .push_data_address(self.string_address(site.key)?, out);
                    out.push(Instruction::Else);
                }
                out.push(Instruction::Unreachable);
                out.extend(std::iter::repeat_n(
                    Instruction::End,
                    program.method_sites.len(),
                ));
                Ok(Some(MTy::Ptr(HeapKind::Str)))
            }
            Expr::CallForeign(f, args) => self.call_foreign(*f, args, out),
            Expr::Frame(op) => {
                match op {
                    FrameOp::Reset => {
                        let reset = self.shared.helper(Helper::FrameReset);
                        out.push(Instruction::Call(reset));
                    }
                    FrameOp::Put(items) => self.frame_put(items, out)?,
                    FrameOp::Present => {
                        let present = self.shared.helper(Helper::FramePresent);
                        out.push(Instruction::Call(present));
                    }
                }
                Ok(Some(MTy::Unit))
            }
            Expr::Write(write) => {
                let call = match write {
                    Write::Number(value) => match self.lower(value, out)? {
                        Some(MTy::Float) => {
                            out.extend(to_print_number(self.program.profile));
                            WRITE_NUMBER
                        }
                        Some(MTy::Int) => {
                            out.extend(to_print_int(self.program.profile));
                            WRITE_INT
                        }
                        Some(_) => return Err(EmitError::Malformed("write of a non-number")),
                        None => return Ok(None),
                    },
                    Write::Str(x) => {
                        out.push(Instruction::LocalGet(self.string(*x)?));
                        WRITE_STRING
                    }
                    Write::Lit(d) => {
                        self.shared.push_data_address(self.string_address(*d)?, out);
                        WRITE_STRING
                    }
                    Write::End => WRITE_END,
                };
                out.push(Instruction::Call(self.shared.writes_base + call));
                Ok(Some(MTy::Unit))
            }
        }
    }

    /// What a waiting node does once the operand it waited on has a type.
    #[inline(never)]
    pub(crate) fn resume<'e>(
        &mut self,
        wait: OperandWait<'e, Ty>,
        ty: Ty,
        out: &mut Code,
    ) -> Result<OperandStep<'e, Ty>, EmitError> {
        Ok(match wait {
            OperandWait::First(Expr::Let(l, _, body)) => {
                let Some(ty) = ty else {
                    return Ok(OperandStep::Done(None));
                };
                if let Some(index) = self.bind(*l, ty) {
                    out.push(Instruction::LocalSet(index));
                }
                OperandStep::Next(body)
            }
            OperandWait::First(Expr::If(_, then, els)) => {
                OperandStep::Done(self.branch(then, els, out)?)
            }
            OperandWait::First(node @ Expr::BinInt(_, _, right)) => {
                expect_operand(ty, MTy::Int)?;
                OperandStep::Right(OperandWait::Second(node, ty), right)
            }
            OperandWait::First(node @ Expr::BinFloat(_, _, right)) => {
                expect_operand(ty, MTy::Float)?;
                OperandStep::Right(OperandWait::Second(node, ty), right)
            }
            OperandWait::First(node @ Expr::Cmp(_, _, right)) => {
                OperandStep::Right(OperandWait::Second(node, ty), right)
            }
            OperandWait::First(Expr::IntToFloat(_)) => {
                OperandStep::Done(self.int_to_float(ty, out)?)
            }
            OperandWait::First(Expr::FloatFn(function, _)) => {
                OperandStep::Done(self.float_fn(*function, ty, out)?)
            }
            OperandWait::First(_) => return Err(EmitError::Malformed("not an operator")),
            OperandWait::Second(Expr::BinInt(op, ..), _) => {
                expect_operand(ty, MTy::Int)?;
                self.checked_int(*op, out)?;
                OperandStep::Done(Some(MTy::Int))
            }
            OperandWait::Second(Expr::BinFloat(op, ..), _) => {
                expect_operand(ty, MTy::Float)?;
                self.float_op(*op, out);
                OperandStep::Done(Some(MTy::Float))
            }
            OperandWait::Second(Expr::Cmp(op, ..), first) => {
                OperandStep::Done(self.compare(*op, first, ty, out)?)
            }
            OperandWait::Second(..) => return Err(EmitError::Malformed("not a binary operator")),
        })
    }

    /// The arguments are borrowed locals, so the host sees each pointer as
    /// it stands and the caller still owns it afterwards. A returned string is
    /// a block the host got from `goat_alloc`, so it arrives with count 1.
    pub(crate) fn call_foreign(
        &mut self,
        f: ForeignId,
        args: &[Local],
        out: &mut Code,
    ) -> Result<Ty, EmitError> {
        let foreign = self
            .program
            .foreign
            .get(f.0 as usize)
            .ok_or(EmitError::Malformed("unknown foreign function"))?;
        if foreign.params.len() != args.len() {
            return Err(EmitError::Malformed("foreign call arity"));
        }
        for (&arg, &want) in args.iter().zip(&foreign.params) {
            let &(index, ty) = self.scope.get(&arg).ok_or(EmitError::UnboundLocal(arg))?;
            if ty != want {
                return Err(EmitError::Malformed("foreign argument type"));
            }
            if let Some(index) = index {
                out.push(Instruction::LocalGet(index));
                if matches!(ty, MTy::Ptr(HeapKind::Handle(_))) {
                    out.push(Instruction::I32Load(memarg(layout::HANDLE, 2)));
                }
                if self.program.profile == Profile::Embedded {
                    match ty {
                        MTy::Float => out.push(Instruction::F64PromoteF32),
                        MTy::Int => out.push(Instruction::I64ExtendI32S),
                        _ => {}
                    }
                }
            }
        }
        out.push(Instruction::Call(self.shared.foreign_base + f.0));
        if let MTy::Ptr(HeapKind::Handle(_)) = foreign.ret {
            let number = self.scratch(ValType::I32);
            out.push(Instruction::LocalSet(number));
            let ptr = self.allocate(layout::object_size(layout::HEADER, 1), out);
            out.extend([
                Instruction::LocalGet(ptr),
                Instruction::LocalGet(number),
                Instruction::I32Store(memarg(layout::HANDLE, 2)),
                Instruction::LocalGet(ptr),
            ]);
        }
        if self.program.profile == Profile::Embedded {
            match foreign.ret {
                MTy::Float => out.push(Instruction::F32DemoteF64),
                MTy::Int => self.narrow_int(out)?,
                _ => {}
            }
        }
        Ok(Some(foreign.ret))
    }

    /// Appends `items` to the frame buffer: one `reserve` for the whole
    /// record, then each value stored at its offset from the block it
    /// returns. A string moves the running pointer past itself, since its
    /// length is not known until run time.
    pub(crate) fn frame_put(
        &mut self,
        items: &[FrameItem],
        out: &mut Code,
    ) -> Result<(), EmitError> {
        use Instruction::*;
        if self.program.profile != Profile::Desktop {
            return Err(EmitError::Unsupported(
                Backend::Wasm,
                "a frame on the embedded profile",
            ));
        }
        let mut fixed = 0_i64;
        let mut strings = Vec::new();
        for item in items {
            fixed += match *item {
                FrameItem::Byte(_) | FrameItem::Bool(_) => 1,
                FrameItem::Int(_) | FrameItem::Float(_) => 8,
                FrameItem::Lit(d) => self.literal_len(d)? as i64,
                FrameItem::Str(x) => {
                    strings.push(self.string(x)?);
                    4
                }
            };
        }
        out.push(I64Const(fixed));
        for &s in &strings {
            out.extend([
                LocalGet(s),
                I32Load(memarg(layout::STR_LEN, 2)),
                I64ExtendI32U,
                I64Add,
            ]);
        }
        let reserve = self.shared.helper(Helper::FrameReserve);
        let cursor = self.scratch(ValType::I32);
        out.extend([Call(reserve), LocalSet(cursor)]);
        let mut at = 0_u32;
        for item in items {
            match *item {
                FrameItem::Byte(byte) => {
                    out.extend([
                        LocalGet(cursor),
                        I32Const(byte.into()),
                        I32Store8(memarg(at, 0)),
                    ]);
                    at += 1;
                }
                FrameItem::Lit(d) => {
                    let len = self.literal_len(d)? as u32;
                    if len > 0 {
                        out.extend([LocalGet(cursor), I32Const(at as i32), I32Add]);
                        self.shared.push_data_address(self.string_address(d)?, out);
                        out.extend([
                            I32Const(layout::STR_BYTES as i32),
                            I32Add,
                            I32Const(len as i32),
                            MemoryCopy {
                                src_mem: 0,
                                dst_mem: 0,
                            },
                        ]);
                    }
                    at += len;
                }
                FrameItem::Int(x) | FrameItem::Float(x) | FrameItem::Bool(x) => {
                    let &(index, ty) = self.scope.get(&x).ok_or(EmitError::UnboundLocal(x))?;
                    let Some(index) = index else {
                        return Err(EmitError::Malformed("frame value has no representation"));
                    };
                    let (store, width) = match (item, ty) {
                        (FrameItem::Int(_), MTy::Int) => (I64Store(memarg(at, 0)), 8),
                        (FrameItem::Float(_), MTy::Float) => (F64Store(memarg(at, 0)), 8),
                        (FrameItem::Bool(_), MTy::Bool) => (I32Store8(memarg(at, 0)), 1),
                        _ => return Err(EmitError::Malformed("frame value type")),
                    };
                    out.extend([LocalGet(cursor), LocalGet(index), store]);
                    at += width;
                }
                FrameItem::Str(x) => {
                    let s = self.string(x)?;
                    out.extend([
                        LocalGet(cursor),
                        LocalGet(s),
                        I32Load(memarg(layout::STR_LEN, 2)),
                        I32Store(memarg(at, 0)),
                        LocalGet(cursor),
                        I32Const(at as i32 + 4),
                        I32Add,
                        LocalGet(s),
                        I32Const(layout::STR_BYTES as i32),
                        I32Add,
                        LocalGet(s),
                        I32Load(memarg(layout::STR_LEN, 2)),
                        MemoryCopy {
                            src_mem: 0,
                            dst_mem: 0,
                        },
                        LocalGet(cursor),
                        I32Const(at as i32 + 4),
                        I32Add,
                        LocalGet(s),
                        I32Load(memarg(layout::STR_LEN, 2)),
                        I32Add,
                        LocalSet(cursor),
                    ]);
                    at = 0;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn payload_types(&self, layout: LayoutId, tag: u32) -> Result<&'p [MTy], EmitError> {
        match self.program.layouts.get(layout.0 as usize) {
            Some(Layout::Variant(tags)) => tags
                .get(&tag)
                .map(Vec::as_slice)
                .ok_or(EmitError::Malformed("variant tag")),
            _ => Err(EmitError::Malformed("variant layout")),
        }
    }

    pub(crate) fn direct_args(
        &mut self,
        f: FuncId,
        args: &[Expr],
        out: &mut Code,
    ) -> Result<(), EmitError> {
        let callee = self
            .program
            .funcs
            .get(f.0 as usize)
            .ok_or(EmitError::UnknownFunc(f))?;
        if callee.params.len() != args.len() || callee.env.is_some() {
            return Err(EmitError::Malformed("call arity"));
        }
        for arg in args {
            self.lower(arg, out)?;
        }
        Ok(())
    }
}
