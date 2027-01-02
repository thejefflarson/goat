use std::collections::HashMap;

use super::arith::{compare, convert, float_op, int_op};
use super::tasks::{self, Tasks};
use super::{InterpError, Piece, Value};
use crate::host::{Host, HostValue};
use crate::mir::*;
use goat_abi::layout::{MAX_REQUEST, STR_BYTES};
use goat_abi::tasks::Stop;

const IMMORTAL: u32 = u32::MAX;
/// Most heap objects one run may allocate. Slots are never reused, so this
/// bounds the interpreter's memory however a crafted program loops.
const MAX_OBJECTS: usize = 1 << 22;

fn is_continuation(byte: u8) -> bool {
    byte & 0xC0 == 0x80
}

/// The `at`-th (0-based) code point of `bytes`: a byte that is not a UTF-8
/// continuation and the continuation bytes after it. It stays inside `bytes`
/// whether or not they are valid UTF-8.
fn code_point(bytes: &[u8], at: usize) -> Option<&[u8]> {
    let start = bytes
        .iter()
        .enumerate()
        .filter(|&(_, &b)| !is_continuation(b))
        .nth(at)?
        .0;
    let tail = &bytes[start + 1..];
    let width = 1 + tail.iter().take_while(|&&b| is_continuation(b)).count();
    Some(&bytes[start..start + width])
}

/// The `count` bytes of `bytes` from the 0-based `start`, or the trap that
/// refuses them. The checks run in the order `StrSlice` documents.
fn slice_of(bytes: &[u8], start: i64, count: i64) -> Result<&[u8], &'static str> {
    if count < 0 {
        return Err(SLICE_NEGATIVE_COUNT);
    }
    let start = usize::try_from(start).map_err(|_| SLICE_BEFORE_START)?;
    let end = usize::try_from(count)
        .ok()
        .and_then(|count| start.checked_add(count))
        .filter(|&end| end <= bytes.len())
        .ok_or(SLICE_PAST_END)?;
    let cuts = |at: usize| bytes.get(at).is_some_and(|&b| is_continuation(b));
    if cuts(start) || cuts(end) {
        return Err(SLICE_CUTS_CHARACTER);
    }
    Ok(&bytes[start..end])
}

pub(super) enum Body {
    Record(Vec<Value>),
    Variant(u32, Vec<Value>),
    Str(DataId),
    /// A string the host returned.
    Text(Vec<u8>),
    Closure(FuncId, Vec<Value>),
    /// A host handle: its `<type>-drop` import and the host's number.
    Handle(ForeignId, i32),
}

pub(super) struct Obj {
    rc: u32,
    pub(super) body: Body,
}

impl Obj {
    fn children(&self) -> impl Iterator<Item = usize> + '_ {
        let fields: &[Value] = match &self.body {
            Body::Record(f) | Body::Variant(_, f) | Body::Closure(_, f) => f,
            Body::Str(_) | Body::Text(_) | Body::Handle(..) => &[],
        };
        fields.iter().filter_map(|v| match v {
            Value::Ptr(a) => Some(*a),
            _ => None,
        })
    }
}

pub(super) struct Pending {
    pub(super) func: FuncId,
    pub(super) env: Option<Value>,
    pub(super) args: Vec<Value>,
}

enum Flow {
    Val(Value),
    Tail(Pending),
}

struct Frame {
    locals: HashMap<Local, Value>,
    env: Option<Local>,
}

impl Frame {
    fn get(&self, local: Local) -> Result<Value, InterpError> {
        self.locals
            .get(&local)
            .copied()
            .ok_or(InterpError::Malformed("unbound local"))
    }
}

pub(super) struct Interp<'p> {
    pub(super) program: &'p Program,
    host: &'p mut dyn Host,
    max_depth: usize,
    pub(super) max_objects: usize,
    slots: Vec<Option<Obj>>,
    pub(super) live: usize,
    pub(super) allocations: usize,
    strings: HashMap<DataId, usize>,
    /// The immortal record built from each distinct set of constant fields,
    /// as the wasm backend does: one object, not an allocation per evaluation.
    constant_records: Vec<(Vec<Value>, usize)>,
    pub(super) line: Vec<Piece>,
    pub(super) tasks: Tasks,
    pub(super) printed: Vec<Vec<Piece>>,
    /// The frame being encoded (`frame.rs`).
    frame: Vec<u8>,
}

impl<'p> Interp<'p> {
    pub(super) fn new(
        program: &'p Program,
        host: &'p mut dyn Host,
        max_depth: usize,
    ) -> Interp<'p> {
        Interp {
            program,
            host,
            max_depth,
            max_objects: MAX_OBJECTS,
            slots: Vec::new(),
            live: 0,
            allocations: 0,
            strings: HashMap::new(),
            constant_records: Vec::new(),
            line: Vec::new(),
            tasks: Tasks::default(),
            printed: Vec::new(),
            frame: Vec::new(),
        }
    }

    /// Turn each string literal into a string of its own bytes, so it still
    /// reads right once the program whose data table it indexes is gone.
    pub(super) fn freeze_literals(&mut self) {
        let program = self.program;
        for obj in self.slots.iter_mut().flatten() {
            if let Body::Str(data) = obj.body {
                obj.body = Body::Text(program.data[data.0 as usize].clone());
            }
        }
        self.strings.clear();
    }

    pub(super) fn alloc(&mut self, body: Body, rc: u32) -> Result<Value, InterpError> {
        if self.slots.len() >= self.max_objects {
            return Err(InterpError::OutOfMemory);
        }
        if rc != IMMORTAL {
            self.live += 1;
            self.allocations += 1;
        }
        self.slots.push(Some(Obj { rc, body }));
        Ok(Value::Ptr(self.slots.len() - 1))
    }

    fn constant_record(&mut self, fields: Vec<Value>) -> Result<Value, InterpError> {
        let same = |a: &Value, b: &Value| match (a, b) {
            (Value::Float(a), Value::Float(b)) => a.to_bits() == b.to_bits(),
            _ => a == b,
        };
        let cached = self.constant_records.iter().find(|(held, _)| {
            held.len() == fields.len() && held.iter().zip(&fields).all(|(a, b)| same(a, b))
        });
        if let Some(&(_, addr)) = cached {
            return Ok(Value::Ptr(addr));
        }
        let record = self.alloc(Body::Record(fields.clone()), IMMORTAL)?;
        if let Value::Ptr(addr) = record {
            self.constant_records.push((fields, addr));
        }
        Ok(record)
    }

    pub(super) fn obj(&self, addr: usize) -> Result<&Obj, InterpError> {
        match self.slots.get(addr) {
            Some(Some(obj)) => Ok(obj),
            Some(None) => Err(InterpError::UseAfterFree(addr)),
            None => Err(InterpError::Malformed("dangling pointer")),
        }
    }

    pub(super) fn root_string(&self, value: Value) -> Result<Option<Vec<u8>>, InterpError> {
        let Value::Ptr(addr) = value else {
            return Ok(None);
        };
        if !matches!(self.obj(addr)?.body, Body::Str(_) | Body::Text(_)) {
            return Ok(None);
        }
        self.string_bytes(value).map(|bytes| Some(bytes.to_vec()))
    }

    fn data(&self, data: DataId) -> Result<&[u8], InterpError> {
        self.program
            .data
            .get(data.0 as usize)
            .map(Vec::as_slice)
            .ok_or(InterpError::Malformed("unknown data"))
    }

    pub(super) fn string_bytes(&self, value: Value) -> Result<&[u8], InterpError> {
        match value {
            Value::Ptr(addr) => match &self.obj(addr)?.body {
                Body::Str(data) => self.data(*data),
                Body::Text(bytes) => Ok(bytes),
                _ => Err(InterpError::Malformed("not a string")),
            },
            _ => Err(InterpError::Malformed("not a string")),
        }
    }

    /// The string operations and `Write`, out of `eval` so its frame stays small.
    #[inline(never)]
    fn text_op(&mut self, e: &Expr, frame: &mut Frame, depth: usize) -> Result<Value, InterpError> {
        match e {
            Expr::StrEq(a, b) => {
                let (a, b) = (frame.get(*a)?, frame.get(*b)?);
                Ok(Value::Bool(self.string_bytes(a)? == self.string_bytes(b)?))
            }
            Expr::HandleEq(a, b) => {
                let (a, b) = (frame.get(*a)?, frame.get(*b)?);
                Ok(Value::Bool(
                    self.handle_number(a)? == self.handle_number(b)?,
                ))
            }
            Expr::StrLen(s) => {
                let len = self.string_bytes(frame.get(*s)?)?.len();
                Ok(Value::Int(len as i64))
            }
            Expr::StrByte(s, i) => {
                let Value::Int(position) = frame.get(*i)? else {
                    return Err(InterpError::Malformed("byte position is not an Int"));
                };
                let bytes = self.string_bytes(frame.get(*s)?)?;
                usize::try_from(position)
                    .ok()
                    .and_then(|at| bytes.get(at))
                    .map(|&byte| Value::Int(byte.into()))
                    .ok_or_else(|| InterpError::Trap(BYTE_OUT_OF_RANGE.to_string()))
            }
            Expr::StrChars(s) => {
                let bytes = self.string_bytes(frame.get(*s)?)?;
                Ok(Value::Int(
                    bytes.iter().filter(|&&b| !is_continuation(b)).count() as i64,
                ))
            }
            Expr::StrChar(s, i) => {
                let Value::Int(position) = frame.get(*i)? else {
                    return Err(InterpError::Malformed("character position is not an Int"));
                };
                let bytes = self.string_bytes(frame.get(*s)?)?;
                let one = usize::try_from(position)
                    .ok()
                    .and_then(|at| code_point(bytes, at))
                    .ok_or_else(|| InterpError::Trap(BYTE_OUT_OF_RANGE.to_string()))?
                    .to_vec();
                self.alloc(Body::Text(one), 1)
            }
            Expr::StrJoin(a, b) => {
                let (a, b) = (frame.get(*a)?, frame.get(*b)?);
                let (head, tail) = (self.string_bytes(a)?, self.string_bytes(b)?);
                if head.is_empty() {
                    return self.retain(b);
                }
                if tail.is_empty() {
                    return self.retain(a);
                }
                if head.len() + tail.len() + STR_BYTES as usize > MAX_REQUEST as usize {
                    return Err(InterpError::OutOfMemory);
                }
                let joined = [head, tail].concat();
                self.alloc(Body::Text(joined), 1)
            }
            Expr::StrSlice(s, start, count) => {
                let (Value::Int(start), Value::Int(count)) =
                    (frame.get(*start)?, frame.get(*count)?)
                else {
                    return Err(InterpError::Malformed("slice bounds are not Ints"));
                };
                let bytes = self.string_bytes(frame.get(*s)?)?;
                let slice = slice_of(bytes, start, count)
                    .map_err(|message| InterpError::Trap(message.to_string()))?;
                let slice = slice.to_vec();
                self.alloc(Body::Text(slice), 1)
            }
            Expr::Write(Write::Number(value)) => match self.value(value, frame, depth)? {
                Value::Float(x) => Ok(self.write(Piece::Number(x))),
                Value::Int(n) => Ok(self.write(Piece::Int(n))),
                _ => Err(InterpError::Malformed("write of a non-number")),
            },
            Expr::Write(Write::Str(x)) => {
                let bytes = self.string_bytes(frame.get(*x)?)?.to_vec();
                Ok(self.write(Piece::Text(bytes)))
            }
            Expr::Write(Write::Lit(d)) => {
                let bytes = self.data(*d)?.to_vec();
                Ok(self.write(Piece::Text(bytes)))
            }
            Expr::Write(Write::End) => {
                self.printed.push(std::mem::take(&mut self.line));
                Ok(Value::Unit)
            }
            _ => Err(InterpError::Malformed("not a text operation")),
        }
    }

    /// Encode into the frame buffer as the wasm backend does, so a host sees
    /// the same bytes from either.
    #[inline(never)]
    fn frame_op(&mut self, op: &FrameOp, frame: &Frame) -> Result<Value, InterpError> {
        match op {
            FrameOp::Reset => self.frame.clear(),
            FrameOp::Put(items) => {
                for item in items {
                    match *item {
                        FrameItem::Byte(b) => self.frame.push(b),
                        FrameItem::Lit(d) => self.frame.extend_from_slice(
                            self.program
                                .data
                                .get(d.0 as usize)
                                .ok_or(InterpError::Malformed("unknown data"))?,
                        ),
                        FrameItem::Int(x) => match frame.get(x)? {
                            Value::Int(n) => self.frame.extend(n.to_le_bytes()),
                            _ => return Err(InterpError::Malformed("frame value is not an Int")),
                        },
                        FrameItem::Float(x) => match frame.get(x)? {
                            Value::Float(v) => self.frame.extend(v.to_le_bytes()),
                            _ => return Err(InterpError::Malformed("frame value is not a Float")),
                        },
                        FrameItem::Bool(x) => match frame.get(x)? {
                            Value::Bool(b) => self.frame.push(b.into()),
                            _ => return Err(InterpError::Malformed("frame value is not a Bool")),
                        },
                        FrameItem::Str(x) => {
                            let bytes = self.string_bytes(frame.get(x)?)?.to_vec();
                            let len = u32::try_from(bytes.len())
                                .map_err(|_| InterpError::Trap(crate::frame::TOO_BIG.into()))?;
                            self.frame.extend(len.to_le_bytes());
                            self.frame.extend(bytes);
                        }
                    }
                    if self.frame.len() > crate::frame::LIMIT {
                        return Err(InterpError::Trap(crate::frame::TOO_BIG.into()));
                    }
                }
            }
            FrameOp::Present => {
                let bytes = std::mem::take(&mut self.frame);
                self.host.frame(&bytes).map_err(InterpError::Trap)?;
            }
        }
        Ok(Value::Unit)
    }

    /// A host call, out of `eval` so its frame stays small. Strings cross by
    /// copy; one the host returns is a fresh object with count 1.
    #[inline(never)]
    fn call_foreign(
        &mut self,
        f: ForeignId,
        args: &[Local],
        frame: &Frame,
        depth: usize,
    ) -> Result<Value, InterpError> {
        let program = self.program;
        let foreign = program
            .foreign
            .get(f.0 as usize)
            .ok_or(InterpError::Malformed("unknown foreign function"))?;
        let mut values = Vec::with_capacity(args.len());
        for &arg in args {
            values.push(match frame.get(arg)? {
                Value::Float(x) => HostValue::Number(x),
                Value::Int(n) => HostValue::Int(n),
                Value::Bool(b) => HostValue::Bool(b),
                Value::Unit => HostValue::Unit,
                Value::Ptr(addr) if matches!(self.obj(addr)?.body, Body::Handle(..)) => {
                    HostValue::Foreign(self.handle_number(Value::Ptr(addr))?)
                }
                string @ Value::Ptr(_) => {
                    let bytes = self.string_bytes(string)?;
                    HostValue::Str(String::from_utf8_lossy(bytes).into_owned())
                }
            });
        }
        let returned = if foreign.module == tasks::MODULE {
            self.task_call(&foreign.name, &values, depth)?
        } else {
            let answered = self.host.call(&foreign.module, &foreign.name, &values);
            answered.map_err(|message| {
                self.tasks.raised = Stop::HostCall;
                InterpError::Trap(message)
            })?
        };
        match (foreign.ret, returned) {
            (MTy::Float, HostValue::Number(x)) => Ok(Value::Float(self.round(x))),
            (MTy::Int, HostValue::Int(n)) if !self.program.profile.fits_int(n) => {
                Err(InterpError::Trap(INT_OVERFLOW.into()))
            }
            (MTy::Int, HostValue::Int(n)) => Ok(Value::Int(n)),
            (MTy::Bool, HostValue::Bool(b)) => Ok(Value::Bool(b)),
            (MTy::Unit, HostValue::Unit) => Ok(Value::Unit),
            (MTy::Ptr(HeapKind::Str), HostValue::Str(text)) => {
                self.alloc(Body::Text(text.into_bytes()), 1)
            }
            (MTy::Ptr(HeapKind::Handle(drop)), HostValue::Foreign(n)) => {
                self.alloc(Body::Handle(drop, n), 1)
            }
            _ => Err(InterpError::Malformed(
                "host result does not match its type",
            )),
        }
    }

    fn handle_number(&self, value: Value) -> Result<i32, InterpError> {
        match value {
            Value::Ptr(addr) => match self.obj(addr)?.body {
                Body::Handle(_, n) => Ok(n),
                _ => Err(InterpError::Malformed("not a handle")),
            },
            _ => Err(InterpError::Malformed("not a handle")),
        }
    }

    fn round(&self, x: f64) -> f64 {
        self.program.profile.round_float(x)
    }

    /// `int_op`, trapping too where the result leaves the profile's `Int`.
    #[inline(never)]
    fn bin_int(&self, op: IntOp, a: Value, b: Value) -> Result<Value, InterpError> {
        match int_op(op, a, b)? {
            Value::Int(n) if !self.program.profile.fits_int(n) => {
                Err(InterpError::Trap(INT_OVERFLOW.into()))
            }
            result => Ok(result),
        }
    }

    /// `float_op`, rounded to the profile's `Float`.
    #[inline(never)]
    fn bin_float(&self, op: FloatOp, a: Value, b: Value) -> Result<Value, InterpError> {
        match float_op(op, a, b)? {
            Value::Float(x) => Ok(Value::Float(self.round(x))),
            result => Ok(result),
        }
    }

    fn write(&mut self, piece: Piece) -> Value {
        self.line.push(piece);
        Value::Unit
    }

    pub(super) fn retain(&mut self, value: Value) -> Result<Value, InterpError> {
        if let Value::Ptr(addr) = value {
            self.obj(addr)?;
            if let Some(Some(obj)) = self.slots.get_mut(addr)
                && obj.rc != IMMORTAL
            {
                obj.rc += 1;
            }
        }
        Ok(value)
    }

    pub(super) fn release(&mut self, value: Value) -> Result<(), InterpError> {
        let Value::Ptr(addr) = value else {
            return Ok(());
        };
        let mut work = vec![addr];
        while let Some(addr) = work.pop() {
            let Some(slot) = self.slots.get_mut(addr) else {
                return Err(InterpError::Malformed("dangling pointer"));
            };
            let obj = slot.as_mut().ok_or(InterpError::DoubleFree(addr))?;
            match obj.rc {
                IMMORTAL => {}
                1 => {
                    let freed = slot.take().expect("slot checked above");
                    self.live -= 1;
                    work.extend(freed.children());
                    if let Body::Handle(drop, n) = freed.body {
                        self.drop_handle(drop, n)?;
                    }
                }
                _ => obj.rc -= 1,
            }
        }
        Ok(())
    }

    fn drop_handle(&mut self, drop: ForeignId, n: i32) -> Result<(), InterpError> {
        let foreign = self
            .program
            .foreign
            .get(drop.0 as usize)
            .ok_or(InterpError::Malformed("unknown foreign function"))?;
        let args = [HostValue::Foreign(n)];
        if foreign.module == tasks::MODULE && foreign.name == "task-drop" {
            return self.task_call(&foreign.name, &args, 0).map(|_| ());
        }
        self.host
            .call(&foreign.module, &foreign.name, &args)
            .map(|_| ())
            .map_err(InterpError::Trap)
    }

    #[inline(never)]
    fn reuse_record(
        &mut self,
        x: Local,
        fields: &[Expr],
        frame: &mut Frame,
        depth: usize,
    ) -> Result<Value, InterpError> {
        let fields = self.values(fields, frame, depth)?;
        let Value::Ptr(addr) = frame.get(x)? else {
            return Err(InterpError::Malformed("reuse of non-pointer"));
        };
        let obj = self.obj(addr)?;
        if obj.rc != 1 {
            self.release(Value::Ptr(addr))?;
            return self.alloc(Body::Record(fields), 1);
        }
        let Body::Record(old) = &obj.body else {
            return Err(InterpError::Malformed("reuse of non-record"));
        };
        let old = old.clone();
        if let Some(Some(obj)) = self.slots.get_mut(addr) {
            obj.body = Body::Record(fields);
        }
        for field in old {
            self.release(field)?;
        }
        Ok(Value::Ptr(addr))
    }

    /// Moves the taken fields of the record in `x` into their locals. Out of
    /// line so `eval`, which nested source recurses through, keeps its frame
    /// small.
    #[inline(never)]
    fn take_fields(
        &mut self,
        x: Local,
        taken: &[(usize, Local)],
        frame: &mut Frame,
    ) -> Result<(), InterpError> {
        let Value::Ptr(addr) = frame.get(x)? else {
            return Err(InterpError::Malformed("take from a non-pointer"));
        };
        let obj = self.obj(addr)?;
        let Body::Record(fields) = &obj.body else {
            return Err(InterpError::Malformed("take from a non-record"));
        };
        let fields = fields.clone();
        let mut values = Vec::with_capacity(taken.len());
        for &(i, bind) in taken {
            let value = fields.get(i).ok_or(InterpError::Malformed("field index"))?;
            values.push((bind, *value));
        }
        if obj.rc == 1 {
            for (i, field) in fields.iter().enumerate() {
                if taken.iter().all(|&(t, _)| t != i) {
                    self.release(*field)?;
                }
            }
        } else {
            for &(_, value) in &values {
                self.retain(value)?;
            }
            self.release(Value::Ptr(addr))?;
            frame.locals.insert(x, Value::Unit);
        }
        frame.locals.extend(values);
        Ok(())
    }

    pub(super) fn call(
        &mut self,
        mut pending: Pending,
        depth: usize,
    ) -> Result<Value, InterpError> {
        if depth > self.max_depth {
            self.tasks.raised = Stop::StackOverflow;
            return Err(InterpError::Trap(STACK_OVERFLOW.into()));
        }
        loop {
            let func = self
                .program
                .funcs
                .get(pending.func.0 as usize)
                .ok_or(InterpError::Malformed("unknown function"))?;
            let mut frame = Frame {
                locals: func.params.iter().map(|p| p.0).zip(pending.args).collect(),
                env: func.env.as_ref().map(|e| e.local),
            };
            if let (Some(env), Some(value)) = (&func.env, pending.env) {
                frame.locals.insert(env.local, value);
            }
            match self.eval(&func.body, &mut frame, depth)? {
                Flow::Val(v) => return Ok(v),
                Flow::Tail(next) => pending = next,
            }
        }
    }

    fn value(&mut self, e: &Expr, frame: &mut Frame, depth: usize) -> Result<Value, InterpError> {
        match self.eval(e, frame, depth)? {
            Flow::Val(v) => Ok(v),
            Flow::Tail(_) => Err(InterpError::Malformed("tail call outside tail position")),
        }
    }

    fn values(
        &mut self,
        es: &[Expr],
        frame: &mut Frame,
        depth: usize,
    ) -> Result<Vec<Value>, InterpError> {
        es.iter().map(|e| self.value(e, frame, depth)).collect()
    }

    fn closure_target(&self, closure: Value) -> Result<FuncId, InterpError> {
        match closure {
            Value::Ptr(addr) => match self.obj(addr)?.body {
                Body::Closure(func, _) => Ok(func),
                _ => Err(InterpError::Malformed("not a closure")),
            },
            _ => Err(InterpError::Malformed("not a closure")),
        }
    }

    fn pending_closure(
        &mut self,
        closure: &Expr,
        args: &[Expr],
        frame: &mut Frame,
        depth: usize,
    ) -> Result<Pending, InterpError> {
        let closure = self.value(closure, frame, depth)?;
        let func = self.closure_target(closure)?;
        let args = self.values(args, frame, depth)?;
        Ok(Pending {
            func,
            env: Some(closure),
            args,
        })
    }

    pub(super) fn field(
        &mut self,
        addr: Value,
        index: usize,
        tag: Option<u32>,
    ) -> Result<Value, InterpError> {
        let value = self.peek(addr, index, tag)?;
        self.retain(value)
    }

    fn peek(&self, addr: Value, index: usize, tag: Option<u32>) -> Result<Value, InterpError> {
        let Value::Ptr(addr) = addr else {
            return Err(InterpError::Malformed("not a pointer"));
        };
        let value = match (&self.obj(addr)?.body, tag) {
            (Body::Record(fields), None) => fields.get(index),
            (Body::Variant(t, fields), Some(want)) if *t == want => fields.get(index),
            _ => None,
        }
        .copied()
        .ok_or(InterpError::Malformed("bad field access"))?;
        Ok(value)
    }

    /// Moves the fields of the variant in `x` into `binds`. Out of line so
    /// `eval`, which nested source recurses through, keeps its frame small.
    #[inline(never)]
    fn unpack(
        &mut self,
        x: Local,
        tag: u32,
        binds: &[Local],
        frame: &mut Frame,
    ) -> Result<(), InterpError> {
        let Value::Ptr(addr) = frame.get(x)? else {
            return Err(InterpError::Malformed("unpack of non-pointer"));
        };
        let obj = self.obj(addr)?;
        let Body::Variant(t, fields) = &obj.body else {
            return Err(InterpError::Malformed("unpack of non-variant"));
        };
        if *t != tag || fields.len() != binds.len() {
            return Err(InterpError::Malformed("unpack tag"));
        }
        let fields = fields.clone();
        if obj.rc == 1 {
            if let Some(Some(obj)) = self.slots.get_mut(addr) {
                obj.body = Body::Variant(tag, Vec::new());
            }
        } else {
            for field in &fields {
                self.retain(*field)?;
            }
            self.release(Value::Ptr(addr))?;
            frame.locals.insert(x, Value::Unit);
        }
        frame.locals.extend(binds.iter().copied().zip(fields));
        Ok(())
    }

    /// Evaluates `e` with an explicit stack of the nodes waiting on an operand,
    /// so a long chain of operators takes no more stack than a short one. A
    /// left-associative chain nests down its leading operands (and, once
    /// lowered to let-bindings, down each `Let`'s right-hand side), and a right
    /// operand is pushed the same way, so no operator recurses.
    ///
    /// Each node's operands still run left to right, and an `If` still runs
    /// only the branch its condition picks, so short-circuiting is unchanged.
    fn eval(&mut self, e: &Expr, frame: &mut Frame, depth: usize) -> Result<Flow, InterpError> {
        let mut waiting = Vec::new();
        let mut node = e;
        loop {
            while let Some(first) = node.leading_operand() {
                waiting.push(OperandWait::First(node));
                node = first;
            }
            let mut flow = self.eval_node(node, frame, depth)?;
            loop {
                let Some(wait) = waiting.pop() else {
                    return Ok(flow);
                };
                let Flow::Val(value) = flow else {
                    return Err(InterpError::Malformed("tail call outside tail position"));
                };
                match self.resume(wait, value, frame)? {
                    OperandStep::Next(next) => {
                        node = next;
                        break;
                    }
                    OperandStep::Right(wait, next) => {
                        waiting.push(wait);
                        node = next;
                        break;
                    }
                    OperandStep::Done(done) => flow = Flow::Val(done),
                }
            }
        }
    }

    /// What a waiting node does once the operand it waited on has a value.
    #[inline(never)]
    fn resume<'e>(
        &mut self,
        wait: OperandWait<'e, Value>,
        value: Value,
        frame: &mut Frame,
    ) -> Result<OperandStep<'e, Value>, InterpError> {
        Ok(match wait {
            OperandWait::First(Expr::Let(x, _, body)) => {
                frame.locals.insert(*x, value);
                OperandStep::Next(body)
            }
            OperandWait::First(Expr::If(_, then, otherwise)) => {
                let Value::Bool(c) = value else {
                    return Err(InterpError::Malformed("if condition"));
                };
                OperandStep::Next(if c { then } else { otherwise })
            }
            OperandWait::First(
                node @ (Expr::BinInt(_, _, right)
                | Expr::BinFloat(_, _, right)
                | Expr::Cmp(_, _, right)),
            ) => OperandStep::Right(OperandWait::Second(node, value), right),
            OperandWait::First(node) => {
                OperandStep::Done(convert(self.program.profile, node, value)?)
            }
            OperandWait::Second(Expr::BinInt(op, _, _), a) => {
                OperandStep::Done(self.bin_int(*op, a, value)?)
            }
            OperandWait::Second(Expr::BinFloat(op, _, _), a) => {
                OperandStep::Done(self.bin_float(*op, a, value)?)
            }
            OperandWait::Second(Expr::Cmp(op, _, _), a) => {
                OperandStep::Done(compare(*op, a, value)?)
            }
            OperandWait::Second(..) => return Err(InterpError::Malformed("not a binary operator")),
        })
    }

    /// A node with no operand to wait on first: everything `eval` does not
    /// walk itself.
    #[inline(never)]
    fn eval_node(
        &mut self,
        e: &Expr,
        frame: &mut Frame,
        depth: usize,
    ) -> Result<Flow, InterpError> {
        let value = match e {
            Expr::Const(c) => match *c {
                Const::Int(n) => Value::Int(n),
                Const::Float(x) => Value::Float(self.round(x)),
                Const::Bool(b) => Value::Bool(b),
                Const::Unit => Value::Unit,
            },
            Expr::Local(x) => frame.get(*x)?,
            Expr::Let(..)
            | Expr::BinInt(..)
            | Expr::BinFloat(..)
            | Expr::IntToFloat(_)
            | Expr::FloatFn(..)
            | Expr::Cmp(..)
            | Expr::If(..) => unreachable!("`eval` walks every node with a leading operand"),
            Expr::Switch(x, arms, default) => {
                let Value::Ptr(addr) = frame.get(*x)? else {
                    return Err(InterpError::Malformed("switch scrutinee"));
                };
                let Body::Variant(tag, _) = self.obj(addr)?.body else {
                    return Err(InterpError::Malformed("switch scrutinee"));
                };
                let arm = arms
                    .iter()
                    .find(|(t, _)| *t == tag)
                    .map_or(&**default, |a| &a.1);
                return self.eval(arm, frame, depth);
            }
            Expr::CallDirect(f, args) => {
                let args = self.values(args, frame, depth)?;
                let pending = Pending {
                    func: *f,
                    env: None,
                    args,
                };
                self.call(pending, depth + 1)?
            }
            Expr::CallClosure(closure, args) => {
                let pending = self.pending_closure(closure, args, frame, depth)?;
                self.call(pending, depth + 1)?
            }
            Expr::TailCall(Callee::Direct(f), args) => {
                let args = self.values(args, frame, depth)?;
                return Ok(Flow::Tail(Pending {
                    func: *f,
                    env: None,
                    args,
                }));
            }
            Expr::TailCall(Callee::Closure(closure), args) => {
                return Ok(Flow::Tail(
                    self.pending_closure(closure, args, frame, depth)?,
                ));
            }
            Expr::MakeClosure(f, captures) => {
                let captures = self.values(captures, frame, depth)?;
                self.alloc(Body::Closure(*f, captures), 1)?
            }
            Expr::Capture(i) => {
                let env = frame.env.ok_or(InterpError::Malformed("no env"))?;
                let Value::Ptr(addr) = frame.get(env)? else {
                    return Err(InterpError::Malformed("env"));
                };
                let Body::Closure(_, captures) = &self.obj(addr)?.body else {
                    return Err(InterpError::Malformed("env"));
                };
                let value = *captures.get(*i).ok_or(InterpError::Malformed("capture"))?;
                self.retain(value)?
            }
            Expr::AllocRecord(_, fields) => {
                let constant = fields.iter().all(|f| matches!(f, Expr::Const(_)));
                let fields = self.values(fields, frame, depth)?;
                if constant {
                    self.constant_record(fields)?
                } else {
                    self.alloc(Body::Record(fields), 1)?
                }
            }
            Expr::Field(x, i) => {
                let record = frame.get(*x)?;
                self.field(record, *i, None)?
            }
            Expr::Peek(load) => match **load {
                Expr::Field(x, i) => self.peek(frame.get(x)?, i, None)?,
                Expr::Payload(x, tag, i) => self.peek(frame.get(x)?, i, Some(tag))?,
                _ => return Err(InterpError::Malformed("peek of no load")),
            },
            Expr::AllocVariant(_, tag, fields) => {
                let fields = self.values(fields, frame, depth)?;
                self.alloc(Body::Variant(*tag, fields), 1)?
            }
            Expr::Unpack(x, tag, binds, body) => {
                self.unpack(*x, *tag, binds, frame)?;
                return self.eval(body, frame, depth);
            }
            Expr::ReuseVariant(x, _, tag, fields) => {
                let fields = self.values(fields, frame, depth)?;
                match frame.get(*x)? {
                    Value::Ptr(addr) => {
                        if let Some(Some(obj)) = self.slots.get_mut(addr) {
                            obj.body = Body::Variant(*tag, fields);
                        }
                        Value::Ptr(addr)
                    }
                    _ => self.alloc(Body::Variant(*tag, fields), 1)?,
                }
            }
            Expr::ReuseRecord(x, _, fields) => self.reuse_record(*x, fields, frame, depth)?,
            Expr::TakeFields(x, taken, body) => {
                self.take_fields(*x, taken, frame)?;
                return self.eval(body, frame, depth);
            }
            Expr::RefillRecord(x, _, fields) => {
                let fields = self.values(fields, frame, depth)?;
                match frame.get(*x)? {
                    Value::Ptr(addr) => {
                        if let Some(Some(obj)) = self.slots.get_mut(addr) {
                            obj.body = Body::Record(fields);
                        }
                        Value::Ptr(addr)
                    }
                    _ => self.alloc(Body::Record(fields), 1)?,
                }
            }
            Expr::SetField(x, i, value) => {
                let value = self.value(value, frame, depth)?;
                let Value::Ptr(addr) = frame.get(*x)? else {
                    return Err(InterpError::Malformed("set of a non-pointer"));
                };
                let Some(Some(Obj {
                    body: Body::Record(fields),
                    ..
                })) = self.slots.get_mut(addr)
                else {
                    return Err(InterpError::Malformed("set of a non-record"));
                };
                let old = std::mem::replace(
                    fields
                        .get_mut(*i)
                        .ok_or(InterpError::Malformed("set of a missing field"))?,
                    value,
                );
                self.release(old)?;
                Value::Unit
            }
            Expr::Free(x) => {
                if let Value::Ptr(addr) = frame.get(*x)? {
                    self.slots[addr] = None;
                    self.live -= 1;
                }
                Value::Unit
            }
            Expr::Payload(x, tag, i) => {
                let variant = frame.get(*x)?;
                self.field(variant, *i, Some(*tag))?
            }
            Expr::StrLit(d) => match self.strings.get(d) {
                Some(&addr) => Value::Ptr(addr),
                None => {
                    let Value::Ptr(addr) = self.alloc(Body::Str(*d), IMMORTAL)? else {
                        unreachable!("alloc returns a pointer");
                    };
                    self.strings.insert(*d, addr);
                    Value::Ptr(addr)
                }
            },
            Expr::Addr(x) => match frame.get(*x)? {
                Value::Ptr(addr) => Value::Int(addr as i64),
                _ => return Err(InterpError::Malformed("address of a non-pointer")),
            },
            Expr::Shared(x) => match frame.get(*x)? {
                Value::Ptr(addr) => {
                    let rc = self.obj(addr)?.rc;
                    Value::Bool(rc != IMMORTAL && rc > 1)
                }
                _ => return Err(InterpError::Malformed("sharing of a non-pointer")),
            },
            Expr::Retain(x, _) => match frame.get(*x)? {
                Value::Int(addr) => self.retain(Value::Ptr(addr as usize))?,
                _ => return Err(InterpError::Malformed("retain of a non-address")),
            },
            Expr::KeepStr(s) => {
                let held = frame.get(*s)?;
                let Value::Ptr(addr) = held else {
                    return Err(InterpError::Malformed("not a string"));
                };
                if self.obj(addr)?.rc == IMMORTAL {
                    let bytes = self.string_bytes(held)?.to_vec();
                    self.alloc(Body::Text(bytes), 1)?
                } else {
                    self.retain(held)?
                }
            }
            Expr::MethodKey(c) => {
                let func = self.closure_target(frame.get(*c)?)?;
                let key = self
                    .program
                    .method_sites
                    .iter()
                    .find(|site| site.func == func)
                    .map(|site| site.key)
                    .ok_or_else(|| InterpError::Trap("this closure is not a method".into()))?;
                return self.eval_node(&Expr::StrLit(key), frame, depth);
            }
            Expr::StrEq(..)
            | Expr::HandleEq(..)
            | Expr::StrLen(_)
            | Expr::StrByte(..)
            | Expr::StrChars(_)
            | Expr::StrChar(..)
            | Expr::StrJoin(..)
            | Expr::StrSlice(..)
            | Expr::Write(_) => {
                return self.text_op(e, frame, depth).map(Flow::Val);
            }
            Expr::CallForeign(f, args) => self.call_foreign(*f, args, frame, depth)?,
            Expr::Frame(op) => self.frame_op(op, frame)?,
            Expr::Dup(x) => {
                self.retain(frame.get(*x)?)?;
                Value::Unit
            }
            Expr::Drop(x) => {
                self.release(frame.get(*x)?)?;
                Value::Unit
            }
            Expr::Trap(message) => return Err(InterpError::Trap(message.clone())),
            Expr::TrapText(s) => {
                let message = String::from_utf8_lossy(self.string_bytes(frame.get(*s)?)?);
                return Err(InterpError::Trap(message.into_owned()));
            }
            Expr::Site(..) => Value::Unit,
        };
        Ok(Flow::Val(value))
    }
}
