use std::collections::HashMap;

use crate::host::{Host, HostValue, NoHost};
use crate::mir::*;

const IMMORTAL: u32 = u32::MAX;
/// Debug-build interpreter frames are large; callers with deep recursion
/// should raise the limit via `run_with_depth` and grow their own stack.
const DEFAULT_MAX_DEPTH: usize = 128;
/// Most heap objects one run may allocate. Slots are never reused, so this
/// bounds the interpreter's memory however a crafted program loops.
const MAX_OBJECTS: usize = 1 << 22;

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Value {
    Int(i64),
    Float(f64),
    Bool(bool),
    Unit,
    Ptr(usize),
}

#[derive(Debug, Clone, PartialEq)]
pub enum InterpError {
    Trap(String),
    DoubleFree(usize),
    UseAfterFree(usize),
    /// The program holds more than `MAX_OBJECTS` heap objects.
    OutOfMemory,
    Malformed(&'static str),
}

/// A piece of a printed line: the host formats numbers, so they stay numbers.
/// An `Int` stays an `i64` so none of its digits are lost.
#[derive(Debug, Clone, PartialEq)]
pub enum Piece {
    Number(f64),
    Int(i64),
    Text(Vec<u8>),
}

/// `printed` holds the lines the program wrote with `Write`, before its root
/// value was shown. `live_allocations` counts heap objects still allocated when the entry
/// function returned, including its result if that is a pointer.
/// `allocations` counts every non-immortal object ever allocated.
/// `root_string` holds the bytes of the entry's result when it is a string.
#[derive(Debug, Clone, PartialEq)]
pub struct Outcome {
    pub value: Value,
    pub live_allocations: usize,
    pub allocations: usize,
    pub root_string: Option<Vec<u8>>,
    pub printed: Vec<Vec<Piece>>,
}

pub fn run(program: &Program) -> Result<Outcome, InterpError> {
    run_with_depth(program, DEFAULT_MAX_DEPTH)
}

pub fn run_with_depth(program: &Program, max_depth: usize) -> Result<Outcome, InterpError> {
    run_on(program, max_depth, &mut NoHost)
}

/// Like [`run`], but failing with [`InterpError::OutOfMemory`] past `max_objects`
/// heap objects instead of [`MAX_OBJECTS`].
pub fn run_with_object_limit(
    program: &Program,
    max_objects: usize,
) -> Result<Outcome, InterpError> {
    let mut host = NoHost;
    let mut interp = Interp::new(program, &mut host, DEFAULT_MAX_DEPTH);
    interp.max_objects = max_objects;
    run_entry(program, interp)
}

/// Run `program`, answering its foreign calls from `host`.
pub fn run_with_host(program: &Program, host: &mut dyn Host) -> Result<Outcome, InterpError> {
    run_on(program, DEFAULT_MAX_DEPTH, host)
}

fn run_on(
    program: &Program,
    max_depth: usize,
    host: &mut dyn Host,
) -> Result<Outcome, InterpError> {
    run_entry(program, Interp::new(program, host, max_depth))
}

fn run_entry(program: &Program, mut interp: Interp) -> Result<Outcome, InterpError> {
    let entry = Pending {
        func: program.entry,
        env: None,
        args: Vec::new(),
    };
    let value = interp.call(entry, 0)?;
    let root_string = interp.root_string(value)?;
    Ok(Outcome {
        value,
        root_string,
        live_allocations: interp.live,
        allocations: interp.allocations,
        printed: interp.printed,
    })
}

/// An interactive program driven the way a host drives its wasm exports
/// (ADR 0015): `setup` once, then `update` and `draw` on the model it returns.
/// The model and every event the host builds are owned references it must
/// hand back (`update` consumes them) or release.
pub struct Session<'p> {
    interp: Interp<'p>,
    interactive: &'p Interactive,
    update: Value,
    draw: Value,
    sites: Value,
}

/// What `refresh` made of a snapshot: the model rebuilt in this program, or
/// the parts of the reason it could not be.
#[derive(Debug, Clone, PartialEq)]
pub enum Refresh {
    Refreshed(Value),
    Reset(Vec<String>),
}

impl<'p> Session<'p> {
    /// Run the program's top level once. The model comes back with count 1.
    pub fn setup(
        program: &'p Program,
        host: &'p mut dyn Host,
    ) -> Result<(Self, Value), InterpError> {
        let interactive = program
            .interactive
            .as_ref()
            .ok_or(InterpError::Malformed("not an interactive program"))?;
        let mut interp = Interp::new(program, host, DEFAULT_MAX_DEPTH);
        let entry = Pending {
            func: program.entry,
            env: None,
            args: Vec::new(),
        };
        let root = interp.call(entry, 0)?;
        let draw = interp.field(root, interactive.draw_slot, None)?;
        let model = interp.field(root, interactive.init_slot, None)?;
        let update = interp.field(root, interactive.update_slot, None)?;
        let sites = interp.field(root, interactive.sites_slot, None)?;
        interp.release(root)?;
        let session = Session {
            interp,
            interactive,
            update,
            draw,
            sites,
        };
        Ok((session, model))
    }

    /// The event `label` built by its exported constructor, owned by the host
    /// with count 1. `args` are the payload as the host passes it; a string
    /// argument is consumed.
    pub fn event(&mut self, label: &str, args: Vec<Value>) -> Result<Value, InterpError> {
        let ctor = self
            .interactive
            .events
            .iter()
            .find(|e| e.label == label)
            .ok_or(InterpError::Malformed("update does not handle this event"))?;
        self.call(ctor.func, args)
    }

    /// Whether `update` handles the event `label`: the host is subscribed to it.
    pub fn handles(&self, label: &str) -> bool {
        self.interactive.events.iter().any(|e| e.label == label)
    }

    /// A string with count 1, as a host makes one to hand to a constructor.
    pub fn string(&mut self, text: &str) -> Result<Value, InterpError> {
        self.interp.alloc(Body::Text(text.as_bytes().to_vec()), 1)
    }

    /// Consumes `model` and `event`; returns the new model.
    pub fn update(&mut self, model: Value, event: Value) -> Result<Value, InterpError> {
        let closure = self.interp.retain(self.update)?;
        self.call(self.interactive.update, vec![closure, model, event])
    }

    /// Borrows `model`: the host keeps its reference.
    pub fn draw(&mut self, model: Value) -> Result<(), InterpError> {
        let closure = self.interp.retain(self.draw)?;
        let model = self.interp.retain(model)?;
        self.call(self.interactive.draw, vec![closure, model])
            .map(|_| ())
    }

    pub fn release_model(&mut self, model: Value) -> Result<(), InterpError> {
        self.interp.release(model)
    }

    /// The fields of a record, as a host reads a model.
    pub fn fields(&self, record: Value) -> Result<Vec<Value>, InterpError> {
        let Value::Ptr(addr) = record else {
            return Err(InterpError::Malformed("not a record"));
        };
        match &self.interp.obj(addr)?.body {
            Body::Record(fields) => Ok(fields.clone()),
            _ => Err(InterpError::Malformed("not a record")),
        }
    }

    /// The image of `model`, which it consumes (ADR 0035).
    pub fn snapshot(&mut self, model: Value) -> Result<Value, InterpError> {
        self.call(self.interactive.reload.snapshot, vec![model])
    }

    /// Rebuild a model from `image`, which it consumes, with `fresh`, this
    /// program's own `init`, which it borrows.
    pub fn refresh(&mut self, image: Value, fresh: Value) -> Result<Refresh, InterpError> {
        let reload = &self.interactive.reload;
        let fresh = self.interp.retain(fresh)?;
        let sites = self.interp.retain(self.sites)?;
        let outcome = self.call(reload.refresh, vec![image, fresh, sites])?;
        let Value::Ptr(at) = outcome else {
            return Err(InterpError::Malformed("refresh returned a non-pointer"));
        };
        let (tag, held) = match &self.interp.obj(at)?.body {
            Body::Variant(tag, fields) => (*tag, fields[0]),
            _ => return Err(InterpError::Malformed("refresh returned a non-variant")),
        };
        let held = self.interp.retain(held)?;
        self.interp.release(outcome)?;
        if tag == REFRESHED {
            return Ok(Refresh::Refreshed(held));
        }
        let mut parts = Vec::new();
        loop {
            let reason = self.interp.retain(held)?;
            let part = self.call(
                self.interactive.reload.part,
                vec![reason, Value::Int(parts.len() as i64)],
            )?;
            let text = String::from_utf8_lossy(self.interp.string_bytes(part)?).into_owned();
            self.interp.release(part)?;
            if text.is_empty() {
                break;
            }
            parts.push(text);
        }
        self.interp.release(held)?;
        Ok(Refresh::Reset(parts))
    }

    /// Swap this session's program for the recompiled `next` over the same
    /// heap, carrying `model` across by snapshot and refresh (ADR 0035). The
    /// model that comes back is the refreshed one, or `next`'s own `init`
    /// with the reason it could not be refreshed.
    pub fn reload(
        &mut self,
        next: &'p Program,
        model: Value,
    ) -> Result<(Value, Option<Vec<String>>), InterpError> {
        let image = self.snapshot(model)?;
        for old in [self.update, self.draw, self.sites] {
            self.interp.release(old)?;
        }
        self.interp.freeze_literals();
        self.interp.program = next;
        self.interactive = next
            .interactive
            .as_ref()
            .ok_or(InterpError::Malformed("not an interactive program"))?;
        let entry = Pending {
            func: next.entry,
            env: None,
            args: Vec::new(),
        };
        let root = self.interp.call(entry, 0)?;
        let interactive = self.interactive;
        self.draw = self.interp.field(root, interactive.draw_slot, None)?;
        let fresh = self.interp.field(root, interactive.init_slot, None)?;
        self.update = self.interp.field(root, interactive.update_slot, None)?;
        self.sites = self.interp.field(root, interactive.sites_slot, None)?;
        self.interp.release(root)?;
        match self.refresh(image, fresh)? {
            Refresh::Refreshed(model) => {
                self.interp.release(fresh)?;
                Ok((model, None))
            }
            Refresh::Reset(reason) => Ok((fresh, Some(reason))),
        }
    }

    /// Release the stored closures and return the number of objects still live.
    pub fn shutdown(mut self) -> Result<usize, InterpError> {
        self.interp.release(self.update)?;
        self.interp.release(self.draw)?;
        self.interp.release(self.sites)?;
        Ok(self.interp.live)
    }

    /// The number of heap objects live now.
    pub fn live(&self) -> usize {
        self.interp.live
    }

    fn call(&mut self, func: FuncId, args: Vec<Value>) -> Result<Value, InterpError> {
        let pending = Pending {
            func,
            env: None,
            args,
        };
        self.interp.call(pending, 0)
    }
}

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

enum Body {
    Record(Vec<Value>),
    Variant(u32, Vec<Value>),
    Str(DataId),
    /// A string the host returned.
    Text(Vec<u8>),
    Closure(FuncId, Vec<Value>),
    /// A host handle: its `<type>-drop` import and the host's number.
    Handle(ForeignId, i32),
}

struct Obj {
    rc: u32,
    body: Body,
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

struct Pending {
    func: FuncId,
    env: Option<Value>,
    args: Vec<Value>,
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

struct Interp<'p> {
    program: &'p Program,
    host: &'p mut dyn Host,
    max_depth: usize,
    max_objects: usize,
    slots: Vec<Option<Obj>>,
    live: usize,
    allocations: usize,
    strings: HashMap<DataId, usize>,
    /// The immortal record built from each distinct set of constant fields,
    /// as the wasm backend does: one object, not an allocation per evaluation.
    constant_records: Vec<(Vec<Value>, usize)>,
    line: Vec<Piece>,
    printed: Vec<Vec<Piece>>,
    /// The frame being encoded (`frame.rs`).
    frame: Vec<u8>,
}

impl<'p> Interp<'p> {
    fn new(program: &'p Program, host: &'p mut dyn Host, max_depth: usize) -> Interp<'p> {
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
            printed: Vec::new(),
            frame: Vec::new(),
        }
    }

    /// Turn each string literal into a string of its own bytes, so it still
    /// reads right once the program whose data table it indexes is gone.
    fn freeze_literals(&mut self) {
        let program = self.program;
        for obj in self.slots.iter_mut().flatten() {
            if let Body::Str(data) = obj.body {
                obj.body = Body::Text(program.data[data.0 as usize].clone());
            }
        }
        self.strings.clear();
    }

    fn alloc(&mut self, body: Body, rc: u32) -> Result<Value, InterpError> {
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

    fn obj(&self, addr: usize) -> Result<&Obj, InterpError> {
        match self.slots.get(addr) {
            Some(Some(obj)) => Ok(obj),
            Some(None) => Err(InterpError::UseAfterFree(addr)),
            None => Err(InterpError::Malformed("dangling pointer")),
        }
    }

    fn root_string(&self, value: Value) -> Result<Option<Vec<u8>>, InterpError> {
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

    fn string_bytes(&self, value: Value) -> Result<&[u8], InterpError> {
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
                position
                    .checked_sub(1)
                    .and_then(|at| usize::try_from(at).ok())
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
                let one = position
                    .checked_sub(1)
                    .and_then(|at| usize::try_from(at).ok())
                    .and_then(|at| code_point(bytes, at))
                    .ok_or_else(|| InterpError::Trap(BYTE_OUT_OF_RANGE.to_string()))?
                    .to_vec();
                self.alloc(Body::Text(one), 1)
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
        let returned = self
            .host
            .call(&foreign.module, &foreign.name, &values)
            .map_err(InterpError::Trap)?;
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

    fn retain(&mut self, value: Value) -> Result<Value, InterpError> {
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

    fn release(&mut self, value: Value) -> Result<(), InterpError> {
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
        self.host
            .call(&foreign.module, &foreign.name, &[HostValue::Foreign(n)])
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

    fn hollow(&mut self, x: Local, frame: &Frame) -> Result<Value, InterpError> {
        let Value::Ptr(addr) = frame.get(x)? else {
            return Err(InterpError::Malformed("hollow of non-pointer"));
        };
        let obj = self.obj(addr)?;
        if obj.rc != 1 {
            self.release(Value::Ptr(addr))?;
            return Ok(Value::Unit);
        }
        let Body::Record(old) = &obj.body else {
            return Err(InterpError::Malformed("hollow of non-record"));
        };
        let old = old.clone();
        for field in old {
            self.release(field)?;
        }
        Ok(Value::Ptr(addr))
    }

    fn call(&mut self, mut pending: Pending, depth: usize) -> Result<Value, InterpError> {
        if depth > self.max_depth {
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

    fn field(&mut self, addr: Value, index: usize, tag: Option<u32>) -> Result<Value, InterpError> {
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
        self.retain(value)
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
            Expr::Hollow(x) => self.hollow(*x, frame)?,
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
            | Expr::Write(_) => {
                return self.text_op(e, frame, depth).map(Flow::Val);
            }
            Expr::CallForeign(f, args) => self.call_foreign(*f, args, frame)?,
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
            Expr::Site(..) => Value::Unit,
        };
        Ok(Flow::Val(value))
    }
}

#[inline(never)]
fn int_op(op: IntOp, a: Value, b: Value) -> Result<Value, InterpError> {
    let (Value::Int(a), Value::Int(b)) = (a, b) else {
        return Err(InterpError::Malformed("int operands"));
    };
    let result = match op {
        IntOp::Add => a.checked_add(b),
        IntOp::Sub => a.checked_sub(b),
        IntOp::Mul => a.checked_mul(b),
        IntOp::Div | IntOp::FloorDiv | IntOp::Mod if b == 0 => {
            return Err(InterpError::Trap(DIVISION_BY_ZERO.into()));
        }
        IntOp::Div => a.checked_div(b),
        IntOp::FloorDiv => floor_div(a, b),
        IntOp::Mod => floor_mod(a, b),
    };
    result
        .map(Value::Int)
        .ok_or_else(|| InterpError::Trap(INT_OVERFLOW.into()))
}

/// `a // b`, rounding toward negative infinity. `None` on overflow
/// (`i64::MIN // -1`) or a zero divisor.
#[inline(never)]
fn floor_div(a: i64, b: i64) -> Option<i64> {
    let quotient = a.checked_div(b)?;
    let remainder = a % b;
    Some(if remainder != 0 && (remainder < 0) != (b < 0) {
        quotient - 1
    } else {
        quotient
    })
}

/// `a % b`, with the sign of `b`. `None` for a zero divisor.
#[inline(never)]
fn floor_mod(a: i64, b: i64) -> Option<i64> {
    if b == -1 {
        return Some(0);
    }
    let remainder = a.checked_rem(b)?;
    Some(if remainder != 0 && (remainder < 0) != (b < 0) {
        remainder + b
    } else {
        remainder
    })
}

/// An `IntToFloat` or `FloatFn` node applied to its operand's value.
#[inline(never)]
fn convert(profile: Profile, node: &Expr, value: Value) -> Result<Value, InterpError> {
    match (node, value) {
        (Expr::IntToFloat(_), Value::Int(n)) => Ok(Value::Float(profile.round_float(n as f64))),
        (Expr::FloatFn(FloatFn::Sqrt, _), Value::Float(x)) => {
            Ok(Value::Float(profile.round_float(x.sqrt())))
        }
        (Expr::FloatFn(FloatFn::Truncate, _), Value::Float(x)) => {
            let whole = x.trunc();
            // `-2^63 <= whole < 2^63` is false for NaN too.
            if (-TWO_POW_63..TWO_POW_63).contains(&whole) && profile.fits_int(whole as i64) {
                Ok(Value::Int(whole as i64))
            } else {
                Err(InterpError::Trap(NOT_A_WHOLE_NUMBER.into()))
            }
        }
        _ => Err(InterpError::Malformed("conversion of the wrong type")),
    }
}

const TWO_POW_63: f64 = 9_223_372_036_854_775_808.0;

fn float_op(op: FloatOp, a: Value, b: Value) -> Result<Value, InterpError> {
    let (Value::Float(a), Value::Float(b)) = (a, b) else {
        return Err(InterpError::Malformed("float operands"));
    };
    Ok(Value::Float(match op {
        FloatOp::Add => a + b,
        FloatOp::Sub => a - b,
        FloatOp::Mul => a * b,
        FloatOp::Div => a / b,
        FloatOp::FloorDiv => floor_div_float(a, b),
        FloatOp::Mod => mod_float(a, b),
    }))
}

/// CPython's `float_divmod` (`Objects/floatobject.c`), minus its zero-divisor
/// error: Rust's `%` on `f64` is C's `fmod`.
fn divmod_float(a: f64, b: f64) -> (f64, f64) {
    let mut modulus = a % b;
    let mut quotient = (a - modulus) / b;
    if modulus != 0.0 {
        if (b < 0.0) != (modulus < 0.0) {
            modulus += b;
            quotient -= 1.0;
        }
    } else {
        modulus = 0.0_f64.copysign(b);
    }
    let floored = if quotient != 0.0 {
        let floor = quotient.floor();
        if quotient - floor > 0.5 {
            floor + 1.0
        } else {
            floor
        }
    } else {
        0.0_f64.copysign(a / b)
    };
    (floored, modulus)
}

fn floor_div_float(a: f64, b: f64) -> f64 {
    if b == 0.0 {
        a / b
    } else {
        divmod_float(a, b).0
    }
}

fn mod_float(a: f64, b: f64) -> f64 {
    divmod_float(a, b).1
}

fn compare(op: CmpOp, a: Value, b: Value) -> Result<Value, InterpError> {
    use std::cmp::Ordering::*;
    let ord = match (a, b) {
        (Value::Int(a), Value::Int(b)) => a.partial_cmp(&b),
        (Value::Float(a), Value::Float(b)) => a.partial_cmp(&b),
        _ => return Err(InterpError::Malformed("comparison operands")),
    };
    Ok(Value::Bool(match op {
        CmpOp::Eq => ord == Some(Equal),
        CmpOp::Ne => ord != Some(Equal),
        CmpOp::Lt => ord == Some(Less),
        CmpOp::Le => matches!(ord, Some(Less | Equal)),
        CmpOp::Gt => ord == Some(Greater),
        CmpOp::Ge => matches!(ord, Some(Greater | Equal)),
    }))
}

#[cfg(kani)]
mod proofs {
    use super::*;

    fn any_int_op() -> IntOp {
        match kani::any::<u8>() % 6 {
            0 => IntOp::Add,
            1 => IntOp::Sub,
            2 => IntOp::Mul,
            3 => IntOp::Div,
            4 => IntOp::FloorDiv,
            _ => IntOp::Mod,
        }
    }

    fn any_cmp_op() -> CmpOp {
        match kani::any::<u8>() % 6 {
            0 => CmpOp::Eq,
            1 => CmpOp::Ne,
            2 => CmpOp::Lt,
            3 => CmpOp::Le,
            4 => CmpOp::Gt,
            _ => CmpOp::Ge,
        }
    }

    fn as_bool(result: Result<Value, InterpError>) -> bool {
        match result {
            Ok(Value::Bool(b)) => b,
            _ => panic!("comparison of like operands yields a bool"),
        }
    }

    fn any_i64() -> (i64, i64) {
        (kani::any(), kani::any())
    }

    fn traps(op: IntOp, a: i64, b: i64) -> bool {
        matches!(
            int_op(op, Value::Int(a), Value::Int(b)),
            Err(InterpError::Trap(_))
        )
    }

    // The 64-bit multiply and divide circuits are intractable for CBMC when
    // `int_op` is compared against a second computation of the same quotient,
    // so the trap conditions are stated structurally and the rounding laws are
    // checked on small operands and the edge cases below.

    #[kani::proof]
    fn int_mul_traps_exactly_on_overflow() {
        let (a, b) = any_i64();
        assert_eq!(traps(IntOp::Mul, a, b), a.checked_mul(b).is_none());
    }

    #[kani::proof]
    fn int_div_traps_exactly_on_zero_or_min_by_minus_one() {
        let (a, b) = any_i64();
        let trapped = b == 0 || (a == i64::MIN && b == -1);
        assert_eq!(traps(IntOp::Div, a, b), trapped);
        assert_eq!(traps(IntOp::FloorDiv, a, b), trapped);
    }

    #[kani::proof]
    fn int_mod_traps_exactly_on_zero() {
        let (a, b) = any_i64();
        assert_eq!(traps(IntOp::Mod, a, b), b == 0);
    }

    fn assert_floor_laws(a: i64, b: i64) {
        let q = floor_div(a, b).expect("nonzero divisor, no overflow");
        let r = floor_mod(a, b).expect("nonzero divisor");
        assert_eq!(i128::from(q) * i128::from(b) + i128::from(r), i128::from(a));
        assert!(r == 0 || (r < 0) == (b < 0));
        assert!(r.unsigned_abs() < b.unsigned_abs());
    }

    #[kani::proof]
    fn floor_div_and_mod_round_toward_negative_infinity_on_small_operands() {
        let (a, b): (i8, i8) = (kani::any(), kani::any());
        kani::assume(b != 0);
        assert_floor_laws(i64::from(a), i64::from(b));
    }

    #[kani::proof]
    fn floor_div_and_mod_edge_cases() {
        let edges = [i64::MIN, -2, -1, 0, 1, 2, i64::MAX];
        for a in edges {
            for b in edges {
                if b == 0 {
                    assert_eq!(floor_div(a, b), None);
                    assert_eq!(floor_mod(a, b), None);
                } else if a == i64::MIN && b == -1 {
                    assert_eq!(floor_div(a, b), None);
                    assert_eq!(floor_mod(a, b), Some(0));
                } else {
                    assert_floor_laws(a, b);
                }
            }
        }
    }

    #[kani::proof]
    fn int_add_and_sub_trap_on_overflow() {
        let (a, b): (i64, i64) = (kani::any(), kani::any());
        let add = int_op(IntOp::Add, Value::Int(a), Value::Int(b));
        assert_eq!(add.is_err(), a.checked_add(b).is_none());
        let sub = int_op(IntOp::Sub, Value::Int(a), Value::Int(b));
        assert_eq!(sub.is_err(), a.checked_sub(b).is_none());
    }

    #[kani::proof]
    fn int_op_rejects_non_int_operands() {
        let op = any_int_op();
        let x: i64 = kani::any();
        assert!(matches!(
            int_op(op, Value::Bool(kani::any()), Value::Int(x)),
            Err(InterpError::Malformed(_))
        ));
        assert!(matches!(
            int_op(op, Value::Int(x), Value::Unit),
            Err(InterpError::Malformed(_))
        ));
    }

    #[kani::proof]
    fn int_compare_matches_rust_operators() {
        let (a, b): (i64, i64) = (kani::any(), kani::any());
        let test = |op| as_bool(compare(op, Value::Int(a), Value::Int(b)));
        assert_eq!(test(CmpOp::Eq), a == b);
        assert_eq!(test(CmpOp::Ne), a != b);
        assert_eq!(test(CmpOp::Lt), a < b);
        assert_eq!(test(CmpOp::Le), a <= b);
        assert_eq!(test(CmpOp::Gt), a > b);
        assert_eq!(test(CmpOp::Ge), a >= b);
    }

    #[kani::proof]
    fn float_compare_matches_ieee_including_nan() {
        let (a, b): (f64, f64) = (kani::any(), kani::any());
        let test = |op| as_bool(compare(op, Value::Float(a), Value::Float(b)));
        assert_eq!(test(CmpOp::Eq), a == b);
        assert_eq!(test(CmpOp::Ne), a != b);
        assert_eq!(test(CmpOp::Lt), a < b);
        assert_eq!(test(CmpOp::Le), a <= b);
        assert_eq!(test(CmpOp::Gt), a > b);
        assert_eq!(test(CmpOp::Ge), a >= b);
    }

    #[kani::proof]
    fn compare_rejects_mixed_operands() {
        let op = any_cmp_op();
        assert!(matches!(
            compare(op, Value::Int(kani::any()), Value::Float(kani::any())),
            Err(InterpError::Malformed(_))
        ));
    }
}
