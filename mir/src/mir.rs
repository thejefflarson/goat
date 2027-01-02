use std::collections::{BTreeMap, BTreeSet};

macro_rules! id {
    ($($name:ident),*) => {$(
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub u32);
    )*};
}

id!(Local, FuncId, LayoutId, SigId, DataId, ForeignId);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HeapKind {
    Record(LayoutId),
    Variant(LayoutId),
    Str,
    Closure(SigId),
    List(LayoutId),
    /// A host's `i32` handle, counted like a string. The `ForeignId` is the
    /// host's `<type>-drop` import, which the object calls with its handle
    /// when its count reaches zero.
    Handle(ForeignId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MTy {
    Int,
    Float,
    Bool,
    Unit,
    Ptr(HeapKind),
}

impl MTy {
    pub fn is_ptr(self) -> bool {
        matches!(self, MTy::Ptr(_))
    }

    /// Whether an entry that returns this type has its value dropped after it
    /// is computed. A string root is handed to the host instead.
    pub fn is_discarded_root(self) -> bool {
        matches!(self, MTy::Ptr(kind) if kind != HeapKind::Str)
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Layout {
    Record(Vec<MTy>),
    /// Payload field types of each tag the layout's family uses; any other
    /// tag is absent.
    Variant(BTreeMap<u32, Vec<MTy>>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Sig {
    pub params: Vec<MTy>,
    pub ret: MTy,
}

/// The target a program is lowered for: the widths of `Int` and `Float`
/// (ADR 0001, ADR 0017). Pointers are 4 bytes on every profile (wasm32).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Profile {
    /// `Int` is `i64` and `Float` is `f64`.
    #[default]
    Desktop,
    /// `Int` is `i32` and `Float` is `f32`, for MCUs without an FPU or a
    /// 64-bit word.
    Embedded,
}

impl Profile {
    pub fn fits_int(self, n: i64) -> bool {
        match self {
            Profile::Desktop => true,
            Profile::Embedded => i32::try_from(n).is_ok(),
        }
    }

    /// The message a task that would wait stops the program with.
    pub fn waiting_message(self) -> &'static str {
        match self {
            Profile::Desktop => WAITING_FOR_A_MESSAGE,
            Profile::Embedded => BOARD_CANNOT_WAIT,
        }
    }

    /// `x` as the profile's `Float` holds it: rounded to the nearest `f32` on
    /// the embedded profile. Rounding the `f64` result of one `+ - * /` gives
    /// the correctly rounded `f32` result, so the interpreter models `f32`
    /// arithmetic with it.
    pub fn round_float(self, x: f64) -> f64 {
        match self {
            Profile::Desktop => x,
            Profile::Embedded => f64::from(x as f32),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Program {
    pub profile: Profile,
    pub funcs: Vec<Func>,
    pub entry: FuncId,
    pub layouts: Vec<Layout>,
    pub sigs: Vec<Sig>,
    pub data: Vec<Vec<u8>>,
    /// The host functions the program calls: one wasm import each.
    pub foreign: Vec<ForeignFn>,
    /// Set for an interactive program (ADR 0015).
    pub interactive: Option<Interactive>,
    /// Each function a method literal compiles to, with the key of its site
    /// (ADR 0035): the closures a model holds in method fields run these.
    pub method_sites: Vec<MethodSite>,
    /// Set when `spawn` starts a task on a thread of the host's (ADR 0048): the function
    /// `(job) -> Unit` that calls a task's `() -> Unit` closure, which the host runs on the
    /// new thread through the program's `goat_task_main` export.
    pub task_main: Option<FuncId>,
    /// The range of the user's source to blame for each function written there.
    pub origins: BTreeMap<FuncId, (usize, usize)>,
}

impl Program {
    /// The functions a host or the runtime calls by name rather than through a call node, which
    /// keep the convention every host knows: a parameter is owned.
    pub fn host_called(&self) -> BTreeSet<FuncId> {
        let mut called = BTreeSet::from([self.entry]);
        called.extend(self.task_main);
        called.extend(self.method_sites.iter().map(|site| site.func));
        if let Some(app) = &self.interactive {
            called.extend([app.update, app.draw]);
            called.extend(app.events.iter().map(|event| event.func));
            if let Some(reload) = &app.reload {
                called.extend([reload.snapshot, reload.refresh, reload.part]);
            }
        }
        called
    }
}

/// A function made from a method literal, and the site key it answers to.
#[derive(Debug, Clone, PartialEq)]
pub struct MethodSite {
    pub func: FuncId,
    pub key: DataId,
}

/// What a host needs to drive `init`/`update`/`draw`. The entry function
/// returns a record holding the three values, and a host never sees it: the
/// slots say where `setup` finds each.
#[derive(Debug, Clone, PartialEq)]
pub struct Interactive {
    pub draw_slot: usize,
    pub init_slot: usize,
    pub update_slot: usize,
    /// `(closure, model, event) -> model`: calls the `update` closure.
    pub update: FuncId,
    /// `(closure, model) -> Unit`: calls the `draw` closure and streams the
    /// shapes it returns through the `scene.*` imports.
    pub draw: FuncId,
    /// One constructor per event tag `update` handles. The host is subscribed
    /// to exactly these.
    pub events: Vec<EventCtor>,
    /// The type of the model `init` returns and `update` and `draw` take.
    pub model: MTy,
    /// The root record's slot of the closures `setup` makes for the methods a
    /// refreshed model can be rebound to (ADR 0035).
    pub sites_slot: usize,
    /// Absent on the embedded profile, where a board does not swap programs.
    pub reload: Option<Reload>,
}

/// The functions that carry a model across a reload (ADR 0035). Images are
/// values of the fixed `Node` layout, so any module can read another's.
#[derive(Debug, Clone, PartialEq)]
pub struct Reload {
    /// The `Node` layout of an image.
    pub node: LayoutId,
    /// `(model) -> image`: consumes the model.
    pub snapshot: FuncId,
    /// `(image, fresh, sites) -> outcome`: consumes all three. The outcome is
    /// a variant of layout `outcome`: tag `REFRESHED` holds the rebuilt model,
    /// tag `RESET` holds a reason, a chain of strings that `part` reads.
    pub refresh: FuncId,
    pub outcome: LayoutId,
    /// `(reason, index) -> string`: consumes the reason; the `index`th part, or
    /// the empty string past the end.
    pub part: FuncId,
}

pub const REFRESHED: u32 = 0;
pub const RESET: u32 = 1;

/// `(payload...) -> event`: builds the event `label` from what the host sends
/// (`Tick` a number, a pointer event its `x` and `y`, a key event the
/// `KeyboardEvent.key` string, which it consumes) and returns it owned.
#[derive(Debug, Clone, PartialEq)]
pub struct EventCtor {
    pub label: String,
    pub func: FuncId,
}

/// A host function, identified by the import `module` and `name`. Parameters
/// and result are the boundary types: `Float` (Number), `Bool`, `Unit`,
/// `Ptr(Str)` and `Ptr(Handle)`. A handle crosses as the host's `i32`, not as
/// a pointer.
#[derive(Debug, Clone, PartialEq)]
pub struct ForeignFn {
    pub module: String,
    pub name: String,
    pub params: Vec<MTy>,
    pub ret: MTy,
}

impl ForeignFn {
    /// The `math` and `text` functions the compiler implements itself rather
    /// than importing from the host. The checker has already rejected any
    /// declaration in those modules that is not in `goat_abi::INTRINSICS`.
    pub fn intrinsic(&self) -> Option<Intrinsic> {
        match (self.module.as_str(), self.name.as_str()) {
            ("math", "sqrt") => Some(Intrinsic::Float(FloatFn::Sqrt)),
            ("math", "truncate") => Some(Intrinsic::Float(FloatFn::Truncate)),
            ("text", "byte_length") => Some(Intrinsic::ByteLength),
            ("text", "byte_at") => Some(Intrinsic::ByteAt),
            ("text", "char_count") => Some(Intrinsic::CharCount),
            ("text", "char_at") => Some(Intrinsic::CharAt),
            ("text", "join_text") => Some(Intrinsic::JoinText),
            ("text", "byte_slice") => Some(Intrinsic::ByteSlice),
            _ => None,
        }
    }
}

/// A foreign binding the compiler lowers to a MIR node of its own.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Intrinsic {
    Float(FloatFn),
    ByteLength,
    ByteAt,
    CharCount,
    CharAt,
    JoinText,
    ByteSlice,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Env {
    pub local: Local,
    pub sig: SigId,
    pub captures: Vec<MTy>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Func {
    pub params: Vec<(Local, MTy)>,
    pub env: Option<Env>,
    pub ret: MTy,
    pub body: Block,
    /// The type of every `Let` and `Unpack` binder in `body`. Parameters and
    /// `env` are typed by their own declarations.
    pub locals: BTreeMap<Local, MTy>,
    /// The pointer parameters the function reads and does not own: each caller keeps its
    /// reference to what it passes (ADR 0004).
    pub borrowed: BTreeSet<Local>,
}

impl Func {
    /// Whether each parameter, in order, is borrowed.
    pub fn lent(&self) -> Vec<bool> {
        self.params
            .iter()
            .map(|p| self.borrowed.contains(&p.0))
            .collect()
    }

    pub fn local_ty(&self, x: Local) -> Option<MTy> {
        let param = self.params.iter().find(|(l, _)| *l == x).map(|(_, t)| *t);
        let env = self
            .env
            .as_ref()
            .filter(|env| env.local == x)
            .map(|env| MTy::Ptr(HeapKind::Closure(env.sig)));
        param.or(env).or_else(|| self.locals.get(&x).copied())
    }
}

pub type Block = Expr;

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Const {
    Int(i64),
    Float(f64),
    Bool(bool),
    Unit,
}

/// What an `Int` operation that overflows traps with, what a division or
/// remainder by zero traps with, and what turning a `Float` that has no `Int`
/// (NaN, infinity, out of range) into one traps with (ADR 0017): never a
/// wrapped or saturated result.
pub const INT_OVERFLOW: &str = "this number got too big";

pub use goat_abi::STACK_OVERFLOW;

/// What a program traps with when its heap budget is used up (or a request is
/// too large for any allocator to serve).
pub const HEAP_BUDGET_EXHAUSTED: &str = "the program ran out of memory";
pub const DIVISION_BY_ZERO: &str = "division by zero";
pub const NOT_A_WHOLE_NUMBER: &str = "this number can't be made a whole number";

/// What a `receive` that would have to wait, and a `send` that would, stop the program with on a
/// host that runs a task to the end when it is spawned (ADR 0048).
pub use goat_abi::tasks::WAITING_FOR_A_MESSAGE;

/// What the same stop says on a page that is not cross-origin isolated, which can give a task
/// no thread to wait on.
pub const BROWSER_CANNOT_WAIT: &str = "tasks can't wait for messages here";

/// What the same stop says on the embedded profile, where the wait is a limit of the device (no
/// second task can run) rather than a program nobody answers.
pub const BOARD_CANNOT_WAIT: &str = "tasks can't wait for messages on this device yet";

/// What `StrByte` and `StrChar` trap with when their position is not inside
/// the string.
pub const BYTE_OUT_OF_RANGE: &str = "this position is outside the string";

/// What `StrSlice` traps with, checked in this order.
pub const SLICE_NEGATIVE_COUNT: &str = "a slice can't take fewer than 0 bytes";
pub const SLICE_BEFORE_START: &str = "this slice starts before the text";
pub const SLICE_PAST_END: &str = "this slice goes past the end of the text";
pub const SLICE_CUTS_CHARACTER: &str = "this slice cuts a character in half";

/// Integer arithmetic traps on overflow rather than wrapping. `Div` rounds
/// toward zero; `FloorDiv` and `Mod` round toward negative infinity, so
/// `a == FloorDiv(a, b) * b + Mod(a, b)` and `Mod` takes the divisor's sign.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntOp {
    Add,
    Sub,
    Mul,
    Div,
    FloorDiv,
    Mod,
}

/// A one-operand `Float` function: the primitives the prelude's math builds
/// on. `Sqrt` is a `Float`; `Truncate` drops the fraction and is an `Int`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatFn {
    Sqrt,
    Truncate,
}

/// `FloorDiv` and `Mod` on `Float`s are Python's `//` and `%`: the quotient
/// rounds toward negative infinity and the remainder takes the divisor's sign.
/// A zero divisor follows IEEE: `x // 0` is `x / 0` and `x % 0` is NaN.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
    FloorDiv,
    Mod,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Callee {
    Direct(FuncId),
    Closure(Box<Expr>),
}

/// Text for the host's current output line: `Number` writes a number, `Str`
/// the bytes of a string, `Lit` the bytes of a data-segment string, and `End`
/// finishes the line. Each yields `Unit`, and none may be dropped or reordered.
/// `Str` borrows its operand like `Field` does.
#[derive(Debug, Clone, PartialEq)]
pub enum Write {
    Number(Box<Expr>),
    Str(Local),
    Lit(DataId),
    End,
}

/// What a `CallForeign` and a `Write` do to the world outside the program.
/// Passes that rewrite a function must leave its `effects` unchanged, which
/// `insert_rc` asserts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Effect {
    Foreign(ForeignId),
    Write,
    Frame,
    Store,
}

/// One value a `FrameOp::Put` appends to the frame buffer (ADR 0015, second
/// addendum): the encoding of each is `frame.rs`'s. `Int`, `Float`, `Bool` and `Str`
/// read a local and borrow it, as `Write::Str` does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameItem {
    Byte(u8),
    /// The bytes of a data-segment string.
    Lit(DataId),
    Int(Local),
    Float(Local),
    Bool(Local),
    Str(Local),
}

impl FrameItem {
    /// The local the item reads, if it reads one.
    pub fn local(&self) -> Option<Local> {
        match *self {
            FrameItem::Int(x) | FrameItem::Float(x) | FrameItem::Bool(x) | FrameItem::Str(x) => {
                Some(x)
            }
            FrameItem::Byte(_) | FrameItem::Lit(_) => None,
        }
    }

    pub(crate) fn local_mut(&mut self) -> Option<&mut Local> {
        match self {
            FrameItem::Int(x) | FrameItem::Float(x) | FrameItem::Bool(x) | FrameItem::Str(x) => {
                Some(x)
            }
            FrameItem::Byte(_) | FrameItem::Lit(_) => None,
        }
    }
}

/// The buffer a frame's shapes are encoded into before the host sees them:
/// `Reset` empties it, `Put` appends, and `Present` hands the bytes to the
/// host's `scene.frame` and empties it. Each yields `Unit`, and none may be
/// dropped or reordered.
#[derive(Debug, Clone, PartialEq)]
pub enum FrameOp {
    Reset,
    Put(Vec<FrameItem>),
    Present,
}

/// Using a pointer-typed `Local` moves it; `Field`, `Payload`, `Capture` and
/// `Switch` borrow their operand, and a pointer they load is a fresh owned
/// reference (an implicit `Dup`).
///
/// `Unpack` is the consuming destructure: it moves the fields out of a cell
/// the local solely owns, leaving the local as a reuse token that exactly one
/// of `ReuseVariant` or `Free` must consume.
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Const(Const),
    Local(Local),
    Let(Local, Box<Expr>, Box<Expr>),
    BinInt(IntOp, Box<Expr>, Box<Expr>),
    BinFloat(FloatOp, Box<Expr>, Box<Expr>),
    /// An `Int` widened to the `Float` nearest it.
    IntToFloat(Box<Expr>),
    /// A `Float` primitive; see [`FloatFn`] for the type each gives.
    FloatFn(FloatFn, Box<Expr>),
    Cmp(CmpOp, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Block>, Box<Block>),
    Switch(Local, Vec<(u32, Block)>, Box<Block>),
    CallDirect(FuncId, Vec<Expr>),
    CallClosure(Box<Expr>, Vec<Expr>),
    TailCall(Callee, Vec<Expr>),
    MakeClosure(FuncId, Vec<Expr>),
    Capture(usize),
    AllocRecord(LayoutId, Vec<Expr>),
    Field(Local, usize),
    AllocVariant(LayoutId, u32, Vec<Expr>),
    Payload(Local, u32, usize),
    /// The `Field` or `Payload` load under it, taking no reference to what it loads: the value is
    /// held by the cell it came from, which outlives it. It only binds a borrowed local.
    Peek(Box<Expr>),
    Unpack(Local, u32, Vec<Local>, Box<Expr>),
    ReuseVariant(Local, LayoutId, u32, Vec<Expr>),
    /// A record of the same layout as the local, built from the field values:
    /// the local's cell is overwritten and returned when it is the sole
    /// reference (`rc == 1`), and a fresh cell is allocated otherwise. It moves
    /// the local after evaluating the fields, which may still borrow it.
    ReuseRecord(Local, LayoutId, Vec<Expr>),
    /// The consuming destructure of a record: each listed field moves into its
    /// local, in the one body below. A cell with `rc == 1` releases the fields
    /// it held that are not listed, and the record's local is left as a reuse
    /// token. A shared one has each listed pointer field retained and drops
    /// this reference, and the token is empty. The token must be consumed by
    /// exactly one `RefillRecord` or `Free`.
    TakeFields(Local, Vec<(usize, Local)>, Box<Expr>),
    /// A record of the layout built from the field values: written into the
    /// token's cell when the token holds one, allocated when it is empty.
    /// Consumes the token after evaluating the fields.
    RefillRecord(Local, LayoutId, Vec<Expr>),
    /// Overwrites field `i` of the record a local holds with the value, releases
    /// the value it held, and yields `Unit`. It borrows the record and moves the
    /// value in. The one node that mutates a heap object: a channel's queue is a
    /// field of a record its handle's functions share (ADR 0048). Effectful: it
    /// is never dropped, duplicated or reordered (see `effects`).
    SetField(Local, usize, Box<Expr>),
    Free(Local),
    StrLit(DataId),
    /// Whether two strings hold the same bytes; borrows both operands.
    StrEq(Local, Local),
    /// Whether two handles of one foreign type are the host's same handle;
    /// borrows both operands.
    HandleEq(Local, Local),
    /// The number of UTF-8 bytes in a string; borrows it.
    StrLen(Local),
    /// The byte (`0..=255`) of a string at a 0-based position held in an `Int`
    /// local; borrows the string. A position outside `0..StrLen`, a negative
    /// one included, traps with `BYTE_OUT_OF_RANGE`.
    StrByte(Local, Local),
    /// The number of code points in a string, counted as the bytes that are
    /// not UTF-8 continuation bytes; borrows it.
    StrChars(Local),
    /// A new one-code-point string (`rc = 1`) from the code point at a 0-based
    /// position held in an `Int` local; borrows the string. A position outside
    /// `0..StrChars`, a negative one included, traps with `BYTE_OUT_OF_RANGE`.
    /// A code point is a lead byte and the continuation bytes after it, so the
    /// copy never leaves the string even when it is not valid UTF-8.
    StrChar(Local, Local),
    /// A new string (`rc = 1`) of the first operand's bytes followed by the
    /// second's; borrows both. An empty operand gives the other, retained,
    /// without allocating. A result past the allocator's largest request traps
    /// with `HEAP_BUDGET_EXHAUSTED`.
    StrJoin(Local, Local),
    /// A new string (`rc = 1`) of `count` bytes of the string from the 0-based
    /// `start`; borrows the string and both `Int`s. Mono has already added the
    /// length to a negative `start`, so one still negative traps. Traps, in
    /// this order, on a negative `count` (`SLICE_NEGATIVE_COUNT`), a `start`
    /// below 0 (`SLICE_BEFORE_START`), `start + count` past `StrLen`, however
    /// large (`SLICE_PAST_END`), and a cut that splits a code point
    /// (`SLICE_CUTS_CHARACTER`).
    StrSlice(Local, Local, Local),
    /// The address of the heap object a pointer refers to, as an `Int` that
    /// identifies it for as long as it lives; borrows the pointer.
    Addr(Local),
    /// Whether more than one reference to the object exists, an immortal object
    /// excepted (it is never shared, only static); borrows the pointer.
    Shared(Local),
    /// A new reference to the live object at the address held in an `Int`
    /// local, typed `ty`: the inverse of `Addr`.
    Retain(Local, MTy),
    /// A string that outlives the module that made it, as a reference: a heap
    /// string gains one, a string literal is copied into a heap string with
    /// count one. Borrows the string.
    KeepStr(Local),
    /// The key of the method site a closure was made at, as a string literal;
    /// borrows the closure. Traps for a closure no method site made.
    MethodKey(Local),
    Write(Write),
    Frame(FrameOp),
    /// A call to a host function. Effectful even when it returns `Unit`: it is
    /// never dropped, duplicated, or reordered (see `effects`). Arguments are
    /// locals so that a pointer passed to the host is borrowed for the call,
    /// as `Write::Str` borrows, and the caller keeps its reference. A returned
    /// string is a fresh owned reference.
    CallForeign(ForeignId, Vec<Local>),
    Dup(Local),
    Drop(Local),
    Trap(String),
    /// `Trap` with the text of a string local; borrows it.
    TrapText(Local),
    /// Names the source range `start..end` as the user code now running a
    /// call into the prelude, so a trap inside it can be blamed on that call.
    Site(usize, usize),
}

impl Drop for Program {
    fn drop(&mut self) {
        for func in &mut self.funcs {
            std::mem::replace(&mut func.body, Expr::Const(Const::Unit)).drop_in_loop();
        }
    }
}

impl Expr {
    /// Drops the tree with no stack proportional to its depth, where dropping it whole
    /// would use native stack for each link of a long block, wherever the block sits.
    pub fn drop_in_loop(self) {
        let mut pending = vec![self];
        while let Some(mut e) = pending.pop() {
            let at = pending.len();
            e.for_each_child_mut(&mut |c| {
                pending.push(std::mem::replace(c, Expr::Const(Const::Unit)));
            });
            pending[at..].reverse();
        }
    }

    /// A copy that costs no stack per link of the block this expression starts.
    pub(crate) fn clone_block(&self) -> Expr {
        let mut links = Vec::new();
        let mut rest = self;
        while let Expr::Let(x, value, body) = rest {
            links.push((*x, (**value).clone()));
            rest = body;
        }
        Expr::lets(links, rest.clone())
    }

    /// Nests `bindings` as `Let`s around `body`, the first binding outermost.
    pub fn lets(bindings: Vec<(Local, Expr)>, body: Expr) -> Expr {
        bindings.into_iter().rev().fold(body, |body, (l, value)| {
            Expr::Let(l, Box::new(value), Box::new(body))
        })
    }

    /// Calls `f` on each direct subexpression, in evaluation order.
    pub fn for_each_child<'a>(&'a self, f: &mut impl FnMut(&'a Expr)) {
        match self {
            Expr::Const(_)
            | Expr::Local(_)
            | Expr::Capture(_)
            | Expr::Field(..)
            | Expr::Payload(..)
            | Expr::Free(_)
            | Expr::StrLit(_)
            | Expr::StrEq(..)
            | Expr::HandleEq(..)
            | Expr::StrLen(_)
            | Expr::StrByte(..)
            | Expr::StrChars(_)
            | Expr::StrChar(..)
            | Expr::StrJoin(..)
            | Expr::StrSlice(..)
            | Expr::Addr(_)
            | Expr::Shared(_)
            | Expr::Retain(..)
            | Expr::KeepStr(_)
            | Expr::MethodKey(_)
            | Expr::CallForeign(..)
            | Expr::Write(Write::Str(_) | Write::Lit(_) | Write::End)
            | Expr::Frame(_)
            | Expr::Dup(_)
            | Expr::Drop(_)
            | Expr::Trap(_)
            | Expr::TrapText(_)
            | Expr::Site(..) => {}
            Expr::Let(_, a, b)
            | Expr::BinInt(_, a, b)
            | Expr::BinFloat(_, a, b)
            | Expr::Cmp(_, a, b) => {
                f(a);
                f(b);
            }
            Expr::If(c, t, o) => {
                f(c);
                f(t);
                f(o);
            }
            Expr::Switch(_, arms, default) => {
                arms.iter().for_each(|(_, b)| f(b));
                f(default);
            }
            Expr::CallDirect(_, args)
            | Expr::MakeClosure(_, args)
            | Expr::AllocRecord(_, args)
            | Expr::AllocVariant(_, _, args)
            | Expr::ReuseVariant(_, _, _, args)
            | Expr::ReuseRecord(_, _, args)
            | Expr::RefillRecord(_, _, args) => args.iter().for_each(f),
            Expr::CallClosure(c, args) => {
                f(c);
                args.iter().for_each(f);
            }
            Expr::TailCall(callee, args) => {
                if let Callee::Closure(c) = callee {
                    f(c);
                }
                args.iter().for_each(f);
            }
            Expr::Unpack(_, _, _, body) | Expr::TakeFields(_, _, body) => f(body),
            Expr::IntToFloat(value)
            | Expr::Peek(value)
            | Expr::FloatFn(_, value)
            | Expr::SetField(_, _, value)
            | Expr::Write(Write::Number(value)) => f(value),
        }
    }

    /// Calls `f` on each direct subexpression, mutably.
    pub fn for_each_child_mut<'a>(&'a mut self, f: &mut impl FnMut(&'a mut Expr)) {
        match self {
            Expr::Const(_)
            | Expr::Local(_)
            | Expr::Capture(_)
            | Expr::Field(..)
            | Expr::Payload(..)
            | Expr::Free(_)
            | Expr::StrLit(_)
            | Expr::StrEq(..)
            | Expr::HandleEq(..)
            | Expr::StrLen(_)
            | Expr::StrByte(..)
            | Expr::StrChars(_)
            | Expr::StrChar(..)
            | Expr::StrJoin(..)
            | Expr::StrSlice(..)
            | Expr::Addr(_)
            | Expr::Shared(_)
            | Expr::Retain(..)
            | Expr::KeepStr(_)
            | Expr::MethodKey(_)
            | Expr::CallForeign(..)
            | Expr::Write(Write::Str(_) | Write::Lit(_) | Write::End)
            | Expr::Frame(_)
            | Expr::Dup(_)
            | Expr::Drop(_)
            | Expr::Trap(_)
            | Expr::TrapText(_)
            | Expr::Site(..) => {}
            Expr::Let(_, a, b)
            | Expr::BinInt(_, a, b)
            | Expr::BinFloat(_, a, b)
            | Expr::Cmp(_, a, b) => {
                f(a);
                f(b);
            }
            Expr::If(c, t, o) => {
                f(c);
                f(t);
                f(o);
            }
            Expr::Switch(_, arms, default) => {
                arms.iter_mut().for_each(|(_, b)| f(b));
                f(default);
            }
            Expr::CallDirect(_, args)
            | Expr::MakeClosure(_, args)
            | Expr::AllocRecord(_, args)
            | Expr::AllocVariant(_, _, args)
            | Expr::ReuseVariant(_, _, _, args)
            | Expr::ReuseRecord(_, _, args)
            | Expr::RefillRecord(_, _, args) => args.iter_mut().for_each(f),
            Expr::CallClosure(c, args) => {
                f(c);
                args.iter_mut().for_each(f);
            }
            Expr::TailCall(callee, args) => {
                if let Callee::Closure(c) = callee {
                    f(c);
                }
                args.iter_mut().for_each(f);
            }
            Expr::Unpack(_, _, _, body) | Expr::TakeFields(_, _, body) => f(body),
            Expr::IntToFloat(value)
            | Expr::Peek(value)
            | Expr::FloatFn(_, value)
            | Expr::SetField(_, _, value)
            | Expr::Write(Write::Number(value)) => f(value),
        }
    }

    /// Calls `f` on `self` and everything under it, mutably, with no stack
    /// proportional to the tree's depth. A node's children are visited after
    /// `f` has changed it.
    pub fn for_each_node_mut(&mut self, f: &mut impl FnMut(&mut Expr)) {
        let mut pending = vec![self];
        while let Some(e) = pending.pop() {
            f(e);
            e.for_each_child_mut(&mut |c| pending.push(c));
        }
    }

    /// The subexpression a `Let` or operator node evaluates first: a `Let`'s
    /// right-hand side, the left side of a binary operator or comparison, the
    /// value under a conversion, the condition of an `If`. A left-associative
    /// chain (`a + b + c`, `a and b and c`) nests down these, so walking them
    /// with an explicit stack costs no call stack per link.
    pub fn leading_operand(&self) -> Option<&Expr> {
        match self {
            Expr::Let(_, a, _)
            | Expr::BinInt(_, a, _)
            | Expr::BinFloat(_, a, _)
            | Expr::Cmp(_, a, _)
            | Expr::IntToFloat(a)
            | Expr::FloatFn(_, a)
            | Expr::If(a, _, _) => Some(a),
            _ => None,
        }
    }

    /// An `IntToFloat` or `FloatFn` node over `operand` in place of its own.
    pub fn with_operand(&self, operand: Expr) -> Expr {
        let operand = Box::new(operand);
        match self {
            Expr::FloatFn(function, _) => Expr::FloatFn(*function, operand),
            _ => Expr::IntToFloat(operand),
        }
    }

    /// Calls `f` on `self` and everything under it, each node before its
    /// children, with no stack proportional to the tree's depth: a long block
    /// is a long chain of `Let`s.
    pub fn for_each_node<'a>(&'a self, f: &mut impl FnMut(&'a Expr)) {
        let mut pending = vec![self];
        while let Some(e) = pending.pop() {
            f(e);
            let at = pending.len();
            e.for_each_child(&mut |c| pending.push(c));
            pending[at..].reverse();
        }
    }
}

/// A node a walk over a chain of operators has started and is holding until an
/// operand has a result of type `T`: `Value` for the interpreter, the lowered
/// type for the wasm lowering.
pub enum OperandWait<'e, T> {
    /// The node's leading operand (see [`Expr::leading_operand`]).
    First(&'e Expr),
    /// The right operand of a binary node, given the left operand's result.
    Second(&'e Expr, T),
}

/// What a waiting node does once its operand has a result.
pub enum OperandStep<'e, T> {
    /// The expression to walk next in place of the node.
    Next(&'e Expr),
    /// The node still needs this right operand.
    Right(OperandWait<'e, T>, &'e Expr),
    /// The node's own result.
    Done(T),
}

/// The effects `e` performs, in evaluation order.
pub fn effects(e: &Expr) -> Vec<Effect> {
    let mut out = Vec::new();
    e.for_each_node(&mut |e| match e {
        Expr::CallForeign(f, _) => out.push(Effect::Foreign(*f)),
        Expr::Write(_) => out.push(Effect::Write),
        Expr::Frame(_) => out.push(Effect::Frame),
        Expr::SetField(..) => out.push(Effect::Store),
        _ => {}
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_listed_intrinsic_lowers_without_an_import() {
        for (module, name, ..) in goat_abi::INTRINSICS {
            let foreign = ForeignFn {
                module: module.to_string(),
                name: name.to_string(),
                params: Vec::new(),
                ret: MTy::Float,
            };
            assert!(foreign.intrinsic().is_some(), "{module}.{name}");
        }
    }
}
