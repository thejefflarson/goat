mod arith;
mod machine;
mod tasks;

use machine::{Body, Interp, Pending};

use crate::host::{Host, NoHost};
use crate::mir::*;

/// Debug-build interpreter frames are large; callers with deep recursion
/// should raise the limit via `run_with_depth` and grow their own stack.
const DEFAULT_MAX_DEPTH: usize = 128;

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
    if let Some(message) = interp.tasks.caught.unheard() {
        return Err(InterpError::Trap(message.clone()));
    }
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

    fn reloads(&self) -> Result<&'p Reload, InterpError> {
        self.interactive
            .reload
            .as_ref()
            .ok_or(InterpError::Malformed("this program cannot be reloaded"))
    }

    /// The image of `model`, which it consumes (ADR 0035).
    pub fn snapshot(&mut self, model: Value) -> Result<Value, InterpError> {
        self.call(self.reloads()?.snapshot, vec![model])
    }

    /// Rebuild a model from `image`, which it consumes, with `fresh`, this
    /// program's own `init`, which it borrows.
    pub fn refresh(&mut self, image: Value, fresh: Value) -> Result<Refresh, InterpError> {
        let reload = self.reloads()?;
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
            let part = self.call(reload.part, vec![reason, Value::Int(parts.len() as i64)])?;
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
