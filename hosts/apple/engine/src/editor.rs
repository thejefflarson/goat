//! The editor engine: the document program (`editor/document.goat`, ADR 0047)
//! on a thread of its own, apart from the thread that runs the user's program.
//! The host sends each event with a ticket, and the thread answers with the
//! `Doc` and the chords the program drew, carrying the ticket of the event it
//! answers. Every call into goat runs under the same epoch budget a user
//! program does, so a stuck editor program is stopped rather than freezing
//! the app.

use crate::engine::{Outbox, SharedSink, Sink, deliver, locked};
use crate::worker::wasm_engine;
use goat::{EventValue, HostInterface, HostKind, Leaf, Payload, Profile, SceneSink, Target};
use goat_wasmtime::Interactive;
use serde_json::{Value, json};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};
use std::time::Duration;

const DOCUMENT: &str = include_str!("../../../../editor/document.goat");

/// More chords than this in one frame stops the program.
const MAX_BINDS: usize = 1000;

/// What the document program may spend: time for each call into goat, and heap.
#[derive(Clone, Copy, Debug)]
pub struct EditorBudgets {
    pub call: Duration,
    pub heap: usize,
}

impl Default for EditorBudgets {
    fn default() -> EditorBudgets {
        EditorBudgets {
            call: Duration::from_secs(1),
            heap: 128 << 20,
        }
    }
}

/// An event for the document program and the ticket its answer will carry.
pub(crate) enum Command {
    Event(u64, EventValue),
    Shutdown,
}

fn event(tag: &'static str, leaves: Vec<Leaf>) -> EventValue {
    EventValue::new(tag, Payload::Leaves(leaves))
}

fn leaf(value: &str) -> Leaf {
    Leaf::Text(value.to_string())
}

/// The document program's frame: the one `Doc` it drew and its chords.
#[derive(Default)]
struct DocSink {
    doc: Option<Value>,
    binds: Vec<Value>,
}

impl SceneSink for DocSink {
    fn begin(&mut self) {
        self.doc = None;
        self.binds.clear();
    }
    fn end(&mut self) {}
    fn line(&mut self, _: (f64, f64), _: (f64, f64), _: &str) {}
    fn polyline_begin(&mut self, _: &str) {}
    fn vertex(&mut self, _: f64, _: f64) {}
    fn polyline_end(&mut self) {}
    fn circle(&mut self, _: (f64, f64), _: f64, _: &str) {}
    fn rect(&mut self, _: (f64, f64), _: (f64, f64), _: &str) {}
    fn text(&mut self, _: (f64, f64), _: &str, _: &str) {}

    fn doc(
        &mut self,
        rev: i64,
        text: &str,
        anchor: i64,
        head: i64,
        can_undo: bool,
        can_redo: bool,
    ) {
        self.doc = Some(json!({
            "rev": rev, "text": text, "anchor": anchor, "head": head,
            "can_undo": can_undo, "can_redo": can_redo,
        }));
    }

    fn bind(&mut self, chord: &str, label: &str) {
        if self.binds.len() <= MAX_BINDS {
            self.binds.push(json!({"chord": chord, "label": label}));
        }
    }
}

fn ready() -> String {
    json!({"type": "ready"}).to_string()
}

fn failed(message: &str) -> String {
    json!({"type": "failed", "message": message}).to_string()
}

fn answer(ticket: u64, sink: &mut DocSink) -> Result<String, String> {
    let Some(Value::Object(mut body)) = sink.doc.take() else {
        return Err("the document program drew no document".into());
    };
    if sink.binds.len() > MAX_BINDS {
        return Err(format!("the document drew more than {MAX_BINDS} chords"));
    }
    body.insert("type".into(), json!("doc"));
    body.insert("ticket".into(), json!(ticket));
    body.insert(
        "binds".into(),
        Value::Array(std::mem::take(&mut sink.binds)),
    );
    Ok(Value::Object(body).to_string())
}

fn start(budgets: EditorBudgets) -> Result<Interactive<DocSink>, String> {
    let interface = HostInterface::of(HostKind::Document);
    let compiled = goat::compile(DOCUMENT, Target::Wasm(Profile::Desktop), &interface)
        .map_err(|errors| format!("the document program does not compile: {errors:?}"))?;
    let wasm = wasm_engine()?;
    Interactive::in_engine(
        &wasm,
        &compiled.code,
        DocSink::default(),
        budgets.call,
        Some(budgets.heap),
    )
}

/// Run the document program until the host shuts down or the program dies. A
/// trap, a budget overrun or a malformed answer is reported once as `failed`
/// and ends the thread, which discards the program's store; the host starts
/// another engine from its own text.
pub(crate) fn work(commands: Receiver<Command>, outbox: Arc<Outbox>, budgets: EditorBudgets) {
    let mut program = match start(budgets) {
        Ok(program) => program,
        Err(message) => return outbox.control(failed(&message)),
    };
    outbox.control(ready());
    while let Ok(Command::Event(ticket, event)) = commands.recv() {
        let drawn = program
            .send(&event)
            .and_then(|_| program.draw())
            .and_then(|()| answer(ticket, program.sink_mut()));
        match drawn {
            Ok(json) => outbox.control(json),
            Err(message) => return outbox.control(failed(&message)),
        }
    }
}

/// An editor engine: the document program and the thread that runs it.
/// Dropping it stops the thread, delivers `closed`, and guarantees the sink is
/// never called again.
pub struct EditorEngine {
    commands: Sender<Command>,
    outbox: Arc<Outbox>,
    sink: SharedSink,
}

impl EditorEngine {
    pub fn new(sink: impl Sink) -> EditorEngine {
        EditorEngine::with_budgets(sink, EditorBudgets::default())
    }

    pub fn with_budgets(sink: impl Sink, budgets: EditorBudgets) -> EditorEngine {
        let (commands, receiver) = channel();
        let outbox = Arc::new(Outbox::default());
        let sink: SharedSink = Arc::new(Mutex::new(Some(Box::new(sink))));
        let (worker_outbox, deliver_outbox, deliver_sink) =
            (Arc::clone(&outbox), Arc::clone(&outbox), Arc::clone(&sink));
        std::thread::Builder::new()
            .name("goat-editor".into())
            .spawn(move || work(receiver, worker_outbox, budgets))
            .expect("spawn the editor engine's thread");
        std::thread::Builder::new()
            .name("goat-editor-delivery".into())
            .spawn(move || deliver(&deliver_outbox, &deliver_sink))
            .expect("spawn the editor engine's delivery thread");
        EditorEngine {
            commands,
            outbox,
            sink,
        }
    }

    fn send(&self, ticket: u64, event: EventValue) {
        let _ = self.commands.send(Command::Event(ticket, event));
    }

    /// The widget's text was replaced wholesale.
    pub fn loaded(&self, ticket: u64, text_: &str) {
        self.send(ticket, event("Loaded", vec![leaf(text_)]));
    }

    /// The widget replaced the UTF-8 bytes `from..to` of the revision `base`
    /// with `text_`; `group` names where the change came from.
    pub fn changed(
        &self,
        ticket: u64,
        base: i64,
        range: (i64, i64),
        text_: &str,
        group: &str,
        time: i64,
    ) {
        let leaves = vec![
            Leaf::Int(base),
            Leaf::Int(range.0),
            Leaf::Int(range.1),
            leaf(text_),
            leaf(group),
            Leaf::Int(time),
        ];
        self.send(ticket, event("Changed", leaves));
    }

    pub fn selected(&self, ticket: u64, base: i64, anchor: i64, head: i64) {
        let leaves = vec![Leaf::Int(base), Leaf::Int(anchor), Leaf::Int(head)];
        self.send(ticket, event("Selected", leaves));
    }

    pub fn pressed(&self, ticket: u64, base: i64, chord: &str, time: i64) {
        let leaves = vec![Leaf::Int(base), leaf(chord), Leaf::Int(time)];
        self.send(ticket, event("Pressed", leaves));
    }
}

impl Drop for EditorEngine {
    fn drop(&mut self) {
        let _ = self.commands.send(Command::Shutdown);
        self.outbox.close();
        if let Some(mut sink) = locked(&self.sink).take() {
            sink.closed();
        }
    }
}
