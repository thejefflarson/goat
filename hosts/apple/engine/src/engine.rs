//! The engine a host holds: commands go to a worker thread that owns the
//! wasmtime store, and what the worker says comes back through an outbox a
//! delivery thread drains into the host's [`Sink`]. A caller never waits on
//! the worker, and a slow sink costs the worker nothing but frames.

use crate::events::Pointer;
use crate::worker;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{Sender, channel};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

/// The checker recurses over the program, and a spawned thread's default stack
/// is a quarter of a main thread's.
pub(crate) const STACK_BYTES: usize = 8 << 20;

/// Where the engine's messages go. Calls arrive one at a time from the
/// delivery thread, and none arrives once the engine has been dropped.
pub trait Sink: Send + 'static {
    /// An `EngineMessage`, as JSON.
    fn control(&mut self, json: &str);
    /// The bytes of one `scene.frame`.
    fn frame(&mut self, bytes: &[u8]);
    /// The engine is gone; this is the last call.
    fn closed(&mut self);
}

/// What a host sets about the programs it runs. Nothing limits how long one
/// runs (ADR 0049).
#[derive(Clone, Copy, Debug)]
pub struct Budgets {
    /// The most bytes the program's heap may grow to.
    pub heap: usize,
    /// How long a new run waits for the call in progress before ending it.
    pub reload_grace: Duration,
}

impl Default for Budgets {
    fn default() -> Budgets {
        Budgets {
            heap: 128 << 20,
            reload_grace: Duration::from_secs(1),
        }
    }
}

/// What the user has asked for that a call already running has to hear. Each
/// command is numbered; a call is interrupted while a command that cannot wait
/// for it is still unheard.
#[derive(Default)]
pub(crate) struct Requests {
    heard: AtomicU64,
    cutting: AtomicU64,
}

impl Requests {
    pub fn hear(&self, command: u64) {
        self.heard.store(command, Ordering::SeqCst);
    }

    pub fn interrupted(&self) -> bool {
        self.unheard(self.cutting.load(Ordering::SeqCst))
    }

    fn unheard(&self, command: u64) -> bool {
        self.heard.load(Ordering::SeqCst) < command
    }

    fn cut(&self, command: u64, engine: &wasmtime::Engine) {
        self.cutting.fetch_max(command, Ordering::SeqCst);
        engine.increment_epoch();
    }
}

pub(crate) enum Command {
    Run(String),
    Stop,
    Key { key: String, down: bool },
    Pointer { kind: Pointer, x: f64, y: f64 },
    Shutdown,
}

enum Item {
    Control(String),
    Frame(Vec<u8>),
}

#[derive(Default)]
struct Queue {
    items: VecDeque<Item>,
    closed: bool,
}

/// What the worker has said and the host has not yet heard. A frame replaces
/// any frame still waiting, so a slow host sees the newest picture, never a
/// backlog.
#[derive(Default)]
pub(crate) struct Outbox {
    queue: Mutex<Queue>,
    ready: Condvar,
}

pub(crate) fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Outbox {
    pub fn control(&self, json: String) {
        self.push(Item::Control(json));
    }

    pub fn frame(&self, bytes: Vec<u8>) {
        self.push(Item::Frame(bytes));
    }

    fn push(&self, item: Item) {
        let mut queue = locked(&self.queue);
        if matches!(item, Item::Frame(_)) {
            queue
                .items
                .retain(|waiting| !matches!(waiting, Item::Frame(_)));
        }
        queue.items.push_back(item);
        self.ready.notify_one();
    }

    pub fn close(&self) {
        locked(&self.queue).closed = true;
        self.ready.notify_all();
    }

    fn next(&self) -> Option<Item> {
        let mut queue = locked(&self.queue);
        loop {
            if queue.closed {
                return None;
            }
            if let Some(item) = queue.items.pop_front() {
                return Some(item);
            }
            queue = self
                .ready
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }
}

pub(crate) type SharedSink = Arc<Mutex<Option<Box<dyn Sink>>>>;

pub(crate) fn deliver(outbox: &Outbox, sink: &Mutex<Option<Box<dyn Sink>>>) {
    while let Some(item) = outbox.next() {
        let mut held = locked(sink);
        let Some(sink) = held.as_mut() else { return };
        match item {
            Item::Control(json) => sink.control(&json),
            Item::Frame(bytes) => sink.frame(&bytes),
        }
    }
}

/// A goat engine. Dropping it stops its program, delivers `closed`, and
/// guarantees the sink is never called again.
pub struct Engine {
    commands: Sender<(u64, Command)>,
    sent: Mutex<u64>,
    requests: Arc<Requests>,
    /// Absent when wasmtime would not start, which the worker reports.
    wasm: Option<wasmtime::Engine>,
    reload_grace: Duration,
    outbox: Arc<Outbox>,
    sink: SharedSink,
}

impl Engine {
    pub fn new(sink: impl Sink) -> Engine {
        Engine::with_budgets(sink, Budgets::default())
    }

    pub fn with_budgets(sink: impl Sink, budgets: Budgets) -> Engine {
        let (commands, receiver) = channel();
        let outbox = Arc::new(Outbox::default());
        let sink: SharedSink = Arc::new(Mutex::new(Some(Box::new(sink))));
        let requests = Arc::new(Requests::default());
        let wasm = worker::wasm_engine();
        let shared = wasm.as_ref().ok().cloned();
        let (worker_outbox, deliver_outbox, deliver_sink) =
            (Arc::clone(&outbox), Arc::clone(&outbox), Arc::clone(&sink));
        let worker_requests = Arc::clone(&requests);
        std::thread::Builder::new()
            .name("goat-engine".into())
            .stack_size(STACK_BYTES)
            .spawn(move || {
                worker::work(wasm, receiver, worker_requests, worker_outbox, budgets);
            })
            .expect("spawn the engine's worker thread");
        std::thread::Builder::new()
            .name("goat-engine-delivery".into())
            .spawn(move || deliver(&deliver_outbox, &deliver_sink))
            .expect("spawn the engine's delivery thread");
        Engine {
            commands,
            sent: Mutex::new(0),
            requests,
            wasm: shared,
            reload_grace: budgets.reload_grace,
            outbox,
            sink,
        }
    }

    /// Send `command`, returning the number it was sent as.
    fn send(&self, command: Command) -> u64 {
        let mut sent = locked(&self.sent);
        *sent += 1;
        let _ = self.commands.send((*sent, command));
        *sent
    }

    /// Send `command` and end whatever call the program is in.
    fn send_now(&self, command: Command) {
        let number = self.send(command);
        if let Some(wasm) = &self.wasm {
            self.requests.cut(number, wasm);
        }
    }

    /// Compile and run `source`. While an interactive program is live, a new
    /// interactive source reloads it instead (ADR 0035). A call still running
    /// after the reload grace is ended, and the new source starts over.
    pub fn run(&self, source: &str) {
        let number = self.send(Command::Run(source.to_string()));
        let Some(wasm) = self.wasm.clone() else {
            return;
        };
        let (requests, grace) = (Arc::clone(&self.requests), self.reload_grace);
        // Without this thread the run waits for the call, and Stop still ends it.
        let _ = std::thread::Builder::new()
            .name("goat-engine-reload".into())
            .spawn(move || {
                std::thread::sleep(grace);
                if requests.unheard(number) {
                    requests.cut(number, &wasm);
                }
            });
    }

    pub fn stop(&self) {
        self.send_now(Command::Stop);
    }

    /// A key, named as `KeyboardEvent.key` names it.
    pub fn key(&self, key: &str, down: bool) {
        self.send(Command::Key {
            key: key.to_string(),
            down,
        });
    }

    /// A pointer event at (`x`, `y`) in the canvas's own coordinates.
    pub fn pointer(&self, kind: Pointer, x: f64, y: f64) {
        self.send(Command::Pointer { kind, x, y });
    }
}

impl Drop for Engine {
    fn drop(&mut self) {
        self.send_now(Command::Shutdown);
        self.outbox.close();
        if let Some(mut sink) = locked(&self.sink).take() {
            sink.closed();
        }
    }
}
