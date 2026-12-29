//! The style engine: the editor's theme (`editor/theme.goat`), highlighter and
//! completion on a thread of their own, apart from the user's program and the document
//! program (ADR 0047). The theme runs once, when the engine starts. The
//! highlighter answers each text with its spans, carrying the ticket of the
//! text it answers. It is the Rust lexer by default, because the goat
//! highlighter (`editor/highlight.goat`) on Pulley is slower than a keystroke
//! can wait (`examples/highlight_bench.rs`; ADR 0047). The goat programs run
//! under the editor's epoch budget, and what they say is untrusted:
//! the host checks spans and colours before it paints them.

use crate::completion::Completer;
use crate::editor::EditorBudgets;
use crate::engine::{Outbox, SharedSink, Sink, deliver, locked};
use crate::worker::wasm_engine;
use goat::hosts::detect::{DetectedHost, detect};
use goat::{EventValue, HostInterface, HostKind, Leaf, Payload, SceneSink, Target};
use goat_parser::lexer::{TokenKind, declared_tags, highlight as lex, tokenize};
use goat_wasmtime::{Cutoff, Interactive};
use serde_json::{Value, json};
use std::collections::{BTreeSet, HashSet};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex};

const HIGHLIGHT: &str = include_str!("../../../../editor/highlight.goat");
const THEME: &str = include_str!("../../../../editor/theme.goat");

/// More spans or swatches than this in one frame are cut off: both are cosmetic.
const MAX_SPANS: usize = 500_000;
const MAX_SWATCHES: usize = 100;

/// The checker recurses over the program, and a spawned thread's default stack
/// is a quarter of a main thread's.
const STACK_BYTES: usize = 8 << 20;

pub(crate) enum Command {
    Edited(u64, String),
    Complete(Asked),
    Shutdown,
}

/// A caret to complete at: the byte `cursor` of `text`.
pub(crate) struct Asked {
    ticket: u64,
    text: String,
    cursor: usize,
}

fn event(tag: &'static str, leaves: Vec<Leaf>) -> EventValue {
    EventValue::new(tag, Payload::Leaves(leaves))
}

/// What either program drew.
#[derive(Default)]
struct StyleSink {
    spans: Vec<Value>,
    swatches: Vec<Value>,
}

impl SceneSink for StyleSink {
    fn begin(&mut self) {
        self.spans.clear();
        self.swatches.clear();
    }
    fn end(&mut self) {}
    fn line(&mut self, _: (f64, f64), _: (f64, f64), _: &str) {}
    fn polyline_begin(&mut self, _: &str) {}
    fn vertex(&mut self, _: f64, _: f64) {}
    fn polyline_end(&mut self) {}
    fn circle(&mut self, _: (f64, f64), _: f64, _: &str) {}
    fn rect(&mut self, _: (f64, f64), _: (f64, f64), _: &str) {}
    fn text(&mut self, _: (f64, f64), _: &str, _: &str) {}

    fn span(&mut self, from: i64, to: i64, kind: &str) {
        if self.spans.len() < MAX_SPANS {
            self.spans
                .push(json!({"from": from, "to": to, "kind": kind}));
        }
    }

    fn swatch(&mut self, role: &str, light: &str, dark: &str) {
        if self.swatches.len() < MAX_SWATCHES {
            self.swatches
                .push(json!({"role": role, "light": light, "dark": dark}));
        }
    }
}

fn start(
    source: &str,
    kind: HostKind,
    budgets: EditorBudgets,
) -> Result<Interactive<StyleSink>, String> {
    let interface = HostInterface::of(kind);
    let compiled = goat::compile(source, Target::Pulley, &interface)
        .map_err(|errors| format!("the {kind:?} program does not compile: {errors:?}"))?;
    let wasm = wasm_engine()?;
    Interactive::in_engine(
        &wasm,
        &compiled.code,
        StyleSink::default(),
        Cutoff::Budget(budgets.call),
        Some(budgets.heap),
    )
}

fn run_theme(budgets: EditorBudgets) -> Result<String, String> {
    let mut program = start(THEME, HostKind::Theme, budgets)?;
    program.draw()?;
    let swatches = std::mem::take(&mut program.sink_mut().swatches);
    Ok(json!({"type": "theme", "swatches": swatches}).to_string())
}

/// The names a host declares as tags: what a highlighter must be told, since a
/// program's text does not declare them.
fn host_tags(kind: DetectedHost) -> BTreeSet<String> {
    let interface = HostInterface::of(kind.into());
    let prelude = interface.prelude();
    let mut names: BTreeSet<String> = declared_tags(prelude, &tokenize(prelude))
        .into_iter()
        .map(String::from)
        .collect();
    let vocab = interface.vocab();
    names.extend(
        vocab
            .tag_names()
            .chain(vocab.key_tag_names())
            .map(String::from),
    );
    names
}

/// Who finds the spans.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Highlighter {
    /// The parser crate's lexer, which `highlight.goat` follows rule for rule.
    #[default]
    Rust,
    /// `editor/highlight.goat`, run on Pulley.
    Goat,
}

/// The style role the editor paints a token in, or `None` for text it leaves alone.
fn role(kind: TokenKind) -> Option<&'static str> {
    match kind {
        TokenKind::Comment => Some("comment"),
        TokenKind::Keyword => Some("keyword"),
        TokenKind::Literal => Some("literal"),
        TokenKind::Number => Some("number"),
        TokenKind::String => Some("string"),
        TokenKind::Tag => Some("tag"),
        TokenKind::Operator => Some("operator"),
        TokenKind::Name | TokenKind::Punct | TokenKind::Whitespace | TokenKind::Unknown => None,
    }
}

fn lexed_spans(text: &str, host: DetectedHost) -> Vec<Value> {
    let tags: HashSet<String> = host_tags(host).into_iter().collect();
    lex(text, &tags)
        .into_iter()
        .filter_map(|token| {
            let kind = role(token.kind)?;
            Some(json!({"from": token.start, "to": token.end, "kind": kind}))
        })
        .take(MAX_SPANS)
        .collect()
}

fn spans_message(ticket: u64, spans: Vec<Value>) -> String {
    json!({"type": "spans", "ticket": ticket, "spans": spans}).to_string()
}

fn ready() -> String {
    json!({"type": "ready"}).to_string()
}

fn failed(message: &str) -> String {
    json!({"type": "failed", "message": message}).to_string()
}

/// What is waiting to be answered. A text or a caret that a later one has
/// replaced is not worth reading.
#[derive(Default)]
struct Waiting {
    edited: Option<(u64, String)>,
    asked: Option<Asked>,
}

impl Waiting {
    /// Block for a command, then take every other one already sent. `None`
    /// once the engine is told to shut down.
    fn next(commands: &Receiver<Command>) -> Option<Waiting> {
        let mut waiting = Waiting::default();
        let first = commands.recv().ok()?;
        for command in std::iter::once(first).chain(commands.try_iter()) {
            match command {
                Command::Edited(ticket, text) => waiting.edited = Some((ticket, text)),
                Command::Complete(asked) => waiting.asked = Some(asked),
                Command::Shutdown => return None,
            }
        }
        Some(waiting)
    }
}

/// Highlight one text with the goat program: tell it the host's tags when they
/// changed, then the text, and read the spans it draws.
fn goat_spans(
    program: &mut Interactive<StyleSink>,
    told: &mut Option<DetectedHost>,
    text: String,
    host: DetectedHost,
) -> Result<Vec<Value>, String> {
    if *told != Some(host) {
        let names = host_tags(host).into_iter().collect::<Vec<_>>().join(" ");
        program.send(&event("HostTags", vec![Leaf::Text(names)]))?;
        *told = Some(host);
    }
    program.send(&event("Edited", vec![Leaf::Text(text), Leaf::Int(0)]))?;
    program.draw()?;
    Ok(std::mem::take(&mut program.sink_mut().spans))
}

/// Run the theme once, then the highlighter until the host shuts down. A goat
/// highlighter that traps or overruns its budget is reported once as `failed`
/// and ends the thread; the host then shows its text unstyled. A theme that
/// fails leaves the host's default colours and does not stop the highlighter.
pub(crate) fn work(
    commands: Receiver<Command>,
    outbox: Arc<Outbox>,
    budgets: EditorBudgets,
    highlighter: Highlighter,
) {
    match run_theme(budgets) {
        Ok(theme) => outbox.control(theme),
        Err(message) => {
            outbox.control(json!({"type": "theme_failed", "message": message}).to_string());
        }
    }
    let mut program = match highlighter {
        Highlighter::Rust => None,
        Highlighter::Goat => match start(HIGHLIGHT, HostKind::Editor, budgets) {
            Ok(program) => Some(program),
            Err(message) => return outbox.control(failed(&message)),
        },
    };
    outbox.control(ready());
    let mut told = None;
    let mut completer = Completer::default();
    while let Some(Waiting { edited, asked }) = Waiting::next(&commands) {
        if let Some((ticket, text)) = edited {
            let host = detect(&text).host().unwrap_or(DetectedHost::Turtle);
            let spans = match program.as_mut() {
                None => Ok(lexed_spans(&text, host)),
                Some(program) => goat_spans(program, &mut told, text, host),
            };
            match spans {
                Ok(spans) => outbox.control(spans_message(ticket, spans)),
                Err(message) => return outbox.control(failed(&message)),
            }
        }
        if let Some(Asked {
            ticket,
            text,
            cursor,
        }) = asked
        {
            outbox.control(completer.answer(ticket, &text, cursor));
        }
    }
}

/// A style engine: the theme and the highlighter, and the thread that runs
/// them. Dropping it stops the thread, delivers `closed`, and guarantees the
/// sink is never called again.
pub struct StyleEngine {
    commands: Sender<Command>,
    outbox: Arc<Outbox>,
    sink: SharedSink,
}

impl StyleEngine {
    pub fn new(sink: impl Sink) -> StyleEngine {
        StyleEngine::with_highlighter(sink, EditorBudgets::default(), Highlighter::default())
    }

    pub fn with_highlighter(
        sink: impl Sink,
        budgets: EditorBudgets,
        highlighter: Highlighter,
    ) -> StyleEngine {
        let (commands, receiver) = channel();
        let outbox = Arc::new(Outbox::default());
        let sink: SharedSink = Arc::new(Mutex::new(Some(Box::new(sink))));
        let (worker_outbox, deliver_outbox, deliver_sink) =
            (Arc::clone(&outbox), Arc::clone(&outbox), Arc::clone(&sink));
        std::thread::Builder::new()
            .name("goat-style".into())
            .stack_size(STACK_BYTES)
            .spawn(move || work(receiver, worker_outbox, budgets, highlighter))
            .expect("spawn the style engine's thread");
        std::thread::Builder::new()
            .name("goat-style-delivery".into())
            .spawn(move || deliver(&deliver_outbox, &deliver_sink))
            .expect("spawn the style engine's delivery thread");
        StyleEngine {
            commands,
            outbox,
            sink,
        }
    }

    /// The widget's text is `text_`; the spans that answer carry `ticket`.
    pub fn edited(&self, ticket: u64, text_: &str) {
        let _ = self
            .commands
            .send(Command::Edited(ticket, text_.to_string()));
    }

    /// Ask what can be typed at the byte `cursor` of `text_`; the
    /// `completions` that answer carry `ticket`. An ask a newer one replaces
    /// before the thread reaches it is not answered.
    pub fn complete(&self, ticket: u64, text_: &str, cursor: usize) {
        let _ = self.commands.send(Command::Complete(Asked {
            ticket,
            text: text_.to_string(),
            cursor,
        }));
    }
}

impl Drop for StyleEngine {
    fn drop(&mut self) {
        let _ = self.commands.send(Command::Shutdown);
        self.outbox.close();
        if let Some(mut sink) = locked(&self.sink).take() {
            sink.closed();
        }
    }
}
