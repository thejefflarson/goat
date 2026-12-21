//! The editor's document is a goat program (`editor/document.goat`). These
//! tests run it: each rebase rule once, and then random interleavings of
//! widget edits, IME blocks and late Docs, which must leave the widget equal
//! to the Doc.

use goat::{EventValue, HostInterface, Leaf, Payload, SceneCommand, SceneHost};
use goat_wasmtime::Interactive;
use std::time::Duration;

const DOCUMENT: &str = include_str!("../../editor/document.goat");

#[derive(Debug, Clone, PartialEq)]
struct Doc {
    rev: i64,
    text: String,
    anchor: i64,
    head: i64,
}

fn interface() -> HostInterface {
    HostInterface::with_vocab(goat_checker::STDLIB, goat::hosts::editor::document())
}

fn document() -> Interactive<SceneHost> {
    program(DOCUMENT)
}

/// The same program with its log never pruned and never folded: the log a
/// change at any base can be rebased over without losing anything.
fn unbounded() -> Interactive<SceneHost> {
    let source = DOCUMENT
        .replace("prune = true", "prune = false")
        .replace("log_limit = 4096", "log_limit = 1000000000");
    assert_ne!(
        source, DOCUMENT,
        "the knobs are where the test expects them"
    );
    program(&source)
}

fn program(source: &str) -> Interactive<SceneHost> {
    let interface = interface();
    let wasm = goat::compile(
        source,
        goat::Target::Wasm(goat::Profile::Desktop),
        &interface,
    )
    .map(|c| c.code)
    .unwrap_or_else(|errors| {
        let rendered: Vec<_> = errors
            .iter()
            .map(|e| e.render(source, interface.prelude()))
            .collect();
        panic!("the document does not compile:\n{}", rendered.join("\n"));
    });
    Interactive::with_timeout(&wasm, SceneHost::default(), Duration::from_secs(60)).unwrap()
}

fn loaded(text: &str) -> EventValue {
    EventValue::new("Loaded", Payload::Text(text.to_string()))
}

fn changed(base: i64, from: i64, to: i64, text: &str) -> EventValue {
    EventValue::new(
        "Changed",
        Payload::Leaves(vec![
            Leaf::Int(base),
            Leaf::Int(from),
            Leaf::Int(to),
            Leaf::Text(text.to_string()),
            Leaf::Text("type".to_string()),
            Leaf::Int(0),
        ]),
    )
}

fn selected(base: i64, anchor: i64, head: i64) -> EventValue {
    EventValue::new(
        "Selected",
        Payload::Leaves(vec![Leaf::Int(base), Leaf::Int(anchor), Leaf::Int(head)]),
    )
}

fn pressed(base: i64, chord: &str) -> EventValue {
    EventValue::new(
        "Pressed",
        Payload::Leaves(vec![
            Leaf::Int(base),
            Leaf::Text(chord.to_string()),
            Leaf::Int(0),
        ]),
    )
}

/// Send `event`, draw, and return the Doc the program drew.
fn send(editor: &mut Interactive<SceneHost>, event: &EventValue) -> Doc {
    assert!(editor.send(event).unwrap(), "{event:?} is not handled");
    editor.draw().unwrap();
    let commands = std::mem::take(&mut editor.sink_mut().commands);
    let frame = commands.iter().rposition(|c| *c == SceneCommand::Begin);
    let docs: Vec<Doc> = commands[frame.expect("draw begins a frame")..]
        .iter()
        .filter_map(|command| match command {
            SceneCommand::Doc {
                rev,
                text,
                anchor,
                head,
                ..
            } => Some(Doc {
                rev: *rev,
                text: text.clone(),
                anchor: *anchor,
                head: *head,
            }),
            _ => None,
        })
        .collect();
    assert_eq!(docs.len(), 1, "draw answers with one Doc");
    docs.into_iter().next().unwrap()
}

fn with(text: &str) -> (Interactive<SceneHost>, Doc) {
    let mut editor = document();
    let doc = send(&mut editor, &loaded(text));
    (editor, doc)
}

#[test]
fn a_new_document_is_empty_at_revision_zero() {
    let mut editor = document();
    editor.draw().unwrap();
    let commands = std::mem::take(&mut editor.sink_mut().commands);
    assert!(commands.contains(&SceneCommand::Doc {
        rev: 0,
        text: String::new(),
        anchor: 0,
        head: 0,
        can_undo: false,
        can_redo: false,
    }));
}

#[test]
fn loading_replaces_the_text_and_moves_the_revision_on() {
    let (_, doc) = with("hello");
    assert_eq!(
        doc,
        Doc {
            rev: 1,
            text: "hello".into(),
            anchor: 0,
            head: 0
        }
    );
}

#[test]
fn changes_made_in_flight_over_one_base_apply_in_order() {
    let (mut editor, doc) = with("ab");
    let base = doc.rev;
    send(&mut editor, &changed(base, 1, 1, "X"));
    let doc = send(&mut editor, &changed(base, 2, 2, "Y"));
    assert_eq!(doc.text, "aXYb");
    assert_eq!(doc.rev, base + 2);
}

#[test]
fn a_change_replaces_a_range_and_deleting_is_replacing_with_nothing() {
    let (mut editor, doc) = with("hello world");
    let doc = send(&mut editor, &changed(doc.rev, 0, 5, "goodbye"));
    assert_eq!(doc.text, "goodbye world");
    let doc = send(&mut editor, &changed(doc.rev, 7, 13, ""));
    assert_eq!(doc.text, "goodbye");
}

#[test]
fn goats_insert_goes_first_when_both_insert_at_one_point() {
    let (mut editor, empty) = with("");
    let doc = send(&mut editor, &loaded("goat"));
    assert_eq!(doc.text, "goat");
    let doc = send(&mut editor, &changed(empty.rev, 0, 0, "kid"));
    assert_eq!(doc.text, "goatkid");
}

#[test]
fn a_change_inside_text_goat_replaced_lands_at_the_end_of_it() {
    let (mut editor, old) = with("abc");
    send(&mut editor, &loaded("xyz"));
    let doc = send(&mut editor, &changed(old.rev, 1, 2, "Q"));
    assert_eq!(doc.text, "xyzQ");
}

#[test]
fn a_change_after_the_widgets_own_in_flight_changes_is_not_moved_by_them() {
    let (mut editor, doc) = with("ab");
    let base = doc.rev;
    send(&mut editor, &changed(base, 2, 2, "c"));
    let doc = send(&mut editor, &changed(base, 3, 3, "d"));
    assert_eq!(doc.text, "abcd");
}

#[test]
fn a_late_change_that_follows_the_widgets_own_in_flight_edit_lands_after_goats_text() {
    // The widget typed "1" at 0 and then "2" after it, both against the old
    // base, and goat reloaded the document between them.
    let (mut editor, doc) = with("ab");
    let base = doc.rev;
    send(&mut editor, &changed(base, 0, 0, "1"));
    send(&mut editor, &loaded("xyz"));
    let doc = send(&mut editor, &changed(base, 1, 1, "2"));
    assert_eq!(doc.text, "xyz2");
}

#[test]
fn the_selection_moves_with_the_changes_around_it() {
    let (mut editor, doc) = with("hello world");
    let doc = send(&mut editor, &selected(doc.rev, 6, 11));
    assert_eq!((doc.anchor, doc.head), (6, 11));
    let doc = send(&mut editor, &changed(doc.rev, 0, 0, ">> "));
    assert_eq!((doc.anchor, doc.head), (9, 14));
    let doc = send(&mut editor, &changed(doc.rev, 3, 8, ""));
    assert_eq!((doc.anchor, doc.head), (4, 9));
}

#[test]
fn a_selection_reported_against_an_old_base_is_moved_to_the_new_text() {
    let (mut editor, old) = with("abc");
    send(&mut editor, &loaded("wxyz"));
    let doc = send(&mut editor, &selected(old.rev, 1, 3));
    assert_eq!((doc.anchor, doc.head), (4, 4));
}

#[test]
fn positions_outside_the_text_clamp_to_it() {
    let (mut editor, doc) = with("abc");
    let doc = send(&mut editor, &changed(doc.rev, 2, 99, "Z"));
    assert_eq!(doc.text, "abZ");
    let doc = send(&mut editor, &changed(doc.rev, -4, -1, "<"));
    assert_eq!(doc.text, "<abZ");
    let doc = send(&mut editor, &selected(doc.rev, -3, 50));
    assert_eq!((doc.anchor, doc.head), (0, 4));
}

#[test]
fn positions_are_bytes_and_a_cut_inside_a_character_moves_past_it() {
    let (mut editor, doc) = with("aéb");
    let doc = send(&mut editor, &changed(doc.rev, 3, 3, "!"));
    assert_eq!(doc.text, "aé!b");
    let doc = send(&mut editor, &changed(doc.rev, 2, 2, "?"));
    assert_eq!(doc.text, "aé?!b");
}

#[test]
fn a_press_is_not_yet_handled() {
    let (mut editor, doc) = with("abc");
    assert!(!editor.send(&pressed(doc.rev, "Mod-z")).unwrap());
}

#[test]
fn the_document_stops_at_one_mebibyte() {
    let cap = 1 << 20;
    let (mut editor, doc) = with("seed");
    let big = "x".repeat(cap + 1);
    assert_eq!(send(&mut editor, &loaded(&big)), doc, "too long to load");
    let full = "y".repeat(cap);
    let doc = send(&mut editor, &loaded(&full));
    assert_eq!(doc.text.len(), cap, "exactly the cap loads");
    let refused = send(&mut editor, &changed(doc.rev, 0, 0, "z"));
    assert_eq!(refused, doc, "one byte over is refused");
    let swapped = send(&mut editor, &changed(doc.rev, 0, 1, "z"));
    assert_eq!(swapped.text.len(), cap);
    assert!(swapped.text.starts_with('z'));
}

#[test]
fn an_old_base_still_rebases_after_the_log_has_folded() {
    let (mut editor, old) = with("");
    let mut doc = old.clone();
    for n in 0..5000 {
        doc = send(&mut editor, &loaded(&format!("text {n}")));
    }
    assert_eq!(doc.text, "text 4999");
    let doc = send(&mut editor, &changed(old.rev, 0, 0, "kid"));
    assert_eq!(
        doc.text, "text 4999kid",
        "the change lands, after what goat loaded"
    );
}

#[test]
fn a_long_run_of_typing_loses_nothing_to_the_fold() {
    let (mut editor, doc) = with("");
    let base = doc.rev;
    let mut want = String::new();
    let mut last = doc;
    for n in 0..300 {
        let piece = format!("{n},");
        last = send(
            &mut editor,
            &changed(base, want.len() as i64, want.len() as i64, &piece),
        );
        want.push_str(&piece);
    }
    assert_eq!(last.text, want);
}

// ---------------------------------------------------------------------------
// The convergence property: a widget that types natively and a document
// program that rebases agree once nothing is in flight.

use std::collections::VecDeque;
use std::fmt::Write as _;
use std::time::Instant;

const CASES: u64 = 2000;
const SECONDS: u64 = 30;
const PIECES: [&str; 8] = ["a", "b", "cd", " ", "\n", "é", "日本", "😀"];

/// Bytes from a seed, read like `conformance/src/generate.rs` reads its input:
/// each call takes the next byte, and an exhausted input reads as zero.
struct Gen {
    data: Vec<u8>,
    at: usize,
}

impl Gen {
    fn from_seed(seed: u64) -> Gen {
        let mut state = seed;
        let mut data = Vec::new();
        while data.len() < 2048 {
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            data.extend_from_slice(&(z ^ (z >> 31)).to_le_bytes());
        }
        Gen { data, at: 0 }
    }

    fn byte(&mut self) -> u8 {
        let byte = self.data.get(self.at).copied().unwrap_or(0);
        self.at += 1;
        byte
    }

    fn below(&mut self, n: usize) -> usize {
        self.byte() as usize % n
    }

    fn text(&mut self, longest: usize) -> String {
        let count = self.below(longest + 1);
        (0..count)
            .map(|_| PIECES[self.below(PIECES.len())])
            .collect()
    }
}

fn boundary(bytes: &mut Gen, text: &str) -> usize {
    let cuts: Vec<usize> = text
        .char_indices()
        .map(|(at, _)| at)
        .chain([text.len()])
        .collect();
    cuts[bytes.below(cuts.len())]
}

fn range(bytes: &mut Gen, text: &str) -> (usize, usize) {
    let (a, b) = (boundary(bytes, text), boundary(bytes, text));
    (a.min(b), a.max(b))
}

/// What the widget and the program did, in order, for the trace file.
#[derive(Debug, Clone)]
enum Step {
    Type {
        from: usize,
        to: usize,
        text: String,
    },
    Select {
        anchor: usize,
        head: usize,
    },
    Compose {
        from: usize,
        to: usize,
        text: String,
    },
    Commit,
    Load {
        text: String,
    },
    Process {
        event: usize,
    },
    Deliver {
        answers: usize,
        applied: bool,
    },
}

impl Step {
    fn json(&self) -> String {
        match self {
            Step::Type { from, to, text } => format!(
                r#"{{"step":"type","from":{from},"to":{to},"text":{}}}"#,
                json_text(text)
            ),
            Step::Select { anchor, head } => {
                format!(r#"{{"step":"select","anchor":{anchor},"head":{head}}}"#)
            }
            Step::Compose { from, to, text } => format!(
                r#"{{"step":"compose","from":{from},"to":{to},"text":{}}}"#,
                json_text(text)
            ),
            Step::Commit => r#"{"step":"commit"}"#.to_string(),
            Step::Load { text } => format!(r#"{{"step":"load","text":{}}}"#, json_text(text)),
            Step::Process { event } => format!(r#"{{"step":"process","event":{event}}}"#),
            Step::Deliver { answers, applied } => {
                format!(r#"{{"step":"deliver","answers":{answers},"applied":{applied}}}"#)
            }
        }
    }
}

fn json_text(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => write!(out, "\\u{:04x}", c as u32).unwrap(),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The widget, and everything in flight between it and the program.
struct Widget {
    text: String,
    selection: (usize, usize),
    base: i64,
    sent: usize,
    inbox: VecDeque<(usize, EventValue)>,
    outbox: VecDeque<(usize, Doc)>,
    composing: Option<Composition>,
    rewrites: usize,
    divergence: Option<String>,
}

struct Composition {
    from: usize,
    to: usize,
    before: String,
    text: String,
    typed: bool,
    base: i64,
}

impl Widget {
    fn send(&mut self, event: EventValue) {
        self.sent += 1;
        self.inbox.push_back((self.sent, event));
    }

    fn type_text(&mut self, from: usize, to: usize, text: &str, group: &str) {
        self.text.replace_range(from..to, text);
        let caret = from + text.len();
        self.selection = (caret, caret);
        let event = EventValue::new(
            "Changed",
            Payload::Leaves(vec![
                Leaf::Int(self.base),
                Leaf::Int(from as i64),
                Leaf::Int(to as i64),
                Leaf::Text(text.to_string()),
                Leaf::Text(group.to_string()),
                Leaf::Int(0),
            ]),
        );
        self.send(event);
        self.send(selected(self.base, caret as i64, caret as i64));
    }

    fn select(&mut self, anchor: usize, head: usize) {
        self.selection = (anchor, head);
        self.send(selected(self.base, anchor as i64, head as i64));
    }

    /// The host applies a Doc only if it answers the last event it sent and no
    /// composition is open.
    fn receive(&mut self, answers: usize, doc: Doc) -> bool {
        if answers != self.sent || self.composing.is_some() {
            return false;
        }
        if self.text != doc.text {
            self.rewrites += 1;
            self.text = doc.text;
        }
        self.selection = (doc.anchor as usize, doc.head as usize);
        self.base = doc.rev;
        true
    }

    fn compose(&mut self, bytes: &mut Gen, steps: &mut Vec<Step>) {
        match self.composing.take() {
            None => {
                let (from, to) = range(bytes, &self.text);
                self.composing = Some(Composition {
                    from,
                    to,
                    before: self.text.clone(),
                    text: String::new(),
                    typed: false,
                    base: self.base,
                });
            }
            Some(mut open) => {
                open.text = bytes.text(3);
                open.typed = true;
                self.text = format!(
                    "{}{}{}",
                    &open.before[..open.from],
                    open.text,
                    &open.before[open.to..]
                );
                steps.push(Step::Compose {
                    from: open.from,
                    to: open.to,
                    text: open.text.clone(),
                });
                self.composing = Some(open);
            }
        }
    }

    /// Composition ends with one change over the text the widget had when it began.
    fn commit(&mut self, steps: &mut Vec<Step>) {
        if let Some(open) = self.composing.take().filter(|open| open.typed) {
            steps.push(Step::Commit);
            let caret = open.from + open.text.len();
            self.selection = (caret, caret);
            let event = EventValue::new(
                "Changed",
                Payload::Leaves(vec![
                    Leaf::Int(open.base),
                    Leaf::Int(open.from as i64),
                    Leaf::Int(open.to as i64),
                    Leaf::Text(open.text.clone()),
                    Leaf::Text("ime".to_string()),
                    Leaf::Int(0),
                ]),
            );
            self.send(event);
            self.send(selected(open.base, caret as i64, caret as i64));
        }
    }
}

struct Outcome {
    steps: Vec<Step>,
    initial: String,
    failure: Option<String>,
}

fn process(
    editor: &mut Interactive<SceneHost>,
    reference: &mut Interactive<SceneHost>,
    widget: &mut Widget,
    steps: &mut Vec<Step>,
) {
    if let Some((id, event)) = widget.inbox.pop_front() {
        let doc = send(editor, &event);
        let expected = send(reference, &event);
        if doc != expected && widget.divergence.is_none() {
            widget.divergence = Some(format!(
                "after event {id} the Doc is {doc:?} but the unbounded log gives {expected:?}"
            ));
        }
        widget.outbox.push_back((id, doc));
        steps.push(Step::Process { event: id });
    }
}

fn deliver(widget: &mut Widget, steps: &mut Vec<Step>) {
    if let Some((answers, doc)) = widget.outbox.pop_front() {
        let applied = widget.receive(answers, doc);
        steps.push(Step::Deliver { answers, applied });
    }
}

/// What a session may do. `loads` lets the host replace the document under
/// the widget's in-flight edits, which goat then has to rebase around. `long`
/// runs hundreds of events and rarely applies a Doc, so changes keep arriving
/// at bases that are hundreds of entries old.
#[derive(Clone, Copy)]
struct Mode {
    loads: bool,
    long: bool,
}

/// One random session, checked against the same events sent to `reference`,
/// whose log is never pruned or folded.
fn run_case(
    editor: &mut Interactive<SceneHost>,
    reference: &mut Interactive<SceneHost>,
    seed: u64,
    mode: Mode,
) -> Outcome {
    let Mode { loads, long } = mode;
    let mut bytes = Gen::from_seed(seed);
    let initial = bytes.text(6);
    let start = send(editor, &loaded(&initial));
    send(reference, &loaded(&initial));
    let mut widget = Widget {
        text: initial.clone(),
        selection: (0, 0),
        base: start.rev,
        sent: 0,
        inbox: VecDeque::new(),
        outbox: VecDeque::new(),
        composing: None,
        rewrites: 0,
        divergence: None,
    };
    let mut steps = Vec::new();
    let length = if long {
        220 + bytes.below(60)
    } else {
        8 + bytes.below(40)
    };
    for _ in 0..length {
        let choice = bytes.below(if loads { 14 } else { 12 });
        let choice = if long {
            // Mostly typing and processing; a Doc is rarely applied.
            match bytes.below(24) {
                0..=8 => 0,
                9 => 4,
                10 => 5,
                11..=17 => 6,
                18 if loads => 12,
                19 => 9,
                _ => 0,
            }
        } else {
            choice
        };
        match choice {
            0..=3 if widget.composing.is_none() => {
                let (from, to) = range(&mut bytes, &widget.text);
                let text = bytes.text(3);
                steps.push(Step::Type {
                    from,
                    to,
                    text: text.clone(),
                });
                widget.type_text(from, to, &text, "type");
            }
            0..=3 => widget.compose(&mut bytes, &mut steps),
            4 if widget.composing.is_none() => {
                let (anchor, head) = (
                    boundary(&mut bytes, &widget.text),
                    boundary(&mut bytes, &widget.text),
                );
                steps.push(Step::Select { anchor, head });
                widget.select(anchor, head);
            }
            5 => {
                if widget.composing.is_some() && bytes.below(2) == 0 {
                    widget.commit(&mut steps);
                } else {
                    widget.compose(&mut bytes, &mut steps);
                }
            }
            6..=8 => process(editor, reference, &mut widget, &mut steps),
            9..=11 => deliver(&mut widget, &mut steps),
            12 | 13 => {
                let text = bytes.text(6);
                steps.push(Step::Load { text: text.clone() });
                widget.text = text.clone();
                widget.selection = (0, 0);
                widget.send(loaded(&text));
            }
            _ => {}
        }
    }
    widget.commit(&mut steps);
    while !widget.inbox.is_empty() {
        process(editor, reference, &mut widget, &mut steps);
    }
    while !widget.outbox.is_empty() {
        deliver(&mut widget, &mut steps);
    }

    let failure = widget
        .divergence
        .clone()
        .or_else(|| quiescent_failure(&widget, editor, loads));
    Outcome {
        steps,
        initial,
        failure,
    }
}

fn quiescent_failure(
    widget: &Widget,
    editor: &mut Interactive<SceneHost>,
    loads: bool,
) -> Option<String> {
    editor.draw().unwrap();
    let commands = std::mem::take(&mut editor.sink_mut().commands);
    let Some(SceneCommand::Doc {
        text, anchor, head, ..
    }) = commands
        .iter()
        .rfind(|c| matches!(c, SceneCommand::Doc { .. }))
    else {
        return Some("the program drew no Doc".into());
    };
    if widget.text != *text {
        return Some(format!("widget {:?} but Doc {:?}", widget.text, text));
    }
    let selection = (*anchor as usize, *head as usize);
    if widget.selection != selection || selection.0 > text.len() || selection.1 > text.len() {
        return Some(format!(
            "widget selection {:?} but Doc selection {selection:?}",
            widget.selection
        ));
    }
    if !loads && widget.rewrites != 0 {
        return Some(format!(
            "the host had to overwrite the widget {} times",
            widget.rewrites
        ));
    }
    None
}

fn write_trace(seed: u64, mode: Mode, outcome: &Outcome) -> String {
    let path = format!("{}/document-trace-{seed}.json", env!("CARGO_TARGET_TMPDIR"));
    let steps: Vec<String> = outcome.steps.iter().map(Step::json).collect();
    let json = format!(
        r#"{{"seed":{seed},"loads":{},"long":{},"initial":{},"failure":{},"steps":[{}]}}"#,
        mode.loads,
        mode.long,
        json_text(&outcome.initial),
        json_text(outcome.failure.as_deref().unwrap_or("")),
        steps.join(",")
    );
    std::fs::write(&path, json).expect("the trace is written");
    path
}

fn converges(mode: Mode, cases: u64, batch: u64) {
    let seeds: Vec<u64> = match std::env::var("DOCUMENT_SEED") {
        Ok(seed) => vec![seed.parse().expect("DOCUMENT_SEED is a number")],
        Err(_) => (0..cases).collect(),
    };
    let started = Instant::now();
    let mut editor = document();
    let mut reference = unbounded();
    for &seed in &seeds {
        // The reference keeps every entry, so both start over now and then.
        if seed % batch == 0 && seed != 0 {
            editor = document();
            reference = unbounded();
        }
        let outcome = run_case(&mut editor, &mut reference, seed, mode);
        if let Some(failure) = &outcome.failure {
            let path = write_trace(seed, mode, &outcome);
            panic!(
                "seed {seed} (loads: {}, long: {}) did not converge: {failure}\n\
                 replay: DOCUMENT_SEED={seed} cargo nextest run -p goat_wasmtime --test document\n\
                 trace: {path}",
                mode.loads, mode.long
            );
        }
    }
    let elapsed = started.elapsed();
    eprintln!("{} cases in {elapsed:?}", seeds.len());
    assert!(
        elapsed.as_secs() < SECONDS,
        "{} cases took {elapsed:?}, over {SECONDS} s",
        seeds.len()
    );
}

#[test]
fn the_widget_equals_the_doc_once_nothing_is_in_flight() {
    converges(
        Mode {
            loads: false,
            long: false,
        },
        CASES,
        100,
    );
}

#[test]
fn the_widget_equals_the_doc_when_the_document_is_also_reloaded_under_it() {
    converges(
        Mode {
            loads: true,
            long: false,
        },
        CASES,
        100,
    );
}

#[test]
fn hundreds_of_entries_at_old_bases_rebase_as_an_unbounded_log_would() {
    converges(
        Mode {
            loads: true,
            long: true,
        },
        60,
        6,
    );
}

#[test]
fn hundreds_of_widget_edits_at_one_old_base_rebase_as_an_unbounded_log_would() {
    converges(
        Mode {
            loads: false,
            long: true,
        },
        60,
        6,
    );
}
