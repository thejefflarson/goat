//! The style engine through its public seam and through the C functions: the
//! theme arrives once, and each text is answered by the spans of its tokens,
//! carrying the ticket of the text.

use goat_apple::{
    EditorBudgets, GoatEngineCallbacks, Highlighter, Sink, StyleEngine, goat_style_edited,
    goat_style_free, goat_style_new,
};
use serde_json::Value;
use std::ffi::c_void;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::Duration;

struct Reports(Sender<Value>);

impl Sink for Reports {
    fn control(&mut self, json: &str) {
        let _ = self.0.send(serde_json::from_str(json).expect("JSON"));
    }
    fn frame(&mut self, _: &[u8]) {
        panic!("the style engine draws no frames");
    }
    fn closed(&mut self) {}
}

fn started(highlighter: Highlighter) -> (StyleEngine, Receiver<Value>) {
    let (sender, reports) = channel();
    let style =
        StyleEngine::with_highlighter(Reports(sender), EditorBudgets::default(), highlighter);
    (style, reports)
}

fn next(reports: &Receiver<Value>, kind: &str) -> Value {
    loop {
        let report = reports
            .recv_timeout(Duration::from_secs(60))
            .expect("a report");
        assert_ne!(report["type"], "failed", "{report}");
        if report["type"] == kind {
            return report;
        }
    }
}

fn spans_of(reports: &Receiver<Value>, ticket: u64) -> Vec<(i64, i64, String)> {
    let report = next(reports, "spans");
    assert_eq!(report["ticket"], ticket);
    report["spans"]
        .as_array()
        .unwrap()
        .iter()
        .map(|span| {
            (
                span["from"].as_i64().unwrap(),
                span["to"].as_i64().unwrap(),
                span["kind"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

const SAMPLE: &str = "# héllo\nstart at 1\nx = \"é\" + 2.5\ny = x\nFrame(true)\n";

#[test]
fn the_theme_arrives_once_with_a_swatch_for_each_role() {
    let (_style, reports) = started(Highlighter::Rust);
    let theme = next(&reports, "theme");
    let roles: Vec<_> = theme["swatches"]
        .as_array()
        .unwrap()
        .iter()
        .map(|swatch| swatch["role"].as_str().unwrap())
        .collect();
    assert_eq!(
        roles,
        ["keyword", "literal", "number", "string", "comment", "tag"]
    );
    let keyword = &theme["swatches"][0];
    assert_eq!(keyword["light"], "#4a2fb8");
    assert_eq!(keyword["dark"], "#b4a3ff");
}

#[test]
fn spans_are_utf8_byte_ranges_and_carry_the_ticket_they_answer() {
    let (style, reports) = started(Highlighter::Rust);
    next(&reports, "ready");
    style.edited(9, SAMPLE);
    let spans = spans_of(&reports, 9);
    let word = |kind: &str| {
        spans
            .iter()
            .find(|(_, _, found)| found == kind)
            .map(|&(from, to, _)| &SAMPLE.as_bytes()[from as usize..to as usize])
    };
    assert_eq!(word("comment"), Some("# héllo".as_bytes()));
    assert_eq!(word("string"), Some("\"é\"".as_bytes()));
    assert_eq!(word("number"), Some("1".as_bytes()));
    assert_eq!(word("literal"), Some("true".as_bytes()));
    assert_eq!(word("tag"), Some("Frame".as_bytes()));
}

#[test]
fn the_goat_highlighter_and_the_rust_lexer_find_the_same_spans() {
    let (goat, from_goat) = started(Highlighter::Goat);
    let (rust, from_rust) = started(Highlighter::Rust);
    next(&from_goat, "ready");
    next(&from_rust, "ready");
    goat.edited(1, SAMPLE);
    rust.edited(1, SAMPLE);
    assert_eq!(spans_of(&from_goat, 1), spans_of(&from_rust, 1));
}

#[test]
fn a_text_a_newer_one_replaces_is_not_answered() {
    let (style, reports) = started(Highlighter::Rust);
    next(&reports, "ready");
    // The thread may reach the first text before the second is queued; either way the
    // newest text is answered last.
    for ticket in 1..=50 {
        style.edited(ticket, SAMPLE);
    }
    let mut last = 0;
    while last < 50 {
        let report = next(&reports, "spans");
        let ticket = report["ticket"].as_u64().unwrap();
        assert!(ticket > last, "{ticket} came after {last}");
        last = ticket;
    }
}

#[test]
fn the_c_functions_carry_text_in_and_spans_out() {
    let (sender, reports) = channel::<Value>();
    unsafe extern "C" fn control(context: *mut c_void, json: *const u8, len: usize) {
        // SAFETY: `context` is the boxed sender below, and `json` is valid for the call.
        let sender = unsafe { &*(context as *const Sender<Value>) };
        let text = unsafe { std::slice::from_raw_parts(json, len) };
        let _ = sender.send(serde_json::from_slice(text).unwrap());
    }
    let context = Box::into_raw(Box::new(sender));
    let callbacks = GoatEngineCallbacks {
        context: context.cast(),
        control: Some(control),
        frame: None,
        closed: None,
    };
    let style = goat_style_new(callbacks);
    next(&reports, "ready");
    // SAFETY: `style` is live and `SAMPLE` is valid for its length.
    unsafe { goat_style_edited(style, 4, SAMPLE.as_ptr(), SAMPLE.len()) };
    assert!(!spans_of(&reports, 4).is_empty());
    // SAFETY: `style` came from `goat_style_new` and is freed once; `closed` is none, so
    // nothing reads `context` after this returns.
    unsafe {
        goat_style_free(style);
        drop(Box::from_raw(context));
    }
}
