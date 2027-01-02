//! Completion through the style engine and the C function `goat_engine.h`
//! declares: offsets in bytes, cursors anywhere, and nothing handed back that a
//! caller would have to free.

use goat_apple::{
    GoatEngineCallbacks, Sink, StyleEngine, goat_style_complete, goat_style_free, goat_style_new,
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
    fn frame(&mut self, _: &[u8]) {}
    fn closed(&mut self) {}
}

fn started() -> (StyleEngine, Receiver<Value>) {
    let (sender, reports) = channel();
    (StyleEngine::new(Reports(sender)), reports)
}

fn completions(reports: &Receiver<Value>) -> Value {
    loop {
        let report = reports
            .recv_timeout(Duration::from_secs(120))
            .expect("a report");
        assert_ne!(report["type"], "failed", "{report}");
        if report["type"] == "completions" {
            return report;
        }
    }
}

fn labels(report: &Value) -> Vec<&str> {
    report["options"]
        .as_array()
        .unwrap()
        .iter()
        .map(|option| option["label"].as_str().unwrap())
        .collect()
}

fn ask(text: &str, cursor: usize) -> Value {
    let (style, reports) = started();
    style.complete(1, text, cursor);
    completions(&reports)
}

#[test]
fn a_field_comes_back_with_its_type_and_the_ticket_asked_with() {
    let (style, reports) = started();
    let source = "p = {x: 1, y: \"s\"}\np.";
    style.complete(7, source, source.len());
    let report = completions(&reports);
    assert_eq!(report["ticket"], 7);
    assert_eq!(report["from"], source.len());
    assert_eq!(
        report["options"],
        serde_json::json!([
            {"kind": "field", "label": "x", "detail": "Number"},
            {"kind": "field", "label": "y", "detail": "String"},
        ])
    );
}

#[test]
fn from_is_a_byte_offset_past_accents_and_emoji() {
    let source = "# é 👩‍👩‍👧\nprint(\"é😀\")\nzebra = 1\nzeb";
    let report = ask(source, source.len());
    assert_eq!(report["from"], source.len() - "zeb".len());
    assert_eq!(labels(&report), ["zebra"]);
}

#[test]
fn a_cursor_past_the_end_is_the_end() {
    let source = "zebra = 1\nzeb";
    for cursor in [source.len() + 1, usize::MAX] {
        assert_eq!(labels(&ask(source, cursor)), ["zebra"], "{cursor}");
    }
}

#[test]
fn every_cursor_and_broken_text_is_answered() {
    let (style, reports) = started();
    let sources = [
        "é = \"😀\"\né.",
        "p = {x: ((((\nmatch p do A(",
        "\"unterminated 😀",
        "",
    ];
    let mut ticket = 0;
    for source in sources {
        for cursor in 0..=source.len() + 1 {
            ticket += 1;
            style.complete(ticket, source, cursor);
            let report = completions(&reports);
            assert_eq!(report["ticket"], ticket);
            if let Some(from) = report["from"].as_u64() {
                assert!(source.is_char_boundary(from as usize), "{source:?} {from}");
                assert!(from as usize <= cursor);
            }
        }
    }
}

#[test]
fn nothing_completes_in_a_comment() {
    let report = ask("# hello", 7);
    assert_eq!(report["from"], Value::Null);
    assert!(labels(&report).is_empty());
}

#[test]
fn the_vocabulary_is_the_one_the_text_uses() {
    let turtle = ask("forward(1)\nforw", 15);
    assert_eq!(labels(&turtle), ["forward"]);
    let canvas = "init = {n: 0}\ndraw = program(m) do [Segment] done\nx = Seg";
    assert!(labels(&ask(canvas, canvas.len())).contains(&"Segment"));
}

#[test]
fn the_librarys_helpers_are_left_out_under_either_vocabulary() {
    let canvas = "init = {n: 0}\ndraw = program(m) do [Segment] done\nx = ";
    for source in ["x = ", canvas] {
        let report = ask(source, source.len());
        let found = labels(&report);
        assert!(found.contains(&"sort"));
        for helper in [
            "dict_rotate_left",
            "sort_onto",
            "key_of",
            "canvas_key_of",
            "DictLeaf",
            "DictNode",
        ] {
            assert!(!found.contains(&helper), "{helper} at {source:?}");
        }
    }
}

#[test]
fn an_ask_a_newer_one_replaces_is_not_answered_and_the_newest_is() {
    let (style, reports) = started();
    for ticket in 1..=50 {
        style.complete(ticket, "zebra = 1\nzeb", 13);
    }
    let mut last = 0;
    while last < 50 {
        let ticket = completions(&reports)["ticket"].as_u64().unwrap();
        assert!(ticket > last, "{ticket} came after {last}");
        last = ticket;
    }
}

#[test]
fn the_c_function_reads_only_the_length_given_and_keeps_no_pointer() {
    unsafe extern "C" fn control(context: *mut c_void, json: *const u8, len: usize) {
        // SAFETY: `context` is the boxed sender below, and `json` is valid for the call.
        let sender = unsafe { &*(context as *const Sender<Value>) };
        let text = unsafe { std::slice::from_raw_parts(json, len) };
        let _ = sender.send(serde_json::from_slice(text).unwrap());
    }
    let (sender, reports) = channel::<Value>();
    let context = Box::into_raw(Box::new(sender));
    let style = goat_style_new(GoatEngineCallbacks {
        context: context.cast(),
        control: Some(control),
        frame: None,
        closed: None,
    });
    let mut buffer = b"zebra = 1\nzebXXXXXXXXX".to_vec();
    // SAFETY: `style` is live, `buffer` outlives the call, and each length is within it;
    // a null text and a null engine are accepted.
    unsafe { goat_style_complete(style, 1, buffer.as_ptr(), 13, usize::MAX) };
    buffer.fill(0);
    drop(buffer);
    let report = completions(&reports);
    assert_eq!(labels(&report), ["zebra"]);
    // SAFETY: as above.
    unsafe { goat_style_complete(style, 2, std::ptr::null(), 99, 99) };
    let report = completions(&reports);
    assert_eq!(report["ticket"], 2);
    assert_eq!(report["from"], 0);
    // SAFETY: a null engine does nothing; `style` is freed once, and with no `closed`
    // nothing reads `context` afterwards.
    unsafe {
        goat_style_complete(std::ptr::null(), 3, std::ptr::null(), 0, 0);
        goat_style_free(style);
        drop(Box::from_raw(context));
    }
}

#[test]
fn the_header_declares_the_completion_function() {
    let header = include_str!("../include/goat_engine.h");
    assert!(header.contains("goat_style_complete("));
}
