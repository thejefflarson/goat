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
    can_undo: bool,
    can_redo: bool,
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
    changed_in(base, from, to, text, "type", 0)
}

fn changed_in(base: i64, from: i64, to: i64, text: &str, group: &str, time: i64) -> EventValue {
    EventValue::new(
        "Changed",
        Payload::Leaves(vec![
            Leaf::Int(base),
            Leaf::Int(from),
            Leaf::Int(to),
            Leaf::Text(text.to_string()),
            Leaf::Text(group.to_string()),
            Leaf::Int(time),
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
                can_undo,
                can_redo,
            } => Some(Doc {
                rev: *rev,
                text: text.clone(),
                anchor: *anchor,
                head: *head,
                can_undo: *can_undo,
                can_redo: *can_redo,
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
            head: 0,
            can_undo: false,
            can_redo: false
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
fn a_press_that_is_not_undo_or_redo_changes_nothing() {
    let (mut editor, doc) = with("abc");
    assert_eq!(send(&mut editor, &pressed(doc.rev, "Mod-b")), doc);
    assert_eq!(send(&mut editor, &pressed(doc.rev, "Mod-z")), doc);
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
// Undo and redo.

const UNDO: &str = "Mod-z";
const REDO: &str = "Mod-Shift-z";

fn type_at(editor: &mut Interactive<SceneHost>, doc: &Doc, at: i64, text: &str, time: i64) -> Doc {
    send(editor, &changed_in(doc.rev, at, at, text, "type", time))
}

#[test]
fn undo_takes_back_an_edit_and_redo_puts_it_back() {
    let (mut editor, doc) = with("hello");
    let doc = send(
        &mut editor,
        &changed_in(doc.rev, 5, 5, " world", "paste", 0),
    );
    assert!(doc.can_undo && !doc.can_redo);
    let undone = send(&mut editor, &pressed(doc.rev, UNDO));
    assert_eq!(undone.text, "hello");
    assert!(!undone.can_undo && undone.can_redo);
    let redone = send(&mut editor, &pressed(undone.rev, REDO));
    assert_eq!(redone.text, "hello world");
    assert!(redone.can_undo && !redone.can_redo);
}

#[test]
fn ctrl_y_also_redoes() {
    let (mut editor, doc) = with("a");
    let doc = send(&mut editor, &changed_in(doc.rev, 1, 1, "b", "paste", 0));
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert_eq!(send(&mut editor, &pressed(doc.rev, "Ctrl-y")).text, "ab");
}

#[test]
fn undo_and_redo_with_nothing_to_do_leave_the_document_alone() {
    let (mut editor, doc) = with("abc");
    assert_eq!(send(&mut editor, &pressed(doc.rev, UNDO)), doc);
    assert_eq!(send(&mut editor, &pressed(doc.rev, REDO)), doc);
}

#[test]
fn loading_a_document_starts_a_fresh_history() {
    let (mut editor, doc) = with("a");
    let doc = send(&mut editor, &changed_in(doc.rev, 1, 1, "b", "paste", 0));
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert!(doc.can_redo);
    let doc = send(&mut editor, &loaded("fresh"));
    assert!(!doc.can_undo && !doc.can_redo);
}

#[test]
fn a_new_edit_clears_what_could_be_redone() {
    let (mut editor, doc) = with("a");
    let doc = send(&mut editor, &changed_in(doc.rev, 1, 1, "b", "paste", 0));
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert!(doc.can_redo);
    let doc = send(&mut editor, &changed_in(doc.rev, 1, 1, "c", "paste", 0));
    assert!(!doc.can_redo);
    assert_eq!(send(&mut editor, &pressed(doc.rev, REDO)), doc);
}

#[test]
fn undo_restores_the_selection_from_before_the_edit_and_redo_the_one_after() {
    let (mut editor, doc) = with("hello world");
    let doc = send(&mut editor, &selected(doc.rev, 0, 5));
    let doc = send(&mut editor, &changed_in(doc.rev, 0, 5, "bye", "paste", 0));
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert_eq!(
        (doc.text.as_str(), doc.anchor, doc.head),
        ("hello world", 0, 5)
    );
    let doc = send(&mut editor, &pressed(doc.rev, REDO));
    assert_eq!(
        (doc.text.as_str(), doc.anchor, doc.head),
        ("bye world", 3, 3)
    );
}

#[test]
fn typing_in_a_row_is_one_step() {
    let (mut editor, mut doc) = with("");
    for (n, letter) in ["a", "b", "c"].into_iter().enumerate() {
        doc = type_at(&mut editor, &doc, n as i64, letter, 100 * n as i64);
    }
    assert_eq!(doc.text, "abc");
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert_eq!(doc.text, "");
    assert!(!doc.can_undo);
}

#[test]
fn typing_a_second_apart_is_two_steps() {
    let (mut editor, doc) = with("");
    let doc = type_at(&mut editor, &doc, 0, "a", 0);
    let doc = type_at(&mut editor, &doc, 1, "b", 999);
    let doc = type_at(&mut editor, &doc, 2, "c", 1999);
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert_eq!(doc.text, "ab", "999 ms merges and 1000 ms does not");
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert_eq!(doc.text, "");
    assert!(!doc.can_undo);
}

#[test]
fn typing_that_is_not_adjacent_or_not_typing_is_its_own_step() {
    let (mut editor, doc) = with("");
    let doc = type_at(&mut editor, &doc, 0, "ab", 0);
    let doc = type_at(&mut editor, &doc, 0, "c", 10);
    let doc = send(&mut editor, &changed_in(doc.rev, 3, 3, "d", "paste", 20));
    let doc = send(&mut editor, &changed_in(doc.rev, 4, 4, "e", "paste", 30));
    assert_eq!(doc.text, "cabde");
    let mut texts = vec![];
    let mut doc = doc;
    while doc.can_undo {
        doc = send(&mut editor, &pressed(doc.rev, UNDO));
        texts.push(doc.text.clone());
    }
    assert_eq!(texts, ["cabd", "cab", "ab", ""]);
}

#[test]
fn deleting_backwards_or_forwards_in_a_row_is_one_step() {
    let (mut editor, doc) = with("abcdef");
    let doc = send(&mut editor, &changed_in(doc.rev, 5, 6, "", "type", 0));
    let doc = send(&mut editor, &changed_in(doc.rev, 4, 5, "", "type", 10));
    let doc = send(&mut editor, &changed_in(doc.rev, 3, 4, "", "type", 20));
    assert_eq!(doc.text, "abc");
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert_eq!(doc.text, "abcdef");
    assert!(!doc.can_undo);
    let doc = send(&mut editor, &changed_in(doc.rev, 0, 1, "", "type", 5000));
    let doc = send(&mut editor, &changed_in(doc.rev, 0, 1, "", "type", 5010));
    assert_eq!(doc.text, "cdef");
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert_eq!(doc.text, "abcdef");
}

#[test]
fn typing_after_an_undo_does_not_merge_into_the_step_it_followed() {
    let (mut editor, doc) = with("");
    let doc = type_at(&mut editor, &doc, 0, "a", 0);
    let doc = type_at(&mut editor, &doc, 1, "b", 10);
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    let doc = send(&mut editor, &pressed(doc.rev, REDO));
    assert_eq!(doc.text, "ab");
    let doc = type_at(&mut editor, &doc, 2, "c", 20);
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert_eq!(doc.text, "ab", "the typed c is a step of its own");
}

#[test]
fn a_widget_change_racing_an_undo_rebases_around_it() {
    let (mut editor, doc) = with("ab");
    let typed = send(&mut editor, &changed_in(doc.rev, 1, 1, "X", "paste", 0));
    assert_eq!(typed.text, "aXb");
    send(&mut editor, &pressed(typed.rev, UNDO));
    let after = send(&mut editor, &changed(typed.rev, 3, 3, "Y"));
    assert_eq!(after.text, "abY", "after the undone text");
    let (mut editor, doc) = with("ab");
    let typed = send(&mut editor, &changed_in(doc.rev, 1, 1, "X", "paste", 0));
    send(&mut editor, &pressed(typed.rev, UNDO));
    let after = send(&mut editor, &changed(typed.rev, 2, 2, "Z"));
    assert_eq!(after.text, "aZb", "at the point the undone text left");
    assert!(!after.can_redo, "the widget's own edit ends the redo line");
}

#[test]
fn history_keeps_five_hundred_steps_and_drops_the_oldest() {
    let (mut editor, mut doc) = with("");
    for n in 0..600 {
        doc = send(&mut editor, &changed_in(doc.rev, n, n, "x", "paste", 0));
    }
    let mut undone = 0;
    while doc.can_undo {
        doc = send(&mut editor, &pressed(doc.rev, UNDO));
        undone += 1;
    }
    assert_eq!(undone, 500);
    assert_eq!(doc.text.len(), 100, "the 100 oldest steps are gone");
    for _ in 0..500 {
        doc = send(&mut editor, &pressed(doc.rev, REDO));
    }
    assert_eq!(doc.text.len(), 600);
    assert!(!doc.can_redo);
}

#[test]
fn history_keeps_four_mebibytes_of_text_and_drops_the_oldest() {
    let half = 512 * 1024;
    let block = "x".repeat(half);
    let (mut editor, mut doc) = with("");
    for n in 0..10 {
        doc = if n % 2 == 0 {
            send(&mut editor, &changed_in(doc.rev, 0, 0, &block, "paste", 0))
        } else {
            send(
                &mut editor,
                &changed_in(doc.rev, 0, half as i64, "", "paste", 0),
            )
        };
    }
    assert!(doc.text.is_empty());
    let mut undone = 0;
    while doc.can_undo {
        doc = send(&mut editor, &pressed(doc.rev, UNDO));
        undone += 1;
    }
    assert_eq!(undone, 8, "eight steps of half a mebibyte are four");
}

fn selection_before(editor: &mut Interactive<SceneHost>, doc: &Doc, bytes: &mut Gen) -> Doc {
    let (a, b) = (boundary(bytes, &doc.text), boundary(bytes, &doc.text));
    send(editor, &selected(doc.rev, a as i64, b as i64))
}

#[test]
fn undo_inverts_each_step_and_redo_applies_it_again() {
    let mut editor = document();
    for seed in 0..300 {
        let mut bytes = Gen::from_seed(seed);
        let mut doc = send(&mut editor, &loaded(&bytes.text(6)));
        let mut states = vec![(doc.text.clone(), (doc.anchor, doc.head))];
        let mut edits = vec![];
        for _ in 0..1 + bytes.below(12) {
            doc = selection_before(&mut editor, &doc, &mut bytes);
            let before = (doc.anchor, doc.head);
            let (from, to) = range(&mut bytes, &doc.text);
            let text = bytes.text(3);
            let group = ["paste", "drop", "format", "complete"][bytes.below(4)];
            doc = send(
                &mut editor,
                &changed_in(doc.rev, from as i64, to as i64, &text, group, 0),
            );
            let caret = (from + text.len()) as i64;
            edits.push((before, (caret, caret)));
            states.push((doc.text.clone(), (doc.anchor, doc.head)));
        }
        let steps = edits.len();
        for k in (0..steps).rev() {
            doc = send(&mut editor, &pressed(doc.rev, UNDO));
            assert_eq!(doc.text, states[k].0, "seed {seed}: undo of step {k}");
            assert_eq!((doc.anchor, doc.head), edits[k].0, "seed {seed}: selection");
            assert_eq!(doc.can_undo, k > 0, "seed {seed}");
            assert!(doc.can_redo, "seed {seed}");
        }
        for k in 0..steps {
            doc = send(&mut editor, &pressed(doc.rev, REDO));
            assert_eq!(doc.text, states[k + 1].0, "seed {seed}: redo of step {k}");
            assert_eq!((doc.anchor, doc.head), edits[k].1, "seed {seed}: selection");
            assert_eq!(doc.can_redo, k + 1 < steps, "seed {seed}");
        }
    }
}

// ---------------------------------------------------------------------------
// Commands: a bound chord edits goat's own text. Texts below mark the
// selection in the text: `|` is the head (the caret when alone) and `^` the
// anchor.

fn marked(text: &str) -> (String, i64, i64) {
    let mut plain = String::new();
    let (mut anchor, mut head) = (None, None);
    for c in text.chars() {
        match c {
            '^' => anchor = Some(plain.len() as i64),
            '|' => head = Some(plain.len() as i64),
            c => plain.push(c),
        }
    }
    let head = head.expect("a marked text has a `|`");
    (plain, anchor.unwrap_or(head), head)
}

fn show(doc: &Doc) -> String {
    let mut marks = vec![(doc.head as usize, '|')];
    if doc.anchor != doc.head {
        marks.push((doc.anchor as usize, '^'));
    }
    marks.sort_by_key(|(at, mark)| (std::cmp::Reverse(*at), *mark == '|'));
    let mut out = doc.text.clone();
    for (at, mark) in marks {
        out.insert(at, mark);
    }
    out
}

fn open(text: &str) -> (Interactive<SceneHost>, Doc) {
    let (plain, anchor, head) = marked(text);
    let (mut editor, doc) = with(&plain);
    let doc = send(&mut editor, &selected(doc.rev, anchor, head));
    (editor, doc)
}

/// The text, marked, after the chord is pressed over `text`.
fn press(text: &str, chord: &str) -> String {
    let (mut editor, doc) = open(text);
    show(&send(&mut editor, &pressed(doc.rev, chord)))
}

fn binds(editor: &mut Interactive<SceneHost>) -> Vec<(String, String)> {
    editor.draw().unwrap();
    let commands = std::mem::take(&mut editor.sink_mut().commands);
    let frame = commands.iter().rposition(|c| *c == SceneCommand::Begin);
    commands[frame.unwrap()..]
        .iter()
        .filter_map(|command| match command {
            SceneCommand::Bind { chord, label } => Some((chord.clone(), label.clone())),
            _ => None,
        })
        .collect()
}

#[test]
fn every_handled_chord_is_drawn_with_its_label() {
    let mut editor = document();
    let drawn = binds(&mut editor);
    let expected = [
        ("Enter", "New line"),
        ("Mod-Enter", "New line below"),
        ("Mod-/", "Comment or uncomment"),
        ("Mod-]", "Indent"),
        ("Mod-[", "Outdent"),
        ("Mod-z", "Undo"),
        ("Mod-Shift-z", "Redo"),
        ("Ctrl-y", "Redo"),
        ("Alt-Up", "Move line up"),
        ("Alt-Down", "Move line down"),
        ("Alt-Shift-Up", "Copy line up"),
        ("Alt-Shift-Down", "Copy line down"),
        ("Mod-Shift-k", "Delete line"),
        ("Mod-l", "Select line"),
    ];
    let expected: Vec<(String, String)> = expected
        .iter()
        .map(|(chord, label)| (chord.to_string(), label.to_string()))
        .collect();
    assert_eq!(drawn, expected);
    for (chord, _) in &drawn {
        assert!(
            !drawn
                .iter()
                .any(|(c, _)| c.eq_ignore_ascii_case(chord) && c != chord),
            "{chord} is spelled one way"
        );
    }
}

const HISTORY: [&str; 3] = [UNDO, REDO, "Ctrl-y"];

#[test]
fn every_drawn_chord_is_handled_and_a_chord_not_drawn_is_not() {
    // A handled chord on "x\ny" with the caret at 0 changes the document;
    // the program keeps no chord it does not draw.
    let (mut editor, doc) = open("|x\ny");
    let drawn = binds(&mut editor);
    for (chord, _) in drawn
        .iter()
        .filter(|(chord, _)| !HISTORY.contains(&chord.as_str()))
    {
        let (mut editor, doc) = open("w\n  x|\ny");
        let after = send(&mut editor, &pressed(doc.rev, chord));
        assert!(
            after != doc,
            "{chord} did nothing over a document with two lines"
        );
    }
    for chord in ["Mod-j", "Alt-Left", "Shift-Enter", "Alt-é", "Tab"] {
        assert_eq!(send(&mut editor, &pressed(doc.rev, chord)), doc, "{chord}");
    }
}

#[test]
fn enter_starts_a_line_with_the_indent_of_the_one_it_leaves() {
    assert_eq!(press("a|b", "Enter"), "a\n|b");
    assert_eq!(press("  ab|", "Enter"), "  ab\n  |");
    assert_eq!(press("    a|b", "Enter"), "    a\n    |b");
    assert_eq!(press("|", "Enter"), "\n|");
    assert_eq!(press("|a", "Enter"), "\n|a");
    assert_eq!(press("x\n  y|\nz", "Enter"), "x\n  y\n  |\nz");
}

#[test]
fn enter_goes_two_deeper_after_a_word_or_bracket_that_opens_a_block() {
    for opener in ["do", "then", "else", "{", "[", "("] {
        assert_eq!(
            press(&format!("  f {opener}|"), "Enter"),
            format!("  f {opener}\n    |"),
            "{opener}"
        );
    }
    assert_eq!(
        press("x = program(a) do   |", "Enter"),
        "x = program(a) do   \n  |"
    );
    assert_eq!(press("do|", "Enter"), "do\n  |");
}

#[test]
fn enter_goes_no_deeper_when_the_opener_is_part_of_a_longer_word_or_is_not_before_the_caret() {
    for line in [
        "redo",
        "undo",
        "undone",
        "x_do",
        "elsewhere",
        "bathen",
        "do x",
        "}",
    ] {
        assert_eq!(
            press(&format!("{line}|"), "Enter"),
            format!("{line}\n|"),
            "{line}"
        );
    }
    assert_eq!(press("a do|\nb", "Enter"), "a do\n  |\nb");
    assert_eq!(press("a |do", "Enter"), "a \n|do");
    assert_eq!(press("é do|", "Enter"), "é do\n  |");
}

#[test]
fn enter_replaces_the_selection_and_copies_at_most_the_indent_before_the_caret() {
    assert_eq!(press("a^bc|d", "Enter"), "a\n|d");
    assert_eq!(press("  ^a\n  b|c", "Enter"), "  \n  |c");
    assert_eq!(press("  |  x", "Enter"), "  \n  |  x");
    assert_eq!(press("|bc^ a do", "Enter"), "\n| a do");
}

#[test]
fn mod_enter_opens_a_line_below_with_the_indent_of_the_current_one() {
    assert_eq!(press("a|b\nc", "Mod-Enter"), "ab\n|\nc");
    assert_eq!(press("  a|b\nc", "Mod-Enter"), "  ab\n  |\nc");
    assert_eq!(press("ab|", "Mod-Enter"), "ab\n|");
    assert_eq!(press("|", "Mod-Enter"), "\n|");
    assert_eq!(press("f do|\nx", "Mod-Enter"), "f do\n  |\nx");
    assert_eq!(press("|f then  \nx", "Mod-Enter"), "f then  \n  |\nx");
}

#[test]
fn mod_enter_opens_below_the_last_line_a_selection_touches() {
    assert_eq!(press("  ^a\n  b|\nc", "Mod-Enter"), "  a\n  b\n  |\nc");
    assert_eq!(press("^a\nb\n|c", "Mod-Enter"), "a\nb\n|\nc");
    assert_eq!(press("a\nb^c\nd|e", "Mod-Enter"), "a\nbc\nde\n|");
}

#[test]
fn comment_marks_each_line_and_a_second_press_takes_the_marks_off() {
    assert_eq!(press("a|b", "Mod-/"), "# a|b");
    assert_eq!(press("# a|b", "Mod-/"), "a|b");
    assert_eq!(press("#a|b", "Mod-/"), "a|b");
    assert_eq!(press("  # a|b", "Mod-/"), "  a|b");
    assert_eq!(press("^a\nb\nc|", "Mod-/"), "^# a\n# b\n# c|");
    assert_eq!(press("^# a\n# b\n# c|", "Mod-/"), "^a\nb\nc|");
}

#[test]
fn a_selection_with_any_line_unmarked_is_marked_throughout_and_blank_lines_are_left_out() {
    assert_eq!(press("^# a\nb\n# c|", "Mod-/"), "^# # a\n# b\n# # c|");
    assert_eq!(press("^a\n\n  \nb|", "Mod-/"), "^# a\n\n  \n# b|");
    assert_eq!(press("^# a\n\n# b|", "Mod-/"), "^a\n\nb|");
}

#[test]
fn comment_marks_line_up_at_the_least_indented_line() {
    assert_eq!(
        press("^  a\n    b\n  c|", "Mod-/"),
        "^  # a\n  #   b\n  # c|"
    );
    assert_eq!(press("^  # a\n  #   b|", "Mod-/"), "^  a\n    b|");
}

#[test]
fn comment_on_blank_lines_alone_marks_them_and_stops_at_the_documents_edges() {
    assert_eq!(press("|", "Mod-/"), "# |");
    assert_eq!(press("^\n|", "Mod-/"), "^# \n|");
    assert_eq!(press("a\n|", "Mod-/"), "a\n# |");
    assert_eq!(press("^a\nb|\n", "Mod-/"), "^# a\n# b|\n");
    assert_eq!(press("#|", "Mod-/"), "|");
}

#[test]
fn a_selection_ending_at_the_start_of_a_line_leaves_that_line_alone() {
    assert_eq!(press("^a\nb\n|c", "Mod-/"), "^# a\n# b\n|c");
    assert_eq!(press("^a\nb\n|c", "Mod-]"), "^  a\n  b\n|c");
    assert_eq!(press("^  a\n  b\n|  c", "Mod-["), "^a\nb\n|  c");
}

#[test]
fn indent_adds_two_spaces_to_each_line_with_text() {
    assert_eq!(press("a|b", "Mod-]"), "  a|b");
    assert_eq!(press("|ab", "Mod-]"), "  |ab");
    assert_eq!(press("^a\n\n  b|", "Mod-]"), "^  a\n\n    b|");
    assert_eq!(press("|", "Mod-]"), "  |");
    assert_eq!(press("^\n  \n|", "Mod-]"), "^  \n    \n|");
    assert_eq!(press("a\n^b|", "Mod-]"), "a\n^  b|");
}

#[test]
fn outdent_takes_up_to_two_spaces_off_each_line() {
    assert_eq!(press("  a|b", "Mod-["), "a|b");
    assert_eq!(press("    a|b", "Mod-["), "  a|b");
    assert_eq!(press(" a|b", "Mod-["), "a|b");
    assert_eq!(press("a|b", "Mod-["), "a|b");
    assert_eq!(press("^    a\n b\nc\n  d|", "Mod-["), "^  a\nb\nc\nd|");
    assert_eq!(press("  |", "Mod-["), "|");
    assert_eq!(press("   |  a", "Mod-["), " |  a");
}

#[test]
fn commands_that_change_nothing_start_no_step_and_leave_the_revision() {
    for (text, chord) in [
        ("a|b", "Mod-["),
        ("|", "Mod-["),
        ("|", "Mod-Shift-k"),
        ("|a", "Alt-Up"),
        ("a\n|b", "Alt-Down"),
        ("^a\nb|", "Alt-Down"),
        ("^a\nb|", "Alt-Up"),
    ] {
        let (mut editor, doc) = open(text);
        let after = send(&mut editor, &pressed(doc.rev, chord));
        assert_eq!(after, doc, "{chord} over {text:?}");
    }
}

#[test]
fn alt_up_and_down_move_the_lines_the_selection_touches() {
    assert_eq!(press("a\nb|\nc", "Alt-Up"), "b|\na\nc");
    assert_eq!(press("a\nb|\nc", "Alt-Down"), "a\nc\nb|");
    assert_eq!(press("a\nb\n|c", "Alt-Up"), "a\n|c\nb");
    assert_eq!(press("|a\nb\nc", "Alt-Down"), "b\n|a\nc");
    assert_eq!(press("a\n^b\nc|\nd", "Alt-Up"), "^b\nc|\na\nd");
    assert_eq!(press("a\n^b\nc|\nd", "Alt-Down"), "a\nd\n^b\nc|");
    assert_eq!(press("a\n^b\nc\n|d", "Alt-Down"), "a\nd\n^b\nc|");
}

#[test]
fn moving_lines_across_the_end_of_the_document_keeps_it_without_a_final_break() {
    assert_eq!(press("a\nb|", "Alt-Up"), "b|\na");
    assert_eq!(press("a|\nb", "Alt-Down"), "b\na|");
    assert_eq!(press("a\n|\n", "Alt-Up"), "|\na\n");
    assert_eq!(press("é|\nñ", "Alt-Down"), "ñ\né|");
}

#[test]
fn alt_shift_up_and_down_copy_the_lines() {
    assert_eq!(press("a\nb|\nc", "Alt-Shift-Up"), "a\nb|\nb\nc");
    assert_eq!(press("a\nb|\nc", "Alt-Shift-Down"), "a\nb\nb|\nc");
    assert_eq!(press("a\n^b\nc|", "Alt-Shift-Up"), "a\n^b\nc|\nb\nc");
    assert_eq!(press("a\n^b\nc|", "Alt-Shift-Down"), "a\nb\nc\n^b\nc|");
    assert_eq!(press("a|", "Alt-Shift-Down"), "a\na|");
    assert_eq!(press("|", "Alt-Shift-Up"), "|\n");
    assert_eq!(press("|", "Alt-Shift-Down"), "\n|");
}

#[test]
fn mod_shift_k_deletes_the_lines_the_selection_touches() {
    assert_eq!(press("a\nb|\nc", "Mod-Shift-k"), "a\n|c");
    assert_eq!(press("a\n^b\nc|\nd", "Mod-Shift-k"), "a\n|d");
    assert_eq!(press("|a\nb", "Mod-Shift-k"), "|b");
    assert_eq!(press("a\nb|", "Mod-Shift-k"), "a|");
    assert_eq!(press("a\n^b\nc|", "Mod-Shift-k"), "a|");
    assert_eq!(press("a|", "Mod-Shift-k"), "|");
    assert_eq!(press("^a\nb|", "Mod-Shift-k"), "|");
    assert_eq!(press("a\n|", "Mod-Shift-k"), "a|");
    assert_eq!(press("^a\nb\n|c", "Mod-Shift-k"), "|c");
}

#[test]
fn mod_l_selects_the_line_and_again_extends_by_a_line() {
    let (mut editor, doc) = open("a\nb|c\nd\ne");
    let doc = send(&mut editor, &pressed(doc.rev, "Mod-l"));
    assert_eq!(show(&doc), "a\n^bc\n|d\ne");
    let rev = doc.rev;
    let doc = send(&mut editor, &pressed(doc.rev, "Mod-l"));
    assert_eq!(show(&doc), "a\n^bc\nd\n|e");
    let doc = send(&mut editor, &pressed(doc.rev, "Mod-l"));
    assert_eq!(show(&doc), "a\n^bc\nd\ne|");
    let doc = send(&mut editor, &pressed(doc.rev, "Mod-l"));
    assert_eq!(show(&doc), "a\n^bc\nd\ne|");
    assert_eq!(doc.rev, rev, "selecting is not an edit");
    assert!(!doc.can_undo);
}

#[test]
fn mod_l_selects_whole_lines_under_a_multi_line_selection_and_at_the_edges() {
    assert_eq!(press("a\n^b\nc|d\ne", "Mod-l"), "a\n^b\ncd\n|e");
    assert_eq!(press("a|", "Mod-l"), "^a|");
    assert_eq!(press("^a|", "Mod-l"), "^a|");
    assert_eq!(press("|", "Mod-l"), "|");
    assert_eq!(press("a\n|", "Mod-l"), "a\n|");
    assert_eq!(press("|a\n", "Mod-l"), "^a\n|");
    assert_eq!(press("é|\nb", "Mod-l"), "^é\n|b");
}

#[test]
fn each_command_is_one_undo_step_that_restores_the_text_and_the_selection() {
    let cases = [
        ("a\nb|", "Enter"),
        ("a\nb|", "Mod-Enter"),
        ("^a\nb\nc|", "Mod-/"),
        ("^a\nb\nc|", "Mod-]"),
        ("^  a\n  b\n  c|", "Mod-["),
        ("a\n^b|\nc", "Alt-Up"),
        ("a\n^b\nc|\nd", "Alt-Down"),
        ("^a\nb|\nc", "Alt-Shift-Up"),
        ("^a\nb|\nc", "Alt-Shift-Down"),
        ("a\n^b\nc|\nd", "Mod-Shift-k"),
    ];
    for (text, chord) in cases {
        let (mut editor, start) = open(text);
        let done = send(&mut editor, &pressed(start.rev, chord));
        assert_ne!(done.text, start.text, "{chord}");
        assert!(done.can_undo && !done.can_redo, "{chord}");
        let back = send(&mut editor, &pressed(done.rev, UNDO));
        assert_eq!(show(&back), text, "undo of {chord}");
        assert!(!back.can_undo && back.can_redo, "{chord}");
        let again = send(&mut editor, &pressed(back.rev, REDO));
        assert_eq!(show(&again), show(&done), "redo of {chord}");
    }
}

#[test]
fn commands_do_not_merge_with_typing_or_with_each_other() {
    let (mut editor, doc) = open("a|");
    let doc = type_at(&mut editor, &doc, 1, "b", 0);
    let doc = send(&mut editor, &pressed(doc.rev, "Mod-]"));
    let doc = type_at(&mut editor, &doc, 4, "c", 1);
    let doc = send(&mut editor, &pressed(doc.rev, "Mod-]"));
    assert_eq!(doc.text, "    abc");
    let mut steps = vec![];
    let mut doc = doc;
    while doc.can_undo {
        doc = send(&mut editor, &pressed(doc.rev, UNDO));
        steps.push(doc.text.clone());
    }
    assert_eq!(steps, ["  abc", "  ab", "ab", "a"]);
}

#[test]
fn a_command_clears_what_could_be_redone() {
    let (mut editor, doc) = open("a|");
    let doc = send(&mut editor, &pressed(doc.rev, "Mod-]"));
    let doc = send(&mut editor, &pressed(doc.rev, UNDO));
    assert!(doc.can_redo);
    let doc = send(&mut editor, &pressed(doc.rev, "Mod-/"));
    assert!(!doc.can_redo);
}

#[test]
fn a_widget_change_in_flight_over_a_command_rebases_around_it() {
    let (mut editor, doc) = open("a\nb|");
    let base = doc.rev;
    let commented = send(&mut editor, &pressed(base, "Mod-/"));
    assert_eq!(commented.text, "a\n# b");
    let doc = send(&mut editor, &changed(base, 3, 3, "X"));
    assert_eq!(doc.text, "a\n# bX");
    let doc = send(&mut editor, &changed(base, 0, 0, "Y"));
    assert_eq!(doc.text, "Ya\n# bX");
    let moved = send(&mut editor, &pressed(base, "Alt-Up"));
    assert_eq!(moved.text, "# bX\nYa");
}

#[test]
fn a_command_that_would_pass_the_size_limit_is_refused() {
    let big = "a".repeat(1_048_576);
    let (mut editor, doc) = with(&big);
    let after = send(&mut editor, &pressed(doc.rev, "Mod-]"));
    assert_eq!(after, doc);
    let after = send(&mut editor, &pressed(doc.rev, "Mod-/"));
    assert_eq!(after, doc);
}

#[test]
fn commands_over_thousands_of_lines_finish() {
    let lines: Vec<String> = (0..20_000).map(|n| format!("  line {n}")).collect();
    let text = lines.join("\n");
    let (mut editor, doc) = with(&text);
    let doc = send(&mut editor, &selected(doc.rev, 0, text.len() as i64));
    let commented = send(&mut editor, &pressed(doc.rev, "Mod-/"));
    assert!(commented.text.starts_with("  # line 0\n  # line 1\n"));
    let outdented = send(&mut editor, &pressed(commented.rev, "Mod-["));
    assert!(outdented.text.starts_with("# line 0\n# line 1\n"));
    let undone = send(&mut editor, &pressed(outdented.rev, UNDO));
    assert_eq!(undone.text, commented.text);
    let long_line = "x".repeat(200_000);
    let (mut editor, doc) = with(&long_line);
    let doc = send(&mut editor, &selected(doc.rev, 100, 100));
    let doc = send(&mut editor, &pressed(doc.rev, "Enter"));
    assert_eq!(doc.text.len(), long_line.len() + 1);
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
    Press {
        chord: &'static str,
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
            Step::Press { chord } => format!(r#"{{"step":"press","chord":"{chord}"}}"#),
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
/// at bases that are hundreds of entries old. `undo` has the widget press the
/// undo and redo chords, which rewrite the text under its in-flight edits.
/// `commands` has it press the editing commands as well.
#[derive(Clone, Copy)]
struct Mode {
    loads: bool,
    long: bool,
    undo: bool,
    commands: bool,
}

const COMMANDS: [&str; 14] = [
    UNDO,
    REDO,
    "Ctrl-y",
    "Enter",
    "Mod-Enter",
    "Mod-/",
    "Mod-]",
    "Mod-[",
    "Alt-Up",
    "Alt-Down",
    "Alt-Shift-Up",
    "Alt-Shift-Down",
    "Mod-Shift-k",
    "Mod-l",
];

/// One random session, checked against the same events sent to `reference`,
/// whose log is never pruned or folded.
fn run_case(
    editor: &mut Interactive<SceneHost>,
    reference: &mut Interactive<SceneHost>,
    seed: u64,
    mode: Mode,
) -> Outcome {
    let Mode {
        loads,
        long,
        undo,
        commands,
    } = mode;
    let presses = undo || commands;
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
        let choice = bytes.below(if presses {
            16
        } else if loads {
            14
        } else {
            12
        });
        let choice = if long {
            // Mostly typing and processing; a Doc is rarely applied.
            match bytes.below(24) {
                0..=8 => 0,
                9 => 4,
                10 => 5,
                11..=17 => 6,
                18 if loads => 12,
                19 => 9,
                20 if presses => 14,
                21 if presses => 15,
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
            12 | 13 if loads => {
                let text = bytes.text(6);
                steps.push(Step::Load { text: text.clone() });
                widget.text = text.clone();
                widget.selection = (0, 0);
                widget.send(loaded(&text));
            }
            14 | 15 if widget.composing.is_none() => {
                let pool = if commands {
                    &COMMANDS[..]
                } else {
                    &COMMANDS[..3]
                };
                let chord = pool[bytes.below(pool.len())];
                steps.push(Step::Press { chord });
                widget.send(pressed(widget.base, chord));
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
        .or_else(|| quiescent_failure(&widget, editor, mode));
    Outcome {
        steps,
        initial,
        failure,
    }
}

fn quiescent_failure(
    widget: &Widget,
    editor: &mut Interactive<SceneHost>,
    mode: Mode,
) -> Option<String> {
    let Mode {
        loads,
        undo,
        commands: pressing,
        ..
    } = mode;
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
    if !(loads || undo || pressing) && widget.rewrites != 0 {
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
        r#"{{"seed":{seed},"loads":{},"long":{},"undo":{},"commands":{},"initial":{},"failure":{},"steps":[{}]}}"#,
        mode.loads,
        mode.long,
        mode.undo,
        mode.commands,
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
                "seed {seed} (loads: {}, long: {}, undo: {}, commands: {}) did not converge: {failure}\n\
                 replay: DOCUMENT_SEED={seed} cargo nextest run -p goat_wasmtime --test document\n\
                 trace: {path}",
                mode.loads, mode.long, mode.undo, mode.commands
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
            undo: false,
            commands: false,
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
            undo: false,
            commands: false,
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
            undo: false,
            commands: false,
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
            undo: false,
            commands: false,
        },
        60,
        6,
    );
}

#[test]
fn the_widget_equals_the_doc_when_undo_and_redo_are_mixed_in() {
    converges(
        Mode {
            loads: true,
            long: false,
            undo: true,
            commands: false,
        },
        CASES,
        100,
    );
}

#[test]
fn hundreds_of_entries_with_undo_and_redo_rebase_as_an_unbounded_log_would() {
    converges(
        Mode {
            loads: true,
            long: true,
            undo: true,
            commands: false,
        },
        60,
        6,
    );
}

#[test]
fn the_widget_equals_the_doc_when_editing_commands_are_mixed_in() {
    converges(
        Mode {
            loads: true,
            long: false,
            undo: true,
            commands: true,
        },
        CASES / 2,
        100,
    );
}

#[test]
fn hundreds_of_entries_with_commands_rebase_as_an_unbounded_log_would() {
    converges(
        Mode {
            loads: true,
            long: true,
            undo: true,
            commands: true,
        },
        60,
        6,
    );
}
