//! The editor engine through its public seam and through the C functions:
//! events go in with tickets, `Doc`s come out carrying the ticket they answer.

use goat_apple::{
    EditorBudgets, EditorEngine, GoatEditorChange, GoatEngineCallbacks, Sink, goat_editor_changed,
    goat_editor_free, goat_editor_loaded, goat_editor_new, goat_editor_pressed,
    goat_editor_selected,
};
use serde_json::Value;
use std::ffi::c_void;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

const WAIT: Duration = Duration::from_secs(30);

#[derive(Clone, Default)]
struct Log(Arc<(Mutex<Vec<Value>>, Condvar, Mutex<bool>)>);

impl Sink for Log {
    fn control(&mut self, json: &str) {
        self.lock().push(serde_json::from_str(json).expect("JSON"));
        self.0.1.notify_all();
    }

    fn frame(&mut self, _: &[u8]) {
        panic!("the editor engine draws no frames");
    }

    fn closed(&mut self) {
        *self.0.2.lock().unwrap_or_else(PoisonError::into_inner) = true;
    }
}

impl Log {
    fn lock(&self) -> MutexGuard<'_, Vec<Value>> {
        self.0.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn wait(&self, kind: &str, ticket: Option<u64>) -> Value {
        let deadline = Instant::now() + WAIT;
        let mut heard = self.lock();
        loop {
            let found = heard.iter().find(|m| {
                m["type"] == kind && ticket.is_none_or(|t| m["ticket"].as_u64() == Some(t))
            });
            if let Some(found) = found {
                return found.clone();
            }
            let left = deadline.saturating_duration_since(Instant::now());
            assert!(!left.is_zero(), "timed out; heard {heard:?}");
            heard = self.0.1.wait_timeout(heard, left).unwrap().0;
        }
    }

    fn doc(&self, ticket: u64) -> Value {
        self.wait("doc", Some(ticket))
    }
}

fn started() -> (EditorEngine, Log) {
    let log = Log::default();
    let editor = EditorEngine::new(log.clone());
    log.wait("ready", None);
    (editor, log)
}

#[test]
fn a_loaded_text_comes_back_as_a_doc_with_the_ticket_it_answers() {
    let (editor, log) = started();
    editor.loaded(7, "héllo");
    let doc = log.doc(7);
    assert_eq!(doc["text"], "héllo");
    assert_eq!(
        (doc["anchor"].as_i64(), doc["head"].as_i64()),
        (Some(0), Some(0))
    );
    assert_eq!(
        (doc["can_undo"].as_bool(), doc["can_redo"].as_bool()),
        (Some(false), Some(false))
    );
}

#[test]
fn a_change_is_applied_in_utf8_bytes_and_undone_by_goat() {
    let (editor, log) = started();
    editor.loaded(1, "héllo");
    let base = log.doc(1)["rev"].as_i64().unwrap();
    editor.changed(2, base, (3, 3), "!", "type", 0);
    let typed = log.doc(2);
    assert_eq!(typed["text"], "hé!llo");
    assert_eq!(typed["can_undo"], true);
    let base = typed["rev"].as_i64().unwrap();
    editor.pressed(3, base, "Mod-z", 5000);
    let undone = log.doc(3);
    assert_eq!(undone["text"], "héllo");
    assert_eq!(undone["can_redo"], true);
    let binds = undone["binds"].as_array().unwrap();
    assert!(
        binds
            .iter()
            .any(|b| b["chord"] == "Mod-z" && b["label"].is_string()),
        "{binds:?}"
    );
}

#[test]
fn a_change_made_against_an_older_revision_is_rebased() {
    let (editor, log) = started();
    editor.loaded(1, "abc");
    let base = log.doc(1)["rev"].as_i64().unwrap();
    editor.changed(2, base, (3, 3), "d", "type", 0);
    editor.changed(3, base, (0, 0), "x", "type", 0);
    assert_eq!(log.doc(3)["text"], "xabcd");
}

#[test]
fn the_selection_is_kept() {
    let (editor, log) = started();
    editor.loaded(1, "abc");
    let base = log.doc(1)["rev"].as_i64().unwrap();
    editor.selected(2, base, 1, 2);
    let doc = log.doc(2);
    assert_eq!(
        (doc["anchor"].as_i64(), doc["head"].as_i64()),
        (Some(1), Some(2))
    );
}

#[test]
fn a_program_that_outgrows_its_heap_fails_once_and_stays_dead() {
    let log = Log::default();
    let budgets = EditorBudgets {
        call: Duration::from_secs(30),
        heap: 4 << 20,
    };
    let editor = EditorEngine::with_budgets(log.clone(), budgets);
    log.wait("ready", None);
    editor.loaded(1, &"x".repeat(1 << 20));
    let failed = log.wait("failed", None);
    assert!(failed["message"].is_string());
    editor.loaded(2, "again");
    std::thread::sleep(Duration::from_millis(100));
    assert!(
        !log.lock()
            .iter()
            .any(|m| m["type"] == "doc" && m["ticket"] == 2)
    );
}

#[test]
fn dropping_the_engine_closes_the_sink() {
    let (editor, log) = started();
    drop(editor);
    assert!(*log.0.2.lock().unwrap());
}

type Shared = (Mutex<Vec<String>>, Condvar);

unsafe extern "C" fn control(context: *mut c_void, json: *const u8, len: usize) {
    // SAFETY: `context` is the `Shared` the test keeps alive, and `json` is valid for `len`.
    let (heard, ready) = unsafe { &*(context as *const Shared) };
    let text = String::from_utf8(unsafe { std::slice::from_raw_parts(json, len) }.to_vec());
    heard.lock().unwrap().push(text.expect("UTF-8"));
    ready.notify_all();
}

fn heard_doc(shared: &Shared, ticket: u64) -> Value {
    let deadline = Instant::now() + WAIT;
    let mut heard = shared.0.lock().unwrap();
    loop {
        let found = heard
            .iter()
            .map(|json| serde_json::from_str::<Value>(json).unwrap())
            .find(|m| m["type"] == "doc" && m["ticket"] == ticket);
        if let Some(found) = found {
            return found;
        }
        let left = deadline.saturating_duration_since(Instant::now());
        assert!(!left.is_zero(), "timed out; heard {heard:?}");
        heard = shared.1.wait_timeout(heard, left).unwrap().0;
    }
}

#[test]
fn the_c_functions_drive_the_document_program() {
    let shared: Arc<Shared> = Arc::default();
    let callbacks = GoatEngineCallbacks {
        context: Arc::as_ptr(&shared) as *mut c_void,
        control: Some(control),
        frame: None,
        closed: None,
    };
    let editor = goat_editor_new(callbacks);
    let (text, group) = (b"ab", b"type");
    // SAFETY: `editor` is live until the free below, and the slices outlive each call.
    unsafe {
        goat_editor_loaded(editor, 1, text.as_ptr(), text.len());
    }
    let base = heard_doc(&shared, 1)["rev"].as_i64().unwrap();
    let change = GoatEditorChange {
        base,
        from: 2,
        to: 2,
        time: 0,
        text: b"c".as_ptr(),
        text_len: 1,
        group: group.as_ptr(),
        group_len: group.len(),
    };
    // SAFETY: as above, and `change` outlives the call.
    unsafe { goat_editor_changed(editor, 2, &change) };
    let typed = heard_doc(&shared, 2);
    assert_eq!(typed["text"], "abc");
    let chord = b"Mod-z";
    // SAFETY: as above.
    unsafe {
        goat_editor_selected(editor, 3, typed["rev"].as_i64().unwrap(), 0, 0);
        goat_editor_pressed(
            editor,
            4,
            typed["rev"].as_i64().unwrap(),
            chord.as_ptr(),
            chord.len(),
            9000,
        );
    }
    assert_eq!(heard_doc(&shared, 4)["text"], "ab");
    // SAFETY: the editor is live, and not freed until this call.
    unsafe { goat_editor_free(editor) };
}

#[test]
fn null_arguments_do_nothing() {
    // SAFETY: each function accepts a null editor and a null text.
    unsafe {
        goat_editor_loaded(std::ptr::null(), 0, std::ptr::null(), 0);
        goat_editor_changed(std::ptr::null(), 0, std::ptr::null());
        goat_editor_selected(std::ptr::null(), 0, 0, 0, 0);
        goat_editor_pressed(std::ptr::null(), 0, 0, std::ptr::null(), 0, 0);
        goat_editor_free(std::ptr::null_mut());
    }
}

#[test]
fn the_header_declares_every_editor_function_the_library_exports() {
    let header = include_str!("../include/goat_engine.h");
    for name in [
        "goat_editor_new",
        "goat_editor_loaded",
        "goat_editor_changed",
        "goat_editor_selected",
        "goat_editor_pressed",
        "goat_editor_free",
    ] {
        assert!(
            header.contains(&format!("{name}(")),
            "{name} is not declared"
        );
    }
}
