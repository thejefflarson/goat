//! The C seam, declared in `include/goat_engine.h`.

use crate::editor::EditorEngine;
use crate::engine::{Engine, Sink};
use crate::events::Pointer;
use crate::style::StyleEngine;
use std::ffi::c_void;

/// The host's three callbacks and the pointer they are handed back. Each runs
/// on the engine's delivery thread, one at a time.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct GoatEngineCallbacks {
    pub context: *mut c_void,
    pub control: Option<unsafe extern "C" fn(*mut c_void, *const u8, usize)>,
    pub frame: Option<unsafe extern "C" fn(*mut c_void, *const u8, usize)>,
    pub closed: Option<unsafe extern "C" fn(*mut c_void)>,
}

// SAFETY: the header makes the host answerable for `context` being usable from
// the engine's delivery thread until `closed` returns.
unsafe impl Send for GoatEngineCallbacks {}

impl Sink for GoatEngineCallbacks {
    fn control(&mut self, json: &str) {
        if let Some(control) = self.control {
            // SAFETY: the slice is valid for the call, as the header promises.
            unsafe { control(self.context, json.as_ptr(), json.len()) };
        }
    }

    fn frame(&mut self, bytes: &[u8]) {
        if let Some(frame) = self.frame {
            // SAFETY: as in `control`.
            unsafe { frame(self.context, bytes.as_ptr(), bytes.len()) };
        }
    }

    fn closed(&mut self) {
        if let Some(closed) = self.closed {
            // SAFETY: the host's `context` is still valid until this returns.
            unsafe { closed(self.context) };
        }
    }
}

/// `len` bytes at `bytes` as text, or "" for a null pointer.
///
/// # Safety
/// `bytes` must be valid for reads of `len` bytes, or null.
unsafe fn text<'a>(bytes: *const u8, len: usize) -> std::borrow::Cow<'a, str> {
    if bytes.is_null() {
        return "".into();
    }
    // SAFETY: the caller guarantees the range.
    String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(bytes, len) })
}

/// Start an engine. Free it with `goat_engine_free`.
#[unsafe(no_mangle)]
pub extern "C" fn goat_engine_new(callbacks: GoatEngineCallbacks) -> *mut Engine {
    Box::into_raw(Box::new(Engine::new(callbacks)))
}

/// Run `source`, or reload it into the interactive program that is live.
///
/// # Safety
/// `engine` came from `goat_engine_new` and is not freed; `source` is valid for
/// `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_engine_run(engine: *const Engine, source: *const u8, len: usize) {
    // SAFETY: the caller guarantees both pointers.
    if let Some(engine) = unsafe { engine.as_ref() } {
        engine.run(&unsafe { text(source, len) });
    }
}

/// # Safety
/// `engine` came from `goat_engine_new` and is not freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_engine_stop(engine: *const Engine) {
    // SAFETY: the caller guarantees the pointer.
    if let Some(engine) = unsafe { engine.as_ref() } {
        engine.stop();
    }
}

/// # Safety
/// `engine` came from `goat_engine_new` and is not freed; `key` is valid for
/// `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_engine_key(
    engine: *const Engine,
    key: *const u8,
    len: usize,
    down: bool,
) {
    // SAFETY: the caller guarantees both pointers.
    if let Some(engine) = unsafe { engine.as_ref() } {
        engine.key(&unsafe { text(key, len) }, down);
    }
}

/// `kind` is 0 for a move, 1 for a press and 2 for a release; any other value
/// is ignored.
///
/// # Safety
/// `engine` came from `goat_engine_new` and is not freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_engine_pointer(engine: *const Engine, kind: u32, x: f64, y: f64) {
    let kind = match kind {
        0 => Pointer::Move,
        1 => Pointer::Down,
        2 => Pointer::Up,
        _ => return,
    };
    // SAFETY: the caller guarantees the pointer.
    if let Some(engine) = unsafe { engine.as_ref() } {
        engine.pointer(kind, x, y);
    }
}

/// Stop the program and free the engine. `closed` is called once before this
/// returns, and no callback runs after. Do not call this from a callback.
///
/// # Safety
/// `engine` came from `goat_engine_new` and has not been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_engine_free(engine: *mut Engine) {
    if !engine.is_null() {
        // SAFETY: the caller guarantees the pointer is live and unique.
        drop(unsafe { Box::from_raw(engine) });
    }
}

/// The string at `pointer`, or `None` when it is null.
///
/// # Safety
/// `pointer` is null or a NUL-terminated string.
#[cfg(target_os = "macos")]
unsafe fn optional_string(pointer: *const std::ffi::c_char) -> Option<String> {
    // SAFETY: the caller guarantees a NUL-terminated string when not null.
    (!pointer.is_null()).then(|| {
        unsafe { std::ffi::CStr::from_ptr(pointer) }
            .to_string_lossy()
            .into_owned()
    })
}

/// Export `source` as the native app bundle at `app` (a NUL-terminated path),
/// with the tools named by `clang`, `swiftc`, `sdk` and `runtime` (NUL-terminated
/// paths, each null to search for a default).
/// Returns 0 on success, 1 when the program is run-once and so has no window to
/// put in an app, and 2 for any other failure. On a nonzero return `*error` is
/// a NUL-terminated message the caller frees with `goat_string_free`.
///
/// # Safety
/// `source` is valid for `len` bytes, `app`, `clang`, `swiftc`, `sdk` and
/// `runtime` are each null or a NUL-terminated string, `app` is not null, and
/// `error` is valid for a pointer write.
#[cfg(target_os = "macos")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_native_export(
    source: *const u8,
    len: usize,
    app: *const std::ffi::c_char,
    clang: *const std::ffi::c_char,
    swiftc: *const std::ffi::c_char,
    sdk: *const std::ffi::c_char,
    runtime: *const std::ffi::c_char,
    error: *mut *mut std::ffi::c_char,
) -> i32 {
    use crate::native_export::{Toolchain, export_native};
    // SAFETY: the caller guarantees the pointers.
    let (source, app) = unsafe { (text(source, len), path(app)) };
    // SAFETY: the caller guarantees each pointer is null or a NUL-terminated string.
    let toolchain = unsafe {
        Toolchain {
            clang: optional_string(clang),
            swiftc: optional_string(swiftc),
            sdk: optional_string(sdk).map(Into::into),
            native_lib: optional_string(runtime).map(Into::into),
            target_lib: None,
        }
    };
    // SAFETY: the caller guarantees `error` is writable.
    unsafe { report(export_native(&source, &app, &toolchain), error) }
}

/// Export `source` as an Xcode project for iPhone and iPad in the folder `dir`,
/// linking `device_runtime` and, when not null, `simulator_runtime`. It returns
/// what `goat_native_export` returns, with `*error` set the same way.
///
/// # Safety
/// `source` is valid for `len` bytes, `dir` and `device_runtime` are
/// NUL-terminated strings, `simulator_runtime` is null or one, and `error` is
/// valid for a pointer write.
#[cfg(target_os = "macos")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_xcode_export(
    source: *const u8,
    len: usize,
    dir: *const std::ffi::c_char,
    device_runtime: *const std::ffi::c_char,
    simulator_runtime: *const std::ffi::c_char,
    error: *mut *mut std::ffi::c_char,
) -> i32 {
    use crate::native_export::{Runtimes, export_xcode};
    // SAFETY: the caller guarantees the pointers.
    let (source, dir, runtimes) = unsafe {
        (
            text(source, len),
            path(dir),
            Runtimes {
                device: path(device_runtime),
                simulator: optional_string(simulator_runtime).map(Into::into),
            },
        )
    };
    // SAFETY: the caller guarantees `error` is writable.
    unsafe { report(export_xcode(&source, &dir, &runtimes), error) }
}

/// # Safety
/// `pointer` is a NUL-terminated string.
#[cfg(target_os = "macos")]
unsafe fn path(pointer: *const std::ffi::c_char) -> std::path::PathBuf {
    // SAFETY: the caller guarantees the pointer.
    let string = unsafe { std::ffi::CStr::from_ptr(pointer) };
    std::path::PathBuf::from(&*string.to_string_lossy())
}

/// The status and message an export returns to C.
///
/// # Safety
/// `error` is valid for a pointer write.
#[cfg(target_os = "macos")]
unsafe fn report(
    result: Result<(), crate::native_export::NativeExportError>,
    error: *mut *mut std::ffi::c_char,
) -> i32 {
    use crate::native_export::NativeExportError;
    let (code, message) = match result {
        Ok(()) => return 0,
        Err(NativeExportError::NotInteractive) => (1, "this program has no window".to_string()),
        Err(NativeExportError::Failed(message)) => (2, message),
    };
    let message = std::ffi::CString::new(message.replace('\0', " ")).unwrap_or_default();
    // SAFETY: the caller guarantees `error` is writable.
    unsafe { *error = message.into_raw() };
    code
}

/// Free a message an export returned.
///
/// # Safety
/// `message` came from `goat_native_export` or `goat_xcode_export` and is freed
/// once, or is null.
#[cfg(target_os = "macos")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_string_free(message: *mut std::ffi::c_char) {
    if !message.is_null() {
        // SAFETY: the caller guarantees the pointer came from `CString::into_raw`.
        drop(unsafe { std::ffi::CString::from_raw(message) });
    }
}

/// Start the editor engine: the document program on a thread of its own. Its
/// `control` callback gets `ready`, `doc` and `failed` messages as JSON, and its
/// `frame` callback is never called. Free it with `goat_editor_free`.
#[unsafe(no_mangle)]
pub extern "C" fn goat_editor_new(callbacks: GoatEngineCallbacks) -> *mut EditorEngine {
    Box::into_raw(Box::new(EditorEngine::new(callbacks)))
}

/// The widget's text was replaced wholesale.
///
/// # Safety
/// `editor` came from `goat_editor_new` and is not freed; `text` is valid for
/// `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_editor_loaded(
    editor: *const EditorEngine,
    ticket: u64,
    text_: *const u8,
    len: usize,
) {
    // SAFETY: the caller guarantees both pointers.
    if let Some(editor) = unsafe { editor.as_ref() } {
        editor.loaded(ticket, &unsafe { text(text_, len) });
    }
}

/// A change the widget made: it replaced the UTF-8 bytes `from..to` of revision
/// `base` with `text`. `group` is one of `type`, `paste`, `drop`, `ime`, `format`
/// or `complete`, and `time` is in milliseconds.
#[repr(C)]
pub struct GoatEditorChange {
    pub base: i64,
    pub from: i64,
    pub to: i64,
    pub time: i64,
    pub text: *const u8,
    pub text_len: usize,
    pub group: *const u8,
    pub group_len: usize,
}

/// # Safety
/// `editor` came from `goat_editor_new` and is not freed; `change` points to a
/// `GoatEditorChange` whose `text` and `group` are valid for their lengths.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_editor_changed(
    editor: *const EditorEngine,
    ticket: u64,
    change: *const GoatEditorChange,
) {
    // SAFETY: the caller guarantees the pointers.
    if let (Some(editor), Some(change)) = unsafe { (editor.as_ref(), change.as_ref()) } {
        let body = unsafe { text(change.text, change.text_len) };
        let group = unsafe { text(change.group, change.group_len) };
        editor.changed(
            ticket,
            change.base,
            (change.from, change.to),
            &body,
            &group,
            change.time,
        );
    }
}

/// # Safety
/// `editor` came from `goat_editor_new` and is not freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_editor_selected(
    editor: *const EditorEngine,
    ticket: u64,
    base: i64,
    anchor: i64,
    head: i64,
) {
    // SAFETY: the caller guarantees the pointer.
    if let Some(editor) = unsafe { editor.as_ref() } {
        editor.selected(ticket, base, anchor, head);
    }
}

/// # Safety
/// `editor` came from `goat_editor_new` and is not freed; `chord` is valid for
/// `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_editor_pressed(
    editor: *const EditorEngine,
    ticket: u64,
    base: i64,
    chord: *const u8,
    len: usize,
    time: i64,
) {
    // SAFETY: the caller guarantees both pointers.
    if let Some(editor) = unsafe { editor.as_ref() } {
        editor.pressed(ticket, base, &unsafe { text(chord, len) }, time);
    }
}

/// Stop the editor engine and free it. `closed` is called once before this
/// returns, and no callback runs after. Do not call this from a callback.
///
/// # Safety
/// `editor` came from `goat_editor_new` and has not been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_editor_free(editor: *mut EditorEngine) {
    if !editor.is_null() {
        // SAFETY: the caller guarantees the pointer is live and unique.
        drop(unsafe { Box::from_raw(editor) });
    }
}

/// Start the style engine: the theme program, which runs once, and the
/// highlighter, on a thread of their own. Its `control` callback gets `theme`
/// (or `theme_failed`), `ready`, `spans` and `failed` messages as JSON, and its
/// `frame` callback is never called. Free it with `goat_style_free`.
#[unsafe(no_mangle)]
pub extern "C" fn goat_style_new(callbacks: GoatEngineCallbacks) -> *mut StyleEngine {
    Box::into_raw(Box::new(StyleEngine::new(callbacks)))
}

/// The widget's text is now `text`; the `spans` message that answers carries
/// `ticket`. A text a newer one replaces before the highlighter reaches it is
/// not answered.
///
/// # Safety
/// `style` came from `goat_style_new` and is not freed; `text` is valid for
/// `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_style_edited(
    style: *const StyleEngine,
    ticket: u64,
    text_: *const u8,
    len: usize,
) {
    // SAFETY: the caller guarantees both pointers.
    if let Some(style) = unsafe { style.as_ref() } {
        style.edited(ticket, &unsafe { text(text_, len) });
    }
}

/// Ask what can be typed at the byte `cursor` of the widget's `text`; the
/// `completions` message that answers carries `ticket`. The text is copied
/// before this returns, and nothing is handed back for the caller to free.
///
/// # Safety
/// `style` came from `goat_style_new` and is not freed; `text` is valid for
/// `len` bytes, or null.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_style_complete(
    style: *const StyleEngine,
    ticket: u64,
    text_: *const u8,
    len: usize,
    cursor: usize,
) {
    // SAFETY: the caller guarantees both pointers.
    if let Some(style) = unsafe { style.as_ref() } {
        style.complete(ticket, &unsafe { text(text_, len) }, cursor);
    }
}

/// Stop the style engine and free it. `closed` is called once before this
/// returns, and no callback runs after. Do not call this from a callback.
///
/// # Safety
/// `style` came from `goat_style_new` and has not been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn goat_style_free(style: *mut StyleEngine) {
    if !style.is_null() {
        // SAFETY: the caller guarantees the pointer is live and unique.
        drop(unsafe { Box::from_raw(style) });
    }
}
