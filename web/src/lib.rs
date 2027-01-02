//! C-ABI over [`goat::compile`], built as a `wasm32-unknown-unknown` module so a
//! browser can compile goat source. JS owns the buffers; every address is an
//! offset into this module's linear memory.
//!
//! Calling sequence:
//! 1. `p = gw_alloc(n)`; write `n` UTF-8 source bytes at `p`.
//! 2. `r = gw_compile(host, target, p, n)`; then `gw_free(p, n)`.
//! 3. Read the result record at `r`, then `gw_free_result(r)`.
//!
//! Result record: byte 0 is the tag (`TAG_OK` = wasm module bytes follow,
//! `TAG_ERR` = rendered diagnostics as UTF-8 follow), bytes 1..5 are the payload
//! length as a little-endian `u32`, bytes 5.. are the payload. The record is
//! owned by the caller until `gw_free_result`, which reads the length from the
//! header, so no length needs to be remembered. No entry point returns 0.
//!
//! Nothing here panics on any input; problems with the input become `TAG_ERR`
//! records. Diagnostics are the checker's own, rendered by `GoatError::render`.
//!
//! `gw_compile`, `gw_check`, `gw_host_tags`, `gw_tokenize` and `gw_complete`
//! take `host` first: `HOST_TURTLE`,
//! `HOST_CANVAS`, `HOST_EDITOR`, `HOST_THEME` or `HOST_DOCUMENT`, the vocabulary to check
//! against. A code outside these is a `TAG_ERR` record.
//! - `gw_compile` takes `target` next: `TARGET_PLAIN` for a desktop module, or
//!   `TARGET_LIVE`, which emits an interactive program as a reloadable module
//!   that imports `goat.memory`, `goat.heap` and `goat.live` (ADR 0015,
//!   addendum), so a recompile can replace a running one. `TARGET_THREADS` emits a run-once
//!   program with threads, as a module that imports a shared `goat.memory` and `goat.refill`
//!   (ADR 0048); `TARGET_PAGE` emits the plain module for a page that is not cross-origin
//!   isolated, where a task that would wait says "tasks can't wait for messages here".
//! - `gw_check` runs the same compile as `gw_compile` with `TARGET_PLAIN` but
//!   reports structured diagnostics. `TAG_OK` has an empty payload; `TAG_ERR`
//!   has one entry per error: `start: u32`, `end: u32` (byte offsets into the
//!   source, little endian), `len: u32`, then `len` bytes of UTF-8 message.
//! - `gw_host_tags` takes no source and returns `TAG_OK` with the names the
//!   host declares as tags, space separated and sorted: the names `gw_tokenize`
//!   marks beyond the text's own, which a goat highlighter is told through the
//!   editor's `HostTags` event.
//! - `gw_tokenize` lexes with the parser crate's hand-written lexer. The payload is
//!   one 9-byte entry per token: `kind: u8` (a `TOKEN_*` constant), then
//!   `start: u32` and `end: u32`, byte offsets. Names and punctuation are left
//!   out. `TAG_ERR` carries a message and no tokens.
//! - `gw_reload_says` takes what a reload did, as UTF-8 lines: `refreshed`, or
//!   `reset` followed by the reason's kind and its names, one per line. It
//!   returns `TAG_OK` with the sentence the editor shows (`goat::Reloaded::says`).
//! - `gw_task_policy` takes no input and returns `TAG_OK` with the sizes and words a host
//!   that runs each task on a thread of its own shares with every other, one per line.
//! - `gw_clamp_step` takes a frame's elapsed milliseconds and returns the step to
//!   report in a `Tick`, as a plain `f64` (`goat::clamp_step`).
//! - `gw_complete` takes the source and a byte offset for the cursor, and
//!   returns `TAG_OK` with what the checker offers there (see
//!   `completion::complete`), empty where nothing completes. It answers on
//!   source that does not parse.

mod completion;

use goat::{HostInterface, HostKind, Profile, Target};
use goat_parser::lexer::{self, TokenKind};
use std::alloc::{Layout, alloc, dealloc};
use std::collections::HashSet;
use std::sync::OnceLock;

pub const TAG_OK: u8 = 0;
pub const TAG_ERR: u8 = 1;
const HEADER: usize = 5;

pub const HOST_TURTLE: u32 = 0;
pub const HOST_CANVAS: u32 = 1;
pub const HOST_EDITOR: u32 = 2;
pub const HOST_THEME: u32 = 3;
pub const HOST_DOCUMENT: u32 = 4;

pub const TARGET_PLAIN: u32 = 0;
pub const TARGET_LIVE: u32 = 1;
pub const TARGET_THREADS: u32 = 2;
pub const TARGET_PAGE: u32 = 3;
// The ESP32-C3's vocabulary and module, only in a build for flashing a board.
#[cfg(feature = "board")]
pub const HOST_BOARD: u32 = 16;
#[cfg(feature = "board")]
pub const TARGET_BOARD_C3: u32 = 16;

pub const TOKEN_COMMENT: u8 = 0;
pub const TOKEN_KEYWORD: u8 = 1;
pub const TOKEN_LITERAL: u8 = 2;
pub const TOKEN_NUMBER: u8 = 3;
pub const TOKEN_STRING: u8 = 4;
pub const TOKEN_TAG: u8 = 5;
pub const TOKEN_OPERATOR: u8 = 6;

// 16 MiB is generous for source text; prevents a JS caller from triggering
// gigabyte allocations or multi-second compile jobs before control returns.
const MAX_SRC_LEN: u32 = 16 * 1024 * 1024;
// 4-byte size prefix prepended by gw_alloc so gw_free can recover the layout
// without trusting the caller-supplied length.
const ALLOC_HEADER: usize = 4;

#[cfg(test)]
fn buffer_layout(len: usize) -> Layout {
    // A zero-size layout is undefined for the allocator, so round up to one byte.
    Layout::from_size_align(len.max(1), 1).expect("byte layouts fit while len <= isize::MAX")
}

/// Allocate `len` bytes for the caller to fill. Returns 0 if `len` exceeds
/// `MAX_SRC_LEN` or allocation fails. The returned pointer points past a
/// 4-byte size header so `gw_free` can recover the layout without trusting
/// the caller-supplied length.
#[unsafe(no_mangle)]
pub extern "C" fn gw_alloc(len: u32) -> u32 {
    if len > MAX_SRC_LEN {
        return 0;
    }
    let total = len as usize + ALLOC_HEADER;
    let layout =
        Layout::from_size_align(total, 1).expect("byte layouts fit while len <= MAX_SRC_LEN");
    // SAFETY: layout has non-zero size (total >= ALLOC_HEADER).
    let base = unsafe { alloc(layout) };
    if base.is_null() {
        return 0;
    }
    // Store the data length so gw_free can reconstruct the layout.
    // SAFETY: base is valid with at least ALLOC_HEADER bytes.
    unsafe { (base as *mut u32).write_unaligned(len) };
    (base as usize + ALLOC_HEADER) as u32
}

#[cfg(test)]
fn alloc_buf(len: usize) -> *mut u8 {
    // SAFETY: the layout has non-zero size.
    unsafe { alloc(buffer_layout(len)) }
}

/// Free a buffer from `gw_alloc`. The caller-supplied `_len` is ignored; the
/// true allocation size is recovered from the header written by `gw_alloc`,
/// preventing a mismatched-layout dealloc when the caller passes a wrong length.
///
/// # Safety
/// `ptr` must come from one `gw_alloc` call not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gw_free(ptr: u32, _len: u32) {
    let data_ptr = ptr as usize;
    if data_ptr < ALLOC_HEADER {
        return;
    }
    let base = (data_ptr - ALLOC_HEADER) as *mut u8;
    // SAFETY: ptr came from gw_alloc, so base[-ALLOC_HEADER] holds the stored len.
    let stored_len = unsafe { (base as *const u32).read_unaligned() };
    if stored_len > MAX_SRC_LEN {
        return; // corrupt header; leak rather than UB
    }
    let total = stored_len as usize + ALLOC_HEADER;
    let layout = Layout::from_size_align(total, 1)
        .expect("byte layouts fit while stored_len <= MAX_SRC_LEN");
    // SAFETY: base and layout match the gw_alloc allocation.
    unsafe { dealloc(base, layout) };
}

#[cfg(test)]
unsafe fn free_buf(ptr: *mut u8, len: usize) {
    if !ptr.is_null() {
        // SAFETY: `ptr` came from `alloc_buf(len)`.
        unsafe { dealloc(ptr, buffer_layout(len)) }
    }
}

fn host_kind(code: u32) -> Result<HostKind, String> {
    match code {
        HOST_TURTLE => Ok(HostKind::Turtle),
        HOST_CANVAS => Ok(HostKind::Canvas),
        HOST_EDITOR => Ok(HostKind::Editor),
        HOST_THEME => Ok(HostKind::Theme),
        HOST_DOCUMENT => Ok(HostKind::Document),
        #[cfg(feature = "board")]
        HOST_BOARD => Ok(HostKind::Board),
        _ => Err(format!("unknown host {code}")),
    }
}

fn target(code: u32) -> Result<Target, String> {
    match code {
        TARGET_PLAIN => Ok(Target::Wasm(Profile::Desktop)),
        TARGET_LIVE => Ok(Target::Live),
        TARGET_THREADS => Ok(Target::WasmThreads),
        TARGET_PAGE => Ok(Target::WasmPage),
        #[cfg(feature = "board")]
        TARGET_BOARD_C3 => Ok(Target::Embedded(goat::EmbeddedLimits::C3)),
        _ => Err(format!("unknown target {code}")),
    }
}

/// Compile the `src_len` bytes at `src_ptr` for `host` and `target_code`;
/// returns the result record's address.
///
/// # Safety
/// `src_ptr..src_ptr + src_len` must be readable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gw_compile(
    host: u32,
    target_code: u32,
    src_ptr: u32,
    src_len: u32,
) -> u32 {
    let record = match host_kind(host).and_then(|host| Ok((host, target(target_code)?))) {
        // SAFETY: forwarded from the caller's contract.
        Ok((host, target)) => unsafe {
            compile_record(
                host,
                target,
                src_ptr as usize as *const u8,
                src_len as usize,
            )
        },
        Err(problem) => make_record(TAG_ERR, problem.into_bytes()),
    };
    record as usize as u32
}

/// Check the `src_len` bytes at `src_ptr` against `host`; returns the result
/// record's address.
///
/// # Safety
/// `src_ptr..src_ptr + src_len` must be readable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gw_check(host: u32, src_ptr: u32, src_len: u32) -> u32 {
    let record = match host_kind(host) {
        // SAFETY: forwarded from the caller's contract.
        Ok(host) => unsafe { check_record(host, src_ptr as usize as *const u8, src_len as usize) },
        Err(problem) => make_record(TAG_ERR, encode_diagnostic(0, 0, &problem, &[])),
    };
    record as usize as u32
}

/// The names `host` declares as tags, space separated; returns the result
/// record's address.
#[unsafe(no_mangle)]
pub extern "C" fn gw_host_tags(host: u32) -> u32 {
    let record = match host_kind(host) {
        Ok(kind) => host_tags_record(host_of(kind)),
        Err(problem) => make_record(TAG_ERR, problem.into_bytes()),
    };
    record as usize as u32
}

/// Tokenize the `src_len` bytes at `src_ptr` for `host`; returns the result
/// record's address.
///
/// # Safety
/// `src_ptr..src_ptr + src_len` must be readable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gw_tokenize(host: u32, src_ptr: u32, src_len: u32) -> u32 {
    let record = match host_kind(host) {
        // SAFETY: forwarded from the caller's contract.
        Ok(host) => unsafe {
            tokenize_record(host, src_ptr as usize as *const u8, src_len as usize)
        },
        Err(problem) => make_record(TAG_ERR, problem.into_bytes()),
    };
    record as usize as u32
}

/// Complete at byte `cursor` of the `src_len` bytes at `src_ptr` for `host`;
/// returns the result record's address.
///
/// # Safety
/// `src_ptr..src_ptr + src_len` must be readable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gw_complete(host: u32, src_ptr: u32, src_len: u32, cursor: u32) -> u32 {
    let record = match host_kind(host) {
        // SAFETY: forwarded from the caller's contract.
        Ok(host) => unsafe {
            complete_record(
                host,
                src_ptr as usize as *const u8,
                src_len as usize,
                cursor as usize,
            )
        },
        Err(problem) => make_record(TAG_ERR, problem.into_bytes()),
    };
    record as usize as u32
}

/// The sentence for a reload; `src_ptr..src_ptr + src_len` holds its lines (see
/// the module docs). Returns the result record's address.
///
/// # Safety
/// `src_ptr..src_ptr + src_len` must be readable memory.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gw_reload_says(src_ptr: u32, src_len: u32) -> u32 {
    // SAFETY: forwarded from the caller's contract.
    unsafe { reload_says_at(src_ptr as usize as *const u8, src_len as usize) as usize as u32 }
}

/// What a host that runs each task on a thread of its own agrees on, as `TAG_OK` with one value
/// per line: what a root that waits for nobody says, the bytes of an instance's free-list table, what a task's host
/// call that it cannot use says up to the call's name, what a heap that cannot grow says, and the names of the
/// stops a task's failure is contained for, separated by commas.
#[unsafe(no_mangle)]
pub extern "C" fn gw_task_policy() -> u32 {
    task_policy_record() as usize as u32
}

fn task_policy_record() -> *mut u8 {
    use goat::task_limits as tasks;
    let lines = [
        tasks::WAITING_FOR_A_MESSAGE.to_string(),
        goat::TABLE_BYTES.to_string(),
        tasks::CANNOT_USE.to_string(),
        goat::HEAP_BUDGET_EXHAUSTED.to_string(),
        tasks::Stop::ALL
            .into_iter()
            .filter(|stop| stop.contained())
            .map(tasks::Stop::name)
            .collect::<Vec<_>>()
            .join(","),
    ];
    make_record(TAG_OK, lines.join("\n").into_bytes())
}

/// The step a frame event reports for `elapsed_ms` since the last one.
#[unsafe(no_mangle)]
pub extern "C" fn gw_clamp_step(elapsed_ms: f64) -> f64 {
    goat::clamp_step(elapsed_ms)
}

/// Free a record any entry point but `gw_alloc` and `gw_clamp_step` returned.
///
/// # Safety
/// `ptr` must come from one of those calls and not be freed already.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn gw_free_result(ptr: u32) {
    // SAFETY: forwarded from the caller's contract.
    unsafe { free_record(ptr as usize as *mut u8) }
}

fn compile(
    host: HostKind,
    target: Target,
    source: &str,
) -> Result<Vec<u8>, Vec<goat_checker::GoatError>> {
    goat::compile(source, target, &compiling(host)).map(|compiled| compiled.code)
}

/// `host` as a module is compiled for it: a board's also names what its firmware provides.
fn compiling(host: HostKind) -> HostInterface {
    #[cfg(feature = "board")]
    if host == HostKind::Board {
        use goat::hosts::board;
        return HostInterface::of(host).providing(board::functions(board::Chip::C3));
    }
    HostInterface::of(host)
}

/// Address-width-neutral core of `gw_compile`, so host tests can call it with
/// native pointers.
///
/// # Safety
/// `ptr..ptr + len` must be readable memory (or `len` must be 0).
unsafe fn compile_record(host: HostKind, target: Target, ptr: *const u8, len: usize) -> *mut u8 {
    // SAFETY: forwarded from the caller's contract.
    let (tag, payload) = match unsafe { source_at(ptr, len) } {
        Ok(source) => match compile(host, target, source) {
            Ok(module) => (TAG_OK, module),
            Err(errors) => {
                let interface = HostInterface::of(host);
                (
                    TAG_ERR,
                    render_all(&errors, source, interface.prelude()).into_bytes(),
                )
            }
        },
        Err(problem) => (TAG_ERR, problem.into_bytes()),
    };
    make_record(tag, payload)
}

/// # Safety
/// `ptr..ptr + len` must be readable memory (or `len` must be 0).
unsafe fn reload_says_at(ptr: *const u8, len: usize) -> *mut u8 {
    // SAFETY: forwarded from the caller's contract.
    let (tag, payload) = match unsafe { source_at(ptr, len) } {
        Ok(lines) => (TAG_OK, reload_says(lines).into_bytes()),
        Err(problem) => (TAG_ERR, problem.into_bytes()),
    };
    make_record(tag, payload)
}

fn reload_says(lines: &str) -> String {
    let mut lines = lines.lines();
    match lines.next() {
        Some("refreshed") => goat::Reloaded::Refreshed,
        _ => goat::Reloaded::Reset(goat::ResetReason::of(lines.map(String::from).collect())),
    }
    .says()
}

/// Like `compile_record`, with structured diagnostics instead of the rendered ones.
///
/// # Safety
/// `ptr..ptr + len` must be readable memory (or `len` must be 0).
unsafe fn check_record(host: HostKind, ptr: *const u8, len: usize) -> *mut u8 {
    // SAFETY: forwarded from the caller's contract.
    let (tag, payload) = match unsafe { source_at(ptr, len) } {
        Ok(source) => match compile(host, Target::Wasm(Profile::Desktop), source) {
            Ok(_) => (TAG_OK, Vec::new()),
            Err(errors) => (TAG_ERR, encode_diagnostics(&errors)),
        },
        Err(problem) => (TAG_ERR, encode_diagnostic(0, 0, &problem, &[])),
    };
    make_record(tag, payload)
}

/// # Safety
/// `ptr..ptr + len` must be readable memory (or `len` must be 0).
unsafe fn tokenize_record(host: HostKind, ptr: *const u8, len: usize) -> *mut u8 {
    // SAFETY: forwarded from the caller's contract.
    let (tag, payload) = match unsafe { source_at(ptr, len) } {
        Ok(source) => (TAG_OK, encode_tokens(source, host_of(host))),
        Err(problem) => (TAG_ERR, problem.into_bytes()),
    };
    make_record(tag, payload)
}

/// # Safety
/// `ptr..ptr + len` must be readable memory (or `len` must be 0).
unsafe fn complete_record(host: HostKind, ptr: *const u8, len: usize, cursor: usize) -> *mut u8 {
    // SAFETY: forwarded from the caller's contract.
    let (tag, payload) = match unsafe { source_at(ptr, len) } {
        Ok(source) => (
            TAG_OK,
            completion::complete(&host_of(host).interface, source, cursor),
        ),
        Err(problem) => (TAG_ERR, problem.into_bytes()),
    };
    make_record(tag, payload)
}

/// The source text at `ptr`, or what is wrong with it.
///
/// # Safety
/// `ptr..ptr + len` must be readable memory (or `len` must be 0).
unsafe fn source_at<'a>(ptr: *const u8, len: usize) -> Result<&'a str, String> {
    if len > MAX_SRC_LEN as usize {
        return Err("source exceeds size limit".into());
    }
    let bytes: &[u8] = if len == 0 {
        &[]
    } else if ptr.is_null() {
        return Err("null source pointer".into());
    } else {
        // SAFETY: non-null, non-empty range, readable per the contract.
        unsafe { std::slice::from_raw_parts(ptr, len) }
    };
    std::str::from_utf8(bytes)
        .map_err(|e| format!("source is not valid UTF-8 (at byte {})", e.valid_up_to()))
}

fn encode_diagnostics(errors: &[goat_checker::GoatError]) -> Vec<u8> {
    errors
        .iter()
        .flat_map(|e| {
            // A span in the prelude indexes text the user never wrote.
            if e.span.in_prelude() {
                encode_diagnostic(0, 0, &format!("in the prelude, {}", e.message), &[])
            } else {
                let labels: Vec<_> = e.labels.iter().filter(|l| !l.span.in_prelude()).collect();
                encode_diagnostic(e.span.start, e.span.end, &e.message, &labels)
            }
        })
        .collect()
}

fn word(n: usize) -> [u8; 4] {
    u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes()
}

fn encode_located(entry: &mut Vec<u8>, start: usize, end: usize, message: &str) {
    entry.extend_from_slice(&word(start));
    entry.extend_from_slice(&word(end));
    entry.extend_from_slice(&word(message.len()));
    entry.extend_from_slice(message.as_bytes());
}

/// One diagnostic: its span and message, then a count of secondary labels and
/// each label's span and message in the same layout.
fn encode_diagnostic(
    start: usize,
    end: usize,
    message: &str,
    labels: &[&goat_checker::Label],
) -> Vec<u8> {
    let mut entry = Vec::with_capacity(16 + message.len());
    encode_located(&mut entry, start, end, message);
    entry.extend_from_slice(&word(labels.len()));
    for label in labels {
        encode_located(&mut entry, label.span.start, label.span.end, &label.message);
    }
    entry
}

/// A host's interface and the names it declares as tags: the prelude's `tag`
/// declarations and the vocabulary the checker accepts from the host (ADR 0015).
struct Host {
    interface: HostInterface,
    tags: HashSet<String>,
}

impl Host {
    fn new(interface: HostInterface) -> Self {
        let prelude = interface.prelude();
        let mut tags: HashSet<String> = lexer::declared_tags(prelude, &lexer::tokenize(prelude))
            .into_iter()
            .map(String::from)
            .collect();
        let vocab = interface.vocab();
        tags.extend(
            vocab
                .tag_names()
                .chain(vocab.key_tag_names())
                .map(String::from),
        );
        Host { interface, tags }
    }
}

fn host_of(kind: HostKind) -> &'static Host {
    static TURTLE: OnceLock<Host> = OnceLock::new();
    static CANVAS: OnceLock<Host> = OnceLock::new();
    static EDITOR: OnceLock<Host> = OnceLock::new();
    static THEME: OnceLock<Host> = OnceLock::new();
    static DOCUMENT: OnceLock<Host> = OnceLock::new();
    static BOARD: OnceLock<Host> = OnceLock::new();
    let cell = match kind {
        HostKind::Turtle => &TURTLE,
        HostKind::Canvas => &CANVAS,
        HostKind::Editor => &EDITOR,
        HostKind::Theme => &THEME,
        HostKind::Document => &DOCUMENT,
        HostKind::Board => &BOARD,
    };
    cell.get_or_init(|| Host::new(HostInterface::of(kind)))
}

fn host_tags_record(host: &Host) -> *mut u8 {
    let mut names: Vec<&str> = host.tags.iter().map(String::as_str).collect();
    names.sort_unstable();
    make_record(TAG_OK, names.join(" ").into_bytes())
}

fn encode_tokens(source: &str, host: &Host) -> Vec<u8> {
    lexer::highlight(source, &host.tags)
        .into_iter()
        .filter_map(|t| {
            let kind = match t.kind {
                TokenKind::Comment => TOKEN_COMMENT,
                TokenKind::Keyword => TOKEN_KEYWORD,
                TokenKind::Literal => TOKEN_LITERAL,
                TokenKind::Number => TOKEN_NUMBER,
                TokenKind::String => TOKEN_STRING,
                TokenKind::Tag => TOKEN_TAG,
                TokenKind::Operator => TOKEN_OPERATOR,
                TokenKind::Name | TokenKind::Punct | TokenKind::Whitespace | TokenKind::Unknown => {
                    return None;
                }
            };
            let mut entry = vec![kind];
            entry.extend_from_slice(&word(t.start));
            entry.extend_from_slice(&word(t.end));
            Some(entry)
        })
        .flatten()
        .collect()
}

fn render_all(errors: &[goat_checker::GoatError], source: &str, prelude: &str) -> String {
    let rendered: Vec<String> = errors.iter().map(|e| e.render(source, prelude)).collect();
    rendered.join("\n\n")
}

fn make_record(tag: u8, payload: Vec<u8>) -> *mut u8 {
    let (tag, payload) = match u32::try_from(payload.len()) {
        Ok(_) => (tag, payload),
        Err(_) => (TAG_ERR, b"output exceeds 4 GiB".to_vec()),
    };
    let mut record = Vec::with_capacity(HEADER + payload.len());
    record.push(tag);
    record.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    record.extend_from_slice(&payload);
    Box::into_raw(record.into_boxed_slice()) as *mut u8
}

/// # Safety
/// `ptr` must come from `make_record` and not be freed already.
unsafe fn free_record(ptr: *mut u8) {
    if ptr.is_null() {
        return;
    }
    // SAFETY: a record starts with its header, and its total size is header + payload.
    unsafe {
        let len = u32::from_le_bytes(*(ptr.add(1) as *const [u8; 4])) as usize;
        // Guard: HEADER + len must not overflow usize. On wasm32, usize == u32,
        // so a maximum-valued payload length would wrap and produce a tiny slice.
        if len > usize::MAX - HEADER {
            return; // corrupt header; leak rather than UB
        }
        drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(
            ptr,
            HEADER + len,
        )));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PLAIN: Target = Target::Wasm(Profile::Desktop);

    #[cfg(feature = "board")]
    fn for_c3(source: &str) -> Result<Vec<u8>, Vec<goat_checker::GoatError>> {
        let target = target(TARGET_BOARD_C3).unwrap();
        compile(host_kind(HOST_BOARD).unwrap(), target, source)
    }

    #[cfg(feature = "board")]
    #[test]
    fn a_board_program_compiles_for_the_c3() {
        let strip = include_str!("../../examples/board/rainbow.goat");
        assert!(for_c3(strip).unwrap().starts_with(b"\0asm"));
    }

    #[cfg(feature = "board")]
    #[test]
    fn a_board_program_may_not_name_what_the_board_lacks() {
        let errors = for_c3("forward(10)").unwrap_err();
        let messages: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
        assert!(
            messages.join(" ").contains("this board has no `forward`"),
            "{messages:?}"
        );
    }

    unsafe fn compile_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { compile_record(HostKind::Turtle, PLAIN, ptr, len) }
    }

    unsafe fn compile_live_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { compile_record(HostKind::Turtle, Target::Live, ptr, len) }
    }

    unsafe fn check_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { check_record(HostKind::Turtle, ptr, len) }
    }

    unsafe fn tokenize_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { tokenize_record(HostKind::Turtle, ptr, len) }
    }

    unsafe fn compile_canvas_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { compile_record(HostKind::Canvas, PLAIN, ptr, len) }
    }

    unsafe fn compile_live_canvas_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { compile_record(HostKind::Canvas, Target::Live, ptr, len) }
    }

    unsafe fn check_canvas_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { check_record(HostKind::Canvas, ptr, len) }
    }

    unsafe fn tokenize_canvas_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { tokenize_record(HostKind::Canvas, ptr, len) }
    }

    unsafe fn compile_editor_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { compile_record(HostKind::Editor, PLAIN, ptr, len) }
    }

    unsafe fn compile_theme_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { compile_record(HostKind::Theme, PLAIN, ptr, len) }
    }

    unsafe fn compile_document_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { compile_record(HostKind::Document, PLAIN, ptr, len) }
    }

    unsafe fn check_theme_at(ptr: *const u8, len: usize) -> *mut u8 {
        // SAFETY: forwarded from the caller's contract.
        unsafe { check_record(HostKind::Theme, ptr, len) }
    }

    fn turtle_errors(source: &str) -> Vec<goat_checker::GoatError> {
        compile(HostKind::Turtle, PLAIN, source).unwrap_err()
    }

    #[test]
    fn a_reload_says_the_contracts_sentence() {
        let says = |lines: &str| {
            let (tag, payload) = record_of(reload_says_at, lines.as_bytes());
            assert_eq!(tag, TAG_OK);
            String::from_utf8(payload).unwrap()
        };
        assert_eq!(
            says("refreshed"),
            "Updated: the ball kept going with your new `update`."
        );
        assert_eq!(
            says("reset\nmethod_lost\ngrow"),
            "Your sketch started over because the ball got a new method, `grow`."
        );
        assert_eq!(
            says("reset"),
            "Your sketch started over because your change reshaped what it remembers."
        );
    }

    #[test]
    fn the_task_policy_is_the_runtimes_limits_and_words() {
        let (tag, payload) = record_of(|_, _| task_policy_record(), b"");
        assert_eq!(tag, TAG_OK);
        let text = String::from_utf8(payload).unwrap();
        let lines: Vec<&str> = text.split('\n').collect();
        assert_eq!(lines.len(), 5);
        assert_eq!(lines[0], "waiting for a message nobody can send");
        assert_eq!(lines[1], goat::TABLE_BYTES.to_string());
        assert_eq!(lines[3], "the program ran out of memory");
        assert_eq!(lines[4], "program,host");
        assert_eq!(
            format!("{}turtle.forward", lines[2]),
            goat::task_limits::cannot_use("turtle", "forward")
        );
    }

    #[test]
    fn the_frame_policy_is_goats() {
        assert_eq!(gw_clamp_step(16.0), 16.0);
        assert_eq!(gw_clamp_step(5_000.0), 250.0);
    }

    fn run(source: &[u8]) -> (u8, Vec<u8>) {
        // SAFETY: `source` is a live slice; the record is read before it is freed.
        unsafe {
            let rec = compile_at(source.as_ptr(), source.len());
            let len = u32::from_le_bytes(*(rec.add(1) as *const [u8; 4])) as usize;
            let payload = std::slice::from_raw_parts(rec.add(HEADER), len).to_vec();
            let tag = *rec;
            free_record(rec);
            (tag, payload)
        }
    }

    fn record_of(entry: unsafe fn(*const u8, usize) -> *mut u8, source: &[u8]) -> (u8, Vec<u8>) {
        // SAFETY: `source` is a live slice; the record is read before it is freed.
        unsafe {
            let rec = entry(source.as_ptr(), source.len());
            let len = u32::from_le_bytes(*(rec.add(1) as *const [u8; 4])) as usize;
            let payload = std::slice::from_raw_parts(rec.add(HEADER), len).to_vec();
            let tag = *rec;
            free_record(rec);
            (tag, payload)
        }
    }

    /// `(start, end, message)` for each diagnostic entry in `payload`.
    fn diagnostics(payload: &[u8]) -> Vec<(u32, u32, String)> {
        let word = |at: usize| u32::from_le_bytes(payload[at..at + 4].try_into().unwrap());
        let mut found = Vec::new();
        let mut at = 0;
        while at < payload.len() {
            let len = word(at + 8) as usize;
            let message = &payload[at + 12..at + 12 + len];
            found.push((
                word(at),
                word(at + 4),
                String::from_utf8(message.to_vec()).unwrap(),
            ));
            at += 12 + len;
            let labels = word(at);
            at += 4;
            for _ in 0..labels {
                at += 12 + word(at + 8) as usize;
            }
        }
        found
    }

    /// `(kind, text)` for each token entry in `payload`.
    fn tokens<'a>(source: &'a str, payload: &[u8]) -> Vec<(u8, &'a str)> {
        payload
            .chunks(9)
            .map(|entry| {
                let word = |at: usize| u32::from_le_bytes(entry[at..at + 4].try_into().unwrap());
                (entry[0], &source[word(1) as usize..word(5) as usize])
            })
            .collect()
    }

    #[test]
    fn check_of_good_source_is_ok_and_empty() {
        let (tag, payload) = record_of(check_at, b"1 + 2");
        assert_eq!((tag, payload.len()), (TAG_OK, 0));
    }

    #[test]
    fn check_reports_the_checkers_span_and_message() {
        let source = "x = 1\n1 + true";
        let (tag, payload) = record_of(check_at, source.as_bytes());
        assert_eq!(tag, TAG_ERR);
        let errors = turtle_errors(source);
        let found = diagnostics(&payload);
        assert_eq!(found.len(), errors.len());
        for ((start, end, message), error) in found.iter().zip(&errors) {
            assert_eq!(
                (*start as usize, *end as usize),
                (error.span.start, error.span.end)
            );
            assert_eq!(message, &error.message);
        }
        assert!(found[0].0 as usize >= "x = 1\n".len(), "{found:?}");
    }

    #[test]
    fn check_reports_a_syntax_error_with_a_span() {
        let (tag, payload) = record_of(check_at, b"if then");
        assert_eq!(tag, TAG_ERR);
        assert!(!diagnostics(&payload).is_empty());
    }

    #[test]
    fn check_reports_every_syntax_error_at_the_span_compile_names() {
        let source = "f(a b); g(c d); 1";
        let (tag, payload) = record_of(check_at, source.as_bytes());
        assert_eq!(tag, TAG_ERR);
        let found: Vec<_> = diagnostics(&payload)
            .iter()
            .map(|(start, end, _)| &source[*start as usize..*end as usize])
            .collect();
        assert_eq!(found, ["b", "d"]);
        let errors = turtle_errors(source);
        let compiled: Vec<_> = errors
            .iter()
            .map(|e| &source[e.span.start..e.span.end])
            .collect();
        assert_eq!(compiled, found);
    }

    #[test]
    fn compile_live_changes_only_an_interactive_module() {
        let live_matches_plain = |source: &str| {
            let (tag, live) = record_of(compile_live_at, source.as_bytes());
            assert_eq!(tag, TAG_OK);
            live == run(source.as_bytes()).1
        };
        assert!(live_matches_plain("forward(10)"));
        assert!(!live_matches_plain(include_str!(
            "../../examples/arrow_draw.goat"
        )));
        assert_eq!(record_of(compile_live_at, b"1 + true").0, TAG_ERR);
    }

    #[test]
    fn the_threaded_and_page_targets_differ_from_the_plain_module() {
        let source = "talk = channel();\nspawn(program() do talk.send(1) done);\ntalk.receive()";
        let compiled = |target: Target| compile(HostKind::Turtle, target, source).unwrap();
        let plain = compiled(PLAIN);
        let threaded = compiled(Target::WasmThreads);
        assert_ne!(plain, threaded);
        assert!(
            threaded.windows(6).any(|w| w == b"refill"),
            "a threaded module imports goat.refill"
        );
        let page = compiled(Target::WasmPage);
        let says = |wasm: &[u8], message: &str| {
            wasm.windows(message.len()).any(|w| w == message.as_bytes())
        };
        assert!(says(&page, "tasks can't wait for messages here"));
        assert!(!says(&plain, "tasks can't wait for messages here"));
    }

    #[test]
    fn check_agrees_with_compile_on_whether_source_is_good() {
        for source in [
            "",
            "1",
            "1 + true",
            "x",
            "if",
            "forward(10)",
            "forward(true)",
        ] {
            let (compiled, _) = run(source.as_bytes());
            let (checked, _) = record_of(check_at, source.as_bytes());
            assert_eq!(compiled, checked, "{source:?}");
        }
    }

    #[test]
    fn check_of_invalid_utf8_is_one_diagnostic() {
        let (tag, payload) = record_of(check_at, &[0xff]);
        assert_eq!(tag, TAG_ERR);
        let found = diagnostics(&payload);
        assert_eq!(found.len(), 1);
        assert!(found[0].2.contains("UTF-8"));
    }

    #[test]
    fn tokenize_reports_kinds_and_byte_offsets() {
        let source = "# hi\ntag Dot\nx = \"é\" + 1.5\nif true then Dot else Dot done";
        let (tag, payload) = record_of(tokenize_at, source.as_bytes());
        assert_eq!(tag, TAG_OK);
        assert_eq!(
            tokens(source, &payload),
            [
                (TOKEN_COMMENT, "# hi"),
                (TOKEN_KEYWORD, "tag"),
                (TOKEN_TAG, "Dot"),
                (TOKEN_STRING, "\"é\""),
                (TOKEN_OPERATOR, "+"),
                (TOKEN_NUMBER, "1.5"),
                (TOKEN_KEYWORD, "if"),
                (TOKEN_LITERAL, "true"),
                (TOKEN_KEYWORD, "then"),
                (TOKEN_TAG, "Dot"),
                (TOKEN_KEYWORD, "else"),
                (TOKEN_TAG, "Dot"),
                (TOKEN_KEYWORD, "done"),
            ]
        );
    }

    #[test]
    fn tokenize_knows_the_hosts_tags() {
        let source = "match e do KeyDown(Up) then Link(1, Empty) else 0 done";
        let (_, payload) = record_of(tokenize_at, source.as_bytes());
        let tags: Vec<_> = tokens(source, &payload)
            .into_iter()
            .filter(|(kind, _)| *kind == TOKEN_TAG)
            .map(|(_, text)| text)
            .collect();
        assert_eq!(tags, ["KeyDown", "Up", "Link", "Empty"]);
    }

    #[test]
    fn canvas_tokenize_knows_the_canvas_tags_the_turtle_does_not() {
        let source = "match e do Frame(1) then Dot else Segment done";
        let tags_of = |entry| {
            let (tag, payload) = record_of(entry, source.as_bytes());
            assert_eq!(tag, TAG_OK);
            tokens(source, &payload)
                .into_iter()
                .filter(|(kind, _)| *kind == TOKEN_TAG)
                .map(|(_, text)| text)
                .collect::<Vec<_>>()
        };
        assert_eq!(tags_of(tokenize_canvas_at), ["Frame", "Dot", "Segment"]);
        assert!(!tags_of(tokenize_at).contains(&"Segment"));
    }

    #[test]
    fn tokenize_survives_a_syntax_error() {
        let source = "if x then )) \"oops";
        let (tag, payload) = record_of(tokenize_at, source.as_bytes());
        assert_eq!(tag, TAG_OK);
        assert!(tokens(source, &payload).contains(&(TOKEN_KEYWORD, "then")));
    }

    #[test]
    fn tokenize_of_invalid_utf8_is_an_error_record() {
        let (tag, payload) = record_of(tokenize_at, &[0xff]);
        assert_eq!(tag, TAG_ERR);
        assert!(String::from_utf8(payload).unwrap().contains("UTF-8"));
    }

    const BOUNCE: &[u8] = include_bytes!("../../examples/canvas/bounce.goat");

    #[test]
    fn canvas_entries_compile_canvas_programs_the_turtle_entries_reject() {
        for entry in [compile_canvas_at, compile_live_canvas_at] {
            let (tag, module) = record_of(entry, BOUNCE);
            assert_eq!(tag, TAG_OK);
            assert!(module.starts_with(b"\0asm"));
        }
        assert_eq!(record_of(check_canvas_at, BOUNCE).0, TAG_OK);
        assert_eq!(run(BOUNCE).0, TAG_ERR);
        assert_eq!(record_of(check_at, BOUNCE).0, TAG_ERR);
    }

    #[test]
    fn canvas_entries_reject_turtle_calls_with_a_span() {
        let (tag, payload) = record_of(check_canvas_at, b"forward(10)");
        assert_eq!(tag, TAG_ERR);
        assert!(!diagnostics(&payload).is_empty());
    }

    const HIGHLIGHTER: &[u8] = include_bytes!("../../editor/highlight.goat");

    fn names_of(host: HostKind) -> Vec<String> {
        let record = host_tags_record(host_of(host));
        // SAFETY: `record` was just made and is freed once, after it is read.
        let (tag, payload) = unsafe {
            let len = u32::from_le_bytes(*(record.add(1) as *const [u8; 4])) as usize;
            let payload = std::slice::from_raw_parts(record.add(HEADER), len).to_vec();
            let tag = *record;
            free_record(record);
            (tag, payload)
        };
        assert_eq!(tag, TAG_OK);
        String::from_utf8(payload)
            .unwrap()
            .split_whitespace()
            .map(String::from)
            .collect()
    }

    #[test]
    fn the_editor_entry_compiles_the_highlighter_and_the_turtle_entry_does_not() {
        let (tag, module) = record_of(compile_editor_at, HIGHLIGHTER);
        assert_eq!(tag, TAG_OK);
        assert!(module.starts_with(b"\0asm"));
        assert_eq!(run(HIGHLIGHTER).0, TAG_ERR);
        assert_eq!(record_of(compile_editor_at, BOUNCE).0, TAG_ERR);
    }

    #[test]
    fn the_editor_entry_guards_its_input_like_the_others() {
        let (tag, payload) = record_of(compile_editor_at, &[0xff]);
        assert_eq!(tag, TAG_ERR);
        assert!(String::from_utf8(payload).unwrap().contains("UTF-8"));
        // SAFETY: a zero length reads nothing.
        let record = unsafe { compile_record(HostKind::Editor, PLAIN, std::ptr::null(), 0) };
        // SAFETY: `record` was just made.
        assert_eq!(unsafe { *record }, TAG_OK);
        // SAFETY: `record` came from `compile_record` and is freed once.
        unsafe { free_record(record) };
        assert_eq!(host_kind(5), Err("unknown host 5".to_string()));
        assert_eq!(target(4), Err("unknown target 4".to_string()));
    }

    #[test]
    fn the_theme_entries_take_the_theme_and_the_other_hosts_do_not() {
        const THEME: &[u8] = include_bytes!("../../editor/theme.goat");
        let (tag, module) = record_of(compile_theme_at, THEME);
        assert_eq!(tag, TAG_OK);
        assert!(module.starts_with(b"\0asm"));
        assert_eq!(record_of(check_theme_at, THEME), (TAG_OK, Vec::new()));
        assert_eq!(record_of(check_at, THEME).0, TAG_ERR);
        assert_eq!(record_of(compile_editor_at, THEME).0, TAG_ERR);
        assert_eq!(record_of(compile_theme_at, HIGHLIGHTER).0, TAG_ERR);
        let (tag, payload) = record_of(check_theme_at, b"1 + true");
        assert_eq!(tag, TAG_ERR);
        assert!(!diagnostics(&payload).is_empty());
    }

    #[test]
    fn the_document_entry_takes_the_document_program_and_the_other_hosts_do_not() {
        const DOCUMENT: &[u8] = include_bytes!("../../editor/document.goat");
        let (tag, module) = record_of(compile_document_at, DOCUMENT);
        assert_eq!(tag, TAG_OK);
        assert!(module.starts_with(b"\0asm"));
        assert_eq!(record_of(compile_editor_at, DOCUMENT).0, TAG_ERR);
        assert_eq!(record_of(compile_document_at, HIGHLIGHTER).0, TAG_ERR);
        assert_eq!(host_kind(HOST_DOCUMENT), Ok(HostKind::Document));
    }

    #[test]
    fn host_tags_list_each_hosts_names_sorted_and_the_hosts_differ() {
        let turtle = names_of(HostKind::Turtle);
        let canvas = names_of(HostKind::Canvas);
        assert!(turtle.iter().any(|n| n == "KeyDown") && turtle.iter().any(|n| n == "Empty"));
        assert!(canvas.iter().any(|n| n == "Frame") && canvas.iter().any(|n| n == "Segment"));
        assert!(!turtle.iter().any(|n| n == "Segment"));
        assert!(turtle.windows(2).all(|pair| pair[0] < pair[1]));
        let hosts: HashSet<_> = turtle.iter().cloned().collect();
        assert_eq!(hosts, host_of(HostKind::Turtle).tags);
    }

    #[test]
    fn checking_and_compiling_certify_once_and_completion_does_not() {
        use goat_checker::export::certifications;
        let turtle = &host_of(HostKind::Turtle).interface;
        type Entry = unsafe fn(*const u8, usize) -> *mut u8;
        for entry in [check_at as Entry, compile_at, compile_live_at] {
            let before = certifications();
            assert_eq!(record_of(entry, b"forward(10)").0, TAG_OK);
            assert_eq!(certifications() - before, 1);
        }
        let before = certifications();
        assert!(!completion::complete(turtle, "x = 1\nx", 7).is_empty());
        assert_eq!(certifications(), before, "completion");
    }

    #[test]
    fn good_source_yields_a_wasm_module() {
        let (tag, payload) = run(b"1 + 2 * 3");
        assert_eq!(tag, TAG_OK);
        assert!(payload.starts_with(b"\0asm"));
    }

    #[test]
    fn type_error_is_rendered_with_a_caret() {
        let (tag, payload) = run(b"1 + true");
        assert_eq!(tag, TAG_ERR);
        let text = String::from_utf8(payload).unwrap();
        assert!(text.contains('^'), "{text}");
    }

    #[test]
    fn unbound_name_is_rendered() {
        let (tag, payload) = run(b"x");
        assert_eq!(tag, TAG_ERR);
        let text = String::from_utf8(payload).unwrap();
        assert!(!text.is_empty() && text.contains('^'), "{text}");
    }

    #[test]
    fn empty_source_does_not_panic() {
        let (tag, _) = run(b"");
        assert!(tag == TAG_OK || tag == TAG_ERR);
    }

    #[test]
    fn invalid_utf8_is_an_error_record() {
        let (tag, payload) = run(&[0xff, 0xfe, b'1']);
        assert_eq!(tag, TAG_ERR);
        assert!(String::from_utf8(payload).unwrap().contains("UTF-8"));
    }

    #[test]
    fn alloc_free_round_trip() {
        for len in [0usize, 1, 17, 4096] {
            let p = alloc_buf(len);
            assert!(!p.is_null());
            // SAFETY: `p` came from `alloc_buf(len)`.
            unsafe { free_buf(p, len) };
        }
        // SAFETY: null is accepted.
        unsafe {
            free_buf(std::ptr::null_mut(), 0);
            free_record(std::ptr::null_mut());
        }
    }
}
