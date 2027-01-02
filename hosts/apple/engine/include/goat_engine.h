/*
 * goat_engine.h: the seam between the Apple apps and the goat engine
 * (ADR 0043). One engine runs one program at a time, on a worker thread of its
 * own, so no function here waits for the program.
 *
 * Messages come back through three callbacks. All of them run on one thread
 * belonging to the engine, one at a time. Messages arrive in the order they
 * were sent, except that a frame that has not been
 * delivered yet is dropped when a newer one arrives.
 *
 * Control messages are the JSON that GoatKit's EngineMessage decodes:
 *
 *   {"type":"ready"}
 *   {"type":"diagnostics","diagnostics":[{"line":1,"column":1,"length":3,"message":"..."}]}
 *   {"type":"output","lines":["..."]}
 *   {"type":"state","state":"running"|"finished"|"failed","message":"..."}
 *
 * and one more, sent when a program is run while an interactive program is
 * live and the new one replaces it in place (ADR 0035):
 *
 *   {"type":"reloaded","outcome":"kept"}
 *   {"type":"reloaded","outcome":"reset","reason":{"kind":"field_added","args":["z"]}}
 *
 * A frame is the bytes of one scene.frame (mir/src/frame.rs), the whole
 * picture, drawn over a 400 by 300 canvas. A run-once turtle program is
 * delivered as frames too: its drawing, a few segments at a time.
 *
 * Pointer positions are in the canvas's own 400 by 300 coordinates.
 */
#ifndef GOAT_ENGINE_H
#define GOAT_ENGINE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct goat_engine goat_engine;

enum {
    GOAT_POINTER_MOVE = 0,
    GOAT_POINTER_DOWN = 1,
    GOAT_POINTER_UP = 2,
};

typedef struct {
    /* Handed back to every callback. It must stay valid until `closed` returns. */
    void *context;
    /* One control message, as UTF-8 JSON with no terminator. `json` is valid only during the call. */
    void (*control)(void *context, const uint8_t *json, size_t len);
    /* One frame. `bytes` is valid only during the call. */
    void (*frame)(void *context, const uint8_t *bytes, size_t len);
    /* The engine has been freed; this is the last callback. */
    void (*closed)(void *context);
} goat_engine_callbacks;

/* Starts an engine. It sends "ready" once it can run programs. */
goat_engine *goat_engine_new(goat_engine_callbacks callbacks);

/*
 * Compiles and runs UTF-8 `source`. While an interactive program is live, an
 * interactive `source` reloads it instead, and a program with errors leaves it
 * running and sends only diagnostics. A program that traps is stopped with a
 * failed state; the next run starts clean. Nothing limits how long a program
 * runs. A call still running a second after this one is ended, silently, and
 * `source` starts over.
 */
void goat_engine_run(const goat_engine *engine, const uint8_t *source, size_t len);

/* Stops the program, ending any call it is in. */
void goat_engine_stop(const goat_engine *engine);

/* A key press or release; `key` is UTF-8 named as KeyboardEvent.key names it. */
void goat_engine_key(const goat_engine *engine, const uint8_t *key, size_t len, bool down);

/* `kind` is one of GOAT_POINTER_*; any other value is ignored. */
void goat_engine_pointer(const goat_engine *engine, uint32_t kind, double x, double y);

/*
 * Stops the program and frees the engine. `closed` is called once before this
 * returns, and no callback runs after it. It waits for a callback already in
 * flight, so never call it from inside a callback.
 */
void goat_engine_free(goat_engine *engine);

/*
 * The editor engine: the document program (editor/document.goat, ADR 0047) on a
 * thread of its own, apart from the user program's. Its callbacks are
 * goat_engine_callbacks; `frame` is never called. Control messages are JSON:
 *
 *   {"type":"ready"}
 *   {"type":"doc","ticket":7,"rev":3,"text":"...","anchor":0,"head":0,
 *    "can_undo":true,"can_redo":false,"binds":[{"chord":"Mod-z","label":"Undo"}]}
 *   {"type":"failed","message":"..."}
 *
 * Every event takes a `ticket`, and the `doc` that answers it carries the same
 * one. Positions are 0-based UTF-8 byte offsets, and `base` is the revision of
 * the last `doc` the widget showed. After `failed` the engine answers nothing
 * more: free it and start another from the widget's text. Each call into goat
 * has a one second epoch budget and a 128 MiB heap.
 */
typedef struct goat_editor goat_editor;

typedef struct {
    int64_t base;
    int64_t from;
    int64_t to;
    int64_t time;
    const uint8_t *text;
    size_t text_len;
    /* One of type, paste, drop, ime, format, complete. */
    const uint8_t *group;
    size_t group_len;
} goat_editor_change;

goat_editor *goat_editor_new(goat_engine_callbacks callbacks);

/* The widget's text was replaced wholesale. */
void goat_editor_loaded(const goat_editor *editor, uint64_t ticket, const uint8_t *text, size_t len);

/* The widget replaced bytes from..to of revision base with text. */
void goat_editor_changed(const goat_editor *editor, uint64_t ticket, const goat_editor_change *change);

void goat_editor_selected(const goat_editor *editor, uint64_t ticket, int64_t base, int64_t anchor, int64_t head);

/* A chord from the latest doc's binds. `time` is in milliseconds. */
void goat_editor_pressed(const goat_editor *editor, uint64_t ticket, int64_t base,
                         const uint8_t *chord, size_t len, int64_t time);

/* Frees the editor engine; `closed` is called once before this returns. Never call it from a callback. */
void goat_editor_free(goat_editor *editor);

/*
 * The style engine: the editor's theme (editor/theme.goat), highlighter
 * (editor/highlight.goat) and completion on a thread of their own. Its callbacks are
 * goat_engine_callbacks; `frame` is never called. Control messages are JSON:
 *
 *   {"type":"theme","swatches":[{"role":"keyword","light":"#4a2fb8","dark":"#b4a3ff"}]}
 *   {"type":"theme_failed","message":"..."}
 *   {"type":"ready"}
 *   {"type":"spans","ticket":7,"spans":[{"from":0,"to":2,"kind":"keyword"}]}
 *   {"type":"completions","ticket":8,"from":4,
 *    "options":[{"kind":"function","label":"forward","detail":"(Number) -> Unit"}]}
 *   {"type":"failed","message":"..."}
 *
 * The theme runs once, before `ready`. Spans are 0-based UTF-8 byte offsets,
 * and the program's words are untrusted: the host checks each span and colour.
 * Text that a newer goat_style_edited replaces before the highlighter reaches it
 * is not answered. After `failed` the engine answers nothing more. Each call into
 * goat has a one second epoch budget and a 128 MiB heap.
 */
typedef struct goat_style goat_style;

goat_style *goat_style_new(goat_engine_callbacks callbacks);

/* The widget's text is now `text`; the spans message that answers carries `ticket`. */
void goat_style_edited(const goat_style *style, uint64_t ticket, const uint8_t *text, size_t len);

/*
 * Asks what can be typed at byte `cursor` of UTF-8 `text`; the completions
 * message that answers carries `ticket`. A cursor past `len` is the end, and one
 * inside a character is its start. In the answer, `from` is the byte where the
 * word being typed starts, or null with no options where nothing completes, and
 * the options are best first, each of kind variable, function, keyword, tag or
 * field. `text` is copied before this returns, and there is nothing to free. An
 * ask that a newer one replaces before the engine reaches it is not answered.
 */
void goat_style_complete(const goat_style *style, uint64_t ticket, const uint8_t *text, size_t len,
                         size_t cursor);

/* Frees the style engine; `closed` is called once before this returns. Never call it from a callback. */
void goat_style_free(goat_style *style);

/*
 * macOS only. Compiles UTF-8 `source` to machine code and writes the signed app
 * bundle at the NUL-terminated path `app`, as `goat build -o Name.app` does. The
 * caller names the tools: the `clang` and `swiftc` executables, the `sdk` folder
 * and the `runtime` library (the path of libgoat_native.a), each a NUL-terminated
 * path, or NULL to search for a default. It blocks until the build ends, so call
 * it off the main thread.
 *
 * Returns 0 on success, 1 when `source` is a run-once program, which has no
 * window to put in an app, and 2 for any other failure. On a nonzero return
 * `*error` holds a message to release with goat_string_free.
 */
int32_t goat_native_export(const uint8_t *source, size_t len, const char *app,
                           const char *clang, const char *swiftc, const char *sdk,
                           const char *runtime, char **error);

/*
 * macOS only. Writes UTF-8 `source` as an Xcode project for iPhone and iPad in
 * the folder at the NUL-terminated path `dir`, as `goat build --target ios
 * --xcode` does, linking the runtime library at `device_runtime` and, when not
 * NULL, the one at `simulator_runtime`. It runs no compiler or tool. Returns and
 * sets `*error` as goat_native_export does.
 */
int32_t goat_xcode_export(const uint8_t *source, size_t len, const char *dir,
                          const char *device_runtime,
                          const char *simulator_runtime, char **error);

/* Releases a message an export returned. */
void goat_string_free(char *message);

#ifdef __cplusplus
}
#endif

#endif
