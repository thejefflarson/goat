# goat owns its editor's document

Status: brief approved by the owner on 2026-12-20, for #265. The decisions are recorded in
[ADR 0047](../adr/0047-goat-owns-the-editor-document.md) and in the string-building amendment to
[ADR 0009](../adr/0009-string-representation.md). The web surface is now the only web editor
(milestone M6), so what the brief says CodeMirror does describes the editor it replaced.

## The idea

Remove CodeMirror 6 from the browser editor and replace it with "a CodeMirror written in goat".

goat never renders glyphs. A platform-native text widget does that, and it also owns caret motion,
IME composition and screen-reader echo. A goat program owns everything else:

- the document text and the selection;
- the undo history;
- the editing commands and the keymap;
- syntax highlighting, formatting and the theme.

The host makes its widget show goat's document. The Apple editor runs the same `editor/*.goat`
files.

This takes three steps, in order:

1. **String building.** goat gains two `text` built-ins, `join_text` and `byte_slice`. There is no
   new syntax, the type system does not change, and the calculus gains no new rule. Every goat
   program can use them, not only the editor.
2. **The document program.** `editor/document.goat` is an ordinary `init`/`update`/`draw`
   program. Its `draw` returns the whole document and selection. ADR 0015 is unchanged.
3. **The surface.** It is a `<textarea>` with a highlight overlay. A revision scheme borrowed from
   Xi keeps the textarea in step with goat's document.

## Why the owner chose the larger design

The smaller alternative kept the document in the native widget, with goat only preparing edits.
It was rejected (owner, 2026-12-20: "we need string building, so the bigger one"). goat owning the
document needs goat to build text. Until now it could not: `docs/llm.md` listed string building
under "Not yet", and that gap is why the formatter answers in counts of line breaks and spaces
(ADR 0041).

## String building

The two built-ins are declared in `prelude/prelude.goat`:

```
join_text = foreign "text" "join_text" (String, String) -> String
byte_slice = foreign "text" "byte_slice" (String, Int, Int) -> String
```

- `join_text(a, b)` returns `a`'s bytes followed by `b`'s. If either argument is empty it
  returns the other without allocating.
- `byte_slice(s, start, count)` returns `count` bytes starting at byte position `start`, counting
  from 0; a negative `start` counts from the end (−1 is the last byte). It requires `count ≥ 0`
  and the range to lie within the string. It traps outside that range, and when a cut falls inside
  a code point, so slicing valid UTF-8 always gives valid UTF-8.
- **Cost.** Both are linear in the output length. Each makes one allocation with a reference
  count of 1, borrows its arguments, and is freed on the normal drop path. Building a string by
  appending in a loop is quadratic. `docs/llm.md` documents this, and appending in place is
  deferred until a benchmark shows the need.
- **Rejected options:**
  - `+` on strings would change how `+` is typed, and `"1" + 2` confuses children.
  - Interpolation would change the grammar and needs a to-text function for every type.
  - A polymorphic `join` would need the `appendable` sort in the calculus.
  - Strings as lists of characters cost about 30 bytes per character.
  - A mutable builder breaks purity.
- **Proof gate.** The calculus already covers any foreign declaration through `T_Var` and
  `st_host`/`tr_host`, and `soundness_host`, `soundness_host_q` and `vtyping_sound` apply to it.
  No rule or certificate clause changes. The required artifact is a new `proofs/Examples/Strings.v`
  modelled on `Examples/HostCalls.v`.
- **Where the code goes:**
  - the `INTRINSICS` table in `abi/src/host.rs`;
  - `Intrinsic::{JoinText, ByteSlice}` and `Expr::{StrJoin, StrSlice}` in `mir/`, lowered in
    `mono/specialize.rs` and handled by the RC, verify and interpreter passes;
  - `wasm/src/strings.rs`;
  - `llvm/src/heap_nodes.rs`, with emitted `@goat.str_join` and `@goat.str_slice`.

## The document program

`editor/document.goat` runs over a new `Vocab::document()`.

- **Model:** `{rev, text, anchor, head, log, undone, redone}`.
  - Offsets are 0-based UTF-8 bytes.
  - The document is capped at 1 MiB.
  - `log` maps any older revision to the current one. Old changes are compacted into one combined
    position mapping, so the log stays small and no change is ever too old to rebase.
- **Undo** stores edit steps `{from, removed, inserted, before, after, time, group}`, not copies
  of the text.
  - Typing merges into one step while it is adjacent, in one group, and less than 1 s apart.
  - The history is capped at 500 steps or 4 MiB.
- **Events, from the host to goat.** Each carries `base`, the revision the widget last showed.
  - `Loaded{text}`
  - `Changed{base, from, to, text, group, time}`, where `group` is `type`, `paste`, `drop`,
    `ime`, `format` or `complete`
  - `Selected{base, anchor, head}`
  - `Pressed{base, chord, time}`
- **Shapes, from goat to the host:**
  - `Doc{rev, text, anchor, head, can_undo, can_redo}`
  - `Bind{chord}`
- **Rebase.** A change made against an older `base` is shifted past goat's logged changes by
  offset arithmetic.
  - When goat and the user insert at the same point, goat's text goes first.
  - A change that overlaps one of goat's replacements is clamped to that replacement's end.
- **Commands:**
  - Enter with auto-indent;
  - toggle comment (`Mod-/`);
  - indent and outdent (`Mod-]`, `Mod-[`);
  - undo and redo (`Mod-z`, `Mod-Shift-z`, `Mod-y`);
  - move a line (`Alt-ArrowUp`/`Alt-ArrowDown`), and copy it with Shift;
  - delete a line (`Mod-Shift-k`);
  - insert a line (`Mod-Enter`);
  - select a line (`Mod-l`).
- **Chord allowlist.** The host intercepts only chords in goat's latest `Bind` list, and only Enter
  or chords that include `Mod` or `Alt`. goat never receives plain typing, Tab, Shift-Tab or
  Escape, and an unbound `Alt` chord (é, @ on many layouts) reaches the widget untouched. Each
  `Bind` carries a `label`, used for the shortcut list, screen-reader announcements and Apple
  menu titles.

## Keeping the widget in step

- The widget applies typing natively, at once, and reports each change. Typing never waits on
  goat.
- The host applies a `Doc` only when it answers the last event the host sent. It replaces only the
  part between the common prefix and suffix, using `setRangeText` on the web and
  `textStorage.replaceCharacters` on Apple.
- During IME composition the host sends and applies nothing. When composition ends, it reports one
  `ime` change.
- **Invariant:** every change to the widget's text reaches goat, and once nothing is in flight the
  widget equals the last `Doc`. A Rust property test over random interleavings checks this.
- goat's undo replaces native undo; the two do not run side by side.
  - Web: `historyUndo`/`historyRedo` input events are cancelled and sent to goat as `Pressed`.
  - Apple: text-view subclasses supply an `UndoManager` that drives goat's history.
- If the document program is killed, the widget falls back to its own behaviour and its native
  undo. The host reloads the program and tells the user "undo history reset".

## Threading

The editor's goat programs never run on the UI thread.

- On the web, the document program, the highlighter, the formatter and the theme each run in a
  supervised Worker (ADR 0021).
- On Apple, they run on a dedicated editor engine thread, separate from the thread that runs the
  user's program.

Running the editor on the main thread was rejected for two reasons:

- A bug in that program could freeze the tab unless fuel came back, and ADR 0021 removed fuel on
  purpose.
- Browsers forbid `Atomics.wait` on the main thread, so the main thread cannot block waiting on a
  worker.

Latency, measured on the owner's Mac with `node web/highlighter.bench.ts`:

- A worker round trip through the goat highlighter on a 5 KB, 153-line file: median 1.96 ms, 95th
  percentile 3.53 ms.
- The document program is estimated at 0.5–1.5 ms.
- Typing adds nothing, because the widget shows each keystroke itself.
- Commands wait one round trip.
- M5 fails if the document round trip's 95th percentile exceeds 16 ms.

The editor needs no concurrency inside the goat language. Language-level threads and actors are
planned separately (owner, 2026-12-20). The editor does not depend on them, and neither waits for
the other.

## Kept from the first brief

- The checker keeps completion (`query::complete`). Accepting a completion is reported as a
  `complete` change.
- `highlight.goat`, `format.goat` and `theme.goat` stay separate, stateless programs.
- The web surface is a textarea, not contenteditable. Applying goat's changes to a styled
  contenteditable is exactly what CodeMirror 6's reconciliation layer exists to do, and that layer
  is what this work deletes.
- The surface needs an accessible completion popup (an ARIA 1.2 combobox), wavy diagnostic
  underlines linked to the problems list, a forced-colors fallback, and no line wrapping.

## Milestones

Each milestone is one PR to `main`.

1. **S1: string building.** The two built-ins through MIR, the interpreter, wasm and LLVM, with
   tests at every layer, an example, updates to `docs/llm.md` and `docs/plan.md`, and
   `proofs/Examples/Strings.v`. Tag a release.
2. **ADR 0047.** Recorded with this brief.
3. **M1: delete `@codemirror/lint`.** Diagnostics become a decoration. Tag a release.
4. **M2: the surface.** `web/surface.ts` (a textarea, an overlay and a gutter) behind
   `?editor=native`, still on native undo.
5. **M3: completion.** The combobox popup in the surface.
6. **M4a: the document core.** `Vocab::document()` and the core of `editor/document.goat`
   (`Loaded`, `Changed`, `Selected`, `Doc`, rebase), with the convergence property test.
7. **M4b: undo and redo** in goat, with grouping and caps.
8. **M4c: the commands** and `Bind`.
9. **M5: connect the surface** to the document worker, with a round-trip benchmark gated at a
   16 ms 95th percentile.
10. **M6: switch the default** and delete the last four `@codemirror/*` packages, with a manual
    checklist for IME, accessibility and undo. Tag a release.
11. **M7: the Apple editor.** The engine thread and C API, Swift reflection of the document, the
    goat-backed `UndoManager`, key commands, spans and the theme, plus a benchmark of Pulley's
    highlighting speed.
12. **M8 (optional): Apple completion.**

## Deferred

- `join` over `appendable`, `+` on strings, and interpolation.
- Number-to-text conversion, and a character-based slice.
- Appending in place.
- Bracket matching and smart Home.
- Tab to indent.
- Playwright.
- AOT-compiling the editor programs for Apple.
- Collaborative editing.
