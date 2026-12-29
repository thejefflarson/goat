# ADR 0047 — goat owns the editor's document; a native widget shows it

- Status: accepted (2026-12-20)
- Builds on: [ADR 0015](0015-host-owned-event-loop-contract.md) (the event loop),
  [ADR 0020](0020-host-vocabulary.md) (host vocabularies),
  [ADR 0021](0021-host-owned-preemption.md) (supervised workers),
  [ADR 0043](0043-apple-apps-run-goat-in-process-and-export-apps.md) (the Apple engine).
- Brief: [docs/ideas/goat-owned-editor.md](../ideas/goat-owned-editor.md). Issue #265.
- Depends on: string building ([ADR 0009](0009-string-representation.md), 2026-12-20
  amendment).

## Context

The browser editor runs on CodeMirror 6, while the Apple editor is a plain text view with no
highlighting, completion or key commands. The owner's north star (#265) is "a CodeMirror written in
goat": goat owns the editor's behaviour, and a platform-native widget renders the text. The owner
chose the version in which goat owns the document itself (2026-12-20), which needs goat to build
text.

## Decision

1. **The document lives in a goat program.**
   - `editor/document.goat` is an ordinary `init`/`update`/`draw` program over a new
     `Vocab::document()`.
   - Its model holds the text, the selection, a 64-entry change log and the undo history.
   - `draw` returns `Doc{rev, text, anchor, head, can_undo, can_redo}` and the chords it binds
     (`Bind{chord}`).
   - `update` returns no commands, so ADR 0015's contract does not change.
2. **The widget types natively, and goat stays the authority.**
   - The widget applies every keystroke at once and reports it as `Changed{base, …}`, against the
     revision it last showed.
   - goat rebases that change past its own later edits.
   - The host applies a `Doc` only when the `Doc` answers the host's last event, replacing only the
     part that differs.
   - Nothing crosses during IME composition.
   - Invariant: every change to the widget reaches goat, and once nothing is in flight the widget
     equals the last `Doc`.
3. **goat's undo replaces native undo.**
   - Undo and redo chords, and the history input events, go to goat.
   - On Apple, an `UndoManager` driven by goat's history keeps the Edit menu and the undo gestures
     working.
   - If the program dies, the widget falls back to native undo, and the host says
     "undo history reset".
4. **The web surface is a `<textarea>` with a highlight overlay, not contenteditable.**
   - The textarea keeps IME, screen readers and mobile keyboards working on a plain text control.
   - The overlay draws the highlight spans and diagnostics.
5. **The editor's goat programs run off the UI thread.**
   - On the web, each runs in its own supervised Worker (ADR 0021). On Apple, they share an
     editor engine thread.
   - Typing never waits on goat, and commands wait one round trip: a measured median of about
     2 ms against a 16 ms frame.
   - Running on the main thread is rejected, because a bug in the program could then freeze the UI
     without fuel, and ADR 0021 removed fuel.
6. **What stays with the host.**
   - Caret motion, which needs line layout.
   - The completion list, from the checker's `query::complete`.
   - Diagnostics, from the checker.
   - The host offers goat only Enter, or chords that include `Mod` or `Alt`.

## Consequences

- All five `@codemirror/*` packages are deleted in stages; `@codemirror/lint` goes first.
- The Apple editor gains highlighting, key commands and themes from the same `editor/*.goat` files.
- No change to the grammar, the type system or the proofs beyond string building's worked example.
- A new risk is that goat's document and the widget drift apart. A property test over random
  interleavings of host changes and goat commands guards against it.
- Revisions make the scheme single-writer, so collaborative editing would need a different design.

## Amendment (2026-12-20): planning review

The owner approved these refinements from the sprint panel:

- The change log is compacted, not capped at 64 entries. Old changes fold into one combined
  position mapping, so a late widget change can always be rebased and a kid's typing is never
  dropped.
- The host intercepts only chords goat has bound, and each `Bind` carries a `label`.
- The completion popup uses `aria-autocomplete="list"`, `aria-controls` and
  `aria-activedescendant` on the textarea. ARIA does not allow `role="combobox"` on a `<textarea>`.

### Note (2026-12-21): how the log stays bounded (#1302)

The document program drops every log entry at or below the latest `base` the host has sent.
That pruning is exact, because a host's `base` only moves forward, so no later change can rebase
against a pruned entry. A log with no change from goat is emptied, since host changes need no
rebase against themselves. The folded mapping above remains only as a memory backstop: it applies
past 4,096 entries the host has not yet acknowledged, and there it clamps positions rather than
dropping a change. A change that would push the text past the 1 MiB cap is refused, and the next
`Doc` takes it back. `Selected` does not bump `rev`.

### Note (2026-12-21): editing commands

The document program handles the editing chords too (`Enter`, `Mod-Enter`, `Mod-/`, `Mod-]`,
`Mod-[`, `Alt-Up`, `Alt-Down`, `Alt-Shift-Up`, `Alt-Shift-Down`, `Mod-Shift-k`, `Mod-l`), and
`draw` returns one labelled `Bind` for each, undo and redo included. A command is one edit of
goat's own text, so it is one undo step in the `command` group, which no typing merges into, and
it goes through the change log like undo does. A command that would change nothing starts no step.
`Mod-l` only moves the selection, so it keeps the revision. The chord name format is documented on
`Vocab::document`.

### Note (2026-12-21): connecting the surface (M5)

`web/document.ts` links the textarea to the program, which runs in a supervised Worker of its own
(`web/browser.ts`, ADR 0021) behind `?editor=native`.

- **Applying a Doc.** Every event the host sends has a ticket, and the worker answers with a `Doc`
  carrying the ticket of the event it answers. The host applies a `Doc` only when its ticket is the last
  one sent and no composition is running, replacing the stretch between the common prefix and suffix
  with `setRangeText`. A `Doc` made before the program heard of the caret the widget has since moved
  never takes the caret back: the host sends `Selected` instead.
- **IME.** `compositionstart` stops all reporting. `compositionend` sends one `ime` change, or a
  `Selected` if the composition changed nothing, so a `Doc` dropped during composition is replaced.
- **History.** `historyUndo` and `historyRedo` input events are cancelled and sent as `Pressed` `Mod-z`
  and `Mod-Shift-z`, only while the program answers. Key presses are intercepted only when the chord
  is in the latest `Bind` list, and is Enter or holds `Mod` or `Alt`.
- **Announcement.** The label of a command is spoken in the polite live region when the program answers it.
- **Failure.** When the program traps or is stopped, the widget keeps its text and its native undo,
  `#editor-status` reads "Undo history reset: the editor had to restart, and your code is safe.", and
  the host starts a fresh program from the widget's text, so no character is lost. Three failures
  within 60 seconds end the restarts, and the status reads "Editor shortcuts are off: the editor
  couldn't restart. Typing and undo still work."
- **Cap.** A `Doc` that removes text from a widget over 1 MiB says "Too much text: the editor holds up
  to 1 MB of code, so that change was taken back." A text over the cap is never loaded into the program,
  which would refuse it and then show an older text: the widget keeps its own behaviour.
- **Gate.** `web/speed-gate.ts` runs in the `web-runtime` CI job over `web/document.bench.ts`: 50
  warm-up and 500 timed keystrokes (each a change and a caret move, both answered) into a 5 KB file and
  a 1 MiB file, on a real thread. A change whose 95th percentiles are within 16 ms passes. One over it
  in three runs in a row is measured against the previous commit on the same runner, fifteen runs each
  in turn, and fails if a file size's best p95 is over 16 ms and over 1.25 times that commit's best
  (2026-12-22: a fixed limit alone failed or passed the same code depending on the runner). The host
  finds the changed stretch and its byte offsets without a scan of the whole text, since that scan, not
  the worker, cost most of a keystroke at 1 MiB.

### Note (2026-12-21): the Apple editor engine (M7a)

`hosts/apple/engine` runs `editor/document.goat` on an editor engine thread of its own, apart from the
thread that runs the user's program (`goat_editor_*` in `goat_engine.h`). The program is embedded at
build time, runs on Pulley under the same one-second epoch budget and 128 MiB heap a user program has,
and answers each event with a `doc` message carrying the event's ticket and the chords it drew. A trap,
an overrun or a malformed answer is reported once as `failed`, which ends that engine.

`GoatKit/DocumentLink.swift` is the Swift counterpart of `web/document.ts` and keeps its rules: the
ticket and answers-the-last-event rule, the prefix and suffix replace, nothing sent or applied while
`hasMarkedText()` (UIKit: `markedTextRange`), restart after a failure and give-up after three in 60
seconds, the 1 MiB cap, and the same three messages, which the problems panel shows. Offsets convert
between UTF-16 units (`NSRange`) and the program's UTF-8 bytes. A Doc is applied with
`textStorage.replaceCharacters` while undo registration is off, so the text view hears of no change.

While goat answers, each text view hands the system a goat-backed `UndoManager` that records nothing:
`undo()` and `redo()` press `Mod-z` and `Mod-Shift-z`, and `canUndo` and `canRedo` report the last
Doc's flags. The Edit menu, shake, the three-finger gestures and the iPad shortcut bar all ask the
view's `undoManager`, so all of them reach goat; when the program is down the view returns its native
manager. A selection is an `NSRange`, so a reversed goat selection is shown, and sent back, as its
range. macOS does not wrap lines and iOS does. Syntax spans, the theme, the key commands for goat's
other chords and completion are later Apple milestones.

### Note (2026-12-21): key commands, colours and the Apple highlighter (M7b)

The Apple editor shows the commands the document program binds, the syntax colours and the theme.

- **Commands.** They come from the latest `Bind` list. On macOS they are a section of the Edit menu,
  each item titled with its `Bind.label`; on iPad they are `UIKeyCommand`s with the label as the
  discoverability title. Undo and redo are left out, because the text view's `undoManager` already
  carries them. A plain Enter cannot be a menu key equivalent, since that would take Return from an
  input method that is composing, so the macOS text view sends it from `keyDown`. A press goes to the
  program as `Pressed`, and the program's answer speaks the label.
- **Colours are rendering attributes.** Spans and the theme never touch the text storage and never
  reach an undo manager: macOS sets TextKit 1 temporary attributes on the layout manager, and iOS,
  which has only TextKit 2, sets rendering attributes on the text layout manager. The host checks what
  the programs say: it drops a span that is out of range, out of order, of an unknown kind or inside a
  character, and refuses a whole theme with a colour below 4.5 to 1 on the panel or the selection.
- **Problems.** A "Problems" rotor lists the checker's problems in reading order, and each row of the
  problems panel moves the caret.
- **The highlighter is the Rust lexer on Apple.** `examples/highlight_bench.rs` in `hosts/apple/engine`
  (`cargo run --release -p goat_apple --example highlight_bench`) times one round trip on a 5 KB,
  152-line file: the call into the style engine, the scan, and the message back, 300 samples after 30
  warm-up. `editor/highlight.goat` on Pulley took a median of 42 to 44 ms and a 95th percentile of 50
  to 79 ms, against a 16 ms budget. The parser crate's lexer, which `highlight.goat` is tested against
  token for token, took a median of 0.9 ms and a 95th percentile of 1.1 ms. The runs were on an Apple
  silicon Mac under a load average of 20 to 37, so the absolute numbers are inflated, but the median
  alone is 2.7 times the budget. Apple therefore uses the Rust lexer (`Highlighter::Rust`, the
  default); `Highlighter::Goat` stays selectable so the benchmark can be rerun, and a test holds the two
  to the same spans. The theme is still a goat program, because it runs once. Nothing gates on these
  numbers, since a wall-clock gate has been flaky in CI.

### Note (2026-12-29): the surface is the editor (M6)

The browser editor is this surface alone: there is no `?editor=native` switch, and the four
`@codemirror/*` packages and the bundling step are gone. An old link with the query still opens
the page.

- **Replacing the text.** Choosing an example or opening the theme is a change in the `replace`
  group, so one undo brings back the text it replaced. A `Loaded` would have started the history
  over.
- **Format.** The widget keeps the caret with its code by carrying it through the formatter's
  edits, and tells the program, which counts the format as one step.
- **Large programs.** The overlay and the gutter hold only the lines that show and 30 either
  side, one block per line, and a change rebuilds only the blocks that differ. A scroll draws in
  the same task that moves the overlay. The popup draws its line for the measurement when that
  line is scrolled far away. Find in page skips the overlay (`inert`), so a word is found once.
- **Not carried over from CodeMirror.** Copy or cut with nothing selected takes no line; there is
  no jump to the matching bracket or undo of a selection alone.
- **Cost per keystroke.** Main-thread CPU in headless Chrome on an Apple silicon Mac under load,
  best of four runs, typing where nothing is accepted from the popup:

  | Lines | In a comment | In code |
  |---:|---:|---:|
  | 500 | 2 ms | 12 ms |
  | 2,000 | 4 ms | 16 ms |
  | 10,000 | 13 ms | 37 ms |

  What still grows with the program: the textarea's own layout (about 10 ms at 10,000 lines), the
  tokenizer, which reads the whole text, and the completion list, which parses and checks the whole
  program for each character typed in code. The check of problems runs after a pause, not per
  keystroke. Nothing gates on these numbers, since a wall-clock gate has been flaky in CI.
- **Suggestions are asked of a worker** (2026-12-29), so typing code costs the main thread what
  typing a comment does: 17 ms a key in either at 10,000 lines, against 57 ms in code before, in
  the same method on a program of one-line bindings. The answer takes as long as it did. Until it
  arrives, the list for a word still being typed stays up for 100 ms with no row that can be
  chosen, then comes down; a list whose word is gone closes at once. The tokenizer still reads the
  whole text.
