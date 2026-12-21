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
