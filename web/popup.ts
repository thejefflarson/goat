// The completion popup's state machine and geometry, with no DOM: the surface feeds it
// keys and answers from the completer and draws what it says. Every position here is a
// UTF-16 code-unit offset into the source, as the completer returns them.

import type { CompletionOption, Completions, OptionKind, TokenKind } from "./compile.ts";

export const MAX_ROWS = 8;
// What a word holds; empty just after a `.` or `::`.
const WORD = /^[\p{ID_Continue}]*$/u;
export const STARTING = "goat is still starting…";
export const NO_SUGGESTIONS = "No suggestions here";

export interface Popup {
  // The newest request; an answer to any other is stale.
  ticket: number;
  phase: "closed" | "list" | "note";
  from: number;
  caret: number;
  options: CompletionOption[];
  active: number;
  // The start of the word Escape closed the popup on; implicit requests stay quiet there.
  dismissedFrom: number | null;
  note: string;
  // The text has moved on from what the list was drawn for: nothing in it can be chosen.
  stale: boolean;
}

export const closed: Popup = {
  ticket: 0,
  phase: "closed",
  from: 0,
  caret: 0,
  options: [],
  active: 0,
  dismissedFrom: null,
  note: "",
  stale: false,
};

export function ask(popup: Popup): Popup {
  return { ...popup, ticket: popup.ticket + 1 };
}

export interface Answer {
  ticket: number;
  source: string;
  caret: number;
  // Asked for by key, not by typing.
  explicit: boolean;
  // False while the compiler is still loading.
  ready: boolean;
  found: Completions | null;
}

// Typing opens the list once a letter is typed, or a `.` or `::`; an explicit request opens it anywhere.
export function opensOnTyping(source: string, from: number, caret: number): boolean {
  const afterDot = source[from - 1] === "." && source[from - 2] !== ".";
  const afterTake = source.slice(from - 2, from) === "::";
  return from !== caret || afterDot || afterTake;
}

function shut(popup: Popup): Popup {
  return { ...popup, phase: "closed", options: [], active: 0, note: "", stale: false };
}

export function arrive(popup: Popup, { ticket, source, caret, explicit, ready, found }: Answer): Popup {
  if (ticket !== popup.ticket) return popup;
  if (!ready) return explicit ? { ...shut(popup), phase: "note", caret, note: STARTING } : shut(popup);
  const options = found?.options ?? [];
  if (!found || options.length === 0) {
    return explicit ? { ...shut(popup), phase: "note", caret, note: NO_SUGGESTIONS } : shut(popup);
  }
  if (!explicit && (!opensOnTyping(source, found.from, caret) || popup.dismissedFrom === found.from)) return shut(popup);
  const kept = popup.phase === "list" && popup.from === found.from ? Math.min(popup.active, options.length - 1) : 0;
  return {
    ...popup,
    phase: "list",
    from: found.from,
    caret,
    options,
    active: kept,
    dismissedFrom: explicit ? null : popup.dismissedFrom,
    note: "",
    stale: false,
  };
}

// How long a list the text has moved on from stays up, waiting for the next answer: long
// enough that the list does not blink where an answer takes some tens of milliseconds.
export const GRACE_MS = 100;

// `text` replaced what was there from `changedFrom` on, leaving the caret at `caret`. A list
// for a word that is still being typed waits, outdated, for the next answer; anything else
// no longer fits and closes.
export function outdate(popup: Popup, text: string, changedFrom: number, caret: number): Popup {
  if (popup.phase === "closed") return popup;
  const { phase, from } = popup;
  const sameWord =
    phase === "list" && changedFrom >= from && caret >= from && WORD.test(text.slice(from, caret)) && opensOnTyping(text, from, caret);
  return sameWord ? { ...popup, stale: true, caret } : shut(popup);
}

// Takes an outdated list down if no answer brings it up to date within `GRACE_MS` of the
// first change it missed. `follow` is told of every popup.
export class Grace {
  #takeDown: () => void;
  #waiting = false;
  #timer: ReturnType<typeof setTimeout> | undefined;

  constructor(takeDown: () => void) {
    this.#takeDown = takeDown;
  }

  follow({ stale }: Popup): void {
    if (stale === this.#waiting) return;
    this.#waiting = stale;
    clearTimeout(this.#timer);
    if (stale) this.#timer = setTimeout(this.#takeDown, GRACE_MS);
  }
}

export function dismiss(popup: Popup): Popup {
  return popup.phase === "closed" ? popup : { ...shut(popup), dismissedFrom: popup.phase === "list" ? popup.from : popup.dismissedFrom };
}

// The caret left the word the popup was drawn for, or a selection appeared.
export function caretMoved(popup: Popup, caret: number, collapsed: boolean): Popup {
  return popup.phase === "closed" || (collapsed && caret === popup.caret) ? popup : shut(popup);
}

export interface Pressed {
  popup: Popup;
  // The key was the popup's; the editor must not also act on it.
  handled: boolean;
  accept: boolean;
}

// Tab is never the popup's: it leaves the editor.
export function press(popup: Popup, key: string): Pressed {
  const unhandled = { popup, handled: false, accept: false };
  if (popup.phase === "closed") return unhandled;
  if (key === "Escape") return { ...unhandled, popup: dismiss(popup), handled: true };
  if (popup.phase === "note" || popup.stale) return unhandled;
  const last = popup.options.length - 1;
  const moves: Record<string, number | undefined> = {
    ArrowDown: popup.active === last ? 0 : popup.active + 1,
    ArrowUp: popup.active === 0 ? last : popup.active - 1,
    PageDown: Math.min(popup.active + MAX_ROWS, last),
    PageUp: Math.max(popup.active - MAX_ROWS, 0),
  };
  if (key === "Enter") return { popup, handled: true, accept: true };
  const active = moves[key];
  return active === undefined ? unhandled : { ...unhandled, popup: { ...popup, active }, handled: true };
}

export interface Replacement {
  from: number;
  to: number;
  insert: string;
}

// Exactly the word typed so far, up to the caret, becomes the chosen label.
export function accepted(popup: Popup): Replacement | null {
  const option = popup.phase === "list" && !popup.stale ? popup.options[popup.active] : undefined;
  return option ? { from: popup.from, to: popup.caret, insert: option.label } : null;
}

export function afterAccept(popup: Popup, { from, insert }: Replacement): Popup {
  return { ...shut(popup), caret: from + insert.length, dismissedFrom: from };
}

// What the live region says, if the popup's news changed.
export function announcement(before: Popup, after: Popup): string | null {
  if (after.phase === "note") return before.phase === "note" && before.note === after.note ? null : after.note;
  if (after.phase !== "list") return null;
  if (before.phase === "list" && before.options.length === after.options.length) return null;
  const count = after.options.length;
  return count === 1
    ? "1 suggestion. Enter to use it."
    : `${count} suggestions. Up and down to choose, Enter to use one.`;
}

// The token colour a label is drawn in; names have no colour of their own.
export function tokenClass(kind: OptionKind): `tok-${TokenKind}` | null {
  return kind === "keyword" ? "tok-keyword" : kind === "tag" ? "tok-tag" : null;
}

export interface Box {
  width: number;
  height: number;
}

// Where the popup goes: below the caret's line, above it when below has no room and above
// has more, and always inside the viewport.
export function placement(
  anchor: { left: number; top: number; lineHeight: number },
  popup: Box,
  viewport: Box,
): { left: number; top: number; above: boolean } {
  const below = viewport.height - (anchor.top + anchor.lineHeight);
  const above = anchor.top;
  const flips = popup.height > below && above > below;
  const top = flips ? anchor.top - popup.height : anchor.top + anchor.lineHeight;
  const clamp = (value: number, room: number) => Math.max(0, Math.min(value, room));
  return {
    left: clamp(anchor.left, viewport.width - popup.width),
    top: clamp(top, viewport.height - popup.height),
    above: flips,
  };
}

export const POPUP_CSS = `
.goat-popup {
  position: fixed; inset: auto; margin: 0; padding: 0; border: 1px solid var(--line); border-radius: 6px;
  background: var(--panel); color: var(--fg); min-width: 24ch; max-width: min(60ch, 100vw);
}
.goat-popup ul { margin: 0; padding: 0; list-style: none; max-height: ${MAX_ROWS * 22}px; overflow-y: auto; }
.goat-popup [hidden] { display: none; }
.goat-option { display: flex; justify-content: space-between; gap: 2ch; height: 22px; padding: 0 8px; align-items: center; cursor: default; }
.goat-option-label { white-space: pre; }
.goat-option-detail { white-space: pre; overflow: hidden; text-overflow: ellipsis; color: var(--tok-comment, #505058); }
.goat-option[aria-selected="true"] { background: var(--accent); color: var(--panel); }
.goat-option[aria-selected="true"] .goat-option-label, .goat-option[aria-selected="true"] .goat-option-detail { color: inherit; }
.goat-popup-note { margin: 0; padding: 4px 8px; }
.goat-visually-hidden { position: absolute; width: 1px; height: 1px; overflow: hidden; clip-path: inset(50%); white-space: nowrap; }
@media (forced-colors: active) {
  .goat-option[aria-selected="true"] { forced-color-adjust: none; background: Highlight; color: HighlightText; }
}
`;
