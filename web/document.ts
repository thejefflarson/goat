// The textarea's link to the document program (editor/document.goat, ADR 0047). The
// program runs in a worker of its own under the supervisor and owns the
// editor's text; the textarea types natively and this reports every change to it.
//
// A change is made against `base`, the revision of the last Doc the widget showed, and
// goat rebases it past whatever it did since. The widget takes a Doc only when that Doc
// answers the last event sent, so a reply that raced a later keystroke never overwrites
// it. When the program dies the widget keeps its own text and its own undo, and the
// link starts a fresh program from the widget's text, so no character is lost.

import { compileDocument } from "./compile.ts";
import type { Job, Runner } from "./supervisor.ts";
import type { HostEvent, RawBind, RawDoc } from "./scene.ts";
import { type Edit, editBetween } from "./offsets.ts";

// A document the program owns holds at most this many UTF-8 bytes (editor/document.goat `cap`).
export const DOCUMENT_CAP_BYTES = 1_048_576;
// A call into the document program that takes longer than this is stuck.
export const DOCUMENT_BUDGET_MS = 1000;
export const MAX_FAILURES = 3;
export const FAILURE_WINDOW_MS = 60_000;

export const UNDO_RESET = "Undo history reset: the editor had to restart, and your code is safe.";
export const SHORTCUTS_OFF = "Editor shortcuts are off: the editor couldn't restart. Typing and undo still work.";
export const OVER_CAP = "Too much text: the editor holds up to 1 MB of code, so that change was taken back.";

const MAX_BINDS = 1000;
const MAX_LABEL = 200;

export type ChangeGroup = "type" | "paste" | "drop" | "ime" | "format" | "complete" | "replace";

// The bytes UTF-8 takes for the UTF-16 code units `start` to `end` of `text`. A lone
// surrogate counts as the three bytes of U+FFFD, as `TextEncoder` writes it.
export function utf8Length(text: string, end = text.length, start = 0): number {
  let bytes = 0;
  for (let i = start; i < end; i++) {
    const unit = text.charCodeAt(i);
    if (unit < 0x80) bytes += 1;
    else if (unit < 0x800) bytes += 2;
    else if (unit >= 0xd800 && unit < 0xdc00 && i + 1 < end && (text.charCodeAt(i + 1) & 0xfc00) === 0xdc00) {
      bytes += 4;
      i++;
    } else bytes += 3;
  }
  return bytes;
}

// The UTF-16 offset of byte `target` of `text`, a position inside a character moving
// on to its end, and one past the end clamped to it.
export function unitsAt(text: string, target: number): number {
  let bytes = 0;
  let i = 0;
  while (i < text.length && bytes < target) {
    const unit = text.charCodeAt(i);
    if (unit < 0x80) bytes += 1;
    else if (unit < 0x800) bytes += 2;
    else if (unit >= 0xd800 && unit < 0xdc00 && (text.charCodeAt(i + 1) & 0xfc00) === 0xdc00) {
      bytes += 4;
      i++;
    } else bytes += 3;
    i++;
  }
  return i;
}

export interface Selection {
  anchor: number;
  head: number;
}

// A Doc the page has checked: the program's words, with the selection still in the bytes
// the program counts in.
export interface AcceptedDoc {
  rev: number;
  text: string;
  selection: Selection;
}

function whole(value: unknown): value is number {
  return typeof value === "number" && Number.isSafeInteger(value) && value >= 0;
}

// The program's `Doc` as the page may use it, or null if it is malformed: anything but a
// revision, a text and a selection inside it is refused.
export function acceptDoc(raw: unknown): AcceptedDoc | null {
  if (typeof raw !== "object" || raw === null) return null;
  const { rev, text, anchor, head } = raw as Partial<RawDoc>;
  if (!whole(rev) || typeof text !== "string" || !whole(anchor) || !whole(head)) return null;
  return { rev, text, selection: { anchor, head } };
}

// The chords the program binds, each with its label: the program's words, so a chord or
// label that is not short text is dropped.
export function acceptBinds(raw: unknown): Map<string, string> {
  const binds = new Map<string, string>();
  if (!Array.isArray(raw)) return binds;
  for (const bind of raw.slice(0, MAX_BINDS) as Array<Partial<RawBind> | null>) {
    if (typeof bind !== "object" || bind === null) continue;
    const { chord, label } = bind;
    if (typeof chord !== "string" || typeof label !== "string" || chord === "" || label.length > MAX_LABEL) continue;
    binds.set(chord, label);
  }
  return binds;
}

// `edit` between `before` and `after`, widened so that neither end falls inside a surrogate
// pair: a cut inside a character has no byte offset.
export function wholeEdit(before: string, edit: Edit): Edit {
  const inside = (at: number) =>
    at > 0 && at < before.length && (before.charCodeAt(at - 1) & 0xfc00) === 0xd800 && (before.charCodeAt(at) & 0xfc00) === 0xdc00;
  const front = inside(edit.from) ? 1 : 0;
  const back = inside(edit.to) ? 1 : 0;
  return { from: edit.from - front, to: edit.to + back, length: edit.length + front + back };
}

export interface KeyLike {
  key: string;
  code: string;
  ctrlKey: boolean;
  metaKey: boolean;
  altKey: boolean;
  shiftKey: boolean;
}

const NAMED_KEYS: Record<string, string> = { Enter: "Enter", ArrowUp: "Up", ArrowDown: "Down" };
const CODE_KEYS: Record<string, string> = { BracketLeft: "[", BracketRight: "]", Slash: "/", Backslash: "\\", Comma: ",", Period: ".", Semicolon: ";", Quote: "'", Minus: "-", Equal: "=", Backquote: "`" };

// The key as the chord names it. A held Alt changes what the key types, and a non-Latin
// layout types no ASCII at all, so both read the physical key.
function keyName(event: KeyLike): string | undefined {
  const named = NAMED_KEYS[event.key];
  if (named) return named;
  if (!event.altKey && /^[\x21-\x7e]$/.test(event.key)) return event.key.toLowerCase();
  const letter = /^Key([A-Z])$/.exec(event.code);
  if (letter) return letter[1]!.toLowerCase();
  const digit = /^Digit(\d)$/.exec(event.code);
  if (digit) return digit[1];
  return CODE_KEYS[event.code];
}

// The chord for a key press, in the document vocabulary's spelling (`Mod-Shift-z`), or
// undefined for a press the host never intercepts: only Enter, or a chord that holds Mod
// or Alt, may go to the program. `Mod` is Cmd on Apple and Ctrl elsewhere.
export function chordOf(event: KeyLike, apple: boolean): string | undefined {
  const mod = apple ? event.metaKey : event.ctrlKey;
  if (!apple && event.metaKey) return undefined;
  const ctrl = apple && event.ctrlKey;
  const key = keyName(event);
  if (key === undefined || (!mod && !event.altKey && key !== "Enter")) return undefined;
  return [mod && "Mod", ctrl && "Ctrl", event.altKey && "Alt", event.shiftKey && "Shift", key].filter(Boolean).join("-");
}

export function isApple(platform: string): boolean {
  return /Mac|iPhone|iPad/.test(platform);
}

// What the link needs of the widget.
export interface DocumentView {
  text(): string;
  selection(): Selection;
  // Replaces `from..to` of the text with `insert` and sets the selection. It must not
  // report the change back: the link already knows it.
  apply(from: number, to: number, insert: string, selection: Selection): void;
  // A command's label, for a polite live region.
  announce(label: string): void;
}

export interface DocumentRunner extends Runner {
  input(event: HostEvent, ticket?: number): void;
}

export interface DocumentLinkOptions {
  compiler: WebAssembly.Module;
  // The text of editor/document.goat.
  source: string;
  runner: DocumentRunner;
  view: DocumentView;
  // Shows `message` in `#editor-status`.
  say(message: string): void;
  now(): number;
  // Calls `run` after `ms` milliseconds.
  after(ms: number, run: () => void): void;
}

export class DocumentLink {
  #options: DocumentLinkOptions;
  #job: Job | undefined;
  #alive = false;
  #stopped = false;
  #gaveUp = false;
  #settled = false;
  #composing = false;
  #sent = 0;
  #loadTicket = -1;
  #base = 0;
  #known = "";
  // The byte offset of `#known`'s code unit `#markUnits`, which no edit has moved: the start
  // of the last change, from which the next keystroke near it counts only a few characters.
  #markUnits = 0;
  #markBytes = 0;
  #shown: Selection | undefined;
  #binds = new Map<string, string>();
  #labels = new Map<number, string>();
  #failures: number[] = [];

  constructor(options: DocumentLinkOptions) {
    this.#options = options;
  }

  // Whether the program is answering: the widget's own behaviour stands in when it is not.
  get active(): boolean {
    return this.#alive && this.#settled;
  }

  // Compiles the document program and starts its worker. If it cannot start, the widget
  // keeps its own behaviour and says so.
  async start(): Promise<void> {
    const { compiler, source } = this.#options;
    try {
      const compiled = await compileDocument(compiler, source);
      if (!compiled.ok) return this.#giveUp();
      this.#job = { mode: "document", module: compiled.module, compiler };
    } catch {
      return this.#giveUp();
    }
    this.#launch();
  }

  stop(): void {
    this.#stopped = true;
    this.#alive = false;
    this.#options.runner.stop();
  }

  // The widget's text changed. Nothing is sent while an input method is composing.
  changed(group: ChangeGroup = "type"): void {
    // A text over the cap was never loaded; one that fits again is.
    if (this.#alive && !this.#settled && this.#loadTicket === -1 && !this.#composing) return this.#load();
    if (!this.active || this.#composing) return;
    const now = this.#options.view.text();
    const known = this.#known;
    if (now === known) return;
    const edit = wholeEdit(known, editBetween(known, now));
    const from = this.#bytesAt(edit.from);
    const to = from + utf8Length(known, edit.to, edit.from);
    this.#markUnits = edit.from;
    this.#markBytes = from;
    this.#known = now;
    this.#send({
      kind: "Changed",
      base: this.#base,
      from,
      to,
      text: now.slice(edit.from, edit.from + edit.length),
      group,
      time: this.#options.now(),
    });
  }

  // The selection moved. A selection the program already has is not sent again.
  selected(): void {
    if (!this.active || this.#composing) return;
    const selection = this.#options.view.selection();
    if (this.#shown && this.#shown.anchor === selection.anchor && this.#shown.head === selection.head) return;
    this.#sendSelection(selection);
  }

  compositionStart(): void {
    this.#composing = true;
  }

  // One `ime` change for the whole composition, or, if it changed nothing, the selection,
  // which brings back any Doc dropped while composing.
  compositionEnd(): void {
    this.#composing = false;
    if (!this.active) return;
    if (this.#options.view.text() !== this.#known) this.changed("ime");
    else this.#sendSelection(this.#options.view.selection());
  }

  // Sends `chord` to the program and returns true if the program binds it, so the caller
  // should cancel the key's own effect.
  pressed(chord: string): boolean {
    const label = this.#binds.get(chord);
    if (!this.active || this.#composing || label === undefined) return false;
    this.#labels.set(this.#send({ kind: "Pressed", base: this.#base, chord, time: this.#options.now() }), label);
    return true;
  }

  #launch(): void {
    if (!this.#job || this.#stopped || this.#gaveUp) return;
    try {
      this.#options.runner.start(this.#job, {
        onReady: () => this.#ready(),
        onOutput: () => {},
        onDoc: (ticket, doc, binds) => this.#answer(ticket, doc, binds),
        onFailed: () => this.#failed(),
      });
    } catch {
      this.#giveUp();
    }
  }

  #ready(): void {
    if (this.#gaveUp || this.#stopped) return this.#options.runner.stop();
    this.#alive = true;
    this.#load();
  }

  // Hands the program the widget's text. A text over the cap would be refused and then
  // replaced by the program's older one, so it stays the widget's own.
  #bytesAt(units: number): number {
    const start = this.#markUnits <= units ? this.#markUnits : 0;
    return (start === 0 ? 0 : this.#markBytes) + utf8Length(this.#known, units, start);
  }

  #load(): void {
    const text = this.#options.view.text();
    this.#settled = false;
    this.#markUnits = 0;
    this.#markBytes = 0;
    if (text.length * 3 > DOCUMENT_CAP_BYTES && utf8Length(text) > DOCUMENT_CAP_BYTES) {
      this.#sent++;
      this.#loadTicket = -1;
      return;
    }
    this.#known = text;
    this.#loadTicket = this.#send({ kind: "Loaded", text });
  }

  #send(event: HostEvent): number {
    const ticket = ++this.#sent;
    this.#options.runner.input(event, ticket);
    return ticket;
  }

  #sendSelection({ anchor, head }: Selection): void {
    this.#shown = { anchor, head };
    this.#send({ kind: "Selected", base: this.#base, anchor: this.#bytesAt(anchor), head: this.#bytesAt(head) });
  }

  #answer(ticket: number, raw: RawDoc, rawBinds: RawBind[]): void {
    const doc = acceptDoc(raw);
    if (!doc) return this.#failed();
    this.#binds = acceptBinds(rawBinds);
    const label = this.#labels.get(ticket);
    this.#labels.delete(ticket);
    if (label !== undefined) this.#options.view.announce(label);
    if (ticket === this.#loadTicket) return this.#settle(ticket, doc);
    if (!this.#settled || ticket !== this.#sent || this.#composing) return;
    this.#show(doc);
  }

  // The program has the text it was loaded with. What the widget gained meanwhile, and
  // where its caret is, go to the program; the widget's caret is not moved to goat's.
  #settle(ticket: number, doc: AcceptedDoc): void {
    this.#settled = true;
    this.#base = doc.rev;
    this.#shown = { anchor: unitsAt(doc.text, doc.selection.anchor), head: unitsAt(doc.text, doc.selection.head) };
    if (ticket !== this.#sent || this.#composing) return;
    this.changed();
    this.selected();
  }

  // Makes the widget show `doc`, replacing only the stretch between the text they share at
  // each end. The program learns where the caret is from `Selected`, so a Doc made before
  // it heard of a caret the widget has since moved never takes the caret back.
  #show(doc: AcceptedDoc): void {
    const { view, say } = this.#options;
    const now = view.text();
    const selection = view.selection();
    const shown = this.#shown;
    const moved = shown !== undefined && (selection.anchor !== shown.anchor || selection.head !== shown.head);
    if (now !== doc.text) {
      const edit = wholeEdit(now, editBetween(now, doc.text));
      if (now.length * 3 > DOCUMENT_CAP_BYTES && utf8Length(now) > DOCUMENT_CAP_BYTES) say(OVER_CAP);
      this.#known = doc.text;
      if (this.#markUnits > edit.from) this.#markUnits = this.#markBytes = 0;
      this.#base = doc.rev;
      this.#shown = { anchor: unitsAt(doc.text, doc.selection.anchor), head: unitsAt(doc.text, doc.selection.head) };
      return view.apply(edit.from, edit.to, doc.text.slice(edit.from, edit.from + edit.length), this.#shown);
    }
    this.#base = doc.rev;
    if (moved) return this.selected();
    const agrees = this.#bytesAt(selection.anchor) === doc.selection.anchor && this.#bytesAt(selection.head) === doc.selection.head;
    if (agrees) return;
    this.#shown = { anchor: unitsAt(doc.text, doc.selection.anchor), head: unitsAt(doc.text, doc.selection.head) };
    view.apply(selection.anchor, selection.anchor, "", this.#shown);
  }

  // The program died: the widget carries on alone, and the program starts over from the
  // widget's text unless it keeps dying.
  #failed(): void {
    if (this.#stopped) return;
    this.#alive = false;
    this.#settled = false;
    this.#labels.clear();
    this.#options.runner.stop();
    const now = this.#options.now();
    this.#failures = [...this.#failures.filter((at) => now - at < FAILURE_WINDOW_MS), now];
    if (this.#failures.length >= MAX_FAILURES) return this.#giveUp();
    this.#options.say(UNDO_RESET);
    this.#options.after(0, () => this.#launch());
  }

  #giveUp(): void {
    this.#gaveUp = true;
    this.#alive = false;
    this.#settled = false;
    this.#options.say(SHORTCUTS_OFF);
  }
}
