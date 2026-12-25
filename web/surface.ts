// The editor surface behind ?editor=native: a plain <textarea> that types, selects and
// composes natively, a <pre> overlay that paints the same text in colour, and a gutter
// of line numbers (docs/ideas/goat-owned-editor.md, ADR 0047). The textarea is the only
// element a screen reader sees. Undo is still the textarea's own.
//
// The overlay lies exactly on the textarea because both carry `.code-metrics`, the one
// CSS rule that owns every metric that moves a glyph.

import { type Host, type Token, type TokenKind, check, createCompleter, createTokenizer } from "./compile.ts";
import { type ChangeGroup, type DocumentLink, type DocumentView, chordOf, isApple } from "./document.ts";
import type { Formatter, TextEdit } from "./formatter.ts";
import type { TokenSource } from "./highlighter.ts";
import { type LintDiagnostic, lintDiagnostics } from "./lint.ts";
import {
  POPUP_CSS,
  accepted,
  afterAccept,
  announcement,
  arrive,
  ask,
  caretCell,
  caretMoved,
  closed,
  placement,
  press,
  tokenClass,
} from "./popup.ts";
import type { Popup } from "./popup.ts";
import { cleared, diagnosticAt, groupProblems, stepProblem, summary, whereIs } from "./problems.ts";
import type { ProblemsUi } from "./problems.ts";
import { type Edit, editBetween } from "./offsets.ts";

export { type Edit, editBetween };

export interface GoatEditor {
  text(): string;
  setText(text: string): void;
  onChange(listener: () => void): void;
  // Lays the text out in the house style, as one change. False if there was
  // nothing to change or no formatter could answer.
  format(): Promise<boolean>;
}

const CHECK_DELAY_MS = 200;
const ANNOUNCE_GAP_MS = 50;
let popupCount = 0;

export const CODE_METRICS = "code-metrics";

const UNDO = "Mod-z";
const REDO = "Mod-Shift-z";

// Where a change came from, by the input event that reported it.
export function groupOf(inputType: string): ChangeGroup {
  if (inputType === "insertFromPaste" || inputType === "insertFromPasteAsQuotation" || inputType === "insertFromYank") return "paste";
  if (inputType === "insertFromDrop") return "drop";
  return "type";
}

// Every property that decides where a glyph lands lives in the `.code-metrics`
// rule and nowhere else. The line height is an integer so lines never drift by
// a fraction of a pixel against the gutter.
export const SURFACE_CSS = `
.${CODE_METRICS} {
  margin: 0; padding: 8px; border: 0;
  font-family: ui-monospace, Menlo, Consolas, monospace;
  font-size: 14px; font-weight: 400; font-style: normal;
  line-height: 20px; letter-spacing: 0; word-spacing: 0; tab-size: 4;
  white-space: pre; text-indent: 0; text-transform: none; overflow-wrap: normal; word-break: normal;
  font-kerning: none; font-variant-ligatures: none; font-feature-settings: normal;
  -webkit-text-size-adjust: 100%; text-size-adjust: 100%;
}
@media (pointer: coarse) {
  .${CODE_METRICS} { font-size: 16px; line-height: 22px; }
}
.goat-surface {
  display: flex; height: 100%; overflow: hidden;
  color: var(--fg); background: var(--panel);
  outline: 1px solid var(--line); outline-offset: -1px; border-radius: 6px;
}
.goat-surface:focus-within { outline: 2px solid var(--accent); }
.goat-gutter {
  flex: none; min-width: 5ch; overflow: hidden; text-align: right; user-select: none;
  color: var(--tok-comment, #505058);
}
.goat-gutter-line.problem-line { color: var(--error); text-decoration: underline; }
.goat-code { position: relative; flex: 1; min-width: 0; }
.goat-code textarea {
  position: absolute; inset: 0; width: 100%; height: 100%; display: block; resize: none; overflow: auto;
  color: transparent; background: transparent; caret-color: var(--fg); outline: none;
}
.goat-code textarea::selection { background: var(--selection, #c9c9ce); }
.goat-clip { position: absolute; inset: 0; overflow: hidden; pointer-events: none; }
.goat-overlay { min-width: 100%; width: max-content; color: var(--fg); }
.problem-error { text-decoration: underline wavy var(--error); text-underline-offset: 3px; }
.problem-note { text-decoration: underline dotted var(--fg); text-underline-offset: 3px; }
.goat-surface.composing textarea { color: var(--fg); }
.goat-surface.composing .goat-clip { visibility: hidden; }
@media not (forced-colors: active) {
  .tok-keyword { color: var(--tok-keyword, #4a2fb8); }
  .tok-literal { color: var(--tok-literal, #095a80); }
  .tok-number { color: var(--tok-number, #095a80); }
  .tok-string { color: var(--tok-string, #14602b); }
  .tok-comment { color: var(--tok-comment, #505058); }
  .tok-tag { color: var(--tok-tag, #80400a); }
}
@media (forced-colors: active) {
  .goat-code textarea { forced-color-adjust: none; color: CanvasText; caret-color: CanvasText; }
  .goat-overlay { forced-color-adjust: none; color: transparent; }
  .problem-error, .problem-note { text-decoration-color: CanvasText; }
  .goat-gutter { color: CanvasText; }
}
`;

// What the overlay paints for one run of text.
export interface Segment {
  text: string;
  token?: TokenKind;
  problem?: "error" | "note";
}

// Where `position` goes after `edit`. A position inside the replaced text lands at
// its start, or, when `forward`, at the end of what replaced it.
export function mapOffset(position: number, { from, to, length }: Edit, forward: boolean): number {
  if (position < from) return position;
  if (position > to) return position + length - (to - from);
  return forward ? from + length : from;
}

function mapRange<T extends { from: number; to: number }>(item: T, edit: Edit): T | null {
  const from = mapOffset(item.from, edit, true);
  const to = mapOffset(item.to, edit, false);
  return from < to ? { ...item, from, to } : null;
}

export function mapTokens(tokens: Token[], edit: Edit): Token[] {
  return tokens.flatMap((token) => mapRange(token, edit) ?? []);
}

export function mapDiagnostics(found: LintDiagnostic[], edit: Edit): LintDiagnostic[] {
  return found.flatMap((diagnostic) => (diagnostic.wholeProgram ? diagnostic : (mapRange(diagnostic, edit) ?? [])));
}

// The text cut into runs by colour and underline. The runs always join back into
// exactly `text`, a trailing newline included, so glyphs never depend on the colours.
// Spans past the end of `text` (colours that arrive after the text shrank) are clipped.
export function overlaySegments(text: string, tokens: Token[], found: LintDiagnostic[]): Segment[] {
  const cuts = new Set([0, text.length]);
  for (const { from, to } of [...tokens, ...found]) {
    cuts.add(Math.min(Math.max(from, 0), text.length));
    cuts.add(Math.min(Math.max(to, 0), text.length));
  }
  const edges = [...cuts].sort((a, b) => a - b);
  const segments: Segment[] = [];
  for (let i = 0; i + 1 < edges.length; i++) {
    const [from, to] = [edges[i]!, edges[i + 1]!];
    const covering = found.filter((d) => d.from <= from && to <= d.to);
    const problem = covering.some((d) => d.severity === "error") ? "error" : covering.length > 0 ? "note" : undefined;
    const token = tokens.find((t) => t.from <= from && to <= t.to)?.kind;
    segments.push({ text: text.slice(from, to), ...(token ? { token } : {}), ...(problem ? { problem } : {}) });
  }
  return segments;
}

// The code-unit offset at which each line starts; line 1 is `[0]`.
export function lineStarts(text: string): number[] {
  const starts = [0];
  for (let i = text.indexOf("\n"); i >= 0; i = text.indexOf("\n", i + 1)) starts.push(i + 1);
  return starts;
}

export interface GutterLine {
  number: number;
  problem: boolean;
}

// One entry per line; a line whose start holds an error's underline is marked.
export function gutterLines(text: string, found: LintDiagnostic[]): GutterLine[] {
  const starts = lineStarts(text);
  const lineOf = (position: number) => starts.filter((start) => start <= position).length - 1;
  const marked = new Set(found.filter((d) => d.severity === "error" && !d.wholeProgram).map((d) => lineOf(d.from)));
  return starts.map((_, index) => ({ number: index + 1, problem: marked.has(index) }));
}

// `edits` (in document order, not overlapping) applied to `text`.
export function applyEdits(text: string, edits: TextEdit[]): string {
  return edits.reduceRight((acc, { from, to, insert }) => acc.slice(0, from) + insert + acc.slice(to), text);
}

function element<K extends keyof HTMLElementTagNameMap>(tag: K, className: string): HTMLElementTagNameMap[K] {
  const made = document.createElement(tag);
  made.className = className;
  return made;
}

function segmentNode({ text, token, problem }: Segment): Node {
  const classes = [token && `tok-${token}`, problem && `problem-${problem}`].filter(Boolean).join(" ");
  if (!classes) return document.createTextNode(text);
  const span = element("span", classes);
  span.textContent = text;
  return span;
}

// Without `compiler` the surface still edits; it just neither colours, checks nor reports problems.
// `host` names the vocabulary colours and checks use, asked each time.
// `tokens` replaces the built-in tokenizer as the source of the colours.
// `formatter` answers the Format command and its shortcut, Shift-Alt-F.
// `problems` names the page's elements for the problems list; the textarea's
// `aria-describedby` points at its bar.
// `documents` connects the textarea to the document program: it is given the surface's
// view of the widget and returns the link, which the surface then starts. Without it undo
// and the editing keys are the textarea's own.
export function mountSurface(
  parent: HTMLElement,
  doc: string,
  compiler?: WebAssembly.Module,
  host: () => Host = () => "turtle",
  tokens?: TokenSource,
  formatter?: Formatter,
  problems?: ProblemsUi,
  documents?: (view: DocumentView) => DocumentLink,
): GoatEditor {
  if (!document.getElementById("goat-surface-css")) {
    const style = document.createElement("style");
    style.id = "goat-surface-css";
    style.textContent = SURFACE_CSS + POPUP_CSS;
    document.head.append(style);
  }

  const root = element("div", "goat-surface");
  const gutter = element("div", "goat-gutter");
  const gutterLinesBox = element("div", CODE_METRICS);
  const code = element("div", "goat-code");
  const clip = element("div", "goat-clip");
  const overlay = element("pre", `goat-overlay ${CODE_METRICS}`);
  const input = element("textarea", CODE_METRICS);
  const list = element("ul", "goat-options");
  const note = element("p", "goat-popup-note");
  const popover = element("div", "goat-popup");
  const spoken = element("div", "goat-visually-hidden");
  const listId = `goat-options-${++popupCount}`;
  gutter.setAttribute("aria-hidden", "true");
  clip.setAttribute("aria-hidden", "true");
  input.wrap = "off";
  input.spellcheck = false;
  input.setAttribute("aria-label", "goat code");
  input.setAttribute("autocorrect", "off");
  input.setAttribute("autocapitalize", "off");
  input.setAttribute("autocomplete", "off");
  if (problems?.bar.id) input.setAttribute("aria-describedby", problems.bar.id);
  // The popup is a listbox the textarea points at, not a combobox: the textarea keeps its own role.
  input.setAttribute("aria-autocomplete", "list");
  input.setAttribute("aria-controls", listId);
  list.id = listId;
  list.setAttribute("role", "listbox");
  list.setAttribute("aria-label", "suggestions");
  popover.popover = "manual";
  popover.append(list, note);
  spoken.setAttribute("aria-live", "polite");
  gutter.append(gutterLinesBox);
  clip.append(overlay);
  code.append(input, clip);
  root.append(gutter, code, popover, spoken);
  parent.append(root);

  const listeners: Array<() => void> = [];
  const completer = compiler && createCompleter(compiler, host);
  const tokenize = compiler && createTokenizer(compiler, host);
  const colourSource: TokenSource | undefined = tokens ?? (tokenize && { request: tokenize, onTokens: () => () => {} });
  let text = doc;
  let colours: Token[] = [];
  let found: LintDiagnostic[] = [];
  let gutterKey = "";
  let checkTimer: ReturnType<typeof setTimeout> | undefined;
  let shownCount = 0;
  let shownSummary = "";
  let popup: Popup = closed;
  let probe: HTMLElement | undefined;
  let nextGroup: ChangeGroup | undefined;
  input.value = doc;

  const head = () => (input.selectionDirection === "backward" ? input.selectionStart : input.selectionEnd);

  const view: DocumentView = {
    text: () => input.value,
    selection: () => {
      const backward = input.selectionDirection === "backward";
      return backward
        ? { anchor: input.selectionEnd, head: input.selectionStart }
        : { anchor: input.selectionStart, head: input.selectionEnd };
    },
    apply: (from, to, insert, { anchor, head: at }) => {
      input.setRangeText(insert, from, to, "preserve");
      input.setSelectionRange(Math.min(anchor, at), Math.max(anchor, at), at < anchor ? "backward" : "forward");
      changed();
    },
    announce: (label) => speak(label),
  };
  const link = documents?.(view);
  const apple = typeof navigator !== "undefined" && isApple(navigator.platform);

  function paint() {
    overlay.replaceChildren(...overlaySegments(text, colours, found).map(segmentNode));
    const lines = gutterLines(text, found);
    const key = lines.map(({ problem }) => (problem ? "!" : ".")).join("");
    if (key === gutterKey) return;
    gutterKey = key;
    gutterLinesBox.replaceChildren(
      ...lines.map(({ number, problem }) => {
        const line = element("div", problem ? "goat-gutter-line problem-line" : "goat-gutter-line");
        line.dataset.line = String(number);
        line.textContent = String(number);
        return line;
      }),
    );
  }

  function syncScroll() {
    overlay.style.transform = `translate(${-input.scrollLeft}px, ${-input.scrollTop}px)`;
    gutterLinesBox.style.transform = `translateY(${-input.scrollTop}px)`;
    if (popup.phase !== "closed") placePopup();
  }

  function requestColours() {
    const answer = colourSource?.request(text);
    if (answer) colours = answer;
  }
  colourSource?.onTokens((fresh) => {
    colours = fresh;
    paint();
  });

  function announce(message: string) {
    if (!problems) return;
    problems.announce.textContent = "";
    setTimeout(() => (problems.announce.textContent = message), ANNOUNCE_GAP_MS);
  }

  function goTo(position: number) {
    input.focus();
    input.setSelectionRange(position, position);
    const lineHeight = parseFloat(getComputedStyle(input).lineHeight);
    const top = (text.slice(0, position).split("\n").length - 1) * lineHeight;
    if (top < input.scrollTop) input.scrollTop = top;
    else if (top + 2 * lineHeight > input.scrollTop + input.clientHeight) input.scrollTop = top + 2 * lineHeight - input.clientHeight;
    syncScroll();
  }

  function speak(message: string) {
    spoken.textContent = "";
    setTimeout(() => (spoken.textContent = message), ANNOUNCE_GAP_MS);
  }

  // The width of one glyph, measured on a probe that carries the surface's own metrics.
  function glyphWidth(): number {
    if (!probe) {
      probe = element("pre", `${CODE_METRICS} goat-probe`);
      probe.setAttribute("aria-hidden", "true");
      probe.style.cssText = "position: absolute; visibility: hidden; padding: 0; width: auto;";
      probe.textContent = "0".repeat(16);
      root.append(probe);
    }
    return probe.getBoundingClientRect().width / 16;
  }

  function placePopup() {
    const style = getComputedStyle(input);
    const box = input.getBoundingClientRect();
    const { line, column } = caretCell(text, popup.from, parseFloat(style.tabSize) || 4);
    const lineHeight = parseFloat(style.lineHeight);
    const anchor = {
      left: box.left + parseFloat(style.paddingLeft) + column * glyphWidth() - input.scrollLeft,
      top: box.top + parseFloat(style.paddingTop) + line * lineHeight - input.scrollTop,
      lineHeight,
    };
    const size = { width: popover.offsetWidth, height: popover.offsetHeight };
    const at = placement(anchor, size, { width: document.documentElement.clientWidth, height: window.innerHeight });
    popover.style.left = `${at.left}px`;
    popover.style.top = `${at.top}px`;
  }

  function optionNode(label: string, detail: string, kind: Parameters<typeof tokenClass>[0], index: number): HTMLElement {
    const option = element("li", "goat-option");
    option.id = `${listId}-${index}`;
    option.setAttribute("role", "option");
    option.dataset.index = String(index);
    const name = element("span", ["goat-option-label", tokenClass(kind)].filter(Boolean).join(" "));
    name.textContent = label;
    const extra = element("span", "goat-option-detail");
    extra.textContent = detail;
    option.append(name, extra);
    return option;
  }

  function renderPopup(before: Popup) {
    const listed = popup.phase === "list";
    if (popup.phase === "closed") {
      input.removeAttribute("aria-activedescendant");
      if (popover.matches(":popover-open")) popover.hidePopover();
      return;
    }
    list.hidden = !listed;
    note.hidden = listed;
    note.textContent = popup.note;
    if (listed) {
      if (popup.options !== before.options) {
        list.replaceChildren(...popup.options.map(({ label, detail, kind }, index) => optionNode(label, detail, kind, index)));
      }
      for (const option of list.children) option.setAttribute("aria-selected", String(option.id === `${listId}-${popup.active}`));
      input.setAttribute("aria-activedescendant", `${listId}-${popup.active}`);
    } else {
      input.removeAttribute("aria-activedescendant");
    }
    if (!popover.matches(":popover-open")) popover.showPopover();
    placePopup();
    list.children[popup.active]?.scrollIntoView({ block: "nearest" });
  }

  function show(next: Popup) {
    const before = popup;
    popup = next;
    const message = announcement(before, next);
    if (message) speak(message);
    renderPopup(before);
  }

  function requestCompletion(explicit: boolean) {
    if (input.selectionStart !== input.selectionEnd) return;
    const caret = input.selectionEnd;
    const asked = ask(popup);
    const found = completer?.(input.value, caret) ?? null;
    show(arrive(asked, { ticket: asked.ticket, source: input.value, caret, explicit, ready: Boolean(completer), found }));
  }

  function acceptActive() {
    const replacement = accepted(popup);
    if (!replacement) return;
    show(afterAccept(popup, replacement));
    replace(text.slice(0, replacement.from) + replacement.insert + text.slice(replacement.to), "complete");
    const end = replacement.from + replacement.insert.length;
    input.setSelectionRange(end, end);
  }

  function entry(diagnostic: LintDiagnostic): HTMLLIElement {
    const { from, message, wholeProgram } = diagnostic;
    const item = document.createElement("li");
    const where = document.createElement(wholeProgram ? "span" : "button");
    where.textContent = whereIs(text, diagnostic);
    if (!wholeProgram) {
      where.setAttribute("type", "button");
      where.addEventListener("click", () => goTo(from));
    }
    const words = document.createElement("span");
    words.textContent = `${wholeProgram ? ":" : ""} ${message}`;
    item.append(where, words);
    return item;
  }

  function renderBar() {
    if (!problems) return;
    const at = diagnosticAt(groupProblems(found), head() ?? 0);
    problems.bar.textContent = at ? `${whereIs(text, at)}: ${at.message}` : "";
  }

  // The summary is written only when it changes, so the live region stays quiet
  // while a kid types and the checker keeps finding the same thing.
  function renderProblems() {
    if (!problems) return;
    const grouped = groupProblems(found);
    problems.list.replaceChildren(
      ...grouped.map(({ error, notes }) => {
        const item = entry(error);
        if (notes.length > 0) {
          const nested = document.createElement("ul");
          nested.append(...notes.map(entry));
          item.append(nested);
        }
        return item;
      }),
    );
    const said = summary(grouped);
    if (said !== shownSummary) {
      problems.summary.textContent = said;
      const message = cleared(shownCount, grouped.length);
      if (message) announce(message);
    }
    shownSummary = said;
    shownCount = grouped.length;
  }

  function scheduleCheck(delay: number) {
    if (!compiler) return;
    clearTimeout(checkTimer);
    checkTimer = setTimeout(async () => {
      const checked = text;
      let result: LintDiagnostic[];
      try {
        result = lintDiagnostics(await check(compiler, checked, host()), checked.length);
      } catch {
        result = [];
      }
      if (text !== checked) return;
      found = result;
      paint();
      renderProblems();
      renderBar();
    }, delay);
  }

  // Colours may lag an edit; glyphs may not. The old colours and underlines are
  // moved through the edit so they stay on their text until fresh ones arrive.
  function changed() {
    const next = input.value;
    if (next === text) return;
    const edit = editBetween(text, next);
    colours = mapTokens(colours, edit);
    found = mapDiagnostics(found, edit);
    text = next;
    requestColours();
    paint();
    syncScroll();
    renderBar();
    scheduleCheck(CHECK_DELAY_MS);
    listeners.forEach((listener) => listener());
  }

  // Replaces only what differs, through the browser's own editing command so the
  // textarea's undo takes the whole change back in one step.
  function replace(next: string, group: ChangeGroup) {
    const edit = editBetween(input.value, next);
    const inserted = next.slice(edit.from, edit.from + edit.length);
    input.focus();
    input.setSelectionRange(edit.from, edit.to);
    nextGroup = group;
    if (!(inserted ? document.execCommand("insertText", false, inserted) : document.execCommand("delete"))) {
      input.setRangeText(inserted, edit.from, edit.to, "end");
    }
    if (input.value !== next) input.value = next;
    nextGroup = undefined;
    changed();
    link?.changed(group);
  }

  async function format(): Promise<boolean> {
    if (!formatter) return false;
    const before = input.value;
    let edits: TextEdit[];
    try {
      edits = await formatter.format(before);
    } catch {
      return false;
    }
    if (edits.length === 0 || input.value !== before) return false;
    replace(applyEdits(before, edits), "format");
    return true;
  }

  function step(forward: boolean) {
    const next = stepProblem(groupProblems(found), head() ?? 0, forward);
    if (!next) return;
    goTo(next.problem.error.from);
    if (next.wrapped) announce(next.wrapped);
  }

  input.addEventListener("beforeinput", (event) => {
    const { inputType } = event as InputEvent;
    if ((inputType === "historyUndo" || inputType === "historyRedo") && link?.pressed(inputType === "historyUndo" ? UNDO : REDO)) {
      event.preventDefault();
    }
  });
  input.addEventListener("input", (event) => {
    changed();
    link?.changed(nextGroup ?? groupOf((event as InputEvent).inputType));
    const typed = (event as InputEvent).inputType === "insertText";
    if (typed || popup.phase !== "closed") requestCompletion(false);
  });
  input.addEventListener("scroll", syncScroll);
  input.addEventListener("compositionstart", () => {
    root.classList.add("composing");
    link?.compositionStart();
  });
  input.addEventListener("compositionend", () => {
    root.classList.remove("composing");
    changed();
    link?.compositionEnd();
  });
  input.addEventListener("keydown", (event) => {
    const plain = !event.ctrlKey && !event.metaKey && !event.altKey && !event.isComposing;
    const pressed = plain ? press(popup, event.key) : undefined;
    if (pressed?.handled) {
      event.preventDefault();
      if (pressed.accept) acceptActive();
      else show(pressed.popup);
    } else if ((event.ctrlKey && event.code === "Space") || (event.altKey && event.code === "Backquote")) {
      event.preventDefault();
      requestCompletion(true);
    } else if (event.key === "F8") {
      event.preventDefault();
      step(!event.shiftKey);
    } else if (formatter && event.shiftKey && event.altKey && event.code === "KeyF") {
      event.preventDefault();
      void format();
    } else if (link && !event.isComposing) {
      const chord = chordOf(event, apple);
      if (chord !== undefined && link.pressed(chord)) event.preventDefault();
    }
  });
  document.addEventListener("selectionchange", () => {
    if (document.activeElement !== input) return;
    link?.selected();
    renderBar();
    const moved = caretMoved(popup, input.selectionEnd, input.selectionStart === input.selectionEnd);
    if (moved !== popup) show(moved);
  });
  input.addEventListener("blur", () => show(caretMoved(popup, -1, false)));
  // mousedown, so the textarea keeps its focus; choosing a row accepts it.
  popover.addEventListener("mousedown", (event) => {
    event.preventDefault();
    const row = (event.target as Element).closest<HTMLElement>("[data-index]");
    if (!row) return;
    popup = { ...popup, active: Number(row.dataset.index) };
    acceptActive();
  });
  // mousedown, so the textarea keeps the focus the click would otherwise take.
  gutter.addEventListener("mousedown", (event) => {
    const line = (event.target as Element).closest<HTMLElement>("[data-line]");
    if (!line) return;
    event.preventDefault();
    goTo(lineStarts(text)[Number(line.dataset.line) - 1] ?? 0);
  });

  requestColours();
  paint();
  scheduleCheck(0);
  void link?.start();
  return {
    text: () => input.value,
    onChange: (listener) => void listeners.push(listener),
    setText: (next) => {
      input.value = next;
      changed();
      link?.loaded();
    },
    format,
  };
}
