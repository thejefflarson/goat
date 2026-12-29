// The editor surface: a plain <textarea> that types, selects and composes natively, a
// <pre> overlay that paints the same text in colour, and a gutter of line numbers
// (docs/ideas/goat-owned-editor.md, ADR 0047). The textarea is the only element a screen
// reader sees. Undo belongs to the document program while it answers, and to the textarea
// otherwise.
//
// The overlay lies exactly on the textarea because both carry `.code-metrics`, the one
// CSS rule that owns every metric that moves a glyph.

import { type Completions, type Host, type Token, type TokenKind, check, createTokenizer } from "./compile.ts";
import { AsyncCompleter, type CompleterPort, type Question } from "./completer.ts";
import { type ChangeGroup, type DocumentLink, type DocumentView, chordOf, isApple } from "./document.ts";
import type { Formatter, TextEdit } from "./formatter.ts";
import type { TokenSource } from "./highlighter.ts";
import { type LintDiagnostic, lintDiagnostics } from "./lint.ts";
import {
  Grace,
  POPUP_CSS,
  accepted,
  afterAccept,
  announcement,
  arrive,
  ask,
  caretMoved,
  closed,
  outdate,
  placement,
  press,
  tokenClass,
} from "./popup.ts";
import type { Popup } from "./popup.ts";
import { ProblemsView, speakIn } from "./problems-view.ts";
import { groupProblems, stepProblem } from "./problems.ts";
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
// Lines drawn past each end of what shows, so that a short scroll draws nothing new.
const SPARE_LINES = 30;
// The top padding `.code-metrics` puts above the first line.
const PADDING_PX = 8;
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
  margin: 0; padding: ${PADDING_PX}px; border: 0;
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
.goat-gutter > * { box-sizing: content-box; }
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

// Whether a caret at `position` is typing a comment: after its `#`, up to its end.
export function inComment(tokens: Token[], position: number): boolean {
  return tokens.some(({ kind, from, to }) => kind === "comment" && from < position && position <= to);
}

// The text cut into runs by colour and underline, for `tokens` in order that do not
// overlap. The runs always join back into exactly `text`, a trailing newline included,
// so glyphs never depend on the colours. Spans past the end of `text` (colours that arrive after the text shrank) are clipped.
export function overlaySegments(text: string, tokens: Token[], found: LintDiagnostic[]): Segment[] {
  const cuts = new Set([0, text.length]);
  for (const { from, to } of [...tokens, ...found]) {
    cuts.add(Math.min(Math.max(from, 0), text.length));
    cuts.add(Math.min(Math.max(to, 0), text.length));
  }
  const edges = [...cuts].sort((a, b) => a - b);
  const segments: Segment[] = [];
  let next = 0;
  for (let i = 0; i + 1 < edges.length; i++) {
    const [from, to] = [edges[i]!, edges[i + 1]!];
    const covering = found.filter((d) => d.from <= from && to <= d.to);
    const problem = covering.some((d) => d.severity === "error") ? "error" : covering.length > 0 ? "note" : undefined;
    while (next < tokens.length && tokens[next]!.to <= from) next++;
    const covered = tokens[next];
    const token = covered && covered.from <= from && to <= covered.to ? covered.kind : undefined;
    segments.push({ text: text.slice(from, to), ...(token ? { token } : {}), ...(problem ? { problem } : {}) });
  }
  return segments;
}

// The runs cut again into lines, each keeping its line break, so that the lines joined
// are still exactly the text.
export function overlayLines(segments: Segment[]): Segment[][] {
  const lines: Segment[][] = [[]];
  for (const segment of segments) {
    const pieces = segment.text.split("\n");
    pieces.forEach((piece, index) => {
      const broken = index < pieces.length - 1;
      const text = broken ? `${piece}\n` : piece;
      if (text) lines.at(-1)!.push({ ...segment, text });
      if (broken) lines.push([]);
    });
  }
  return lines;
}

// Where two lists of lines differ: `from` lines match at the start and `kept` at the end.
export function changedLines(before: string[], after: string[]): { from: number; kept: number } {
  const limit = Math.min(before.length, after.length);
  let from = 0;
  while (from < limit && before[from] === after[from]) from++;
  let kept = 0;
  while (kept < limit - from && before[before.length - 1 - kept] === after[after.length - 1 - kept]) kept++;
  return { from, kept };
}

// The code-unit offset at which each line starts; line 1 is `[0]`.
export function lineStarts(text: string): number[] {
  const starts = [0];
  for (let i = text.indexOf("\n"); i >= 0; i = text.indexOf("\n", i + 1)) starts.push(i + 1);
  return starts;
}

// The index in `starts` of the line that holds `position`.
export function lineAt(starts: number[], position: number): number {
  let low = 0;
  let high = starts.length - 1;
  while (low < high) {
    const middle = (low + high + 1) >> 1;
    if (starts[middle]! <= position) low = middle;
    else high = middle - 1;
  }
  return low;
}

// Lines `first` up to, not including, `end`, counted from 0.
export interface LineRange {
  first: number;
  end: number;
}

// The lines to draw for a view `height` pixels tall scrolled to `top`, in a text of
// `count` lines: those that show and some either side. `drawn` is returned as it is
// while it still holds all that shows.
export function linesToDraw(top: number, height: number, lineHeight: number, count: number, drawn?: LineRange): LineRange {
  const first = Math.min(Math.max(Math.floor((top - PADDING_PX) / lineHeight), 0), count - 1);
  const end = Math.min(Math.max(Math.ceil((top + height - PADDING_PX) / lineHeight), first + 1), count);
  const room = end - first + 2 * SPARE_LINES;
  if (drawn && drawn.first <= first && end <= drawn.end && drawn.end <= count && drawn.end - drawn.first <= room) return drawn;
  return { first: Math.max(first - SPARE_LINES, 0), end: Math.min(end + SPARE_LINES, count) };
}

// The part of `items`, in order and not overlapping, that reaches into `from..to`,
// moved so that `from` is 0.
function within(items: Token[], from: number, to: number): Token[] {
  let low = 0;
  let high = items.length;
  while (low < high) {
    const middle = (low + high) >> 1;
    if (items[middle]!.to <= from) low = middle + 1;
    else high = middle;
  }
  const found: Token[] = [];
  for (let i = low; i < items.length && items[i]!.from < to; i++) {
    found.push({ ...items[i]!, from: items[i]!.from - from, to: items[i]!.to - from });
  }
  return found;
}

// The runs of the lines in `range` alone, so that the cost of drawing them does not
// grow with the program. `starts` is `lineStarts(text)`.
export function drawnLines(text: string, starts: number[], { first, end }: LineRange, tokens: Token[], found: LintDiagnostic[]): Segment[][] {
  const from = starts[first]!;
  const to = starts[end] ?? text.length;
  const near = found.filter((d) => d.from < to && d.to > from).map((d) => ({ ...d, from: d.from - from, to: d.to - from }));
  const lines = overlayLines(overlaySegments(text.slice(from, to), within(tokens, from, to), near));
  // A cut after a line break leaves the empty start of the line that follows.
  return lines.slice(0, end - first);
}

export interface GutterLine {
  number: number;
  problem: boolean;
}

// One entry per line in `range`; a line whose start holds an error's underline is marked.
export function gutterLines(starts: number[], { first, end }: LineRange, found: LintDiagnostic[]): GutterLine[] {
  const marked = new Set(found.filter((d) => d.severity === "error" && !d.wholeProgram).map((d) => lineAt(starts, d.from)));
  return Array.from({ length: end - first }, (_, i) => ({ number: first + i + 1, problem: marked.has(first + i) }));
}

// `edits` (in document order, not overlapping) applied to `text`.
export function applyEdits(text: string, edits: TextEdit[]): string {
  return edits.reduceRight((acc, { from, to, insert }) => acc.slice(0, from) + insert + acc.slice(to), text);
}

// Where `position` goes once `edits` are applied. A position in the untouched text stays
// with it; one inside a replaced stretch keeps its distance from that stretch's start, as
// far as the replacement reaches.
export function mapThrough(position: number, edits: TextEdit[]): number {
  let shift = 0;
  for (const { from, to, insert } of edits) {
    if (position <= from) break;
    if (position < to) return from + shift + Math.min(position - from, insert.length);
    shift += insert.length - (to - from);
  }
  return position + shift;
}

function element<K extends keyof HTMLElementTagNameMap>(tag: K, className: string): HTMLElementTagNameMap[K] {
  const made = document.createElement(tag);
  made.className = className;
  return made;
}

function lineNode(segments: Segment[]): HTMLElement {
  const line = element("div", "goat-line");
  line.append(...segments.map(segmentNode));
  return line;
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
  // Find in page would otherwise meet every word twice, once in each copy of the text.
  clip.inert = true;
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
  const tokenize = compiler && createTokenizer(compiler, host);
  const colourSource: TokenSource | undefined = tokens ?? (tokenize && { request: tokenize, onTokens: () => () => {} });
  let text = doc;
  let colours: Token[] = [];
  let found: LintDiagnostic[] = [];
  let gutterKey = "";
  let lineKeys: string[] = [];
  let starts = lineStarts(text);
  let drawn: LineRange | undefined;
  let checkTimer: ReturnType<typeof setTimeout> | undefined;
  let popup: Popup = closed;
  // Set while `replace` runs the browser's editing command, which may report one
  // change as several input events.
  let replacing = false;
  input.value = doc;
  input.setSelectionRange(0, 0);
  const problemsView = problems && new ProblemsView(problems, goTo);

  const head = () => (input.selectionDirection === "backward" ? input.selectionStart : input.selectionEnd);

  // What a suggestion would be for now: none without the focus or with a selection.
  function question(): Question | null {
    if (document.activeElement !== input || input.selectionStart !== input.selectionEnd) return null;
    return { source: input.value, caret: input.selectionEnd, host: host() };
  }
  const spawn = () => new Worker(new URL("./complete-worker.js", import.meta.url), { type: "module" }) as unknown as CompleterPort;
  const completer = compiler && new AsyncCompleter(compiler, spawn, question);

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
      closePopup();
    },
    announce: (label) => speakIn(spoken, label),
  };
  const link = documents?.(view);
  const apple = typeof navigator !== "undefined" && isApple(navigator.platform);

  const lineHeight = () => parseFloat(getComputedStyle(input).lineHeight);
  const wanted = () => linesToDraw(input.scrollTop, input.clientHeight, lineHeight(), starts.length, drawn);

  // Of the lines drawn, only those that changed are built and laid out again.
  function paintOverlay(range: LineRange) {
    const lines = drawnLines(text, starts, range, colours, found);
    const keys = lines.map((line) => line.map(({ token = "", problem = "", text }) => `${token}\0${problem}\0${text}`).join("\0"));
    const { from, kept } = changedLines(lineKeys, keys);
    const after = overlay.children[lineKeys.length - kept] ?? null;
    let stale: Element | null = overlay.children[from] ?? null;
    while (stale && stale !== after) {
      const next: Element | null = stale.nextElementSibling;
      stale.remove();
      stale = next;
    }
    const made = document.createDocumentFragment();
    made.append(...lines.slice(from, lines.length - kept).map(lineNode));
    overlay.insertBefore(made, after);
    lineKeys = keys;
  }

  function paintGutter(range: LineRange) {
    const lines = gutterLines(starts, range, found);
    // As wide as the last number, drawn or not.
    const digits = `${String(starts.length).length}ch`;
    const key = `${range.first} ${digits} ${lines.map(({ problem }) => (problem ? "!" : ".")).join("")}`;
    if (key === gutterKey) return;
    gutterKey = key;
    gutterLinesBox.style.minWidth = digits;
    gutterLinesBox.replaceChildren(
      ...lines.map(({ number, problem }) => {
        const line = element("div", problem ? "goat-gutter-line problem-line" : "goat-gutter-line");
        line.dataset.line = String(number);
        line.textContent = String(number);
        return line;
      }),
    );
  }

  // The overlay stops short of the textarea's scrollbars, so it never paints over them.
  // Its first line, and the gutter's, go where the textarea has that line.
  function place() {
    const [right, bottom] = [input.offsetWidth - input.clientWidth, input.offsetHeight - input.clientHeight];
    const { scrollLeft, scrollTop } = input;
    const down = (drawn?.first ?? 0) * lineHeight() - scrollTop;
    clip.style.right = `${right}px`;
    clip.style.bottom = `${bottom}px`;
    overlay.style.transform = `translate(${-scrollLeft}px, ${down}px)`;
    gutterLinesBox.style.transform = `translateY(${down}px)`;
  }

  function paint() {
    drawn = wanted();
    paintOverlay(drawn);
    paintGutter(drawn);
    place();
  }

  // Draws in the same task as the move, so no frame shows a place with no text.
  function syncScroll() {
    if (wanted() === drawn) place();
    else paint();
  }

  // False if the colours are not known yet.
  function requestColours(): boolean {
    const answer = colourSource?.request(text);
    if (answer) colours = answer;
    return Boolean(answer);
  }
  colourSource?.onTokens((fresh) => {
    colours = fresh;
    paint();
  });

  function goTo(position: number) {
    input.focus();
    input.setSelectionRange(position, position);
    const height = lineHeight();
    const top = lineAt(starts, position) * height;
    if (top < input.scrollTop) input.scrollTop = top;
    else if (top + 2 * height > input.scrollTop + input.clientHeight) input.scrollTop = top + 2 * height - input.clientHeight;
    syncScroll();
  }

  // Where the character at `offset` is drawn, read off the overlay, which lies on the
  // textarea: tabs and wide characters are as the browser laid them out. A line that
  // is scrolled too far away to be drawn is drawn for the measurement alone.
  function glyphAt(offset: number): { left: number; top: number } {
    const index = lineAt(starts, offset);
    const { first, end } = drawn!;
    const held = index >= first && index < end;
    const line = held ? overlay.children[index - first]! : lineNode(drawnLines(text, starts, { first: index, end: index + 1 }, colours, found)[0]!);
    if (!held) overlay.append(line);
    const range = document.createRange();
    range.setStart(line, 0);
    const walker = document.createTreeWalker(line, NodeFilter.SHOW_TEXT);
    let left = offset - starts[index]!;
    for (let node = walker.nextNode() as Text | null; node; node = walker.nextNode() as Text | null) {
      if (left <= node.length) {
        range.setEnd(node, left);
        break;
      }
      left -= node.length;
    }
    const box = line.getBoundingClientRect();
    const at = {
      left: box.left + range.getBoundingClientRect().width,
      top: held ? box.top : overlay.getBoundingClientRect().top + PADDING_PX + (index - first) * lineHeight(),
    };
    if (!held) line.remove();
    return at;
  }

  function placePopup() {
    const anchor = { ...glyphAt(popup.from), lineHeight: lineHeight() };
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

  const grace = new Grace(() => {
    if (popover.matches(":popover-open")) popover.hidePopover();
  });

  function show(next: Popup) {
    const before = popup;
    popup = next;
    grace.follow(popup);
    const message = announcement(before, next);
    if (message) speakIn(spoken, message);
    renderPopup(before);
  }

  function closePopup() {
    show(caretMoved(popup, -1, false));
  }

  // An outdated list stays painted for a moment, but no row of it is the textarea's.
  function outdatePopup(changedFrom: number) {
    const next = outdate(popup, text, changedFrom, input.selectionEnd);
    if (!next.stale) return show(next);
    popup = next;
    grace.follow(popup);
    input.removeAttribute("aria-activedescendant");
  }

  function requestCompletion(explicit: boolean) {
    const asked = question();
    if (!asked) return;
    popup = ask(popup);
    const { ticket } = popup;
    const { source, caret } = asked;
    const answer = (found: Completions | null) =>
      show(arrive(popup, { ticket, source, caret, explicit, ready: Boolean(completer), found }));
    // Typing a comment offers nothing, and asking would parse the whole program to say so.
    if (!completer || (!explicit && inComment(colours, caret))) answer(null);
    else completer.ask(asked, answer);
  }

  function acceptActive() {
    const replacement = accepted(popup);
    if (!replacement) return;
    show(afterAccept(popup, replacement));
    const end = replacement.from + replacement.insert.length;
    replace(text.slice(0, replacement.from) + replacement.insert + text.slice(replacement.to), "complete", end, end);
  }

  const renderBar = () => problemsView?.renderBar(text, found, head() ?? 0);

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
      problemsView?.render(text, found);
      renderBar();
    }, delay);
  }

  // Colours may lag an edit; glyphs may not. The old colours and underlines are
  // moved through the edit so they stay on their text until fresh ones arrive.
  function changed() {
    const next = input.value;
    if (next === text) return;
    const edit = editBetween(text, next);
    found = mapDiagnostics(found, edit);
    text = next;
    starts = lineStarts(text);
    outdatePopup(edit.from);
    if (!requestColours()) colours = mapTokens(colours, edit);
    paint();
    renderBar();
    scheduleCheck(CHECK_DELAY_MS);
    listeners.forEach((listener) => listener());
  }

  // Replaces only what differs, through the browser's own editing command so the
  // textarea's undo takes the whole change back in one step, and reports it to the
  // document program as one change. The command needs the focus for the moment it runs.
  function replace(next: string, group: ChangeGroup, anchor: number, at: number) {
    const focused = document.activeElement as HTMLElement | null;
    const edit = editBetween(input.value, next);
    const inserted = next.slice(edit.from, edit.from + edit.length);
    input.focus();
    input.setSelectionRange(edit.from, edit.to);
    replacing = true;
    if (!(inserted ? document.execCommand("insertText", false, inserted) : document.execCommand("delete"))) {
      input.setRangeText(inserted, edit.from, edit.to, "end");
    }
    if (input.value !== next) input.value = next;
    replacing = false;
    changed();
    closePopup();
    link?.changed(group);
    select(anchor, at);
    focused?.focus();
  }

  function select(anchor: number, at: number) {
    input.setSelectionRange(Math.min(anchor, at), Math.max(anchor, at), at < anchor ? "backward" : "forward");
    link?.selected();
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
    const { anchor, head: at } = view.selection();
    replace(applyEdits(before, edits), "format", mapThrough(anchor, edits), mapThrough(at, edits));
    return true;
  }

  // Another program takes the text's place, as one change that undo takes back. The
  // document program keeps that history; without it the textarea's own has to.
  function setText(next: string) {
    if (next === input.value) select(0, 0);
    else if (link?.active) {
      input.value = next;
      changed();
      closePopup();
      link.changed("replace");
      select(0, 0);
    } else replace(next, "replace", 0, 0);
    input.scrollTop = input.scrollLeft = 0;
    syncScroll();
  }

  function step(forward: boolean) {
    const next = stepProblem(groupProblems(found), head() ?? 0, forward);
    if (!next) return;
    goTo(next.problem.error.from);
    if (next.wrapped) problemsView?.announce(next.wrapped);
  }

  input.addEventListener("beforeinput", (event) => {
    const { inputType } = event as InputEvent;
    if ((inputType === "historyUndo" || inputType === "historyRedo") && link?.pressed(inputType === "historyUndo" ? UNDO : REDO)) {
      event.preventDefault();
    }
  });
  input.addEventListener("input", (event) => {
    if (replacing) return;
    // Read before the change can close it: deleting a `.` closes one list and asks for another.
    const open = popup.phase !== "closed";
    changed();
    link?.changed(groupOf((event as InputEvent).inputType));
    const typed = (event as InputEvent).inputType === "insertText";
    if (typed || open) requestCompletion(false);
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
    // Escape also turns away an answer that is still on its way.
    if (event.key === "Escape") popup = ask(popup);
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
  input.addEventListener("blur", closePopup);
  // mousedown, so the textarea keeps its focus; choosing a row accepts it.
  popover.addEventListener("mousedown", (event) => {
    event.preventDefault();
    const row = (event.target as Element).closest<HTMLElement>("[data-index]");
    if (!row || popup.stale) return;
    popup = { ...popup, active: Number(row.dataset.index) };
    acceptActive();
  });
  // mousedown, so the textarea keeps the focus the click would otherwise take.
  gutter.addEventListener("mousedown", (event) => {
    const line = (event.target as Element).closest<HTMLElement>("[data-line]");
    if (!line) return;
    event.preventDefault();
    goTo(starts[Number(line.dataset.line) - 1] ?? 0);
  });

  // The popup goes with the caret when the textarea or the page scrolls, not its own list.
  const follow = (event: Event) => {
    if (popup.phase !== "closed" && !popover.contains(event.target as Node)) placePopup();
  };
  window.addEventListener("scroll", follow, { capture: true, passive: true });
  window.addEventListener("resize", follow);
  new ResizeObserver(syncScroll).observe(input);

  requestColours();
  paint();
  scheduleCheck(0);
  void link?.start();
  return {
    text: () => input.value,
    onChange: (listener) => void listeners.push(listener),
    setText,
    format,
  };
}
