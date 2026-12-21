import assert from "node:assert/strict";
import test from "node:test";
import {
  DOCUMENT_CAP_BYTES,
  DocumentLink,
  type DocumentRunner,
  FAILURE_WINDOW_MS,
  OVER_CAP,
  SHORTCUTS_OFF,
  UNDO_RESET,
  acceptBinds,
  acceptDoc,
  chordOf,
  unitsAt,
  utf8Length,
  wholeEdit,
} from "./document.ts";
import { FakeView, compiler, documentSource as source } from "./document.fixture.ts";
import type { Job, RunSink } from "./supervisor.ts";
import type { HostEvent, RawBind, RawDoc } from "./scene.ts";


class FakeRunner implements DocumentRunner {
  sink!: RunSink;
  starts = 0;
  stops = 0;
  sent: Array<{ event: HostEvent; ticket: number | undefined }> = [];
  start(_job: Job, sink: RunSink) {
    this.starts++;
    this.sink = sink;
  }
  stop() {
    this.stops++;
  }
  input(event: HostEvent, ticket?: number) {
    this.sent.push({ event, ticket });
  }
  last() {
    return this.sent.at(-1)!;
  }
}

const doc = (rev: number, text: string, anchor = 0, head = anchor): RawDoc => ({
  rev,
  text,
  anchor,
  head,
  canUndo: false,
  canRedo: false,
});

const BINDS: RawBind[] = [
  { chord: "Mod-z", label: "Undo" },
  { chord: "Mod-Shift-z", label: "Redo" },
  { chord: "Enter", label: "New line" },
];

function link(text = "") {
  const runner = new FakeRunner();
  const view = new FakeView(text);
  const said: string[] = [];
  const later: Array<() => void> = [];
  let clock = 0;
  const made = new DocumentLink({
    compiler,
    source,
    runner,
    view,
    say: (message) => said.push(message),
    now: () => clock,
    after: (_ms, run) => later.push(run),
  });
  return {
    made,
    runner,
    view,
    said,
    later,
    at: (ms: number) => void (clock = ms),
    // Starts the worker and has it answer `Loaded` with the same text.
    async open(rev = 1) {
      await made.start();
      runner.sink.onReady!();
      reply(rev);
    },
    reply: (...args: Parameters<typeof reply>) => reply(...args),
  };
  function reply(rev: number, answered = runner.last().ticket!, raw?: RawDoc) {
    runner.sink.onDoc!(answered, raw ?? doc(rev, runner.last().event.kind === "Loaded" ? (runner.last().event as { text: string }).text : view.value), BINDS);
  }
}

test("starting loads the widget's text, and nothing else is sent until the program has it", async () => {
  const l = link("héllo");
  await l.made.start();
  assert.equal(l.runner.starts, 1);
  assert.equal(l.made.active, false);
  l.runner.sink.onReady!();
  assert.deepEqual(l.runner.sent.map((s) => s.event), [{ kind: "Loaded", text: "héllo" }]);
  l.view.type(5, "!");
  l.made.changed();
  assert.equal(l.runner.sent.length, 1, "a change before the program is ready waits");
  l.reply(1);
  assert.equal(l.made.active, true);
  assert.deepEqual(l.runner.sent[1]!.event, { kind: "Changed", base: 1, from: 6, to: 6, text: "!", group: "type", time: 0 });
  assert.equal(l.view.applied.length, 0, "a Doc that matches the widget changes nothing");
});

test("a change is reported in bytes against the last revision shown, with its group", async () => {
  const l = link("a😀b");
  await l.open(4);
  l.at(250);
  l.view.type(3, "é", 1);
  l.made.changed("paste");
  assert.deepEqual(l.runner.last().event, { kind: "Changed", base: 4, from: 5, to: 6, text: "é", group: "paste", time: 250 });
});

test("a Doc is applied only when it answers the last event, and only the stretch that differs", async () => {
  const l = link("let a = 1");
  await l.open(1);
  l.view.type(9, "2");
  l.made.changed();
  const first = l.runner.last().ticket!;
  l.view.type(10, "3");
  l.made.changed();
  const second = l.runner.last().ticket!;
  l.runner.sink.onDoc!(first, doc(2, "let a = 12", 10), BINDS);
  assert.equal(l.view.applied.length, 0, "an answer to an earlier event never overwrites later typing");
  assert.equal(l.view.value, "let a = 123");
  l.runner.sink.onDoc!(second, doc(3, "let b = 123", 11), BINDS);
  assert.deepEqual(l.view.applied, [{ from: 4, to: 5, insert: "b", selection: { anchor: 11, head: 11 } }]);
  l.view.type(11, "4");
  l.made.changed();
  assert.equal((l.runner.last().event as { base: number }).base, 3);
});

test("a Doc that took an earlier revision unshown leaves the base where the widget last saw it", async () => {
  const l = link("ab");
  await l.open(1);
  l.view.type(2, "c");
  l.made.changed();
  const typed = l.runner.last().ticket!;
  l.view.type(3, "d");
  l.made.changed();
  l.runner.sink.onDoc!(typed, doc(2, "abc", 3), BINDS);
  l.view.type(4, "e");
  l.made.changed();
  assert.equal((l.runner.last().event as { base: number }).base, 1);
});

test("nothing crosses while composing, and one ime change follows the composition", async () => {
  const l = link("ab");
  await l.open(1);
  l.made.pressed("Enter");
  const pressed = l.runner.last().ticket!;
  l.made.compositionStart();
  for (const text of ["abあ", "abあい", "abあいう"]) {
    l.view.value = text;
    l.made.changed();
    l.made.selected();
  }
  assert.equal(l.runner.sent.length, 2, "only the Loaded and the press");
  l.runner.sink.onDoc!(pressed, doc(5, "something else"), BINDS);
  assert.equal(l.view.applied.length, 0, "a Doc is not applied into a composition");
  l.made.compositionEnd();
  assert.equal(l.runner.sent.length, 3);
  assert.deepEqual(l.runner.last().event, {
    kind: "Changed",
    base: 1,
    from: 2,
    to: 2,
    text: "あいう",
    group: "ime",
    time: 0,
  });
});

test("a composition that changed nothing still asks the program, to bring back a dropped Doc", async () => {
  const l = link("ab");
  await l.open(1);
  l.made.compositionStart();
  l.made.compositionEnd();
  assert.equal(l.runner.last().event.kind, "Selected");
});

test("a bound chord is sent as Pressed and its label is announced when the program answers", async () => {
  const l = link("ab");
  await l.open(1);
  assert.equal(l.made.pressed("Mod-z"), true);
  assert.deepEqual(l.runner.last().event, { kind: "Pressed", base: 1, chord: "Mod-z", time: 0 });
  assert.deepEqual(l.view.announced, []);
  l.runner.sink.onDoc!(l.runner.last().ticket!, doc(2, "a", 1), BINDS);
  assert.deepEqual(l.view.announced, ["Undo"]);
  assert.equal(l.view.value, "a");
  assert.equal(l.made.pressed("Mod-q"), false, "a chord the program does not bind is not intercepted");
  assert.equal(l.runner.sent.length, 2);
});

test("history events are cancelled only while the program answers", async () => {
  const l = link("ab");
  assert.equal(l.made.pressed("Mod-z"), false, "before the program is ready the widget undoes natively");
  await l.open(1);
  assert.equal(l.made.pressed("Mod-z"), true);
  l.runner.sink.onFailed("trap");
  assert.equal(l.made.pressed("Mod-z"), false, "after it dies the widget undoes natively");
});

test("the selection is sent once, and not again when it matches what the program has", async () => {
  const l = link("abc");
  await l.open(1);
  l.view.anchor = 1;
  l.view.head = 2;
  l.made.selected();
  l.made.selected();
  assert.deepEqual(l.runner.sent.slice(1).map((s) => s.event), [{ kind: "Selected", base: 1, anchor: 1, head: 2 }]);
});

test("a Doc moves the selection to the program's, as bytes become code units", async () => {
  const l = link("😀x");
  await l.open(1);
  l.made.pressed("Enter");
  l.runner.sink.onDoc!(l.runner.last().ticket!, doc(2, "😀x", 4, 5), BINDS);
  assert.deepEqual(l.view.applied, [{ from: 0, to: 0, insert: "", selection: { anchor: 2, head: 3 } }]);
});

test("a Doc made before the program heard of the widget's caret never takes the caret back", async () => {
  const l = link("ab");
  await l.open(1);
  l.view.type(2, "c");
  l.made.changed();
  l.runner.sink.onDoc!(l.runner.last().ticket!, doc(2, "abc", 0), BINDS);
  assert.equal(l.view.applied.length, 0);
  assert.deepEqual(l.view.selection(), { anchor: 3, head: 3 });
  assert.deepEqual(l.runner.last().event, { kind: "Selected", base: 2, anchor: 3, head: 3 });
});

test("a program that dies leaves the widget alone, says so, and restarts from the widget's text", async () => {
  const l = link("abc");
  await l.open(1);
  l.view.type(3, "d");
  l.made.changed();
  l.runner.sink.onFailed("your program stopped: trap");
  assert.deepEqual(l.said, [UNDO_RESET]);
  assert.equal(l.made.active, false);
  assert.equal(l.runner.stops, 1);
  l.view.type(4, "ef");
  l.made.changed();
  assert.equal(l.runner.sent.length, 2, "a dead program is sent nothing");
  assert.equal(l.later.length, 1);
  l.later.shift()!();
  assert.equal(l.runner.starts, 2);
  l.runner.sink.onReady!();
  assert.deepEqual(l.runner.last().event, { kind: "Loaded", text: "abcdef" });
  l.runner.sink.onDoc!(l.runner.last().ticket!, doc(1, "abcdef"), BINDS);
  assert.equal(l.view.value, "abcdef");
  assert.equal(l.made.active, true);
});

test("three failures within a minute turn the shortcuts off and stop restarting", async () => {
  const l = link("abc");
  await l.open(1);
  for (const [at, expected] of [[0, UNDO_RESET], [10_000, UNDO_RESET], [20_000, SHORTCUTS_OFF]] as const) {
    l.at(at);
    l.runner.sink.onFailed("stuck");
    assert.equal(l.said.at(-1), expected);
    if (expected === UNDO_RESET) {
      l.later.shift()!();
      l.runner.sink.onReady!();
      l.reply(1);
    }
  }
  assert.equal(l.later.length, 0, "no restart is scheduled");
  assert.equal(l.runner.starts, 3);
  const sent = l.runner.sent.length;
  l.runner.sink.onReady!();
  assert.equal(l.made.active, false, "a worker that starts after giving up is not used");
  assert.equal(l.runner.sent.length, sent);
});

test("failures more than a minute apart each restart", async () => {
  const l = link("abc");
  await l.open(1);
  for (let i = 0; i < 4; i++) {
    l.at(i * (FAILURE_WINDOW_MS + 1));
    l.runner.sink.onFailed("trap");
    assert.equal(l.said.at(-1), UNDO_RESET);
    l.later.shift()!();
    l.runner.sink.onReady!();
    l.reply(1);
  }
  assert.equal(l.made.active, true);
});

test("a malformed Doc counts as the program failing", async () => {
  const l = link("abc");
  await l.open(1);
  l.view.type(3, "d");
  l.made.changed();
  l.runner.sink.onDoc!(l.runner.last().ticket!, { rev: -1, text: "x", anchor: 0, head: 0 } as RawDoc, BINDS);
  assert.deepEqual(l.said, [UNDO_RESET]);
  assert.equal(l.view.value, "abcd");
});

test("a change that took the text past the cap is taken back and said so", async () => {
  const big = "a".repeat(DOCUMENT_CAP_BYTES);
  const l = link(big);
  await l.open(1);
  l.view.type(5, "b");
  l.made.changed();
  l.runner.sink.onDoc!(l.runner.last().ticket!, doc(1, big, 5), BINDS);
  assert.deepEqual(l.said, [OVER_CAP]);
  assert.equal(l.view.value, big);
});

test("a text over the cap is never handed to the program, which would refuse it and show an older one", async () => {
  const l = link("a".repeat(DOCUMENT_CAP_BYTES + 1));
  await l.made.start();
  l.runner.sink.onReady!();
  assert.equal(l.made.active, false);
  assert.equal(l.runner.sent.length, 0);
  l.view.value = "small";
  l.made.loaded();
  assert.deepEqual(l.runner.last().event, { kind: "Loaded", text: "small" });
});

test("choosing another text loads it, and typing before its answer is sent after", async () => {
  const l = link("one");
  await l.open(1);
  l.view.value = "two";
  l.made.loaded();
  assert.deepEqual(l.runner.last().event, { kind: "Loaded", text: "two" });
  const loadTicket = l.runner.last().ticket!;
  l.view.type(3, "!");
  l.made.changed();
  assert.equal(l.runner.last().event.kind, "Loaded", "the program has not answered yet");
  l.runner.sink.onDoc!(loadTicket, doc(7, "two"), BINDS);
  assert.deepEqual(l.runner.sent.at(-2)!.event, { kind: "Changed", base: 7, from: 3, to: 3, text: "!", group: "type", time: 0 });
  assert.equal(l.view.value, "two!", "the Loaded answer never overwrites what was typed meanwhile");
});

test("the widget's caret goes to the program after a load, and the program's does not move it", async () => {
  const l = link("abc");
  l.view.anchor = l.view.head = 2;
  await l.open(1);
  assert.deepEqual(l.runner.last().event, { kind: "Selected", base: 1, anchor: 2, head: 2 });
  assert.equal(l.view.applied.length, 0);
});

test("utf8Length and unitsAt count bytes as TextEncoder does", () => {
  const text = "aéあ\u{1f600}z";
  const bytes = new TextEncoder().encode(text).length;
  assert.equal(utf8Length(text), bytes);
  assert.equal(utf8Length(text, 1), 1);
  assert.equal(utf8Length(text, 2), 3);
  assert.equal(utf8Length(text, 3), 6);
  assert.equal(utf8Length(text, 5), 10);
  assert.equal(utf8Length("\ud800"), 3);
  for (let i = 0; i <= text.length; i += 1) {
    if (i === 4) continue;
    assert.equal(unitsAt(text, utf8Length(text, i)), i);
  }
  assert.equal(unitsAt(text, 4), 3, "a position inside a character moves to its end");
  assert.equal(unitsAt(text, 999), text.length);
});

test("a Doc is checked before the page uses it", () => {
  assert.deepEqual(acceptDoc(doc(2, "héy", 3, 99)), { rev: 2, text: "héy", selection: { anchor: 3, head: 99 } });
  for (const bad of [null, 7, { ...doc(1, "x"), rev: 1.5 }, { ...doc(1, "x"), text: 5 }, { ...doc(1, "x"), anchor: -1 }, { rev: 1 }]) {
    assert.equal(acceptDoc(bad), null, JSON.stringify(bad));
  }
  const binds = acceptBinds([...BINDS, null, { chord: "", label: "x" }, { chord: "a", label: "x".repeat(500) }, { chord: 5, label: "x" }, "no"]);
  assert.deepEqual([...binds], [["Mod-z", "Undo"], ["Mod-Shift-z", "Redo"], ["Enter", "New line"]]);
  assert.equal(acceptBinds("nope").size, 0);
});

const key = (init: Partial<Parameters<typeof chordOf>[0]>) => ({
  key: "",
  code: "",
  ctrlKey: false,
  metaKey: false,
  altKey: false,
  shiftKey: false,
  ...init,
});

test("a key press becomes the document vocabulary's chord, and only Enter, Mod and Alt presses do", () => {
  assert.equal(chordOf(key({ key: "Enter" }), false), "Enter");
  assert.equal(chordOf(key({ key: "z", ctrlKey: true }), false), "Mod-z");
  assert.equal(chordOf(key({ key: "Z", ctrlKey: true, shiftKey: true }), false), "Mod-Shift-z");
  assert.equal(chordOf(key({ key: "z", metaKey: true }), true), "Mod-z");
  assert.equal(chordOf(key({ key: "y", ctrlKey: true }), true), undefined, "Ctrl is not Mod on Apple, so Emacs keys stay the widget's");
  assert.equal(chordOf(key({ key: "y", code: "KeyY", ctrlKey: true, altKey: true }), true), "Ctrl-Alt-y");
  assert.equal(chordOf(key({ key: "z", metaKey: true }), false), undefined);
  assert.equal(chordOf(key({ key: "ArrowUp", altKey: true, shiftKey: true }), false), "Alt-Shift-Up");
  assert.equal(chordOf(key({ key: "ArrowDown", altKey: true }), true), "Alt-Down");
  assert.equal(chordOf(key({ key: "/", ctrlKey: true }), false), "Mod-/");
  assert.equal(chordOf(key({ key: "]", metaKey: true }), true), "Mod-]");
  assert.equal(chordOf(key({ key: "Enter", ctrlKey: true }), false), "Mod-Enter");
  assert.equal(chordOf(key({ key: "a" }), false), undefined, "plain typing never goes to the program");
  assert.equal(chordOf(key({ key: "Tab" }), false), undefined);
  assert.equal(chordOf(key({ key: "Escape" }), false), undefined);
  assert.equal(chordOf(key({ key: "Z", shiftKey: true }), false), undefined);
});

test("an Alt chord that types another character, and a non-Latin layout, read the physical key", () => {
  assert.equal(chordOf(key({ key: "Ω", code: "KeyZ", altKey: true }), true), "Alt-z");
  assert.equal(chordOf(key({ key: "я", code: "KeyZ", metaKey: true }), true), "Mod-z");
  assert.equal(chordOf(key({ key: "“", code: "BracketLeft", altKey: true }), true), "Alt-[");
  assert.equal(chordOf(key({ key: "", code: "F5", altKey: true }), true), undefined);
});

test("a change is cut at character boundaries, never inside a surrogate pair", async () => {
  assert.deepEqual(wholeEdit("a\u{1f600}b", { from: 2, to: 3, length: 1 }), { from: 1, to: 3, length: 2 });
  assert.deepEqual(wholeEdit("a\u{1f600}b", { from: 1, to: 2, length: 1 }), { from: 1, to: 3, length: 2 });
  assert.deepEqual(wholeEdit("abc", { from: 1, to: 2, length: 1 }), { from: 1, to: 2, length: 1 });
  const l = link("a\u{1f600}b");
  await l.open(1);
  l.view.value = "a\u{1f601}b";
  l.made.changed();
  assert.deepEqual(l.runner.last().event, { kind: "Changed", base: 1, from: 1, to: 5, text: "\u{1f601}", group: "type", time: 0 });
});

test("byte offsets stay right across a run of typing, edits behind the last one, and a Doc that rewrites the start", async () => {
  const l = link("é😀 x");
  await l.open(1);
  const bytesBefore = (text: string, units: number) => new TextEncoder().encode(text.slice(0, units)).length;
  const edits: Array<[number, string, number]> = [[5, "ü", 0], [6, "日", 0], [0, "→", 0], [7, "", 1], [4, "z", 0]];
  for (const [at, insert, cut] of edits) {
    const before = l.view.value;
    l.view.type(at, insert, cut);
    l.made.changed();
    const sent = l.runner.last().event as { from: number; to: number; text: string };
    assert.equal(sent.from, bytesBefore(before, at));
    assert.equal(sent.to, bytesBefore(before, at + cut));
    assert.equal(sent.text, insert);
    l.view.anchor = l.view.head = at + insert.length;
    l.made.selected();
    const selection = l.runner.last().event as { anchor: number };
    assert.equal(selection.anchor, bytesBefore(l.view.value, at + insert.length));
  }
  l.runner.sink.onDoc!(l.runner.last().ticket!, doc(9, "NEW" + l.view.value.slice(3), 3), BINDS);
  l.view.type(l.view.value.length, "!");
  l.made.changed();
  const last = l.runner.last().event as { from: number };
  assert.equal(last.from, new TextEncoder().encode(l.view.value).length - 1);
});
