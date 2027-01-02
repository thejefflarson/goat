import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { type CompletionOption, createCompleter, decodeCompletions } from "./compile.ts";
import {
  type Answer,
  GRACE_MS,
  Grace,
  MAX_ROWS,
  NO_SUGGESTIONS,
  type Popup,
  STARTING,
  accepted,
  afterAccept,
  announcement,
  arrive,
  ask,
  caretMoved,
  closed,
  dismiss,
  opensOnTyping,
  outdate,
  placement,
  press,
  tokenClass,
} from "./popup.ts";

const options = (...labels: string[]): CompletionOption[] => labels.map((label) => ({ kind: "variable", label, detail: "" }));

// A popup that asked, and the answer it gets for `source` with the caret at its end.
function answer(popup: Popup, source: string, found: { from: number; labels: string[] } | null, explicit = false, ready = true) {
  const asked = ask(popup);
  const reply: Answer = {
    ticket: asked.ticket,
    source,
    caret: source.length,
    explicit,
    ready,
    found: found && { from: found.from, options: options(...found.labels) },
  };
  return arrive(asked, reply);
}

const opened = (labels = ["alpha", "beta", "gamma"]) => answer(closed, "a", { from: 0, labels });

test("typing a letter opens the list with the first option active", () => {
  const popup = opened();
  assert.equal(popup.phase, "list");
  assert.equal(popup.active, 0);
  assert.deepEqual(popup.options.map((o) => o.label), ["alpha", "beta", "gamma"]);
});

test("typing opens only after a letter, a dot or a double colon; a key press opens anywhere", () => {
  assert.equal(opensOnTyping("x = ", 4, 4), false);
  assert.equal(opensOnTyping("p.", 2, 2), true);
  assert.equal(opensOnTyping("..", 2, 2), false);
  assert.equal(opensOnTyping("T::", 3, 3), true);
  assert.equal(opensOnTyping("pe", 0, 2), true);
  assert.equal(answer(closed, "x = ", { from: 4, labels: ["a"] }).phase, "closed");
  assert.equal(answer(closed, "x = ", { from: 4, labels: ["a"] }, true).phase, "list");
});

test("Down and Up wrap around; PageDown and PageUp move a page and stop at the ends", () => {
  const labels = Array.from({ length: 20 }, (_, i) => `n${i}`);
  let popup = answer(closed, "n", { from: 0, labels });
  popup = press(popup, "ArrowUp").popup;
  assert.equal(popup.active, 19);
  popup = press(popup, "ArrowDown").popup;
  assert.equal(popup.active, 0);
  popup = press(popup, "PageDown").popup;
  assert.equal(popup.active, MAX_ROWS);
  popup = press(press(popup, "PageDown").popup, "PageDown").popup;
  assert.equal(popup.active, 19);
  popup = press(popup, "PageUp").popup;
  assert.equal(popup.active, 19 - MAX_ROWS);
  assert.equal(press(press(popup, "PageUp").popup, "PageUp").popup.active, 0);
});

test("Enter accepts and is the popup's; other keys, and Tab above all, are left to the editor", () => {
  const popup = opened();
  assert.deepEqual({ handled: true, accept: true }, { handled: press(popup, "Enter").handled, accept: press(popup, "Enter").accept });
  for (const key of ["Tab", "a", "ArrowLeft", "Home"]) {
    const pressed = press(popup, key);
    assert.deepEqual([pressed.handled, pressed.accept, pressed.popup], [false, false, popup], key);
  }
  assert.equal(press(closed, "Enter").handled, false);
  assert.equal(press(closed, "Escape").handled, false);
});

test("accepting replaces exactly from..caret with the active label", () => {
  const popup = press(opened(), "ArrowDown").popup;
  assert.deepEqual(accepted(popup), { from: 0, to: 1, insert: "beta" });
  assert.equal(accepted(closed), null);
});

test("Escape closes, and the popup stays closed while the word is the same", () => {
  const popup = press(opened(), "Escape");
  assert.equal(popup.handled, true);
  assert.equal(popup.popup.phase, "closed");
  assert.equal(answer(popup.popup, "al", { from: 0, labels: ["alpha"] }).phase, "closed");
  assert.equal(answer(popup.popup, "al b", { from: 3, labels: ["beta"] }).phase, "list");
});

test("an explicit request opens it again after Escape", () => {
  const dismissed = dismiss(opened());
  const popup = answer(dismissed, "al", { from: 0, labels: ["alpha"] }, true);
  assert.equal(popup.phase, "list");
  assert.equal(popup.dismissedFrom, null);
});

test("an answer to an older request is dropped", () => {
  const first = ask(closed);
  const second = ask(first);
  const stale: Answer = { ticket: first.ticket, source: "a", caret: 1, explicit: false, ready: true, found: { from: 0, options: options("old") } };
  assert.equal(arrive(second, stale), second);
  const fresh = arrive(second, { ...stale, ticket: second.ticket, found: { from: 0, options: options("new") } });
  assert.deepEqual(fresh.options.map((o) => o.label), ["new"]);
});

test("a late answer cannot reopen a popup that has since closed", () => {
  const pending = ask(opened());
  const closedMeanwhile = ask(dismiss(pending));
  const late: Answer = { ticket: pending.ticket, source: "a", caret: 1, explicit: false, ready: true, found: { from: 0, options: options("x") } };
  assert.equal(arrive(closedMeanwhile, late).phase, "closed");
});

test("a refreshed list keeps the choice for the same word, and starts over for a new one", () => {
  const moved = press(opened(), "ArrowDown").popup;
  assert.equal(answer(moved, "al", { from: 0, labels: ["alpha", "beta"] }).active, 1);
  assert.equal(answer(moved, "al x", { from: 3, labels: ["alpha", "beta"] }).active, 0);
  assert.equal(answer(moved, "al", { from: 0, labels: ["alpha"] }).active, 0);
});

test("an explicit request with nothing to offer says so; typing stays quiet", () => {
  const none = answer(closed, "x = ", { from: 4, labels: [] }, true);
  assert.deepEqual([none.phase, none.note], ["note", NO_SUGGESTIONS]);
  assert.equal(answer(closed, "x = ", null, true).note, NO_SUGGESTIONS);
  assert.equal(answer(closed, "x", { from: 0, labels: [] }).phase, "closed");
  assert.equal(press(none, "ArrowDown").handled, false);
  assert.equal(press(none, "Escape").popup.phase, "closed");
});

test("before the compiler loads, an explicit request says goat is still starting", () => {
  const waiting = answer(closed, "x", null, true, false);
  assert.deepEqual([waiting.phase, waiting.note], ["note", STARTING]);
  assert.equal(answer(closed, "x", null, false, false).phase, "closed");
});

test("accepting closes the popup and keeps the same word from reopening it", () => {
  const popup = opened();
  const replacement = accepted(popup)!;
  const after = afterAccept(popup, replacement);
  assert.equal(after.phase, "closed");
  assert.equal(answer(after, "alpha", { from: 0, labels: ["alpha"] }).phase, "closed");
});

test("moving the caret away or selecting closes it; staying put does not", () => {
  const popup = opened();
  assert.equal(caretMoved(popup, popup.caret, true), popup);
  assert.equal(caretMoved(popup, popup.caret + 3, true).phase, "closed");
  assert.equal(caretMoved(popup, popup.caret, false).phase, "closed");
  assert.equal(caretMoved(closed, 5, true), closed);
});

test("the live region speaks when the popup opens or its count changes, not on every key", () => {
  const six = answer(closed, "a", { from: 0, labels: ["a1", "a2", "a3", "a4", "a5", "a6"] });
  assert.equal(announcement(closed, six), "6 suggestions. Up and down to choose, Enter to use one.");
  assert.equal(announcement(six, press(six, "ArrowDown").popup), null);
  assert.equal(announcement(six, answer(six, "a1", { from: 0, labels: ["a1"] })), "1 suggestion. Enter to use it.");
  assert.equal(announcement(six, six), null);
  const none = answer(closed, "x = ", null, true);
  assert.equal(announcement(closed, none), NO_SUGGESTIONS);
  assert.equal(announcement(none, none), null);
  assert.equal(announcement(six, closed), null);
});

test("only keywords and tags have a token colour of their own", () => {
  assert.equal(tokenClass("keyword"), "tok-keyword");
  assert.equal(tokenClass("tag"), "tok-tag");
  assert.equal(tokenClass("function"), null);
});

test("the popup goes below the line, flips above when below is cramped, and stays in the viewport", () => {
  const viewport = { width: 800, height: 600 };
  const box = { width: 200, height: 176 };
  assert.deepEqual(placement({ left: 40, top: 100, lineHeight: 20 }, box, viewport), { left: 40, top: 120, above: false });
  assert.deepEqual(placement({ left: 40, top: 500, lineHeight: 20 }, box, viewport), { left: 40, top: 324, above: true });
  assert.equal(placement({ left: 790, top: 100, lineHeight: 20 }, box, viewport).left, 600);
  assert.equal(placement({ left: -30, top: 100, lineHeight: 20 }, box, viewport).left, 0);
  // Too tall for either side: stays below, then clamps inside the viewport.
  const tall = placement({ left: 0, top: 100, lineHeight: 20 }, { width: 10, height: 590 }, viewport);
  assert.deepEqual([tall.above, tall.top], [false, 10]);
});

test("a popup answer from the real compiler accepts across non-ASCII text", async () => {
  const compiler = await WebAssembly.compile(
    readFileSync(new URL("../target/wasm32-unknown-unknown/release/goat_web.wasm", import.meta.url)),
  );
  const complete = createCompleter(compiler);
  const source = "naïve_日本 = 1\nnaïve_日本2 = 2\ns = \"😀\"\nna";
  const found = complete(source, source.length)!;
  assert.equal(found.from, source.length - 2);
  const popup = answer(closed, source, found && { from: found.from, labels: found.options.map((o) => o.label) });
  const labels = popup.options.map((o) => o.label);
  assert.ok(labels.includes("naïve_日本"), labels.join());
  const active = labels.indexOf("naïve_日本");
  const replacement = accepted({ ...popup, active })!;
  assert.equal(source.slice(0, replacement.from) + replacement.insert + source.slice(replacement.to), "naïve_日本 = 1\nnaïve_日本2 = 2\ns = \"😀\"\nnaïve_日本");
});

test("byte offsets from the compiler become UTF-16 positions after astral text", () => {
  const source = "😀é = 1\n😀é";
  const payload = new Uint8Array(4);
  new DataView(payload.buffer).setUint32(0, 17, true);
  assert.equal(decodeCompletions(payload, source)?.from, source.length);
});

// `opened()` was drawn for "a"; a letter typed after it.
const typedOn = (popup = opened()) => outdate(popup, "al", 1, 2);

test("a list the text has moved on from can be dismissed but not used", () => {
  const popup = typedOn();
  assert.equal(popup.stale, true);
  assert.equal(accepted(popup), null);
  for (const key of ["Enter", "ArrowDown", "ArrowUp", "PageDown"]) assert.equal(press(popup, key).handled, false, key);
  assert.equal(press(popup, "Escape").popup.phase, "closed");
  assert.equal(caretMoved(popup, 2, true), popup, "typing moved the caret there");
  assert.equal(caretMoved(popup, 0, true).phase, "closed");
  assert.equal(outdate(closed, "al", 1, 2), closed);
});

test("a list closes at once when the word it was for is gone", () => {
  const list = answer(closed, "x = al", { from: 4, labels: ["alpha"] });
  const after = (text: string, changedFrom: number, caret: number) => outdate(list, text, changedFrom, caret).phase;
  assert.equal(after("x = alp", 6, 7), "list", "a letter more");
  assert.equal(after("x = a", 5, 5), "list", "a letter less");
  assert.equal(after("x = al ", 6, 7), "closed", "a space");
  assert.equal(after("x = al\n", 6, 7), "closed", "a new line");
  assert.equal(after("x = al.", 6, 7), "closed", "a dot");
  assert.equal(after("x = ", 4, 4), "closed", "the word rubbed out");
  assert.equal(after("\nx = al", 0, 7), "closed", "a change before the word");
  const dotted = answer(closed, "p.", { from: 2, labels: ["x"] });
  assert.equal(outdate(dotted, "p.x", 2, 3).phase, "list", "a member being typed");
  assert.equal(outdate(dotted, "p", 1, 1).phase, "closed", "the dot rubbed out");
  const note = answer(closed, "1", null, true);
  assert.equal(outdate(note, "12", 1, 2).phase, "closed", "a note");
});

test("the next answer brings an outdated list up to date and keeps the chosen row", () => {
  const moved = press(opened(), "ArrowDown").popup;
  const next = answer(typedOn(moved), "al", { from: 0, labels: ["alpha", "also"] });
  assert.equal(next.stale, false);
  assert.equal(next.active, 1);
  assert.deepEqual(accepted(next), { from: 0, to: 2, insert: "also" });
});

test("an outdated list is taken down once, and only if no answer comes in time", (t) => {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  let taken = 0;
  const grace = new Grace(() => taken++);
  const current = opened();
  const stale = typedOn();

  grace.follow(stale);
  t.mock.timers.tick(GRACE_MS - 1);
  grace.follow(current);
  t.mock.timers.tick(GRACE_MS);
  assert.equal(taken, 0, "answered in time");

  grace.follow(stale);
  t.mock.timers.tick(GRACE_MS / 2);
  grace.follow(typedOn());
  t.mock.timers.tick(GRACE_MS / 2);
  assert.equal(taken, 1, "counted from the first letter missed");
  t.mock.timers.tick(10 * GRACE_MS);
  assert.equal(taken, 1, "one timer for the spell");

  grace.follow(current);
  grace.follow(stale);
  t.mock.timers.tick(GRACE_MS / 2);
  grace.follow(closed);
  t.mock.timers.tick(GRACE_MS);
  assert.equal(taken, 1, "closed in time");

  grace.follow(stale);
  t.mock.timers.tick(GRACE_MS / 2);
  grace.follow(current);
  grace.follow(stale);
  t.mock.timers.tick(GRACE_MS / 2);
  assert.equal(taken, 1, "an earlier spell's timer does not take a newer list down");
});
