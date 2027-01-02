import assert from "node:assert/strict";
import test from "node:test";
import { OutputBox, type View } from "./output-box.ts";
import { KEPT_LINES, PrintLog } from "./printed.ts";

const LINE = 20;

// A box ten lines tall whose lines never wrap.
interface Fake extends View {
  clientHeight: number;
  sets: number;
  // The line at the top of the box, and at the bottom of a full one.
  first(): string | undefined;
  last(): string | undefined;
}

function fake(line = LINE): Fake {
  let lines: string[] = [];
  let top = 0;
  const view: Fake = {
    clientHeight: 10 * LINE,
    get scrollHeight() {
      return Math.max(lines.length * line, view.clientHeight);
    },
    get scrollTop() {
      return Math.min(top, view.scrollHeight - view.clientHeight);
    },
    set scrollTop(value: number) {
      top = Math.max(0, Math.min(Math.round(value), view.scrollHeight - view.clientHeight));
      view.sets++;
    },
    sets: 0,
    write(text: string) {
      top = view.scrollTop;
      lines = text === "" ? [] : text.split("\n");
    },
    lineTop: (n: number) => (n < lines.length ? n * line : undefined),
    first: () => lines[Math.round(view.scrollTop / line)],
    last: () => lines[(view.scrollTop + view.clientHeight) / LINE - 1],
  };
  return view;
}

function page(line = LINE) {
  const view = fake(line);
  const box = new OutputBox(view);
  const log = new PrintLog(
    (text, moved) => box.show(text, moved),
    (draw) => draw(),
  );
  let next = 0;
  const print = (count: number) =>
    log.append({ lines: Array.from({ length: count }, () => String(next++)), dropped: 0 });
  return { view, log, print };
}

test("the box follows the newest line", () => {
  const { view, print } = page();
  print(5);
  assert.equal(view.scrollTop, 0);
  print(20);
  assert.equal(view.last(), "24");
  print(1);
  assert.equal(view.last(), "25");
});

test("a reader who scrolls up stays put until they are back at the bottom", () => {
  const { view, print } = page();
  print(100);
  view.scrollTop -= LINE;
  print(30);
  assert.equal(view.first(), "89");
  view.scrollTop = 100 * LINE;
  print(30);
  assert.equal(view.first(), "100");
  view.scrollTop = view.scrollHeight;
  print(1);
  assert.equal(view.last(), "160");
});

test("a box that is resized goes on following", () => {
  const { view, print } = page();
  print(100);
  view.clientHeight = 4 * LINE;
  print(1);
  assert.equal(view.last(), "100");
  view.clientHeight = 30 * LINE;
  print(1);
  assert.equal(view.last(), "101");
});

test("the lines being read stay in place while older ones are trimmed", () => {
  const { view, print } = page();
  print(KEPT_LINES);
  view.scrollTop = 500 * LINE;
  assert.equal(view.first(), "500");
  print(1);
  assert.equal(view.first(), "500");
  print(7);
  assert.equal(view.first(), "500");
  print(493);
  assert.equal(view.scrollTop, 0);
});

test("when every line being read has been trimmed, the reader's scrolling is left alone", () => {
  const { view, print } = page();
  print(KEPT_LINES);
  view.scrollTop = 500 * LINE;
  const sets = view.sets;
  print(3 * KEPT_LINES);
  assert.equal(view.sets, sets);
  assert.equal(view.scrollTop, 500 * LINE);
});

test("following sets the position only when the newest line has moved", () => {
  const { view, print } = page();
  print(2 * KEPT_LINES);
  const sets = view.sets;
  print(KEPT_LINES);
  assert.equal(view.sets, sets);
});

test("a browser that rounds positions does not make the lines creep", () => {
  const { view, print } = page(19.6);
  print(KEPT_LINES);
  view.scrollTop = 500 * 19.6;
  for (let i = 0; i < 300; i++) print(1);
  assert.equal(view.first(), "500");
});

test("the position is left alone when nothing above the reader moved", () => {
  const { view, print } = page();
  print(100);
  view.scrollTop = 0;
  const sets = view.sets;
  print(10);
  assert.equal(view.sets, sets);
});

test("a run-once program's output is read from the top, and the next run follows again", () => {
  const { view, log, print } = page();
  print(100);
  log.clear();
  log.replace(Array.from({ length: 50 }, (_, i) => `once ${i}`));
  assert.equal(view.first(), "once 0");
  log.clear();
  print(100);
  assert.equal(view.last(), "199");
});
