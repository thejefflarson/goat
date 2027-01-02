// The document link against real threads and the real editor/document.goat: typing and
// commands round-trip through a worker, and a worker that dies under the page costs the
// person no character. The browser's own Worker is not covered.

import assert from "node:assert/strict";
import test from "node:test";
import { SHORTCUTS_OFF, UNDO_RESET } from "./document.ts";
import { FakeView, openLink, threaded, until } from "./document.fixture.ts";

// The widget's own typing, as the browser reports it: the change, then the caret.
const typeInto = (t: { view: FakeView; link: { changed(): void; selected(): void } }, at: number, text: string) => {
  t.view.type(at, text);
  t.link.changed();
  t.link.selected();
};

async function opened(text: string, say: (message: string) => void = () => {}) {
  const view = new FakeView(text);
  const answers: number[] = [];
  const { runner, threads } = threaded(5000, (ticket) => answers.push(ticket));
  const link = openLink(view, runner, say);
  await link.start();
  await until(() => link.active);
  const stop = async () => {
    link.stop();
    await Promise.all(threads.map((thread) => thread.exited));
  };
  return { view, link, threads, answers, stop };
}

// A failed assertion must not leave a thread running, which would keep the test process alive.
async function within(t: Awaited<ReturnType<typeof opened>>, body: () => Promise<void>) {
  try {
    await body();
  } finally {
    await t.stop();
  }
}

test("Enter goes to the program, which answers with the indent, and the label is announced", async () => {
  const t = await opened("  ab");
  await within(t, async () => {
    t.view.anchor = t.view.head = 4;
    t.link.selected();
    assert.equal(t.link.pressed("Enter"), true);
    await until(() => t.view.value === "  ab\n  ");
    assert.deepEqual(t.view.selection(), { anchor: 7, head: 7 });
    await until(() => t.view.announced.length === 1);
    assert.match(t.view.announced[0]!, /\S/);
  });
});

test("typing is the widget's own, the program agrees with it, and undo takes it back", async () => {
  const t = await opened("a");
  await within(t, async () => {
    typeInto(t, 1, "b");
    await until(() => t.answers.length >= 3);
    typeInto(t, 2, "c");
    await until(() => t.answers.length >= 5);
    assert.equal(t.view.value, "abc");
    assert.equal(t.view.applied.length, 0, "the program's Doc matched the widget, so nothing was rewritten");
    assert.equal(t.link.pressed("Mod-z"), true);
    await until(() => t.view.value === "a");
    assert.equal(t.link.pressed("Mod-Shift-z"), true);
    await until(() => t.view.value === "abc");
  });
});

test("undo takes a replaced program back, as after choosing an example", async () => {
  const t = await opened("forward(12345)");
  await within(t, async () => {
    t.view.value = 'color("purple")';
    t.link.changed("replace");
    assert.equal(t.link.pressed("Mod-z"), true);
    await until(() => t.view.value === "forward(12345)");
  });
});

test("a worker killed mid-typing loses no character, and the program restarts from the widget's text", async () => {
  const said: string[] = [];
  const t = await opened("start:", (message) => said.push(message));
  await within(t, async () => {
    const typed: string[] = [];
    const type = (character: string) => {
      typeInto(t, t.view.value.length, character);
      typed.push(character);
    };
    for (const character of "abcdef") type(character);
    t.threads[0]!.crash();
    assert.equal(t.link.active, false);
    for (const character of "ghij") type(character);
    assert.deepEqual(said, [UNDO_RESET]);
    await until(() => t.threads.length === 2 && t.link.active);
    assert.equal(t.view.value, `start:${typed.join("")}`, "every character is still there");
    type("k");
    assert.equal(t.view.value, `start:${typed.join("")}`);
    await until(() => t.view.value === `start:abcdefghijk`);
    assert.equal(t.link.pressed("Mod-z"), true, "the restarted program has the text and answers");
  });
});

test("a worker that keeps dying is given up on, and the widget keeps its text", async () => {
  const said: string[] = [];
  const t = await opened("keep", (message) => said.push(message));
  await within(t, async () => {
    for (let crashes = 0; crashes < 3; crashes++) {
      const before = t.threads.length;
      t.threads.at(-1)!.crash();
      if (crashes < 2) await until(() => t.threads.length === before + 1 && t.link.active);
    }
    assert.deepEqual(said, [UNDO_RESET, UNDO_RESET, SHORTCUTS_OFF]);
    assert.equal(t.link.active, false);
    t.view.type(4, "!");
    t.link.changed();
    assert.equal(t.view.value, "keep!");
  });
});
