import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { compile, compileLive } from "./compile.ts";
import { type EngineMessage, createEngine } from "./embed.ts";
import { KEPT_LINES, LONG_CALL_MS, Outbox, PrintLog, type Printed } from "./printed.ts";
import type { FromWorker, ToWorker } from "./protocol.ts";
import type { RunSink } from "./supervisor.ts";
import { compiler } from "./test-compiler.ts";
import { harness } from "./thread-harness.fixture.ts";
import { createWorkerCore } from "./worker-core.ts";

async function moduleOf(source: string, build = compile) {
  const result = await build(compiler, source);
  if (!result.ok) assert.fail(result.diagnostics);
  return result.module;
}

const ignoring = new Proxy({} as Record<string, unknown>, {
  get: (target, key: string) => target[key] ?? (() => {}),
  set: (target, key: string, value) => ((target[key] = value), true),
});
const surface = { width: 300, height: 300, getContext: () => ignoring } as unknown as OffscreenCanvas;

// A window program whose `update` does `body` with each tick, printing as it goes.
const window = (body: string, { init = '"init"', draw = "" } = {}) => `start = program(what) do print(what); {n: 0} done
step = program(model) do ${body}; {n: model.n + 1} done
init = start(${init})
update = program(model, event) do
  match event do Tick(dt) then step(model) else model done
done
draw = program(model) do ${draw} [Line({x1: 0, y1: 0, x2: model.n, y2: 5, color: "red"})] done
`;

// The page as it hears a worker: what it was told, and what its output area would show.
function page() {
  const posted: FromWorker[] = [];
  let shown = "";
  let draws: Array<() => void> = [];
  const log = new PrintLog(
    (text) => (shown = text),
    (draw) => draws.push(draw),
  );
  let pending: Array<(time: number) => void> = [];
  let now = 0;
  const core = createWorkerCore({
    post: (message) => {
      posted.push(message);
      if (message.type === "printed") log.append(message);
      if (message.type === "reloaded") log.reloaded(message.outcome);
    },
    raf: (callback) => pending.push(callback),
    cancelRaf: () => {
      pending = [];
    },
    now: () => now,
  });
  let time = 0;
  return {
    posted,
    log,
    frame: () => {
      const callbacks = pending;
      pending = [];
      callbacks.forEach((callback) => callback((time += 16)));
    },
    pass: (ms: number) => (now += ms),
    run: async (source: string) => {
      const module = await moduleOf(source, compileLive);
      await core.handle({ type: "run", mode: "interactive", module, compiler, canvas: surface });
    },
    reload: async (source: string) =>
      core.handle({ type: "reload", module: await moduleOf(source, compileLive) }),
    shown: () => {
      draws.splice(0).forEach((draw) => draw());
      return shown === "" ? [] : shown.split("\n");
    },
    draws: () => draws.length,
    printed: () => posted.filter((m) => m.type === "printed"),
  };
}

test("lines from init, update, draw and a task show in order, each once", async () => {
  const p = page();
  const body = 'job = spawn(program() do print("task"); 1 done); match job.receive() do Ok(one) then print(model.n) else print("lost") done';
  await p.run(window(body, { draw: 'print("draw");' }));
  assert.deepEqual(p.shown(), ["init"]);
  assert.equal(p.posted.at(-1)?.type, "ready");
  p.frame();
  p.frame();
  p.frame();
  assert.deepEqual(p.shown(), ["init", "task", "0", "draw", "task", "1", "draw", "task", "2", "draw"]);
});

test("a program that prints once a tick sends one message a frame", async () => {
  const p = page();
  await p.run(window("print(model.n)"));
  for (let i = 0; i < 100; i++) {
    const before = p.printed().length;
    p.frame();
    assert.equal(p.printed().length - before, 1);
  }
});

test("a program that prints much on every tick sends two messages a frame, and the page keeps the last lines", async () => {
  const p = page();
  await p.run(window(`for i from 1 to ${3 * KEPT_LINES} do print(i) done`));
  for (let i = 0; i < 5; i++) {
    const before = p.printed().length;
    p.frame();
    const sent = p.printed().slice(before);
    assert.equal(sent.length, 2);
    for (const message of sent) assert.ok(message.type === "printed" && message.lines.length <= KEPT_LINES);
  }
  const shown = p.shown();
  assert.equal(shown.length, KEPT_LINES + 1);
  assert.equal(shown[0], `(${1 + 15 * KEPT_LINES - KEPT_LINES} older lines not shown)`);
  assert.equal(shown.at(-1), String(3 * KEPT_LINES));
});

test("a call that goes on printing sends lines before its frame ends", () => {
  let now = 0;
  const sent: string[][] = [];
  const outbox = new Outbox(
    ({ lines }) => sent.push(lines),
    () => now,
  );
  const say = (text: string) => {
    outbox.printer.write(text);
    outbox.printer.finish();
  };
  say("a");
  say("b");
  say("c");
  assert.deepEqual(sent, [["a"]]);
  now += LONG_CALL_MS;
  say("d");
  assert.deepEqual(sent, [["a"], ["b", "c", "d"]]);
});

test("lines printed just before the program stops arrive ahead of the error", async () => {
  const p = page();
  await p.run(window('print("first"); print("last"); trap("boom")'));
  p.frame();
  assert.deepEqual(
    p.posted.slice(-3).map((m) => (m.type === "printed" ? m.lines.join() : m.type)),
    ["first", "last", "failed"],
  );
  assert.deepEqual(p.shown(), ["init", "first", "last"]);
});

test("a program that stops in init still shows what it printed", async () => {
  const p = page();
  await p.run(`start = program(n) do print("one"); print("two"); trap("boom"); {n: n} done
init = start(0)
update = program(model, event) do
  match event do Tick(dt) then model else model done
done
draw = program(model) do [Line({x1: 0, y1: 0, x2: model.n, y2: 5, color: "red"})] done
`);
  assert.equal(p.posted.at(-1)?.type, "failed");
  assert.deepEqual(p.shown(), ["one", "two"]);
});

test("a reload that keeps the model keeps the lines and adds what the new init prints", async () => {
  const p = page();
  await p.run(window("print(model.n)"));
  p.frame();
  await p.reload(window("print(model.n)", { init: '"again"' }));
  p.frame();
  assert.ok(p.posted.some((m) => m.type === "reloaded" && m.outcome === "refreshed"));
  assert.deepEqual(p.shown(), ["init", "0", "again", "1"]);
});

test("a reload that starts the program over starts its lines over", async () => {
  const p = page();
  await p.run(window("print(model.n)"));
  p.frame();
  await p.reload(`start = program(n) do print("fresh"); {n: n} done
init = start("text")
update = program(model, event) do
  match event do Tick(dt) then model else model done
done
draw = program(model) do [Line({x1: 0, y1: 0, x2: 1, y2: 5, color: "red"})] done
`);
  assert.ok(p.posted.some((m) => m.type === "reloaded" && m.outcome === "reset"));
  assert.deepEqual(p.shown(), ["fresh"]);
});

test("a reload whose init stops keeps the old lines and shows the new ones", async () => {
  const p = page();
  await p.run(window("print(model.n)"));
  p.frame();
  await p.reload(`start = program(n) do print("trying"); trap("no"); {n: n} done
init = start(0)
update = program(model, event) do
  match event do Tick(dt) then model else model done
done
draw = program(model) do [Line({x1: 0, y1: 0, x2: model.n, y2: 5, color: "red"})] done
`);
  p.frame();
  assert.ok(p.posted.some((m) => m.type === "reload_failed"));
  assert.deepEqual(p.shown(), ["init", "0", "trying", "1"]);
});

test("the page redraws its output once a frame of its own, and not after Run clears it", () => {
  let shown = "";
  let draws: Array<() => void> = [];
  const log = new PrintLog(
    (text) => (shown = text),
    (draw) => draws.push(draw),
  );
  const one: Printed = { lines: ["x"], dropped: 0 };
  log.append(one);
  log.append(one);
  assert.equal(draws.length, 1);
  draws.splice(0).forEach((draw) => draw());
  assert.equal(shown, "x\nx");
  log.append(one);
  log.clear();
  log.replace(["once"]);
  draws.splice(0).forEach((draw) => draw());
  assert.equal(shown, "once");
});

test("the page says how many older lines it no longer shows", () => {
  let shown = "";
  const log = new PrintLog(
    (text) => (shown = text),
    (draw) => draw(),
  );
  log.append({ lines: Array.from({ length: KEPT_LINES }, (_, i) => String(i)), dropped: 0 });
  log.append({ lines: ["more"], dropped: 0 });
  assert.ok(shown.startsWith("(1 older line not shown)\n1\n"));
  log.append({ lines: Array.from({ length: KEPT_LINES }, () => "new"), dropped: 4 });
  assert.ok(shown.startsWith(`(${KEPT_LINES + 5} older lines not shown)\nnew\n`));
});

test("Stop ends a program that prints on every tick", async () => {
  const { supervisor, threads, events, sink, until } = harness();
  const module = await moduleOf(window("for i from 1 to 10000 do print(i) done"), compileLive);
  supervisor.start({ mode: "interactive", module, compiler }, sink);
  await until(() => events.filter((e) => e.startsWith("printed:")).length > 3);
  supervisor.stop();
  const heard = events.length;
  await threads[0]!.exited;
  assert.equal(events.length, heard);
});

// An embed with a canvas that draws nothing and frames that run as timers.
function embed(runner?: Parameters<typeof createEngine>[0]["runner"]) {
  const messages: EngineMessage[] = [];
  const canvas = {
    ...surface,
    focus() {},
    getBoundingClientRect: () => ({ left: 0, top: 0, width: 300, height: 300 }),
    addEventListener() {},
    removeEventListener() {},
  };
  const engine = createEngine({
    canvas: canvas as unknown as HTMLCanvasElement,
    compiler,
    post: (message) => messages.push(message),
    runner,
  });
  const lines = () => messages.flatMap((m) => (m.type === "output" ? m.lines : []));
  return { ...engine, messages, lines };
}

const embedded = `start = program(n) do print("init"); {n: n} done
note = program(model) do print("frame"); [Line({x1: 0, y1: 0, x2: model.n, y2: 5, color: "red"})] done
init = start(0)
update = program(model, event) do
  match event do Tick(dt) then model else model done
done
draw = program(model) do note(model) done
`;

test("an embed on the page's thread sends a window program's lines as it runs", async () => {
  globalThis.requestAnimationFrame = (frame) => setTimeout(() => frame(0), 0) as unknown as number;
  globalThis.cancelAnimationFrame = (handle) => clearTimeout(handle);
  const e = embed();
  await e.run(embedded);
  assert.equal(e.messages.at(-1)?.type, "output", JSON.stringify(e.messages));
  while (e.lines().length < 3) await new Promise((r) => setTimeout(r, 5));
  e.stop();
  assert.deepEqual(e.lines().slice(0, 3), ["init", "frame", "frame"]);
});

test("an embed with a worker passes a window program's lines on as output", async () => {
  let heard: RunSink | undefined;
  const e = embed({ start: (_job, sink) => (heard = sink), stop: () => {} });
  await e.run(embedded);
  heard!.onPrinted!(["a", "b"], 0);
  assert.deepEqual(e.messages.at(-1), { type: "output", lines: ["a", "b"] });
});
