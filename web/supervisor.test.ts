import assert from "node:assert/strict";
import test from "node:test";
import { type FromWorker, Heartbeat, type ToWorker } from "./protocol.ts";
import { compiler } from "./test-compiler.ts";
import {
  type Job,
  type Limits,
  MAX_RESTARTS,
  OVER_BUDGET_MESSAGE,
  type RunSink,
  Supervisor,
  type WorkerLike,
} from "./supervisor.ts";

const capable = { crossOriginIsolated: true, SharedArrayBuffer, Worker: class {}, OffscreenCanvas: class {} };
// A helper program's supervisor; a user's has no budget.
const LIMITS = { budgetMs: 1000, pollMs: 100, reloadGraceMs: 1000 };
const USER = { pollMs: 100, reloadGraceMs: 1000 };
const highlight: Job = { mode: "highlight", module: new Uint8Array(0), compiler };
const interactive: Job = { mode: "interactive", module: new Uint8Array(0), compiler };
const once: Job = { mode: "once", module: new Uint8Array(0), compiler };

class FakeWorker implements WorkerLike {
  posted: Array<{ message: ToWorker; transfer?: Transferable[] }> = [];
  terminated = false;
  onmessage: WorkerLike["onmessage"] = null;
  onerror: WorkerLike["onerror"] = null;

  postMessage(message: ToWorker, transfer?: Transferable[]) {
    this.posted.push({ message, transfer });
  }
  terminate() {
    this.terminated = true;
  }
  emit(data: FromWorker) {
    this.onmessage?.({ data });
  }
  // The worker's side of the heartbeat, from the buffer the supervisor handed over.
  get heartbeat() {
    const run = this.posted.find((p) => p.message.type === "run")!.message;
    assert.equal(run.type, "run");
    return new Heartbeat((run as Extract<ToWorker, { type: "run" }>).heartbeat);
  }
  get inputs() {
    return this.posted.flatMap((p) => (p.message.type === "input" ? [p.message.event] : []));
  }
}

function harness(limits: Partial<Limits> = LIMITS) {
  let clock = 0;
  const workers: FakeWorker[] = [];
  const timers: Array<{ tick: () => void; active: boolean; ms: number }> = [];
  const surfaces: object[] = [];
  const supervisor = new Supervisor(
    {
      spawn: () => {
        const worker = new FakeWorker();
        workers.push(worker);
        return worker;
      },
      surface: () => {
        const surface = {};
        surfaces.push(surface);
        return surface as OffscreenCanvas;
      },
      now: () => clock,
      every: (ms, tick) => {
        const timer = { tick, active: true, ms };
        timers.push(timer);
        return () => (timer.active = false);
      },
    },
    capable,
    limits,
  );
  const events: string[] = [];
  const sink: RunSink = {
    onReady: () => events.push("ready"),
    onOutput: (lines) => events.push(`output:${lines.join("|")}`),
    onFinished: () => events.push("finished"),
    onFailed: (message) => events.push(`failed:${message}`),
  };
  // Lets `ms` of wall-clock time pass, firing each timer as often as the page would.
  const advance = (ms: number) => {
    for (let elapsed = 0; elapsed < ms; elapsed += 100) {
      clock += 100;
      timers.filter((t) => t.active && clock % t.ms === 0).forEach((t) => t.tick());
    }
  };
  const last = () => workers[workers.length - 1]!;
  return { supervisor, workers, timers, surfaces, events, sink, advance, last };
}

test("a page that is not cross-origin isolated is refused with the reason", () => {
  const env = { spawn: () => new FakeWorker(), surface: () => ({}) as OffscreenCanvas, now: () => 0, every: () => () => {} };
  assert.throws(() => new Supervisor(env, { ...capable, crossOriginIsolated: false }), /cross-origin isolated/);
  assert.throws(() => new Supervisor(env, { ...capable, SharedArrayBuffer: undefined }), /SharedArrayBuffer/);
});

test("start hands the worker its module, a fresh surface and the heartbeat", () => {
  const { supervisor, workers, surfaces, sink } = harness();
  supervisor.start(once, sink);
  assert.equal(workers.length, 1);
  const [{ message, transfer }] = workers[0]!.posted;
  assert.equal(message!.type, "run");
  const run = message as Extract<ToWorker, { type: "run" }>;
  assert.equal(run.mode, "once");
  assert.equal(run.module, once.module);
  assert.equal(run.canvas, surfaces[0]);
  assert.deepEqual(transfer, [surfaces[0]]);
  assert.ok(run.heartbeat instanceof SharedArrayBuffer);
});

test("a user's program gets no heartbeat and no clock, however long it runs", () => {
  for (const job of [interactive, once]) {
    const { supervisor, workers, timers, events, sink, advance, last } = harness(USER);
    supervisor.start(job, sink);
    assert.equal((last().posted[0]!.message as Extract<ToWorker, { type: "run" }>).heartbeat, undefined);
    last().emit({ type: "ready", subscriptions: ["Tick"] });
    advance(600_000);
    assert.equal(timers.length, 0);
    assert.equal(workers[0]!.terminated, false);
    assert.deepEqual(events, ["ready"]);
    supervisor.stop();
    assert.equal(workers[0]!.terminated, true);
  }
});

test("a helper stuck inside a call past its budget is terminated and started again", () => {
  const { supervisor, workers, surfaces, events, sink, advance, last } = harness();
  supervisor.start(highlight, sink);
  last().emit({ type: "ready", subscriptions: ["Edited"] });
  last().heartbeat.enter();
  advance(LIMITS.budgetMs);
  assert.equal(workers[0]!.terminated, false);
  advance(LIMITS.pollMs);
  assert.equal(workers[0]!.terminated, true);
  assert.deepEqual(events, ["ready", `failed:${OVER_BUDGET_MESSAGE}`]);
  assert.equal(workers.length, 2);
  assert.equal(surfaces.length, 2);
  assert.notEqual(workers[1]!.heartbeat.buffer, workers[0]!.heartbeat.buffer);
});

test("a helper that keeps making progress, or idles, is never terminated", () => {
  const { supervisor, workers, sink, advance, last } = harness();
  supervisor.start(highlight, sink);
  last().emit({ type: "ready", subscriptions: ["Edited"] });
  const heartbeat = last().heartbeat;
  for (let frame = 0; frame < 20; frame++) {
    heartbeat.enter();
    advance(LIMITS.budgetMs - 2 * LIMITS.pollMs);
    heartbeat.leave();
    advance(LIMITS.pollMs);
  }
  advance(60 * LIMITS.budgetMs);
  assert.equal(workers[0]!.terminated, false);
  assert.equal(workers.length, 1);
});

test("a helper stuck before setup finishes stays stopped", () => {
  const { supervisor, workers, timers, events, sink, advance, last } = harness();
  supervisor.start(highlight, sink);
  last().heartbeat.enter();
  advance(LIMITS.budgetMs + LIMITS.pollMs);
  assert.deepEqual(events, [`failed:${OVER_BUDGET_MESSAGE}`]);
  assert.equal(workers.length, 1);
  assert.equal(timers.every((t) => !t.active), true);
});

test("a helper that overruns again after every restart stops restarting", () => {
  const { supervisor, workers, events, sink, advance, last } = harness();
  supervisor.start(highlight, sink);
  for (let attempt = 0; attempt <= MAX_RESTARTS; attempt++) {
    last().emit({ type: "ready", subscriptions: [] });
    last().heartbeat.enter();
    advance(LIMITS.budgetMs + LIMITS.pollMs);
  }
  assert.equal(workers.length, MAX_RESTARTS + 1);
  assert.equal(workers.every((w) => w.terminated), true);
  assert.equal(events.filter((e) => e === `failed:${OVER_BUDGET_MESSAGE}`).length, MAX_RESTARTS + 1);
  supervisor.start(highlight, sink);
  assert.equal(workers.length, MAX_RESTARTS + 2);
  assert.equal(last().terminated, false);
});

test("stop terminates the worker, cancels its clocks and ignores its late messages", () => {
  const { supervisor, workers, timers, events, sink, advance, last } = harness();
  supervisor.start(interactive, sink);
  const worker = last();
  worker.emit({ type: "ready", subscriptions: [] });
  worker.heartbeat.enter();
  supervisor.reload(new Uint8Array([1]));
  supervisor.stop();
  assert.equal(worker.terminated, true);
  assert.equal(timers.every((t) => !t.active), true);
  worker.emit({ type: "ready", subscriptions: ["Tick"] });
  worker.onerror?.({ message: "late" });
  advance(10 * LIMITS.budgetMs);
  assert.deepEqual(events, ["ready"]);
  assert.equal(workers.length, 1);
});

test("starting a program stops the previous one", () => {
  const { supervisor, workers, sink } = harness();
  supervisor.start(interactive, sink);
  supervisor.start(once, sink);
  assert.equal(workers[0]!.terminated, true);
  assert.equal(workers[1]!.terminated, false);
});

test("worker messages reach the sink and a worker error is reported as a failure", () => {
  const { supervisor, events, sink, last } = harness();
  supervisor.start(once, sink);
  last().emit({ type: "output", lines: ["a", "b"] });
  last().emit({ type: "finished" });
  last().emit({ type: "failed", message: "first of an empty list" });
  last().onerror?.({ message: "boom" });
  last().onerror?.({});
  assert.deepEqual(events, [
    "output:a|b",
    "finished",
    "failed:first of an empty list",
    "failed:your program stopped: boom",
    "failed:your program stopped: the worker failed",
  ]);
});

test("input reaches only a ready worker and only events its program subscribed to", () => {
  const { supervisor, sink, last } = harness();
  supervisor.start(interactive, sink);
  assert.equal(supervisor.wants("KeyDown"), false);
  supervisor.input({ kind: "KeyDown", key: "a" });
  assert.deepEqual(last().inputs, []);
  last().emit({ type: "ready", subscriptions: ["KeyDown", "PointerDown"] });
  assert.equal(supervisor.wants("KeyDown"), true);
  assert.equal(supervisor.wants("KeyUp"), false);
  supervisor.input({ kind: "KeyDown", key: "a" });
  supervisor.input({ kind: "KeyUp", key: "a" });
  supervisor.input({ kind: "PointerDown", x: 1, y: 2 });
  assert.deepEqual(last().inputs, [
    { kind: "KeyDown", key: "a" },
    { kind: "PointerDown", x: 1, y: 2 },
  ]);
  supervisor.stop();
  assert.equal(supervisor.wants("KeyDown"), false);
  supervisor.input({ kind: "KeyDown", key: "b" });
  assert.equal(last().inputs.length, 2);
});

const reloaded = new Uint8Array([1]);

test("a reload goes to a ready interactive program and its outcome reaches the sink", () => {
  const { supervisor, events, sink, last } = harness();
  const outcomes: unknown[] = [];
  assert.equal(supervisor.reload(reloaded), false);
  supervisor.start(interactive, { ...sink, onReloaded: (o) => outcomes.push(o), onReloadFailed: (m) => outcomes.push(m) });
  last().emit({ type: "ready", subscriptions: [] });
  assert.equal(supervisor.reload(reloaded), true);
  assert.deepEqual(last().posted.at(-1)!.message, { type: "reload", module: reloaded });
  last().emit({
    type: "reloaded",
    outcome: "reset",
    reason: { kind: "field_added", args: ["spin"] },
    subscriptions: ["KeyDown"],
  });
  last().emit({ type: "reloaded", outcome: "refreshed", subscriptions: ["KeyDown"] });
  last().emit({ type: "reload_failed", message: "no" });
  assert.deepEqual(outcomes, [
    { outcome: "reset", reason: { kind: "field_added", args: ["spin"] } },
    { outcome: "refreshed" },
    "no",
  ]);
  assert.equal(supervisor.wants("KeyDown"), true);
  assert.deepEqual(events, ["ready"]);
});

test("a run-once program takes no reload", () => {
  const { supervisor, sink, last } = harness();
  supervisor.start(once, sink);
  last().emit({ type: "ready", subscriptions: [] });
  assert.equal(supervisor.reload(reloaded), false);
});

const moduleOf = (worker: FakeWorker) => (worker.posted[0]!.message as Extract<ToWorker, { type: "run" }>).module;
const reloads = (worker: FakeWorker) =>
  worker.posted.flatMap((p) => (p.message.type === "reload" ? [p.message.module] : []));

test("a worker that does not hear a reload is replaced, and the new module starts over", () => {
  const { supervisor, workers, events, sink, advance, last } = harness(USER);
  const outcomes: unknown[] = [];
  supervisor.start(interactive, { ...sink, onReloaded: (o) => outcomes.push(o) });
  last().emit({ type: "ready", subscriptions: [] });
  assert.equal(supervisor.reload(reloaded), true);
  advance(USER.reloadGraceMs);
  assert.equal(workers[0]!.terminated, true);
  assert.equal(workers.length, 2);
  assert.equal(moduleOf(last()), reloaded);
  assert.deepEqual(outcomes, [{ outcome: "reset", reason: { kind: "still_running", args: [] } }]);
  assert.deepEqual(events, ["ready"]);
  advance(10 * USER.reloadGraceMs);
  assert.equal(workers.length, 2);
});

test("a worker that hears each reload is kept, however long the reload then takes", () => {
  const { supervisor, workers, sink, advance, last } = harness(USER);
  supervisor.start(interactive, sink);
  last().emit({ type: "ready", subscriptions: [] });
  supervisor.reload(reloaded);
  supervisor.reload(reloaded);
  last().emit({ type: "reloading" });
  advance(USER.reloadGraceMs - 100);
  last().emit({ type: "reloading" });
  advance(10 * USER.reloadGraceMs);
  assert.equal(workers.length, 1);
});

test("a reload of a program still starting waits for ready, and only the newest is sent", () => {
  const { supervisor, workers, sink, last } = harness(USER);
  const newer = new Uint8Array([2]);
  supervisor.start(interactive, sink);
  assert.equal(supervisor.reload(reloaded), true);
  supervisor.reload(newer);
  assert.deepEqual(reloads(last()), []);
  last().emit({ type: "ready", subscriptions: [] });
  assert.deepEqual(reloads(last()), [newer]);
  assert.equal(workers.length, 1);
});

test("a reload of a program spinning in setup replaces it", () => {
  const { supervisor, workers, sink, advance, last } = harness(USER);
  supervisor.start(interactive, sink);
  supervisor.reload(reloaded);
  advance(USER.reloadGraceMs);
  assert.equal(workers[0]!.terminated, true);
  assert.equal(moduleOf(last()), reloaded);
});

test("a program that trapped before it was ready takes no reload, nor one already waiting", () => {
  const { supervisor, workers, sink, advance, last } = harness(USER);
  supervisor.start(interactive, sink);
  supervisor.reload(reloaded);
  last().emit({ type: "failed", message: "no" });
  assert.equal(supervisor.reload(reloaded), false);
  advance(10 * USER.reloadGraceMs);
  assert.equal(workers.length, 1);
});

test("a document program's answers reach the sink with their ticket, and its input is routed by event", () => {
  const { supervisor, last, sink } = harness();
  const heard: Array<[number, string, string[]]> = [];
  supervisor.start(
    { mode: "document", module: new Uint8Array(0), compiler },
    { ...sink, onDoc: (ticket, doc, binds) => heard.push([ticket, doc.text, binds.map((bind) => bind.chord)]) },
  );
  last().emit({ type: "ready", subscriptions: ["Loaded", "Changed"] });
  supervisor.input({ kind: "Loaded", text: "x" }, 1);
  supervisor.input({ kind: "Pressed", base: 0, chord: "Enter", time: 0 }, 2);
  assert.deepEqual(last().inputs, [{ kind: "Loaded", text: "x" }]);
  last().emit({
    type: "doc",
    ticket: 1,
    doc: { rev: 1, text: "x", anchor: 0, head: 0, canUndo: false, canRedo: false },
    binds: [{ chord: "Enter", label: "New line" }],
  });
  assert.deepEqual(heard, [[1, "x", ["Enter"]]]);
});
