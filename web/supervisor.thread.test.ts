// The supervisor against real threads: node's worker_threads stand in for Web
// Workers, so this checks what fakes cannot, that a worker spinning inside wasm
// is killed from outside.
// The browser's own Worker, OffscreenCanvas and rendering are not covered here.

import assert from "node:assert/strict";
import test from "node:test";
import { compile, compileLive } from "./compile.ts";
import { compiler } from "./test-compiler.ts";
import type { Job } from "./supervisor.ts";
import { harness } from "./thread-harness.fixture.ts";

async function job(mode: Job["mode"], source: string, build = compile): Promise<Job> {
  const result = await build(compiler, source);
  if (!result.ok) assert.fail(result.diagnostics);
  return { mode, module: result.module, compiler };
}

const SPIN = "spin = program(n) do if n < 0 then n else spin(n + 1) done done";
const TICKS = `init = {t: 0}
update = program(model, event) do
  match event do Tick(dt) then {t: model.t + 1} else model done
done
draw = program(model) do [Line({x1: 0, y1: 0, x2: model.t, y2: 5, color: "red"})] done
`;
const SPINS_ON_TICK = `${SPIN}
init = {n: 0}
update = program(model, event) do
  match event do Tick(dt) then {n: spin(0)} else model done
done
draw = program(model) do [] done
`;

// Long enough for the program to be well inside its endless call.
const settle = () => new Promise((wake) => setTimeout(wake, 800));

test("nothing but Stop ends a thread spinning inside update, and Stop ends it", async () => {
  const { supervisor, threads, events, sink, until } = harness();
  supervisor.start(await job("interactive", SPINS_ON_TICK), sink);
  await until(() => events.includes("ready"));
  await settle();
  assert.deepEqual(events, ["ready"]);
  assert.equal(threads.length, 1);
  supervisor.stop();
  await threads[0]!.exited;
});

test("Stop ends a spinning run-once program, and the next run succeeds", async () => {
  const { supervisor, threads, events, sink, until } = harness();
  supervisor.start(await job("once", `${SPIN}\nspin(0)`), sink);
  await settle();
  assert.equal(events.length, 0);
  supervisor.stop();
  await threads[0]!.exited;
  supervisor.start(await job("once", "print(1 + 1)"), sink);
  await until(() => events.includes("finished"));
  assert.deepEqual(events, ["output:2", "finished"]);
  supervisor.stop();
  await threads[1]!.exited;
});

test("a reload replaces a thread too busy to hear it, and the new version starts over", async () => {
  const { supervisor, threads, events, sink, until } = harness({ reloadGraceMs: 300 });
  supervisor.start(await job("interactive", SPINS_ON_TICK, compileLive), sink);
  await until(() => events.includes("ready"));
  await settle();
  assert.equal(supervisor.reload((await job("interactive", TICKS, compileLive)).module), true);
  await threads[0]!.exited;
  await until(() => events.filter((e) => e === "ready").length === 2);
  assert.deepEqual(events, ["ready", "reloaded:reset:still_running", "ready"]);
  supervisor.stop();
  await threads[1]!.exited;
});

test("a reload of a program that hears it keeps the thread", async () => {
  const { supervisor, threads, events, sink, until } = harness({ reloadGraceMs: 300 });
  supervisor.start(await job("interactive", TICKS, compileLive), sink);
  await until(() => events.includes("ready"));
  supervisor.reload((await job("interactive", TICKS, compileLive)).module);
  await until(() => events.length === 2);
  await settle();
  assert.deepEqual(events, ["ready", "reloaded:refreshed:"]);
  assert.equal(threads.length, 1);
  supervisor.stop();
  await threads[0]!.exited;
});
