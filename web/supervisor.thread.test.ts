// The supervisor against real threads: node's worker_threads stand in for Web
// Workers, so this checks what fakes cannot, that a worker spinning inside wasm
// is killed from outside while the heartbeat crosses a real SharedArrayBuffer.
// The browser's own Worker, OffscreenCanvas and rendering are not covered here.

import assert from "node:assert/strict";
import test from "node:test";
import { compile } from "./compile.ts";
import { compiler, policy } from "./test-compiler.ts";
import { type Job, RUN_ONCE_STOPPED_MESSAGE } from "./supervisor.ts";
import { harness } from "./thread-harness.fixture.ts";


async function job(mode: Job["mode"], source: string): Promise<Job> {
  const result = await compile(compiler, source);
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

test("a thread spinning inside update is terminated, reported stuck, and restarted from init", async () => {
  const { supervisor, threads, events, sink, until } = harness({ frameMs: 300, onceMs: 5000 });
  supervisor.start(await job("interactive", SPINS_ON_TICK), sink);
  await until(() => events.includes(`failed:${policy.stuckMessage}`));
  await threads[0]!.exited;
  await until(() => events.filter((e) => e === "ready").length >= 2);
  assert.equal(threads.length >= 2, true);
  supervisor.stop();
  await Promise.all(threads.map((t) => t.exited));
});

test("a thread spinning in a run-once program is terminated at the whole-program deadline", async () => {
  const { supervisor, threads, events, sink, until } = harness({ frameMs: 300, onceMs: 300 });
  supervisor.start(await job("once", `${SPIN}\nspin(0)`), sink);
  await until(() => events.length > 0);
  assert.deepEqual(events, [`failed:${RUN_ONCE_STOPPED_MESSAGE}`]);
  await threads[0]!.exited;
  assert.equal(threads.length, 1);
});

test("a well-behaved program runs frames on a thread for several deadlines and is left alone", async () => {
  const { supervisor, threads, events, sink, until } = harness({ frameMs: 200, onceMs: 5000 });
  supervisor.start(await job("interactive", TICKS), sink);
  await until(() => events.includes("ready"));
  await new Promise((wake) => setTimeout(wake, 800));
  assert.deepEqual(events, ["ready"]);
  assert.equal(threads.length, 1);
  supervisor.stop();
  await threads[0]!.exited;
});
