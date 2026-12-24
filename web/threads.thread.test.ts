// A threaded program against real threads: node's worker_threads stand in for Web Workers, so
// this checks what fakes cannot. The workers share one memory, the page's scheduler answers
// their blocking calls, Stop ends a task that spins, and the whole group exits.
// The browser's own Worker, OffscreenCanvas and cross-origin isolation are not covered here.

import assert from "node:assert/strict";
import test from "node:test";
import { type Tasking, compile } from "./compile.ts";
import { KAHN } from "./kahn.fixture.ts";
import { run } from "./runtime.ts";
import { MAX_PAGES, importedMemory, isThreadedModule, newSharedMemory } from "./shared-memory.ts";
import type { Job } from "./supervisor.ts";
import type { Schedule } from "./tasks.ts";
import { compiler, policy } from "./test-compiler.ts";
import { harness } from "./thread-harness.fixture.ts";

async function build(source: string, tasks: Tasking): Promise<Job["module"]> {
  const result = await compile(compiler, source, "turtle", false, tasks);
  if (!result.ok) assert.fail(result.diagnostics);
  return result.module;
}

const SETTINGS: Array<[string, Schedule]> = [
  ["free", { kind: "free" }],
  ["2 workers", { kind: "threads", limit: 2 }],
  ["8 workers", { kind: "threads", limit: 8 }],
  ["deterministic", { kind: "deterministic" }],
];

for (const { name, source } of KAHN) {
  for (const [setting, schedule] of SETTINGS) {
    test(`${name} prints what the plain module prints, over ${setting}, and leaks nothing`, async () => {
      const expected = (await run(await build(source, "plain"))).output;
      const { supervisor, threads, events, sink, until } = harness();
      supervisor.start({ mode: "once", module: await build(source, "threads"), compiler, schedule }, sink);
      await until(() => events.some((e) => e.startsWith("finished") || e.startsWith("failed")));
      assert.deepEqual(events, [`output:${expected.join("|")}`, "finished:0"]);
      supervisor.stop();
      await Promise.all(threads.map((thread) => thread.exited));
    });
  }
}

const SPIN = "spin = program(n) do if n < 0 then n else spin(n + 1) done done";
const SPINNING_TASK = `${SPIN}
job = spawn(program() do spin(0) done)
print(job.receive())`;

test("Stop ends a task that spins, every worker of the program exits, and the next run succeeds", async () => {
  const { supervisor, threads, events, sink, until } = harness();
  supervisor.start({ mode: "once", module: await build(SPINNING_TASK, "threads"), compiler }, sink);
  await until(() => threads.length >= 2);
  await new Promise((wake) => setTimeout(wake, 800));
  assert.equal(events.length, 0);
  supervisor.stop();
  await Promise.all(threads.map((thread) => thread.exited));
  const spawned = threads.length;

  supervisor.start({ mode: "once", module: await build("print(1 + 1)", "threads"), compiler }, sink);
  await until(() => events.includes("finished:0"));
  assert.deepEqual(events, ["output:2", "finished:0"]);
  supervisor.stop();
  await Promise.all(threads.slice(spawned).map((thread) => thread.exited));
});

test("a task the computer will not start is the program's trap", async () => {
  const { supervisor, threads, events, sink, until } = harness({}, (spawned) => spawned < 1);
  const module = await build("job = spawn(program() do 1 done)\nprint(job.receive())", "threads");
  supervisor.start({ mode: "once", module, compiler }, sink);
  await until(() => events.length > 0);
  assert.deepEqual(events, ["failed:your program stopped: the computer wouldn't start a task: no more threads"]);
  supervisor.stop();
  await Promise.all(threads.map((thread) => thread.exited));
});

test("a task that traps stops the program, and every worker exits", async () => {
  const { supervisor, threads, events, sink, until } = harness();
  const module = await build('job = spawn(program() do trap("boom") done)\nprint(job.receive())', "threads");
  supervisor.start({ mode: "once", module, compiler }, sink);
  await until(() => events.length > 0);
  assert.equal(events.length, 1);
  assert.match(events[0]!, /^failed:.*boom/);
  supervisor.stop();
  await Promise.all(threads.map((thread) => thread.exited));
});

test("a task that traps with a computed message stops the program with that text", async () => {
  const { supervisor, threads, events, sink, until } = harness();
  const source = 'why = join_text("né ", "boom")\njob = spawn(program() do trap(join_text(why, "!")) done)\nprint(job.receive())';
  supervisor.start({ mode: "once", module: await build(source, "threads"), compiler }, sink);
  await until(() => events.length > 0);
  assert.deepEqual(events, ["failed:your program stopped: né boom!"]);
  supervisor.stop();
  await Promise.all(threads.map((thread) => thread.exited));
});

test("a receive nobody can answer stops the root with what it waits for, and every worker exits", async () => {
  const { supervisor, threads, events, sink, until } = harness();
  const module = await build("talk = channel();\nspawn(program() do talk.receive() done);\ntalk.receive()", "threads");
  supervisor.start({ mode: "once", module, compiler }, sink);
  await until(() => events.length > 0);
  assert.deepEqual(events, [`failed:your program stopped: ${policy.tasks.waitingForAMessage}`]);
  supervisor.stop();
  await Promise.all(threads.map((thread) => thread.exited));
});

test("a program's workers share one memory with a declared maximum", async () => {
  const module = await build("print(1)", "threads");
  assert.equal(isThreadedModule(module), true);
  assert.equal(isThreadedModule(await build("print(1)", "plain")), false);
  assert.equal(importedMemory(module)?.shared, true);
  const memory = newSharedMemory(module);
  const size = () => (memory.buffer as unknown as SharedArrayBuffer).byteLength;
  assert.ok((memory.buffer as unknown) instanceof SharedArrayBuffer);
  const pages = size() / 65536;
  assert.throws(() => memory.grow(MAX_PAGES - pages + 1), RangeError);
  memory.grow(MAX_PAGES - pages);
  assert.equal(size(), MAX_PAGES * 65536);
});

test("a page that is not cross-origin isolated runs a task at spawn, and a task that would wait says so", async () => {
  const module = await build("talk = channel();\nspawn(program() do talk.receive() done)", "page");
  await assert.rejects(run(module), { message: "tasks can't wait for messages here" });
  const finishing = await build("job = spawn(program() do 6 * 7 done)\nprint(job.receive())", "page");
  assert.deepEqual((await run(finishing)).output, ["Ok(42)"]);
});
