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

async function ends(source: string, schedule?: Schedule): Promise<string[]> {
  const { supervisor, threads, events, sink, until } = harness();
  supervisor.start({ mode: "once", module: await build(source, "threads"), compiler, schedule }, sink);
  await until(() => events.some((e) => e.startsWith("finished") || e.startsWith("failed")));
  supervisor.stop();
  await Promise.all(threads.map((thread) => thread.exited));
  return events;
}

// A failed task's blocks stay allocated, so a run that contains one doesn't report `finished:0`.
const printed = (events: string[]): string[] => {
  assert.equal(events.length, 2, events.join(", "));
  assert.match(events[1]!, /^finished:\d+$/);
  return events[0]!.replace(/^output:/, "").split("|");
};

const FAILING = `fail = program(why) do spawn(program() do if true then trap(why) else 1 done done) done
say = program(job) do match job.receive() do Ok(n) then print(n) Err(why) then print(why) done done`;

for (const [setting, schedule] of SETTINGS) {
  test(`a failed task answers Err, over ${setting}`, async () => {
    const source = `${FAILING}
job = fail(join_text("né ", "boom"));
say(job);
say(job);
print(job.try_receive());
print(spawn(program() do 1 // 0 done).receive());
part = program(xs) do [a, b] = xs; a + b done
print(spawn(program() do part([1]) done).receive());
one = fail("one");
two = fail("two");
say(one);
say(two);
waiter = spawn(program() do say(fail("inner")); 7 done);
say(waiter);
handles = channel();
handles.send(fail("sent along"));
reader = spawn(program() do say(handles.receive()); 8 done);
say(reader);
print("still running")`;
    assert.deepEqual(printed(await ends(source, schedule)), [
      "né boom",
      "né boom",
      'Some(Err("né boom"))',
      'Err("division by zero")',
      'Err("this list has 1 item but the pattern takes 2")',
      "one",
      "two",
      "inner",
      "7",
      "sent along",
      "8",
      "still running",
    ]);
  });
}

test("a task's words longer than the page's answer block arrive whole", async () => {
  const source = `${FAILING}
double = program(text, n) do if n == 0 then text else double(join_text(text, text), n - 1) done done
job = fail(double("é", 12));
match job.receive() do Ok(n) then print(n) Err(why) then print(byte_length(why)) done`;
  assert.deepEqual(printed(await ends(source)), ["8192"]);
});

test("a task's host call the page refuses is its failure", async () => {
  const [why] = printed(await ends("print(spawn(program() do forward(1) done).receive())"));
  assert.equal(why, `Err("${policy.tasks.cannotUse}turtle.forward")`);
});

test("a failed task keeps what its unfinished calls held, and its seat goes to the next", async () => {
  const events = await ends(`fail = program(n) do
  if n > 0 then
    job = spawn(program() do trap(join_text("n", "o")) done);
    ignored = job.receive();
    fail(n - 1)
  else 0 done
done
print(fail(100))`);
  // One block each: the text `trap` was given, which the stopped call still held.
  assert.deepEqual(events, ["output:0", "finished:100"]);
});

test("a failed task leaves nothing of its own allocated", async () => {
  for (const rounds of [1, 20]) {
    const events = await ends(`always = program() do true done
hear = program(job) do
  ignored = job.receive();
  ignored_again = job.try_receive();
  0
done
go = program(i, n) do
  if i < n then
    hear(spawn(program() do 1 // 0 done));
    hear(spawn(program() do i // 0 done));
    hear(spawn(program() do if always() then trap("no") else 1 done done));
    go(i + 1, n)
  else n done
done
print(go(0, ${rounds}))`);
    assert.deepEqual(events, [`output:${rounds}`, "finished:0"], String(rounds));
  }
});

test("a task that runs out of stack still stops the program", async () => {
  const source = `deep = program(n) do if n == 0 then 0 else 1 + deep(n - 1) done done
job = spawn(program() do deep(100000000) done)
match job.receive() do Ok(n) then print(n) Err(why) then print(why) done`;
  assert.deepEqual(await ends(source), ["failed:your program stopped: the program called itself too deeply"]);
});

test("a failed task nobody listens to still stops the program", async () => {
  for (const source of [
    'spawn(program() do trap("boom") done);\ntalk = channel();\ntalk.receive()',
    `${FAILING}\njob = fail("boom");\nprint("never looked")`,
  ]) {
    const events = await ends(source);
    assert.match(events.at(-1)!, /^failed:.*boom/);
  }
});

test("unwrapping a failed task stops the program with its words", async () => {
  const events = await ends(`${FAILING}\njob = fail("boom");\nprint(unwrap(job.receive()))`);
  assert.deepEqual(events, ["failed:your program stopped: boom"]);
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

const STOPS = "your program stopped: division by zero";
// Printing a list this deep runs out of stack partway through its line.
const DEEP = `tag Pile = Nil | Cons(_, Pile)
build = program(n, pile) do if n == 0 then pile else build(n - 1, Cons(1, pile)) done done`;

async function printedBeforeStopping(source: string, tasks: Tasking): Promise<{ lines: string[]; failure: string }> {
  const { supervisor, threads, events, sink, until } = harness();
  supervisor.start({ mode: "once", module: await build(source, tasks), compiler }, sink);
  await until(() => events.some((e) => e.startsWith("failed")));
  supervisor.stop();
  await Promise.all(threads.map((thread) => thread.exited));
  assert.equal(events.length, 2, events.join(", "));
  assert.match(events[0]!, /^output:/);
  return { lines: events[0]!.slice("output:".length).split("|"), failure: events[1]!.slice("failed:".length) };
}

for (const tasks of ["plain", "threads"] as const) {
  test(`the ${tasks} module shows what it printed before it stopped, and then the error`, async () => {
    const source = 'print("plain");\nprint([1, 2]);\nprint(1 // 0)';
    assert.deepEqual(await printedBeforeStopping(source, tasks), { lines: ["plain", "[1, 2]"], failure: STOPS });
  });

  test(`the ${tasks} module shows the line it was printing when it stopped`, async () => {
    const source = `${DEEP}\nprint("first");\nprint(build(1000000, Nil))`;
    const { lines, failure } = await printedBeforeStopping(source, tasks);
    assert.equal(failure, "your program stopped: the program called itself too deeply");
    assert.equal(lines.length, 2);
    assert.equal(lines[0], "first");
    assert.match(lines[1]!, /^Cons\(1, Cons\(1, /);
  });
}

test("lines from tasks that had printed are shown when the program stops", async () => {
  const source = `talk = channel();
spawn(program() do print("in a task"); talk.send(1) done);
talk.receive();
print("in the root");
print(1 // 0)`;
  assert.deepEqual(await printedBeforeStopping(source, "threads"), {
    lines: ["in a task", "in the root"],
    failure: STOPS,
  });
});

test("a task that stops the program leaves out the line it was printing, as goat run does", async () => {
  const source = `${DEEP}
job = spawn(program() do print("in a task"); print(build(1000000, Nil)) done);
print(job.receive())`;
  assert.deepEqual((await printedBeforeStopping(source, "threads")).lines, ["in a task"]);
});

// A program printing in a loop sends more lines than the page can lay out promptly.
test("Stop shows none of what a program with tasks had printed", async () => {
  const { supervisor, threads, events, sink, until } = harness();
  const source = `${SPIN}
talk = channel();
spawn(program() do print("in a task"); talk.send(1); spin(0) done);
talk.receive();
print("in the root");
spin(0)`;
  supervisor.start({ mode: "once", module: await build(source, "threads"), compiler }, sink);
  await until(() => threads.length >= 2);
  await new Promise((wake) => setTimeout(wake, 800));
  assert.deepEqual(events, []);
  supervisor.stop();
  await Promise.all(threads.map((thread) => thread.exited));
  assert.deepEqual(events, []);
});
