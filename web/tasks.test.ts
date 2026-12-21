// The scheduler's rules (ADR 0048), checked without a worker: the same cases goat_tasks
// checks in Rust, so the page and the native hosts cannot drift apart.

import assert from "node:assert/strict";
import test from "node:test";
import { type Halt, Halted, type Outcome, type Reply, ROOT, type Role, type Schedule, Tasks } from "./tasks.ts";
import { policy } from "./test-compiler.ts";

const WORDS = { maxTasks: policy.tasks.maxTasks, tooManyTasks: policy.tasks.tooManyTasks };

interface Seat {
  live: number;
}

function world(schedule?: Schedule, references = () => 1) {
  const tasks = new Tasks<Seat>({ release: () => references() }, WORDS, schedule);
  tasks.enterRoot();
  const start = () => {};
  // Calls `name` and returns a cell that holds the outcome once the call is answered.
  const call = (role: Role, name: string, ...args: number[]) => {
    const cell: { outcome?: Outcome<Reply> } = {};
    tasks.call(role, name, args, start, (outcome) => (cell.outcome = outcome));
    return cell;
  };
  const answered = (cell: { outcome?: Outcome<Reply> }): Reply => {
    assert.ok(cell.outcome?.ok, `expected an answer, got ${JSON.stringify(cell.outcome)}`);
    return cell.outcome.value;
  };
  const halted = (cell: { outcome?: Outcome<Reply> }): Halt => {
    assert.ok(cell.outcome && !cell.outcome.ok, "expected the call to halt");
    return cell.outcome.halt;
  };
  const channel = (role: Role = ROOT, limit = -1) => {
    const reply = answered(call(role, "channel-new", limit));
    assert.equal(reply.kind, "handle");
    return (reply as { id: number }).id;
  };
  const task = () => {
    const reply = answered(call(ROOT, "task-new"));
    return (reply as { id: number }).id;
  };
  return { tasks, call, answered, halted, channel, task };
}

test("a message sent is a message received, in order", () => {
  const { call, answered, channel } = world();
  const c = channel();
  for (let sent = 0; sent < 2; sent++) {
    answered(call(ROOT, "channel-send", c));
    answered(call(ROOT, "channel-done", c, 1));
  }
  answered(call(ROOT, "channel-receive", c));
  answered(call(ROOT, "channel-done", c, -1));
  assert.deepEqual(answered(call(ROOT, "channel-poll", c)), { kind: "bool", value: true });
});

test("a receive nobody can answer is stuck, and the root says what it waits for", () => {
  const { call, halted, channel } = world();
  const c = channel();
  const stuck = halted(call(ROOT, "channel-receive", c));
  assert.deepEqual(stuck, { kind: "stuck" });
  assert.equal(Tasks.halted(ROOT, stuck, policy.tasks.waitingForAMessage), policy.tasks.waitingForAMessage);
  assert.equal(Tasks.halted(0, stuck, policy.tasks.waitingForAMessage), null);
});

test("a receive waits while another thread can still send, and wakes on the send", () => {
  const { tasks, call, answered, channel, task } = world();
  const c = channel();
  const id = task();
  tasks.begin(id, 8);
  const waiting = call(ROOT, "channel-receive", c);
  assert.equal(waiting.outcome, undefined);
  answered(call(id, "channel-send", c));
  answered(call(id, "channel-done", c, 1));
  answered(waiting);
});

test("a bounded channel makes a send wait until a receive makes room", () => {
  const { tasks, call, answered, channel, task } = world();
  const c = channel(ROOT, 1);
  const id = task();
  tasks.begin(id, 8);
  answered(call(ROOT, "channel-send", c));
  answered(call(ROOT, "channel-done", c, 1));
  const full = call(ROOT, "channel-send", c);
  assert.equal(full.outcome, undefined);
  answered(call(id, "channel-receive", c));
  answered(call(id, "channel-done", c, -1));
  answered(full);
});

test("two threads that wait on each other are stuck, and the second to wait finds it", () => {
  const { tasks, call, halted, channel, task } = world();
  const [a, b] = [channel(), channel()];
  const id = task();
  tasks.begin(id, 8);
  const root = call(ROOT, "channel-receive", a);
  assert.equal(root.outcome, undefined);
  assert.deepEqual(halted(call(id, "channel-receive", b)), { kind: "stuck" });
  assert.deepEqual(halted(root), { kind: "stuck" });
});

test("a task nobody held that traps stops the program, and the root hears the message", () => {
  const { tasks, call, halted, channel, task } = world(undefined, () => 1);
  const c = channel();
  const id = task();
  tasks.begin(id, 8);
  const waiting = call(ROOT, "channel-receive", c);
  tasks.trapped(id, "boom");
  assert.deepEqual(halted(waiting), { kind: "stopped", message: "boom" });
  assert.equal(tasks.stopped, "boom");
});

test("a task someone holds that traps tells whoever receives from it, and not the program", () => {
  const { tasks, call, halted, answered, task } = world(undefined, () => 2);
  const id = task();
  tasks.begin(id, 8);
  const waiting = call(ROOT, "task-wait", id);
  tasks.trapped(id, "boom");
  assert.deepEqual(halted(waiting), { kind: "trap", message: "boom" });
  assert.equal(tasks.stopped, null);
  assert.deepEqual(answered(call(ROOT, "task-drop", id)), { kind: "unit" });
  assert.equal(tasks.stopped, null);
});

test("the last holder of a trapped task's handle that never received stops the program", () => {
  const { tasks, call, answered, task } = world(undefined, () => 2);
  const id = task();
  tasks.begin(id, 8);
  tasks.trapped(id, "boom");
  answered(call(ROOT, "task-drop", id));
  assert.equal(tasks.stopped, "boom");
});

test("the 257th running task traps with the limit", () => {
  const { tasks } = world();
  for (let id = 0; id < policy.tasks.maxTasks; id++) tasks.begin(id, 8);
  assert.throws(
    () => tasks.begin(policy.tasks.maxTasks, 8),
    (e: unknown) => e instanceof Halted && e.halt.kind === "trap" && e.halt.message === policy.tasks.tooManyTasks,
  );
  assert.equal(tasks.running, policy.tasks.maxTasks);
});

test("a finished task leaves its seat for the next, and a task that started late finds it", () => {
  const { tasks, task } = world();
  const [first, second] = [task(), task()];
  assert.equal(tasks.begin(first, 8), undefined);
  tasks.finish(first, { live: 3 });
  assert.deepEqual(tasks.begin(second, 8), { live: 3 });
  assert.equal(tasks.withIdle((idle) => idle.length), 0);
});

test("settle waits for the tasks the root left, and reports what stopped the program", () => {
  const { tasks, task } = world();
  const id = task();
  tasks.begin(id, 8);
  tasks.leaveRoot();
  let settled: Outcome<string | null> | undefined;
  tasks.settle((outcome) => (settled = outcome));
  assert.equal(settled, undefined);
  tasks.finish(id, { live: 0 });
  assert.deepEqual(settled, { ok: true, value: null });
});

test("under a budget of one thread a task waits for the root to wait", () => {
  const { tasks, call, answered, channel, task } = world({ kind: "threads", limit: 1 });
  const c = channel();
  const id = task();
  tasks.begin(id, 8);
  let entered = false;
  tasks.enterTask(id, () => (entered = true));
  assert.equal(entered, false);
  const waiting = call(ROOT, "channel-receive", c);
  assert.equal(entered, true);
  answered(call(id, "channel-send", c));
  answered(call(id, "channel-done", c, 1));
  // The root has its message but needs a permit again, which the task gives up when it ends.
  assert.equal(waiting.outcome, undefined);
  tasks.finish(id, { live: 0 });
  answered(waiting);
});

test("under the deterministic scheduler a task starts when the baton reaches it", () => {
  const { tasks, call, answered, channel, task } = world({ kind: "deterministic" });
  const c = channel();
  const id = task();
  tasks.begin(id, 8);
  let entered = false;
  tasks.enterTask(id, () => (entered = true));
  assert.equal(entered, false);
  // The root polls: it hands the baton over and gets it back once the task has waited or ended.
  const poll = call(ROOT, "channel-poll", c);
  assert.equal(entered, true);
  assert.equal(poll.outcome, undefined);
  tasks.finish(id, { live: 0 });
  assert.deepEqual(answered(poll), { kind: "bool", value: false });
});
