// What a channel and a task mean for a program whose tasks run in Workers (ADR 0048): the
// browser's half of `goat_tasks`, which the native runtime and wasmtime share in Rust. It
// keeps that crate's rules (stuck detection by counting, the trap-holder rule,
// the deterministic baton and the thread budget) and its names, and differs in one way: a
// Worker's call blocks in `Atomics.wait` and cannot take a lock, so these calls run on one
// thread, the page's. A call that would block is a generator that yields where the Rust
// version waits on its condition variable, and every change that could let a waiter go
// resumes the waiting generators, which re-check as the Rust threads do.

export type Role = number;
export const ROOT: Role = -1;

export type Halt =
  // Every live thread waits: the root reports it, a task ends.
  | { kind: "stuck" }
  // A task nobody held failed, or the root did: the program is over.
  | { kind: "stopped"; message: string }
  // A trap raised in the caller: a spawn the browser refused, or a task's uncontained failure
  // re-raised in the thread that received from it.
  | ({ kind: "trap" } & Failure);

// Why a task stopped, what it said, and whether whoever receives from it reads that as `Err`.
export interface Failure {
  message: string;
  contained: boolean;
}

export type Reply =
  | { kind: "unit" }
  | { kind: "bool"; value: boolean }
  | { kind: "handle"; id: number }
  | { kind: "text"; value: string };

export type Schedule = { kind: "free" } | { kind: "threads"; limit: number } | { kind: "deterministic" };

export const FREE: Schedule = { kind: "free" };

export class Halted extends Error {
  halt: Halt;

  constructor(halt: Halt) {
    super(halt.kind === "stuck" ? "stuck" : halt.message);
    this.halt = halt;
  }
}

export type Outcome<T> = { ok: true; value: T } | { ok: false; halt: Halt };

type Flow<T> = Generator<void, T, void>;

type Poll<T> = { kind: "ready"; value: T } | { kind: "blocked" } | { kind: "busy" };

// What the page does that the state machine cannot: count down the references a task's job
// holds on its cell, and say that a task nobody held stopped the program.
export interface Hooks {
  // Gives up one reference to the object at `address` and returns how many there were before.
  release(address: number): number;
  onStop?(message: string): void;
}

interface Channel {
  // The most messages it holds, or negative for no limit.
  limit: number;
  len: number;
  // Whether a thread is changing the queue between `send`, `receive` or `poll` and `done`.
  held: boolean;
}

interface Task {
  done: boolean;
  // Why the task failed, when someone held its handle to hear it.
  failure: Failure | null;
  // A receive has answered for `failure`, so it is no longer the program's to report.
  heard: boolean;
  // The handle went away before the task ended.
  dropped: boolean;
  // The address of the cell the handle's closures share, whose count says whether any hold it.
  cell: number;
}

const unheard = (task: Task): string | null => (task.heard ? null : (task.failure?.message ?? null));

// A contained failure is the receiver's to read; any other stops the thread that asked.
function answerFor(failure: Failure | null): void {
  if (failure && !failure.contained) throw new Halted({ kind: "trap", ...failure });
}

class Slab<T> {
  #items: Array<T | undefined> = [];
  #free: number[] = [];

  insert(item: T): number {
    const at = this.#free.pop();
    if (at === undefined) return this.#items.push(item) - 1;
    this.#items[at] = item;
    return at;
  }

  get(at: number): T | undefined {
    return this.#items[at];
  }

  *values(): Iterable<T> {
    for (const item of this.#items) if (item !== undefined) yield item;
  }

  remove(at: number): void {
    if (this.#items[at] === undefined) return;
    this.#items[at] = undefined;
    this.#free.push(at);
  }
}

// Which thread may run, in the deterministic scheduler.
class Turns {
  holder: Role | null = null;
  // The live threads in spawn order, the root first.
  order: Role[] = [];

  // Hands the baton from `role` to the next live thread, wrapping round.
  pass(role: Role): void {
    const at = this.order.indexOf(role);
    if (at >= 0) this.holder = this.order[(at + 1) % this.order.length] ?? null;
  }

  // `role` ends; the baton goes to the thread after it if `role` held it.
  leave(role: Role): void {
    const at = this.order.indexOf(role);
    if (at < 0) return;
    const held = this.holder === role;
    this.order.splice(at, 1);
    if (held) this.holder = this.order.length === 0 ? null : (this.order[at % this.order.length] ?? null);
  }
}

// Who may compute, under a thread budget.
class Permits {
  limit: number;
  holders: Role[] = [];
  // The threads waiting for a permit, longest first.
  queue: Role[] = [];

  constructor(limit: number) {
    this.limit = Math.max(1, limit);
  }
}

interface Pending {
  flow: Flow<unknown>;
  done: (outcome: Outcome<never>) => void;
}

// `S` is what the page keeps of a finished task to reuse for the next: its free lists hold
// the blocks other threads released into it.
export class Tasks<S> {
  #hooks: Hooks;
  #turns: Turns | null = null;
  #permits: Permits | null = null;
  // The threads that can still make progress or are waiting: the root, until it ends, and
  // every task that has started and not ended.
  #live = 0;
  #waiting = 0;
  #version = 0;
  #stuck = false;
  #stopped: string | null = null;
  #channels = new Slab<Channel>();
  #tasks = new Slab<Task>();
  #running = 0;
  // The seats of finished tasks, ready for the next one.
  #idle: S[] = [];
  #pending: Pending[] = [];
  #dirty = false;
  #pumping = false;

  constructor(hooks: Hooks, schedule: Schedule = FREE) {
    this.#hooks = hooks;
    if (schedule.kind === "deterministic") this.#turns = new Turns();
    if (schedule.kind === "threads") this.#permits = new Permits(schedule.limit);
  }

  get stopped(): string | null {
    return this.#stopped;
  }

  get running(): number {
    return this.#running;
  }

  // Runs `read` over the seats of finished tasks, once the program has settled.
  withIdle<R>(read: (idle: readonly S[]) => R): R {
    return read(this.#idle);
  }

  // The root starts running.
  enterRoot(): void {
    this.#live += 1;
    if (this.#turns) {
      this.#turns.order.push(ROOT);
      this.#turns.holder = ROOT;
    }
    if (this.#permits) this.#permits.holders.push(ROOT);
  }

  // The root has finished: what is left is tasks, which may be waiting on each other.
  leaveRoot(): void {
    this.#live = Math.max(0, this.#live - 1);
    this.#turns?.leave(ROOT);
    this.#releasePermit(ROOT);
    this.#changed();
    this.#pump();
  }

  // The root trapped: every other thread stops at its next wait.
  abandon(message: string): void {
    this.#stopped ??= message;
    this.#releasePermit(ROOT);
    this.#changed();
    this.#pump();
  }

  // What a call that halted does to the thread that made it: the message it traps with, or
  // null for a task that is stuck or finds the program over, which ends where it is.
  static halted(role: Role, halt: Halt, waiting: string): string | null {
    if (halt.kind === "trap") return halt.message;
    if (role === ROOT) return halt.kind === "stuck" ? waiting : halt.message;
    return null;
  }

  // Waits until the tasks the root left behind have ended, or are stuck on each other; the
  // outcome is what stopped the program: a failed task nobody held, or one whose handle was
  // never received from and is still held by something that will not run again.
  settle(done: (outcome: Outcome<string | null>) => void): void {
    this.#submit(this.#settling(), done);
  }

  // One `goat.<name>` foreign call. `start` runs the thread of `task-start`, given the task's
  // id, the address of its job and the address of its cell; it throws a `Halted` if it cannot.
  call(
    role: Role,
    name: string,
    args: readonly number[],
    start: (id: number, job: number, cell: number) => void,
    done: (outcome: Outcome<Reply>) => void,
  ): void {
    this.#submit(this.#calling(role, name, args, start), done);
  }

  // Task `id`'s new thread starts: it waits for a permit, then for the baton.
  enterTask(id: number, done: (outcome: Outcome<void>) => void): void {
    this.#submit(this.#enteringTask(id), done);
  }

  // Reserves a thread for task `id`, whose cell is at `cell`: throws a `Halted` if the program
  // has stopped, otherwise gives the seat of a finished task for
  // the new thread to reuse, if there is one. The page then starts the thread, or calls
  // `unbegin` if it could not.
  begin(id: number, cell: number): S | undefined {
    if (this.#stopped !== null) throw new Halted({ kind: "stopped", message: this.#stopped });
    this.#running += 1;
    this.#live += 1;
    this.#turns?.order.push(id);
    const task = this.#tasks.get(id);
    if (task) task.cell = cell;
    return this.#idle.pop();
  }

  // The thread for task `id` could not start.
  unbegin(id: number): void {
    this.#running -= 1;
    this.#live -= 1;
    this.#turns?.leave(id);
    this.#pump();
  }

  // Task `id`'s thread returned, leaving `seat` for the next task.
  finish(id: number, seat: S): void {
    this.#running -= 1;
    this.#live -= 1;
    this.#turns?.leave(id);
    this.#releasePermit(id);
    const task = this.#tasks.get(id);
    if (task?.dropped) this.#tasks.remove(id);
    else if (task) task.done = true;
    this.#idle.push(seat);
    this.#changed();
    this.#pump();
  }

  // A task failed, leaving `seat` for the next task if it can be reused. Its job's reference to
  // the cell is released here, since the thread will not run again; if that was the last
  // reference nobody holds the handle, so nothing could ever report the failure and it stops the
  // program. Otherwise the failure waits in the task for whoever receives, and stops the program
  // if the last holder lets go without receiving.
  trapped(id: number, failure: Failure, seat: S | null): void {
    this.#running -= 1;
    this.#live -= 1;
    this.#turns?.leave(id);
    this.#releasePermit(id);
    const task = this.#tasks.get(id);
    const held = task !== undefined && task.cell !== 0 && this.#hooks.release(task.cell) > 1;
    if (task) {
      task.done = true;
      if (held) task.failure = failure;
    }
    const stops = !held && this.#stopped === null;
    if (stops) this.#stopped = failure.message;
    if (seat !== null) this.#idle.push(seat);
    this.#changed();
    this.#pump();
    if (stops) this.#hooks.onStop?.(failure.message);
  }

  #submit<T>(flow: Flow<T>, done: (outcome: Outcome<T>) => void): void {
    this.#pending.push({ flow, done: done as Pending["done"] });
    this.#step(this.#pending[this.#pending.length - 1]!);
    this.#pump();
  }

  // Runs `entry` until it yields or ends, and settles it if it ended.
  #step(entry: Pending): void {
    let outcome: Outcome<never> | undefined;
    try {
      const next = entry.flow.next();
      if (next.done) outcome = { ok: true, value: next.value as never };
    } catch (e) {
      if (!(e instanceof Halted)) throw e;
      outcome = { ok: false, halt: e.halt };
    }
    if (!outcome) return;
    this.#pending.splice(this.#pending.indexOf(entry), 1);
    entry.done(outcome);
  }

  #notifyAll(): void {
    this.#dirty = true;
  }

  // Resumes every waiting call until no change is left to see.
  #pump(): void {
    if (this.#pumping) return;
    this.#pumping = true;
    try {
      while (this.#dirty) {
        this.#dirty = false;
        for (const entry of [...this.#pending]) if (this.#pending.includes(entry)) this.#step(entry);
      }
    } finally {
      this.#pumping = false;
    }
  }

  // Something a waiter might be waiting for happened.
  #changed(): void {
    this.#version += 1;
    this.#waiting = 0;
    this.#notifyAll();
  }

  #over(): Halt | null {
    if (this.#stopped !== null) return { kind: "stopped", message: this.#stopped };
    return this.#stuck ? { kind: "stuck" } : null;
  }

  // Gives up `role`'s permit, if it holds one.
  #releasePermit(role: Role): void {
    const holders = this.#permits?.holders;
    const at = holders?.indexOf(role) ?? -1;
    if (holders && at >= 0) {
      holders.splice(at, 1);
      this.#notifyAll();
    }
  }

  // Takes a permit for `role`, waiting its turn in the queue, when there is a thread budget.
  // Once the program is over no permit is handed out: the waiter leaves the queue.
  *#acquire(role: Role): Flow<void> {
    const permits = this.#permits;
    if (!permits || permits.holders.includes(role)) return;
    permits.queue.push(role);
    for (;;) {
      const over = this.#over();
      if (over) {
        permits.queue = permits.queue.filter((queued) => queued !== role);
        this.#notifyAll();
        throw new Halted(over);
      }
      if (permits.queue[0] === role && permits.holders.length < permits.limit) {
        permits.queue.shift();
        permits.holders.push(role);
        // The next in line may fit as well.
        this.#notifyAll();
        return;
      }
      yield;
    }
  }

  // Blocks until `poll` says ready, counting the caller as waiting while it is blocked.
  *#waitFor<R>(role: Role, poll: () => Poll<R>): Flow<R> {
    let registered: number | null = null;
    let released = false;
    const unregister = () => {
      if (registered === this.#version) this.#waiting -= 1;
    };
    for (;;) {
      const over = this.#over();
      if (over) {
        unregister();
        throw new Halted(over);
      }
      if (!this.#turns || this.#turns.holder === role) {
        const polled = poll();
        if (polled.kind === "ready") {
          unregister();
          if (released) yield* this.#acquire(role);
          return polled.value;
        }
        if (polled.kind === "blocked" && registered !== this.#version) {
          this.#waiting += 1;
          registered = this.#version;
          if (this.#waiting >= this.#live) {
            this.#stuck = true;
            this.#notifyAll();
            throw new Halted({ kind: "stuck" });
          }
        }
        if (this.#turns) {
          this.#turns.pass(role);
          this.#notifyAll();
        }
      }
      if (!released) {
        this.#releasePermit(role);
        released = true;
      }
      yield;
    }
  }

  *#enteringTask(id: number): Flow<void> {
    yield* this.#acquire(id);
    yield* this.#awaitTurn(id);
  }

  // Waits until the baton is `role`'s, or the program is over. Without the deterministic
  // scheduler every thread may always run.
  *#awaitTurn(role: Role): Flow<void> {
    for (;;) {
      const over = this.#over();
      if (over) throw new Halted(over);
      if (!this.#turns || this.#turns.holder === role) return;
      yield;
    }
  }

  // Hands the baton to the next thread and waits for it to come back: how a thread that only
  // polls lets the others run.
  *#yieldTurn(role: Role): Flow<void> {
    if (!this.#turns) {
      // Giving the permit up and queueing for it again lets whoever waited longest run.
      this.#releasePermit(role);
      yield* this.#acquire(role);
      return;
    }
    this.#turns.pass(role);
    this.#notifyAll();
    yield* this.#awaitTurn(role);
  }

  *#settling(): Flow<string | null> {
    while (this.#live > 0 && !this.#stuck && this.#stopped === null) yield;
    for (const task of this.#tasks.values()) this.#stopped ??= unheard(task);
    return this.#stopped;
  }

  *#calling(
    role: Role,
    name: string,
    args: readonly number[],
    start: (id: number, job: number, cell: number) => void,
  ): Flow<Reply> {
    const word = (i: number) => args[i] ?? 0;
    const handle = word(0);
    const gone = () => new Halted({ kind: "trap", message: "this channel or task is gone", contained: true });
    const channel = (id: number) => {
      const found = this.#channels.get(id);
      if (!found) throw gone();
      return found;
    };
    const task = (id: number) => {
      const found = this.#tasks.get(id);
      if (!found) throw gone();
      return found;
    };
    const hold = (ready: (c: Channel) => boolean): Flow<void> =>
      this.#waitFor(role, () => {
        const c = channel(handle);
        if (c.held) return { kind: "busy" };
        if (!ready(c)) return { kind: "blocked" };
        c.held = true;
        return { kind: "ready", value: undefined };
      });
    switch (name) {
      case "channel-new":
        return { kind: "handle", id: this.#channels.insert({ limit: word(0), len: 0, held: false }) };
      case "channel-send":
        yield* hold((c) => c.limit < 0 || c.len < c.limit);
        return { kind: "unit" };
      case "channel-receive":
        yield* hold((c) => c.len > 0);
        return { kind: "unit" };
      case "channel-poll": {
        yield* this.#yieldTurn(role);
        const ready = yield* this.#waitFor<boolean>(role, () => {
          const c = channel(handle);
          if (c.held) return { kind: "busy" };
          c.held = true;
          return { kind: "ready", value: c.len > 0 };
        });
        return { kind: "bool", value: ready };
      }
      case "channel-done": {
        const c = channel(handle);
        c.len += word(1);
        c.held = false;
        this.#changed();
        return { kind: "unit" };
      }
      case "channel-drop":
        this.#channels.remove(handle);
        return { kind: "unit" };
      case "task-new":
        return {
          kind: "handle",
          id: this.#tasks.insert({ done: false, failure: null, heard: false, dropped: false, cell: 0 }),
        };
      case "task-start":
        start(handle, word(1), word(2));
        return { kind: "unit" };
      case "task-wait": {
        const failure = yield* this.#waitFor<Failure | null>(role, () => {
          const t = task(handle);
          if (!t.done) return { kind: "blocked" };
          t.heard = true;
          return { kind: "ready", value: t.failure };
        });
        answerFor(failure);
        return { kind: "unit" };
      }
      case "task-ready": {
        yield* this.#yieldTurn(role);
        const t = task(handle);
        if (t.done && t.failure !== null) {
          t.heard = true;
          answerFor(t.failure);
        }
        return { kind: "bool", value: t.done };
      }
      case "task-why": {
        const { failure } = task(handle);
        if (failure === null) throw gone();
        return { kind: "text", value: failure.message };
      }
      case "task-drop": {
        const t = this.#tasks.get(handle);
        if (!t) return { kind: "unit" };
        if (!t.done) {
          t.dropped = true;
          return { kind: "unit" };
        }
        // The last holder let go of a handle whose task failed and was never received from:
        // nobody can hear it now, so it stops the program.
        const lost = unheard(t);
        this.#tasks.remove(handle);
        if (lost !== null) {
          this.#stopped ??= lost;
          this.#changed();
        }
        return { kind: "unit" };
      }
      default:
        throw new Halted({
          kind: "trap",
          message: `this program asked the runtime for goat.${name}, which it does not have`,
          contained: true,
        });
    }
  }
}
