// The page's side of a threaded program (ADR 0048): the root's Worker and one Worker per task,
// over one shared memory, with the tasks and channels (tasks.ts) run here, on the page's
// thread, which never blocks. The group lives and dies as one: the supervisor kills every
// Worker of it on a deadline, a trap or an error.

import type { TaskPolicy } from "./policy.ts";
import { type FromWorker, type GroupLink, Heartbeat, type Seat, type ToWorker } from "./protocol.ts";
import { MAX_PAGES, newSharedMemory } from "./shared-memory.ts";
import { FREE, Halted, type Outcome, type Reply, ROOT, type Role, type Schedule, Tasks } from "./tasks.ts";
import { type Answer, CONTROL_BYTES, answer } from "./threaded.ts";

export interface GroupWorker {
  postMessage(message: ToWorker, transfer?: Transferable[]): void;
  terminate(): void;
  onmessage: ((event: { data: FromWorker }) => void) | null;
  onerror: ((event: { message?: string }) => void) | null;
}

// What the group asks of the supervisor that owns it.
export interface GroupHost {
  spawn(): GroupWorker;
  // A worker the supervisor must watch for a call that never returns.
  watch(heartbeat: Heartbeat): void;
  // The program stopped: a worker failed, or the page could not start one.
  fail(message: string): void;
  // Every line the program printed, in the order they arrived, once its tasks have settled.
  output(lines: string[]): void;
}

const ALIGNED = 4;
const OBJECT_HEADER = 8;

export class WorkerGroup {
  #host: GroupHost;
  #policy: TaskPolicy;
  #module: Uint8Array<ArrayBuffer>;
  #memory: WebAssembly.Memory;
  #heap = new SharedArrayBuffer(4);
  #tasks: Tasks<Seat>;
  #workers = new Set<GroupWorker>();
  #rootControl = new SharedArrayBuffer(CONTROL_BYTES);
  #lines: string[] = [];
  #dead = false;

  constructor(host: GroupHost, module: Uint8Array<ArrayBuffer>, policy: TaskPolicy, schedule: Schedule = FREE) {
    this.#host = host;
    this.#policy = policy;
    this.#module = module;
    this.#memory = newSharedMemory(module);
    this.#tasks = new Tasks<Seat>(
      { release: (address) => this.#releaseReference(address) },
      { maxTasks: policy.maxTasks, tooManyTasks: policy.tooManyTasks },
      schedule,
    );
    this.#tasks.enterRoot();
  }

  // What the root's `run` message carries.
  get link(): GroupLink {
    return this.#link(this.#rootControl);
  }

  // Handles what the root says that is the group's business; false for anything else.
  fromRoot(message: FromWorker): boolean {
    return this.#route(ROOT, this.#rootControl, message);
  }

  // Terminates every task's worker. The supervisor terminates the root's.
  kill(): void {
    this.#dead = true;
    for (const worker of this.#workers) worker.terminate();
    this.#workers.clear();
  }

  #link(control: SharedArrayBuffer): GroupLink {
    return { memory: this.#memory, heap: this.#heap, control, maxPages: MAX_PAGES, policy: this.#policy };
  }

  #words(): Int32Array {
    return new Int32Array(this.#memory.buffer);
  }

  #releaseReference(address: number): number {
    return Atomics.sub(this.#words(), address >>> 2, 1);
  }

  // A new reference to the heap object at `address`, counted as generated code counts: an
  // increment, which is enough because the caller holds a reference through the call.
  #retain(address: number): void {
    const words = this.#words();
    const at = address >>> 2;
    if (Atomics.load(words, at) !== -1) Atomics.add(words, at, 1);
  }

  #route(role: Role, control: SharedArrayBuffer, message: FromWorker): boolean {
    if (this.#dead) return message.type === "call" || message.type === "line";
    switch (message.type) {
      case "line":
        this.#lines.push(message.text);
        return true;
      case "call":
        this.#call(role, control, message.name, message.args);
        return true;
      case "task_finished":
        this.#tasks.finish(role, { table: message.table, live: message.live });
        return true;
      case "task_trapped":
        this.#tasks.trapped(role, message.message);
        return true;
      case "task_ended":
        return true;
      default:
        return false;
    }
  }

  // Answers the worker that made a call with what the call came to.
  #answering<T>(role: Role, control: SharedArrayBuffer, ok: (value: T) => Answer): (outcome: Outcome<T>) => void {
    return (outcome) => answer(control, outcome.ok ? ok(outcome.value) : this.#halted(role, outcome.halt));
  }

  #call(role: Role, control: SharedArrayBuffer, name: string, args: number[]): void {
    if (name === "enter-task") {
      this.#tasks.enterTask(role, this.#answering(role, control, () => ({ kind: "ok", value: 0 })));
    } else if (name === "settle") {
      this.#tasks.leaveRoot();
      this.#tasks.settle(
        this.#answering(role, control, (stopped: string | null) => {
          if (stopped !== null) return { kind: "trap", message: stopped };
          this.#host.output(this.#lines);
          return { kind: "ok", value: this.#tasks.withIdle((idle) => idle.reduce((sum, seat) => (sum + seat.live) >>> 0, 0)) };
        }),
      );
    } else {
      const start = (id: number, job: number, cell: number) => this.#start(id, job, cell);
      this.#tasks.call(
        role,
        name,
        args,
        start,
        this.#answering(role, control, (reply: Reply) => ({
          kind: "ok",
          value: reply.kind === "unit" ? 0 : reply.kind === "bool" ? Number(reply.value) : reply.id,
        })),
      );
    }
  }

  #halted(role: Role, halt: Parameters<typeof Tasks.halted>[1]): Answer {
    const message = Tasks.halted(role, halt, this.#policy.waitingForAMessage);
    return message === null ? { kind: "silent" } : { kind: "trap", message };
  }

  // Starts task `id` in a Worker of its own, running `job`, a closure the caller still holds,
  // whose cell is at `cell`. Both are addresses the program gave, so each must name an aligned
  // word inside the memory before the page touches it.
  #start(id: number, job: number, cell: number): void {
    const size = this.#memory.buffer.byteLength;
    for (const address of [job, cell]) {
      if (address % ALIGNED !== 0 || address < 0 || address + OBJECT_HEADER > size) {
        throw new Halted({ kind: "trap", message: "task-start was given an address outside the memory" });
      }
    }
    const seat = this.#tasks.begin(id, cell);
    let worker: GroupWorker;
    try {
      worker = this.#host.spawn();
    } catch (e) {
      this.#tasks.unbegin(id);
      const why = e instanceof Error ? e.message : String(e);
      throw new Halted({ kind: "trap", message: `the computer wouldn't start a task: ${why}` });
    }
    // The task's own reference, which its job releases when it returns.
    this.#retain(job);
    const control = new SharedArrayBuffer(CONTROL_BYTES);
    const heartbeat = new Heartbeat();
    this.#workers.add(worker);
    this.#host.watch(heartbeat);
    worker.onmessage = (event) => {
      if (!this.#route(id, control, event.data)) return;
      if (event.data.type.startsWith("task_")) {
        this.#workers.delete(worker);
        worker.terminate();
      }
    };
    worker.onerror = (event) => {
      if (!this.#dead) this.#host.fail(`your program stopped: ${event.message ?? "a task's worker failed"}`);
    };
    worker.postMessage({
      type: "task",
      id,
      job,
      seat: seat ?? null,
      module: this.#module,
      heartbeat: heartbeat.buffer,
      group: this.#link(control),
    });
  }
}
