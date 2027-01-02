// The worker's half of a threaded program (ADR 0048): one worker per thread, each running its
// own instance of the module over the group's one shared memory. The page runs the tasks and
// channels (tasks.ts); a worker's call into them blocks in `Atomics.wait` on its control block
// until the page answers. The page never blocks, so it can always kill the whole group.

import { type FromWorker, type GroupLink, type Seat } from "./protocol.ts";
import { type Command, ProgramTrap, createHost, stopMessage, stringBytes, writeString } from "./runtime.ts";
import { PAGE_BYTES } from "./shared-memory.ts";

const STATE = 0;
const VALUE = 1;
const LENGTH = 2;
const CONTAINED = 3;
const MESSAGE_AT = 16;
export const MESSAGE_BYTES = 1008;
export const CONTROL_BYTES = MESSAGE_AT + MESSAGE_BYTES;

const PENDING = 0;
const OK = 1;
const TRAP = 2;
const SILENT = 3;

export type Answer =
  | { kind: "ok"; value: number }
  | { kind: "trap"; message: string; contained: boolean }
  | { kind: "silent" };

// Writes the page's answer where the waiting worker reads it, and wakes the worker.
export function answer(control: SharedArrayBuffer, reply: Answer): void {
  const words = new Int32Array(control);
  if (reply.kind === "ok") Atomics.store(words, VALUE, reply.value);
  if (reply.kind === "trap") {
    // A browser won't encode into shared memory, so the bytes are copied there.
    const bytes = new Uint8Array(MESSAGE_BYTES);
    const { written } = new TextEncoder().encodeInto(reply.message, bytes);
    new Uint8Array(control, MESSAGE_AT, MESSAGE_BYTES).set(bytes);
    Atomics.store(words, LENGTH, written);
    Atomics.store(words, CONTAINED, Number(reply.contained));
  }
  Atomics.store(words, STATE, reply.kind === "ok" ? OK : reply.kind === "trap" ? TRAP : SILENT);
  Atomics.notify(words, STATE);
}

// A task that finds the program over or every thread waiting ends where it is, without saying why.
class Silent extends Error {}

// A trap the page answered a call with.
class Raised extends Error {
  contained: boolean;

  constructor(message: string, contained: boolean) {
    super(message);
    this.contained = contained;
  }
}

// A task's call to a host function only the root can use.
class CannotUse extends Error {}

// Whether whoever receives from a task that stopped with `e` reads it as `Err`: the engine's own
// errors, running out of stack or memory among them, never are.
function isContained(e: unknown, contained: string[]): boolean {
  if (e instanceof Raised) return e.contained;
  if (e instanceof ProgramTrap) return contained.includes("program");
  return e instanceof CannotUse && contained.includes("host");
}

const signed = (arg: number | bigint): number => (typeof arg === "bigint" ? Number(BigInt.asIntN(64, arg)) : arg);

interface Channel {
  post(message: FromWorker): void;
  link: GroupLink;
}

// Calls into the page.
class Calls {
  #channel: Channel;
  #words: Int32Array;

  constructor(channel: Channel) {
    this.#channel = channel;
    this.#words = new Int32Array(channel.link.control);
  }

  call(name: string, args: Array<number | bigint> = [], into?: SharedArrayBuffer): number {
    const { post, link } = this.#channel;
    Atomics.store(this.#words, STATE, PENDING);
    post({ type: "call", name, args: args.map(signed), ...(into && { into }) });
    while (Atomics.load(this.#words, STATE) === PENDING) Atomics.wait(this.#words, STATE, PENDING);
    const state = Atomics.load(this.#words, STATE);
    if (state === SILENT) throw new Silent();
    if (state === TRAP) {
      const length = Atomics.load(this.#words, LENGTH);
      const message = new TextDecoder().decode(new Uint8Array(link.control, MESSAGE_AT, length).slice());
      throw new Raised(message, Atomics.load(this.#words, CONTAINED) !== 0);
    }
    return Atomics.load(this.#words, VALUE);
  }
}

// A block of `bytes` from the heap's one bump pointer, growing the memory to hold it. Threads
// take blocks with a compare-and-swap, so no two take the same one, and no lock is held across
// a call into wasm.
function refill(link: GroupLink, bytes: number): number {
  const top = new Int32Array(link.heap);
  const limit = link.maxPages * PAGE_BYTES;
  for (;;) {
    const at = Atomics.load(top, 0);
    const end = at + (bytes >>> 0);
    if (end > limit) throw new Error(link.policy.heapExhausted);
    if (Atomics.compareExchange(top, 0, at, end) !== at) continue;
    if (link.memory.buffer.byteLength < end) {
      try {
        link.memory.grow(Math.ceil((end - link.memory.buffer.byteLength) / PAGE_BYTES));
      } catch (e) {
        // Another thread's grow may have covered this block and reached the maximum.
        if (link.memory.buffer.byteLength < end) throw new Error(link.policy.heapExhausted, { cause: e });
      }
    }
    return at;
  }
}

interface Exports {
  goat_alloc(bytes: number): number;
  goat_table: WebAssembly.Global;
  goat_load_data(): void;
  goat_entry(): void;
  goat_task_main(job: number): void;
  goat_live_allocs(): number;
}

interface Threaded {
  exports: Exports;
  commands: Command[];
  // Posts the line the program was printing when it stopped.
  end(): void;
}

// Instantiates the module for one thread. A task has no turtle or window: its call to a host
// function that is not its own traps, saying so.
async function instantiate(bytes: Uint8Array<ArrayBuffer>, channel: Channel, root: boolean): Promise<Threaded> {
  const { link, post } = channel;
  const calls = new Calls(channel);
  const host = createHost(() => link.memory);
  const flush = () => {
    for (const text of host.output.splice(0)) post({ type: "line", text });
  };
  const cannotUse = (module: string, name: string) => () => {
    throw new CannotUse(`${link.policy.cannotUse}${module}.${name}`);
  };
  let program: Exports | undefined;
  // The page holds the text: asks how long it is, then copies it into a string of the program's.
  const textCall = (name: string) => (...args: Array<number | bigint>): number => {
    const length = calls.call(name, args);
    const text = new SharedArrayBuffer(length);
    calls.call(name, args, text);
    const ptr = program!.goat_alloc(stringBytes(length));
    writeString(link.memory, ptr, new Uint8Array(text).slice());
    return ptr;
  };
  const compiled = await WebAssembly.compile(bytes);
  const imports: Record<string, Record<string, WebAssembly.ImportValue>> = {};
  for (const { module, name, kind } of WebAssembly.Module.imports(compiled)) {
    const place = (imports[module] ??= {});
    const own = (host.imports as unknown as Record<string, Record<string, (...args: never[]) => void> | undefined>)[module]?.[name];
    if (kind === "memory") place[name] = link.memory;
    else if (module === "goat" && name === "refill") place[name] = (n: number) => refill(link, n);
    else if (module === "goat" && name === "task-why") place[name] = textCall(name);
    else if (module === "goat" && (name.startsWith("channel-") || name.startsWith("task-"))) {
      place[name] = (...args: Array<number | bigint>) => calls.call(name, args);
    } else if (own && (module === "goat" || root)) {
      place[name] = (...args: never[]) => {
        try {
          return own(...args);
        } finally {
          flush();
        }
      };
    } else place[name] = cannotUse(module, name);
  }
  const { exports } = await WebAssembly.instantiate(compiled, imports);
  program = exports as unknown as Exports;
  const end = () => {
    host.end();
    flush();
  };
  return { exports: program, commands: host.commands, end };
}

export interface RootRun {
  commands: Command[];
  liveAllocs: number;
}

// The root: loads the static data once, runs the program, then waits for the tasks it left
// behind. The page answers `settle` with what the finished tasks left allocated, or traps it
// with what stopped the program.
export async function runRoot(bytes: Uint8Array<ArrayBuffer>, channel: Channel): Promise<RootRun> {
  const { link } = channel;
  const { exports, commands, end } = await instantiate(bytes, channel, true);
  const calls = new Calls(channel);
  const table = exports.goat_table.value as number;
  Atomics.store(new Int32Array(link.heap), 0, table + link.policy.tableBytes);
  exports.goat_load_data();
  try {
    exports.goat_entry();
    const settled = calls.call("settle");
    return { commands, liveAllocs: (exports.goat_live_allocs() + settled) >>> 0 };
  } catch (e) {
    end();
    throw e;
  }
}

// A task: waits for its turn, runs `job` on a seat of its own (or one a finished task left),
// and says how it ended.
export async function runTask(
  bytes: Uint8Array<ArrayBuffer>,
  channel: Channel,
  { job, seat }: { job: number; seat: Seat | null },
): Promise<void> {
  const { link, post } = channel;
  // What this thread's instance and its table have counted, once it has both.
  let counted: (() => Seat) | null = null;
  try {
    new Calls(channel).call("enter-task");
    const { exports } = await instantiate(bytes, channel, false);
    const table = seat?.table ?? refill(link, link.policy.tableBytes);
    exports.goat_table.value = table;
    counted = () => ({ table, live: ((seat?.live ?? 0) + exports.goat_live_allocs()) >>> 0 });
    exports.goat_task_main(job);
    post({ type: "task_finished", ...counted() });
  } catch (e) {
    if (e instanceof Silent) return post({ type: "task_ended" });
    const contained = isContained(e, link.policy.contained);
    // A contained stop leaves the allocator between operations, so the seat can be used again.
    post({ type: "task_trapped", message: stopMessage(e), contained, seat: (contained && counted?.()) || null });
  }
}
