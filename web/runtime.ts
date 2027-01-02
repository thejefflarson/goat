// Browser host for compiled goat modules. No runtime dependencies.
//
// Contract with the compiler (docs/mir.md; mirrored by cli/src/lib.rs and
// cli/src/turtle.rs, which are the reference semantics):
//   imports  goat.{print-number,print-bool,print-int,print-string,write-number,write-string,write-end,write-int,trap}
//            goat.{task-new,task-start,task-wait,task-ready,task-why,task-drop,stuck}, if it spawns
//            turtle.{forward,back,left,right,pen-up,pen-down,color}
//   exports  memory, goat_entry() -> (), goat_live_allocs() -> u32 (optional),
//            goat_task_main(job) -> (), goat_alloc(bytes) -> ptr and goat_site for its tasks
//   string   at object pointer p: byte length is a u32 LE at p+8, UTF-8 bytes at p+12
// Turtle calls only record commands, so the program runs to completion without
// blocking; `animate` replays the log onto a canvas afterwards.

const RC = 0;
const IMMORTAL = 0xffffffff;
const STR_LEN = 8;
const STR_BYTES = 12;
// What every backend says when calls nest past what the runtime can hold;
// mirrors STACK_OVERFLOW in mir/src/mir.rs.
export const STACK_OVERFLOW = "the program called itself too deeply";
const OUT_OF_STACK = /call stack|too much recursion/i;

// The words for a program that stopped with `e`. A browser reports running out
// of stack as a bare engine error ("Maximum call stack size exceeded"), so
// that one is told in goat's words, the same as the other backends.
export function stopMessage(e: unknown): string {
  if (!(e instanceof Error)) return String(e);
  return OUT_OF_STACK.test(e.message) ? STACK_OVERFLOW : e.message;
}

const COLOR_PATTERN = /^[A-Za-z0-9#]{1,32}$/;

// The one color allowlist (ADR 0014); mirrors check_color in mir/src/host.rs.
export function checkColor(value: string): string {
  if (!COLOR_PATTERN.test(value)) {
    throw new HostError(`color wants a name like "red" or a code like "#ff8800", not ${JSON.stringify(value)}`);
  }
  return value;
}

export type Command =
  | { kind: "forward" | "back" | "left" | "right"; value: number }
  | { kind: "color"; value: string }
  | { kind: "pen_up" | "pen_down" };

export type Point = [x: number, y: number];
export interface Stroke {
  color: string;
  points: Point[];
}

export interface GoatExports {
  memory: WebAssembly.Memory;
  goat_entry(): void;
  goat_live_allocs?(): number;
}

export interface HostImports {
  goat: {
    "print-number"(x: number): void;
    "print-bool"(b: number): void;
    "print-int"(n: bigint): void;
    "print-string"(ptr: number): void;
    "write-number"(x: number): void;
    "write-string"(ptr: number): void;
    "write-end"(): void;
    "write-int"(n: bigint): void;
    trap(ptr: number): void;
    "task-new"(): number;
    "task-start"(task: number, job: bigint, cell: bigint): void;
    "task-wait"(task: number): void;
    "task-ready"(task: number): number;
    "task-why"(task: number): number;
    "task-drop"(task: number): void;
    stuck(ptr: number): void;
  };
  turtle: {
    forward(x: number): void;
    back(x: number): void;
    left(x: number): void;
    right(x: number): void;
    "pen-up"(): void;
    "pen-down"(): void;
    color(ptr: number): void;
  };
}

export interface Host {
  imports: HostImports;
  output: string[];
  commands: Command[];
  // Makes a line the program had started the last of `output`, as `goat run` does when a
  // program stops short.
  end(): void;
}

export interface RunResult {
  output: string[];
  commands: Command[];
  liveAllocs: number | null;
}

export interface AnimateOptions {
  perFrame?: number;
  raf?: (callback: () => void) => void;
}

export function formatNumber(x: number): string {
  if (x > -1e18 && x < 1e18 && Number.isInteger(x)) return BigInt(x).toString();
  return formatG15(x);
}

function formatG15(x: number): string {
  if (Number.isNaN(x)) return "nan";
  if (!Number.isFinite(x)) return x < 0 ? "-inf" : "inf";
  const [mantissa, exp] = x.toExponential(14).split("e") as [string, string];
  const e = Number(exp);
  if (e >= -4 && e < 15) return stripZeros(x.toFixed(14 - e));
  return `${stripZeros(mantissa)}e${e < 0 ? "-" : "+"}${String(Math.abs(e)).padStart(2, "0")}`;
}

function stripZeros(s: string): string {
  return s.includes(".") ? s.replace(/0+$/, "").replace(/\.$/, "") : s;
}

// What the program's own `trap`, arithmetic or pattern stopped it with.
export class ProgramTrap extends Error {}
// What a host function refused a call with.
export class HostError extends Error {}
// A wait for a message nothing will bring, and a failed task nobody can hear: the program's own
// words, which no task keeps.
class WaitingTrap extends ProgramTrap {}
class UnheardTrap extends ProgramTrap {}

// Whether a task that stopped with `e` keeps it for whoever receives (`Stop::contained` in
// abi/src/tasks.rs). An engine's own error, running out of stack or memory among them, never is.
function isContained(e: unknown): e is Error {
  if (e instanceof WaitingTrap || e instanceof UnheardTrap) return false;
  return e instanceof ProgramTrap || e instanceof HostError;
}

// The tasks of a program whose `spawn` runs each one to the end (ADR 0050); mirrors `Caught` in
// abi/src/tasks.rs. Modules that share a heap share these too.
export class CaughtTasks {
  #tasks: Array<{ failure: string | null; heard: boolean } | null> = [];
  #free: number[] = [];

  start(): number {
    const id = this.#free.pop() ?? this.#tasks.length;
    this.#tasks[id] = { failure: null, heard: false };
    return id;
  }

  get(id: number): { failure: string | null; heard: boolean } {
    const task = this.#tasks[id];
    if (!task) throw new Error("unknown task");
    return task;
  }

  // The last holder of task `id` let go: the failure nobody heard, if there is one.
  drop(id: number): string | null {
    const { failure, heard } = this.get(id);
    this.#tasks[id] = null;
    this.#free.push(id);
    return heard ? null : failure;
  }

  // What the first failed task that no receive answered for failed with.
  unheard(): string | null {
    for (const task of this.#tasks) if (task && !task.heard && task.failure !== null) return task.failure;
    return null;
  }

  clear(): void {
    this.#tasks = [];
    this.#free = [];
  }
}

// What the task calls reach in the module that makes them.
export interface TaskExports {
  goat_task_main(job: number): void;
  goat_alloc(bytes: number): number;
  goat_site?: WebAssembly.Global;
}

// Writes `bytes` as the string object at `ptr`, a block the program allocated for it.
export function writeString(memory: WebAssembly.Memory, ptr: number, bytes: Uint8Array): void {
  // Growing by nothing picks up what another thread has grown a shared memory by.
  memory.grow(0);
  const data = memory.buffer;
  const start = ptr >>> 0;
  if (start + STR_BYTES + bytes.byteLength > data.byteLength) throw new Error("string out of bounds");
  new DataView(data).setUint32(start + STR_LEN, bytes.byteLength, true);
  new Uint8Array(data, start + STR_BYTES, bytes.byteLength).set(bytes);
}

export const stringBytes = (length: number): number => STR_BYTES + length;

export function readString(memory: WebAssembly.Memory, ptr: number): string {
  const data = memory.buffer;
  const start = ptr >>> 0;
  if (start + STR_BYTES > data.byteLength) throw new Error("string out of bounds");
  const len = new DataView(data).getUint32(start + STR_LEN, true);
  if (start + STR_BYTES + len > data.byteLength) throw new Error("string out of bounds");
  // A decoder refuses a view of shared memory, which a threaded program's is.
  return new TextDecoder().decode(new Uint8Array(data, start + STR_BYTES, len).slice());
}

function finite(name: string, x: number): number {
  if (!Number.isFinite(x)) {
    throw new HostError(`${name} needs a real number, not ${formatNumber(x)}`);
  }
  return x;
}

// Adds `by` to the reference count of the object at `ptr`.
function count(memory: WebAssembly.Memory, ptr: number, by: number): void {
  const view = new DataView(memory.buffer);
  const at = (ptr >>> 0) + RC;
  const held = view.getUint32(at, true);
  if (held !== IMMORTAL) view.setUint32(at, (held + by) >>> 0, true);
}

// The line a program is printing, and where finished lines go. Modules that share a heap share one.
export class Printer {
  #line = "";
  #say: (line: string) => void;

  constructor(say: (line: string) => void) {
    this.#say = say;
  }

  write(text: string): void {
    this.#line += text;
  }

  finish(): void {
    const line = this.#line;
    this.#line = "";
    this.#say(line);
  }

  // Finishes a line the program had started, as `goat run` does when a program stops short.
  end(): void {
    if (this.#line !== "") this.finish();
  }

  // Runs a task, whose unfinished line goes with it.
  aside(task: () => void): void {
    const outer = this.#line;
    this.#line = "";
    try {
      task();
    } finally {
      this.#line = outer;
    }
  }
}

// Builds the import object and the logs it fills. `memory()` supplies the
// module's memory once it exists, and `program()` its exports.
export function createHost(
  memory: () => WebAssembly.Memory,
  program: () => TaskExports = () => {
    throw new Error("this host runs no tasks");
  },
  tasks: CaughtTasks = new CaughtTasks(),
  printer?: Printer,
): Host {
  const output: string[] = [];
  const commands: Command[] = [];
  const printing = printer ?? new Printer((line) => output.push(line));
  const say = (text: string) => {
    printing.write(text);
    printing.finish();
  };
  const record = (command: Command) => {
    commands.push(command);
  };
  // Runs the job as a task's thread would. The host takes its own reference to the job, which the
  // run gives up; a run that fails never does, so the reference the job holds to the cell is given
  // up here.
  const start = (id: number, job: number, cell: number) => {
    const { goat_task_main, goat_site } = program();
    const site: unknown = goat_site?.value;
    count(memory(), job, 1);
    try {
      printing.aside(() => goat_task_main(job));
    } catch (e) {
      if (!isContained(e)) throw e;
      tasks.get(id).failure = e.message;
      count(memory(), cell, -1);
      if (goat_site) goat_site.value = site;
    }
  };
  const move = (kind: "forward" | "back" | "left" | "right") => (x: number) => record({ kind, value: finite(kind, x) });
  const imports: HostImports = {
    goat: {
      "print-number": (x: number) => say(formatNumber(x)),
      "print-bool": (b: number) => say(b !== 0 ? "true" : "false"),
      "print-int": (n: bigint) => say(n.toString()),
      "print-string": (ptr: number) => say(readString(memory(), ptr)),
      "write-number": (x: number) => printing.write(formatNumber(x)),
      "write-string": (ptr: number) => printing.write(readString(memory(), ptr)),
      "write-end": () => printing.finish(),
      "write-int": (n: bigint) => printing.write(n.toString()),
      trap: (ptr: number) => {
        throw new ProgramTrap(readString(memory(), ptr));
      },
      "task-new": () => tasks.start(),
      "task-start": (task: number, job: bigint, cell: bigint) => start(task, Number(job), Number(cell)),
      "task-wait": (task: number) => {
        tasks.get(task).heard = true;
      },
      "task-ready": (task: number) => {
        tasks.get(task).heard = true;
        return 1;
      },
      "task-why": (task: number) => {
        const { failure } = tasks.get(task);
        if (failure === null) throw new Error("a task that finished has no failure");
        const bytes = new TextEncoder().encode(failure);
        const ptr = program().goat_alloc(stringBytes(bytes.byteLength));
        writeString(memory(), ptr, bytes);
        return ptr;
      },
      "task-drop": (task: number) => {
        const unheard = tasks.drop(task);
        if (unheard !== null) throw new UnheardTrap(unheard);
      },
      stuck: (ptr: number) => {
        throw new WaitingTrap(readString(memory(), ptr));
      },
    },
    turtle: {
      forward: move("forward"),
      back: move("back"),
      left: move("left"),
      right: move("right"),
      "pen-up": () => record({ kind: "pen_up" }),
      "pen-down": () => record({ kind: "pen_down" }),
      color: (ptr: number) => {
        record({ kind: "color", value: checkColor(readString(memory(), ptr)) });
      },
    },
  };
  return { imports, output, commands, end: () => printing.end() };
}

// The pen's trail: a run of pen-down moves in one color is one stroke.
export function strokes(commands: Command[]): Stroke[] {
  let x = 0;
  let y = 0;
  let heading = 0;
  let penDown = true;
  let color = "black";
  let open = false;
  const result: Stroke[] = [];
  const mod360 = (d: number) => ((d % 360) + 360) % 360;
  for (const command of commands) {
    if (command.kind === "forward" || command.kind === "back") {
      const distance = command.kind === "back" ? -command.value : command.value;
      const angle = (heading * Math.PI) / 180;
      const toX = x + distance * Math.sin(angle);
      const toY = y - distance * Math.cos(angle);
      if (penDown) {
        if (!open) {
          result.push({ color, points: [[x, y]] });
          open = true;
        }
        result[result.length - 1]!.points.push([toX, toY]);
      }
      [x, y] = [toX, toY];
    } else if (command.kind === "left") heading = mod360(heading - command.value);
    else if (command.kind === "right") heading = mod360(heading + command.value);
    else if (command.kind === "pen_up") [penDown, open] = [false, false];
    else if (command.kind === "pen_down") penDown = true;
    else if (command.kind === "color") [color, open] = [command.value, false];
  }
  return result;
}

// `onOutput` hears what was printed when the program stops short too.
export async function run(
  moduleBytes: BufferSource,
  { onOutput }: { onOutput?: (line: string) => void } = {},
): Promise<RunResult> {
  let memory: WebAssembly.Memory | undefined;
  let program: TaskExports | undefined;
  const tasks = new CaughtTasks();
  const host = createHost(
    () => memory!,
    () => program!,
    tasks,
  );
  const { instance } = await WebAssembly.instantiate(moduleBytes, { ...host.imports });
  const exports = instance.exports as unknown as GoatExports;
  program = instance.exports as unknown as TaskExports;
  memory = exports.memory;
  if (!memory) throw new Error("module exports no memory");
  try {
    exports.goat_entry();
    const unheard = tasks.unheard();
    if (unheard !== null) throw new ProgramTrap(unheard);
    const liveAllocs = exports.goat_live_allocs?.() ?? null;
    return { output: host.output, commands: host.commands, liveAllocs };
  } finally {
    host.end();
    if (onOutput) host.output.forEach((line) => onOutput(line));
  }
}

// A page canvas or the OffscreenCanvas a worker draws on.
export type AnimationCanvas = HTMLCanvasElement | OffscreenCanvas;

// Browser only: draws the strokes segment by segment, `perFrame` segments per
// animation frame, scaled to fit the canvas. Resolves when drawing finishes.
export function animate(
  canvas: AnimationCanvas,
  commands: Command[],
  { perFrame = 4, raf = requestAnimationFrame }: AnimateOptions = {},
): Promise<void> {
  const ctx = canvas.getContext("2d")!;
  const paths = strokes(commands);
  // Not `Math.min(...xs)`: a long drawing has more points than a call takes arguments.
  let [minX, maxX, minY, maxY] = [0, 0, 0, 0];
  for (const [x, y] of paths.flatMap((s) => s.points)) {
    [minX, maxX] = [Math.min(minX, x), Math.max(maxX, x)];
    [minY, maxY] = [Math.min(minY, y), Math.max(maxY, y)];
  }
  const margin = 10;
  const width = maxX - minX + 2 * margin;
  const height = maxY - minY + 2 * margin;
  const scale = Math.min(canvas.width / width, canvas.height / height);
  const at = ([px, py]: Point): Point => [
    (px - minX + margin) * scale + (canvas.width - width * scale) / 2,
    (py - minY + margin) * scale + (canvas.height - height * scale) / 2,
  ];
  ctx.clearRect(0, 0, canvas.width, canvas.height);
  ctx.lineWidth = 1;
  ctx.lineCap = "round";
  ctx.lineJoin = "round";
  const segments = paths.flatMap(({ color, points: ps }) =>
    ps.slice(1).map((to, i) => ({ color, from: ps[i], to })),
  );
  return new Promise<void>((resolve) => {
    let next = 0;
    const frame = () => {
      for (const end = Math.min(next + perFrame, segments.length); next < end; next++) {
        const { color, from, to } = segments[next]!;
        ctx.strokeStyle = color;
        ctx.beginPath();
        ctx.moveTo(...at(from));
        ctx.lineTo(...at(to));
        ctx.stroke();
      }
      if (next < segments.length) raf(frame);
      else resolve();
    };
    frame();
  });
}
