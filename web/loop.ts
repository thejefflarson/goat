// The host loop for interactive goat modules (ADR 0015): the browser owns the
// loop and the goat program only answers it. Each turn builds an event with the
// module's `goat_event_*` constructor, hands it to `goat_update` together with
// the model, and every animation frame `goat_draw` streams the picture through
// the scene renderer.
//
// Nothing bounds how long a call runs (ADR 0049). Inside the worker
// (worker-core.ts) Stop terminates it; on the main thread a call that never
// returns takes the page with it.

import type { Policy } from "./policy.ts";
import type { Outbox } from "./printed.ts";
import { CaughtTasks, type Printer, type TaskExports, createHost, readString, stopMessage } from "./runtime.ts";
import {
  CanvasScene,
  type DrawingContext,
  type EventKind,
  type HostEvent,
  type Scene,
  constructEvent,
  sceneImports,
  subscriptions,
} from "./scene.ts";

export const NOT_RUNNING_MESSAGE = "the program is not running";

export interface DomEvent {
  key?: string;
  clientX?: number;
  clientY?: number;
  preventDefault?(): void;
}

export interface ListenerTarget {
  addEventListener(type: string, listener: (event: DomEvent) => void): void;
  removeEventListener(type: string, listener: (event: DomEvent) => void): void;
}

export interface LoopCanvas extends ListenerTarget {
  width: number;
  height: number;
  getBoundingClientRect(): { left: number; top: number; width: number; height: number };
}

// Everything the loop takes from the page, so a test can supply its own.
export interface LoopEnv {
  canvas: LoopCanvas;
  keys: ListenerTarget;
  raf(callback: (time: number) => void): number;
  cancelRaf(handle: number): void;
  onError(message: string): void;
  // The frame step, which goat decides (ADR 0018).
  policy: Pick<Policy, "clampStep">;
}

export interface InteractiveExports extends WebAssembly.Exports {
  goat_setup(): number;
  goat_update(model: number, event: number): number;
  goat_draw(model: number): void;
  goat_release_model(model: number): void;
  goat_shutdown(): void;
  // The reload contract (ADR 0035). `goat_snapshot` consumes the model.
  // `goat_refresh` borrows `fresh` and returns the rebuilt model, or 0 with a
  // reason that `goat_reason_part` reads out, a string at a time, until 0.
  goat_snapshot(model: number): number;
  goat_refresh(image: number, fresh: number): number;
  goat_reason_part(index: number): number;
  goat_free_static(): void;
}

// Why a reload started the model over: a kind such as `field_added` and the
// names it carries.
export interface ResetReason {
  kind: string;
  args: string[];
}

export interface Reloaded {
  outcome: "refreshed" | "reset";
  reason?: ResetReason;
}

export interface Loop {
  stop(): void;
  // Swaps in a recompiled module built over the same `Hosted` heap (ADR 0035):
  // the old module snapshots the model, the new one refreshes a model of its own
  // types from it and rebinds each method, and the old module's code and static
  // data are freed. A model that cannot be refreshed starts over from the new
  // `init`, and the reason says why. Throws, leaving the old program running,
  // if the new one cannot start.
  //
  // If the snapshot or refresh traps, the old model is half consumed and
  // nothing can reach it, so the heap is abandoned whole: `restart` rewinds
  // the shared heap (`resetHosted`) and instantiates the new module over it
  // again, and the program starts from that instance's `init`.
  reload(next: InteractiveExports, restart: () => InteractiveExports): Reloaded;
  // Delivers a host event as if the page had raised it; ignored if unsubscribed.
  send(event: HostEvent): void;
  readonly running: boolean;
}

export function isInteractiveModule(module: WebAssembly.Module): boolean {
  return WebAssembly.Module.exports(module).some((e) => e.name === "goat_setup");
}

export const KEY_EVENTS = { keydown: "KeyDown", keyup: "KeyUp" } as const;
export const POINTER_EVENTS = {
  pointermove: "PointerMove",
  pointerdown: "PointerDown",
  pointerup: "PointerUp",
} as const;

// A pointer event in the canvas's own pixel space, or null while it has no size.
export function pointerPosition(
  canvas: Pick<LoopCanvas, "width" | "height" | "getBoundingClientRect">,
  e: DomEvent,
): { x: number; y: number } | null {
  const rect = canvas.getBoundingClientRect();
  if (rect.width === 0 || rect.height === 0) return null;
  return {
    x: ((e.clientX ?? 0) - rect.left) * (canvas.width / rect.width),
    y: ((e.clientY ?? 0) - rect.top) * (canvas.height / rect.height),
  };
}

// The reason `exports`' last refresh gave up, read out of its memory: the first
// part is the kind and the rest are the names it carries.
function readReason(exports: InteractiveExports): ResetReason {
  const memory = exports.memory as WebAssembly.Memory;
  const parts: string[] = [];
  for (;;) {
    const at = exports.goat_reason_part(parts.length);
    const text = at === 0 ? "" : readString(memory, at);
    if (text === "") break;
    parts.push(text);
  }
  const [kind = "reshaped", ...args] = parts;
  return { kind, args };
}

export function startLoop(initial: InteractiveExports, env: LoopEnv): Loop {
  let exports = initial;
  let wanted = new Set<EventKind>(subscriptions(exports));
  const removers: Array<() => void> = [];
  let handle: number | undefined;
  let running = true;
  let healthy = true;
  let last: number | undefined;

  // One call into goat: run it, and stop the loop if it traps.
  const guarded = <T>(call: () => T): T | undefined => {
    try {
      return call();
    } catch (e) {
      fail(`your program stopped: ${stopMessage(e)}`);
      return undefined;
    }
  };

  const fail = (message: string) => {
    healthy = false;
    stop();
    env.onError(message);
  };

  const stop = () => {
    if (!running) return;
    running = false;
    if (handle !== undefined) env.cancelRaf(handle);
    removers.forEach((remove) => remove());
    if (healthy) {
      // Letting go of the model can report a failed task nobody received from.
      guarded(() => {
        exports.goat_release_model(model);
        exports.goat_shutdown();
      });
    }
  };

  let model = 0;
  const first = guarded(() => exports.goat_setup());
  if (first === undefined) {
    return {
      stop,
      send: () => {},
      reload: () => {
        throw new Error(NOT_RUNNING_MESSAGE);
      },
      running: false,
    };
  }
  model = first;

  const send = (event: HostEvent) => {
    if (!running || !wanted.has(event.kind)) return;
    const next = guarded(() => {
      const built = constructEvent(exports, event);
      return built === null ? model : exports.goat_update(model, built);
    });
    if (next !== undefined) model = next;
  };

  const reload = (first: InteractiveExports, restart: () => InteractiveExports): Reloaded => {
    if (!running) throw new Error(NOT_RUNNING_MESSAGE);
    let next = first;
    // A new module that cannot start throws here, and the old one keeps running.
    let fresh = next.goat_setup();
    const old = exports;

    // A trap or a 0 from here on is a reset, never a stop: the snapshot has
    // already taken the old model apart, so the new `init` is the model left.
    let rebuilt = 0;
    let trapped = false;
    try {
      const image = old.goat_snapshot(model);
      rebuilt = next.goat_refresh(image, fresh);
    } catch {
      trapped = true;
    }
    let outcome: Reloaded;
    if (trapped) {
      try {
        next = restart();
        fresh = next.goat_setup();
      } catch (e) {
        fail(e instanceof Error ? e.message : String(e));
        return { outcome: "reset", reason: { kind: "reshaped", args: [] } };
      }
      model = fresh;
      outcome = { outcome: "reset", reason: { kind: "reshaped", args: [] } };
    } else if (rebuilt !== 0) {
      model = rebuilt;
      outcome = { outcome: "refreshed" };
    } else {
      model = fresh;
      outcome = { outcome: "reset", reason: readReason(next) };
    }
    exports = next;
    wanted = new Set(subscriptions(next));
    if (outcome.outcome === "refreshed") guarded(() => next.goat_release_model(fresh));
    if (!trapped) {
      guarded(() => {
        old.goat_shutdown();
        old.goat_free_static();
      });
    }
    return outcome;
  };

  const listen = (target: ListenerTarget, type: string, listener: (event: DomEvent) => void) => {
    target.addEventListener(type, listener);
    removers.push(() => target.removeEventListener(type, listener));
  };

  for (const [type, kind] of Object.entries(KEY_EVENTS)) {
    if (!wanted.has(kind)) continue;
    listen(env.keys, type, (e) => {
      if (typeof e.key !== "string") return;
      e.preventDefault?.();
      send({ kind, key: e.key });
    });
  }
  for (const [type, kind] of Object.entries(POINTER_EVENTS)) {
    if (!wanted.has(kind)) continue;
    listen(env.canvas, type, (e) => {
      const at = pointerPosition(env.canvas, e);
      if (at) send({ kind, ...at });
    });
  }

  const frame = (time: number) => {
    if (!running) return;
    if (wanted.has("Tick")) {
      send({ kind: "Tick", dt: last === undefined ? 0 : env.policy.clampStep(time - last) });
    }
    last = time;
    if (running) guarded(() => exports.goat_draw(model));
    if (running) handle = env.raf(frame);
  };
  handle = env.raf(frame);

  return {
    stop,
    send,
    reload,
    get running() {
      return running;
    },
  };
}

// Where a reloadable module expects the heap to begin; mirrors
// `goat_wasm::HOSTED_HEAP_START`.
const HOSTED_HEAP_START = 232;
// Where the allocator's free-list table begins; mirrors `goat_wasm::DATA_BASE`.
const HOSTED_TABLE_START = 8;

// The memory, allocator state and tasks every reloadable module of one program shares,
// so a model built by one is valid in the next (ADR 0015, addendum).
export interface Hosted {
  memory: WebAssembly.Memory;
  heap: WebAssembly.Global;
  live: WebAssembly.Global;
  tasks: CaughtTasks;
}

export function createHosted(): Hosted {
  const cell = (value: number) => new WebAssembly.Global({ value: "i32", mutable: true }, value);
  const memory = new WebAssembly.Memory({ initial: 1 });
  return { memory, heap: cell(HOSTED_HEAP_START), live: cell(0), tasks: new CaughtTasks() };
}

// Forgets every object in the shared heap: empties the free lists, rewinds the
// bump pointer and clears the live count. Only for a heap whose every instance
// has been abandoned.
export function resetHosted(hosted: Hosted): void {
  new Uint8Array(hosted.memory.buffer, HOSTED_TABLE_START, HOSTED_HEAP_START - HOSTED_TABLE_START).fill(0);
  hosted.heap.value = HOSTED_HEAP_START;
  hosted.live.value = 0;
  hosted.tasks.clear();
}

export function isReloadableModule(module: WebAssembly.Module): boolean {
  return WebAssembly.Module.imports(module).some((i) => i.module === "goat" && i.name === "memory");
}

// Instantiates an interactive module drawing through `scene`, over `hosted`'s
// heap if it is reloadable. `memory` is only known once the module exists, so
// the imports read it lazily.
export async function instantiateWithScene(
  moduleBytes: BufferSource,
  scene: Scene,
  hosted?: Hosted,
  printer?: Printer,
): Promise<InteractiveExports> {
  return instantiateCompiled(await WebAssembly.compile(moduleBytes), scene, hosted, printer);
}

// `instantiateWithScene` for a module already compiled, which a reload can do
// again without waiting.
export function instantiateCompiled(
  module: WebAssembly.Module,
  scene: Scene,
  hosted?: Hosted,
  printer?: Printer,
): InteractiveExports {
  let memory: WebAssembly.Memory | undefined = hosted?.memory;
  let program: TaskExports | undefined;
  const host = createHost(
    () => memory!,
    () => program!,
    hosted?.tasks,
    printer,
  );
  const shared = hosted && { memory: hosted.memory, heap: hosted.heap, live: hosted.live };
  const instance = new WebAssembly.Instance(module, {
    goat: { ...host.imports.goat, ...shared },
    ...sceneImports(() => memory!, scene),
  });
  memory = instance.exports.memory as WebAssembly.Memory;
  program = instance.exports as unknown as TaskExports;
  return instance.exports as InteractiveExports;
}

// `instantiateWithScene` drawing through `ctx`.
export const instantiateInteractive = (
  moduleBytes: BufferSource,
  ctx: DrawingContext,
  hosted?: Hosted,
  printer?: Printer,
): Promise<InteractiveExports> => instantiateWithScene(moduleBytes, new CanvasScene(ctx), hosted, printer);

// Instantiates an interactive module against a canvas and starts its loop.
export async function runInteractive(
  moduleBytes: BufferSource,
  canvas: HTMLCanvasElement,
  onError: (message: string) => void,
  policy: LoopEnv["policy"],
  printed: Outbox,
): Promise<Loop> {
  const ctx = canvas.getContext("2d") as DrawingContext;
  const exports = await instantiateInteractive(moduleBytes, ctx, undefined, printed.printer);
  const loop = startLoop(exports, {
    canvas,
    keys: canvas,
    raf: printed.framed((callback) => requestAnimationFrame(callback)),
    cancelRaf: (handle) => cancelAnimationFrame(handle),
    onError: (message) => {
      printed.end();
      onError(message);
    },
    policy,
  });
  printed.flush();
  return loop;
}
