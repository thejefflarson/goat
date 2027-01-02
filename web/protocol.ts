// What the page's supervisor and the goat worker say to each other. Messages are
// plain structured-clone data; the one thing that is not a message is a helper
// program's heartbeat, a SharedArrayBuffer word the worker bumps and the
// supervisor polls, because a worker spinning inside wasm can send nothing.

import type { Reloaded } from "./loop.ts";
import type { TaskPolicy } from "./policy.ts";
import type { EventKind, HostEvent, RawBind, RawDoc, RawEdit, RawSpan, RawSwatch } from "./scene.ts";

// `highlight` runs a program over the editor vocabulary (the highlighter, which
// draws spans, or the formatter, which draws edits): it draws once per `Edited`
// input, not once per animation frame, and has no canvas.
// `document` runs a program over the document vocabulary: it draws once per input
// event, and the page applies the `Doc` it drew when it answers the last event sent.
// `theme` runs a program over the theme vocabulary: it draws once, on start,
// and takes no input.
export type Mode = "interactive" | "once" | "highlight" | "theme" | "document";

// What the workers of one program share: the memory they run over, the heap's one bump pointer,
// the block this worker waits on for the page's answers, and the sizes and words every host of
// tasks agrees on.
export interface GroupLink {
  memory: WebAssembly.Memory;
  heap: SharedArrayBuffer;
  control: SharedArrayBuffer;
  maxPages: number;
  policy: TaskPolicy;
}

// What a finished task leaves for the next: the address of its free-list heads, whose blocks
// other threads released into it, and the allocations it counted.
export interface Seat {
  table: number;
  live: number;
}

export type ToWorker =
  | {
      type: "run";
      mode: Mode;
      module: Uint8Array<ArrayBuffer>;
      compiler: WebAssembly.Module;
      canvas: OffscreenCanvas;
      // Present for a helper program, whose calls have a time budget.
      heartbeat?: SharedArrayBuffer;
      // Present when the module is a threaded one: this worker is the program's root.
      group?: GroupLink;
    }
  | {
      type: "task";
      id: number;
      job: number;
      seat: Seat | null;
      module: Uint8Array<ArrayBuffer>;
      group: GroupLink;
    }
  | { type: "input"; event: HostEvent; ticket?: number }
  | { type: "reload"; module: Uint8Array<ArrayBuffer> };

export type FromWorker =
  | { type: "ready"; subscriptions: EventKind[] }
  // Said as soon as a reload is heard, so the page knows the worker is not stuck.
  | { type: "reloading" }
  | ({ type: "reloaded"; subscriptions: EventKind[] } & Reloaded)
  | { type: "reload_failed"; message: string }
  | { type: "output"; lines: string[] }
  // What a window program printed since the last one, after `dropped` lines too old to keep.
  | { type: "printed"; lines: string[]; dropped: number }
  | { type: "spans"; ticket: number; spans: RawSpan[]; edits: RawEdit[] }
  | { type: "swatches"; swatches: RawSwatch[] }
  | { type: "doc"; ticket: number; doc: RawDoc; binds: RawBind[] }
  | { type: "finished"; liveAllocs?: number }
  | { type: "failed"; message: string }
  // The rest are what the workers of a threaded program say to the page that runs its tasks.
  // A call into the page blocks the worker until the page answers through its control block.
  // `into` is where the page writes a text answer, sized by the call before it.
  | { type: "call"; name: string; args: number[]; into?: SharedArrayBuffer }
  | { type: "line"; text: string }
  | ({ type: "task_finished" } & Seat)
  // A failed task's seat comes back when its failure is contained.
  | { type: "task_trapped"; message: string; contained: boolean; seat: Seat | null }
  // The program was over or every thread waiting: the task ended where it was.
  | { type: "task_ended" };

// One Int32 that counts times goat was entered or left: odd while goat runs,
// even while the worker is idle. The supervisor kills a worker whose word stays
// odd and unchanged past its budget, and never one that is merely idle (a hidden
// tab pauses animation frames, which must not look like a hang).
export class Heartbeat {
  #word: Int32Array;

  constructor(buffer: SharedArrayBuffer = new SharedArrayBuffer(4)) {
    this.#word = new Int32Array(buffer);
  }

  get buffer(): SharedArrayBuffer {
    return this.#word.buffer as SharedArrayBuffer;
  }

  enter(): void {
    Atomics.add(this.#word, 0, 1);
  }

  leave(): void {
    Atomics.add(this.#word, 0, 1);
  }

  during<T>(call: () => T): T {
    this.enter();
    try {
      return call();
    } finally {
      this.leave();
    }
  }

  read(): number {
    return Atomics.load(this.#word, 0);
  }

  static busy(value: number): boolean {
    return (value & 1) === 1;
  }
}

export interface Capabilities {
  crossOriginIsolated?: boolean;
  SharedArrayBuffer?: unknown;
  Worker?: unknown;
  OffscreenCanvas?: unknown;
}

// Why this page cannot run goat under a supervisor, or null if it can.
export function missingCapability(scope: Capabilities): string | null {
  if (!scope.crossOriginIsolated) {
    return "this page is not cross-origin isolated: serve it with Cross-Origin-Opener-Policy: same-origin and Cross-Origin-Embedder-Policy: require-corp";
  }
  if (typeof scope.SharedArrayBuffer !== "function") return "this browser has no SharedArrayBuffer";
  if (typeof scope.Worker !== "function") return "this browser cannot run Web Workers";
  if (typeof scope.OffscreenCanvas !== "function") return "this browser has no OffscreenCanvas";
  return null;
}
