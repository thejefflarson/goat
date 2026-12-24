// The main-thread half of running goat in a Web Worker: the page never blocks,
// so Stop can always terminate the worker, whatever the program is doing.
// Nothing limits how long a user's program runs (ADR 0049). The editor's own
// helper programs are given a `budgetMs`: the supervisor polls their worker's
// heartbeat (Atomics.wait is forbidden on the main thread, and a spinning
// worker cannot send a message) and terminates one stuck in a call past it.

import { WorkerGroup } from "./group.ts";
import type { Reloaded } from "./loop.ts";
import { createPolicy } from "./policy.ts";
import {
  type Capabilities,
  type FromWorker,
  Heartbeat,
  type Mode,
  type ToWorker,
  missingCapability,
} from "./protocol.ts";
import type { EventKind, HostEvent, RawBind, RawDoc, RawEdit, RawSpan, RawSwatch } from "./scene.ts";
import { isThreadedModule } from "./shared-memory.ts";
import { FREE, type Schedule } from "./tasks.ts";

export const POLL_MS = 100;
// How long a worker may take to hear a reload before it is replaced.
export const RELOAD_GRACE_MS = 1000;
// How often a helper that keeps overrunning is started again.
export const MAX_RESTARTS = 3;
export const OVER_BUDGET_MESSAGE = "it ran too long without finishing";

export interface WorkerLike {
  postMessage(message: ToWorker, transfer?: Transferable[]): void;
  terminate(): void;
  onmessage: ((event: { data: FromWorker }) => void) | null;
  onerror: ((event: { message?: string }) => void) | null;
}

export interface SupervisorEnv {
  spawn(): WorkerLike;
  // A blank canvas the worker may own; each call replaces the page's canvas.
  surface(): OffscreenCanvas;
  now(): number;
  // Calls `tick` every `ms` until the returned function is called.
  every(ms: number, tick: () => void): () => void;
}

export interface Job {
  mode: Mode;
  module: Uint8Array<ArrayBuffer>;
  // The compiler, which holds the frame policy the worker follows.
  compiler: WebAssembly.Module;
  // How a threaded module's workers take turns; they all run at once unless this says otherwise.
  schedule?: Schedule;
}

export interface RunSink {
  // An interactive program finished `setup`, on the first start and after each restart.
  onReady?(): void;
  // A recompiled program replaced the running one: its state `refreshed`, or
  // `reset` to the new `init` for the reason given.
  onReloaded?(outcome: Reloaded): void;
  // The recompiled program could not replace the running one, which keeps running.
  onReloadFailed?(message: string): void;
  onOutput(lines: string[]): void;
  // An interactive program printed more: the lines since the last call, after `dropped` older
  // ones it did not send.
  onPrinted?(lines: string[], dropped: number): void;
  // A `highlight` program drew spans and edits for the input sent with
  // `ticket`. They are the program's own words, to be validated before use.
  onSpans?(ticket: number, spans: RawSpan[], edits: RawEdit[]): void;
  // A `theme` program drew its swatches: the program's own words, to be
  // validated before use.
  onSwatches?(swatches: RawSwatch[]): void;
  // A `document` program drew its document and chords for the input sent with
  // `ticket`: the program's own words, to be validated before use.
  onDoc?(ticket: number, doc: RawDoc, binds: RawBind[]): void;
  // `liveAllocs` is what a threaded program left allocated, which is none unless it leaked.
  onFinished?(liveAllocs?: number): void;
  // A trap, a worker error, or a helper that overran its budget.
  onFailed(message: string): void;
}

export interface Limits {
  // Given to the editor's helper programs only: the longest one call may take.
  budgetMs?: number;
  pollMs: number;
  reloadGraceMs: number;
}

export interface Runner {
  start(job: Job, sink: RunSink): void;
  stop(): void;
}

// A worker's heartbeat as the supervisor last saw it.
interface Watch {
  heartbeat: Heartbeat;
  lastSeen: number;
  since: number;
}

interface Session {
  job: Job;
  sink: RunSink;
  worker: WorkerLike;
  // A threaded program has a worker per task as well; they are killed together.
  group: WorkerGroup | undefined;
  stopWatch: () => void;
  ready: boolean;
  failed: boolean;
  // Reloads the worker has not said it heard, and the clock running while there is one.
  unheard: number;
  stopGrace: (() => void) | undefined;
  subscriptions: ReadonlySet<EventKind>;
  restarts: number;
  pending: Array<Job["module"]>;
}

export class Supervisor implements Runner {
  #env: SupervisorEnv;
  #limits: Limits;
  #session: Session | undefined;

  // Throws if the page cannot give a worker a SharedArrayBuffer heartbeat.
  constructor(env: SupervisorEnv, scope: Capabilities, limits: Partial<Limits> = {}) {
    const missing = missingCapability(scope);
    if (missing !== null) throw new Error(`goat cannot run here: ${missing}`);
    this.#env = env;
    this.#limits = { pollMs: POLL_MS, reloadGraceMs: RELOAD_GRACE_MS, ...limits };
  }

  start(job: Job, sink: RunSink): void {
    this.stop();
    this.#launch(job, sink, 0);
  }

  stop(): void {
    const session = this.#session;
    if (!session) return;
    this.#session = undefined;
    session.stopWatch();
    session.stopGrace?.();
    session.group?.kill();
    session.worker.terminate();
  }

  // Whether the running program subscribed to `kind`; the page asks before it
  // swallows a key press.
  wants(kind: EventKind): boolean {
    return this.#session?.subscriptions.has(kind) ?? false;
  }

  // Hands a recompiled module to the interactive program; false if there is none
  // to take it. A worker too busy to hear it within the grace period is
  // replaced, and the module starts over.
  reload(module: Job["module"]): boolean {
    const session = this.#session;
    if (!session || session.job.mode !== "interactive" || (session.failed && !session.ready)) return false;
    session.pending.push(module);
    if (session.ready) this.#post(session, module);
    this.#await(session);
    return true;
  }

  #post(session: Session, module: Job["module"]): void {
    session.unheard++;
    session.worker.postMessage({ type: "reload", module });
  }

  #await(session: Session): void {
    session.stopGrace ??= this.#env.every(this.#limits.reloadGraceMs, () => this.#replace(session));
  }

  #heard(session: Session): void {
    session.unheard--;
    session.stopGrace?.();
    session.stopGrace = undefined;
    if (session.unheard > 0) this.#await(session);
  }

  #replace(session: Session): void {
    if (this.#session !== session) return;
    const { job, sink } = session;
    this.stop();
    this.#launch({ ...job, module: session.pending.at(-1) ?? job.module }, sink, 0);
    sink.onReloaded?.({ outcome: "reset", reason: { kind: "still_running", args: [] } });
  }

  // Delivers a host event to the running program; a `highlight` program's
  // answer comes back through `onSpans`, and a `document` program's through
  // `onDoc`, with the same `ticket`.
  input(event: HostEvent, ticket?: number): void {
    const session = this.#session;
    if (session?.ready && session.subscriptions.has(event.kind)) {
      session.worker.postMessage({ type: "input", event, ticket });
    }
  }

  #watch(session: Session, heartbeat: Heartbeat, budgetMs: number): () => void {
    const watch: Watch = { heartbeat, lastSeen: heartbeat.read(), since: this.#env.now() };
    return this.#env.every(this.#limits.pollMs, () => this.#check(session, watch, budgetMs));
  }

  #launch(job: Job, sink: RunSink, restarts: number): void {
    const worker = this.#env.spawn();
    const session: Session = {
      job,
      sink,
      worker,
      group: undefined,
      stopWatch: () => {},
      ready: false,
      failed: false,
      unheard: 0,
      stopGrace: undefined,
      subscriptions: new Set(),
      restarts,
      pending: [],
    };
    const { budgetMs } = this.#limits;
    const heartbeat = budgetMs === undefined ? undefined : new Heartbeat();
    if (heartbeat) session.stopWatch = this.#watch(session, heartbeat, budgetMs!);
    this.#session = session;
    if (job.mode === "once" && isThreadedModule(job.module)) {
      session.group = new WorkerGroup(
        {
          spawn: () => this.#env.spawn(),
          fail: (message) => this.#fail(session, message),
          output: (lines) => this.#session === session && sink.onOutput(lines),
        },
        job.module,
        createPolicy(job.compiler).tasks,
        job.schedule ?? FREE,
      );
    }
    worker.onmessage = (event) => this.#receive(session, event.data);
    worker.onerror = (event) => this.#fail(session, `your program stopped: ${event.message ?? "the worker failed"}`);
    const canvas = this.#env.surface();
    worker.postMessage(
      {
        type: "run",
        mode: job.mode,
        module: job.module,
        compiler: job.compiler,
        canvas,
        heartbeat: heartbeat?.buffer,
        group: session.group?.link,
      },
      [canvas],
    );
  }

  #receive(session: Session, message: FromWorker): void {
    if (this.#session !== session || session.group?.fromRoot(message)) return;
    switch (message.type) {
      case "ready":
        session.ready = true;
        session.subscriptions = new Set(message.subscriptions);
        session.sink.onReady?.();
        // Only the newest of the modules that arrived while it was starting is worth loading.
        session.pending = session.pending.slice(-1);
        if (session.pending[0]) this.#post(session, session.pending[0]);
        break;
      case "reloading":
        this.#heard(session);
        break;
      case "reloaded":
        session.subscriptions = new Set(message.subscriptions);
        session.job = { ...session.job, module: session.pending.shift() ?? session.job.module };
        session.sink.onReloaded?.(
          message.reason ? { outcome: message.outcome, reason: message.reason } : { outcome: message.outcome },
        );
        break;
      case "reload_failed":
        session.pending.shift();
        session.sink.onReloadFailed?.(message.message);
        break;
      case "output":
        session.sink.onOutput(message.lines);
        break;
      case "printed":
        session.sink.onPrinted?.(message.lines, message.dropped);
        break;
      case "spans":
        session.sink.onSpans?.(message.ticket, message.spans, message.edits);
        break;
      case "swatches":
        session.sink.onSwatches?.(message.swatches);
        break;
      case "doc":
        session.sink.onDoc?.(message.ticket, message.doc, message.binds);
        break;
      case "finished":
        session.group?.kill();
        session.sink.onFinished?.(message.liveAllocs);
        break;
      case "failed":
        this.#fail(session, message.message);
        break;
    }
  }

  #fail(session: Session, message: string): void {
    if (this.#session !== session) return;
    session.failed = true;
    // A program that never started has nothing to reload into.
    if (!session.ready) session.stopGrace?.();
    if (session.group) {
      session.group.handOver();
      this.stop();
    }
    session.sink.onFailed(message);
  }

  #check(session: Session, watch: Watch, budgetMs: number): void {
    if (this.#session !== session) return;
    const now = this.#env.now();
    const value = watch.heartbeat.read();
    if (value !== watch.lastSeen) {
      watch.lastSeen = value;
      watch.since = now;
    } else if (Heartbeat.busy(value) && now - watch.since >= budgetMs) {
      this.#overran(session);
    }
  }

  // A helper that got past `setup` starts over; one that never did, or keeps
  // overrunning, stays stopped so a restart cannot loop.
  #overran(session: Session): void {
    this.stop();
    const { job, sink } = session;
    sink.onFailed(OVER_BUDGET_MESSAGE);
    if (session.ready && session.restarts < MAX_RESTARTS) this.#launch(job, sink, session.restarts + 1);
  }
}
