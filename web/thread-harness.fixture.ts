// What the thread tests share: node's worker_threads standing in for Web Workers, and a
// supervisor over them that notes what its sink hears.

import "./browser-text.fixture.ts";
import assert from "node:assert/strict";
import { Worker } from "node:worker_threads";
import type { FromWorker, ToWorker } from "./protocol.ts";
import { type Limits, type RunSink, Supervisor, type WorkerLike } from "./supervisor.ts";

export class ThreadWorker implements WorkerLike {
  onmessage: WorkerLike["onmessage"] = null;
  onerror: WorkerLike["onerror"] = null;
  exited: Promise<void>;
  #thread = new Worker(new URL("./worker-thread.fixture.ts", import.meta.url));

  constructor() {
    this.#thread.on("message", (data: FromWorker) => this.onmessage?.({ data }));
    this.#thread.on("error", (e: Error) => this.onerror?.({ message: e.message }));
    this.exited = new Promise((resolve) => this.#thread.once("exit", () => resolve()));
  }
  postMessage(message: ToWorker) {
    this.#thread.postMessage(message);
  }
  terminate() {
    void this.#thread.terminate();
  }
}

const capable = { crossOriginIsolated: true, SharedArrayBuffer, Worker: class {}, OffscreenCanvas: class {} };

// `canSpawn` lets a test refuse a worker, as a computer out of threads would.
export function harness(limits: Partial<Limits> = {}, canSpawn: (spawned: number) => boolean = () => true) {
  const threads: ThreadWorker[] = [];
  const supervisor = new Supervisor(
    {
      spawn: () => {
        if (!canSpawn(threads.length)) throw new Error("no more threads");
        const thread = new ThreadWorker();
        threads.push(thread);
        return thread;
      },
      surface: () => ({ width: 300, height: 300 }) as OffscreenCanvas,
      now: () => performance.now(),
      every: (ms, tick) => {
        const handle = setInterval(tick, ms);
        return () => clearInterval(handle);
      },
    },
    capable,
    { pollMs: 20, ...limits },
  );
  const events: string[] = [];
  const waiters: Array<() => void> = [];
  const note = (event: string) => {
    events.push(event);
    waiters.splice(0).forEach((wake) => wake());
  };
  const sink: RunSink = {
    onReady: () => note("ready"),
    onOutput: (lines) => note(`output:${lines.join("|")}`),
    onPrinted: (lines) => note(`printed:${lines.join("|")}`),
    onFinished: (live) => note(live === undefined ? "finished" : `finished:${live}`),
    onFailed: (message) => note(`failed:${message}`),
    onReloaded: ({ outcome, reason }) => note(`reloaded:${outcome}:${reason?.kind ?? ""}`),
  };
  const until = async (predicate: () => boolean) => {
    const deadline = Date.now() + 20_000;
    while (!predicate()) {
      assert.ok(Date.now() < deadline, `timed out: ${events.join(", ")}`);
      await new Promise<void>((wake) => {
        waiters.push(wake);
        setTimeout(wake, 50);
      });
    }
  };
  return { supervisor, threads, events, sink, until };
}
