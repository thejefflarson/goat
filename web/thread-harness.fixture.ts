// What the thread tests share: node's worker_threads standing in for Web Workers, and a
// supervisor over them that notes what its sink hears.

import assert from "node:assert/strict";
import { Worker } from "node:worker_threads";
import type { FromWorker, ToWorker } from "./protocol.ts";
import { type RunSink, Supervisor, type WorkerLike } from "./supervisor.ts";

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

export function harness(limits: { frameMs: number; onceMs: number }) {
  const threads: ThreadWorker[] = [];
  const supervisor = new Supervisor(
    {
      spawn: () => {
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
    { ...limits, pollMs: 20 },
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
    onFinished: (live) => note(live === undefined ? "finished" : `finished:${live}`),
    onFailed: (message) => note(`failed:${message}`),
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
