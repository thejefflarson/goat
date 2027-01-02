// What the document link's thread test and its round-trip benchmark share: a widget held in
// memory, and the document program on a real thread under the real supervisor.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { Worker } from "node:worker_threads";
import { DocumentLink, type DocumentRunner, type DocumentView, type Selection } from "./document.ts";
import type { FromWorker, ToWorker } from "./protocol.ts";
import type { RawBind, RawDoc } from "./scene.ts";
import { Supervisor, type RunSink, type WorkerLike } from "./supervisor.ts";

export const compiler = await WebAssembly.compile(
  readFileSync(new URL("../target/wasm32-unknown-unknown/release/goat_web.wasm", import.meta.url)),
);
export const documentSource = readFileSync(new URL("../editor/document.goat", import.meta.url), "utf8");

export const until = async (predicate: () => boolean) => {
  const deadline = Date.now() + 20_000;
  while (!predicate()) {
    assert.ok(Date.now() < deadline, "timed out");
    await new Promise((wake) => setTimeout(wake, 5));
  }
};

export class FakeView implements DocumentView {
  value: string;
  anchor = 0;
  head = 0;
  applied: Array<{ from: number; to: number; insert: string; selection: Selection }> = [];
  announced: string[] = [];
  constructor(value = "") {
    this.value = value;
  }
  text = () => this.value;
  selection = () => ({ anchor: this.anchor, head: this.head });
  apply(from: number, to: number, insert: string, selection: Selection) {
    this.applied.push({ from, to, insert, selection });
    this.value = this.value.slice(0, from) + insert + this.value.slice(to);
    this.anchor = selection.anchor;
    this.head = selection.head;
  }
  announce(label: string) {
    this.announced.push(label);
  }
  // The person types `insert` over `cut` code units at `at`, as the widget would.
  type(at: number, insert: string, cut = 0) {
    this.value = this.value.slice(0, at) + insert + this.value.slice(at + cut);
    this.anchor = this.head = at + insert.length;
  }
}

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
  // The thread dies under the page, as a crashed worker does, and says so.
  crash() {
    void this.#thread.terminate();
    this.onerror?.({ message: "the worker crashed" });
  }
}

const capable = { crossOriginIsolated: true, SharedArrayBuffer, Worker: class {}, OffscreenCanvas: class {} };

// A supervisor over real threads, which also passes each Doc through `watch` once the link has it.
export function threaded(budgetMs: number, watch: (ticket: number) => void = () => {}) {
  const threads: ThreadWorker[] = [];
  const supervisor = new Supervisor(
    {
      spawn: () => {
        const thread = new ThreadWorker();
        threads.push(thread);
        return thread;
      },
      surface: () => ({ width: 1, height: 1 }) as OffscreenCanvas,
      now: () => performance.now(),
      every: (ms, tick) => {
        const handle = setInterval(tick, ms);
        return () => clearInterval(handle);
      },
    },
    capable,
    { budgetMs, pollMs: 20 },
  );
  const runner: DocumentRunner = {
    start: (job, sink: RunSink) =>
      supervisor.start(job, {
        ...sink,
        onDoc: (ticket: number, doc: RawDoc, binds: RawBind[]) => {
          sink.onDoc!(ticket, doc, binds);
          watch(ticket);
        },
      }),
    stop: () => supervisor.stop(),
    input: (event, ticket) => supervisor.input(event, ticket),
  };
  return { supervisor, runner, threads };
}

export function openLink(view: FakeView, runner: DocumentRunner, say: (message: string) => void = () => {}) {
  const link = new DocumentLink({
    compiler,
    source: documentSource,
    runner,
    view,
    say,
    now: () => Math.round(performance.now()),
    after: (ms, run) => void setTimeout(run, ms),
  });
  return link;
}
