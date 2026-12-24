// What runs inside the goat worker. The worker owns the module, the per-frame
// loop and the OffscreenCanvas, so `goat_update` and `goat_draw` stay
// synchronous exactly as ADR 0015 defines them. Input arrives by message; a
// helper program's heartbeat word tells the supervisor when it is inside a call.

import {
  type DomEvent,
  type InteractiveExports,
  type ListenerTarget,
  type Hosted,
  type LoopCanvas,
  createHosted,
  instantiateCompiled,
  instantiateInteractive,
  resetHosted,
  instantiateWithScene,
  isReloadableModule,
  startLoop,
} from "./loop.ts";
import { createPolicy } from "./policy.ts";
import { Outbox } from "./printed.ts";
import { type FromWorker, type GroupLink, Heartbeat, type ToWorker } from "./protocol.ts";
import { animate, run, stopMessage } from "./runtime.ts";
import { runRoot, runTask } from "./threaded.ts";
import { CanvasScene, DocScene, type DrawingContext, type HostEvent, SpanScene, SwatchScene, constructEvent, subscriptions } from "./scene.ts";

export interface WorkerCoreEnv {
  post(message: FromWorker): void;
  raf(callback: (time: number) => void): number;
  cancelRaf(handle: number): void;
  now?(): number;
}

// Input comes from the page as host events, so the loop has no listeners to wire.
const NO_LISTENERS: ListenerTarget = {
  addEventListener(_type: string, _listener: (event: DomEvent) => void) {},
  removeEventListener(_type: string, _listener: (event: DomEvent) => void) {},
};

// A program over the editor vocabulary: `update` takes each input event, and
// `draw` runs once after an `Edited` one, so the spans or edits cost one scan
// per edit.
interface Highlighter {
  exports: InteractiveExports;
  scene: SpanScene;
  heartbeat: Heartbeat;
  model: number;
}

// A program over the document vocabulary: `update` takes each input event and
// `draw` runs after every one, so each event is answered with the whole `Doc`.
interface Document {
  exports: InteractiveExports;
  scene: DocScene;
  heartbeat: Heartbeat;
  model: number;
}

export function createWorkerCore(env: WorkerCoreEnv) {
  let loop: ReturnType<typeof startLoop> | undefined;
  let highlighter: Highlighter | undefined;
  let document: Document | undefined;
  let reloadable: { ctx: DrawingContext; hosted: Hosted } | undefined;
  const printed = new Outbox((lines) => env.post({ type: "printed", ...lines }), env.now);

  const runInteractiveProgram = async (message: Extract<ToWorker, { type: "run" }>) => {
    const { canvas } = message;
    const ctx = canvas.getContext("2d") as DrawingContext;
    const hosted = isReloadableModule(new WebAssembly.Module(message.module)) ? createHosted() : undefined;
    const exports = await instantiateInteractive(message.module, ctx, hosted, printed.printer);
    reloadable = hosted && { ctx, hosted };
    const surface: LoopCanvas = {
      ...NO_LISTENERS,
      width: canvas.width,
      height: canvas.height,
      getBoundingClientRect: () => ({ left: 0, top: 0, width: canvas.width, height: canvas.height }),
    };
    loop = startLoop(exports, {
      canvas: surface,
      keys: NO_LISTENERS,
      raf: printed.framed(env.raf),
      cancelRaf: env.cancelRaf,
      onError: (failure) => {
        printed.end();
        env.post({ type: "failed", message: failure });
      },
      policy: createPolicy(message.compiler),
    });
    printed.flush();
    if (loop.running) env.post({ type: "ready", subscriptions: subscriptions(exports) });
  };

  const runHighlighter = async (message: Extract<ToWorker, { type: "run" }>) => {
    const heartbeat = new Heartbeat(message.heartbeat);
    const scene = new SpanScene();
    const exports = await instantiateWithScene(message.module, scene);
    const model = heartbeat.during(() => exports.goat_setup());
    highlighter = { exports, scene, heartbeat, model };
    env.post({ type: "ready", subscriptions: subscriptions(exports) });
  };

  const runDocument = async (message: Extract<ToWorker, { type: "run" }>) => {
    const heartbeat = new Heartbeat(message.heartbeat);
    const scene = new DocScene();
    const exports = await instantiateWithScene(message.module, scene);
    const model = heartbeat.during(() => exports.goat_setup());
    document = { exports, scene, heartbeat, model };
    env.post({ type: "ready", subscriptions: subscriptions(exports) });
  };

  const runTheme = async (message: Extract<ToWorker, { type: "run" }>) => {
    const heartbeat = new Heartbeat(message.heartbeat);
    const scene = new SwatchScene();
    const exports = await instantiateWithScene(message.module, scene);
    heartbeat.during(() => exports.goat_draw(exports.goat_setup()));
    env.post({ type: "swatches", swatches: scene.take() });
  };

  const highlight = (session: Highlighter, event: HostEvent, ticket: number | undefined) => {
    const { exports, heartbeat, scene } = session;
    session.model = heartbeat.during(() => {
      const built = constructEvent(exports, event);
      return built === null ? session.model : exports.goat_update(session.model, built);
    });
    if (event.kind !== "Edited") return;
    heartbeat.during(() => exports.goat_draw(session.model));
    env.post({ type: "spans", ticket: ticket ?? 0, spans: scene.take(), edits: scene.takeEdits() });
  };

  const answer = (session: Document, event: HostEvent, ticket: number | undefined) => {
    const { exports, heartbeat, scene } = session;
    session.model = heartbeat.during(() => {
      const built = constructEvent(exports, event);
      return built === null ? session.model : exports.goat_update(session.model, built);
    });
    heartbeat.during(() => exports.goat_draw(session.model));
    const drawn = scene.take();
    if (!drawn) throw new Error("the document program drew no document");
    env.post({ type: "doc", ticket: ticket ?? 0, ...drawn });
  };

  const reloadProgram = async (module: Uint8Array<ArrayBuffer>) => {
    if (!loop?.running || !reloadable || !isReloadableModule(new WebAssembly.Module(module))) {
      return env.post({ type: "reload_failed", message: "press Run to start this version" });
    }
    const { ctx, hosted } = reloadable;
    try {
      const compiled = await WebAssembly.compile(module);
      // The new `init` prints before the page knows whether the program started over.
      printed.hold();
      const instantiate = () => instantiateCompiled(compiled, new CanvasScene(ctx), hosted, printed.printer);
      const next = instantiate();
      const reloaded = loop.reload(next, () => {
        resetHosted(hosted);
        return instantiate();
      });
      if (loop.running) env.post({ type: "reloaded", ...reloaded, subscriptions: subscriptions(next) });
    } catch (e) {
      env.post({ type: "reload_failed", message: e instanceof Error ? e.message : String(e) });
      printed.end();
    } finally {
      printed.release();
    }
  };

  const runOnceProgram = async (message: Extract<ToWorker, { type: "run" }>) => {
    const lines: string[] = [];
    const print = () => env.post({ type: "output", lines });
    const { commands } = await run(message.module, { onOutput: (line) => lines.push(line) }).catch((e: unknown) => {
      if (lines.length > 0) print();
      throw e;
    });
    print();
    await animate(message.canvas, commands, { raf: (frame) => void env.raf(frame) });
    env.post({ type: "finished" });
  };

  // The root of a threaded program: its tasks' lines reach the page as they print, and the
  // page answers `settle` once the tasks have ended.
  const runThreadedRoot = async (message: Extract<ToWorker, { type: "run" }> & { group: GroupLink }) => {
    const { commands, liveAllocs } = await runRoot(message.module, { post: env.post, link: message.group });
    await animate(message.canvas, commands, { raf: (frame) => void env.raf(frame) });
    env.post({ type: "finished", liveAllocs });
  };

  return {
    async handle(message: ToWorker): Promise<void> {
      try {
        if (message.type === "task") {
          return await runTask(message.module, { post: env.post, link: message.group }, message);
        }
        if (message.type === "input") {
          if (highlighter) return highlight(highlighter, message.event, message.ticket);
          if (document) return answer(document, message.event, message.ticket);
          return loop?.send(message.event);
        }
        if (message.type === "reload") {
          env.post({ type: "reloading" });
          return await reloadProgram(message.module);
        }
        if (message.mode === "highlight") return await runHighlighter(message);
        if (message.mode === "document") return await runDocument(message);
        if (message.mode === "theme") return await runTheme(message);
        if (message.mode === "once" && message.group) return await runThreadedRoot({ ...message, group: message.group });
        await (message.mode === "interactive" ? runInteractiveProgram(message) : runOnceProgram(message));
      } catch (e) {
        env.post({ type: "failed", message: `your program stopped: ${stopMessage(e)}` });
      }
    },
  };
}
