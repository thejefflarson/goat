// Keystroke-to-Doc latency of the document program, on real threads:
//
//   cargo build -p goat_web --target wasm32-unknown-unknown --release
//   node web/document.bench.ts [--gate <ms>]
//
// Each sample types one character into the middle of a file, reports the change and the new
// caret as the browser does, and times the whole path until the program has answered both: the
// events the link builds, structured clone to the worker thread, goat `update` and `draw`,
// the Doc messages back, validation, and the link's own comparison of each Doc with the widget. Browser layout and paint come after and
// are not measured. With `--gate <ms>` the run fails if the 95th percentile of either the 5 KB
// file or the 1 MiB file passes the gate (ADR 0047: a command waits one round trip).

import { readFileSync, readdirSync } from "node:fs";
import { FakeView, openLink, threaded } from "./document.fixture.ts";

const WARMUP = 50;
const SAMPLES = 500;
const SMALL_BYTES = 5 * 1024;
const LARGE_BYTES = 1024 * 1024 - 4096;

const gateAt = process.argv.indexOf("--gate");
const gate = gateAt < 0 ? undefined : Number(process.argv[gateAt + 1]);
if (gate !== undefined && !(gate > 0)) throw new Error("--gate takes a number of milliseconds");

const read = (url: URL) => readFileSync(url, "utf8");
const examples = new URL("../examples/", import.meta.url);
const pieces = [
  ...readdirSync(examples).filter((name) => name.endsWith(".goat")).map((name) => read(new URL(name, examples))),
  ...readdirSync(new URL("canvas/", examples)).filter((name) => name.endsWith(".goat")).map((name) => read(new URL(`canvas/${name}`, examples))),
];

function file(bytes: number): string {
  let text = "";
  for (let i = 0; text.length < bytes; i++) text += pieces[i % pieces.length]!;
  return text.slice(0, bytes);
}

const percentile = (sorted: number[], p: number) => sorted[Math.min(sorted.length - 1, Math.floor(p * sorted.length))]!;

async function measure(label: string, text: string): Promise<number> {
  const view = new FakeView(text);
  let arrived: (() => void) | undefined;
  const { runner, threads } = threaded(30_000, () => arrived?.());
  const link = openLink(view, runner);
  const loaded = new Promise<void>((resolve) => (arrived = resolve));
  await link.start();
  await loaded;
  if (!link.active) throw new Error("the document program did not start");
  const middle = Math.floor(text.length / 2);
  const samples: number[] = [];
  for (let i = 0; i < WARMUP + SAMPLES; i++) {
    let answers = 0;
    const done = new Promise<void>((resolve) => (arrived = () => ++answers === 2 && resolve()));
    const started = performance.now();
    // Alternate a keystroke and a backspace so the file stays one size.
    if (i % 2 === 0) view.type(middle, "x");
    else view.type(middle, "", 1);
    link.changed();
    link.selected();
    await done;
    if (i >= WARMUP) samples.push(performance.now() - started);
  }
  link.stop();
  await Promise.all(threads.map((thread) => thread.exited));
  const sorted = [...samples].sort((a, b) => a - b);
  const p95 = percentile(sorted, 0.95);
  console.log(
    `${label}: ${text.length} bytes, n=${sorted.length} p50=${percentile(sorted, 0.5).toFixed(2)}ms p95=${p95.toFixed(2)}ms max=${sorted.at(-1)!.toFixed(2)}ms`,
  );
  return p95;
}

const results = [await measure("5 KB file", file(SMALL_BYTES)), await measure("1 MiB file", file(LARGE_BYTES))];
if (gate !== undefined && results.some((p95) => p95 > gate)) {
  console.error(`the document round trip's 95th percentile passed the ${gate} ms gate`);
  process.exit(1);
}
