// The page: compiles the program in the browser and hands it to the flasher.
import { compileFor, loadCompiler } from "../compile.ts";
import { Failure, NO_PORT, TOO_BIG, UNSUPPORTED } from "./failure.ts";
import { type BoardConsole, flash } from "./flasher.ts";
import { MAX_MODULE_BYTES } from "./region.ts";
import type { Port, Serial } from "./serial.ts";
import { lines, verdict } from "./verdict.ts";

// `HOST_BOARD` and `TARGET_BOARD_C3` of web/src/lib.rs.
const HOST_BOARD = 16;
const TARGET_BOARD_C3 = 16;

const element = <T extends HTMLElement>(id: string) => document.getElementById(id) as T;
const source = element<HTMLTextAreaElement>("source");
const example = element<HTMLSelectElement>("example");
const flashButton = element<HTMLButtonElement>("flash");
const stopButton = element<HTMLButtonElement>("stop");
const forgetButton = element<HTMLButtonElement>("forget");
const status = element("status");
const steps = element("steps");
const bar = element<HTMLProgressElement>("progress");
const output = element("console");

const serial = (navigator as unknown as { serial?: Serial }).serial;
let port: Port | null = null;
let following: BoardConsole | null = null;

async function bytes(path: string): Promise<Uint8Array<ArrayBuffer>> {
  const response = await fetch(path);
  if (!response.ok) throw new Error(`Could not load ${path}: HTTP ${response.status}`);
  return new Uint8Array(await response.arrayBuffer());
}

function say(text: string, failed = false): void {
  status.textContent = text;
  status.classList.toggle("failed", failed);
}

const step = (text: string) => steps.append(Object.assign(document.createElement("li"), { textContent: text }));

async function disconnect(): Promise<void> {
  const open = following;
  following = null;
  stopButton.disabled = true;
  await open?.stop();
}

// The board's bytes, shown as text and watched for the lines worth saying aloud,
// which `warned` is told of.
function show(warned: () => void): (chunk: Uint8Array) => void {
  const decoder = new TextDecoder();
  const read = lines((line) => {
    const told = verdict(line);
    if (!told) return;
    say(told, true);
    warned();
  });
  return (chunk) => {
    const text = decoder.decode(chunk, { stream: true });
    const atEnd = output.scrollTop + output.clientHeight >= output.scrollHeight - 4;
    output.append(text);
    if (atEnd) output.scrollTop = output.scrollHeight;
    read(text);
  };
}

async function run(serial: Serial, compiler: WebAssembly.Module, firmware: Uint8Array): Promise<void> {
  // The port picker needs the click that got us here, so it comes first.
  if (!port) {
    try {
      port = await serial.requestPort();
    } catch {
      throw new Failure(NO_PORT);
    }
  }
  await disconnect();
  steps.replaceChildren();
  output.replaceChildren();
  say("Compiling your program");
  const compiled = await compileFor(compiler, source.value, HOST_BOARD, TARGET_BOARD_C3);
  if (!compiled.ok) {
    output.textContent = compiled.diagnostics;
    say("Your program has a problem, shown below. Nothing was written.", true);
    return;
  }
  const { module } = compiled;
  if (module.length > MAX_MODULE_BYTES) {
    say(TOO_BIG(module.length, MAX_MODULE_BYTES), true);
    return;
  }
  step(`Compiled your program: ${module.length} bytes`);
  bar.hidden = false;
  bar.value = 0;
  say("Flashing. Leave the board plugged in.");
  // The board can report a problem while it is still being restarted.
  let warned = false;
  const listener = show(() => (warned = true));
  const open = await flash(serial, port, firmware, module, { step, done: (part) => (bar.value = part) }, listener);
  following = open;
  stopButton.disabled = false;
  bar.hidden = true;
  if (!warned) say("Your program is on the board. What it prints is below.");
  void open.ended.then((why) => {
    if (!why || following !== open) return;
    following = null;
    stopButton.disabled = true;
    port = null;
    say(why, true);
  });
}

async function start(): Promise<void> {
  if (!serial) {
    say(UNSUPPORTED, true);
    return;
  }
  const [compiler, firmware] = await Promise.all([loadCompiler("goat_web.wasm"), bytes("firmware.bin")]);
  const load = async () => {
    source.value = new TextDecoder().decode(await bytes(`examples/${example.value}.goat`));
  };
  example.addEventListener("change", () => void load());
  await load();

  const busy = (value: boolean) => {
    flashButton.disabled = forgetButton.disabled = value;
  };
  flashButton.addEventListener("click", () => {
    busy(true);
    run(serial, compiler, firmware)
      .catch((error: unknown) => {
        port = null;
        bar.hidden = true;
        say(error instanceof Error ? error.message : String(error), true);
      })
      .finally(() => busy(false));
  });
  stopButton.addEventListener("click", () => void disconnect().then(() => say("Disconnected from the board.")));
  forgetButton.addEventListener("click", () => {
    port = null;
    void disconnect().then(() => say("The next flash will ask which board."));
  });
  busy(false);
  say("Plug in the board, then click Flash.");
}

start().catch((error: unknown) => say(error instanceof Error ? error.message : String(error), true));
