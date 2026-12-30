import { invoke } from "../compile.ts";
import { MAX_MODULE_BYTES, REGION_ADDRESS, moduleRegion } from "./region.ts";
import { Rom, type Port } from "./rom.ts";

// `HOST_BOARD` and `TARGET_BOARD_C3` of web/src/lib.rs.
const HOST_BOARD = 16;
const TARGET_BOARD_C3 = 16;

interface Serial {
  requestPort(): Promise<Port & { open(options: { baudRate: number }): Promise<void>; close(): Promise<void> }>;
}

const element = <T extends HTMLElement>(id: string) => document.getElementById(id) as T;

async function bytes(path: string): Promise<Uint8Array<ArrayBuffer>> {
  const response = await fetch(path);
  if (!response.ok) throw new Error(`could not load ${path}: HTTP ${response.status}`);
  return new Uint8Array(await response.arrayBuffer());
}

const compiler = await WebAssembly.compile(await bytes("goat_web.wasm"));
const firmware = await bytes("firmware.bin");

async function compileForBoard(source: string): Promise<Uint8Array> {
  const instance = await WebAssembly.instantiate(compiler, {});
  const { ok, payload } = invoke(instance, (e, ptr, len) => e.gw_compile(HOST_BOARD, TARGET_BOARD_C3, ptr, len), source);
  if (!ok) throw new Error(new TextDecoder().decode(payload));
  return payload;
}

const log = (line: string) => (element("log").textContent += `${line}\n`);

async function flash(): Promise<void> {
  const serial = (navigator as unknown as { serial?: Serial }).serial;
  if (!serial) throw new Error("this browser has no WebSerial");
  // The port picker needs the click's activation, so it comes first.
  const port = await serial.requestPort();
  const module = await compileForBoard(element<HTMLTextAreaElement>("source").value);
  const region = moduleRegion(module);
  log(`compiled: ${module.length} of ${MAX_MODULE_BYTES} bytes`);
  await port.open({ baudRate: 115200 });
  const rom = new Rom(port);
  try {
    await rom.connect();
    const wrote = await rom.write(0, firmware);
    log(wrote ? `firmware written: ${firmware.length} bytes` : "firmware already there");
    log((await rom.write(REGION_ADDRESS, region)) ? "program written" : "program already there");
    await rom.restart();
  } finally {
    await rom.release();
    await port.close();
  }
  log("done");
}

element("flash").addEventListener("click", () => {
  element("log").textContent = "";
  flash().catch((error: unknown) => log(`failed: ${error instanceof Error ? error.message : error}`));
});
element<HTMLButtonElement>("flash").disabled = false;
