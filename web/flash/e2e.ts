// Flashes an emulated ESP32-C3 from the page in headless Chrome. The page's
// serial port is bridged over HTTP to Espressif's QEMU: the reset lines restart
// it in ROM download mode or from flash, as they would the chip, and what it
// then runs comes back to the page's console. Run after `web/flash/build.sh uart`:
//
//   [GOAT_CHROME=...] node web/flash/e2e.ts [QEMU]
//
// It covers the page, the protocol against the real ROM loader and the loader
// firmware. It does not cover Chrome's own serial ports or a USB device.
import assert from "node:assert/strict";
import { type ChildProcess, spawn, spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { type IncomingMessage, type ServerResponse, createServer } from "node:http";
import { connect, createServer as createTcp, type AddressInfo, type Socket } from "node:net";
import { homedir, tmpdir } from "node:os";
import { fileURLToPath } from "node:url";
import { chrome } from "../browser-driver.fixture.ts";
import { createSiteServer } from "../serve.ts";
import { NO_PORT, UNSUPPORTED } from "./failure.ts";
import { MAX_MODULE_BYTES, REGION_ADDRESS } from "./region.ts";

function espressifQemu(): string {
  if (process.argv[2]) return process.argv[2];
  const knows = (qemu: string) => spawnSync(qemu, ["-M", "help"]).stdout?.includes("esp32c3");
  if (knows("qemu-system-riscv32")) return "qemu-system-riscv32";
  const tools = `${homedir()}/.espressif/tools/qemu-riscv32`;
  return `${tools}/${readdirSync(tools).at(-1)}/qemu/bin/qemu-system-riscv32`;
}

const qemu = espressifQemu();
const work = mkdtempSync(`${tmpdir()}/goat-flash-`);
const flash = `${work}/flash.bin`;
const sleep = (ms: number) => new Promise<void>((done) => setTimeout(done, ms));

// Bounds the test, so a page that never answers fails it rather than hangs it.
async function until<T>(what: string, probe: () => T | Promise<T>, ms = 180_000): Promise<NonNullable<T>> {
  for (const deadline = Date.now() + ms; Date.now() < deadline; await sleep(100)) {
    const found = await probe();
    if (found) return found;
  }
  throw new Error(`timed out waiting for ${what}`);
}

const freePort = () =>
  new Promise<number>((done) => {
    const probe = createTcp().listen(0, "127.0.0.1", () => {
      const { port } = probe.address() as AddressInfo;
      probe.close(() => done(port));
    });
  });

// The emulated board: one QEMU at a time, over one flash file.
let chip: { child: ChildProcess; serial: Socket } | null = null;
let heard = "";
const listeners = new Set<ServerResponse>();

async function powerOff(): Promise<void> {
  const off = chip;
  chip = null;
  if (!off || off.child.exitCode !== null || off.child.signalCode !== null) return;
  const gone = new Promise((done) => off.child.once("exit", done));
  off.serial.destroy();
  off.child.kill();
  await gone;
}

async function powerOn(download: boolean): Promise<void> {
  await powerOff();
  heard = "";
  const port = await freePort();
  const child = spawn(
    qemu,
    [
      "-M", "esp32c3", "-nographic", "-m", "4M", "-nic", "none", "-monitor", "none",
      "-global", "driver=timer.esp32c3.timg,property=wdt_disable,value=true",
      "-global", `driver=esp32c3.gpio,property=strap_mode,value=${download ? 0x02 : 0x08}`,
      "-drive", `file=${flash},if=mtd,format=raw`,
      // It waits for the connection, so no output is lost.
      "-serial", `tcp:127.0.0.1:${port},server`,
    ],
    { stdio: "ignore" },
  );
  const serial = await until("QEMU's serial port", () =>
    new Promise<Socket | null>((done) => {
      const socket = connect(port, "127.0.0.1", () => done(socket));
      socket.once("error", () => done(null));
    }),
  );
  serial.on("data", (bytes) => {
    heard += bytes;
    for (const listener of listeners) listener.write(bytes);
  });
  serial.on("error", () => {});
  chip = { child, serial };
}

// The reset lines, read as the chip reads them: the boot mode is latched when
// reset is released, and is download mode if the other line was up.
let terminal = false;
let request = false;
let latched = false;
const resets = { download: 0, program: 0 };
// How long the port leaves the bus at the next reset.
let dropFor = 0;
let back = 0;

async function signals(set: { dataTerminalReady?: boolean; requestToSend?: boolean }): Promise<void> {
  const released = request && set.requestToSend === false;
  terminal = set.dataTerminalReady ?? terminal;
  request = set.requestToSend ?? request;
  latched ||= terminal;
  if (!released) return;
  const download = latched;
  latched = false;
  resets[download ? "download" : "program"]++;
  if (dropFor) {
    back = Date.now() + dropFor;
    dropFor = 0;
    for (const listener of listeners) listener.end();
    listeners.clear();
  }
  await powerOn(download);
}

const body = async (request: IncomingMessage) => {
  const chunks: Buffer[] = [];
  for await (const chunk of request) chunks.push(chunk);
  return Buffer.concat(chunks);
};

const site = createSiteServer(fileURLToPath(new URL("site", import.meta.url)));
const server = createServer(async (incoming, response) => {
  if (incoming.url === "/serial" && incoming.method === "GET") {
    if (Date.now() < back) return void response.writeHead(503).end();
    response.writeHead(200, { "content-type": "application/octet-stream" });
    response.flushHeaders();
    listeners.add(response);
    response.on("close", () => listeners.delete(response));
  } else if (incoming.url === "/serial") {
    chip?.serial.write(await body(incoming));
    response.end();
  } else if (incoming.url === "/signals") {
    await signals(JSON.parse(String(await body(incoming))));
    response.end();
  } else {
    site.emit("request", incoming, response);
  }
});

// A `navigator.serial` with one port, the bridge. A port that leaves the bus
// ends its stream with the error Chrome gives.
const fakeSerial = `
  const lost = () => new DOMException("The device has been lost.", "NetworkError");
  const port = {
    readable: null,
    writable: null,
    getInfo: () => ({ usbVendorId: 0x303a, usbProductId: 0x1001 }),
    async setSignals(set) {
      if (!this.readable) throw lost();
      await fetch("/signals", { method: "POST", body: JSON.stringify(set) });
    },
    async open() {
      const abort = new AbortController();
      const response = await fetch("/serial", { signal: abort.signal });
      if (!response.ok) throw new DOMException("Failed to open serial port.", "NetworkError");
      const from = response.body.getReader();
      this.abort = abort;
      this.readable = new ReadableStream({
        pull: async (to) => {
          const { value, done } = await from.read();
          if (!done) return to.enqueue(value);
          this.readable = this.writable = null;
          to.error(lost());
        },
      });
      this.writable = new WritableStream({ write: async (chunk) => { await fetch("/serial", { method: "POST", body: chunk }); } });
    },
    async close() {
      if (this.readable?.locked || this.writable?.locked) throw new TypeError("a stream is still locked");
      this.abort?.abort();
      this.readable = this.writable = null;
    },
  };
  Object.defineProperty(navigator, "serial", {
    configurable: true,
    value: {
      requestPort: async () => { if (window.noPort) throw new DOMException("No port selected.", "NotFoundError"); return port; },
      getPorts: async () => [port],
    },
  });
`;

const patch = (change: (image: Buffer) => void) => {
  const image = readFileSync(flash);
  change(image);
  writeFileSync(flash, image);
};

// A program of `n` functions, to make a module of a chosen size: about 235 bytes each.
const functions = (n: number) =>
  Array.from({ length: n }, (_, i) => `f${i} = program(x) do print("function number ${i}"); x + ${i} done`)
    .concat(Array.from({ length: n }, (_, i) => `print(f${i}(1));`), "print(0)")
    .join("\n");

const browser = await (async () => {
  writeFileSync(flash, Buffer.alloc(4 * 1024 * 1024, 0xff));
  await new Promise<void>((done) => server.listen(0, "127.0.0.1", done));
  return chrome();
})();

try {
  const origin = `http://127.0.0.1:${(server.address() as AddressInfo).port}/`;
  const text = (id: string) => browser.evaluate<string>(`document.getElementById("${id}").textContent`);
  const ready = () => until("the page", () => browser.evaluate<boolean>(`document.getElementById("flash")?.disabled === false`));
  await browser.preload(fakeSerial);
  await browser.goto(origin);
  await ready();

  const choose = async (example: string) => {
    await browser.evaluate(`(() => { const e = document.getElementById("example"); e.value = "${example}"; e.dispatchEvent(new Event("change")); })()`);
    await until(`the ${example} example`, () => browser.evaluate<boolean>(`document.getElementById("source").value.length > 0`));
    await sleep(300);
  };
  const type = (source: string) => browser.evaluate(`document.getElementById("source").value = ${JSON.stringify(source)}`);
  // Clicks Flash and returns the status once the page has finished.
  const click = async () => {
    await browser.evaluate(`document.getElementById("flash").click()`);
    await until("the flash", () => browser.evaluate<boolean>(`!document.getElementById("flash").disabled`));
    return text("status");
  };
  const printed = async (line: RegExp) => {
    await until(`${line} in the console`, async () => line.test((await text("console")).replaceAll("\r", ""))).catch(
      async (error) => {
        throw new Error(`${error.message}\n${await text("console")}`);
      },
    );
  };
  const flashes = async (title: string, ...expected: RegExp[]) => {
    console.log(`== ${title}`);
    const began = Date.now();
    const status = await click();
    assert.match(status, /is on the board/, `${status}\n${await text("steps")}`);
    for (const line of expected) await printed(line);
    console.log(`   ${((Date.now() - began) / 1000).toFixed(1)} s; ${(await text("steps")).slice(0, 200)}`);
  };

  await choose("hello");
  await flashes("a blank chip", /^hello from goat$/m, /^goat: first run Ok\(0\)/m);
  assert.match(await text("steps"), /Wrote and checked the firmware/);
  assert.deepEqual(resets, { download: 1, program: 1 });

  await type(`fib = program(n) do
  if n < 2 then n
  else fib(n - 1) + fib(n - 2)
  done
done
print("second program");
fib(15)`);
  dropFor = 1000;
  await flashes("a second program, with the port leaving the bus at the reset", /^second program$/m, /^610$/m, /^goat: first run Ok\(0\)/m);
  assert.match(await text("steps"), /already has the firmware/);

  await choose("dict");
  await flashes("a program over 30 KB", /^goat: first run Ok\(0\)/m);
  const size = Number(/goat: boot, module (\d+) bytes/.exec(await text("console"))![1]);
  assert.ok(size > 30_000, `dict is ${size} bytes`);

  console.log("== a program the board has no call for");
  await type("forward(10)");
  assert.match(await click(), /has a problem/);
  assert.match(await text("console"), /this board has no `forward`/);

  console.log("== too big for the board's memory, which only the board knows");
  await type(functions(250));
  assert.match(await click(), /is on the board|too big/, await text("console"));
  await until("the board's refusal", async () => /too big for this board/.test(await text("status")));
  console.log(`   ${(await text("console")).split("\n").find((line) => line.includes("failed"))}`);

  console.log("== too big to hold at all");
  const before = resets.download;
  await type(functions(300));
  const refused = await click();
  assert.match(refused, new RegExp(`too big for this board: it compiles to \\d+ bytes and the board holds ${MAX_MODULE_BYTES}`), refused);
  assert.equal(resets.download, before, "the board was not touched");

  console.log("== one byte of the stored program changed");
  patch((image) => (image[REGION_ADDRESS + 40]! ^= 1));
  await powerOn(false);
  await until("the damaged notice", () => heard.includes("goat: the stored program is damaged: flash it again"));
  console.log("== no program stored");
  patch((image) => image.fill(0xff, REGION_ADDRESS, REGION_ADDRESS + 4096));
  await powerOn(false);
  await until("the empty notice", () => heard.includes("goat: no program stored"));

  console.log("== no port chosen, and a browser without serial ports");
  await choose("hello");
  await browser.evaluate(`window.noPort = true; document.getElementById("forget").click()`);
  await sleep(300);
  assert.equal(await click(), NO_PORT);
  await browser.preload(`Object.defineProperty(navigator, "serial", { value: undefined });`);
  await browser.goto(origin);
  await until("the notice", async () => (await text("status")) === UNSUPPORTED);
  console.log("PASS");
} finally {
  await browser.close();
  await powerOff();
  server.closeAllConnections();
  server.close();
  rmSync(work, { recursive: true, force: true, maxRetries: 5 });
}
