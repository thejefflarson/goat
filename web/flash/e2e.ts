// Flashes an emulated ESP32-C3 from the prototype page in headless Chrome, with
// the serial port bridged over HTTP to QEMU's ROM download mode, then boots
// the flash it wrote. Run after `web/flash/build.sh 2 uart`:
//
//   node web/flash/e2e.ts [QEMU] [CHROME]
import assert from "node:assert/strict";
import { type ChildProcess, spawn } from "node:child_process";
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { connect, createServer as createTcp, type AddressInfo, type Socket } from "node:net";
import { homedir, tmpdir } from "node:os";
import { fileURLToPath } from "node:url";
import { REGION_ADDRESS } from "./region.ts";

const site = new URL("site/", import.meta.url);
const tools = `${homedir()}/.espressif/tools/qemu-riscv32`;
const qemu = process.argv[2] ?? `${tools}/${readdirSync(tools).at(-1)}/qemu/bin/qemu-system-riscv32`;
const chrome = process.argv[3] ?? "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome";
const work = mkdtempSync(`${tmpdir()}/goat-flash-`);
const flash = `${work}/flash.bin`;
const started: ChildProcess[] = [];
const sleep = (ms: number) => new Promise((done) => setTimeout(done, ms));

async function until<T>(what: string, probe: () => T | Promise<T>, ms = 120_000): Promise<NonNullable<T>> {
  for (const deadline = Date.now() + ms; Date.now() < deadline; await sleep(100)) {
    const found = await probe();
    if (found) return found;
  }
  throw new Error(`timed out waiting for ${what}`);
}

function start(command: string, args: string[]): ChildProcess {
  const child = spawn(command, args, { stdio: ["ignore", "pipe", "pipe"] });
  started.push(child);
  return child;
}

async function stop(child: ChildProcess): Promise<void> {
  if (child.exitCode !== null || child.signalCode !== null) return;
  const gone = new Promise((done) => child.once("exit", done));
  child.kill();
  await gone;
}

const machine = (strap: number) => [
  "-M", "esp32c3", "-nographic", "-m", "4M", "-nic", "none",
  "-global", "driver=timer.esp32c3.timg,property=wdt_disable,value=true",
  "-global", `driver=esp32c3.gpio,property=strap_mode,value=${strap}`,
  "-drive", `file=${flash},if=mtd,format=raw`,
];

// Boots from flash and returns the console once it has printed `marker`.
async function boot(marker: string): Promise<string> {
  const child = start(qemu, machine(0x08));
  let output = "";
  child.stdout!.on("data", (chunk) => (output += chunk));
  child.stderr!.on("data", (chunk) => (output += chunk));
  await until(`"${marker}"`, () => output.includes(marker)).catch((error) => {
    throw new Error(`${error.message}\n${output}`);
  });
  await stop(child);
  return output.replaceAll("\r", "");
}

function show(output: string): void {
  const lines = output.split("\n").filter((line) => line && !/^(ESP-ROM|Build:|rst:|SPIWP|mode:|load:|entry|I \()/.test(line));
  console.log(lines.slice(0, 12).map((line) => `    | ${line}`).join("\n"));
}

// The serial bridge: GET /serial streams what the chip sends, POST /serial
// writes to it.
let serial: Socket;
let sent = 0;
const server = createServer((request, response) => {
  if (request.url === "/serial") {
    if (request.method === "POST") {
      request.on("data", (chunk) => {
        sent += chunk.length;
        serial.write(chunk);
      });
      request.on("end", () => response.end());
    } else {
      response.writeHead(200, { "content-type": "application/octet-stream" });
      response.flushHeaders();
      const forward = (chunk: Buffer) => response.write(chunk);
      serial.on("data", forward);
      response.on("close", () => serial.off("data", forward));
    }
    return;
  }
  const file = new URL(`.${request.url === "/" ? "/index.html" : request.url}`, site);
  const name = file.pathname;
  try {
    if (!file.href.startsWith(site.href)) throw new Error("outside the site");
    const body = readFileSync(file);
    const type = name.endsWith(".js") ? "text/javascript" : name.endsWith(".html") ? "text/html" : "application/octet-stream";
    response.writeHead(200, { "content-type": type }).end(body);
  } catch {
    response.writeHead(404).end();
  }
});

// A `navigator.serial` whose one port is the bridge, installed before the page runs.
const fakeSerial = `
  Object.defineProperty(navigator, "serial", { value: { requestPort: async () => {
    const abort = new AbortController();
    return {
      getInfo: () => ({}),
      setSignals: async () => {},
      async open() {
        const response = await fetch("/serial", { signal: abort.signal });
        this.readable = response.body;
        this.writable = new WritableStream({ write: async (chunk) => { await fetch("/serial", { method: "POST", body: chunk }); } });
      },
      async close() {
        if (this.readable.locked || this.writable.locked) throw new Error("a stream is still locked");
        abort.abort();
      },
    };
  } } });
`;

async function browser(): Promise<(method: string, params?: object) => Promise<any>> {
  const profile = `${work}/profile`;
  start(chrome, ["--headless=new", "--remote-debugging-port=0", `--user-data-dir=${profile}`, "--no-first-run", "about:blank"]);
  const port = await until("Chrome", () => {
    try {
      return readFileSync(`${profile}/DevToolsActivePort`, "utf8").split("\n")[0];
    } catch {
      return "";
    }
  });
  const target = await until("a tab", async () => {
    const tabs = (await (await fetch(`http://127.0.0.1:${port}/json/list`)).json()) as any[];
    return tabs.find((tab) => tab.type === "page");
  });
  const socket = new WebSocket(target.webSocketDebuggerUrl);
  await new Promise((done) => socket.addEventListener("open", done));
  const waiting = new Map<number, (value: any) => void>();
  socket.addEventListener("message", (event) => {
    const message = JSON.parse(event.data);
    waiting.get(message.id)?.(message);
  });
  let id = 0;
  return (method, params = {}) =>
    new Promise((done, fail) => {
      waiting.set(++id, (m) => (m.error ? fail(new Error(m.error.message)) : done(m.result)));
      socket.send(JSON.stringify({ id, method, params }));
    });
}

const freePort = () =>
  new Promise<number>((done) => {
    const probe = createTcp().listen(0, "127.0.0.1", () => {
      const { port } = probe.address() as AddressInfo;
      probe.close(() => done(port));
    });
  });

async function flashFromPage(cdp: Awaited<ReturnType<typeof browser>>, source: string): Promise<void> {
  const port = await freePort();
  const chip = start(qemu, [...machine(0x02), "-serial", `tcp:127.0.0.1:${port},server,nowait`, "-monitor", "none"]);
  serial = await until("QEMU's serial port", () =>
    new Promise<Socket | null>((done) => {
      const socket = connect(port, "127.0.0.1", () => done(socket));
      socket.once("error", () => done(null));
    }),
  );
  const evaluate = async (expression: string) =>
    (await cdp("Runtime.evaluate", { expression, returnByValue: true })).result.value;
  await until("the page", () => evaluate(`document.getElementById("flash")?.disabled === false`));
  sent = 0;
  const began = Date.now();
  await evaluate(`document.getElementById("source").value = ${JSON.stringify(source)};
    document.getElementById("flash").click()`);
  const log = await until("the flash", () =>
    evaluate(`(t => /^(done|failed)/m.test(t) && t)(document.getElementById("log").textContent)`),
  );
  console.log(log.trimEnd().replace(/^/gm, "    > "));
  console.log(`    ${sent} bytes sent to the chip in ${((Date.now() - began) / 1000).toFixed(1)} s of emulation`);
  assert.match(log, /^done$/m);
  serial.destroy();
  await stop(chip);
}

function patch(change: (image: Buffer) => void): void {
  const image = readFileSync(flash);
  change(image);
  writeFileSync(flash, image);
}

try {
  writeFileSync(flash, Buffer.alloc(4 * 1024 * 1024, 0xff));
  await new Promise<void>((done) => server.listen(0, "127.0.0.1", done));
  const origin = `http://127.0.0.1:${(server.address() as AddressInfo).port}/`;
  const cdp = await browser();
  await cdp("Page.enable");
  await cdp("Page.addScriptToEvaluateOnNewDocument", { source: fakeSerial });
  await cdp("Page.navigate", { url: origin });

  const run = async (title: string, source: string, expected: RegExp[]) => {
    console.log(`\n== ${title}`);
    await flashFromPage(cdp, source);
    const output = await boot("goat: first run");
    show(output);
    for (const line of expected) assert.match(output, line);
  };
  await run("blank chip, first program", `"first program, compiled in the browser"`, [
    /^goat: stored module, \d+ of 32768 bytes$/m,
    /^first program, compiled in the browser$/m,
    /^goat: first run Ok\(0\)/m,
  ]);
  await run("second program over the first", `fib = program(n) do
  if n < 2 then n
  else fib(n - 1) + fib(n - 2)
  done
done
print("second program");
fib(15)`, [/^second program$/m, /^610$/m, /^goat: first run Ok\(0\)/m]);

  console.log("\n== one byte of the stored module changed");
  patch((image) => (image[REGION_ADDRESS + 40]! ^= 1));
  const damaged = await boot("goat: first run");
  show(damaged);
  assert.match(damaged, /^goat: stored module fails its checksum, running the built-in module$/m);
  assert.match(damaged, /^goat: first run Ok\(0\)/m);

  console.log("\n== region erased");
  patch((image) => image.fill(0xff, REGION_ADDRESS, REGION_ADDRESS + 4096));
  const empty = await boot("goat: first run");
  show(empty);
  assert.match(empty, /^goat: none stored, running the built-in module$/m);
  console.log("\nPASS");
} finally {
  server.close();
  for (const child of started) await stop(child);
  rmSync(work, { recursive: true, force: true, maxRetries: 5 });
}
process.exit(0);
