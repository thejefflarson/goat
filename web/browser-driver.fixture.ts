// Drives a headless Chrome (DevTools protocol) or Firefox (WebDriver BiDi) over a
// WebSocket, with a throwaway profile and no dependencies, for editor.browser.ts.

import { type ChildProcess, spawn } from "node:child_process";
import { existsSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { inflateSync } from "node:zlib";

export type BrowserName = "chrome" | "firefox";
export type Modifier = "Alt" | "Control" | "Meta" | "Shift";

export interface View {
  width: number;
  height: number;
  scale: number;
}

export interface Driver {
  readonly name: BrowserName;
  // Runs `source` before each page's own scripts.
  preload(source: string): Promise<void>;
  goto(url: string): Promise<void>;
  // The value of the expression in the page, a promise awaited.
  evaluate<T>(expression: string): Promise<T>;
  press(key: string, modifiers?: Modifier[]): Promise<void>;
  // The browser's own undo command, as its Edit menu gives it. Firefox's protocol has
  // no such command, so there it is `execCommand`, which raises no `beforeinput`.
  undo(): Promise<void>;
  click(x: number, y: number): Promise<void>;
  viewport(view: View): Promise<void>;
  screenshot(): Promise<Image>;
  close(): Promise<void>;
  // Chrome's own protocol, for what only it can do.
  cdp?(method: string, params?: object): Promise<any>;
}

export interface Image {
  width: number;
  height: number;
  // RGBA, or RGB when `channels` is 3.
  data: Uint8Array;
  channels: number;
}

export function decodePng(png: Buffer): Image {
  let offset = 8;
  let width = 0;
  let height = 0;
  let channels = 4;
  const chunks: Buffer[] = [];
  while (offset < png.length) {
    const length = png.readUInt32BE(offset);
    const type = png.toString("latin1", offset + 4, offset + 8);
    const body = png.subarray(offset + 8, offset + 8 + length);
    if (type === "IHDR") {
      width = body.readUInt32BE(0);
      height = body.readUInt32BE(4);
      if (body[8] !== 8 || (body[9] !== 2 && body[9] !== 6)) throw new Error("unexpected PNG format");
      channels = body[9] === 2 ? 3 : 4;
    }
    if (type === "IDAT") chunks.push(body);
    offset += 12 + length;
  }
  const raw = inflateSync(Buffer.concat(chunks));
  const stride = width * channels;
  const data = new Uint8Array(stride * height);
  for (let y = 0; y < height; y++) {
    const filter = raw[y * (stride + 1)]!;
    for (let x = 0; x < stride; x++) {
      const at = y * stride + x;
      const left = x >= channels ? data[at - channels]! : 0;
      const up = y > 0 ? data[at - stride]! : 0;
      const corner = x >= channels && y > 0 ? data[at - stride - channels]! : 0;
      const p = left + up - corner;
      const [pa, pb, pc] = [Math.abs(p - left), Math.abs(p - up), Math.abs(p - corner)];
      const paeth = pa <= pb && pa <= pc ? left : pb <= pc ? up : corner;
      const predicted = [0, left, up, (left + up) >> 1, paeth][filter]!;
      data[at] = (raw[y * (stride + 1) + 1 + x]! + predicted) & 0xff;
    }
  }
  return { width, height, data, channels };
}

const BINARIES: Record<BrowserName, string> = {
  chrome: process.env.GOAT_CHROME ?? "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
  firefox: process.env.GOAT_FIREFOX ?? "/Applications/Firefox.app/Contents/MacOS/firefox",
};

export const installed = (name: BrowserName) => existsSync(BINARIES[name]);

// Starts the browser and waits for the address it says it listens on.
function launch(binary: string, args: string[], listening: RegExp): Promise<{ child: ChildProcess; url: string }> {
  const child = spawn(binary, args, { stdio: ["ignore", "ignore", "pipe"] });
  return new Promise((resolve, reject) => {
    let said = "";
    child.stderr!.on("data", (chunk: Buffer) => {
      said += String(chunk);
      const url = listening.exec(said)?.[1];
      if (url) resolve({ child, url });
    });
    child.once("exit", () => reject(new Error(`the browser exited: ${said}`)));
  });
}

interface Reply {
  id?: number;
  method?: string;
  result?: any;
  error?: unknown;
  message?: string;
}

async function connect(url: string, onEvent: (event: Reply) => void = () => {}) {
  const socket = new WebSocket(url);
  await new Promise((resolve, reject) => {
    socket.onopen = resolve;
    socket.onerror = reject;
  });
  let next = 0;
  const waiting = new Map<number, { resolve: (value: any) => void; reject: (error: Error) => void }>();
  socket.onmessage = ({ data }) => {
    const reply = JSON.parse(String(data)) as Reply;
    const caller = reply.id === undefined ? undefined : waiting.get(reply.id);
    if (!caller) return onEvent(reply);
    waiting.delete(reply.id!);
    if (reply.error) caller.reject(new Error(`${JSON.stringify(reply.error)} ${reply.message ?? ""}`));
    else caller.resolve(reply.result);
  };
  const send = (method: string, params: object = {}, extra: object = {}): Promise<any> => {
    const id = ++next;
    socket.send(JSON.stringify({ id, method, params, ...extra }));
    return new Promise((resolve, reject) => waiting.set(id, { resolve, reject }));
  };
  return { send, close: () => socket.close() };
}

async function end(child: ChildProcess, profile: string) {
  const exited = new Promise((resolve) => child.once("exit", resolve));
  child.kill();
  await exited;
  rmSync(profile, { recursive: true, force: true, maxRetries: 5 });
}

const CDP_KEYS: Record<string, [code: string, keyCode: number]> = {
  Enter: ["Enter", 13],
  Tab: ["Tab", 9],
  Escape: ["Escape", 27],
  ArrowDown: ["ArrowDown", 40],
  F8: ["F8", 119],
  " ": ["Space", 32],
  "/": ["Slash", 191],
};

export async function chrome(forcedColors = false): Promise<Driver> {
  const profile = mkdtempSync(`${tmpdir()}/goat-chrome-`);
  const { child, url } = await launch(
    BINARIES.chrome,
    ["--headless=new", "--no-first-run", "--no-default-browser-check", "--remote-debugging-port=0", `--user-data-dir=${profile}`, "about:blank"],
    /DevTools listening on (ws:\S+)/,
  );
  let loaded = () => {};
  const socket = await connect(url, (event) => event.method === "Page.loadEventFired" && loaded());
  const { targetId } = await socket.send("Target.createTarget", { url: "about:blank" });
  const { sessionId } = await socket.send("Target.attachToTarget", { targetId, flatten: true });
  const send = (method: string, params: object = {}) => socket.send(method, params, { sessionId });
  await send("Page.enable");
  await send("Emulation.setFocusEmulationEnabled", { enabled: true });
  if (forcedColors) await send("Emulation.setEmulatedMedia", { features: [{ name: "forced-colors", value: "active" }] });

  return {
    name: "chrome",
    cdp: send,
    undo: async () => void (await send("Input.dispatchKeyEvent", { type: "rawKeyDown", commands: ["undo"] })),
    preload: async (source) => void (await send("Page.addScriptToEvaluateOnNewDocument", { source })),
    goto: async (to) => {
      const done = new Promise<void>((resolve) => (loaded = resolve));
      await send("Page.navigate", { url: to });
      await done;
    },
    evaluate: async (expression) => {
      const { result, exceptionDetails } = await send("Runtime.evaluate", { expression, awaitPromise: true, returnByValue: true });
      if (exceptionDetails) throw new Error(exceptionDetails.exception?.description ?? exceptionDetails.text);
      return result.value;
    },
    press: async (key, modifiers = []) => {
      const bits = { Alt: 1, Control: 2, Meta: 4, Shift: 8 };
      const mask = modifiers.reduce((all, m) => all | bits[m], 0);
      const [code, keyCode] = CDP_KEYS[key] ?? [`Key${key.toUpperCase()}`, key.toUpperCase().charCodeAt(0)];
      const typed = modifiers.every((m) => m === "Shift") ? (key === "Enter" ? "\r" : key.length === 1 ? key : "") : "";
      const event = { key, code, windowsVirtualKeyCode: keyCode, modifiers: mask };
      await send("Input.dispatchKeyEvent", { ...event, type: typed ? "keyDown" : "rawKeyDown", text: typed });
      await send("Input.dispatchKeyEvent", { ...event, type: "keyUp" });
    },
    click: async (x, y) => {
      for (const type of ["mousePressed", "mouseReleased"]) {
        await send("Input.dispatchMouseEvent", { type, x, y, button: "left", clickCount: 1 });
      }
    },
    viewport: async ({ width, height, scale }) =>
      void (await send("Emulation.setDeviceMetricsOverride", { width, height, deviceScaleFactor: scale, mobile: false })),
    screenshot: async () => decodePng(Buffer.from((await send("Page.captureScreenshot", { format: "png" })).data, "base64")),
    close: async () => {
      socket.close();
      await end(child, profile);
    },
  };
}

const BIDI_KEYS: Record<string, string> = {
  Enter: "\uE007",
  Tab: "\uE004",
  Escape: "\uE00C",
  ArrowDown: "\uE015",
  F8: "\uE038",
  Alt: "\uE00A",
  Control: "\uE009",
  Meta: "\uE03D",
  Shift: "\uE008",
};

export async function firefox(forcedColors = false): Promise<Driver> {
  const profile = mkdtempSync(`${tmpdir()}/goat-firefox-`);
  // Scrollbars that take room, as on Windows and Linux, so there is one to click.
  const prefs = ['user_pref("ui.useOverlayScrollbars", 0);'];
  if (forcedColors) prefs.push('user_pref("browser.display.document_color_use", 2);');
  writeFileSync(`${profile}/user.js`, prefs.join("\n"));
  const { child, url } = await launch(
    BINARIES.firefox,
    ["--headless", "--no-remote", "--profile", profile, "--remote-debugging-port", "0"],
    /WebDriver BiDi listening on (ws:\S+)/,
  );
  const socket = await connect(`${url}/session`);
  await socket.send("session.new", { capabilities: {} });
  // A tab of its own: the one Firefox starts with can be a privileged page.
  const { context } = (await socket.send("browsingContext.create", { type: "tab" })) as { context: string };
  const perform = (source: object) => socket.send("input.performActions", { context, actions: [source] });

  return {
    name: "firefox",
    undo: async () => void (await socket.send("script.evaluate", { expression: `document.execCommand("undo")`, target: { context }, awaitPromise: false })),
    preload: async (source) => void (await socket.send("script.addPreloadScript", { functionDeclaration: `() => { ${source} }` })),
    goto: async (to) => void (await socket.send("browsingContext.navigate", { context, url: to, wait: "complete" })),
    evaluate: async (expression) => {
      const reply = await socket.send("script.evaluate", {
        expression: `(async () => JSON.stringify(await (${expression})))()`,
        target: { context },
        awaitPromise: true,
      });
      if (reply.type === "exception") throw new Error(reply.exceptionDetails.text);
      return reply.result.value === undefined ? undefined : JSON.parse(reply.result.value);
    },
    press: async (key, modifiers = []) => {
      const keys = [...modifiers, key].map((k) => BIDI_KEYS[k] ?? k);
      await perform({
        type: "key",
        id: "keyboard",
        actions: [...keys.map((value) => ({ type: "keyDown", value })), ...keys.reverse().map((value) => ({ type: "keyUp", value }))],
      });
    },
    click: async (x, y) =>
      void (await perform({
        type: "pointer",
        id: "mouse",
        actions: [
          { type: "pointerMove", x: Math.round(x), y: Math.round(y) },
          { type: "pointerDown", button: 0 },
          { type: "pointerUp", button: 0 },
        ],
      })),
    viewport: async ({ width, height, scale }) =>
      void (await socket.send("browsingContext.setViewport", { context, viewport: { width, height }, devicePixelRatio: scale })),
    screenshot: async () =>
      decodePng(Buffer.from((await socket.send("browsingContext.captureScreenshot", { context })).data, "base64")),
    close: async () => {
      await socket.send("session.end", {}).catch(() => {});
      socket.close();
      await end(child, profile);
    },
  };
}

export const DRIVERS: Record<BrowserName, (forcedColors?: boolean) => Promise<Driver>> = { chrome, firefox };
