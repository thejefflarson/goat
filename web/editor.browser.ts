// The editor in real headless browsers, on the assembled site with production's
// headers: what only layout, paint and the browser's own editing can show.
//
//   cargo build -p goat_web --target wasm32-unknown-unknown --release
//   npm run build && node editor.browser.ts [chrome] [firefox]
//
// CI's runners have no browser, so this runs by hand. A browser that is not installed
// is skipped. Zoom is emulated as browsers lay it out: the viewport in CSS pixels
// shrinks by the zoom and the pixel ratio grows by it.

import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { createServer } from "node:http";
import type { AddressInfo } from "node:net";
import { tmpdir } from "node:os";
import { type BrowserName, DRIVERS, type Driver, type Image, installed } from "./browser-driver.fixture.ts";
import { assemble } from "./bundle.ts";
import { createSiteServer } from "./serve.ts";

const site = mkdtempSync(`${tmpdir()}/goat-browser-`);
assemble(site);
const policy = /Content-Security-Policy "([^"]+)"/.exec(readFileSync(new URL("nginx.conf", import.meta.url), "utf8"))![1]!;
const files = createSiteServer(site).listeners("request")[0] as (req: unknown, res: unknown) => void;
const server = createServer((req, res) => {
  res.setHeader("content-security-policy", policy);
  files(req, res);
});
await new Promise<void>((done) => server.listen(0, "127.0.0.1", done));
const origin = `http://localhost:${(server.address() as AddressInfo).port}/`;

let failures = 0;
function report(name: string, ok: boolean, detail: unknown = "") {
  if (!ok) failures++;
  console.log(`${ok ? "pass" : "FAIL"}  ${name}${detail === "" ? "" : `  ${JSON.stringify(detail)}`}`);
}

const sleep = (ms: number) => new Promise((wake) => setTimeout(wake, ms));
const BASE = { width: 1000, height: 800 };

async function until(browser: Driver, expression: string, what: string) {
  const deadline = Date.now() + 120_000;
  while (!(await browser.evaluate(expression))) {
    if (Date.now() > deadline) throw new Error(`timed out waiting for ${what}`);
    await sleep(100);
  }
}

const EDITOR = `document.querySelector("#source textarea")`;
const value = (browser: Driver) => browser.evaluate<string>(`${EDITOR}.value`);
const caret = (browser: Driver) => browser.evaluate<number>(`${EDITOR}.selectionEnd`);

// Loads the page and waits until the document program answers: it cancels a history
// event only then.
async function open(browser: Driver, query = "", answering = true) {
  await browser.goto(origin + query);
  await until(browser, `Boolean(${EDITOR}) && !document.getElementById("run").disabled`, "the editor");
  if (!answering) return;
  await until(
    browser,
    `!${EDITOR}.dispatchEvent(new InputEvent("beforeinput", { inputType: "historyRedo", cancelable: true }))`,
    "the document program",
  );
  await until(browser, `!document.getElementById("format").disabled`, "the formatter");
}

// Puts `text` in the editor as a paste would report it, with the caret at `at`.
async function fill(browser: Driver, text: string, at = text.length) {
  await browser.evaluate(`(() => {
    const input = ${EDITOR};
    input.focus();
    input.value = ${JSON.stringify(text)};
    input.dispatchEvent(new InputEvent("input", { inputType: "insertFromPaste" }));
    input.setSelectionRange(${at}, ${at});
    return true;
  })()`);
  await sleep(300);
}

// Resolves once the page has painted what it was last given.
const PAINTED = `new Promise((done) => requestAnimationFrame(() => requestAnimationFrame(() => done(true))))`;

const chooseExample = (browser: Driver, name: string) =>
  browser.evaluate(`(() => {
    const menu = document.getElementById("example");
    menu.focus();
    menu.value = ${JSON.stringify(name)};
    menu.dispatchEvent(new Event("change"));
    return true;
  })()`);

// The answer comes from a worker, so this waits for it.
async function suggest(browser: Driver) {
  await browser.press(" ", ["Control"]);
  await until(browser, `document.querySelector(".goat-popup").matches(":popover-open")`, "the suggestions");
  await sleep(300);
}

const style = (browser: Driver, id: string, css: string) =>
  browser.evaluate(`(() => {
    let made = document.getElementById(${JSON.stringify(id)});
    if (!made) document.head.append((made = Object.assign(document.createElement("style"), { id: ${JSON.stringify(id)} })));
    made.textContent = ${JSON.stringify(css)};
    return ${PAINTED};
  })()`);

// The dark pixels of the editor's box, inside its border.
async function ink(browser: Driver, scale: number): Promise<{ image: Image; box: number[]; dark: Set<number> }> {
  const [left, top, width, height] = await browser.evaluate<number[]>(`(() => {
    const r = document.querySelector(".goat-clip").getBoundingClientRect();
    return [r.left, r.top, r.width, r.height];
  })()`);
  const image = await browser.screenshot();
  const box = [left! + 3, top! + 3, width! - 6, height! - 6].map((v) => Math.round(v * scale));
  const dark = new Set<number>();
  for (let y = box[1]!; y < Math.min(box[1]! + box[3]!, image.height); y++) {
    for (let x = box[0]!; x < Math.min(box[0]! + box[2]!, image.width); x++) {
      const i = (y * image.width + x) * image.channels;
      if (image.data[i]! + image.data[i + 1]! + image.data[i + 2]! < 384) dark.add(y * image.width + x);
    }
  }
  return { image, box, dark };
}

const NO_BARS = `#source textarea { scrollbar-width: none !important; }`;
const ONLY_TEXTAREA = `${NO_BARS} .goat-clip { visibility: hidden !important; } #source textarea { color: #000 !important; caret-color: transparent !important; }`;
const ONLY_OVERLAY = `${NO_BARS}
  .goat-overlay, .goat-overlay * { color: #000 !important; text-decoration: none !important; }
  #source textarea { color: transparent !important; caret-color: transparent !important; }`;

// Where each text row's ink sits, weighted by darkness: its centre and how much there is.
function rows(image: Image, box: number[], height: number) {
  const [left, top, width, tall] = box as [number, number, number, number];
  const found: Array<{ x: number; y: number; mass: number }> = [];
  // Only whole rows: a few pixels of a cut-off one, far to one side, would move its centre.
  for (let row = top; row + height <= Math.min(top + tall, image.height); row += height) {
    let sx = 0;
    let sy = 0;
    let mass = 0;
    for (let y = row; y < row + height; y++) {
      for (let x = left; x < Math.min(left + width, image.width); x++) {
        const i = (y * image.width + x) * image.channels;
        const dark = 255 - (image.data[i]! + image.data[i + 1]! + image.data[i + 2]!) / 3;
        sx += dark * x;
        sy += dark * y;
        mass += dark;
      }
    }
    found.push({ x: sx / (mass || 1), y: sy / (mass || 1), mass });
  }
  return found;
}

// How far the overlay's ink is from the textarea's, row by row, in device pixels, and by
// what share the two rows' amounts of ink differ. Antialiasing differs between the two
// layers at fractional scales, so pixels are not compared one for one.
async function alignment(browser: Driver, scale: number) {
  await style(browser, "probe", ONLY_TEXTAREA);
  const typed = await ink(browser, scale);
  await style(browser, "probe", ONLY_OVERLAY);
  const painted = await ink(browser, scale);
  await style(browser, "probe", "");
  const height = Math.round((await browser.evaluate<number>(`parseFloat(getComputedStyle(${EDITOR}).lineHeight)`)) * scale);
  const [a, b] = [rows(typed.image, typed.box, height), rows(painted.image, painted.box, height)];
  let off = 0;
  let mass = 0;
  let compared = 0;
  a.forEach((row, at) => {
    const other = b[at]!;
    if (Math.max(row.mass, other.mass) < 1000) return;
    compared++;
    off = Math.max(off, Math.abs(row.x - other.x), Math.abs(row.y - other.y));
    mass = Math.max(mass, Math.abs(row.mass - other.mass) / Math.max(row.mass, other.mass));
  });
  return { rows: compared, off: +off.toFixed(2), mass: +mass.toFixed(3) };
}

// Whether the first line drawn, of the text and of the gutter, is where the textarea has it.
const PLACED = `(() => {
  const input = ${EDITOR};
  const number = document.querySelector(".goat-gutter-line");
  const down = (Number(number.dataset.line) - 1) * parseFloat(getComputedStyle(input).lineHeight) - input.scrollTop;
  const at = new DOMMatrix(getComputedStyle(document.querySelector(".goat-overlay")).transform);
  const gutter = new DOMMatrix(getComputedStyle(document.querySelector(".goat-gutter > *")).transform);
  return Math.abs(at.e + input.scrollLeft) < 0.5 && Math.abs(at.f - down) < 0.5 && Math.abs(gutter.f - down) < 0.5;
})()`;

const LINES = Array.from({ length: 600 }, (_, i) => `value_${i + 1} = ${i}  # líne ${i + 1} 日本 {[()]}\t|`).join("\n");
const LONG = `short = 1\nlong = "${"abcdefghij0123456789 ".repeat(40)}END"\nafter = 2`;

async function aligned(browser: Driver) {
  await open(browser);
  const cases = [
    { name: "line 500", text: LINES, scroll: `input.scrollTop = 495 * parseFloat(getComputedStyle(input).lineHeight)` },
    { name: "a long line, scrolled to its end", text: LONG, scroll: `input.scrollLeft = 1e7` },
    { name: "the very end of both axes", text: `${LINES}\n${LONG}`, scroll: `input.scrollTop = 1e7; input.scrollLeft = 1e7` },
  ];
  for (const { name, text, scroll } of cases) {
    await fill(browser, text, 0);
    for (const ratio of [1, 2]) {
      for (const zoom of [50, 100, 125, 150, 200]) {
        const scale = (ratio * zoom) / 100;
        await browser.viewport({ width: Math.round((BASE.width * 100) / zoom), height: Math.round((BASE.height * 100) / zoom), scale });
        await browser.evaluate(`(() => {
          const input = ${EDITOR};
          input.scrollIntoView();
          input.scrollTop = input.scrollLeft = 0;
          ${scroll};
          return ${PAINTED};
        })()`);
        const synced = await browser.evaluate<boolean>(PLACED);
        const found = await alignment(browser, scale);
        // Within one device pixel, or half a CSS pixel where the screen is finer than that.
        const ok = synced && found.rows > 0 && found.off <= Math.max(1, scale / 2) && found.mass < 0.05;
        report(`${name}: ${zoom}% zoom, ${ratio}x`, ok, { synced, rows: found.rows, offByDevicePixels: found.off, inkDiffers: found.mass });
      }
    }
  }
}

async function popup(browser: Driver) {
  await browser.viewport({ width: 700, height: 500, scale: 1 });
  await open(browser);
  const wide = "x".repeat(70);
  const names = Array.from({ length: 20 }, (_, i) => `option_${i} = ${i}`).join("\n");
  const sites = [
    { name: "near the bottom edge", text: `${names}\n${"\n".repeat(20)}opt`, above: true },
    { name: "near the right edge", text: `${names}\ns = "${wide}"; t = opt`, above: false },
    { name: "after tabs and wide characters", text: `${names}\ns = "日本語日本語😀";\tt = opt`, above: false },
  ];
  for (const site of sites) {
    await fill(browser, site.text);
    await browser.evaluate(`(() => { const i = ${EDITOR}; i.scrollIntoView(false); i.scrollTop = 1e7; i.scrollLeft = 1e7; return true; })()`);
    await suggest(browser);
    const at = await browser.evaluate<{ open: boolean; box: number[]; glyph: number[] }>(`(() => {
      const box = document.querySelector(".goat-popup").getBoundingClientRect();
      const walker = document.createTreeWalker(document.querySelector(".goat-overlay"), NodeFilter.SHOW_TEXT);
      let left = ${site.text.length - 3}, node;
      while ((node = walker.nextNode()) && left >= node.length) left -= node.length;
      const range = document.createRange();
      range.setStart(node, left);
      range.setEnd(node, left + 1);
      const glyph = range.getBoundingClientRect();
      return { open: document.querySelector(".goat-popup").matches(":popover-open"),
        box: [box.left, box.top, box.right, box.bottom], glyph: [glyph.left, glyph.top, glyph.bottom] };
    })()`);
    const [left, top, right, bottom] = at.box as [number, number, number, number];
    const [glyphLeft, glyphTop, glyphBottom] = at.glyph as [number, number, number];
    const inside = left >= 0 && top >= 0 && right <= 700.5 && bottom <= 500.5;
    const beside = bottom <= glyphTop + 3 || top >= glyphBottom - 3;
    // Against the viewport's right edge, which a page scrollbar brings in.
    const under = Math.abs(left - glyphLeft) < 3 || right >= (await browser.evaluate<number>(`document.documentElement.clientWidth`)) - 1;
    report(`popup ${site.name}`, at.open && inside && beside && under && (!site.above || bottom <= glyphTop + 3), at);
    await browser.press("Escape");
  }

  await fill(browser, `${names}\nt = opt`);
  await style(browser, "bars", `.goat-options { scrollbar-width: auto; } .goat-options::-webkit-scrollbar { width: 14px; }`);
  await suggest(browser);
  const bar = await browser.evaluate<number>(`(() => { const l = document.querySelector(".goat-options"); return l.offsetWidth - l.clientWidth; })()`);
  report("the popup's list has a scrollbar to click", bar > 0, { width: bar });
  const focused = () => browser.evaluate<boolean>(`document.activeElement === ${EDITOR}`);
  const [barX, barY] = await browser.evaluate<number[]>(`(() => { const r = document.querySelector(".goat-options").getBoundingClientRect(); return [r.right - 4, r.top + r.height / 2]; })()`);
  await browser.click(barX!, barY!);
  // The click scrolls the list smoothly, which would run on over the next scroll.
  await sleep(500);
  report("a click on the popup's scrollbar keeps the focus in the editor", await focused());
  // Scrolled first and measured a few frames later: a browser hit-tests what it last painted.
  await browser.evaluate(`(document.querySelectorAll(".goat-option")[1].scrollIntoView({ block: "nearest" }), true)`);
  await sleep(300);
  const [rowX, rowY, label] = await browser.evaluate<[number, number, string]>(`(() => {
    const row = document.querySelectorAll(".goat-option")[1];
    const r = row.getBoundingClientRect();
    return [r.left + 20, r.top + r.height / 2, row.querySelector(".goat-option-label").textContent];
  })()`);
  await browser.click(rowX, rowY);
  await sleep(200);
  const [kept, tail] = [await focused(), (await value(browser)).slice(-16)];
  report("a click on a popup row accepts it and keeps the focus", kept && tail.endsWith(`t = ${label}`), { kept, label, tail });
}

async function editing(browser: Driver, mod: "Meta" | "Control") {
  await open(browser, "?editor=native");
  report("an old ?editor=native link opens the editor", await browser.evaluate(`document.querySelectorAll("#source textarea").length === 1`));
  report("the caret starts at the top", (await caret(browser)) === 0);

  const messy = "f = program(x) do\nx+1\ndone\ny   = [1,2]\nz = y";
  await fill(browser, messy, messy.indexOf("[1") + 1);
  await browser.press("F", ["Alt", "Shift"]);
  await until(browser, `${EDITOR}.value !== ${JSON.stringify(messy)}`, "the format");
  await sleep(500);
  const formatted = await value(browser);
  report("the caret stays with its code through a format", formatted.slice(await caret(browser)).startsWith("1, 2]"), formatted.slice(await caret(browser)));
  report("formatting opens no popup", await browser.evaluate(`!document.querySelector(".goat-popup").matches(":popover-open")`));
  await browser.press("z", [mod]);
  await sleep(500);
  report("one undo takes back a whole format", (await value(browser)) === messy, await value(browser));
  await browser.press("z", [mod, "Shift"]);
  await sleep(500);
  report("redo puts it back", (await value(browser)) === formatted);

  await fill(browser, "a = ", 4);
  await browser.press("1");
  await browser.press("Enter");
  await sleep(500);
  report("Enter is the document program's", (await value(browser)) === "a = 1\n");
  if (browser.name === "chrome") {
    await browser.undo();
    await sleep(500);
    report("the browser's own undo command takes back a command", (await value(browser)) === "a = 1", await value(browser));
  } else {
    console.log("skip  the browser's own undo command: Firefox's protocol cannot give it");
  }

  await open(browser);
  const mine = "forward(12345)";
  await fill(browser, mine);
  await chooseExample(browser, "spiral");
  await sleep(500);
  report("choosing an example shows it from the top", (await value(browser)).startsWith('color("purple")') && (await caret(browser)) === 0);
  report("choosing an example leaves the focus on the menu", await browser.evaluate(`document.activeElement.id === "example"`));
  await browser.evaluate(`(${EDITOR}.focus(), true)`);
  await browser.press("z", [mod]);
  await sleep(500);
  report("undo brings back the code an example replaced", (await value(browser)) === mine, await value(browser));

  await browser.press("Tab");
  report("Tab leaves the editor", await browser.evaluate(`document.activeElement !== ${EDITOR}`));

  await browser.evaluate(`(document.getElementById("theme").click(), true)`);
  await sleep(300);
  report("the theme opens in the editor", (await value(browser)) !== mine && (await value(browser)).includes("keyword"));
  await fill(browser, (await value(browser)).replace('light: "#4a2fb8"', 'light: "#800000"'));
  await until(browser, `getComputedStyle(document.documentElement).getPropertyValue("--tok-keyword") === "#800000"`, "the theme")
    .then(() => report("saving a theme as you type recolours the page", true))
    .catch((e) => report("saving a theme as you type recolours the page", false, String(e)));
  await browser.evaluate(`(document.getElementById("reset-theme").click(), document.getElementById("theme").click(), true)`);
  report("leaving the theme brings the program back", (await value(browser)) === mine);

  await fill(browser, "forward(\"no\")");
  await until(browser, `document.querySelector(".goat-overlay .problem-error") !== null && document.getElementById("problem-list").children.length === 1`, "the problem");
  report("a mistake is underlined, listed and marked in the gutter", await browser.evaluate(`document.querySelectorAll(".goat-gutter-line.problem-line").length === 1`));
  await browser.press("F8");
  report("F8 goes to the problem and the bar says it", await browser.evaluate(`document.getElementById("problem-bar").textContent.startsWith("Line 1")`));

  const examples = await browser.evaluate<string[]>(`[...document.getElementById("example").options].map((o) => o.value)`);
  await browser.evaluate(`(() => { const s = document.getElementById("example"); s.value = ${JSON.stringify(examples[2])}; s.dispatchEvent(new Event("change")); document.getElementById("run").click(); return true; })()`);
  await until(browser, `!document.getElementById("stop").disabled`, "the run");
  await fill(browser, (await value(browser)).replace('"tomato"', '"teal"'));
  await until(browser, `document.getElementById("status").textContent !== ""`, "the reload");
  report("an edit reloads the running program", true, await browser.evaluate(`document.getElementById("status").textContent`));

  await fill(browser, "kumquat = 1\n", 0);
  const hits = await browser.evaluate<number>(`(() => {
    ${EDITOR}.setSelectionRange(0, 0);
    ${EDITOR}.blur();
    getSelection().removeAllRanges();
    let count = 0;
    while (count < 10 && window.find("kumquat")) count++;
    return count;
  })()`);
  // Firefox's window.find does not look inside a textarea, so there it can only count the copy.
  report("find in page does not also meet the painted copy of the text", hits <= 1, { matches: hits });
}

// Only the lines near what shows are drawn, so every scroll, jump and resize of a long
// program has to bring its lines with it.
async function long(browser: Driver) {
  await open(browser);
  const count = 10_000;
  const text = Array.from({ length: count }, (_, i) => (i === 7000 ? 'forward("no")' : `v_${i} = ${i}  # line ${i} 日本`)).join("\n");
  await fill(browser, text, 0);
  await until(browser, `document.getElementById("problem-list").children.length > 0`, "the problem");

  // Whether every line that shows is drawn, in both, at the textarea's place for it.
  const covered = `(() => {
    const input = ${EDITOR};
    const height = parseFloat(getComputedStyle(input).lineHeight);
    const top = Math.floor(Math.max(input.scrollTop - 8, 0) / height);
    const bottom = Math.min(Math.ceil((input.scrollTop + input.clientHeight - 8) / height), input.value.split("\\n").length);
    const numbers = [...document.querySelectorAll(".goat-gutter-line")].map((n) => Number(n.dataset.line));
    const rows = document.querySelectorAll(".goat-line");
    const lines = input.value.split("\\n");
    let same = rows.length === numbers.length;
    numbers.forEach((number, at) => { same &&= rows[at].textContent.replace("\\n", "") === lines[number - 1]; });
    return { placed: ${PLACED}, same, rows: rows.length, covers: numbers[0] <= top + 1 && numbers.at(-1) >= bottom };
  })()`;
  type Cover = { placed: boolean; same: boolean; covers: boolean; rows: number };
  const check = async (name: string, move: string) => {
    // Read in the first frame the move could be seen in.
    const at = await browser.evaluate<Cover>(`(async () => {
      const input = ${EDITOR};
      await new Promise((done) => { input.addEventListener("scroll", done, { once: true }); ${move}; });
      return ${covered};
    })()`);
    report(`long program: ${name}`, at.placed && at.same && at.covers && at.rows < 200, at);
  };
  await check("scrolled to the middle", `input.scrollTop = 100_000`);
  await check("scrolled a few lines on", `input.scrollTop += 70`);
  await check("scrolled far in one step", `input.scrollTop = 190_000`);
  await check("scrolled to the end", `input.scrollTop = 1e7`);
  await check("scrolled back to the start", `input.scrollTop = 0`);

  const fast = await browser.evaluate<number>(`(async () => {
    const input = ${EDITOR};
    let bare = 0;
    for (let i = 0; i < 40; i++) {
      input.scrollTop += 900 + i * 40;
      await new Promise((done) => requestAnimationFrame(() => done()));
      if (!${covered}.covers) bare++;
    }
    return bare;
  })()`);
  report("long program: scrolling fast leaves no frame bare", fast === 0, { bareFrames: fast });

  await browser.evaluate(`(${EDITOR}.scrollTop = 0, ${EDITOR}.focus(), true)`);
  await browser.press("F8");
  await sleep(300);
  const problem = await browser.evaluate<Cover & { underlined: boolean; marked: boolean }>(`(() => {
    const line = /^Line (\\d+)/.exec(document.getElementById("problem-bar").textContent)?.[1];
    return { ...${covered},
      underlined: document.querySelector(".goat-overlay .problem-error") !== null,
      marked: Number(line) > 7000 && document.querySelector('.goat-gutter-line.problem-line[data-line="' + line + '"]') !== null };
  })()`);
  report("long program: a jump to a problem draws it", problem.placed && problem.same && problem.covers && problem.underlined && problem.marked, problem);

  await browser.evaluate(`(document.getElementById("source").style.height = "40rem", true)`);
  await sleep(300);
  const taller = await browser.evaluate<Cover>(covered);
  report("long program: a taller editor draws the lines it gains", taller.placed && taller.same && taller.covers, taller);
  await browser.viewport({ width: 500, height: 400, scale: 2 });
  await sleep(300);
  const narrow = await browser.evaluate<Cover>(covered);
  report("long program: a resized window stays covered", narrow.placed && narrow.same && narrow.covers, narrow);
  await browser.viewport({ ...BASE, scale: 1 });

  await fill(browser, `option_1 = 1\n${text}\nopt`);
  await browser.evaluate(`(${EDITOR}.scrollTop = 1e7, true)`);
  await suggest(browser);
  const popped = `(() => ({ open: document.querySelector(".goat-popup").matches(":popover-open"),
    left: document.querySelector(".goat-popup").getBoundingClientRect().left, rows: document.querySelectorAll(".goat-line").length }))()`;
  const near = await browser.evaluate<{ open: boolean; left: number; rows: number }>(popped);
  await browser.evaluate(`(${EDITOR}.scrollTop = 0, true)`);
  await sleep(300);
  const away = await browser.evaluate<{ open: boolean; left: number; rows: number }>(popped);
  report("long program: the popup keeps its place when its line scrolls away", near.open && away.open && Math.abs(near.left - away.left) < 1 && away.rows < 200, { near, away });

  await browser.press("Escape");
  await fill(browser, `option_1 = 1\noz = 2\n${text}\n`);
  // Looked at in the task that typed, before any answer can arrive: the list drawn for the
  // word before is still up, and a click on it takes nothing. A space ends the word.
  const followed = await browser.evaluate<Record<string, boolean>>(`(async () => {
    const input = ${EDITOR};
    const popup = document.querySelector(".goat-popup");
    const labels = () => [...popup.querySelectorAll(".goat-option-label")].map((n) => n.textContent);
    const type = (c) => document.execCommand("insertText", false, c);
    const shown = () => popup.matches(":popover-open");
    const until = (test) => new Promise((done) => { const look = () => test() ? done() : setTimeout(look, 10); look(); });
    type("o");
    await until(() => shown() && labels().includes("oz"));
    type("p");
    const kept = shown() && labels().includes("oz") && !input.hasAttribute("aria-activedescendant");
    const before = input.value;
    popup.querySelector("[data-index]").dispatchEvent(new MouseEvent("mousedown", { bubbles: true, cancelable: true }));
    const untaken = input.value === before;
    await until(() => shown() && !labels().includes("oz"));
    const answered = labels().includes("option_1");
    type(" ");
    return { kept, untaken, answered, closedByASpace: !shown() };
  })()`);
  report("long program: suggestions come from the worker and follow the typing", Object.values(followed).every(Boolean), followed);
  await browser.press("Escape");

  await browser.viewport({ ...BASE, scale: 1 });
  await fill(browser, `${text}\n`, 0);
  const hits = await browser.evaluate<number>(`(() => {
    ${EDITOR}.blur();
    getSelection().removeAllRanges();
    let count = 0;
    while (count < 10 && window.find("v_3 = 3")) count++;
    return count;
  })()`);
  report("long program: find in page does not meet the drawn lines", hits <= 1, { matches: hits });
}

// Where scrollbars take room, the overlay leaves them clear.
async function scrollbars(browser: Driver) {
  await open(browser);
  await style(browser, "bars", `#source textarea::-webkit-scrollbar { width: 14px; height: 14px; } #source textarea::-webkit-scrollbar-thumb { background: #888; }`);
  await fill(browser, `${LINES}\n${LONG}`, 0);
  const [wide, tall, right, bottom] = await browser.evaluate<number[]>(`(() => {
    const i = ${EDITOR};
    const clip = document.querySelector(".goat-clip").style;
    return [i.offsetWidth - i.clientWidth, i.offsetHeight - i.clientHeight, parseFloat(clip.right), parseFloat(clip.bottom)];
  })()`);
  report("the overlay stops short of the scrollbars", wide! > 0 && right === wide && bottom === tall, { scrollbar: [wide, tall], inset: [right, bottom] });
}

// Selected text keeps its colour and gains the selection's background.
async function selection(browser: Driver) {
  await open(browser);
  await fill(browser, "if true then 1 done", 0);
  const before = await browser.screenshot();
  await browser.evaluate(`(${EDITOR}.focus(), ${EDITOR}.setSelectionRange(0, 2), true)`);
  await sleep(300);
  const after = await browser.screenshot();
  const [left, top] = await browser.evaluate<number[]>(`(() => { const r = ${EDITOR}.getBoundingClientRect(); return [r.left + 9, r.top + 9]; })()`);
  const colours = (image: Image) => {
    const seen = new Map<string, number>();
    for (let y = Math.round(top!); y < top! + 18; y++) {
      for (let x = Math.round(left!); x < left! + 16; x++) {
        const i = (y * image.width + x) * image.channels;
        const hex = [0, 1, 2].map((c) => image.data[i + c]!.toString(16).padStart(2, "0")).join("");
        seen.set(hex, (seen.get(hex) ?? 0) + 1);
      }
    }
    return seen;
  };
  const [plain, selected] = [colours(before), colours(after)];
  report(
    "a selection paints behind the coloured text",
    (selected.get("c9c9ce") ?? 0) > 50 && plain.has("4a2fb8") && selected.has("4a2fb8"),
    { keyword: selected.get("4a2fb8") ?? 0, background: selected.get("c9c9ce") ?? 0 },
  );
}

async function forced(browser: Driver) {
  await open(browser);
  await fill(browser, 'x = 1\nforward("no")');
  await until(browser, `document.querySelector(".goat-overlay .problem-error") !== null`, "the problem");
  report("forced colours are on", await browser.evaluate(`matchMedia("(forced-colors: active)").matches`));
  const shown = await ink(browser, 1);
  report("forced colours: the text is visible", shown.dark.size > 100, { inkPixels: shown.dark.size });
  await style(browser, "probe", `.goat-overlay .problem-error { text-decoration: none !important; } `);
  const bare = await ink(browser, 1);
  await style(browser, "probe", "");
  report("forced colours: the underline is drawn", shown.dark.size - bare.dark.size > 20, { underlinePixels: shown.dark.size - bare.dark.size });
  await fill(browser, "forward(1)\nfor");
  await suggest(browser);
  report("forced colours: the selected suggestion is highlighted", await browser.evaluate(`(() => {
    const [on, off] = [true, false].map((s) => getComputedStyle(document.querySelector('.goat-option[aria-selected="' + s + '"]') ?? document.body).backgroundColor);
    return on !== off;
  })()`));
}

// Composition, the clipboard, touch metrics and what a screen reader is given, which only
// Chrome's protocol can drive.
async function assisted(browser: Driver, mod: "Meta" | "Control") {
  const cdp = browser.cdp;
  if (!cdp) return console.log("skip  composition, clipboard, touch and the accessibility tree: Chrome only");
  await open(browser);
  await fill(browser, 's = ""', 5);
  await cdp("Input.imeSetComposition", { text: "にほん", selectionStart: 3, selectionEnd: 3 });
  await sleep(200);
  report("while composing the textarea shows its own text", await browser.evaluate<boolean>(`document.querySelector(".goat-surface").classList.contains("composing")`));
  await cdp("Input.insertText", { text: "日本" });
  await sleep(500);
  report("a composition lands once and the overlay returns", (await value(browser)) === 's = "日本"' && (await browser.evaluate(`!document.querySelector(".goat-surface").classList.contains("composing")`)));
  await browser.press("z", [mod]);
  await sleep(500);
  report("one undo takes back a composition", (await value(browser)) === 's = ""', await value(browser));

  await fill(browser, "forward(1)", 0);
  await browser.evaluate(`(${EDITOR}.setSelectionRange(0, 10), true)`);
  await cdp("Input.dispatchKeyEvent", { type: "rawKeyDown", commands: ["copy"] });
  await browser.evaluate(`(${EDITOR}.setSelectionRange(10, 10), true)`);
  await cdp("Input.dispatchKeyEvent", { type: "rawKeyDown", commands: ["paste"] });
  await sleep(500);
  report("copy and paste", (await value(browser)) === "forward(1)forward(1)", await value(browser));
  await browser.press("z", [mod]);
  await sleep(500);
  report("one undo takes back a paste", (await value(browser)) === "forward(1)", await value(browser));

  await fill(browser, 'x = 1;\nforward("no");\nforward("no")', 0);
  await until(browser, `document.getElementById("problem-list").children.length > 0`, "the problem");
  const { nodes } = await cdp("Accessibility.getFullAXTree");
  const role = (node: any) => node.role?.value as string;
  const boxes = nodes.filter((n: any) => !n.ignored && role(n) === "textbox");
  const copies = nodes.filter((n: any) => !n.ignored && role(n) === "StaticText" && n.name?.value === "forward(");
  report("a screen reader is given one textbox, named, and no painted copy", boxes.length === 1 && boxes[0].name?.value === "goat code" && copies.length === 0, { textboxes: boxes.length, copies: copies.length });
  await browser.press("F8");
  await sleep(200);
  const bar = await browser.evaluate<string>(`document.getElementById("problem-bar").textContent`);
  const after = (await cdp("Accessibility.getFullAXTree")).nodes.filter((n: any) => !n.ignored && role(n) === "textbox");
  const described = (after[0]?.description?.value ?? "") as string;
  report("F8 goes to the problem, and the textbox is described by it", bar.startsWith("Line 2") && described === bar, { described });
  await browser.press("F8");
  await browser.press("F8");
  await sleep(300);
  report("F8 says when it wraps", await browser.evaluate<boolean>(`document.getElementById("problem-announce").textContent === "Back to the first problem"`));

  await browser.press("Tab", ["Shift"]);
  report("Shift-Tab leaves the editor", await browser.evaluate<boolean>(`document.activeElement !== ${EDITOR}`));
  const [x, y] = await browser.evaluate<number[]>(`(() => { const r = document.querySelector('.goat-gutter [data-line="3"]').getBoundingClientRect(); return [r.left + r.width / 2, r.top + r.height / 2]; })()`);
  await browser.click(x!, y!);
  report("a click on a line number puts the caret on that line", (await browser.evaluate<boolean>(`document.activeElement === ${EDITOR}`)) && (await caret(browser)) === (await value(browser)).lastIndexOf("forward"));

  await cdp("Emulation.setDeviceMetricsOverride", { width: 390, height: 800, deviceScaleFactor: 3, mobile: true });
  await cdp("Emulation.setTouchEmulationEnabled", { enabled: true });
  await open(browser);
  await fill(browser, LINES, 0);
  await browser.evaluate(`(${EDITOR}.scrollTop = 1e7, ${EDITOR}.scrollIntoView(), true)`);
  await sleep(300);
  const metrics = await browser.evaluate<string>(`(() => { const s = getComputedStyle(${EDITOR}); return s.fontSize + "/" + s.lineHeight; })()`);
  const found = await alignment(browser, 3);
  report("touch metrics at 3x stay aligned", metrics === "16px/22px" && found.off <= 1.5, { metrics, offByDevicePixels: found.off });
}

// The editor when the program's worker cannot start.
async function unaided(browser: Driver) {
  await browser.preload(`window.Worker = class { constructor() { throw new Error("no workers here"); } };`);
  await open(browser, "", false);
  await sleep(1000);
  await browser.evaluate(`(${EDITOR}.focus(), ${EDITOR}.setSelectionRange(0, 0), true)`);
  await browser.press("7");
  await browser.press("Enter");
  report("without a worker the editor still types", (await value(browser)).startsWith("7\n"));
  report("without a worker it says the shortcuts are off", await browser.evaluate(`document.getElementById("editor-status").textContent.includes("shortcuts are off")`));
  const typed = await value(browser);
  await chooseExample(browser, "spiral");
  await browser.evaluate(`(${EDITOR}.focus(), true)`);
  await browser.undo();
  await sleep(300);
  report("without a worker undo still brings back the code an example replaced", (await value(browser)) === typed);
}

const asked = process.argv.slice(2) as BrowserName[];
try {
  for (const name of asked.length > 0 ? asked : (["chrome", "firefox"] as const)) {
    if (!installed(name)) {
      console.log(`skip  ${name} is not installed`);
      continue;
    }
    console.log(`\n${name}`);
    for (const [group, forcedColors] of [[aligned, false], [long, false], [popup, false], [editing, false], [scrollbars, false], [selection, false], [forced, true], [unaided, false], [assisted, false]] as const) {
      const browser = await DRIVERS[name](forcedColors);
      try {
        await browser.viewport({ ...BASE, scale: 1 });
        const mod = process.platform === "darwin" ? "Meta" : "Control";
        await group(browser, mod);
      } catch (e) {
        report(`${group.name} did not finish`, false, String(e));
      } finally {
        await browser.close();
      }
    }
  }
} finally {
  server.close();
  server.closeAllConnections();
  rmSync(site, { recursive: true, force: true });
}
process.exitCode = failures > 0 ? 1 : 0;
