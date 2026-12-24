import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { compile } from "./compile.ts";
import { type Command, formatNumber, readString, run, STACK_OVERFLOW, stopMessage, strokes } from "./runtime.ts";

const compilerWasm = new URL(
  "../target/wasm32-unknown-unknown/release/goat_web.wasm",
  import.meta.url,
);

const compiler = await WebAssembly.compile(readFileSync(compilerWasm));

async function compileOk(source: string) {
  const result = await compile(compiler, source);
  if (!result.ok) assert.fail(result.diagnostics);
  return result.module;
}

test("turtle commands are recorded in order", async () => {
  const wasm = await compileOk(
    'color("red"); for i from 1 to 2 do forward(10); right(90) done; pen_up(); back(5); pen_down(); left(45)',
  );
  const { commands, output, liveAllocs } = await run(wasm);
  assert.deepEqual(commands, [
    { kind: "color", value: "red" },
    { kind: "forward", value: 10 },
    { kind: "right", value: 90 },
    { kind: "forward", value: 10 },
    { kind: "right", value: 90 },
    { kind: "pen_up" },
    { kind: "back", value: 5 },
    { kind: "pen_down" },
    { kind: "left", value: 45 },
  ]);
  assert.deepEqual(output, []);
  assert.equal(liveAllocs, 0);
});

test("the spiral example records its commands and leaks nothing", async () => {
  const source = readFileSync(new URL("../examples/spiral.goat", import.meta.url), "utf8");
  const { commands, liveAllocs } = await run(await compileOk(source));
  assert.equal(commands.length, 121);
  assert.deepEqual(commands[0], { kind: "color", value: "purple" });
  assert.deepEqual(commands[1], { kind: "forward", value: 3 });
  assert.deepEqual(commands[2], { kind: "right", value: 89 });
  assert.equal(liveAllocs, 0);
});

test("printed text matches the CLI's formatting", async () => {
  const wasm = await compileOk(
    'print(55); print(0.1 + 0.2); print(1 / 3); print(true); print("hi")',
  );
  const { output, liveAllocs } = await run(wasm);
  assert.deepEqual(output, ["55", "0.3", "0.333333333333333", "true", "hi"]);
  assert.equal(liveAllocs, 0);
});

test("composite values stream through the write_* imports as one line", async () => {
  const { output } = await run(await compileOk('print([1, 2.5]); print("a")'));
  assert.deepEqual(output, ["[1, 2.5]", "a"]);
});

test("an Int past 2^53 prints every digit, alone and inside a value", async () => {
  const wasm = await compileOk("print(9007199254740993); print({a: 9007199254740993, b: 0.5})");
  const { output } = await run(wasm);
  assert.deepEqual(output, ["9007199254740993", "{a: 9007199254740993, b: 0.5}"]);
});

// abi/number-golden.txt is the Rust formatter's pinned output, one
// `<f64 bits in hex> <text>` line each; goat_abi's own test holds it to the same lines.
test("formatNumber matches goat_abi's golden numbers", () => {
  const lines = readFileSync(new URL("../abi/number-golden.txt", import.meta.url), "utf8")
    .trim()
    .split("\n");
  assert.ok(lines.length > 0);
  for (const line of lines) {
    const [bits, text] = line.split(" ") as [string, string];
    const view = new DataView(new ArrayBuffer(8));
    view.setBigUint64(0, BigInt(`0x${bits}`));
    assert.equal(formatNumber(view.getFloat64(0)), text, bits);
  }
});

test("strings are read at the documented offsets and bounds-checked", () => {
  const memory = new WebAssembly.Memory({ initial: 1 });
  const bytes = new TextEncoder().encode("héllo");
  new DataView(memory.buffer).setUint32(16 + 8, bytes.length, true);
  new Uint8Array(memory.buffer).set(bytes, 16 + 12);
  assert.equal(readString(memory, 16), "héllo");
  assert.throws(() => readString(memory, 65536 - 4), /out of bounds/);
  new DataView(memory.buffer).setUint32(8, 0xffffff, true);
  assert.throws(() => readString(memory, 0), /out of bounds/);
});

test("strokes mirror the CLI replay", () => {
  const log: Command[] = [
    { kind: "forward", value: 10 },
    { kind: "right", value: 90 },
    { kind: "forward", value: 10 },
    { kind: "pen_up" },
    { kind: "forward", value: 5 },
    { kind: "pen_down" },
    { kind: "color", value: "red" },
    { kind: "back", value: 5 },
  ];
  const near = (a: number[], b: number[]) => a.every((v, i) => Math.abs(v - b[i]) < 1e-9);
  const result = strokes(log);
  assert.equal(result.length, 2);
  assert.equal(result[0].color, "black");
  assert.equal(result[0].points.length, 3);
  assert.ok(near(result[0].points[2], [10, -10]));
  assert.equal(result[1].color, "red");
  assert.ok(near(result[1].points[0], [15, -10]));
  assert.ok(near(result[1].points[1], [10, -10]));
});

test("an invalid color and a non-finite number trap", async () => {
  const bad = await compileOk('color("re d"); forward(1)');
  await assert.rejects(run(bad), /color wants a name/);
  const nan = await compileOk("forward(0 / 0)");
  await assert.rejects(run(nan), /real number/);
});

test("a trap in the program reaches the host with its message", async () => {
  const empty = await compileOk('expect(first([]), "no first item") + 1');
  await assert.rejects(run(empty), /no first item/);
});

test("a computed trap message reaches the host: empty, long and non-ASCII", async () => {
  const long = "né 日本 🐐".repeat(200);
  for (const message of ["", "bad goat", long]) {
    const wasm = await compileOk(`text = join_text("", "${message}")\ntrap(text)`);
    await assert.rejects(run(wasm), (e) => (e as Error).message === message);
  }
});

test("a comparison nested too deeply stops in goat's words, not the engine's", async () => {
  const wasm = await compileOk(
    "nest = program(n, acc) do if n < 1 then acc else nest(n - 1, [acc]) done done\n" +
      "a = nest(300000, [])\nb = nest(300000, [])\nprint(a == b)",
  );
  await assert.rejects(run(wasm), (e) => stopMessage(e) === STACK_OVERFLOW);
  assert.equal(STACK_OVERFLOW, "the program called itself too deeply");
});

test("stopMessage names running out of stack and leaves other stops as they are", () => {
  assert.equal(stopMessage(new RangeError("Maximum call stack size exceeded")), STACK_OVERFLOW);
  assert.equal(stopMessage(new Error("too much recursion")), STACK_OVERFLOW);
  assert.equal(stopMessage(new Error("this number got too big")), "this number got too big");
  assert.equal(stopMessage(new RangeError("WebAssembly.Memory.grow(): Maximum memory size exceeded")), "WebAssembly.Memory.grow(): Maximum memory size exceeded");
  assert.equal(stopMessage("boom"), "boom");
});
