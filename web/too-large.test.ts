import assert from "node:assert/strict";
import test from "node:test";
import { TOO_LARGE, check, compile, compileLive, orTooLarge } from "./compile.ts";
import { lintDiagnostics } from "./lint.ts";
import { diagnosticAt, groupProblems, stepProblem, summary, whereIs } from "./problems.ts";
import { gutterLines, lineStarts, mapDiagnostics, overlaySegments } from "./surface.ts";
import { compiler } from "./test-compiler.ts";

const named = (name: string, message: string) => Object.assign(new Error(message), { name });
const fail = (error: Error) => () => {
  throw error;
};

function quietly<T>(run: (warned: unknown[][]) => T): T {
  const warned: unknown[][] = [];
  const { warn } = console;
  console.warn = (...args: unknown[]) => void warned.push(args);
  try {
    return run(warned);
  } finally {
    console.warn = warn;
  }
}

test("each engine's words for running out of stack are recognized and kept for a bug report", () => {
  const errors = [
    new RangeError("Maximum call stack size exceeded"),
    new RangeError("Maximum call stack size exceeded."),
    named("InternalError", "too much recursion"),
    new WebAssembly.RuntimeError("memory access out of bounds"),
    new WebAssembly.RuntimeError("index out of bounds"),
    new WebAssembly.RuntimeError("Out of bounds memory access (evaluating 'exports.gw_check(host, ptr, len)')"),
  ];
  for (const error of errors) {
    quietly((warned) => {
      assert.equal(orTooLarge(fail(error), "too large"), "too large", error.message);
      assert.equal(warned[0]?.[1], error);
    });
  }
});

test("any other engine error passes through as it is", () => {
  const errors = [
    new WebAssembly.RuntimeError("unreachable"),
    new WebAssembly.RuntimeError("table index is out of bounds"),
    new RangeError("Array buffer allocation failed"),
    new Error("memory access out of bounds"),
  ];
  for (const error of errors) assert.throws(() => orTooLarge(fail(error), null), (thrown) => thrown === error);
});

const section = (id: number, ...entries: number[][]) => {
  const body = [entries.length, ...entries.flat()];
  return [id, body.length, ...body];
};
const I32 = 0x7f;
const signature = (params: number, results: number) =>
  [0x60, params, ...Array<number>(params).fill(I32), results, ...Array<number>(results).fill(I32)];
const text = (name: string) => [name.length, ...new TextEncoder().encode(name)];
const FUNCTION = 0;
const MEMORY = 2;
const code = (...instructions: number[]) => [instructions.length + 2, 0, ...instructions, 0x0b];
const callsItself = (index: number, params: number) =>
  code(...Array.from({ length: params }, (_, i) => [0x20, i]).flat(), 0x10, index);

// Stands in for a compiler whose stack is too small for any program: `gw_check` and `gw_compile`
// call themselves until the engine stops them. The real one fits every program within its
// nesting limit, so no source is sure to be too large for it.
const bottomless = await WebAssembly.compile(new Uint8Array([
  0x00, 0x61, 0x73, 0x6d, 1, 0, 0, 0,
  ...section(1, signature(1, 1), signature(2, 0), signature(3, 1), signature(4, 1)),
  ...section(3, [0], [1], [2], [3]),
  ...section(5, [0, 1]),
  ...section(
    7,
    [...text("memory"), MEMORY, 0],
    [...text("gw_alloc"), FUNCTION, 0],
    [...text("gw_free"), FUNCTION, 1],
    [...text("gw_check"), FUNCTION, 2],
    [...text("gw_compile"), FUNCTION, 3],
  ),
  ...section(10, code(0x41, 0), code(), callsItself(2, 3), callsItself(3, 4)),
]));

const nested = (depth: number) => "if true then\n".repeat(depth) + "forward(1)\n" + "done\n".repeat(depth);
const DEEP = nested(250);

test("a program that runs the compiler out of stack compiles to the plain message", async () => {
  await quietly(async () => {
    for (const run of [compile, compileLive]) {
      assert.deepEqual(await run(bottomless, DEEP), { ok: false, diagnostics: TOO_LARGE });
    }
  });
});

test("live checking shows a too-large program with no place, then clears it", async () => {
  const lint = async (module: WebAssembly.Module, source: string) =>
    lintDiagnostics(await check(module, source), source.length);
  const found = await quietly(() => lint(bottomless, DEEP));
  assert.deepEqual(found, [{ from: 0, to: 0, severity: "error", message: TOO_LARGE, wholeProgram: true }]);

  const problems = groupProblems(found);
  assert.equal(summary(problems), "1 problem.");
  assert.equal(whereIs(DEEP, problems[0]!.error), "Whole program");
  assert.equal(diagnosticAt(problems, 500)?.message, TOO_LARGE);
  assert.equal(stepProblem(problems, 500, true), null);
  assert.ok(gutterLines(lineStarts(DEEP), { first: 0, end: lineStarts(DEEP).length }, found).every(({ problem }) => !problem));
  assert.ok(overlaySegments(DEEP, [], found).every(({ problem }) => !problem));
  assert.deepEqual(mapDiagnostics(found, { from: 0, to: 3, length: 0 }), found);

  assert.deepEqual(await lint(compiler, nested(3)), []);
});

test("a program nested almost to the limit still fits the compiler's stack", async () => {
  assert.deepEqual(await check(compiler, DEEP), []);
});
