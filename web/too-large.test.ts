import assert from "node:assert/strict";
import test from "node:test";
import { TOO_LARGE, check, compile, compileLive, orTooLarge } from "./compile.ts";
import { lintDiagnostics } from "./lint.ts";
import { diagnosticAt, groupProblems, stepProblem, summary, whereIs } from "./problems.ts";
import { gutterLines, mapDiagnostics, overlaySegments } from "./surface.ts";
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

const nested = (depth: number) => "if true then\n".repeat(depth) + "forward(1)\n" + "done\n".repeat(depth);
const TOO_DEEP = nested(250);

test("a program too deep for the compiler compiles to the plain message", async () => {
  await quietly(async () => {
    for (const run of [compile, compileLive]) {
      assert.deepEqual(await run(compiler, TOO_DEEP), { ok: false, diagnostics: TOO_LARGE });
    }
  });
});

test("live checking shows a too-large program with no place, then clears it", async () => {
  const lint = async (source: string) => lintDiagnostics(await check(compiler, source), source.length);
  const found = await quietly(() => lint(TOO_DEEP));
  assert.deepEqual(found, [{ from: 0, to: 0, severity: "error", message: TOO_LARGE, wholeProgram: true }]);

  const problems = groupProblems(found);
  assert.equal(summary(problems), "1 problem.");
  assert.equal(whereIs(TOO_DEEP, problems[0]!.error), "Whole program");
  assert.equal(diagnosticAt(problems, 500)?.message, TOO_LARGE);
  assert.equal(stepProblem(problems, 500, true), null);
  assert.ok(gutterLines(TOO_DEEP, found).every(({ problem }) => !problem));
  assert.ok(overlaySegments(TOO_DEEP, [], found).every(({ problem }) => !problem));
  assert.deepEqual(mapDiagnostics(found, { from: 0, to: 3, length: 0 }), found);

  assert.deepEqual(await lint(nested(3)), []);
});
