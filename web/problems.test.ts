import assert from "node:assert/strict";
import test from "node:test";
import type { LintDiagnostic } from "./lint.ts";
import { cleared, diagnosticAt, groupProblems, place, stepProblem, summary } from "./problems.ts";

const error = (from: number, to = from + 1): LintDiagnostic => ({ from, to, severity: "error", message: `e${from}` });
const note = (from: number, to = from + 1): LintDiagnostic => ({ from, to, severity: "info", message: `n${from}` });

test("notes nest under the error they follow, and problems come back in document order", () => {
  const problems = groupProblems([error(20), note(2), note(4), error(10), note(30)]);
  assert.deepEqual(
    problems.map(({ error, notes }) => [error.from, notes.map((n) => n.from)]),
    [
      [10, [30]],
      [20, [2, 4]],
    ],
  );
});

test("a place is a one-based line and column", () => {
  assert.equal(place("abc\ndef\nghi", 0), "Line 1, column 1");
  assert.equal(place("abc\ndef\nghi", 6), "Line 2, column 3");
  assert.equal(place("abc\ndef\nghi", 8), "Line 3, column 1");
});

test("the summary counts problems and says nothing for none", () => {
  const of = (count: number) => summary(groupProblems(Array.from({ length: count }, (_, i) => error(i))));
  assert.equal(of(0), "");
  assert.equal(of(1), "1 problem. F8 goes to it.");
  assert.equal(of(3), "3 problems. F8 goes to the next one.");
});

test("F8 moves to the next problem and wraps to the first", () => {
  const problems = groupProblems([error(5), error(15)]);
  assert.equal(stepProblem(problems, 0, true)?.problem.error.from, 5);
  assert.equal(stepProblem(problems, 5, true)?.problem.error.from, 15);
  assert.equal(stepProblem(problems, 5, true)?.wrapped, null);
  const wrapped = stepProblem(problems, 15, true);
  assert.equal(wrapped?.problem.error.from, 5);
  assert.equal(wrapped?.wrapped, "Back to the first problem");
});

test("Shift-F8 moves to the previous problem and wraps to the last", () => {
  const problems = groupProblems([error(5), error(15)]);
  assert.equal(stepProblem(problems, 20, false)?.problem.error.from, 15);
  assert.equal(stepProblem(problems, 15, false)?.problem.error.from, 5);
  const wrapped = stepProblem(problems, 5, false);
  assert.equal(wrapped?.problem.error.from, 15);
  assert.equal(wrapped?.wrapped, "Back to the last problem");
});

test("with no problems there is nowhere to go", () => {
  assert.equal(stepProblem([], 0, true), null);
  assert.equal(stepProblem([], 0, false), null);
});

test("the problem at the caret is the one whose underline holds it", () => {
  const problems = groupProblems([error(10, 14), note(2, 5)]);
  assert.equal(diagnosticAt(problems, 12)?.message, "e10");
  assert.equal(diagnosticAt(problems, 14)?.message, "e10");
  assert.equal(diagnosticAt(problems, 3)?.message, "n2");
  assert.equal(diagnosticAt(problems, 7), undefined);
});

test("fixing the last problem says so, and nothing else does", () => {
  assert.equal(cleared(1, 0), "No problems now");
  assert.equal(cleared(3, 0), "No problems now");
  assert.equal(cleared(0, 0), null);
  assert.equal(cleared(2, 1), null);
  assert.equal(cleared(0, 2), null);
});
