import assert from "node:assert/strict";
import test from "node:test";
import { type Run, judge } from "./speed-compare.ts";

const run = (small: number, large: number): Run => [
  { label: "5 KB file", p50: small / 2, p95: small },
  { label: "1 MiB file", p50: large / 2, p95: large },
];
const times = (small: number, large: number) => [run(small, large), run(small, large), run(small, large)];

test("a change under the limit passes, however much slower than the base", () => {
  const verdict = judge(times(2, 15), times(1, 5), 16, 0.25);
  assert.equal(verdict.pass, true);
});

test("a change over the limit but no slower than the base passes", () => {
  const verdict = judge(times(2, 22), times(2, 20), 16, 0.25);
  assert.equal(verdict.pass, true);
  assert.match(verdict.reason, /1 MiB file: 1\.10x/);
});

test("a change over the limit and clearly slower than the base fails", () => {
  const verdict = judge(times(2, 30), times(2, 20), 16, 0.25);
  assert.equal(verdict.pass, false);
  assert.match(verdict.reason, /clearly slower.*1 MiB file: 1\.50x/);
});

test("a change over the limit with no base fails", () => {
  for (const base of [undefined, []]) {
    const verdict = judge(times(2, 30), base, 16, 0.25);
    assert.equal(verdict.pass, false);
    assert.match(verdict.reason, /no base measurement/);
  }
});

test("a file size within the limit is not compared", () => {
  assert.equal(judge(times(10, 22), times(2, 20), 16, 0.25).pass, true);
});

test("each side is judged by its best run, so load on a few runs does not decide", () => {
  const base = [run(1, 40), run(1, 20), run(1, 45)];
  assert.equal(judge([run(1, 60), run(1, 70), run(1, 22)], base, 16, 0.25).pass, true);
  assert.equal(judge([run(1, 60), run(1, 70), run(1, 30)], base, 16, 0.25).pass, false);
});
