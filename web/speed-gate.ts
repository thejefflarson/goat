// The editor speed check (ADR 0047), from the repo root:
//
//   node web/speed-gate.ts [--limit <ms>]
//
// A change whose 95th percentile is within the limit passes. One that is over it is measured
// against the previous commit on this machine, and fails only if it is clearly slower.

import { execFileSync } from "node:child_process";
import { cpSync, mkdirSync, readFileSync, rmSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { type Run, best, judge, median, underLimit } from "./speed-compare.ts";

const ATTEMPTS = 3;
const ROUNDS = 15;
const MARGIN = 0.25;
const RUN_TIMEOUT_MS = 10 * 60_000;

const { values } = parseArgs({ options: { limit: { type: "string", default: "16" } } });
const limit = Number(values.limit);
if (!(limit > 0)) throw new Error("--limit takes a number of milliseconds");

const root = fileURLToPath(new URL("..", import.meta.url));
const scratch = `${root}target/editor-speed`;
const baseRoot = `${scratch}/base`;

const command = (name: string, args: string[], cwd = root) =>
  void execFileSync(name, args, { cwd, stdio: "inherit" });

function bench(tree: string): Run {
  const out = `${scratch}/run.json`;
  rmSync(out, { force: true });
  execFileSync(process.execPath, [`${tree}/web/document.bench.ts`, "--json", out], {
    stdio: "inherit",
    timeout: RUN_TIMEOUT_MS,
  });
  return JSON.parse(readFileSync(out, "utf8"));
}

// The base commit's editor and compiler, measured by this tree's bench on this tree's text. In a
// pull request's merge commit, HEAD^ is the tip of the target branch.
function buildBase() {
  mkdirSync(baseRoot, { recursive: true });
  command("git", ["archive", "--output", `${scratch}/base.tar`, "HEAD^"]);
  command("tar", ["-xf", `${scratch}/base.tar`, "-C", baseRoot]);
  command("npm", ["ci", "--prefix", "web"], baseRoot);
  command(
    "cargo",
    ["build", "-p", "goat_web", "--target", "wasm32-unknown-unknown", "--release", "--target-dir", "target"],
    baseRoot,
  );
  cpSync(`${root}web/document.bench.ts`, `${baseRoot}/web/document.bench.ts`);
  rmSync(`${baseRoot}/examples`, { recursive: true, force: true });
  cpSync(`${root}examples`, `${baseRoot}/examples`, { recursive: true });
}

function fail(message: string): never {
  console.log(`::error::editor speed check: ${message}`);
  process.exit(1);
}

function attempt<T>(what: string, run: () => T): T {
  try {
    return run();
  } catch (error) {
    fail(`${what}: ${error instanceof Error ? error.message : error}`);
  }
}

function summary(name: string, runs: Run[]) {
  for (const [size, { label }] of runs[0]!.entries()) {
    const p50 = median(runs.map((run) => run[size]!.p50));
    const p95 = median(runs.map((run) => run[size]!.p95));
    console.log(`${name}, ${label}: median of ${runs.length} runs p50=${p50.toFixed(2)}ms p95=${p95.toFixed(2)}ms, best p95=${best(runs, size).toFixed(2)}ms`);
  }
}

rmSync(scratch, { recursive: true, force: true });
mkdirSync(scratch, { recursive: true });

for (let i = 1; i <= ATTEMPTS; i++) {
  if (underLimit(attempt("the change could not be measured", () => bench(root)), limit)) process.exit(0);
  console.log(`attempt ${i} passed ${limit} ms`);
}

console.log("measuring the previous commit on this machine to compare");
attempt("the base commit could not be built, so there is nothing to compare with", buildBase);

const branch: Run[] = [];
const base: Run[] = [];
const sides = [
  { name: "base", tree: baseRoot, runs: base },
  { name: "change", tree: root, runs: branch },
];
for (let round = 0; round < ROUNDS; round++) {
  // Which side goes first alternates, so a runner that is speeding up or slowing down favors neither.
  for (const side of round % 2 ? [...sides].reverse() : sides) {
    console.log(`round ${round + 1} of ${ROUNDS}, ${side.name}`);
    side.runs.push(attempt(`the ${side.name} could not be measured`, () => bench(side.tree)));
  }
}

summary("base", base);
summary("change", branch);
const verdict = judge(branch, base, limit, MARGIN);
if (!verdict.pass) fail(verdict.reason);
console.log(verdict.reason);
