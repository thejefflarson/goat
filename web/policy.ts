// What every host does the same way when it runs a goat program's frame loop and
// reloads it: how long a step a frame reports, what is said when a program gets
// stuck, and what is said when a reload starts a sketch over. Each is decided
// once, in Rust (`goat::clamp_step`, `goat::STUCK_MESSAGE`,
// `goat::Reloaded::says`), and read here through the compiler module (ADR 0018).

import { type CompilerExports, invoke, takeRecord } from "./compile.ts";
import type { Reloaded } from "./loop.ts";

// What a host that runs each task on a thread of its own shares with every other, read from
// the compiler (`goat_web`'s `gw_task_policy`).
export interface TaskPolicy {
  maxTasks: number;
  tooManyTasks: string;
  waitingForAMessage: string;
  // The bytes of an instance's table of free-list heads.
  tableBytes: number;
  // What a task's call to a host function it cannot use says, up to the function's name.
  cannotUse: string;
  heapExhausted: string;
}

export interface Policy {
  readonly tasks: TaskPolicy;
  // The step a frame reports for `elapsedMs` since the last one.
  clampStep(elapsedMs: number): number;
  // What is said when a program outlived its frame budget and was stopped.
  readonly stuckMessage: string;
  // What the editor says when a live edit reloads (ADR 0035).
  reloadSays(reloaded: Reloaded): string;
}

export function createPolicy(compiler: WebAssembly.Module): Policy {
  const instance = new WebAssembly.Instance(compiler, {});
  const exports = instance.exports as unknown as CompilerExports;
  const { payload } = takeRecord(exports, exports.gw_stuck_message());
  const [maxTasks, tooManyTasks, waitingForAMessage, tableBytes, cannotUse, heapExhausted] = new TextDecoder()
    .decode(takeRecord(exports, exports.gw_task_policy()).payload)
    .split("\n") as [string, string, string, string, string, string];
  return {
    tasks: { maxTasks: Number(maxTasks), tooManyTasks, waitingForAMessage, tableBytes: Number(tableBytes), cannotUse, heapExhausted },
    clampStep: (elapsedMs) => exports.gw_clamp_step(elapsedMs),
    stuckMessage: new TextDecoder().decode(payload),
    reloadSays: ({ outcome, reason }) => {
      const lines = outcome === "refreshed" ? ["refreshed"] : ["reset", ...(reason ? [reason.kind, ...reason.args] : [])];
      return new TextDecoder().decode(invoke(instance, (exports, ptr, len) => exports.gw_reload_says(ptr, len), lines.join("\n")).payload);
    },
  };
}
