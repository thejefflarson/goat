// What the editor says when a live edit reloads (ADR 0035): the copy table is part of
// the contract, so a kid is told which of their changes made the sketch start over.
// The sentences live in Rust (`goat::Reloaded::says`); this reads them.

import { createPolicy } from "./policy.ts";
import type { Reloaded } from "./loop.ts";

export function reloadSays(compiler: WebAssembly.Module, reloaded: Reloaded): string {
  return createPolicy(compiler).reloadSays(reloaded);
}
