// What the editor says when a live edit reloads (ADR 0035): the copy table is part of
// the contract, so a kid is told which of their changes made the sketch start over.
// The sentences live in Rust (`goat::Reloaded::says`); this reads them.

import { createPolicy, type Policy } from "./policy.ts";
import type { Reloaded } from "./loop.ts";

// One instance per compiler module: instantiating it on every reload is wasted work.
const policies = new WeakMap<WebAssembly.Module, Policy>();

export function reloadSays(compiler: WebAssembly.Module, reloaded: Reloaded): string {
  let policy = policies.get(compiler);
  if (!policy) {
    policy = createPolicy(compiler);
    policies.set(compiler, policy);
  }
  return policy.reloadSays(reloaded);
}
