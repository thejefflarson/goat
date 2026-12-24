# ADR 0004 — Function-value calling convention under mono

- Status: accepted (2026-11-01)
- Context: Phase 2 (mono → MIR), `docs/plan.md`, `docs/mir.md`

## Context

Higher-order parity needs function *values* — a function passed as an argument,
stored in a record field, or returned — even though capturing closures stay
rejected until Phase 4. Mono must decide, per use, whether a function name
becomes a direct call or a materialized closure value, and how a
function-typed parameter is called. The old Cranelift backend split this by
representing every function as a raw code pointer; the typed MIR world needs an
explicit rule.

## Decision

- A `Var` naming a top-level function **in callee position, applied at a known
  arity → `CallDirect`** (no closure, no indirection).
- The same function **in value position** (argument, record field, returned) →
  **`MakeClosure` of a zero-capture wrapper**, backed by a **static immortal
  closure** (`rc = u32::MAX`, `drop_fn`, `code` = funcref-table index, no
  captures) placed in the `data` segment.
- A **function-typed parameter or local** (e.g. `apply`'s `f`) is
  `Ptr(Closure(sig))` and is called via **`CallClosure`** (load `code`,
  `call_indirect` with the closure as `env`).
- The funcref `table` holds one element per indirectly-callable function.
- Because static closures are immortal, mono **re-materializes** them at each
  value use instead of emitting `Dup`/`Drop`. This satisfies the verifier's
  "each owned pointer consumed exactly once" rule while keeping the general
  reference-counting insertion pass a Phase 6 concern.

## Consequences

- Direct recursion and ordinary calls stay zero-overhead (`CallDirect`).
- Function values and higher-order calls work at parity without a general RC
  pass, because the only closures Phase 2 creates are immortal statics.
- This is internal lowering (reversible), but it is the shape Phase 4 (real
  capturing closures) builds on, so it is recorded. The closure object layout
  and `env`-relative offsets follow `docs/mir.md`; offsets are computed per
  target, never hard-coded.

## Amendment (2026-12-24): a leaf function borrows what it only reads

A call used to hand every pointer argument to the callee. A value the caller went on using then
cost a retain before the call and a release inside it, both atomic (ADR 0048).

- A function **borrows** a pointer parameter when it calls no function, only reads through the
  parameter (field, payload, tag or string reads, and foreign calls, which borrow already), has no
  `env`, is not called by a host or the runtime by name (the entry, `update`, `draw`, event
  constructors, reload functions, method sites, the task entry), is nowhere the target of a tail
  call, and **every call passes it a local that the caller goes on using afterwards**.
- A `CallDirect` passes that local and keeps its reference. No host, closure or `spawn`
  convention changes, and no backend does.
- **Why every caller must keep it.** A caller that had to release a lent value after the call
  would hold one more value across it. That grows the caller's stack frame (measured: a recursion
  on wasm reached a quarter less depth), keeps the value alive longer, and after a tail call cannot
  be done at all. Under this rule none of the three arises: the value is one the caller holds
  across the call anyway. The cost is that one call that gives a value away leaves the parameter
  owned for every caller.
- **Leaves only.** A leaf returns without running further goat code. Borrowing in any function
  that only reads the parameter removed almost no further counts on the benchmarks or the
  examples.
- **Closures still own their `env`.** A tail call through a closure value that dies there has no
  one to release it but the body. A closure with no captures is a static immortal cell, so
  retaining it writes nothing.
The verifier checks the rule (`docs/mir.md`, "Ownership convention").
