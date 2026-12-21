# ADR 0048 — Concurrency: five primitives on platform threads, atomic reference counts everywhere

- Status: accepted (2026-12-20)
- Builds on: [ADR 0015](0015-host-owned-event-loop-contract.md) (the event loop),
  [ADR 0021](0021-host-owned-preemption.md) (preemption),
  [ADR 0031](0031-dot-calls-pass-the-record-first.md) and
  [ADR 0032](0032-inferred-structural-recursive-record-types.md) (records rather than named types), [ADR 0037](0037-the-proofs-cover-the-whole-language.md) (the proof gate).
- Brief: [docs/ideas/goat-concurrency.md](../ideas/goat-concurrency.md).

## Context

goat programs have been single-threaded: one host-owned loop, and a heap whose reference counts are
not atomic. Because goat data is immutable, a value can be shared across threads without copying it
and without any risk of a race. The owner wants actor-style concurrency and cross-thread messaging,
built from small primitives, on the platform's own threads, shipped first and optimized later.

## Decision

1. **Five built-ins, and no new type.**
   - The built-ins are `spawn`, `channel`, `send`, `receive` and `try_receive`.
   - A handle is a record of functions that the runtime makes:
     - `channel()` gives `{send, receive, try_receive}`;
     - `spawn(f)` gives `{receive, try_receive}`, which carries `f`'s result.
   - Their types are ordinary let-polymorphic schemes, which the checker is given because these
     built-ins have no goat body.
   - The value restriction the checker already applies fixes each channel to one message type.
   - There is no new syntax.
2. **They are effects.** MIR treats them like `print`: it never merges, drops or reorders them.
3. **Everything else is goat code.** Parallel map, agents and actors, atoms (if wanted) and
   background work are written in goat on top of the primitives. Atoms, STM, promises and `select`
   are not primitives.
4. **A goat thread is a platform thread, one to one.**
   - Native code uses OS threads, wasmtime uses wasm threads, and the browser uses Workers on
     shared memory.
   - Pulley, the boards and the MIR interpreter run each task to completion at `spawn`, until they
     can run threads.
5. **Reference counts are atomic on every target.**
   - Atomic instructions are used where they exist.
   - A critical section is used where they do not: RP2040 hardware spinlock 31, and interrupt
     masking on the ESP32-C3.
   - On Pulley, a mutex-taking runtime call is used until it gains atomics.
   - Reuse in place checks uniqueness with an acquire load of `rc == 1`.
6. **Determinism, stated honestly.**
   - Kahn-shaped programs give the same output everywhere. In such a program each channel has one
     sender, tasks block only on `receive`, and at most one task prints.
   - In other programs, print order and message order can vary between runs.
   - A deterministic scheduler is available as an opt-in, for tests and replay.
7. **Traps travel through result handles.**
   - A trap in a task whose handle nobody holds stops the program.
   - A `receive` that nothing can ever answer is an error in the root task, and ends a spawned task.

## Consequences

- The checker, the calculus (polymorphic host constants, and host calls that return functions) and
  `cert/` all change. These changes are proof-gated and Verus-gated. Interleaving stays a runtime
  concern outside the calculus.
- Every program pays for atomic counting. It costs the most on Pulley and the boards. The baseline
  milestone measures the cost and the optimization milestone reduces it.
- A board milestone opens with a spike. Its job is to confirm that WAMR can run wasm atomics behind
  a critical section.
