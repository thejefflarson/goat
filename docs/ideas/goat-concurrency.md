# Concurrency in goat: five primitives on platform threads

Status: the owner approved this brief on 2026-12-20. The decisions are recorded in
[ADR 0048](../adr/0048-concurrency-primitives-on-platform-threads.md).

## The idea

goat's data is immutable, so a value can cross to another thread without being copied and without
any risk of a data race. goat gets five small built-ins. Parallel map, actors and agents,
cross-thread channels and background work are then ordinary goat code written on top of them. A
goat thread is the platform's thread, one to one, as in Rust.

The owner's direction, in order:

1. "we have a functionally pure language … atomic ref counting maybe the way here."
2. "if swift uses atomic reference counting that should be good enough for us."
3. "I want threads or whatever and then we optimize."
4. "let's keep it to simple primitives that enable those things." Clojure ideas are welcome.
5. Expose the platform's threads, the Rust approach.
6. Atomic counting on every target: plain counts on single-task hosts are a "no go especially on
   boards".

## The primitives

| Call | Type (inferred, ordinary let-polymorphism) | Does |
|---|---|---|
| `channel()` | `() -> {send: (a) -> Unit, receive: () -> a, try_receive: () -> Lookup(a)}` | makes a new channel |
| `send` | the record's `send` field | puts a value on the channel |
| `receive` | the record's `receive` field | waits for the next value |
| `try_receive` | the record's `try_receive` field | `Found(v)` if a value has arrived, `Missing` otherwise |
| `spawn(f)` | `(() -> a) -> {receive: () -> a, try_receive: () -> Lookup(a)}` | runs `f` on a new thread; its result arrives on the returned handle |

- **No new syntax and no new type.** A handle is a record of functions the runtime creates. This
  follows goat's records-over-named-types direction (ADR 0031, ADR 0032) and gives capabilities
  for free: give someone only `{send}` and they can send but not receive.
- **Ordinary polymorphism.** The types are plain "for any `a`" schemes, the same kind goat infers
  for user functions. The only new mechanism is that the checker is handed these schemes, because
  the built-ins have no goat body. the checker's value restriction keeps `c = channel()` at one
  message type, as it does for any binding whose right-hand side is a call.
- **They are effects.** Two `channel()` calls return two different channels, and `receive` can
  return a different value each time it is called. MIR treats all five like `print`: it never
  merges, drops or reorders them.

## Built from the primitives, in goat

- **Parallel map** (`change_together`): split the list, `spawn` one task per part, then
  `receive` the results in list order.
- **Agent or actor:** a spawned loop that calls `update(state, inbox.receive())` for each message.
  A reply is a message that carries a channel.
- **Background work:** `spawn` the job in `init`, then poll `job.try_receive()` in `update`.
- **Atom, if wanted:** an agent that answers `Get(reply)` and `Set(v)` messages.

### From Clojure

- **Taken:** pmap, futures (`spawn`'s handle), agents (as a library), channels with blocking
  `send` and `receive`, persistent structures (goat's lists and `dict` already share structure),
  and the epochal time model.
- **Not taken:**
  - Atoms and promises, because what they show depends on thread timing.
  - STM, because coordinated transactions are too much to teach a child.
  - `select` and go-blocks, because they need coroutines and make order depend on the scheduler.

## Determinism

- **Always the same.** A program in which each channel has one sender, tasks block only on
  `receive`, and at most one task prints gives the same output on every run, host and thread
  count. This is Kahn's theorem, and parallel map, pipelines and futures all fit this shape.
- **Can vary.** Lines printed by different tasks may come out in a different order, so may
  messages from several senders, and a background result may arrive in a different frame.
- **Deterministic scheduler (opt-in).** It runs one task at a time, handing over in a fixed order
  at each primitive. It serves as the test oracle and replay mode.

## Traps and stuck tasks

- A trap inside a spawned task travels through its result handle, and `receive` raises it again
  in the receiver. A parallel map therefore reports the same trap a sequential one would.
- A trap in a task whose handle nobody holds stops the program, as traps do today.
- Sometimes a `receive` can never be answered: reference counting shows that nothing else holds
  the channel. In the root task this is an error: "waiting for a message nobody can send". In a
  spawned task, the task simply ends.
- Too many queued messages or threads is a resource trap with a clear message.

## Threads per host

| Host | Runs tasks on |
|---|---|
| native (`goat build`, Export App) | platform threads; each channel is a mutex-and-condvar queue |
| wasmtime (`goat run`) | wasm threads on shared memory |
| browser | Workers sharing memory. The page's root program must not block in `receive`, because the main thread cannot wait. |
| Pulley (Apple dev engine) | runs each task to completion at `spawn`, until Pulley gains threads |
| boards and the MIR interpreter | run each task to completion at `spawn`; a `receive` that would wait inside a task traps |

The RP2040's second core is a later, measured step.

## Reference counting: atomic on every target

| Target | Atomic count update by |
|---|---|
| aarch64, x86-64 native | atomic instructions (`monotonic` increment; `release` decrement, then an `acquire` fence before freeing) |
| wasmtime, browser | wasm atomic instructions |
| RP2040 | critical section: mask interrupts and take hardware spinlock 31 (`critical-section` on `rp2040-hal`) |
| ESP32-C3 | critical section: mask interrupts (single core) |
| ESP32-C6 | RISC-V atomic instructions |
| Pulley | a call to a mutex-taking runtime routine, until wasmtime #11747 adds atomics |

- On boards, WAMR must be built with its atomic instructions enabled, and its lock must be backed
  by the critical section. A spike opens the board milestone to confirm how WAMR does this.
- In-place reuse stays sound. A reference count of 1, read with an acquire load, means this thread
  holds the only reference. This is the same argument as Rust's `Arc::get_mut`. Every uniqueness
  check goes through one `is_unique` helper per backend.
- Locked and called updates are slower, which fits "threads first, optimize later". The baseline
  milestone measures the cost.

## Proof gate

- `checker/src/infer` gains the five built-ins as polymorphic schemes. This is gated.
- `proofs/` gains host constants with polymorphic schemes, and host calls that return functions
  made by the runtime. Interleaving is not modelled. Each task is a separately sound evaluation,
  and the runtime is trusted to deliver on a channel only values sent on it, which `send`'s typing
  makes well-typed.
- `cert/` gains a clause for instantiating built-in schemes. This is gated by Verus.
- The grammar is unchanged. The goat helpers go in the prelude.

## Milestones

Each milestone is one PR to `main`. Threads come first and optimization later.

1. **M1. Atomic RC** in `goat_llvm`, plus one `is_unique` helper.
2. **M2. Runtime state safe across threads:** a `goat_instance` per thread, a mutex-backed
   refill path for the allocator, and live counts summed across instances.
3. **M3. Types and proofs:** the five schemes in the checker, the calculus and certificate
   changes, MIR effect nodes, and run-at-spawn in the interpreter.
4. **M4. Native runtime:** threads, channels, the trap rules, watchdog parking, and the
   deterministic scheduler. The goat helpers and examples: a Mandelbrot, talking creatures, and a
   background job. Tests check that Kahn programs give the same output with 1, 2 and 8 threads and
   in deterministic mode, plus a ThreadSanitizer leg.
5. **M5. Dev hosts:** wasm threads on wasmtime, and Pulley's mutex-call counting with run-at-spawn.
6. **M6. Browser:** the shared-memory build and a worker per thread under the supervisor.
7. **M7. Boards:** the WAMR atomics spike, critical-section counting, and run-at-spawn.
8. **M8. Performance baseline:** the interpreter, wasmtime, Pulley, native and boards, measured on
   Apple silicon and amd64.
9. **M9. Optimizations:** retain/release elision, borrowing, and the RP2040's second core.

## Deferred

`select`, agent `deref`, atoms, STM, an array primitive and persistent vectors, M:N green threads,
JSPI, and SIMD.
