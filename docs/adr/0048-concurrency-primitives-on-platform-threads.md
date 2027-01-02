# ADR 0048 — Concurrency: five primitives on platform threads, atomic reference counts everywhere

- Status: accepted (2026-12-20)
- Builds on: [ADR 0015](0015-host-owned-event-loop-contract.md) (the event loop),
  [ADR 0021](0021-host-owned-preemption.md) (preemption),
  [ADR 0031](0031-dot-calls-pass-the-record-first.md) and
  [ADR 0032](0032-inferred-structural-recursive-record-types.md) (records rather than named types), [ADR 0037](0037-the-proofs-cover-the-whole-language.md) (the proof gate).
- Brief: [docs/ideas/goat-concurrency.md](../ideas/goat-concurrency.md).

> Superseded in part by [ADR 0049](0049-goat-does-not-limit-a-users-program.md): there is
> no limit on the tasks running at once, no watchdog and no `--timeout`. A thread or
> worker the system refuses is the spawner's trap.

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

## Amendment (2026-12-20): planning review

The owner approved these decisions from the sprint panel:

1. **Calls use `.`.** A kid writes `job.receive()` and `talk.send(3)`. The dot rule (ADR 0031)
   passes the handle as the first argument. The runtime's functions take it and need nothing from
   it, because each already holds its channel. The checker prints these self-referential record
   types compactly; that is display only.
2. **Handles may live in an interactive program's model.** A program with running tasks starts
   over on a live reload, with a message saying why ("it had tasks running, and they can't carry
   over"). This narrows the ADR 0015 rule against functions in the model for handles alone.
3. **Channel capacity.** `channel()` is unbounded, limited only by memory. `bounded_channel(n)`
   holds at most `n`, and `send` on a full bounded channel waits. On hosts that run tasks at
   `spawn`, a send that would wait is the same error as a `receive` that would wait.
4. **Proof scope.** The proofs show that well-typed concurrent programs never get stuck, given a
   runtime that delivers on a channel only values sent on it. The checker and the value
   restriction guarantee the types. A store-typed channel model is not planned.
5. **Stuck programs.** When every live task, the root included, waits in `receive` or in a full
   `send`, the runtime reports "waiting for a message nobody can send" at the root's call.
   Reference counts alone miss this when a sender has trapped, because a native trap never
   releases its references.
6. **Boards count references under WAMR's lock, as a critical section.** WAMR runs every atomic
   read-modify-write under one lock, `os_mutex`, which is a no-op on the boards today and must
   become a critical section. Finer-grained locking can later stripe objects across the RP2040's
   32 hardware spinlocks. The per-chip table in decision 5 applies to native board builds.
7. **A page that is not cross-origin isolated**, such as a third-party embed, runs each task at
   `spawn`.
8. **ThreadSanitizer** guards the generated code and the runtime's `unsafe` boundary in CI, on
   stable Rust's `x86_64-unknown-linux-gnutsan` target.
9. **Positions count from 0** across goat. This is a separate owner decision of the same day.

**Proof note (2026-12-20, #1313).** The Rocq calculus types `channel`, `bounded_channel` and
`spawn` as host constants (`host_poly` in `proofs/Calculus/Values.v`) whose schemes quantify a
second variable for the handle: `forall a h. Unit -> {send: h -> a -> Unit, receive: h -> a, ...}`,
not a `mu` over the handle record. Two facts make this sound and the right form. The runtime's
functions ignore the handle they are passed (decision 1), so they are parametric in `h`. And
`typing_eq` has no fold rule, so a `mu`-typed handle could not be satisfied in both developments,
while the `forall a h` form is satisfied in both (`proofs/Examples/HostCalls.v`). The checker's
recursive handle type is the instance `h :=` that type. The certificate clause (#1314) MUST check
these same `forall a h` schemes.

**Amendment (2026-12-21, #1345): the native board build provides the `__atomic_*` functions.**
`goat_board`'s `atomic-libcalls` feature (on in the ESP32 firmware's `native` feature) defines the
4-byte `__atomic_load`, `store`, `exchange`, `compare_exchange` and `fetch_add`, `sub`, `and`,
`or`, `xor` and `nand` that LLVM calls on a target without atomic instructions, each inside a
`critical-section` critical section. On RV32IMC `llc` lowers every `atomicrmw`, `cmpxchg` and
atomic load or store to one of these calls and `fence` to an instruction; on RV32IMAC it emits
`amo*` and `lr`/`sc` and calls none. `firmware/esp32/tests/atomics.ll` exercises each operation, and
`PROGRAM_LL=firmware/esp32/tests/atomics.ll firmware/esp32/qemu.sh --release` runs it on the C3 under
QEMU. The RP2040 (thumbv6m) takes the same functions, and its firmware enables the feature in its
native build; `__sync_synchronize`, if `llc` calls it, comes from `compiler_builtins`. Only 4-byte
operations exist, because goat counts references in an `i32`.

**Amendment (2026-12-21, #1310): the LLVM backend counts references atomically on every profile.**
`goat_llvm` retains with `atomicrmw add monotonic` and releases with `atomicrmw sub release`
followed by `fence acquire` before the drop. Immortal objects (`rc == -1`) are tested first and
never written. Every uniqueness test (`reuse`, `hollow`, `unpack`, and `shared`) is one acquire
load of the count. The embedded profile, which the board builds use, is atomic too: the owner ruled
plain counts on boards out. On the ESP32-C3 (RV32IMC, no A extension) `llc` lowers each of these
to an `__atomic_*_4` call, which `goat_board`'s `atomic-libcalls` feature provides over a critical
section (#1345, the amendment above); on the ESP32-C6 (RV32IMAC) it emits `amo*` instructions and
calls none. The RP2040 (thumbv6m) takes the same libcalls in its native build (ADR 0042, 2026-12-21 amendment).

## Amendment (2026-12-21): the types and run-at-spawn (M3c)

The checker and MIR give `channel`, `bounded_channel` and `spawn` their types and meaning on the
hosts that run each task to the end when it is spawned (the interpreter, wasm and LLVM).

1. **The handle is a recursive record of methods.** `channel()` has the type `() -> h` where
   `h = {send: (h, a) -> Unit, receive: (h) -> a, try_receive: (h) -> Lookup(a)}`, and the
   checker instantiates the calculus's second variable to that type, as the proof note above
   says. `bounded_channel(n)` takes an `Int`, and `spawn(f)` has the handle without `send`. The
   checker shows a handle without its first parameter, `{receive: () -> Number, send: (Number) ->
   Unit, ...}`; that is display only. Two messages with different types on one channel report
   "`talk` is one channel, so all its messages have one type", and `spawn(work())` reports that
   `spawn` takes a program to run.
2. **A channel is a cell and three closures.** Mono makes a record of one field that holds the
   waiting messages, in the form the prelude's `queue_*` functions keep them, and a closure each
   for `send`, `receive` and `try_receive` that capture the cell. The cell is replaced with
   MIR's `SetField`, which counts as an effect. A task handle holds the task's result, which
   `spawn` has already computed, so its two closures hand it back and nothing is mutated.
3. **One message for a stuck program.** A `receive` that finds the queue empty, and a `send`
   that finds a bounded channel full, trap with "waiting for a message nobody can send", in the
   root and in a task alike. A host that runs a task on its own thread tells them apart: the
   root reports the error and a task ends. Here both stop the program, because a task that
   ends would leave its handle's `receive` with nothing to raise.
4. **Certificates.** A program that calls a handle's methods certifies: the exporter emits the
   `forall a h` host entry that `goat_cert` accepts, folds the host's answer into the handle,
   and unfolds the handle to read a method off it. A built-in used as a value (`make =
   channel`) and a function that takes a handle (its receiver's type is recursive) have no
   certificate yet; both wait for the equi-recursive conversion of ADR 0045, decision 5.
5. **The proof** is `proofs/Examples/Concurrency.v`: the two handle types, their instances of
   the host schemes, a typed program for `channel` and one for `spawn`, and `soundness_host` for
   each.

**Amendment (2026-12-21, #1323): WAMR runs atomics on boards with shared memory on.** WAMR runs an
atomic operation only when it is built with `WASM_ENABLE_SHARED_MEMORY`, so every WAMR build (boards
and host) now sets it, from one line in `firmware/wamr-defines.txt` that `firmware/build.sh`,
`firmware/wamr-build` and `wamr/build.rs` all read; `wamr/csrc/floor.c` rejects a build with it off,
and `firmware/check.sh` checks that. WAMR takes its lock (`g_shared_memory_lock`, an `os_mutex`) on
an atomic read-modify-write only when the module declares a *shared* memory; goat's wasm backend
declares an unshared one (`hosted_memory`, `shared: false`), so until it emits a shared memory
(#1320) the lock is never taken. The board platform's `os_mutex_*` stay no-ops, which is correct for
one core running the interpreter. Condition variables serve only `atomic.wait` and `atomic.notify`;
`os_cond_init` fails on a board, so a wait traps ("failed to init wait cond") instead of hanging.
Cost: about 10 KB of flash and 8 bytes of static RAM on RV32IMC and thumbv6m, plus 160 bytes of
WAMR heap at init (#1323). thumbv6m also needs `WASM_UINT16_IS_ATOMIC=0`, so WAMR counts a shared
memory's users under its lock rather than calling `__atomic_fetch_add_2`.

**Amendment (2026-12-21, #1312): one `goat_instance` per thread over a shared heap (M2b).** The
native host gives each thread its own instance (free lists, `live`, `allocs`, `stack_limit`) over one
heap. `goat.refill` is now a call to a new `goat_host` entry, `refill(ctx, inst, bytes)`, so the
host decides how a fresh block is carved: `goat_native` takes it under a mutex that guards the heap's
bump pointer (held for one comparison and one store, never across a call), and the board host bumps
the instance's own region as before. The instance gains `heap_share`, which only the host's `refill`
reads. `HOST_VERSION` is 2 and `INSTANCE_VERSION` is 5. A block freed by another thread's instance
joins that instance's free list, so one instance's `live` can wrap below zero; the leak check sums
`live` across the instances (`Instance::live_across`), which is exact. `goat_native::thread::spawn`
runs a program export that calls a closure on a new thread with a sibling instance, setting that
thread's stack limit; `spawn` in goat still runs at the call until #1316.

**Amendment (2026-12-21, #1316): native tasks are threads (M4a).** A run-once desktop program
built for the native backend (`Target::Llvm(Desktop)`, `Tasks::Threads` in `goat_mir`) runs each
`spawn` on an OS thread; every other target and any interactive program keeps run-at-spawn.

1. **Lowering.** Mono reaches the host through `goat.*` foreign calls, so the host table did not
   change. A channel is still a cell holding the prelude's queue, beside a host handle
   (`goat.channel`, whose `-drop` frees the host's state). A method takes the channel's lock
   (`channel-send` waits for room, `channel-receive` for a message, `channel-poll` never waits),
   changes the queue with `SetField`, and gives the lock back with `channel-done`, which says how
   many messages the queue gained. `SetField` is therefore always under the lock. A task is a
   cell holding `Missing` until the task's thread stores `Found(result)`, beside a handle
   (`goat.task`); `receive` waits on `task-wait` and reads the cell, `try_receive` asks
   `task-ready`. The job the thread runs is a `() -> Unit` closure, and the program exports
   `goat_task_main(host, ctx, inst, job)`, which `goat_native::tasks` calls on the new thread over a
   sibling instance. Neither cell is a record of constants, so the immortal-record invariant holds.
2. **Locks.** One mutex and one condition variable guard all channel and task state. Nothing
   blocks under it except the condition variable's wait (always in a loop), no generated code runs
   under it, and the heap's refill mutex is a leaf, so there is no lock order to violate. The
   queue lock is a `held` flag rather than a guard, so no guard lives across a call into the
   program.
3. **Stuck programs.** A waiter registers as blocked only after checking its condition; every
   change that could free a waiter bumps a version and zeroes the registrations. When the last
   live thread registers, nothing can wake any of them: the root traps with "waiting for a
   message nobody can send", and a task ends (its thread parks). A waiting `task-wait` counts the
   same as a waiting `receive`.
4. **Traps.** A task's trap releases its job's reference to the task's cell. If that was the last
   reference nobody holds the handle and the trap stops the program (the standalone binary exits
   at once; the driver reports it when the root next waits or finishes). Otherwise the trap waits
   in the task: `receive` and `try_receive` raise it again in the receiver, and if the last
   holder lets go of the handle without receiving, the program stops then. This makes the
   decision exact and not a race with the spawner dropping its handle.
5. **Limits.** At most 256 tasks run at once; a `spawn` past it traps with "too many tasks are
   running at once (the most is 256)". A task's thread has a 64 MiB stack. Finished tasks'
   instances are reused, so blocks other threads freed into them are not lost.
6. **Watchdog and reload.** `Tasks::park_all` parks every running task's thread with the same
   signal the session parks its worker with, and the session's watchdog calls it. A window host
   has no thread to give a task yet, so an interactive program still runs its tasks at spawn, and
   no native host reloads yet; the reload sentence for a program with tasks running ("Your sketch
   started over because it had tasks running, and they can't carry over.") is in
   `goat::events::ResetReason` (kind `tasks_running`) for the hosts that do.
7. **Printing.** Every thread's finished lines go to one shared sink in the order they finish. A
   task has no turtle or window: a host call from a task traps with a message that says so.

**Amendment (2026-12-21, #1324): board locks are critical sections, and a board's task cannot wait.**
`os_mutex_lock` and `os_mutex_unlock` in `firmware/platform/platform.c` enter and leave a critical
section through `goat_board`'s `lock.rs` (`critical_section::acquire` and `release`; the restore
token lives in the `korp_mutex`, so locks nest), where WAMR's lock was a no-op. The firmware
supplies the section: esp-hal's on the ESP32 chips, and on the RP2040 `rp2040-hal`'s
`critical-section-impl` (interrupts masked, hardware spinlock 31 held), which replaces
`cortex-m`'s `critical-section-single-core` so that exactly one implementation links. Striping
objects across the other spinlocks stays later work. On the embedded profile, which every board
build uses, the stuck-program trap says "tasks can't wait for messages on this device yet" instead
of "waiting for a message nobody can send": the wait is a limit of the device, not a program with
no sender. It is a runtime trap raised by mono (`Profile::waiting_message`), and the checker accepts
the program. The `firmware-qemu` CI job runs the ESP32-C3 under Espressif's QEMU on `blink`,
`examples/tasks_stress.goat` and `firmware/esp32/tests/atomics.wasm`, each to `goat: first run
Ok(0)`.

**Amendment (2026-12-21, #1317): the deterministic scheduler, `change_together` and `agent` (M4b).**

1. **Opt-in.** `GOAT_DETERMINISTIC=1` in the environment of a program built with `goat build`, or
   `Library::deterministic()` in `goat_native_driver`, runs the program's tasks one at a time. Any
   other value of the variable, including empty and `0`, leaves threads free-running. Hosts that
   run each task at `spawn` are deterministic already.
2. **How.** `goat_native::tasks` keeps a baton naming the one thread that may run. It moves to the
   next live thread in spawn order (the root first, wrapping round) only when the holder blocks in
   `receive` or `task-wait`, polls with `try_receive`, or ends. `spawn` does not hand it over, so a
   new task first runs when the baton reaches it. A thread that is not the holder, new tasks
   included, waits on the same condition variable as everything else. Stuck detection is
   unchanged: every live thread registering as blocked at one version still means no wakeup is
   coming, so the root reports "waiting for a message nobody can send" and a task ends. Traps are
   unchanged too: a held task's trap comes out of the `receive`, and with one thread running at a
   time the point in the output where it appears repeats run for run.
3. **What it is for.** It is the oracle that #1318's differential tests compare 1, 2 and 8 threads
   against, and a replay mode: a program that is not Kahn-shaped (tasks that print, several
   senders on one channel) prints the same lines every run. It is slow by design and makes no
   claim about which order a free-running program would have chosen.
4. **Helpers in the prelude.** `change_together(xs, f)` cuts `xs` into at most 8 contiguous parts
   (`change_together_parts`), spawns one task per part, and joins the parts' results in order, so
   a trap in `f` comes out of the receive just as `change_each`'s does and 256 tasks is never
   reached. `agent(inbox, state, update)` spawns a task that loops on `inbox.receive()`, setting
   its state to what `update(state, message)` finds (`Found(next)`) until it answers `Missing`;
   the handle's result is the final state. Both are ordinary goat definitions over the five
   primitives: no typing rule, grammar or evaluation changes.

**Amendment (2026-12-21, #1318): Kahn differential tests, a thread budget and a hang guard.**

1. **A thread budget.** The native runtime had no way to run a program on fewer threads than it
   has tasks, so "1, 2 and 8 threads" had nothing to vary. `GOAT_THREADS=n` in the environment of
   a program built with `goat build`, or `Library::threads(n)` in `goat_native_driver`, lets at
   most `n` threads compute at once. Unset, empty, `0` or anything that is not a whole number
   leaves the threads unlimited, which stays the default. The deterministic scheduler, which runs
   one thread at a time, takes precedence over a budget.
2. **How.** `goat_native::tasks` hands out `n` permits. A thread holds one while it runs goat code
   and gives it up when it blocks in `receive`, `send` or `task-wait`; it takes one back, waiting
   in a first-come queue, before it goes on. A new task takes one before it starts, and a task's
   end or trap, and the root's end, give theirs back. Because a waiting thread holds no permit, a
   program whose tasks wait on each other never needs more permits than it has, whatever `n` is.
   A thread that polls (`try_receive`, `task-ready`) gives its permit to the longest waiter and
   queues behind it, so a polling root cannot starve the task it polls. Stuck detection counts
   threads that wait for a permit as runnable, which they are.
3. **The differential tests.** `conformance/tests/threads.rs` runs Mandelbrot, creatures, the
   background job and three pipelines (stages that add one, a sieve of filters, and workers
   dealt numbers in lanes) on the interpreter, which runs each task to the end at `spawn`, and on
   the native backend under a budget of 1, 2 and 8 threads (20 runs each) and under the
   deterministic scheduler. Every run must print the same lines, make the same host calls in the
   same order and leave 0 live allocations. The other runtimes run each program once against the
   interpreter (`check` covers run-at-spawn). The examples run once: Mandelbrot's canvas boxes
   become records, and the background job's `update` polling becomes a loop in the root.
4. **The hang guard.** A task that polls with `try_receive` never counts as blocked, so two tasks
   that each poll for a message only the other sends, with the root waiting on one of them, is a
   deadlock stuck detection does not see. The fixture in `threads.rs` is that program. It is
   `#[ignore]`d, so the normal suite skips it. `.config/nextest.toml` kills it after 3 minutes
   with `retries = 0` under the default profile, and under a `hang-guard` profile after 10
   seconds; `.github/scripts/hang-guard-test.sh` runs it there in the `native` and `native-macos`
   jobs and requires nextest to report a timeout. Tests assert no wall-clock bounds; this timeout
   is the only guard against a hang.

**Amendment (2026-12-21, #1320): wasm threads on wasmtime (M5a).** `goat run` runs each `spawn` on an
OS thread under wasmtime's Cranelift engine; Pulley, WAMR, the boards and the browser keep running a
task to the end at `spawn`.

1. **Target.** `goat::Target::WasmThreads` lowers with `Tasks::Threads` and emits through
   `goat_wasm::emit_threaded` (`EmitOptions::threads`). An interactive program, whose window host has
   no thread to give a task, gets the plain module. `goat run` picks it unless `GOAT_RUNTIME=pulley`;
   `goat build --wasm` always writes the plain module, which every runtime loads.
   `goat_wasmtime::run_to_end_scheduled` and `run_to_end_deterministic` always build the threaded
   Cranelift engine, whatever `GOAT_RUNTIME` says, since Pulley cannot load a threaded module.
2. **Atomic counts.** A threaded module retains with `i32.atomic.rmw.add`, releases with
   `i32.atomic.rmw.sub` and tests uniqueness (`reuse`, `hollow`, `unpack`, `shared`) and immortality with
   `i32.atomic.load`. Wasm offers only sequentially consistent atomics, which are stronger than the LLVM
   backend's `monotonic` retain and `release` decrement plus `acquire` fence, so the same guarantees hold.
   A release takes "reached zero" from the value the decrement returned, never from a second load. A
   count already at zero is not trapped on the release path (the plain module traps there): catching it
   needs a scratch local, and `free`'s own check on the dead block remains.
3. **Shared memory.** The module imports `goat.memory` as a shared memory of at most 65536 pages (address
   space reserved, memory committed as it grows), rather than defining one. Its static data is a passive
   segment that the first instance copies in with `goat_load_data`; later instances skip it.
4. **One instance per thread.** Each instance keeps its free-list heads at the address in its own
   `goat_table` global (the first at the end of the static data, each task's from the shared heap) and its
   own `live` count. `goat.refill(bytes)` is a host import: wasmtime takes a block from the one bump
   pointer under a mutex held for a comparison, a `grow` and a store, and never across a call into wasm.
   A finished task's table and count are kept for the next task, so blocks other threads freed into it are
   not lost; the leak check sums the root's count and the idle tasks'. The heap limit, which wasmtime's
   store limiter does not apply to a shared memory, is checked there.
5. **Scheduler.** `goat_tasks` holds what a channel and a task mean (the state machine that `goat_native`
   had), so both hosts share waiting, stuck detection, the trap-holder rule, the 256-task limit and the
   deterministic baton (`GOAT_DETERMINISTIC=1`), and the thread budget (`GOAT_THREADS`, #1318) and
   `quiesce` (#1369), so `goat run` honours `GOAT_THREADS` too. Each host starts its own threads. Every task thread holds
   an `Arc` of the memory, module and scheduler, and a stopped, stuck or abandoned task unwinds out of its
   wait with a wasm trap and returns, so a root that traps leaves no thread that touches freed state. A
   task has no turtle or window; a host call from one traps ("a task can compute and print, but it can't
   use ..."). The epoch deadline of `--timeout` is armed on every task's store.
6. **Locks.** The scheduler's one mutex is held only around counters and never across a call into wasm;
   the condition variable's wait is the only blocking call under it, always in a loop. The heap mutex is
   a leaf, so there is no lock order to get wrong.
7. **Differential tests.** `conformance/tests/threads.rs` (#1318) runs its programs as threaded modules
   under wasmtime too, under the same budgets of 1, 2 and 8 threads and the deterministic scheduler.

**Amendment (2026-12-21, #1321): Pulley counts through a mutex (M5b).** Pulley has no wasm atomics
(wasmtime #11747) and runs each task to the end at `spawn`. Its profile keeps reference counts correct
if a host ever runs Pulley code from more than one thread.

1. **Target.** `goat::Target::Pulley` lowers with `Tasks::AtSpawn` and emits through
   `goat_wasm::emit_locked` (`EmitOptions::locked_counts`); `Target::PulleyLive` is `Target::Live` with
   locked counts (reloadable for an interactive program). `goat run` picks `Pulley` when
   `GOAT_RUNTIME=pulley`; the Apple engine compiles the editor and every user program with it. The
   plain module stays what `goat build --wasm` writes and what WAMR and the browser load.
2. **Imports.** Every retain, release, uniqueness test and immortality test is a call, not an
   instruction: `goat.rc-add` and `goat.rc-sub` are `(object, by) -> old count`, `goat.rc-load` is
   `(object) -> count`. They take the place of `i32.atomic.rmw.add`, `rmw.sub` and `load` one for one,
   so the release path takes "reached zero" from the returned value exactly as the threaded module
   does. The module is plain otherwise: it owns its memory, which is not shared, and has no atomic
   opcode (a `wasmparser` test checks).
3. **Lock.** `goat_wasmtime` serves them under one process-wide mutex held for one read, or one read
   and one write, of a count word. It calls nothing else while it holds the lock, so it is the leaf of
   the lock order.

**Amendment (2026-12-21, #1322): the browser (M6).** A run-once program on a cross-origin isolated page
runs each `spawn` in a Worker of its own, over one shared memory.

1. **Targets.** `gw_compile` takes `TARGET_THREADS` (`Target::WasmThreads`) for an isolated page and
   `TARGET_PAGE` (`Target::WasmPage`) for one that is not, such as an embed. `WasmPage` is the plain
   module with `Tasks::InPage`: a task runs to the end at `spawn`, and one that would wait stops the
   program with "tasks can't wait for messages here". An interactive program compiles the same either way.
2. **Shared memory.** The page makes one `WebAssembly.Memory` with `shared: true` and a maximum of 4096
   pages (256 MiB), read from the module's import for its minimum. A shared memory reserves its maximum as
   address space, so the page declares a ceiling a kid's tab can always get, not the module's own 4 GiB;
   a program that needs more stops with "the program ran out of memory". `goat.refill` is a compare-and-swap
   on one bump word in a `SharedArrayBuffer`, followed by `memory.grow`, so no lock is held.
3. **The scheduler runs on the page.** A Worker's call blocks in `Atomics.wait` and cannot take a lock, so
   `web/tasks.ts` ports `goat_tasks` to the page's thread, where a call that would wait is a generator that
   yields where the Rust code waits on its condition variable. It keeps the Rust rules and names: stuck
   detection by counting, the trap-holder rule, the 256-task limit, the deterministic baton and the thread
   budget (`Job.schedule`). Limits and words that both hosts print or trap with come from the compiler
   (`gw_task_policy`), so there is one definition of them. The page never blocks, so it can always kill the group.
4. **Worker groups.** The root and each task have a Worker and a heartbeat. The supervisor watches every
   heartbeat, and on a deadline, a trap or a worker error it terminates all of the group's Workers; a
   finished run terminates the tasks' Workers. A waiting Worker counts as idle, so only a thread that
   computes past the deadline is stuck.
5. **Headers.** Shared memory needs the page cross-origin isolated, which `web/nginx.conf` already sets
   at server level (`Cross-Origin-Opener-Policy: same-origin`, `Cross-Origin-Embedder-Policy: require-corp`,
   `Cross-Origin-Resource-Policy: same-origin`, each `always`). nginx drops every server-level `add_header`
   from a block that declares one, so `.github/scripts/headers-check.sh` fails any `add_header` below the
   server and checks the three at server level; `headers-test.sh` tests the check.

**Amendment (2026-12-21, #1362): native window hosts run tasks on threads, and a reload with tasks running
starts over.**

1. **Lowering.** An interactive program on the desktop profile lowers with `Tasks::Threads` for the LLVM
   backend, so it exports `goat_task_main` when it spawns. `Target::WasmThreads` still gives an
   interactive program the plain module with `Tasks::AtSpawn`, since no wasm window host has a thread
   for a task.
2. **The host.** `GoatProgram` in `goat_host.h` gains `task_main`, after `alloc`: the program's
   `goat_task_main`, or null. `goat build` writes it into the entry code of the AppKit and UIKit hosts,
   which pass `goat_program` whole to `goat_session_start`, so the Swift code is unchanged. The session
   makes the tasks over the worker's instance and heap. A task nobody holds that traps ends the session
   with `Stop::Trap`; the worker's own trap, and the session ending, call `Tasks::abandon` so a task
   waiting on a message unwinds. The watchdog still parks the tasks with the worker.
3. **Across frames.** A handle in the model is a handle in the heap, so a task outlives every `update` and
   a later `try_receive` finds its answer. `update` is the root's call: a `receive` in it that waits is
   under the call's watchdog budget like any other computation.
4. **Reload.** No native host carries a model across a reload: the LLVM backend has no snapshot export.
   `goat_native_driver::Guest::reload` starts the new library's program over, and says `tasks_running`
   ("Your sketch started over because it had tasks running, and they can't carry over.") when
   `Tasks::running()` was above zero, `reshaped` otherwise. The wasm and Pulley hosts, which do reload
   with a model, run a task to the end at `spawn`, so none is left running to carry.
5. **Teardown.** A `Guest` abandons its tasks and then calls `Tasks::quiesce` before its instance or its
   library is freed, as a field that drops first (`Teardown`), so no task thread is running module code when
   `dlclose` unmaps it, on a reload and on a plain drop. `quiesce` waits for each running task to reach its
   next wait or host call, so a task spinning in generated code without either delays the drop until the
   spin ends; the session's watchdog is what parks such a task in a window host.
6. **ABI.** `GoatProgram` is not part of `HOST_VERSION`, which versions the `goat_host` table the
   program calls; the entry code and the runtime library come from one `goat build`. The table did not
   change, so `HOST_VERSION` stays 2.

**Amendment (2026-12-21, #1325): performance baselines (M8).** `bench/` holds a harness that times three
workloads (a headless copy of `examples/bench/particles.goat`, a reference-count-heavy list build, and
Mandelbrot at 1, 2, 4 and 8 threads) on the interpreter, wasmtime, Pulley and native engines, driving only
the `goat` command line, so a binary from before an engine or flag existed records "n/a" for that cell.

1. **Baselines.** `bench/baseline/{x86_64-linux,aarch64-darwin}.json` change only in a deliberate PR.
   The nightly and dispatch workflow (`.github/workflows/bench.yml`, never `pull_request`) compares a fresh
   run with them and uploads it. Linux fails the job on instructions retired growing more than 3%, which
   are close to deterministic; wall time on the shared runners only reports. Gating wall time needs a
   dedicated runner, and selecting one by variable needs the fork-gate lint changed (an owner decision).
2. **`goat run FILE --interpret`.** The MIR reference interpreter, for programs that print. It has no host,
   so a turtle command traps; the harness uses that to tell a binary that has the flag from one that
   ignores it.
3. **What atomic counts cost** (M1, measured on an Apple M1 Pro against M1's parent commit, minimum wall
   time over `particles` and `rc_list`, geometric mean): wasmtime +24%, Pulley +262%, native +127%. The
   per-cell numbers, load averages and ranges are in `bench/README.md`.

**Amendment (2026-12-21, #1326, M9a): a variant cell that dies in a tail match hands its payload over.**

The reference-count pass already moves a value at its last use, borrows a scrutinee, field and payload,
and reuses a dying cell for a new one of the same shape. It still paid three atomic operations for each
element of a list that a walk consumed without building another (`total`, `length`): a retain of the
tail as it was loaded, then a release of the cell, whose death released the tail again.

1. **The rule.** An arm of a tail-position `match` that loads its payload and names the scrutinee nowhere
   below the loads is an `Unpack`. Where no allocation on the straight line below can take the cell,
   `Free` returns it at once. A cell held once costs an acquire load and no read-modify-write. A shared
   cell retains its pointer fields and drops its reference, as before, plus one retain and release for a
   pointer field the arm never loads.
2. **A shared cell's release is a full one.** Another holder may let go between the uniqueness test and
   the drop, so a threaded module releases through `drop_loop`, which frees the cell when that drop was
   the last. Native code already did. A plain module has one holder at a time and only decrements.
3. **Not elided.** A closure's captured environment is still retained at each call of a closure the
   caller keeps, a match outside tail position still releases its cell, and no parameter is borrowed
   across a call: each needs a calling-convention change (ADR 0004).

**Amendment (2026-12-23): a task's handle answers a `Result` (ADR 0050).**

`spawn(f)`, for `f : () -> a`, gives `{receive, try_receive}` with `receive() : Result(a, String)`
and `try_receive() : Option(Result(a, String))`. A channel's handle is unchanged. A finished task
answers `Ok`; a failed task still stops the program, so no handle answers `Err` yet. The calculus
(`host_poly`) and the certificate checker type the two handles separately.

**Amendment (2026-12-24): a failed task answers `Err` (ADR 0050).**

Replaces point 4 of the runtime rules for the failures ADR 0050 contains. `goat_abi::tasks::Stop`
classifies a stop where it is raised, never by its words, since `trap` takes computed text.

- A contained failure waits in the task. `receive` and `try_receive` answer `Err` with its words,
  however often they are asked, through the host call `task-why`. The task's thread ends and its
  instance, or on the web and wasmtime its seat, goes to a later task.
- Any other stop (memory, stack, the user's Stop, a wait nobody can end, a fault) is raised again in
  the receiver, as before, and its thread stays where it stopped.
- A failure nobody hears stops the program: at once if no handle is left, when the last holder lets
  go, or at the latest when the program ends. The last covers a handle that a stopped frame still
  holds. A program that runs until it is closed never ends, so there such a handle's failure goes
  unreported.
- The interpreter, wasmtime (Cranelift and Pulley), the web page and the Goat app run each task
  inside `spawn` through the same host calls (`Tasks::Caught`): the task is a nested call of the
  module's `goat_task_main`, and the host catches what it may keep. Around that call the host saves
  and restores the line being printed and the call site it would blame. A failed task's job is never
  run again, so the host releases the job's reference to the task's cell; what else the unfinished
  calls held stays allocated.
- A program that spawns imports `goat.task-new`, `task-start`, `task-wait`, `task-ready`, `task-why`,
  `task-drop` and, with a channel, `stuck`, and exports `goat_task_main`. A board's module, and one
  for WAMR (`Target::Wamr`), imports none of them: the target picks, so a failed task there stops
  the program. Embedded-profile wasm is a board's module. A program without `spawn` imports none on
  any target.

**Amendment (2026-12-24, #1326, M9b): a record that dies once its fields are loaded hands them over.**

Each step of `particles` retained `q.p` and `q.v` as it loaded them from `q`, and released both again
when `q` gave up its cell for the next record. Those four operations were half of the program's 12
million.

1. **The rule.** A record with a pointer field, named only by the loads at the top of its scope, is
   taken apart by `TakeFields` when a record of its layout is built on the straight line below, or one
   of the loaded fields is a pointer. It replaces `Hollow`. A cell held once moves the loaded fields out
   with no count touched; it releases the pointer fields that were not loaded, and `RefillRecord` writes
   the cell again or `Free` returns it. Testing a cell held once is an acquire load, and point 2 of M9a
   holds here too: a shared cell retains its loaded pointer fields and releases in full.
2. **Ownership.** The verifier requires the local to hold its only reference, the field indices to be
   distinct and in the layout, and the token to be consumed once by `RefillRecord` or `Free`. A program
   that stops between the two leaves an unreachable cell allocated, as it did with `Hollow`, and releases
   nothing twice.
3. **Not elided.** A closure's captured environment is retained at each call of a closure the caller
   keeps (a quarter of `particles`' counts, and nearly all of `mandelbrot`'s), and no parameter is
   borrowed across a call (another quarter of `particles`'). Both change the calling convention
   (ADR 0004).

**Amendment (2026-12-24, #1326, M9c): a leaf function borrows what it only reads.**

After M9b, the only atomic counts left in each step of `particles` on a compiled engine were for
`q.v`: retained because `step` uses it again, and released inside vector add. A leaf function now
borrows such a parameter (ADR 0004, amendment 2026-12-24). Counts stay atomic.

1. **Release without a decrement, not taken.** A release that finds a count of 1 could free the
   object without the atomic decrement. Under 1% of the counted operations in `particles`,
   `rc_list` and `mandelbrot` are a release that finds 1, because M9a and M9b already free most
   dying cells without one.
2. **Borrowed closure environments, not taken.** Dropping every closure count, an unsound upper
   bound, moved cycles by under 1% on `particles` and `mandelbrot`.

**Amendment (2026-12-30, #1326, M9d): a walk of a list its caller keeps borrows it.**

A walk of a shared list retained each tail and released each cell, both atomic. Those were all but
2,400 of the 2.4 million counted operations in `rc_list`, where one list is walked twice while its
owner holds it. A leaf's borrowing (M9c) could not reach them: the walks go through functions that
call others and tail-call themselves, and another caller gives the list away.

1. **The rule.** ADR 0004, amendment 2026-12-30: a function that only reads a parameter, or passes
   it on, is compiled a second time borrowing it, at most once, and only calls that keep the value
   use that version. A cell's tail is read without a reference there (`Peek`).
2. **Bound, measured first.** Making native counts plain, not atomic, took 26% off `rc_list`'s
   cycles, so removing them was worth at least that. `particles` did not move.
3. **What the examples gain.** Counted operations fell in eleven of them and both list benchmarks,
   and rose in none. None of the examples runs long enough for its counts to matter; the gain in
   cycles is for programs that walk long lists they keep.
