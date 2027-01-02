# ADR 0042 — A second backend emits LLVM IR for native binaries

- Status: accepted (2026-11-22)
- Supersedes: the "one backend: WebAssembly" decision in `docs/plan.md`
  ("Platform and backends").
- Resolves: [ADR 0019](0019-on-device-wasm-runtime.md) §B3, the fork between
  wasm→C and a direct native backend.
- Amends: [ADR 0019](0019-on-device-wasm-runtime.md) (WAMR AOT, ticket E4, is
  dropped; boards are native) and
  [ADR 0029](0029-embedded-bring-up-boards-and-ci-gate.md) (the RP2040 is a
  native target).
- Builds on: [ADR 0002](0002-object-header.md) (object header),
  [ADR 0010](0010-mono-layout-identity-for-width-polymorphic-variants.md)
  (layout identity), [ADR 0013](0013-sequencing-boolean-operators-and-loops.md)
  (loops are tail calls), [ADR 0015](0015-host-owned-event-loop-contract.md)
  (the export contract), [ADR 0018](0018-native-first-test-drivers.md) (one
  suite, thin drivers), [ADR 0021](0021-host-owned-preemption.md) (hosts own
  preemption), [ADR 0026](0026-embedded-heap-budget-and-bounded-stack.md)
  (heap budget and call depth).
- Design note: [`docs/ideas/native-backend.md`](../ideas/native-backend.md).

> The session's watchdog is superseded by
> [ADR 0049](0049-goat-does-not-limit-a-users-program.md).

## Context

Every goat program runs as wasm under a runtime: wasmtime, a browser engine or
WAMR. The owner wants self-contained, optimized native binaries, and room later
for SIMD and direct calls into C libraries.

Wrapping wasm does not get there. WAMR AOT loads machine code into executable
memory at run time, which Apple treats as a JIT (an entitlement on a notarized
Mac, forbidden on iOS). It also keeps goat's data in a 32-bit sandboxed memory,
so every C call is marshalled. Cranelift has no riscv32 or thumbv6m backend, so
it cannot reach the boards. Emitting C leaves tail calls to the C compiler, which
guarantees none, and goat's loops are tail calls (ADR 0013).

LLVM guarantees tail calls with the `tailcc` calling convention and `musttail`,
and makes a call it cannot honor a compile error. Checked locally with Apple
clang 21: `tailcc` mutual recursion with differing signatures ran 10^8 deep in
constant stack on aarch64, and the same IR compiles for x86-64 Linux, iOS and
Thumb-2. Thumb-1 (thumbv6m, the RP2040's Cortex-M0+) has no tail calls in LLVM.
At -O1 and above on aarch64, a `tailcc` function with stack arguments fails to
pop them on return.

## Decision

1. **Two backends.** Wasm stays for the web editor, desktop `goat run` and live
   coding. A second backend lowers MIR to textual LLVM IR, which clang compiles
   and links (`clang -x ir`) into native binaries. goat links no LLVM library.
2. **The emitter is a compiler crate.** `goat_llvm` is pure text, depends only on
   `goat_mir`, and builds for `wasm32-unknown-unknown`. Native-only work (running
   clang, the host library, the test driver) lives in a separate `goat_native`
   crate.
3. **No runtime.** The generated code carries the allocator, reference counting,
   the drop loop, traps and the interactive glue, as the wasm backend's does. The
   exports keep ADR 0015's names, use the C calling convention, and reach the
   host through a `goat_host` table of function pointers named one-to-one after
   the wasm imports. Each target supplies a host library: `main` and the loop,
   the memory region, the trap, number formatting and the vocabulary bindings.
   The generated code keeps no global state: its heap, live count, call-depth
   counter and tail-call spill area live in a `goat_instance` the host allocates,
   and every export takes the table, its context pointer and the instance. So an
   app can embed compiled goat code and run several programs in one process, as
   it can run several Lua states (owner, 2026-11-22). The table and the instance
   both start with a version and only grow at the end. A standalone binary's
   `main` builds the table and the instance itself. `foreign "c"` calls (M5) are
   direct calls and do not go through the table. A trap does not return: the
   host's trap entry leaves generated code, by `longjmp` to the host's call
   site for an in-process host, or by printing and exiting for a standalone
   `main`. After a trap the `goat_instance` is dead, because the trap can fire
   in the middle of an allocation or a reference-count update. The host must
   reset or discard it and never call into it again.
4. **Tail calls.** On every target, a self tail call becomes a loop, and a group
   of functions joined by direct tail calls merges into one function that
   switches on the member to run. A remaining tail call is `musttail call tailcc`
   where the target guarantees it; on a target that does not (thumbv6m), it stores
   its target and arguments and returns to a dispatch loop at the nearest
   non-tail call site. A `tailcc` signature keeps its arguments in registers and
   passes any extra through a static spill area, because of the aarch64 bug above.
5. **Layouts.** One named struct type per MIR layout, with offsets from the
   target's data layout; the `.ll` names no triple. ADR 0002's header, the string
   layout and ADR 0010's identity are unchanged. Closures hold code pointers.
   `Addr` and `Retain` use an offset from the heap base.
6. **Semantics are explicit in the IR.** The emitter never writes `nsw`, `nuw`,
   fast-math flags, `contract` or TBAA. Integer `+ - *` use the
   `llvm.s*.with.overflow` intrinsics and branch to the spanned trap; division
   guards a zero divisor and MIN / −1; every function is `nounwind`.
7. **Targets.** Native covers macOS and Linux desktop first, then the ESP32-C6
   and C3, the RP2040 and the RP2350. A board runs a native build for release
   and WAMR's interpreter for hot-swap development: the board is flashed once
   with WAMR, then takes new wasm modules over serial without reflashing (#119, not built as of
   2026-12-30: the module is part of the image).
   WAMR AOT (ADR 0019, ticket E4) is dropped, since native release builds replace
   it. So goat runs three ways: wasm for development, native for release, and
   WAMR for hot-swap development on boards. Two backends serve all three.
8. **Toolchain floor.** LLVM 17 or later on desktop, the first release with only
   opaque pointers (Apple clang from Xcode 15). Boards use a pinned upstream
   clang with RISC-V and Arm, because Apple clang has no RISC-V backend. CI runs
   the native suites on the floor and the latest clang.

## Consequences

- The conformance suite gains a third execution path, `GOAT_RUNTIME=native`,
  beside the interpreter and wasm (ADR 0018). The three must agree on prints,
  scene calls, traps and live allocations.
- Deep non-tail recursion traps at different depths under wasmtime and native
  desktop; those cases are tagged as resource limits. The embedded profile uses
  the same depth counter on both and stays exact.
- A native build needs clang on the machine. On a Mac that is the Command Line
  Tools; `goat build --native` says so when it is missing.
- A board on the native path gets its whole spare RAM as heap rather than whole
  64 KiB wasm pages, and carries no runtime in flash.
- The new one-way door is the native host ABI: the `goat_host` table, the
  `goat_instance` layout rule and the export names. The table stays one-to-one
  with the wasm imports and exports.
- CI runs the native suites on the self-hosted Linux runners (clang installed in
  the job) and on GitHub's `macos-latest`, path-filtered to backend and host
  changes; macOS has no self-hosted runner.

### Reversible

- The trampoline lowering, the spill-area register limits and the exact clang
  floor.
- Which window library the desktop host uses.

### Amendment 2026-11-22: the heap

The generated code now carries the allocator, reference counting and the drop
loop of `wasm/src/allocator.rs`, with the same size classes and the same
checks. Where it differs:

- **Instance.** `goat_instance` grows at its end by `heap_top` (the bump
  offset into the host's region), `allocs` (every allocation, freed or not) and
  `free` (one list head per size class). `INSTANCE_VERSION` is 2. The host gives
  a fixed region, 8-byte aligned, and the allocator traps with the heap-budget
  message when it is used up; it never grows it.
- **Slots.** Every object has ADR 0002's 8-byte header and 8-byte slots, a
  pointer slot holding an `i64`, so a layout's size depends on its slot count
  and not on the target's pointer width (ADR 0010).
- **Drop list.** A dying child's `rc` word cannot hold a native pointer, so it
  holds the child's heap offset divided by 8, and the high 24 bits of `pad` hold
  the id of its drop function, which `drop_loop` switches on in place of a
  function table.
- **Checks.** The double-release and write-after-free traps are always on.
  Poisoning a freed block is behind `EmitOptions::poison_freed`, which defaults
  on in debug builds as the wasm option does.
- **`Addr` and `Retain`.** An address is the offset from the heap base, so the
  embedded profile's 32-bit `Int` holds it on a 64-bit host. An immortal object
  is not in the heap, so its offset is meaningful only on the desktop profile;
  the only user, reload's snapshot, is not on the native backend yet.
- **Foreign strings.** A `foreign` call returns a string as host memory valid
  until the next call, and the generated code copies it into a heap string.

### Amendment 2026-11-22: closures and calls

- **Calling convention.** Every goat function and closure body is `tailcc`,
  and every goat-internal call says so, so a later `musttail` needs no change
  of signature. The exports (`goat_main`) and the runtime helpers keep the C
  convention. A function takes the instance, then (a closure body) its
  environment, then its arguments.
- **Closure object.** `[header][drop id: u32][pad][code: i64][capture slots]`.
  The code word is the body's address as an `i64`, so the layout does not
  depend on the pointer width. A closure carries its own drop id (the high
  bits of `pad` hold it while it waits on the drop list) because its type
  names a signature, not the captures that decide what dies with it. A
  closure that captures nothing is one immortal object and allocates nothing.
- **Call depth.** On the embedded profile each non-tail `CallDirect` and
  `CallClosure` adds one to the instance's `depth` before the call and removes
  it after, and traps with the stack-overflow message past
  `EmitOptions::call_depth` (default 1024), at the same call and with the same
  blamed site as the embedded wasm build. The desktop profile keeps no count.
- **Not yet.** Method sites (`MethodKey`) still fall back with a reason.

### Amendment 2026-11-22: tail calls

- **Loops.** A function whose body tail-calls itself, directly or (for a
  closure body) through its own environment, has a `loop` block that holds a
  `phi` per parameter; the tail call branches back to it.
- **Merged groups.** The functions of a strongly connected component of the
  direct-tail-call graph become one `@goat_gN(inst, which, slots...)` with a
  `switch` on `which`. A member's parameters take slots by LLVM type, so
  members with different signatures share registers. A call to a member, tail
  or not, goes to the group's function and names the member in `which`; the
  members have no function of their own. The entry and closure bodies are not
  members.
- **Everything else** is `musttail call tailcc` followed by `ret`, direct or
  through a closure's code pointer.
- **Register rule.** `EmitOptions::abi` gives the integer and float argument
  registers a `tailcc` signature may use. The default is 6 and 8: x86-64's six
  integer registers, and the eight vector registers both desktop targets have
  (aarch64 has eight integer registers, so the default leaves two spare). The
  instance, the environment and `which` count against the integer budget. An
  argument past a class's budget travels as an `i64` word in
  `goat_instance.spill`, which the caller stores after it has evaluated every
  argument and the callee loads before it runs anything. A call that needs more
  than `SPILL_WORDS` (8) words passes the overflow in a block (amendment of 2026-12-21,
  "Calls wider than the spill area").
  `native/tests/ll/tailcc_stack_arguments.ll` keeps the miscompile as a
  regression file; its test prints whether the local clang still has the bug,
  and the rule holds either way. Apple clang 21 (2026-11-22) still miscompiles
  it at -O1 and -O2.
- **No guaranteed tail calls.** `Abi::musttail` is false for thumbv6m: a tail
  call that is not a loop is then `Unsupported` unless `Abi::trampoline` is set
  (see the amendment of 2026-12-21, "Tail calls on 32-bit boards").
- **Embedded Arm.** The default budget is the 64-bit one. A Thumb-2 build,
  which has four integer argument registers, sets `int_registers` to 4.

### Amendment 2026-11-22: traps, interactive programs and the desktop stack

- **Trap text.** Generated code passes the trap entry the bare message, and the
  host reads the blamed range from the instance's `site_start` and `site_end`
  and renders it against the source it holds. goat_native's `Stopped` carries
  both, and `goat::render_trap` words them (`trap: 2:1: first of an empty
  list`, with the source line) exactly as the wasm CLI does. The emitter never
  sees the source: embedding line and column text in the code would cost flash
  on a board and tie the binary to one file, so the pre-rendered form is the
  host's to build.
- **Instance version 3.** The instance grows at its end by `update`, `draw`,
  `sites` and `reason` (the closures `goat_setup` stores and the reason of a
  failed refresh), `frame`, `frame_len` and `frame_cap` (the frame buffer) and
  `stack_limit`. All start null or zero.
- **Interactive exports.** An interactive program has no `goat_main`. It
  exports ADR 0015's names, each taking `(host, ctx, instance)` first and
  returning a zero value without running when either struct is older than the
  code: `goat_setup`, `goat_update`, `goat_draw`, `goat_release_model`,
  `goat_shutdown`, `goat_free_static` (a no-op: static data lives in the library) and
  `goat_event_<Tag>`, plus `goat_alloc` for the host's strings, `goat_attach`
  (the version checks alone, returning a status) and `goat_subscriptions` (the
  event labels, NUL-separated and closed by an empty one). The embedded profile
  stays out, as it is for wasm.
- **Frames.** `draw` encodes into the instance's `frame` block through
  `frame_reserve`, `frame_reset` and `frame_present`, which follow
  `wasm/src/frame.rs`, and `present` calls the table's `scene_frame` once. The
  bytes are `mir/src/frame.rs`'s, so a host replays them with the same decoder
  it uses for wasm.
- **Method sites.** `MethodKey` compares the closure's code word with each
  site function's address and yields the key's string constant, or traps with
  "this closure is not a method".
- **Reload.** Two modules run over one instance. The fields a module keeps
  (`update`, `draw`, `sites`, `reason`) are saved per module by the host and put
  in the instance around that module's calls (`ModuleState`), the way each wasm
  module has its own globals. The old library is unloaded after
  `goat_shutdown` and `goat_free_static`. A trap during a reload kills the
  instance, so the reload fails; a wasm reload would carry on with a reset.
- **Desktop stack.** The desktop profile traps with the stack-overflow message
  when the stack pointer is below `stack_limit`, checked at each non-tail call
  by comparing `llvm.frameaddress` with the field. The host sets the limit
  before every call into generated code to the low end of the calling thread's
  stack plus 256 KiB, which leaves room for the host functions the program
  calls and for the frame that trips the check (`goat_native::stack`, from
  `pthread_getattr_np` or `pthread_get_stackaddr_np`). A null limit turns the
  check off. This replaces "the desktop profile keeps no count" above and
  blames the same site as wasm. The embedded profile keeps the depth counter.
  - Why not a depth counter: the stack a call needs depends on the callee's
    frame, so a bound derived from the stack's size is either too small for
    shallow frames or too large for fat ones; the address is exact.
  - Why not a guard-page handler: it needs a process-wide signal handler, which
    an embedding application may own, and leaving a faulting frame by `longjmp`
    from a signal handler is not defined for the code the fault interrupted.
  - Cost: one load and one compare per non-tail call, and a frame pointer in
    functions that call.
- **Preemption.** M1 has none: the timeout of ADR 0021 is wasmtime's epoch,
  and a native loop that never returns runs until the host kills the process.
  A host that needs one runs the program on its own thread.

### Amendment 2026-11-23: the macOS window host

An interactive program built with `goat build --native` opens an AppKit window
on macOS (owner, 2026-11-23: platform-native, not a cross-platform Rust windowing
stack; Linux gets its own thin host later, behind the same `goat_host` table).
Everywhere else the build still refuses, saying the window host is macOS only.

- **Swift, linked by `swiftc`.** The host is Swift (`native/appkit/`). `goat build`
  compiles the program's IR and a generated `entry.c` with clang, then has `swiftc`
  compile the host and link everything with `libgoat_native.a`, so the Swift
  runtime links with no extra step. Objective-C was not needed. The Swift files
  and the C header ship inside `goat_native` as strings (`goat_native::appkit`), so
  the `goat` executable needs no files beside it other than the library.
- **Who does what.** Rust runs the program; Swift draws and takes input.
  `goat_native::session` starts a worker thread with its own `goat_instance`,
  runs `setup`, `update` and `draw`, delivers a frame event every 16 ms and each
  key or pointer event through the program's `goat_event_<Label>` constructors,
  and hands the host one `scene.frame` buffer per `draw`. The entry code gives the
  session the exports as a `GoatProgram` table: the exports `goat_llvm` emitted are
  found by name only in the generated `entry.c`, so the shared staticlib never
  references a symbol a non-interactive program lacks. The session knows both the
  canvas labels (`Frame`, `KeyPress`, `MouseMove`, ...) and the turtle's (`Tick`,
  `KeyDown`, `PointerMove`, ...); `goat build --native` picks the canvas
  vocabulary from the names the program uses, and `--canvas` or `--turtle`
  overrides that.
- **Drawing.** `Frame.swift` ports `mir/src/frame.rs`'s decoder. The buffer is
  the program's output, so every read is bounds-checked, a malformed frame is an
  error, and colors pass the same alphanumeric-or-`#` rule as `check_color`.
  `Painter.swift` follows `web/scene.ts` with Core Graphics.
- **Trap.** The trap entry in the table reports the rendered message
  (`goat::render_trap`) to the host and parks the worker for good; the window
  shows the message over the picture.
- **Watchdog (ADR 0021).** The session times each call into the program on a
  separate thread. A call that outlives its budget (one second, ten for `setup`;
  `$GOAT_STUCK_MS` replaces the first) is reported as stuck and its thread is
  parked with a signal, since a thread spinning in generated code cannot be asked
  to stop. The process stays up and shows the message.
- **Headless mode.** The binary accepts `--headless N [--key K]... [--png FILE]`,
  which runs without a window, prints the last picture's shapes and exits; a trap
  or a stuck call prints its message and exits 1. The tests drive it, since a
  window needs a display.
- **App bundles (ADR 0043).** When `-o` ends in `.app`, `goat build --native`
  writes `Contents/MacOS/<name>` (this same host), an `Info.plist`
  (`local.goat.<slug>` identifier, macOS 13.0 minimum, high-resolution capable),
  and a default `AppIcon.icns` that `goat_native::appkit::ICON` carries, then signs
  the bundle ad hoc with `/usr/bin/codesign --force --sign -`. A run-once program
  refuses `.app`, as does a non-macOS host.

### Amendment 2026-12-19: the runtime is a library, the driver is separate

Decision 2 put everything native in one `goat_native` crate. That crate's
staticlib (`libgoat_native.a`, which `goat build --native` links and the CLI
embeds) therefore depended on the compiler, because the crate held the clang
driver and the `dlopen` loader beside the runtime. The CLI's build script built
the compiler stack a second time to produce it: a 120 MB archive in a debug
build, and the longest unit of a clean build.

The owner's direction is that a release is machine code everywhere: the CLI,
macOS, an iOS app exported ahead of time, boards. The runtime must be a small
library any of them can link. The crate splits along that line.

- **`goat_native` is the runtime.** The `goat_host` table and `goat_instance`
  mirrors, the host adapter, traps, the watchdog session, the stack probe, the
  standalone `main`, the AppKit sources and the turtle's SVG replay. It depends
  on `goat_abi` and `goat_turtle`, not on the parser, checker, MIR or emitter.
  The CLI's nested build compiles only this crate.
- **`goat_native_driver` is the driver.** Running clang, `dlopen`ing the result,
  the interactive loader with its reload, and every test that compiles a program
  and runs it natively. It depends on the compiler and on `goat_native`.
- **What moved down to `goat_abi`** so the runtime needs no compiler: the host
  and instance versions and the free-list count (`layout`; `goat_llvm`
  re-exports them), the frame-pacing policy (`pacing`, which `goat` re-exports),
  and the source-pointing renderer behind `render_trap` (`render`, which the
  checker's `GoatError::render` also calls).
- **The turtle host is its own crate.** `goat_turtle` holds `TurtleHost` and
  depends only on `goat_abi`; `goat_interface` re-exports it. A native binary
  needs the turtle's `Host` impl but not the vocabulary, which needs the checker
  and parser. The `foreign` declarations in `prelude/turtle.goat` stay the
  definition: `goat_turtle` carries the function list and signatures as plain
  Rust, and a `goat_interface` test parses the declarations and fails when the
  two differ.

The `libgoat_native.a` name, the `GOAT_NATIVE_LIB` override and the link line do
not change. The CLI's watch list for the nested build shrinks to the crates the
runtime reads.

### Amendment 2026-12-19: wasm is for development, machine code is for release

The owner decided: "wasm is dev, and release is machine code", the same on every platform.

- **`goat build` writes native machine code by default.** `goat build --wasm` writes a
  WebAssembly module, with `--target` and `--board` sizing it; those two flags without `--wasm`
  are an error. `--native` is still accepted and changes nothing, so existing scripts keep
  working. When clang is missing the error says so and suggests `--wasm`. `goat run` and the live
  editor stay on wasm.
- **Where each runs.** Native hosts ship ahead-of-time machine code. The browser, and live
  programs on iOS (Pulley is the only wasm interpreter that runs on iOS), run wasm. An iOS app
  exported ahead of time through this backend is a supported path. Boards use WAMR over serial for
  development hot-swap and native machine code for release; the native board build waits on LLVM
  32-bit, riscv32 and Thumb-1 support.
- **Native `dlopen` hot reload is retired.** Development runs on wasm, which already hot-reloads
  (wasmtime on the desktop, Pulley on iOS, the browser). The `Interactive` reload loop in
  `goat_native_driver`, its per-module `ModuleState` in the runtime (the "Reload" paragraph of the
  traps amendment above) and the native lane of the reload conformance tests are removed. The
  loaded-program driver `Guest` stays, for the conformance and native tests. The emitter no longer writes the
  `goat_snapshot`, `goat_refresh` and `goat_reason_part` exports, and the instance drops its
  `reason` field, so `INSTANCE_VERSION` is 4.
- Distribution is deferred.

### Amendment 2026-12-21: native code for the ESP32 boards

`goat build --target embedded --board c3|c6 FILE [-o OUT.o]` writes a RISC-V (RV32IMC for the C3,
RV32IMAC for the C6) relocatable object that defines `goat_main`. The CLI emits IR for the
embedded profile and runs `llc` (the `llvm-tools` rustup component, or `$GOAT_LLC`); it links
nothing. `firmware/esp32/build.sh --release` passes the object to the firmware crate's `native`
feature, which links it with `goat_board::native`: the `goat_host` table backed by the board's
`Board` (gpio, timer, serial) and a `goat_instance` over a static heap. The default build is
unchanged: WAMR over the wasm module, for hot-swap development. The C3 runs under Espressif's
QEMU (`firmware/esp32/qemu.sh --release`); the C6 builds and links but has no machine to run on.
`--board rp2040` without `--wasm` was refused until Thumb-1 built (see the 2026-12-21 amendment on the RP2040 below).

What the embedded profile does in the backend, which this change reuses: `Int` is `i32` and `Float`
is `f32` in every function, field and instance counter; the host boundary widens them to `i64` and
`double` (`print_int`, `write_int`, `foreign` values), and a `foreign` result that does not fit
`i32` traps. The call depth is counted in the instance against `EmitOptions::call_depth` (the board
preset's 1024 for the C3 and C6), and the heap is the region the host gives, so
`EmbeddedLimits::heap_bytes` does not apply. Heap slots stay 8 bytes whatever the pointer width
(layout identity, ADR 0010). What changed for a 32-bit target:

- **No `tailcc`.** LLVM's RISC-V backend rejects it ("Unsupported calling convention"), and
  `musttail` under any other convention requires identical prototypes. `Abi` gains `convention`
  (`fastcc` here), `pointer_bits` and `trampoline`. Self and mutual direct tail calls are still
  loops. Any other tail call (a closure, a call to a function with captures) runs through the
  trampoline below.
- **Static closures.** A 32-bit target cannot relocate an `i64 ptrtoint` in a static initializer,
  so an immortal closure holds its code word as an address and a zero word.
- **Argument registers.** ilp32 passes a `float` in an integer register, so `Abi::RISCV32` budgets
  six integer plus two float arguments, the eight a-registers; the rest go through the spill area.
- **The host mirror.** `goat_board::native` mirrors `native/src/abi.rs` for riscv32, where pointers
  are 4 bytes (`goat_host` 84 bytes, `goat_instance` 368), pinned by `const` assertions against what
  `goat_llvm::layout_probe` gives under `llc`.

The object calls only `memset` from outside itself, which `compiler_builtins` supplies. Decision 6 of
ADR 0048 still holds: once threads land, a native board build needs `__atomic_*` shims over
`critical-section`; nothing here forecloses them.

### Amendment 2026-12-21: tail calls on 32-bit boards

A target whose `Abi` has `musttail: false` and `trampoline: true` (riscv32 and thumbv6m) gives decision 4's trampoline, so every tail call runs in constant stack, as
it does on wasm. This lifts the interim limit the board amendment above recorded: a chain of
tail calls is no longer bounded by the call-depth bound.

- **A tail call that is not a loop** stores its arguments (the environment first, for a closure)
  in the spill words, stores the address of a thunk for its target in the last spill word, and
  returns a zero of its return type. The thunk, one per target function or closure signature,
  loads the arguments and makes the call.
- **Every non-tail call site** (`bound_call`) and `goat_main` pass the call's result through
  `@goat.run_tail.<type>`, which runs the pending thunk, clears the word, and repeats until none is
  pending. The call-depth bound counts the original call once. A program with no such tail call
  gets neither thunks nor runners, and the 64-bit and wasm builds are unchanged.
- **Cost and limit.** One load and one compare per non-tail call. The last spill word is
  reserved, so an argument that spills past the registers has 7 words, not 8, on such a target,
  and a tail call bounces only when it carries at most 7 words (the environment counts). A wider
  one falls back to an ordinary call that the call-depth bound counts, so a chain of such calls
  traps at 1024 with the usual message where wasm runs in constant stack. The depth counter
  exists on boards for non-tail recursion and this fallback only. Release notes MUST state the
  limit: tail calls carrying more than 7 words. Widening it means a larger `goat_instance` and a
  new `INSTANCE_VERSION`.
- **For anything that calls goat code.** A host entry that calls a goat function or closure
  directly, as `goat_main` does, must pass the result through the runner too. Interactive
  programs are not built for boards, so the interactive exports are unaffected.

### Amendment 2026-12-21: the RP2040 builds natively

`goat build --target embedded --board rp2040 FILE [-o OUT.o]` writes a Thumb-1 object (`llc
-mtriple=thumbv6m-none-eabi -mcpu=cortex-m0plus -float-abi=soft`) that defines `goat_main`, and
`firmware/rp2040/build.sh --release` links it with the `native` feature, as the ESP32 build does
(`goat_rp2040_release.uf2`). The default build is unchanged: WAMR over the wasm module.

- **`Abi::THUMBV6M`.** 32-bit pointers, no `tailcc` and no `musttail` (LLVM's Thumb-1 backend cannot
  tail call), so every tail call that is not a loop uses decision 4's trampoline, exactly as on
  riscv32. With no FPU, AAPCS passes the first four words in r0-r3 whatever their type, so the
  budget is three integer plus one float argument; the rest go through the spill area. `fastcc`
  is the AAPCS convention here.
- **Atomics.** `llc` lowers each reference-count operation to an `__atomic_*_4` call, which
  `goat_board`'s `atomic-libcalls` feature provides over `critical-section`; `__aeabi_memset` and
  the soft-float and division helpers come from `compiler_builtins`. The firmware links exactly
  one critical section, `rp2040-hal`'s (interrupts masked plus hardware spinlock 31, so the other
  core is excluded too).
- **Memory.** The heap is a 160 KiB static array (the 2-page preset and a half more); the link
  asserts 32 KiB of stack, which covers the 256-deep call bound with room for the USB stack.
- **Proof.** CI links the object into the firmware (a stub `goat_main`, then
  `firmware/esp32/tests/atomics.ll`). No emulator runs it: the owner flashes the board, with the
  checklist in `firmware/rp2040/README.md`.

### Amendment 2026-12-21: calls wider than the spill area

A call whose arguments overflow the registers and the spill area used to be `Unsupported` for a
program the checker accepted, which broke the rule that only the checker reports an error. No such
call is rejected now.

- **The block.** When more arguments spill than the area has room for (8 words, or 7 on a
  trampoline target, whose last word holds the pending thunk), the caller fills all but the last
  usable word in the usual way and stores the rest in an `alloca` block in its own frame. It puts
  the block's address in the last usable word. The callee loads that address and copies the block's
  words out before it does anything else, as it does for the spill words. A call that fits is
  emitted exactly as before, so no golden changes.
- **Tail calls.** The block dies with the caller's frame, and a `musttail` call pops that frame
  before the callee reads it. A call that passes a block is therefore never `musttail`: it is an
  ordinary call that the call-depth bound counts, as a tail call too wide to bounce already is on
  a trampoline target. Loops are unaffected, since they pass no arguments. A tail call carrying
  more than 7 words on a trampoline target never bounces, so the thunk, which reads its
  arguments from the spill words, never meets a block.
- **Why not the alternatives.** Growing the spill area changes the instance layout and
  needs an `INSTANCE_VERSION` bump with every mirror (`abi`, `board`, `native`), and only moves
  the limit. A heap block would keep the tail call constant-stack, at the cost of an allocation per
  call and a failure path the checker cannot see. The cost of the chosen design is stack depth for
  a non-loop tail call of about 15 or more integer arguments, which the depth bound turns into the
  usual trap rather than a miscompile.
