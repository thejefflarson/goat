# ADR 0029 — Embedded bring-up: boards, memory presets, and what CI proves without a board

- Status: accepted (2026-11-11)
- Amended by [ADR 0042](0042-a-second-backend-emits-llvm-ir-for-native-binaries.md)
  (2026-11-22): boards run native builds for release and WAMR for hot-swap
  development. The C6, C3 and RP2040 stay the boards, and the RP2040 is built
  natively with a trampoline for the tail calls Thumb-1 cannot make. A native board's heap is not limited to whole 64 KiB
  pages, so the presets below are revisited when native boards run.
- Amended by [ADR 0052](0052-board-events-come-from-an-interrupt-ring.md) (2026-12-29):
  decision 2 no longer holds for events. An interactive program runs on a board, which has a
  host vocabulary for it.
- Decision:
  1. **Two boards, two jobs.** The ESP32-C6 is the first *engineering* bring-up board:
     it has first-party WAMR support through ESP-IDF, and its 512 KB of SRAM holds the
     256 KiB arena of ADR 0026. The first public *demo* is filmed on an RP2040 (a Raspberry
     Pi Pico), the classroom flagship, where "a typed language with no garbage collector
     runs in 64 KiB" beats the MicroPython story.
  2. **Foreign-first for v1.** A board program talks to its hardware through
     `foreign` declarations (ADR 0020, ADR 0024). v1 adds no WIT and no host `Vocab` for
     boards, and an interactive program on a board stays out (ADR 0017).
  3. **Per-board memory presets are data.** `goat_wasm` exposes `EmbeddedLimits::C6`,
     `C3` and `RP2040`, and `goat build --target embedded --board c6|c3|rp2040` selects
     one. Each preset is a whole number of 64 KiB pages, because memory is declared
     `minimum == maximum` and custom page sizes are refused (ADR 0026): 4 pages
     (256 KiB) for the C6 and C3, 1 page (64 KiB) for the RP2040, whose 264 KB of SRAM
     cannot hold 256 KiB. Each preset's `heap_bytes` is its pages minus an 8 KiB reserve for
     static data and the allocator's table, so a program with under 8 KiB of statics fills
     exactly those pages. The values are placeholders until they are tuned on hardware.
  4. **What CI proves without a board.** The gate is (a) the vendored WAMR cross-compiles
     for `riscv32imc` and `thumbv6m` with tail calls and bulk memory on, the link
     succeeds, and a build with either flag off is rejected; and (b) every example built
     for each board validates host-side with memory pages within that board's budget.
     Loading a module on a target is deferred, and CI has no QEMU-riscv32 job.
  5. **Board builds live in `firmware/`.** `wamr/build.rs` keeps panicking on any
     architecture but x86_64 and aarch64 hosts. It builds the conformance driver and must
     not grow a cross-compile path.
- Amended (2026-12-05), measured on an Adafruit Feather RP2040 running the Rust firmware
  (`firmware/rp2040/`): a 2-page (128 KiB) module under WAMR's fast interpreter, with a
  4 KiB operand stack, used 140200 bytes of the 163840-byte pool at its highmark (init
  256, load 3784, instance and execution environment 140184), leaving about 23 KB, and
  `goat_live_allocs` was 0 on every cycle. The C stack peaked at 3532 bytes of the 91292
  bytes the linker leaves it (the RAM above the statics), a 26x margin. The module's linear
  memory comes from that pool (`firmware/platform/platform.c`), so the pool is the whole
  budget: linear memory plus about 12 KB of runtime here. The RP2040 preset is therefore 2
  pages (`heap_bytes` 120 KiB); 3 pages would not fit the 160 KiB pool. The call depth
  stays 256: a call waits on the interpreter's operand stack, not the C stack, and the
  program here nests none. The first run's earlier 1-page measurement (70536 bytes in the
  C firmware) is superseded.
  The ESP32-C3 was measured on an Espressif ESP32-C3-DevKit-RUST-2 (chip rev v1.1, 4 MB
  flash, 2026-12-06): the 4-page module and a 4 KiB operand stack used 271272 bytes of the
  286720-byte (280 KiB) static pool at its highmark (init 256, load 3784, instance and
  execution environment 271256), `goat_live_allocs` was 0 on every cycle, and the C stack
  peaked at 2072 bytes of the 23888 bytes the linker leaves it. The 4-page C3 preset is
  confirmed, with 15 KB of pool to spare. Bringing it up found that `esp_hal::init` arms a
  hardware watchpoint on the stack guard word, so a stack painter that writes it panics on
  silicon but not under QEMU, which has no watchpoints.
- Amended (2026-12-30): LED strips, still foreign-first. `strip.set(index, red, green, blue)`
  paints one WS2812 light of a frame, counting from 0, and `strip.show(pin)` sends the frame to
  a pin. The pulses are timed by hardware, never by goat: the RMT peripheral on the ESP32-C3. A frame is 64 lights (192 bytes of static RAM). RMT reads pulse codes from memory and a
  gap between lights would latch a strip half sent, so `show` expands the frame into codes (96
  bytes a light, 6 KB) on the stack. A static code buffer does not fit: the C3 interpreter image
  has about 5 KB of stack above its 16 KiB link floor. A light
  from 64 up, a colour outside 0 to 255, or a pin `gpio.write` would not drive, changes nothing.
  `Native::on` records which chips back a native, and `--board` refuses a call the chip does not.
  Only the C3 has a strip: nothing has run a C6, and the RP2040 would take PIO. A module built
  without `--board` that calls one there traps.
- Context: Phase 12 (`docs/plan.md` "Microcontrollers"), ADR 0019 (WAMR on device, with
  a feature floor of tail calls and bulk memory), ADR 0025 (the host driver's two
  interpreters) and ADR 0026 (the fixed arena). Before any board runs goat, the build
  half of "WAMR on a board" and the sizing half of "a heap that fits" are checkable in
  CI; this ADR records what is checked and what waits for hardware.
- Consequences:
  - `firmware/build.sh` compiles the interpreter with a minimal single-threaded
    platform layer (`firmware/platform/`) and links a program that initializes the
    runtime and loads a module, against newlib on `thumbv6m` and picolibc on `riscv32imc`.
    It reuses `wamr/csrc/floor.c`, so a flag that is off fails the compile exactly as it
    does for the host driver. Its source list mirrors `wamr/build.rs`; a change to one
    changes the other.
  - Linking proves the runtime resolves against a board's C library. It does not prove the
    runtime runs, nor that a module loads, under that architecture's real memory map. The
    first on-target load, and the tuning of the presets and the call depth, happen on
    hardware. Adding a QEMU job later is reversible and changes no code here.
  - A program whose static data exceeds a preset's 8 KiB reserve declares one more page than
    the board's budget; `goat build` does not yet warn about it.
  - The ESP-IDF build of the C6 uses Espressif's WAMR component, not `firmware/`. The
    CI cross-build covers the architecture, not that port.
- Amended (2026-12-30): with `--board`, the checker refuses a program that names a `foreign`
  function the board does not provide, with a span on the name ("this board has no `forward`").
  Without it such a program builds and traps on the board at the first call, because WAMR leaves
  the import unlinked.
  - What a board provides is `goat_board::TABLE`, less the runtime's own imports. A declaration
    must also have the signature the native has. The compiler's `math` and `text` functions are
    not imports and are always available. A program's own `foreign` declarations are held to the
    same rule.
  - "Names" covers a call, a function passed or stored as a value, and a use inside a function
    nothing calls, so the verdict depends on neither reachability nor statement order. A
    declaration nothing names is accepted, except as the last statement of an inner block, which
    hands the function on without naming it.
  - The check runs after type checking, so a program refused for another reason keeps that error.
  - `goat build --wasm --target embedded` without `--board` is unrestricted, for custom firmware.
    A native (machine code) board build requires `--board`, so it has no unrestricted form.
  - `goat run --board` only sizes the module for the desktop turtle and is unrestricted.

## Amendment (2026-12-30): the ESP32-C3 preset is 2 pages

The owner approved lowering `EmbeddedLimits::C3` from 4 pages (256 KiB) to 2 pages (128 KiB),
so that larger programs load. A 4-page module's linear memory takes nearly all of the
firmware's 280 KiB WAMR pool, which also has to hold the loaded module. The C6 and RP2040
presets are unchanged. Native builds are unchanged too: their heap is the firmware's 224 KiB
static array, and `heap_bytes` does not apply to them.

The cost: a program under WAMR has about 120 KiB of heap (`heap_bytes` is 122880) instead of
248 KiB.

Two pages alone are not enough. The loader rewrites a copy of the module, and a copy kept
beside the stack fails the link's 16 KiB stack floor above about 6 KB. On the C3 and the C6
the copy therefore sits in the RAM the bootloader hands back (`dram2_seg`, 66320 and 65536
bytes), which costs neither stack nor pool. The pool stays 280 KiB.

Measured under Espressif's QEMU 9.2.2, not on a board, with a 4 KiB operand stack and a
286720-byte pool. "Highmark" is the peak pool use.

| | 4 pages, copy beside the stack | 2 pages, copy in `dram2_seg` |
|---|---|---|
| Highmark, blink (1043-byte module) | 271584 | 140536 |
| Highmark, `examples/board/button_counter.goat` (4211 bytes, scripted presses) | 284144 | 153096 |
| Largest generated module that runs | 4603 bytes (5380 fails) | 42191 bytes (42390 fails) |

At 2 pages every example that `--board c3` accepts loads, up to `dict` (36190 bytes, highmark
270384). `examples/board/rainbow.goat` loads and then stalls at its first `strip.show`, because
QEMU does not model the RMT peripheral. The 4-page column was measured before the firmware
gained LED strips, which moved the 2-page highmarks by 24 bytes and not the largest module.

The pool is what stops a larger module: the board reports `load failed` or `instantiate
failed`, which the linker cannot foresee. A module that does not fit `dram2_seg` fails the
link.
