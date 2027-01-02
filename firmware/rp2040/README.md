# goat on the Adafruit Feather RP2040

A Rust firmware that runs a goat program, either as a compiled module under WAMR's fast interpreter
(tail calls and bulk memory on, ADR 0019; the development build) or as native Thumb-1 machine code
(`--release`, ADR 0042), and blinks the Feather's red LED on
GPIO 13. The board's `gpio`, `timer` and `serial` imports, and goat's own
`print` imports, are the natives in `board/` (`goat_board`), one table shared by
every firmware. `wamr/tests/board.rs` checks each embedded example's imports
against that table, so a type that drifts (the first flash left `gpio.write`
unlinked because an `Int` is an i64, not an i32) fails in CI.

Why `rp2040-hal` and `usb-device` rather than `embassy-rp`: the interpreter
blocks inside a native (`delay`), and the one thing that must keep running
meanwhile is USB polling. A polled `usb-device` stack does that from `delay_ms`
and `serial_write` with no executor, interrupts or second stack.

## Build

Needs the `thumbv6m-none-eabi` Rust target (`rustup target add`), the Arm GNU
toolchain (it compiles WAMR and supplies newlib), picotool (only `uf2 convert`,
which does no USB), and a built CLI (`cargo build -p goat_cli`). The toolchain
lives in `pico-toolchain/` at the primary checkout (gitignored, shared by all
worktrees; override with `PICO_TOOLCHAIN`):

| Tool | Version | Where |
|---|---|---|
| Arm GNU Toolchain (`arm-none-eabi-gcc`) | 14.3.Rel1, darwin-arm64, sha256 `30f4d08b219190a37cded6aa796f4549504902c53cfc3c7e044a8490b6eba1f7` | `pico-toolchain/arm/` |
| picotool | 2.3.1 mac release from raspberrypi/pico-sdk-tools, sha256 `7bb3cea5d9f1b000fc758cf4b54774fda5c16a9899d342ef6b0c30138988793b` | `pico-toolchain/picotool/` |

Homebrew's copies do not install inside the agent sandbox (brew's own
`sandbox-exec` cannot nest), hence the pinned downloads.

    firmware/rp2040/build.sh [program.goat]     # default examples/blink_feather.goat

writes `target/firmware/rp2040/goat_rp2040.uf2`. Flash it by holding BOOTSEL
while pressing RESET (or double-tapping RESET) and copying the file to the
`RPI-RP2` drive.

    firmware/rp2040/build.sh --release [program.goat]

is the release build: `goat build --target embedded --board rp2040` writes a Thumb-1 object (it needs
`llc` with the ARM target, `rustup component add llvm-tools`, or `$GOAT_LLC`), and the firmware crate
links it with the `native` feature and no interpreter, giving `goat_rp2040_release.uf2`.
`PROGRAM_LL=firmware/esp32/tests/atomics.ll firmware/rp2040/build.sh --release` assembles that LLVM IR
in place of a goat program. Tail calls that are not loops bounce through the trampoline (ADR 0042),
so they run in constant stack, up to 7 words of arguments.

With `--board`, a program may name only the `foreign` functions this firmware registers
(`goat_board::TABLE`); naming another, such as the turtle's `forward`, is a compile error.

### Critical section

WAMR's lock (taken on an atomic access to a shared memory) is a critical section: `goat_board`'s
`lock.rs` calls `critical_section::acquire`, and `rp2040-hal`'s `critical-section-impl` supplies it
with interrupts masked and hardware spinlock 31 held, so the other core is excluded too. The firmware
links exactly one implementation (`cortex-m`'s `critical-section-single-core` is off); the native
build's `__atomic_*` functions (`board/src/atomics.rs`) take the same section. Striping
objects across the other 31 spinlocks is later work (ADR 0048).

### Owner flashing checklist

Flashing needs the board and a USB cable, so the owner does it.

1. `firmware/rp2040/build.sh`, then hold BOOTSEL, press RESET, and copy
   `target/firmware/rp2040/goat_rp2040.uf2` to the `RPI-RP2` drive.
2. Open the USB serial console. Expect `goat: first run Ok(0)` and `Ok(0)` on every `cycle`, and
   the LED on GPIO 13 blinking.
3. Run `firmware/rp2040/build.sh examples/tasks_stress.goat` and flash it. Expect `900` and
   `Ok(0)` every cycle (the task and channel code runs at `spawn` and frees everything it makes).
4. Run a program whose task waits (`talk = channel(); talk.receive()`). Expect the program to stop with
   "tasks can't wait for messages on this device yet".
5. Confirm the build links exactly one critical section: `arm-none-eabi-nm
   target/firmware/rp2040/goat_rp2040.elf | grep -c _critical_section_1_0_release` prints `1`
   (the acquire half is inlined away under LTO, so the release symbol is the one to count).

### Owner flashing checklist: native build

CI links the native image but runs nothing on the RP2040, so these steps are the only run-level
evidence. Do them in order.

1. `cargo build -p goat_cli`, then `firmware/rp2040/build.sh --release`. It prints the section
   sizes and `built .../goat_rp2040_release.uf2`. Hold BOOTSEL, press RESET, and copy the file to the
   `RPI-RP2` drive.
2. Open the USB serial console (it waits up to 8 s for a terminal). Expect, in order:

       goat: native, heap 163840 bytes
       goat: first run Ok(0)
       goat: heap used N of 163840; cycle 0 Ok(0), c-stack peak N bytes

   and the LED on GPIO 13 blinking, with one `heap used ... cycle K Ok(0)` line every 2 s after.
   `Ok(0)` on every cycle means the program finished and no allocation is left alive.
3. `firmware/rp2040/build.sh --release examples/tasks_stress.goat`, flash it. Expect `900` and
   `Ok(0)` every cycle.
4. `PROGRAM_LL=firmware/esp32/tests/atomics.ll firmware/rp2040/build.sh --release`, flash it. Expect
   the numbers `3 3 2 1 0`, `10 7`, `0 1` (one per line, as `atomics.ll` documents) and `Ok(0)`. This
   runs every `__atomic_*` function the board provides over the critical section.
5. A tail-call program (`examples/blink_feather.goat`'s loop is not one; use
   `bounce = program(f, n) do if n < 1 then 0 else f(n - 1) done done` /
   `go = program(n) do bounce(program(m) do go(m) done, n) done` / `go(100000)`): expect `Ok(0)`
   and a c-stack peak that does not grow with the count, because the trampoline runs it in constant
   stack.
6. Confirm one critical section: the `_critical_section_1_0_release` count from step 5 above prints
   `1`, and `arm-none-eabi-objdump -d target/firmware/rp2040/goat_rp2040_release.elf` shows
   `0xd000017c` (hardware spinlock 31) inside `__atomic_fetch_sub_4`.

## Events

A program with `init`, `update` and `draw` runs on the board's events (ADR 0052):
`Tick` from timer alarm 0, `ButtonPressed` from a button between GPIO9 and
ground, and `Missed` when `update` falls behind. The loop polls rather than
sleeps, because the USB serial port is polled. It builds, and has not run: no
event has been seen on hardware.

## What the firmware prints

Over the USB serial console (USB CDC ignores the baud rate), after waiting up to
8 s for a terminal to attach:

    goat: rp2040 boot, module N bytes, pool 163840 bytes
    goat: pool used init=.. load=.. instance+env=.. highmark=.. of ..
    goat: first run Ok(0) (operand stack 4096 bytes), c-stack peak N bytes
    goat: blinking                      (from the goat program, each cycle)
    goat: cycle K Ok(0) pool-highmark=.. c-stack-peak=..

`Ok(0)` is `goat_live_allocs()` after the run. The pool numbers come from
`wasm_runtime_get_mem_alloc_info`, and the C stack is painted at boot and
scanned for its low-water mark.

## Measured on an Adafruit Feather RP2040, 2026-12-05

The Rust firmware with a 2-page module (`--board rp2040`) and a 4 KiB operand
stack; the program ran every cycle with `live=0`:

| | bytes |
|---|---|
| pool used after init / load / instance+env | 256 / 3784 / 140184 |
| pool highmark | 140200 of 163840 (about 23 KB spare) |
| C stack peak | 3532 of 91292 (the RAM above the statics) |

The module's linear memory is allocated from the pool (`firmware/platform/platform.c`
routes `os_mmap` to WAMR's heap), so the pool is the whole budget. Two pages is
the preset (`EmbeddedLimits::RP2040`): three would need about 208 KB. The C stack
has a 26x margin, so it needs no enlarging. The call depth stays 256 because calls
wait on the interpreter's operand stack, not the C stack.

The report repeats every cycle, so a terminal that attaches mid-line still sees
it whole on the next one.

## Layout

- `board/` (`goat_board`): the import table, the `Board` trait, and the raw
  WAMR natives behind the `wamr` feature.
- `build.rs`: compiles WAMR from `firmware/wamr-sources.txt` and
  `firmware/platform` with the flags of `firmware/build.sh` (the floor check in
  `wamr/csrc/floor.c` stays), links newlib, and embeds `GOAT_WASM`.
- `src/libc_stubs.rs`: the system calls newlib links against, none of which run.
- `firmware/runtime_init.c`: initialises the runtime, because `RuntimeInitArgs`
  is a C struct with a union.
