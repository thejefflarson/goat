# goat on the Adafruit Feather RP2040

A Rust firmware that runs a compiled goat module under WAMR's fast interpreter
(tail calls and bulk memory on, ADR 0019) and blinks the Feather's red LED on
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

## Measured on the board (2026-12-05, first flash of the C firmware)

With a one-page module and the program running every cycle with `live=0`:

| | bytes |
|---|---|
| pool highmark, one 64 KiB page | 70536 (65536 linear memory + about 5 KB runtime) |
| C stack peak | about 2232 |

`EmbeddedLimits::RP2040` is two pages (128 KiB) on that basis: about 136 KB of
pool, against 160 KiB of pool here and roughly 80 KB of stack space above the
static data. The C stack needs about 2.2 KB, so the headroom is large; the pool
is the constraint, and two pages leave 24 KiB of it spare. The two-page figure
is extrapolated from the one-page run (the linear memory is one allocation of a
known size); the Rust firmware reports it directly on its first flash.

## Layout

- `board/` (`goat_board`): the import table, the `Board` trait, and the raw
  WAMR natives behind the `wamr` feature.
- `build.rs`: compiles WAMR from `firmware/wamr-sources.txt` and
  `firmware/platform` with the flags of `firmware/build.sh` (the floor check in
  `wamr/csrc/floor.c` stays), links newlib, and embeds `GOAT_WASM`.
- `src/libc_stubs.rs`: the system calls newlib links against, none of which run.
- `firmware/runtime_init.c`: initialises the runtime, because `RuntimeInitArgs`
  is a C struct with a union.
