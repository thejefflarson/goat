# goat on the Adafruit Feather RP2040

A pico-sdk project that runs a compiled goat module under WAMR's fast
interpreter (tail calls and bulk memory on, ADR 0019) and blinks the Feather's
red LED on GPIO 13. The board is a host of the ADR 0015 contract: `gpio.write`,
`timer.delay`, `timer.millis` and `serial.print` are registered as raw natives in
`main.c`, with the same names and types as the recording host in
`wamr/tests/blink.rs`.

## Build

Needs `arm-none-eabi-gcc`, cmake, a pico-sdk checkout with its `tinyusb`
submodule (`PICO_SDK_PATH`), and a built CLI (`cargo build -p goat_cli`).
If `pico-toolchain/` exists at the primary checkout root (gitignored, shared by all worktrees; override with `PICO_TOOLCHAIN`) the script uses the
toolchain and SDK inside it:

    firmware/rp2040/build.sh [program.goat]     # default examples/blink_feather.goat

The pins used for the first build:

| Tool | Version | Where |
|---|---|---|
| Arm GNU Toolchain (`arm-none-eabi-gcc`) | 14.3.Rel1, darwin-arm64, sha256 `30f4d08b219190a37cded6aa796f4549504902c53cfc3c7e044a8490b6eba1f7` | `<primary checkout>/pico-toolchain/arm/` |
| pico-sdk | 2.2.0 (+ tinyusb submodule) | `<primary checkout>/pico-toolchain/sdk/` |

Homebrew's `picotool` and `arm-none-eabi-gcc` do not install inside the agent
sandbox (brew's own `sandbox-exec` cannot nest), hence the pinned downloads.

The output is `target/firmware/rp2040/goat_rp2040.uf2`. Flash it by holding
BOOTSEL while pressing RESET (or double-tapping RESET), then copying the file to
the `RPI-RP2` drive.

## What the firmware prints

Over the USB serial console (USB CDC ignores the baud rate):

    goat: rp2040 boot, module N bytes
    goat: ram static=..., c-heap=..., pool=..., c-stack=...
    goat: pool used init=.. load=.. instance+env=.. highmark=.. of ..
    goat: first run ok live=0 (operand stack 4096 bytes), c-stack peak X of 4096
    goat: smallest operand stack that runs the program: N bytes
    goat: blinking                      (from the goat program, each cycle)
    goat: cycle K ok live=0 pool-highmark=.. c-stack-peak=..

`live=0` is `goat_live_allocs()` after the run. The pool numbers come from
`wasm_runtime_get_mem_alloc_info`, the C stack is painted at boot and scanned
for its low-water mark, and the operand-stack figure is the first power of two
under which the program still runs.

## Static footprint (measured from the linked ELF)

`blink_feather.goat` built with `--board rp2040`, pool of 160 KiB, MinSizeRel:

| | bytes |
|---|---|
| flash `.text` | 92092 |
| RAM `.data` + `.ram_vector_table` | 6952 |
| RAM `.bss` excluding the pool | 5424 |
| pool (WAMR heap, holds the 64 KiB linear memory) | 163840 |
| C stack (scratch Y, `PICO_STACK_SIZE`) | 4096 |
| module (1029 bytes) copied to RAM, in `.bss` above | 1029 |

Everything but the pool is about 12.4 KiB of the 256 KiB main bank, so the
pool can grow to roughly 240 KiB. Whether the RP2040 preset should move from one
64 KiB page to two depends on the on-device pool numbers above and has not
been decided; the preset in `goat_wasm` is unchanged and still a placeholder.

## Status

First light on the board is not recorded here: the Feather was not visible to
the build machine over USB when this project was written, so nothing has been
flashed. Fill in the measured numbers and the LED confirmation after the first
flash, and update ADR 0026 and ADR 0029 if the preset changes.
