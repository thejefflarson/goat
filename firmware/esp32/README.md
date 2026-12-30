# goat on the ESP32-C3 and ESP32-C6

A Rust firmware on `esp-hal` (no ESP-IDF) that runs a compiled goat module under
WAMR's fast interpreter (tail calls and bulk memory on, ADR 0019). Like the
RP2040 firmware it is a `goat_board` board: the natives and the main loop are in
`board/`, and this crate supplies the chip (`Board`: gpio through `AnyPin`,
`Delay`, `Instant`, and `esp-println` for the console). One crate serves both
chips through the `c3` and `c6` features; the C3 is RV32IMC, the C6 RV32IMAC.

| | Builds | Runs |
|---|---|---|
| ESP32-C3 | yes | under Espressif's QEMU (`qemu.sh`) and on an ESP32-C3-DevKit-RUST-2 |
| ESP32-C6 | yes | not yet; QEMU has no C6 machine, so it needs a board |

## Build

Needs the `riscv32imc-unknown-none-elf` and `riscv32imac-unknown-none-elf` Rust
targets, Espressif's `riscv32-esp-elf` toolchain (it compiles WAMR and supplies
newlib; `build.sh` finds it under `~/.espressif/tools`), `espflash` (the merged
image, with its bootloader), and a built CLI (`cargo build -p goat_cli`):

    firmware/esp32/build.sh c3|c6 [LED_PIN] [jtag|uart]
    firmware/esp32/qemu.sh                        # c3 only
    LOADER=1 firmware/esp32/build.sh c3           # no program: web/flash stores one

`build.sh` copies `examples/blink.goat` with its pin 2 replaced by `LED_PIN`, so
pass the board's LED pin. An addressable RGB LED (the WS2812 on many C3 and C6
devkits) is not a plain GPIO and does not blink this way; the serial lines are
the evidence that works on any board. The console is USB-Serial-JTAG (the board's
USB port) by default; `qemu.sh` builds with `uart`, which QEMU emulates.
Flash `target/firmware/esp32c3/goat_esp32.bin` with `espflash write-bin 0x0`.

## Evidence (ESP32-C3 under QEMU 9.2.2)

    goat: boot, module 1043 bytes, pool 286720 bytes
    goat: blinking
    goat: module 1043 bytes, pool used init=440 load=4080 instance+env=140520 highmark=140536 of 286720
    goat: first run Ok(0) (operand stack 4096 bytes); cycle 0 Ok(0), c-stack peak 2188 bytes

`Ok(0)` is `goat_live_allocs()`. The C3 preset is a 2-page (128 KiB) module
(ADR 0029), which leaves the rest of the 280 KiB pool for loading a larger one.
The loader rewrites a copy of the module, kept in the RAM the bootloader hands
back, so it takes neither stack nor pool. Under QEMU the largest module that ran
was 42 KB; a bigger one stops with `goat: load failed` or `goat: instantiate
failed` when the pool runs out. One over 66,320 bytes on the C3 (65,536 on the
C6) fails the link: `section '.dram2_uninit' will not fit in region 'dram2_seg'`.

## The loader, for flashing from a web page

`LOADER=1` builds `goat_esp32_loader.bin`, the interpreter firmware with no program in it. It
runs whatever module is stored at 0x200000 (`src/stored.rs`), and with none, or a damaged one,
says so on the console. `web/flash/serve.sh` serves a page that writes both from Chrome
(ADR 0053, `web/flash/README.md`).

## Release build: machine code, no interpreter

`firmware/esp32/build.sh --release c3|c6` compiles the program with `goat build
--target embedded --board c3|c6` into a RISC-V object and links it with
`goat_board::native` (the `native` feature, `--no-default-features`), producing
`goat_esp32_release.bin`. There is no WAMR and no module: the image for blink is
115 KB, of which the program is about 1 KB. It needs `llc` with the RISC-V target
(`rustup component add llvm-tools`). The development build above is unchanged: its
wasm module is part of the image, so a new program means flashing again (#119).

    firmware/esp32/qemu.sh --release              # c3 only

    goat: native, heap 229376 bytes
    goat: blinking
    goat: first run Ok(0)
    goat: heap used 0 of 229376; cycle 0 Ok(0), c-stack peak 1052 bytes

`Ok(0)` is the live allocations the run left. The heap is a 224 KiB static array
and the link fails if the stack left is under 64 KiB, which the call-depth bound
of 1024 can fill (a 900-deep recursion peaked at 15 KB under QEMU). A program
with a trap prints `goat: trap: ...` every second. `PROGRAM=file.goat` builds
another program in place of `examples/blink.goat`. The program's own output
starts without `goat:`, so `qemu.sh` shows only its report lines; read the raw
console to see it.

### Tail calls on the C3

LLVM's RISC-V backend has no `tailcc`, so a tail call that is not a loop (through a closure, say)
runs through the trampoline of ADR 0042: it leaves its target and arguments in the instance and
returns to the call site that is waiting, so a chain of them runs in constant stack. A tail call
carrying more than 7 words (the closure counts as one) is an ordinary call instead, and a chain
of those traps at the call-depth bound.
`tests/tail_deep.goat` makes one 100000 deep and prints `blinking deep ok`; `qemu.sh` shows
`goat:` lines only, and the program's lines carry that prefix here:

    PROGRAM=firmware/esp32/tests/tail_deep.goat firmware/esp32/qemu.sh --release

### Atomic operations on the C3

RV32IMC has no atomic instructions, so `llc` lowers an `atomicrmw`, `cmpxchg` or atomic load or
store to an `__atomic_*_4` call. `goat_board` provides them over `critical-section` (the `native`
feature turns on `atomic-libcalls`; the C6 has the A extension and calls none). `tests/atomics.ll`
is IR that uses every one of them, and links without the feature only if they exist:

    PROGRAM_LL=firmware/esp32/tests/atomics.ll firmware/esp32/qemu.sh --release

    atomics: 3 3 2 1 0 10 7 0 1

### Tasks and the critical section

A board runs each spawned task to the end at `spawn` (ADR 0048), and a task that would wait for
a message traps with "tasks can't wait for messages on this device yet". WAMR's lock (taken on an
atomic access to a shared memory) is esp-hal's critical section, reached through `goat_board`'s
`lock.rs` from `firmware/platform/platform.c`. The `firmware-qemu` CI job runs, on the C3 under
QEMU, `blink`, `examples/tasks_stress.goat` (it prints 900) and `tests/atomics.wasm` (WAMR), each to
`goat: first run Ok(0)`. Locally:

    PROGRAM=examples/tasks_stress.goat PROGRAM_PRINTS=900 firmware/esp32/qemu.sh --release
    PROGRAM_WASM=firmware/esp32/tests/atomics.wasm firmware/esp32/qemu.sh

### Owner flashing checklist (ESP32-C3 and ESP32-C6)

Flashing needs a real board and a USB port, so the owner does it. Build with `jtag` (the default
console), pass the board's LED pin, and read the console after each step (`espflash monitor`).

1. `firmware/esp32/build.sh --release c3 10 jtag` (or `c6 <pin> jtag`). Flash
   `target/firmware/esp32c3/goat_esp32_release.bin` (`esp32c6` for the C6) with
   `espflash write-bin 0x0`, then reset. Expect `goat: native, heap ...`,
   `goat: first run Ok(0)` and `Ok(0)` on every `cycle`: no allocation left alive.
2. Repeat with `PROGRAM=examples/tasks_stress.goat`. Expect `900` and `Ok(0)` every cycle.
3. Repeat with a program whose task waits, `talk = channel(); talk.receive()`. Expect
   `goat: trap: tasks can't wait for messages on this device yet` every second.
4. Build the interpreter image (`firmware/esp32/build.sh c3 10 jtag`, no `--release`), flash it,
   and expect `goat: first run Ok(0)` and `Ok(0)` every cycle. Then with
   `PROGRAM_WASM=firmware/esp32/tests/atomics.wasm` expect `atomics: 3 3 2 1 0 5 13 4 7 7 7 9`
   (one number per line), which takes WAMR's lock through the critical section.
5. On the C6 only, also confirm step 1 prints no `__atomic_*` link error at build time: the C6
   has the A extension and uses `amo*` instructions, which no QEMU machine has run.

## LED strips

A program drives WS2812 ("NeoPixel") lights with two calls (ADR 0029):

    paint = foreign "strip" "set" (Int, Int, Int, Int) -> Unit   # index, red, green, blue
    shine = foreign "strip" "show" (Int) -> Unit                 # pin

`paint` colours one light of a frame, counting from 0, and nothing lights up until `shine` sends
the frame to a pin. Red, green and blue run from 0 to 255. A frame holds 64 lights, which covers
an 8 by 8 panel or a metre of 60; lights past the 64th keep what they showed. A `shine` uses 6 KB
of stack while it sends. An index from 64 up, a colour outside 0 to 255, or a pin that
`gpio.write` would refuse changes nothing. The frame is shared, so two strips are painted and
shown one after the other. A pin that `shine` last used ignores `gpio.write`. The RMT peripheral
times the pulses (about 2 ms a `shine`). Only the C3 has a strip: `--board c6` and
`--board rp2040` refuse a program that names one.

Wiring: the strip's DIN to the GPIO, its ground to the board's ground, and its power to 5 V.
A few lights at low brightness can run from the board's 5 V pin; each light can draw about 60 mA
at full white, so a longer strip needs its own 5 V supply, sharing ground. The C3 drives 3.3 V,
which many strips powered at 5 V accept; if yours flickers, add a level shifter (74AHCT125).
The DevKit-RUST-2 has its own WS2812 on GPIO 2, so it needs no wiring: the schematic Rev 2.0
(below) shows D9 with DIN on IO2 and power from 3.3 V, and Espressif's user guide reads
"Addressable RGB LED, driven by GPIO2"
(https://docs.espressif.com/projects/esp-dev-kits/en/latest/esp32c3/esp32-c3-devkit-rust-2/user_guide.html).
It is a second light, apart from the red one on GPIO 10.

`examples/board/rainbow.goat` fades that light round a rainbow, about 5 seconds a turn:

    PROGRAM="$PWD/examples/board/rainbow.goat" firmware/esp32/build.sh --release c3 10 jtag
    espflash write-bin 0x0 target/firmware/esp32c3/goat_esp32_release.bin
    espflash monitor

QEMU does not model the RMT peripheral, so a program stops at its first `shine` there;
`tests/strip.goat` checks only that the calls reach the board. Nothing here has been seen on a
real light. To check it on a DevKit-RUST-2:

1. Build, flash and monitor as above. The RGB LED (not the red one) should fade red, green, blue and back to red.
2. The order matters: it starts at red. If it starts at green, the light takes another byte order.
3. The console should print `goat: first run Ok(0)`, then a `cycle` line about every 7 seconds,
   and no `goat: strip:` line.
4. Drop `--release` to check the interpreter build the same way.

## Events

A program with `init`, `update` and `draw` runs on the board's events (ADR 0052):
`Tick` from timer group 0, `ButtonPressed` from a button between GPIO9 (the boot
button on the C3 and C6 devkits) and ground, and `Missed` when `update` falls
behind. `examples/board/button_counter.goat` uses all three; check it with
`goat check --board c3`.

With `--board`, a program may name only the `foreign` functions this firmware registers
(`goat_board::TABLE`); naming another, such as the turtle's `forward`, is a compile error.

QEMU 9.2.2 does not model the interrupt status registers esp-hal dispatches
through, or edge interrupts, so `REHEARSAL=1` builds a test firmware that takes
the timer interrupt directly and pushes scripted presses from it:

    REHEARSAL=1 PROGRAM="$PWD/examples/board/button_counter.goat" \
      PROGRAM_PRINTS='ten ticks;pressed;missed' firmware/esp32/qemu.sh --release

That runs the ring, the loop and the program, not esp-hal's dispatch, the GPIO
interrupt or the debounce on a pin. No event has been seen on hardware.

## Why the sources are not Espressif's WAMR component

The same WAMR as every other board (`wamr/vendor`, `firmware/wamr-sources.txt`,
`firmware/platform`) is compiled by `firmware/wamr-build`, so there is one pinned
runtime and the feature floor in `wamr/csrc/floor.c` is in force. Natives are raw
(WAMR passes argument slots; no `invokeNative`), because the portable
`invokeNative_general.c` passes arguments to a typed native in the wrong
registers on RISC-V.

## Bring-up board: ESP32-C3-DevKit-RUST-2

Chip rev v1.1, 4 MB flash, native USB-Serial-JTAG (no bridge chip). Pinout from
the schematic Rev 2.0 (https://dl.espressif.com/public/esp32-c3-devkit-rust-2-schematic.pdf):

| Function | GPIO |
|---|---|
| User LED D2 (red, active high via 470 ohm) | 10 |
| WS2812 RGB LED (not a plain GPIO) | 2 |
| I2C SCL / SDA | 8 / 7 |
| BOOT button | 9 |
| USB D- / D+ | 18 / 19 |

Build with `firmware/esp32/build.sh c3 10 jtag`. `gpio.write` refuses the SPI
flash, VDD_SPI and USB pins, since driving them hangs the chip or drops the
console: c3 11-19 (ESP32-C3 datasheet v2.5, sections 2.3.3 and 2.6) and c6 12, 13
and 24-30 (ESP32-C6 datasheet v1.6, Table 2-4 and Table 2-16 in section 2.6;
https://www.espressif.com/sites/default/files/documentation/esp32-c6_datasheet_en.pdf).
Each boot stage prints a `goat: stage ...` line (after `goat: pre-init`
and `goat: hello`), so the last line seen is where a hang stopped. The link
fails if the stack left after the static WAMR pool is under 16 KiB (the c3
leaves about 22 KiB with the 280 KiB pool).

`build.sh c3 10 jtag probe-a` and `probe-b` build bring-up images that run no
WAMR (`src/probe.rs`): the LED on GPIO10 lights before `esp_hal::init`, then
blinks every 500 ms while `goat: probe N` prints. `probe-b` also carries the
280 KiB pool, so its memory layout matches the real image.

`esp_hal::init` arms a hardware watchpoint on `__stack_chk_guard`, which sits 60
bytes above the bottom of the stack. The stack-peak painter starts above that
word; painting it raises an exception on silicon (QEMU has no watchpoints, so it
passed there). The panic handler in `main.rs` reprints the panic every second,
because a panic in the first milliseconds fires before a USB host has attached.

## Evidence (ESP32-C3-DevKit-RUST-2, chip rev v1.1, 2026-12-06)

    goat: module 1029 bytes, pool used init=256 load=3784 instance+env=271256 highmark=271272 of 286720
    goat: first run Ok(0) (operand stack 4096 bytes); cycle 0 Ok(0), c-stack peak 2072 bytes

The 4-page module peaks at 271,272 of the 286,720-byte pool (15 KB to spare),
`goat_live_allocs` is 0 every cycle, and the C stack peaks at 2,072 of 23,888
bytes. The preset was 4 pages then; it is 2 pages now (ADR 0029), which no board has
run.

The `probe-a`, `probe-b`, `probe-c` and `probe-led` images are kept as a bring-up
tool: they bisect a silent board without WAMR (a), with the pool (b), with WAMR
linked but not run (c), and the full firmware with the LED lit first (led). They
cost a few feature flags and one small file.
