# goat on the ESP32-C3 and ESP32-C6

One ESP-IDF project serves both chips (ADR 0019 E2, ADR 0029). It runs WAMR's
fast interpreter with tail calls and bulk memory on, registers the `goat`,
`gpio`, `timer` and `serial` natives the recording host in `wamr/tests/blink.rs`
declares, loads the `.wasm` that `goat build --target embedded --board c3|c6`
produced, calls `goat_entry`, and prints `goat_live_allocs` and the heap on the
serial console.

## Status

| | Builds | Runs |
|---|---|---|
| ESP32-C3 | yes (ESP-IDF 5.5.6) | under Espressif's QEMU only; no board has run it yet |
| ESP32-C6 | yes (ESP-IDF 5.5.6) | not yet; needs a board |

## Toolchain

ESP-IDF 5.5.6, cloned and installed with `./install.sh esp32c3,esp32c6` under
`~/esp/esp-idf-v5.5.6`, with tools in `~/.espressif`. Its Python environment must
come from a regular CPython 3.9 to 3.12; a free-threaded 3.13 build cannot
install IDF's pinned `cryptography`. For the emulator also run
`python tools/idf_tools.py install qemu-riscv32`.

## Build, emulate, flash

```
. ~/esp/esp-idf-v5.5.6/export.sh
cargo build --release -p goat_cli
firmware/esp32/build.sh c3 [LED_PIN]      # or c6
firmware/esp32/qemu.sh                     # c3 only
idf.py -C firmware/esp32 -B firmware/esp32/build/esp32c3/idf -p PORT flash monitor
```

`build.sh` copies `examples/blink.goat` with its pin 2 replaced by `LED_PIN`, so
pass the board's LED pin. An addressable RGB LED (the WS2812 on many C3 and C6
boards) is not a plain GPIO and does not blink this way. The serial lines
`goat-fw: ...` and `blinking` are the evidence that works on any board.

Output goes to both the UART and the USB-Serial-JTAG console.

## Why the sources are not Espressif's WAMR component

The component builds the copy in `wamr/vendor`, the one every host test runs,
with the platform layer from `firmware/platform`. That keeps one pinned runtime
and the feature floor check (`wamr/csrc/floor.c`) in force. The source list
mirrors `wamr/build.rs` and `firmware/build.sh`. Natives are raw (WAMR passes
argument slots; no `invokeNative`), because the portable `invokeNative_general.c`
passes arguments to a typed native in the wrong registers on RISC-V.

## Memory

The module's linear memory is one contiguous block, so the preset is limited by
ESP-IDF's largest free block, not by free bytes. Measured under QEMU's ESP32-C3
(IDF 5.5.6, defaults here):

| | bytes |
|---|---|
| free at boot | 327080 |
| largest free block at boot | 188416 (184 KiB) |
| free after instantiating a 2-page module + 32 KiB stack | 190236 |
| lowest free during the run | 155400 |

A 4-page (256 KiB) module fails to instantiate with `allocate linear memory
failed`, and 3 pages (192 KiB) cannot fit in 184 KiB, so `EmbeddedLimits::C3` is 2
pages. Every boot prints these numbers, so the first real board replaces the
provisional ones. The C6 keeps 4 pages until a board reports.
