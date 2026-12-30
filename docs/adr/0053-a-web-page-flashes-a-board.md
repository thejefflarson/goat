# ADR 0053 — A web page flashes a board

- Status: accepted (2026-12-30), not yet tried on a real board. The page stays out of the
  editor until it has been.
- Context: putting a program on a board took a Rust toolchain, Espressif's compiler and
  `espflash`. A browser with Web Serial can speak the chip's ROM flashing protocol itself, and
  goat's compiler already runs in the browser.

## Decisions

1. **One firmware image, and the program beside it.** The `loader` feature of `firmware/esp32`
   builds the interpreter firmware with no program in it. The page compiles the program to a
   WebAssembly module and writes it to flash at 0x200000, past the end of the image: `GOTM`,
   the length and zlib's CRC-32 (each four bytes, little-endian), then the module. The layout
   is in `firmware/esp32/src/stored.rs` and `web/flash/region.ts`.
2. **Firmware and program update separately, by content.** Before writing either, the page asks
   the loader for the flash's MD5 and writes only what differs, then checks the MD5 again. A new
   program rewrites only the program. A page built from newer sources carries newer firmware,
   which it writes without being asked, so the compiler and the natives it targets stay in step.
   `espflash write-bin` of any other image at 0 replaces the loader, and the next flash from the
   page puts it back.
3. **No program runs in its place.** With none stored, or one whose length or CRC is wrong (a
   write cut short leaves this), the firmware says so on the console every two seconds and runs
   nothing. A cut-short firmware write leaves a chip that does not boot; its ROM download mode
   is in mask ROM, so the BOOT and RESET buttons and another flash recover it.
4. **The loader holds one copy of the module.** It reads the module from flash straight into the
   RAM the bootloader hands back (`dram2_seg`), where the loader rewrites it, so a program may
   be up to 64 KiB, more than the pool can load. What runs is what the built-in image runs:
   under QEMU 9.2.2 the largest generated module is 45,571 bytes both ways. The page refuses
   only a module over 64 KiB; past the pool the board prints `load failed` or `instantiate
   failed`, which the page reports as too big for this board.
5. **The board rule is the CLI's.** The page's compiler checks against the functions of
   `goat_board::TABLE` for the C3, built by `goat_interface::board::functions`, which `goat
   build --board` uses too. It is a `board` feature of `goat_web` that the editor's build does
   not turn on.
6. **The ROM loader, no stub.** esptool uploads a "stub" program into RAM for speed and
   features. The page does not: the ROM loader writes flash and computes MD5 on the C3, and the
   page stays small and free of vendored binaries. The C3 DevKit's own USB ignores the baud
   rate, so there is no rate to raise.
7. **Resets as esptool does them.** Over the chip's USB-Serial-JTAG the page runs esptool's
   `usb_jtag_bootloader_reset`, else its classic DTR/RTS sequence, and restarts with its hard
   reset. A port that drops and re-enumerates is reopened from the ports the page was granted.
   Over USB-Serial-JTAG the page turns off the RTC and super watchdogs before writing, because
   download mode leaves them armed (esptool `disable_watchdogs`). The board's console is read
   on the same port. Sources are cited in `web/flash/flasher.ts`.
8. **Run from a checkout.** `web/flash/serve.sh` builds and serves the page on localhost. The
   editor's image excludes `web/flash` from its build context.
9. **ESP32-C3 only.** The page refuses any other chip by its ID. The loader also builds for the
   C6, which nothing has run.

## Evidence

`web/flash/e2e.ts` (the `firmware-qemu` CI job) drives the page in headless Chrome with its
serial port bridged to Espressif's QEMU, whose ROM download mode answers the protocol: a blank
chip, a second program with the port dropping at the reset, a program over 30 KB, both kinds of
"too big", a damaged and an erased program. QEMU has no USB-Serial-JTAG controller, so no test
covers the real port across a reset, the watchdogs, or Chrome's own Web Serial.
