# Flashing an ESP32-C3 from a web page (prototype)

Not part of the shipped editor. The page compiles a board program in the
browser, writes the `loader` firmware and the module to flash over the ROM
serial protocol with WebSerial, and restarts the chip. The firmware reads the
module from 0x200000 (`firmware/esp32/src/stored.rs`).

    (cd web && npm ci)
    web/flash/build.sh [LED_PIN] [jtag|uart]   # assembles web/flash/site
    node --test web/flash/flash.test.ts
    web/flash/build.sh 2 uart && node web/flash/e2e.ts

`e2e.ts` runs the page in headless Chrome with `navigator.serial` replaced by a
bridge to Espressif's QEMU in ROM download mode, then boots the flash it wrote.
It does not cover WebSerial itself or the DTR/RTS reset sequences.
