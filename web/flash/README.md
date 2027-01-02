# Flash an ESP32-C3 from a web page

Compiles a board program in the browser and puts it on an ESP32-C3 over Web Serial (ADR 0053).
It is run from a checkout; it is not part of the editor at goat.jeffl.es. It has not yet been
tried on a real board.

    web/flash/serve.sh          # builds, then serves http://localhost:8000/

Open that address in Chrome or Edge (or Firefox 151 or later). `serve.sh` needs Node 24 or
later, the `wasm32-unknown-unknown` and `riscv32imc-unknown-none-elf` Rust targets,
Espressif's `riscv32-esp-elf` toolchain and `espflash`, as `firmware/esp32/README.md` says.

Flash writes the firmware the first time, and after that only the program, unless the firmware
has changed. The console shows what the board prints; Disconnect frees the port for
`espflash monitor` and the like.

## Trying it on an ESP32-C3-DevKit-RUST-2

1. Plug the board into the computer with a data cable. Close any serial monitor.
2. Run `web/flash/serve.sh` and open http://localhost:8000/ in Chrome.
3. With "Say hello" chosen, click Flash and pick "USB JTAG/serial debug unit". Expect steps for
   the firmware and the program, then `hello from goat` in the console every two seconds or so.
4. Change the message and click Flash. It should take a few seconds, say the board already has
   the firmware, and print the new message.
5. Choose "Blink the red LED" and Flash: the red LED on GPIO 10 blinks. Then "Rainbow on the RGB
   LED": the other LED fades red, green, blue.
6. Choose "Count presses of the BOOT button", Flash, and press BOOT: the console should count.
7. Choose "A dictionary (a big program)" and Flash: it should run.
8. Unplug the board, plug it back in, and Flash again.
9. Press RESET while the console is open: the console should carry on.

If something fails, please report:

- the step number, and the page's status line and list of steps, word for word;
- what is in the Board console box (the line with `rst:` and `boot:` matters most);
- your browser and its version, your operating system, and the cable or hub used;
- the browser's developer console (View, Developer, JavaScript Console);
- whether holding BOOT, pressing RESET and letting go of BOOT before Flash changed anything.

## Tests

    (cd web && npm ci && node --test flash/*.test.ts)       # a fake board
    web/flash/build.sh uart && node web/flash/e2e.ts        # headless Chrome and QEMU

`e2e.ts` needs Chrome (`GOAT_CHROME`) and Espressif's QEMU (`idf_tools.py install
qemu-riscv32`). It replaces `navigator.serial` with a bridge to the emulator, so it does not
cover Chrome's serial ports, the USB device, or what a reset does to it.
