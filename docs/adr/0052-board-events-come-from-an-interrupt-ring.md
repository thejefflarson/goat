# ADR 0052 — A board's events come from an interrupt ring

- Status: accepted (2026-12-29)
- Amends [ADR 0029](0029-embedded-bring-up-boards-and-ci-gate.md) decision 2: an interactive
  program runs on a board, and a board has a host vocabulary. Hardware is still reached through
  `foreign`.
- Context: `docs/plan.md` Phase 9.5 ("Event loop") and Phase 12, ADR 0015 (`init`, `update`,
  `draw`), ADR 0020 (host vocabularies), ADR 0042 (native and WAMR boards), ADR 0049 (goat does
  not limit a user's program).

## Decision

1. **The contract is the other hosts' contract.** A board program defines `init`, `update` and
   `draw`, and is subscribed to the events `update`'s `match` names. A board has no picture, so
   its vocabulary has no shapes and `draw` returns `[]`. The checker's contract is unchanged,
   which is why `draw` is still required.
2. **The vocabulary** is `Tick(Float)`, `ButtonPressed(Int)` and `Missed(Int)`.
   - `Tick` carries the milliseconds since the previous one, held to the range every host uses
     (`goat_abi::pacing`). The timer fires every 16 ms.
   - `ButtonPressed` carries the milliseconds since boot, which wrap after 24.8 days.
   - `Missed` carries how many records the ring dropped.
3. **goat never runs in an interrupt.** A handler pushes `{kind, timestamp, value}` into a ring
   and returns. The main loop sleeps while the ring is empty, gives every record that was there
   when it woke to `update`, then calls `draw` once. A record pushed meanwhile waits for the next
   batch, so `draw` runs however fast the events come.
4. **The ring** (`board/src/ring.rs`) is 64 slots holding 63 records, one producer and one
   consumer, built from atomic loads, stores and fences because RV32IMC and thumbv6m have no
   compare-and-swap. A full ring drops its oldest record. One producer means every handler that
   pushes runs at the same interrupt priority.
5. **The button** is between GPIO9 and ground, pulled up. A handler runs on both edges, clears
   the interrupt and then reads the pin. A press counts at an edge that ends at least 20 ms
   without edges, if the pin was last read high. The level read at that edge does not decide,
   because a contact may have bounced back up before the read. So a bounce on release, after a
   hold of any length, is not a press. While a program listens for the button, `gpio.write`
   leaves the pin alone.
6. **The vocabulary is chosen by the board, not guessed.** `goat build --board` and
   `goat check --board` use it. Without `--board`, a program's vocabulary is found as before, so
   a board event is refused. A run-once board program keeps the turtle declarations it had.
7. **A board does not reload**, so the embedded profile emits no reload functions.
8. **A native build exports a table**, `goat_board_app`, in place of `goat_main`. The firmware's
   build script looks for the symbol to pick how to run the object.
9. **The RP2040 polls rather than sleeps**, because its USB serial port is polled.

## Consequences

- QEMU 9.2.2's model of the ESP32-C3 interrupt matrix has no interrupt status registers and no
  edge interrupts, so esp-hal's handler dispatch cannot run there. The firmware's `rehearsal`
  feature binds the timer to a CPU interrupt directly and pushes scripted presses from it. CI
  therefore runs the ring, the loop, the program and the timer, but not esp-hal's dispatch, the
  GPIO interrupt or the debounce on a pin.
- Nothing here has run on a board.
- There is no sensor event, and the record's `value` is unused until one needs it.
- The web editor and the Apple apps do not know the board vocabulary.
