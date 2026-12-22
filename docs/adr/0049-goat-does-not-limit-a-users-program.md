# ADR 0049 — goat does not time out, restart or cap a user's program

- Status: accepted (2026-12-21)
- Supersedes: the watchdogs and wall-clock deadlines of
  [ADR 0021](0021-host-owned-preemption.md) §2, the drawing caps of
  [ADR 0014](0014-turtle-prelude-builtins-and-command-cap.md) and
  [ADR 0015](0015-host-owned-event-loop-contract.md) §3, and the 256-task limit of
  [ADR 0048](0048-concurrency-primitives-on-platform-threads.md). ADR 0021's first
  decision, that goat emits no fuel, stands.

## Context

The hosts each bounded a user's program: a second for a frame and ten for setup or a
run-once program, five seconds a call for a window under `goat run`, a `--timeout`
flag, restarts after a stuck frame, 256 tasks, and caps on turtle commands, lines and
shapes. Each had its own message, clock and policy code.

The owner decided that people are responsible for their own programs, children
included. Limits belong to the operating system or the browser.

## Decision

1. **No host times a user's program, restarts it, or caps what it does.** A program
   that loops runs until the person stops it. A program that spawns or draws without
   end runs until the system refuses it.
2. **Stop, reload and closing a window still end a spinning program,** because the
   user asked. Each host keeps the means and drops the clock:
   - the browser terminates the program's workers;
   - the Apple app interrupts the call through wasmtime's epoch, which only a request
     from the user advances;
   - a native window ends its process, and `goat run` ends on `Ctrl-C`.
3. **A reload waits a moment, then starts over.** A reload of a healthy program swaps
   the code and keeps the model. A call still running a second after the reload was
   asked for cannot take it, so the host ends that call and starts the new program
   from `init`. In the browser the second runs until the worker says it heard the
   reload, not until the reload finishes. Nothing but a reload starts this clock.
4. **What cannot continue is still an ordinary program error:** out of memory, stack
   overflow, division by zero, a message nobody can send, and a thread or worker the
   system refuses to start.
5. **Our own programs keep time budgets.** The highlighter, formatter, theme and
   document programs are goat's code, so a host stops one that hangs and, in the
   browser, starts it again a few times.
6. **The compiler's "program too complex" limits stand.** They bound compilation, not
   a running program.

## Consequences

- A page that runs goat on its own thread, as an embedding does where the page is not
  cross-origin isolated, hangs with a program that never returns.
- A native window whose program spins stops drawing and answering input until it is
  closed. A headless run has to be killed.
- A host that unloads a native program waits for its tasks, so one spinning in pure compute
  holds the teardown until the process ends.
- A library host that wants a bound adds its own: `Interrupted` ends a call when the
  host asks, and `with_timeout` gives each call a budget.
- A frame is still at most 16 MiB (`goat_abi::frame::LIMIT`). That keeps the code
  generators' 32-bit size arithmetic from overflowing; it is not a policy.
- The heap limits of the Apple app and the native runtime stand, as the point at which
  a program is out of memory.
