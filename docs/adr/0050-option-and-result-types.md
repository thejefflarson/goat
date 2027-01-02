# ADR 0050 — Errors are values: Rust's `Option` and `Result`, and a stop when the program is wrong

- Status: accepted (2026-12-21); `Option`, `Result` and the must-handle rule are built, a task's
  handle answers a `Result`, and a task's failure is contained on every host but a board, which
  still stops. `?` is built as
  [ADR 0051](0051-question-mark-is-rewritten-to-match.md) records. The brief is
  [docs/ideas/option-and-result.md](../ideas/option-and-result.md).
- Context: ADR 0016 (declared tags), ADR 0023 (`trap`), ADR 0031 (dot calls), ADR 0048 (tasks).
  Amends all but 0031 as each part lands.

## Context

Prelude lookups such as `item` and `first` call `trap`, which stops the program and can't be caught. A
failed task's trap comes out of `receive()` and `try_receive()`, so no program can survive one.
Programs can already declare option and result types, but the prelude offers neither under a common name,
and a dropped answer is silent.

## Decision

goat takes Rust's error model and departs from it only for a reason that is goat's own.

1. **The rule.** If the answer may simply not be there, answer an option. If something went wrong and
   there is a reason to tell, answer a result. If the program itself is wrong or can't go on, stop.
2. **The types.** The prelude has `tag Option = None | Some(_)`, which replaces `Lookup`, `Missing` and
   `Found`, and `tag Result = Ok(_) | Err(_)`.
3. **Lookups.** `item`, `first`, `rest`, `biggest`, `smallest` and `char_at` answer an option. `byte_at`
   and `byte_slice` stop on a bad position, for good: an option there made a byte loop run about three
   times the instructions.
4. **Helpers are plain functions.** `unwrap_or`, `expect`, `and_then` and `ok_or` take an option;
   `unwrap` and `to_option` take a result. `expect` and `unwrap` stop with text the program computes, so
   `trap` takes any text.
5. **A result must be handled.** The checker rejects a dropped value whose final type is the prelude's
   `Result`, or an option holding one. It reads types after inference, so order can't change the verdict.
   A name drops one on purpose: `ignored = job.receive()`. Dropping any other option is fine.
6. **Tasks.** `job.receive()` answers a result and `job.try_receive()` an option of one; an `Err` carries
   the message. A failed task whose handle nobody holds still stops the program. A channel's `receive()`
   stays plain, because its handle can always send, so "every sender is gone" is never true.
7. **What a task's failure contains.** A `trap`, a failed host call, an arithmetic stop and a list pattern
   that doesn't fit. Running out of memory, stack overflow, the user's Stop and a wait nobody can end
   still stop the program. On boards every failure does, until they can contain one.
8. **A program's tags win over the prelude's** throughout that program, and prelude functions keep their
   own. A program may declare its own `Empty` and `Link`, and list syntax still means the prelude's
   list. Host tags stay reserved. Naming both in one program waits for modules.
9. **`?`** comes a release later. It rewrites to `match` and answers from the nearest `program`, with the
   same error type on both sides.

There is no `try`/`catch`.

## Consequences

- The change breaks programs: `item(xs, 0) + 1` becomes a checker error that shows the fix. `print(item(xs, 1))`
  still runs and now prints `Some(9)`, which release notes must say first.
- `item(xs, 0).unwrap_or(0)` is not offered. Choosing a function by the receiver's type would make a verdict
  depend on statement order (ADR 0031).
- One name can't serve both types, so `expect` is for options and `unwrap` for results.
- The spawn handle's type changes in the calculus and the certificate checker, so that part needs proofs and
  Verus. The other parts need no new typing rule.
- A contained failure keeps the blocks its unfinished calls held until the program ends, since a
  stopped frame has no way to release them. The runtime's own blocks are not among them (see below). The thread
  ends and its instance is reused: natively a task's trap jumps back to where its thread called the
  program (`native/src/leave.c`), since generated code cannot be returned into or unwound.
- This is not runtime rescue. The author asks for the outcome with `receive()`; nothing restarts, retries,
  times out or is capped.

**Amendment (2027-01-02, #1591): a failed task keeps only what it held itself.**

`spawn` runs a task through a job, a closure over the task and its result cell. The job moves both
into its own frame and is released before it calls the task, so a task that fails while holding
nothing leaves nothing allocated. What the stopped calls hold, such as a list they were walking or the
text `trap` was given, is still kept.

A handle the task captured is therefore released when the task's own calls let go of it, and not
held by the job until the program ends. If that was the last handle of a failed task nobody received
from, that failure stops the program at that point, as it does for any other last holder.

