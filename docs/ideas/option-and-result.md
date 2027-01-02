# Errors in goat: Rust's option and result types

Status: the owner approved this brief on 2026-12-21. The decisions are recorded in
[ADR 0050](../adr/0050-option-and-result-types.md).

The owner's direction, in order:

1. "errors are fine, but how do people handle them?"
2. "I feel like investing in good option and result types at this stage is the way to go."
3. "that way item can return an option"
4. "part of the power of rust is that these types are handled."
5. "option is fine to ignore, but I think result shouldn't be no?"
6. "it is more than fine if goat steals directly from rust on this one"

**IDEA.** goat takes Rust's error model: `Option` for "may not be there", `Result` for "went wrong, and here is why", and a stop for "the program is wrong". It differs from Rust only where goat has no type annotations, no methods on tags, or a kid would be worse off.

## Recommendation

Build Rust's model in five small steps, and ship them as one breaking release. Add `?` afterwards, in its own release.

- `tag Option = None | Some(_)` replaces `Lookup`, `Missing` and `Found`.
- `tag Result = Ok(_) | Err(_)` is new.
- `item`, `first`, `rest`, `biggest`, `smallest` and `char_at` answer an option. `byte_at` and `byte_slice` keep stopping, as Rust's `bytes[i]` and `&s[a..b]` do.
- Six plain functions:
  - on options: `unwrap_or`, `expect`, `and_then`, `ok_or`
  - on results: `unwrap`, `to_option`
- `job.receive()` answers a `Result`, as Rust's `join()` does.
- Dropping a `Result` is a checker error. Dropping an option is fine.
- A program's own tags win over the prelude's. Without this, Rust's names would take `None` and `Ok` away from kids.

## PROBLEM & CONTEXT

Prelude lookups call `trap`, which stops the program and can't be caught. A failed task's trap comes out of `receive()` and `try_receive()`, so a program can't survive it. User code can already declare both types today; the prelude doesn't use them.

## GOALS / NON-GOALS

- **Goals:**
  - A missing item can't be mistaken for a value.
  - A failure can't be dropped by accident.
  - A program can carry on after a task fails.
- **Non-goals:** try/catch, timeouts, restarts, retries, conversion between error types, error class hierarchies.

## ASSUMPTIONS CHALLENGED

| Assumption | Verdict |
|---|---|
| Today's language can express both types | **Validated.** I ran them, each payload keeping its own type. |
| Results are needed as much as options | **Shaky.** goat has no file, network or number-parsing call. The only built-in source of a `Result` will be a task. That is why `?` comes last. |
| Prelude tag names must be taken from users | **False.** It is a check in `declare_tags`, not a type rule. |
| Containing a task's trap is rescue machinery | **False if kept narrow.** See decision 6. |
| An option is too slow for `item` | **False** for `item`, **true** for `byte_at`. See decision 7. |
| `item` as an option suits a seven-year-old | **Shaky.** See decision 3. |

## APPROACHES CONSIDERED

**A. Functions only (build less).** Options, results and helpers, with no `?`, no must-handle rule, and tasks unchanged.
- Cheapest: almost no proof work.
- Loses because a dropped failure stays silent and a failed task still ends the program. Both are things the owner asked for.

**B. Rust's model (recommended).** Everything in A, plus the must-handle rule, `receive()` as a result, and `?` later.
- Medium cost. The spawn handle's type changes in the proofs, and each host needs work.
- Forecloses little, because `?` and tag methods can still be added later.

**C. Syntax first.** A fallback operator such as `item(xs, 0) otherwise 0`, plus binding sugar.
- Evaluates its fallback only when needed, and reads well.
- Loses because it reserves an everyday word, needs grammar and parser-proof work first, and doesn't exist in Rust. `match` already runs only the arm it needs.

**Rejected smaller forms**
- **`else` on a lookup.** In `if a then item(xs, 0) else 0 done`, a greedy parser gives the `else` to the lookup and silently changes the program. `match … else` has the same clash.
- **Twin functions** (`item` stops, `find_item` answers an option), as Swift and Pyret do. The owner has settled `item`, and `expect(item(…))` already gives the stopping form.

## KEY DECISIONS

### 1. What answers what

**The rule:** *If the answer may simply not be there, answer an option. If something went wrong and there is a reason to tell, answer a result. If the program itself is wrong or can't go on, stop.* A contributor can also ask: what does Rust do?

| Operation | Answer | Rust |
|---|---|---|
| `item`, `first`, `rest`, `biggest`, `smallest`, `char_at` | option | same (`get`, `first`, `max`, `chars().nth`) |
| `dict().get(k)`, `channel.try_receive()` | option (already) | `try_recv` answers a result |
| `byte_at`, `byte_slice` | stop | `bytes[i]`, `&s[a..b]` panic |
| `[a, b] = xs` on the wrong length | stop (already) | needs `let else` |
| `1 / 0` | `inf` | same |
| `5 // 0`, `5 % 0`, integer overflow | stop | panics (overflow in debug builds) |
| `truncate` or `floor` of `inf` or `nan` | stop | `as` gives a wrong number silently, so goat is better here |
| Turtle or canvas call given a bad value | stop | – |
| A future file, network or parse call | result | same |
| `job.receive()` | result | `join()` |
| `channel.receive()` | the plain message; stuck stops | `recv()` answers a result (see 4) |
| `send` on a full bounded channel | waits; stuck stops | waits |
| `spawn` when the OS refuses a thread | stop at `spawn` | `thread::spawn` panics |
| Out of memory, stack overflow, even in a task | stop the program | aborts |

A foreign signature can't name `Result` today. Whoever adds the first fallible host call adds that.

### 2. Names, and where goat departs from Rust

`Some`, `None`, `Ok`, `Err`, `Option` and `Result` are Rust's, and so are `unwrap_or`, `and_then`, `ok_or`, `unwrap` and `expect`. Declaring `None` first keeps today's order, `None < Some(0)`.

| Departure | Goat reason |
|---|---|
| Plain functions, not methods | See "method style" in 3. |
| `expect` is for options, `unwrap` is for results | A plain function has one type, so one name can't serve both. An `Err` carries its reason, so `unwrap` stops with it. `None` has none, so `expect` asks you for one. The error for `unwrap(item(…))` says this. |
| `to_option(result)`, not `ok(result)` | `ok` beside `Ok` would differ only by letter case. |
| No `map` | `examples/lists.goat` defines its own `map` over lists, and goat's word is `change_each`. `and_then` covers it. |
| No `unwrap_or_else` | `match` already runs its `None` arm only when needed. |

- `unwrap` takes `Err(text)`. For any other payload, use `match`.
- `expect` and `unwrap` need `trap` to accept computed text. ADR 0023 deferred that until goat could build strings, which it now can. The certificate already models `trap` as a loop that never returns, so no calculus rule changes.
- The blamed position is already right: a user's call into a prelude function records its own source range.

**Should a program shadow prelude tags? Yes.**
- `tag Weapon = None | Sword | Bow` runs today and would break under Rust's names. So would the repo's own test, `tag Maybe = None | Some(_)`. The current names already do this: I ran `tag Prize = Found(Number) | Nope`, and it is refused.
- Rust avoids the problem with `Weapon::None`; goat has no such path.
- **Rule:** a program's tag wins throughout that program, and prelude functions keep their own. If you shadow `None`, match `item` with `Some(x) then … else …`, or use the helpers.
- `Empty` and `Link` stay reserved because `[]` is written in terms of them. Host tags stay reserved too.

### 3. Ergonomics

I ran every "before" on v0.3.0. I ran every "after" except the `?` version, using stand-ins (`get`, `head_of`, `most`, `letter`) for the new prelude functions.

| Program | Before | After |
|---|---|---|
| First item | `print(first(colors))` | `print(unwrap_or(first(colors), "no color"))` |
| Arithmetic | `item(scores, 0) + 1` | `expect(item(scores, 0), "no scores yet") + 1` |
| Every item | `for x in xs do … done` | unchanged |
| Index in a loop | `print(item(xs, i))` | `print(expect(item(xs, i), "inside the list"))` |
| Grid cell | `item(item(grid, y), x)` | `and_then(item(grid, y), program(row) do item(row, x) done)` |
| Board square free? | `item(item(b, y), x) == "."` | `cell(b, x, y) == Some(".")`; off the board is `false`, not a crash |
| Biggest | `biggest(xs)` | `unwrap_or(biggest(xs), 0)` |
| First letter | `char_at(word, 0)` | `match char_at(word, 0) do Some(c) then … None then … done` |
| Dictionary | `Found(n)` / `Missing` | `Some(n)` / `None` |
| Failing steps in a row | nested `match` | nested `match`, then `?` |

```goat
# NOT YET RUNNABLE: needs `?`
total = program(shop) do
  tea = price(shop, "tea")?
  cake = price(shop, "cake")?
  Ok(tea + cake)
done
```

**Is this good for a seven-year-old?** For plain access it is a real cost. `item(xs, 0) + 1` goes from working to a checker error.
- I found no study that settles it. Languages split: Pyret's `get` and Swift's `xs[0]` stop, and Swift's designers call an out-of-range index a logic error. Elm has been taught to K-8 students with `Maybe` in the language.
- In goat's favour, `for x in xs` needs no index, and board games get safer.
- `expect` is the honest stopping form. It costs one word and makes the kid say why the item must be there. A second stopping `item` would bring back the problem the owner wanted gone.

**Method style, `item(xs, 0).unwrap_or(0)`: no.**
- I ran the equivalent on `d.get("a")`. The checker reads it as a record field and refuses it.
- Making it work means picking the function from the receiver's type. For `program(x) do x.unwrap_or(0) done` that type isn't known yet, so the verdict could depend on statement order. ADR 0031 rejects type-directed lookup for this reason.
- The functions take the option first, so methods could be added later without renaming anything.

**`?`, designed now and built last**
- **Typing.** If `e` is `Option(a)` and the enclosing `program` answers some `Option(b)`, then `e?` is an `a`. The same holds for `Result(a, err)` and `Result(b, err)`. The two never mix; `ok_or(…)?` crosses over.
- **Error type.** It must be the same on both sides. Rust's automatic `From` conversion is what forces annotations on Rust closures, so goat leaves it out.
- **Option or result?** The checker waits until either the operand's type or the program's answer is known. If neither is known when that `program` is complete, it reports an error asking for a `match`. Waiting keeps the verdict independent of order. **If a spike shows this is too invasive, ship `?` on `Result` only.**
- **Where it returns from:**
  - The nearest `program`. Branches and `match` arms are fine.
  - Top level: an error, since nothing receives the answer.
  - `update` and `draw`: an error, since they must answer a model or a picture.
  - Loop bodies: an error at first, because a loop is a hidden function (ADR 0013). Allowing it later breaks nothing.
- **Cost.** It rewrites to `match`, with a local function for "the rest" when it sits inside a branch. I ran that rewrite by hand and it works.
  - Calculus and certificate checker: no new rule.
  - Grammar: one new token and one postfix rule, so the Rocq lexer, grammar and printer change too.

### 4. Tasks

- **`job.receive()` is itself the result**, `Ok(x)` or `Err(why)`, like `join()`. A separate `outcome()` would leave the easy name as the unsafe one. To stop on failure, write `unwrap(job.receive())`, which reports the task's own message.
- **`job.try_receive()`** answers `None`, `Some(Ok(x))` or `Some(Err(why))`.
- **A failure carries its message only**, as text. A source position can come later.
- **`change_together`** still answers a plain list and unwraps each part, so it stops just as `change_each` would.
- **`agent`** is unchanged apart from `Some`/`None`. Its handle's `receive()` answers a result.
- **A failed task nobody listens to still stops the program**, as today. Rust prints to stderr and carries on, and a kid would never see that. It is the same principle as "a result may not be ignored".
- **A channel's `receive()` stays plain.** Rust's `recv()` fails when every sender is gone. A goat channel handle holds both ends, so the receiver is itself a possible sender and "every sender is gone" never becomes true. goat's stuck detection finds something else, a program where everyone is waiting, and that is a bug. To end a stream, send a message that says so.

### 5. The must-handle rule

- **It is an error**, not a warning.
- **Where it applies:** any dropped value whose final type is the prelude's `Result`, or an option holding one:
  - a statement ending in `;`
  - a loop body
  - the last value of a run-once program
  - the same places inside `update` and `draw`

  The option case departs from Rust: `job.try_receive();` would otherwise mark a failure as heard and lose it.
- **How:** statements and loop bodies already lower to one "discard" binding (`DISCARD_NAME`). A single pass after inference reads their final types, so order can't matter. The program's last value needs its own small check.
- **Dropping one on purpose:** `ignored = job.receive()`, like Rust's `let _ =`.
- **Accepted gaps:** a value whose type is still unknown inside a general function, and `each(xs, f)` where `f` answers a result.
- **Proofs:** neither the calculus nor the certificate checker is involved, since it only refuses more programs.

### 6. Containing a failure, host by host

**Is this rescue machinery?** The line is this: a rescue acts when the program didn't ask. A watchdog decides on its own to step in. Here the author calls `receive()` and is told what happened. Nothing restarts, retries, times out or is capped.

**Contained:** `trap`, a failed host call, arithmetic stops, a list pattern that doesn't fit.

**Never contained:** out of memory, stack overflow, the user pressing Stop, and any "waiting for a message" stop. The last matters because `spawn` on some hosts runs the task at once. I ran a consumer that receives before the root sends: it prints 5 on wasmtime threads and stops under Pulley. Containing that would turn a host limit into a quiet `Err`. One function in `goat_abi` should classify stops, so every host agrees.

| Host | Feasible? | What leaks or stays wrong |
|---|---|---|
| Native threads | Yes. The scheduler already stores the trap message. | The failed task's thread parks forever and keeps its stack; its references are never released. |
| wasmtime threads | Yes, same scheduler. | The task's free list and references. The thread ends. |
| Browser workers | Yes; `web/tasks.ts` mirrors the scheduler. | Same as wasmtime. |
| wasm windows, web pages and embeds, Goat app, Pulley | Yes, with one new host call that runs the task as a nested call and catches the trap. | What the task held leaks. |
| MIR interpreter | Yes, errors are ordinary values. | Leaks. |
| Boards | **Not in this plan.** WAMR re-entry is unproven, and native board code has nowhere to return to after a trap. | A failed task still stops the program; the docs say so. |

- **Corruption:** I expect leaks only. A trapped task leaves counts too high, never too low, and in-place reuse touches only objects nobody else holds.
- **Re-entry after a trap:** I confirmed it in Node with a small module. For wasmtime I only read the source: 51.0.2 has an empty "mark as trapped" step for core modules. It needs a test.
- **First honest milestone:** the thread hosts. The nested-call hosts must land before the release, or a window program would stop on a failure that its code handles.

### 7. Cost in hot loops

These are instructions retired per loop step under wasmtime with the v0.3.0 binary: the median of 3 runs of 5 million steps, with start-up subtracted. I did not measure native.

| Loop | Stops | Option | Added |
|---|---|---|---|
| List lookup, position 1 of 4 | 257 | 486 (516 through `unwrap_or`) | about 230 |
| `byte_at` | 140 (194 with a bounds check) | 424 | about 230 over the checked one |

A thousand lookups a frame adds about 230,000 instructions, which is nothing. A byte scanner would run about three times as many. So an unboxed option need not come first, provided `byte_at` and `byte_slice` keep stopping. That is their permanent meaning, not a stopgap.

### 8. Migration and release

One breaking release, with hand-written notes. The checker's messages:
- **Option used as a value:** "`item` answers an option, because the item may not be there. Write `expect(item(…), "why it is there")` to stop if it isn't, or `unwrap_or(item(…), 0)` to use something else."
- **`Found` or `Missing`:** "`Found` is called `Some` now, and `Missing` is `None`."
- **Dropped result:** "This can fail, and nothing looks at the answer. `match` it, or write `unwrap(…)` to stop if it failed."

**One change is silent:** `print(item(xs, 1))` still runs but prints `Some(9)`. `examples/stdlib.goat` does this. The release notes must say so first.

## What I pushed back on

- **#1389:** it kept `Lookup`'s tag names. Using Rust's names in the same release avoids a second break.
- **#1389:** it said `byte_at` should be revisited later, which plans a second break.
- **#1390:** `outcome()` is dropped. A thread the OS refuses stops at `spawn`, not later through `Err`.
- **#1390:** its must-handle rule missed `try_receive()` and the program's last value.
- **"Steal from Rust":** I depart on `recv()`, on unheard failures and on `From`, for the reasons above.

## RISKS & UNKNOWNS

- **Parked native threads.** Failure used to end the program, so this leak never added up. A program with thousands of failing tasks will now run out of threads. Ship it documented; fix it if someone hits it.
- **Hidden tag names.** A shadowed prelude tag needs a distinct internal name that never shows in `print` or messages. Mono looks tags up by name, so this needs care.
- **Prelude internals.** `queue_first` and `queue_rest` call `first` and `rest`, and mono calls them by name. They need their own stopping versions.
- **Still open:**
  - wasmtime and Pulley re-entry after a trap: one test settles it.
  - Whether `?` can cover both types: a spike settles it.

## ROUGH SHAPE & SEQUENCE

Each milestone is one PR to `main`, started after the previous one merges.

| | Milestone | Gates | Needs |
|---|---|---|---|
| M1 | A program's tags win over the prelude's | Proof-gate waiver (names only) | – |
| M2 | `trap` takes any text; `Option`, its three helpers (`unwrap_or`, `expect`, `and_then`), the changed lookups, messages, examples, docs | Proof gate: an example in `proofs/` for `trap` | M1 |
| M3 | `Result`, `ok_or`, `unwrap`, `to_option`, the must-handle rule | Waiver, with the reason stated | M2 |
| M4 | `job.receive()` answers a result on thread hosts | **Proof gate and Verus, no waiver:** `Values.v`, `Concurrency.v`, `cert/src/env/tags.rs` | M3, and #1388 because it edits the same files |
| M5 | Containment where tasks run at `spawn`, except boards | None expected | M4 |
| | **Release** | | |
| M6 | `?`, starting with the both-types spike | Proof gate: lexer, grammar, printer | Release |

**ADRs:** [0050](../adr/0050-option-and-result-types.md) holds the design. ADRs 0016 (shadowing), 0023 (`trap` text) and 0048 (results, what is contained) are amended as their parts land, and `?` gets its own.

## DEFERRED

- Methods on tags
- `?` inside loops
- Nested patterns such as `Some(Ok(x))`
- Unboxed options
- Results in foreign signatures
- Containment on boards
- Source positions in failures

## Questions the owner settled

1. **`?` goes in, one release after the rest.** "I think it's good syntactic sugar, for sure."
2. **A program's own tags may replace the prelude's.** This does not wait for modules. What waits
   for modules is using both tags of one name in the same program, by writing which is meant.

## HANDOFF TO PLAN-SPRINT

Theme: **Rust's option and result types in goat.** Plan M1 to M5 as one breaking release: a lookup that may find nothing answers `Option`, a task answers `Result`, and a dropped `Result` is a checker error. Keep M6 (`?`) as a separate follow-on. Rewrite #1389 and #1390 from this brief, and sequence M4 after #1388. Panel: **product** (kid-facing wording, examples, release notes) and **infra** (hosts, proofs, Verus). No data panel.

## Evidence

Rust facts without a link below are from my own knowledge.

Sources (read as search summaries, not full pages):
- Rust: [JoinHandle](https://doc.rust-lang.org/std/thread/struct.JoinHandle.html), [must_use](https://doc.rust-lang.org/std/attribute.must_use.html), [RecvError](https://doc.rust-lang.org/std/sync/mpsc/struct.RecvError.html), [`?` needing annotations in closures](https://users.rust-lang.org/t/strange-compiler-error-with-operator-closure-and-type-inference/58891), [RFC 3721](https://rust-lang.github.io/rfcs/3721-homogeneous-try-blocks.html)
- Swift: [why array indexing stops](https://forums.swift.org/t/arrays-returning-optionals-instead-of-index-out-of-bounds/3112)
- Pyret: [lists](https://pyret.org/docs/latest/lists.html), [option](https://pyret.org/docs/latest/option.html)
- Elm: [Maybe](https://guide.elm-lang.org/error_handling/maybe), [Elm with K-8 students](https://arxiv.org/pdf/1805.05125)
- Gleam: [replacing `try` with `use`](https://gleam.run/news/v0.27-hello-panic-goodbye-try/), a rewrite into ordinary code like the one proposed for `?`
- Roc: [`?` rewritten to a match](https://roc-lang.github.io/zulip-export/stream/231634-beginners/topic/.E2.9C.94.20How.20does.20.3F.20get.20desugared.20to.20Result.2Etry.3F.html)
- Elixir: [Task](https://hexdocs.pm/elixir/Task.html), where a crash is linked to the caller unless you ask otherwise
- Haskell: [the debate over warning on `head`](https://gitlab.haskell.org/ghc/ghc/-/issues/24322)

I found nothing useful on Koka.
