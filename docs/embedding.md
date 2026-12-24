# Embedding goat

goat is a library first. The `goat` crate compiles a script against a **host
interface** (the functions and the event and shape vocabulary your application
offers) into a WebAssembly module. Your application runs that module in a wasm
runtime and answers the script's calls. The CLI (`goat_cli`), the web player
(`goat_web`) and the Apple shells are clients of this surface; none of them has
a private way in. Decisions behind it: ADR 0015 (host-owned event loop), ADR
0020 (host vocabulary), ADR 0024 (the facade owns the host boundary).

Nothing here is promised yet. Every item below is **experimental** unless it is
marked **stable**. Experimental means the name or signature may change in any
release; stable means a change needs an ADR.

## The model

```
 your source ──► compile(source, Target::Wasm(profile), &HostInterface) ──► Compiled { code, .. }
                                                                              │
 your app: instantiate `code`, answer `foreign` calls ◄───────────────────────┘
```

- The script never touches the outside world except through functions you
  declare with `foreign`. That is the sandbox: a script with no declarations can
  compute and print, and nothing else.
- The host interface is the only type annotation in the system. Script code
  carries none; the checker infers everything else from your `foreign`
  signatures.
- Compilation needs no wasm runtime, so the compiler crates build for
  `wasm32-unknown-unknown`. Running does, and lives in the `goat_wasmtime`
  crate so it stays out of that build.

## Public surface

Everything is imported from the `goat` crate root, except the runner, which is in the `goat_wasmtime` crate
(`goat_wasmtime::` below).

| Item | Status | What it is |
|---|---|---|
| `HostInterface::with_stdlib(decls)` | stable | The standard library plus your `foreign` declarations. Declarations may not shadow stdlib names (debug builds assert). |
| `HostInterface::new(prelude)` | experimental | Your whole prelude, stdlib included or not, with the turtle's vocabulary. Lists are declared by the prelude (`tag List = Empty | Link(_, List)`), so a prelude without that line has no `[..]`: a program that writes one gets an error saying so. |
| `HostInterface::with_vocab(prelude, vocab)` | experimental | Your own events, shapes and keys (ADR 0020). |
| `Vocab`, `Ty`, `Row`, `Group`, `GoatError`, `Span` | experimental | Re-exported from the checker, so a host names every type `compile`, `check` and `with_vocab` use with only a `goat` dependency. |
| `check(source, &host)` | experimental | Type-check without emitting code; returns the program's `Ty` and the warnings. `goat check` calls it. |
| `HostInterface::of(kind)`, `HostKind` | experimental | The interface of a host goat ships: `Turtle` (the reference client), `Canvas`, `Editor` or `Theme`. |
| `HostInterface::prelude()`, `vocab()` | experimental | Read back what the interface carries. |
| `compile(source, target, &host)` | stable | Source to `Compiled` (its `code`, whether it is `interactive`, and the checker's `warnings`), or the checker's errors. |
| `Target`, `Profile` | experimental | What `compile` emits: `Wasm(profile)`, with `Profile::Desktop` (`Int` is `i64`, `Float` is `f64`) or `Profile::Embedded` (`i32`, `f32`); `Wamr`, the desktop module for WAMR, with no task calls; `Embedded(limits)`; `Reloadable`, an interactive program whose memory the host owns, so `Interactive::reload` can swap it in; `Live`, reloadable only when interactive; `Llvm(profile)`, LLVM IR for the native backend. |
| `hosts::detect::detect(source)`, `Detected` | experimental | Whether a program is written for the turtle or the canvas, read from the names it uses. |
| `Host`, `HostValue`, `Boundary`, `NoHost` | stable | The `foreign` boundary: implement `Host` to answer calls. Values crossing are `Number`, `Int`, `Bool`, `Unit` and `Str`; a string is copied. |
| `SceneSink`, `Scene`, `SceneCommand`, `SceneHost`, `check_color` | experimental | Where an interactive program's frames go. |
| `format_number`, `format_bool` | experimental | Format values the way `print` does. |
| `goat_wasmtime::run_to_end`, `run_to_end_in` | experimental | Run a run-once program against a `Host`; a trap becomes `Finished.result`'s `Err(Stopped)`, with the source range to blame. |
| `goat_wasmtime::Interactive` | experimental | Drive `init`/`update`/`draw`: `new`, `with_timeout`, `in_engine`, `send`, `draw`, `reload`, `subscriptions`, `finish`. |
| `goat_wasmtime::Event` | experimental | The turtle vocabulary's events: `Tick`, `KeyDown`, `KeyUp`, `PointerMove`, `PointerDown`, `PointerUp`. |
| `goat_wasmtime::EventValue`, `Payload` | experimental | An event as data: the `goat_event_<Tag>` tag and its constructor's arguments (`Float`, `Text`, `Point`, `TextInt`, `IntPair`). `Interactive::send` takes one; `Event::value` builds the turtle's. |
| `goat_wasmtime::Guest` | experimental | The raw wasmtime instance the runners are built on. |

Known gaps in the facade, each a reason not to mark more as stable:

- Events reach `Interactive<S>` as `EventValue`s, so a vocabulary with its own
  events (the canvas host's, an editor's) builds them with
  `EventValue::new(tag, payload)` instead of implementing a trait. Drawing is
  still the fixed set of scene calls into a `SceneSink`, delivered as one
  encoded frame per draw that `Host::frame` replays (ADR 0015, second
  addendum), so a vocabulary whose shapes do not stream through those calls
  still needs a `Guest` with its own `Host` that implements `Host::frame`.

## What a module asks of its host

Beside your `foreign` functions, a module imports goat's own calls from the module `goat`: the
printing calls and `trap`. `goat_wasmtime` and `web/runtime.ts` answer them.

A program that spawns a task also imports `goat.task-new`, `task-start`, `task-wait`, `task-ready`,
`task-why`, `task-drop` and, with a channel, `stuck`, and exports `goat_task_main` for the host to run
the task with (ADR 0048, ADR 0050). The host answers them by running the task inside `task-start` and
keeping what it failed with. A host without them cannot instantiate such a module: instantiation
fails naming the first one, `goat::task-new`. A module for `Target::Wamr`, `Target::Embedded` or the
embedded profile imports none, and a failed task stops it.

## Tutorial: embed goat in a Rust app

The code below is `wasmtime/examples/embed.rs`. It is a complete program, compiled
and run by `cargo test`, and it uses a host with no turtle in it: one logging
function.

```console
cargo run -p goat_wasmtime --example embed
```

### 1. Declare what the host offers

A `foreign` binding names a host module and function and gives its type. The
types are `Number`, `Int`, `Bool`, `Unit` and `String`, plus function arrows.

```rust
let interface = HostInterface::with_stdlib("log = foreign \"log\" \"line\" (String) -> Unit");
```

The script now has a function `log`. Its name is whatever you bind it to; its
signature is what the checker enforces at every call.

### 2. Compile the script

```rust
let script = "log(\"hello from goat\"); print(6 * 7)";
let wasm = goat::compile(script, Target::Wasm(Profile::Desktop), &interface)
    .map(|c| c.code)
    .map_err(|errors| errors[0].message.clone())?;
```

Errors carry a source span (byte range) for your editor to underline. A script
that calls a function you did not declare fails here, never at run time.

### 3. Implement `Host`

`signature` tells the runtime the types of your functions (compiled code only
carries wasm value types, so it cannot tell a `Bool` from a string pointer);
`call` runs one. Returning `Err` traps the script.

```rust
struct Logger(Vec<String>);

impl Host for Logger {
    fn signature(&self, module: &str, name: &str) -> Option<(Vec<Boundary>, Boundary)> {
        (module == "log" && name == "line").then(|| (vec![Boundary::Str], Boundary::Unit))
    }

    fn call(&mut self, _: &str, _: &str, args: &[HostValue]) -> Result<HostValue, String> {
        if let [HostValue::Str(text)] = args {
            self.0.push(text.clone());
        }
        Ok(HostValue::Unit)
    }
}
```

`signature` must agree with the declaration from step 1; the checker cannot see
your Rust, so a mismatch is yours to avoid.

### 4. Run it

```rust
let finished = run_to_end(&wasm, Logger(Vec::new()))?;
println!("printed: {:?}", finished.printed);
println!("logged: {:?}", finished.host.0);
```

```
printed: ["42"]
logged: ["hello from goat"]
```

`finished.result` is `Ok(live_blocks)` on a clean finish (zero for a correct
program) or `Err(Stopped)` if the script trapped; `printed` holds the output
either way. Nothing bounds how long a script runs (ADR 0049). To end one, build the
engine with `interruptible`, pass `run_to_end_in` a closure that says whether to
stop, and call `Engine::increment_epoch` after making it say so.

### 5. Interactive programs and hot reload

A script that defines `init`, `update` and `draw` is not run once; the host
drives it (ADR 0015). `wasmtime/examples/embed_live.rs` sends three `Tick`
events, draws, recompiles an edited script, and reloads it:

```console
cargo run -p goat_wasmtime --example embed_live
```

```
Kept: circles [(3.0, 9.0)], 0 heap blocks leaked
```

The steps, in order:

1. Compile for `Target::Reloadable`, not `Target::Wasm`.
2. `Interactive::new(&wasm, sink)` instantiates and runs `init`. The sink is
   your `SceneSink`; `draw` calls it with `begin`, each shape, then `end`.
3. `send(&Event)` runs `update`. It returns `false` and does nothing if the
   script does not handle that event (`subscriptions()` lists those it does).
4. `reload(&new_wasm)` swaps in the recompiled program over the same heap. It
   returns `Reloaded::Kept` when the model's layout is unchanged (the ticks
   above survived the edit) and `Reloaded::Reset` when it changed and the model
   restarted from the new `init`. If the new program cannot start, the old one
   keeps running.
5. `finish()` tears down and returns the sink and the number of leaked heap
   blocks.

A trap stops an `Interactive` for good, except that a reload rescues it.
`Interactive::with_timeout` gives each call into the script a time budget, and
`Interactive::in_engine` with `Cutoff::Request` ends a call when you ask.

## Adding a turtle host call

A turtle call is defined in three places, and only three:

1. **The prelude.** Add `name = foreign "turtle" "wire-name" (Number) -> Unit` to
   [`prelude/turtle.goat`](../prelude/turtle.goat). Parameters and the result are
   `Number`, `Int`, `Bool`, `Unit` or `String`.
2. **The one Rust turtle.** In [`turtle/src/lib.rs`](../turtle/src/lib.rs), add a
   `Command` variant, the arm in `TurtleHost::call` (argument check, `finite`, `check_color`), its
   effect in `TurtleHost::strokes`, and the name in `FUNCTIONS` and `signature_of`. The turtle
   cannot parse the prelude (a native binary links it without a compiler), so a test in
   `goat_interface` fails until `FUNCTIONS` and `signature_of` match the declarations in step 1. The CLI, the native binaries, the Apple engine and the wasmtime and
   WAMR hosts all use this type, so none of them changes. A host that draws a picture differently
   (the SVG in `native/src/turtle.rs`, the Apple renderer in `hosts/apple/engine/src/turtle.rs`)
   adds a case to its own replay of `Command`; the compiler's exhaustive `match` finds each one.
3. **The TypeScript host.** Add the call to [`web/runtime.ts`](../web/runtime.ts) and a case to
   `web/runtime.test.ts`, which pins it against the Rust turtle.

No host table changes. The `turtle_*` slots in `goat_llvm::HOST_FUNCTIONS`, `native/src/abi.rs`
and `native/src/adapter.rs` are a fast path for the seven calls the turtle has had since the
native ABI began; any other `foreign` call, including a new turtle one, reaches `Host::call`
through the table's generic `foreign` entry. `native_driver/tests/layout.rs` keeps those three lists in
step. The firmware's board crate has its own natives and shares no turtle.

## The reference clients

The turtle is the first client: `HostInterface::of(HostKind::Turtle)` supplies its
`forward`, `left` and pen declarations and its events and shapes, and the CLI
(`cli/src/main.rs`) answers them with a `Host`. The web player compiles with
`goat::compile` in a `wasm32-unknown-unknown` module and implements the
same imports in JavaScript. Both go through the calls in this guide. The
turtle's declarations are ordinary goat source (`prelude/turtle.goat`), so any
embedder can read them as a worked host interface. The canvas host will be the
second reference client; it is not documented here until it lands.

## What is not here

Reading a host's WIT file to generate the `foreign` declarations is not built.
Today you write the declarations by hand, as in step 1.
