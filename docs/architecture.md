# Architecture

This document maps goat's source tree: what each crate does, which crates may depend on which,
how a program moves from source text to a running module, and which checks keep the layout honest.
It describes the tree as it is. The reasons behind each choice live in the ADRs it links
([`docs/adr/`](adr/)); the verification stack has its own document, [`verification.md`](verification.md).

## The pipeline

A program takes this path. Each arrow is one crate boundary, and each stage consumes only the
stage before it.

```
source text
  │  goat_parser        grammar/goat.peg, interpreted; yields a concrete syntax tree (CST)
  ▼
CST
  │  goat_checker       lower: name resolution to an owned tree (the HIR)
  │                     infer: Hindley-Milner inference, with goat_unify doing unification
  │                     export: a program is accepted only if its certificate verifies (goat_cert)
  ▼
HIR + types   ── every user-facing error comes from here, with a source span ──
  │  goat_mir           mono (monomorphization) → MIR, then rc, reuse, hoist, verify
  ▼
MIR (first-order, typed, backend-neutral)
  ├─ goat_wasm          WebAssembly module  (hosts: wasmtime, WAMR, the browser)
  └─ goat_llvm          textual LLVM IR     (driver: goat_native_driver, which runs clang and dlopen for tests; runtime: goat_native)
```

`goat` (the crate) wires the stages together: `goat::compile` takes source and a `HostInterface`
and returns a wasm module; `goat::compile_ll` returns LLVM IR. The hosts run the result.

**Wasm is for development, machine code is for release**, the same on every platform ([ADR 0042](adr/0042-a-second-backend-emits-llvm-ir-for-native-binaries.md), 2026-12-19 amendment). `goat build` writes a native executable and `goat build --wasm` a module; `goat run`, the editor and the hosts run wasm, which hot-reloads. The native backend has no hot reload.

**Errors come only from the checker.** A user sees a diagnostic only from `parser` (a syntax
error) or `checker` (lowering and inference), and every one carries a source span. A failure in
mono, MIR or a backend is a compiler bug. There are two deliberate exceptions, both spanned
*resource-limit* diagnostics ("program too complex") for a well-typed program that would exceed a
bound, not a type or logic error ([`CLAUDE.md`](../CLAUDE.md)): mono, when monomorphization would
explode, and the LLVM emitter's `EmitError::TooComplex`, which `goat::emit_diagnostic` turns into
a diagnostic.

## The crates

The workspace members are listed in the root [`Cargo.toml`](../Cargo.toml). A crate in the first
group builds for `wasm32-unknown-unknown`, so it holds no wasmtime, filesystem or `cc`
dependency; the second group is native-only or hosts a runtime.

### Compiler crates (build for wasm32)

| Crate | Directory | What it does |
| --- | --- | --- |
| `goat_parser` | [`parser/`](../parser/) | Lexer, a PEG interpreter over [`grammar/goat.peg`](../grammar/goat.peg), the CST, and error recovery for half-typed buffers. No workspace dependencies (only `unicode-ident`). |
| `goat_unify` | [`unify/`](../unify/) | The type language (`Ty`, `Row`, schemes), the substitution store, the unifier, instantiation, generalization, and numeric widening. The plain fragment of the unifier and the pieces around it are verified with Verus. No workspace dependencies; `vstd` for the inline Verus specifications. |
| `goat_cert` | [`cert/`](../cert/) | The certificate checker of certified acceptance ([ADR 0045](adr/0045-certified-acceptance.md)): re-checks that an accepted program has a `vtyping` derivation. Verified with Verus. No workspace dependencies; `vstd` for the inline Verus specifications. |
| `goat_checker` | [`checker/`](../checker/) | Lowering (parse tree to HIR), inference, host vocabularies, editor queries, and the exporter to the calculus. Depends on `goat_parser`, `goat_unify`, `goat_cert` and `goat_abi`. |
| `goat_mir` | [`mir/`](../mir/) | Monomorphization and the mid-level IR ([`mir.md`](mir.md)), its reference interpreter, and the passes over it. Depends on `goat_checker` and `goat_abi`. |
| `goat_abi` | [`abi/`](../abi/) | The contract between a compiled module and whatever runs it: object layout and the allocator's size classes, the runtime imports, the `goat.sites` section, number text, frame pacing and diagnostic rendering, and (behind the `alloc` feature) the frame wire format, `HostValue`, and what a run leaves behind (`Run`, `Stopped`, `Finished`). Every backend and runtime reads it from here. No workspace dependencies. |
| `goat_wasm` | [`wasm/`](../wasm/) | MIR to a WebAssembly module. Depends on `goat_abi` and `goat_mir`. |
| `goat_llvm` | [`llvm/`](../llvm/) | MIR to textual LLVM IR ([ADR 0042](adr/0042-a-second-backend-emits-llvm-ir-for-native-binaries.md)). Depends on `goat_abi` and `goat_mir`. |
| `goat` | [`goat/`](../goat/) | The compile driver, source to wasm or LLVM IR, re-exporting `goat_interface` as `goat::hosts`. It links no wasm runtime, so any crate may depend on it. |
| `goat_interface` | [`interface/`](../interface/) | The hosts goat ships (turtle, canvas, editor, theme): each one's `foreign` declarations and vocabulary, the `HostInterface` a host describes itself with, and which host a program is written for. It re-exports the one Rust turtle, `goat_turtle`'s `TurtleHost`, which every Rust host shares, and tests that its signatures match `prelude/turtle.goat`. Depends only on `goat_checker`, `goat_parser`, `goat_abi` and `goat_turtle`. |
| `goat_turtle` | [`turtle/`](../turtle/) | The turtle host: it records the program's calls and replays them into strokes. Depends only on `goat_abi`, so a native binary links it without a compiler. |
| `goat_web` | [`web/`](../web/) | A C ABI over `goat::compile_turtle`, built as a wasm module so a browser compiles goat source. |

### Hosts, drivers and tools (native)

| Crate | Directory | What it does |
| --- | --- | --- |
| `goat_wasmtime` | [`wasmtime/`](../wasmtime/) | The wasmtime runtime: `run_to_end`, the `Interactive` frame driver, the canvas runner and the formatter's host. Only crates that run wasm under wasmtime depend on it ([ADR 0046](adr/0046-clean-architecture-and-file-size-policy.md)). |
| `goat_cli` | [`cli/`](../cli/) | The `goat` binary: `run`, `check`, `build` (native by default, `--wasm` for a module), the turtle host, and the native build driver. |
| `goat_native` | [`native/`](../native/) | The native runtime a built binary links, as an rlib and as `libgoat_native.a`: the host table and instance, traps and the window and headless adapters. Depends only on `goat_abi` and `goat_turtle`, never the compiler, so the CLI, macOS, an iOS app and a board link the same small archive ([ADR 0042](adr/0042-a-second-backend-emits-llvm-ir-for-native-binaries.md), 2026-12-19 amendment). |
| `goat_tasks` | [`tasks/`](../tasks/) | The scheduler every host that runs tasks on threads shares ([ADR 0048](adr/0048-concurrency-primitives-on-platform-threads.md)): channels, tasks, stuck-program detection, the trap-holder rule and the deterministic baton. It starts no thread; `goat_native` and `goat_wasmtime` do. Depends only on `goat_abi`. |
| `goat_native_driver` | [`native_driver/`](../native_driver/) | The driver for the LLVM backend: runs clang, `dlopen`s the result, and drives it against a Rust `Host`. Holds the tests that compile programs and run them natively. Depends on the compiler and on `goat_native`. |
| `goat_wamr` | [`wamr/`](../wamr/) | Runs compiled modules under WAMR's fast interpreter, the runtime the boards use ([ADR 0019](adr/0019-on-device-wasm-runtime.md)). A conformance driver ([ADR 0018](adr/0018-native-first-test-drivers.md)): same `Host` and `Finished` as the wasmtime driver. |
| `goat_board` | [`board/`](../board/) | What a board provides to a module: the one table of imports it links, and the `Board` trait a firmware implements. A board's strip of lights is painted and encoded in `strip`. A board's events pass through its interrupt ring ([ADR 0052](adr/0052-board-events-come-from-an-interrupt-ring.md)). |
| `goat_apple` | [`hosts/apple/engine/`](../hosts/apple/engine/) | The in-process engine the Apple apps embed, on wasmtime's Pulley interpreter, behind a C header ([ADR 0043](adr/0043-apple-apps-run-goat-in-process-and-export-apps.md)). The SwiftUI apps are in `hosts/apple/`. |
| `goat_conformance` | [`conformance/`](../conformance/) | The conformance suite ([ADR 0018](adr/0018-native-first-test-drivers.md)): one set of goat programs run on every runtime. |
| `goat_testkit` | [`testkit/`](../testkit/) | Helpers every checker test crate shares: check a program, expect an error, panic naming the source. Its `corpus` binary (`testkit/src/bin/corpus/`) writes the differential corpus. |

Directories outside the workspace: [`firmware/`](../firmware/) (board firmware, built by its own
scripts and lockfiles), [`proofs/`](../proofs/) (Rocq and Verus, below), [`differential/`](../differential/)
(the OCaml drivers that compare the extracted lexer and parser with the Rust ones), [`prelude/`](../prelude/)
and [`editor/`](../editor/) (goat source the compiler embeds), [`examples/`](../examples/), and
[`web/`](../web/) beside its Rust crate (the editor's TypeScript).

### The web editor

goat's own editor is the only one, with no third-party editor library
([ADR 0047](adr/0047-goat-owns-the-editor-document.md)). The page imports the compiled TypeScript
modules directly, with no bundling step.

- [`web/surface.ts`](../web/surface.ts) is the widget: a `<textarea>` that types and composes, an
  overlay that paints the same text in colour with its underlines, one block per line so that a
  keystroke rebuilds only the lines it changed, and a gutter.
- [`web/document.ts`](../web/document.ts) links it to `editor/document.goat`, which owns the text,
  the undo history and the editing commands, in a supervised worker. When that worker cannot run,
  the textarea edits and undoes by itself.
- [`web/popup.ts`](../web/popup.ts) is completion, which [`web/completer.ts`](../web/completer.ts)
  asks of a worker. [`web/problems.ts`](../web/problems.ts) and
  [`web/problems-view.ts`](../web/problems-view.ts) are the problems list, and `formatter.ts`,
  `highlighter.ts` and `theme.ts` run the other `editor/*.goat` programs.
- [`web/editor.browser.ts`](../web/editor.browser.ts) checks alignment, popup placement, undo and
  the rest of what only a browser shows, in headless Chrome and Firefox. It runs by hand, since CI's
  runners have no browser.

### The web editor's printed output

A run-once program's lines appear together, all of them, when it finishes or stops with an error.
A program with a window prints as it runs: its worker sends the first line of a frame at once and
the rest when the frame ends, and the page keeps the last 2,000 lines, as the Goat app does, saying
how many older ones it no longer shows. The program itself is never limited
([ADR 0049](adr/0049-goat-does-not-limit-a-users-program.md)). Run clears the lines and Stop keeps
them. An edit with Live on keeps them when the model is kept, and clears them when the program
starts over; either way the new `init` runs, so what it prints is added. Stop ends the worker, so
lines it had not yet sent, at most a frame's, are not shown.

The output box is at most 20rem tall, or half the window, and then scrolls
([`web/output-box.ts`](../web/output-box.ts)). It stays on the newest line until the reader scrolls
up, and holds the lines being read in place while older ones are trimmed. A run-once program's
output is read from the top.

## Dependency direction

Dependencies run one way, from the language toward the hosts.

```
goat_parser   goat_unify   goat_cert   goat_abi        (leaves: no workspace dependencies)
    |  \           |           /           |
    |   └────── goat_checker ──┘            |
    |               │                       |
    |           goat_mir ───────────────────┤
    |               │                       |
    |    goat_wasm, goat_llvm ──────────────┘
    |             goat
    |               │
    |    goat_web, goat_native_driver, goat_wamr, goat_cli, goat_apple
    |    (goat_native, the runtime, depends on goat_abi and goat_turtle only)
```

- The leaves (`parser`, `unify`, `cert`, `abi`) depend on nothing in the workspace. That keeps the
  Verus-verified crates free of anything a proof would have to model.
- `goat_mir` and both backends (`wasm`, `llvm`) depend on `goat_abi`, and a backend reads MIR and
  never the checker's internals;
  `goat_checker` is a dev-dependency there, for tests.
- A host depends on `goat`, never the reverse. `goat`'s only dev-dependency is `goat_testkit`.
- `goat_interface` (the shipped hosts' vocabularies) depends only on `goat_checker`, `goat_parser`,
  `goat_abi` and `goat_turtle`.
- `goat_native`, the runtime a built binary links, depends only on `goat_abi` and `goat_turtle`;
  everything that needs the compiler is in `goat_native_driver`.
- Only crates that run wasm under wasmtime depend on `goat_wasmtime`; `goat` and `goat_testkit` do
  not, so a test binary links wasmtime only when it runs wasm.
- `goat_board` and `goat_abi` are the only crates the firmware reaches.

The functional-core guidance ([ADR 0046](adr/0046-clean-architecture-and-file-size-policy.md)) follows
from this shape: the compiler crates compute values, and I/O, clocks and processes live in the
hosts and the CLI.

## Module maps of the large crates

Each large module is split along a responsibility it holds, not a size
([ADR 0046](adr/0046-clean-architecture-and-file-size-policy.md)).

### `goat_unify` (`unify/src/`)

| Module | Holds |
| --- | --- |
| `types/` | The type language: `ty.rs` the data (`Ty`, `Row`, `Group`, `Scheme`), `ops.rs` free variables, substitution, fold and unfold, row walks; `show.rs` printing and variable naming; `kinds.rs` the built-in constraints a variable can carry (`Eq`, `Numeric`, ...). |
| `subst/` | `table.rs` the trail-stamped table; `store.rs` the store built from it (substitutions, kinds, lacks, receiver definitions, the id counter); `model.rs` the store's spec-level reading (`Typ`, `Rw`, `typ_of`, `rw_of`, `acyclic`). |
| `unifier/` | The unifier over the store: everything outside the plain fragment (knots, receivers, method flags, rows with uncertain presence). `mod.rs` the state and its lifecycle; `unify.rs` types, the bridge to the plain fragment and knots; `rows.rs`; `resolve.rs`; `constrain.rs`. Unverified. |
| `plain/` | The plain fragment of unification and its proofs. `mod.rs` holds `unify_plain` and the most-general proof; `read`, `eqv`, `wf`, `apply`, `sorts`, `occurs`, `kinds`, `lacks`, `presence`, `scalar` hold the readings, relations and lemmas it uses; `bind`, `funcs`, `unfold`, `good`, `pushed` the binding, function, recursive-type and store-invariant arms; `outside.rs` the `Outside` trait through which a pair leaves the fragment. |
| `plain/rows/` | Row unification: `tail` (the walk and the record and variant arms), `ext` (two extensions), `entries` (entries of uncertain presence, absent labels), `push`, `surface` (finding or growing an entry), `steps`. |
| `equiv/` | `kt.rs` finished types and rows up to `req`, as an equivalence relation; `req.rs` the specifications of type equality side by side. |
| `scheme/`, `env/`, `free_vars.rs`, `rec.rs`, `widen.rs`, `cut.rs` | The pieces of the inference engine moved under proof: instantiation and generalization (`scheme/inst.rs`, `scheme/quantify.rs`), the environment index and its sync (`env/index.rs`, `env/track.rs`), the variables a type ends in, introducing a recursive type, numeric widening, reachability for the held-equation cycle cut. |
| `budget.rs`, `stats.rs`, `span.rs` | The limits that stop a runaway unification (measured by `Tally`, then `Extent`); debug-only counters; source spans. |

### `goat_checker` (`checker/src/`)

| Module | Holds |
| --- | --- |
| `lower/` | Parse tree to HIR: `decl`, `expr`, `matches`, `lists` (list patterns as decision trees), `loops`, `tags`, `interactive` (the `init`/`update`/`draw` contract), `prune` (the prelude cut down to what a program reaches), `suggest`. |
| `infer/` | Inference: `mod` (the walk), `expr`, `calls`, `bindings`, `records` (spread, restrict, dot calls), `scheme`, `held` (held equations), `numbers` (widening), `contract` (host contracts), `diagnose` (messages). |
| `hir/`, `error.rs`, `ty.rs`, `kinds.rs` | The owned tree; diagnostics with spans; re-exports of `goat_unify`'s types with the plain-language messages added. |
| `vocab.rs`, `query.rs`, `captures.rs`, `order.rs`, `flow.rs`, `invariant.rs` | Host vocabularies ([ADR 0020](adr/0020-host-vocabulary.md)); editor queries over a half-typed buffer; captures shared with mono; the evaluation-order check ([ADR 0003](adr/0003-binding-semantics.md)); the numeric-flow solver; the one place that states "this cannot be absent". |
| `tries.rs` | Rewrites each `?` to a `match` after inference ([ADR 0051](adr/0051-question-mark-is-rewritten-to-match.md)). |
| `export/` | The exporter from the HIR to the calculus's term: `read` (the reader the differential test uses), `cert` (the certificate builder), `enforce` (which `check` calls to refuse an unverified program), `sexp`, `slots`. |
| `partition.rs` | A set of items split into groups, merged by joining two items (union-find); inference uses it for held equations. |

### `goat_cert` (`cert/src/`)

| Module | Holds |
| --- | --- |
| `cert.rs`, `syntax.rs` | The certificate and the calculus's terms and types. |
| `check/` | The checker: `mod` (rule-for-rule walk of a derivation), `ctx`, `inst`, `records`, `tags`. Verified against `spec/`. |
| `env/` | Sorts, kinding environments, schemes, and the decidable side conditions of `vtyping`: `mod`, `conv` (conversion), `tags`. |
| `spec/` | `vtyping` as a Verus specification: `syntax`, `env`, `vtyping`. Compiled only under Verus. |
| `view.rs`, `bridge/` | The specification twin of each executable type; the lemmas that tie the executable checker to `spec/` (`opening`, `rules`). Compiled only under Verus. |
| `trusted.rs` | The `external_body` wrappers of `BTreeSet` and `BTreeMap` the proofs trust ([`verification.md`](verification.md#trusted-items)). |

### `goat_mir` (`mir/src/`)

| Module | Holds |
| --- | --- |
| `mono.rs`, `mono/` | Monomorphization: `expr`, `types` (layouts), `specialize`, `structural` (derived comparison and arithmetic on records), `interactive`, `reload` (hot reload keeps data and rebinds methods, [ADR 0035](adr/0035-reload-keeps-data-and-rebinds-methods.md)). |
| `mir.rs`, `host.rs`, `frame.rs`, `canon.rs` | The IR, the host contract, `frame.rs` (the `scene.frame` encoding, on top of `goat_abi::frame`), `canon.rs` (canonical forms of ground types, used as mono keys). |
| `hoist.rs`, `rc.rs`, `reuse.rs`, `refill.rs`, `unpack.rs`, `verify.rs` | Passes over MIR: hoisting, reference counting, in-place reuse, refill, unpacking, and the verifier that checks a MIR program is well formed. |
| `interp.rs`, `interp/` | The reference interpreter (`machine`, `arith`). |

### `goat` (`goat/src/`)

`lib.rs` is the pipeline (`compile`, `compile_ll`, `compile_embedded`, `compile_live`, ...);
`format.rs` (behind `native`) the formatter, which is a goat program ([ADR 0041](adr/0041-the-formatter-is-a-goat-program-with-one-style.md));
`events.rs` the host event types; `runtime/` (behind `native`) the wasmtime driver (`run_to_end`, `Interactive`).

### `goat_wasm`, `goat_llvm`, `goat_native`, `goat_native_driver`

- `wasm/src/`: `module` (sections), `func` (function bodies), `frame` (the frame buffer), `runtime` (the helper
  functions a module carries), `allocator`, `strings`, `numeric`, `float`.
- `llvm/src/`: `closures`, `frames`, `heap`, `heap_nodes`, `host_calls`, `tail` (tail calls),
  `interactive`.
- `native/src/` (the runtime): `abi` (the `goat_host` table and `goat_instance` the generated code
  sees), `session` (the windowed binary's loop), `standalone`, `appkit`, `turtle` (the
  SVG replay of the shared turtle's log), `adapter`, `stack`.
- `native_driver/src/`: `driver` (clang and `dlopen`) and `interactive` (a loaded program's raw exports, for tests).

## Where tests live

- **Checker tests.** Every feature gets a checker test in [`checker/tests/`](../checker/tests/)
  (using `goat_testkit`) and, where it runs, an end-to-end run test.
- **Conformance.** One Rust suite, a thin driver per runtime ([ADR 0018](adr/0018-native-first-test-drivers.md)):
  `goat/tests/` and `cli/tests/` run under wasmtime, `wamr/tests/` under WAMR, and
  `GOAT_RUNTIME=native` re-runs the workspace suites against the LLVM backend. CI re-runs the
  wasmtime suites on the Pulley interpreter ([ADR 0043](adr/0043-apple-apps-run-goat-in-process-and-export-apps.md)).
- **Backends.** `mir/tests/` (interpreter, mono, reference counting), `wasm/tests/` and
  `llvm/tests/` (emission, with golden files).
- **Examples.** Programs in [`examples/`](../examples/) are compiled and run by the suites.
- **Proof-side tests.** `cert/tests/` (certificates), and `checker/tests/certify*.rs` (certification
  across the corpus). The differential tests are in [`verification.md`](verification.md#layer-4-differential-testing).

## CI structure and the structure lints

[`.github/workflows/ci.yml`](../.github/workflows/ci.yml) classifies the changed paths with
`.github/scripts/changed.sh`, which reads the groups in [`.github/path-groups`](../.github/path-groups)
(one `<group> <regex>` pair per line; `rust`, `native`, `firmware`, `coq`, `verus`, `docker`, `apple`). Jobs:

| Job | Runs |
| --- | --- |
| `check` | The structure lints below on every PR; then, when the `rust` group changed, `cargo fmt --all --check`, `cargo clippy --all-targets -- -D warnings`, `cargo nextest run --profile ci`, `cargo test --doc`, and the wasmtime suites on Pulley. |
| `native`, `native-ok`, `native-macos` | The LLVM backend: `clang-23` on every PR, plus the `clang-17` floor on `main` and nightly. `native-ok` is the required check (it passes when every native leg passed or was skipped). `native-macos` uses Apple's toolchain. |
| `wasm32` | The compiler crates for `wasm32-unknown-unknown`. |
| `firmware`, `web-runtime` | The board firmware; the browser runtime. |
| `coq` ([`coq.yml`](../.github/workflows/coq.yml)), `verus` ([`verus.yml`](../.github/workflows/verus.yml)), `proof-gate` ([`proof-gate.yml`](../.github/workflows/proof-gate.yml)) | The verification gates ([`verification.md`](verification.md)). |

The structure lints ([ADR 0046](adr/0046-clean-architecture-and-file-size-policy.md)) run in
`check` on every PR, from [`.github/scripts/`](../.github/scripts/):

| Lint | Fails when |
| --- | --- |
| `file-size.sh` | a file passes 6,000 lines; it warns past 1,000 lines. |
| `gate-paths.sh` | a proof-gate or path-group pattern matches no tracked file, so a rename would switch the gate off. |
| `workspace-docs.sh` | a workspace member's package name is missing from this document. |

`structure-test.sh` runs each lint on a scratch repository and checks that an injected violation
fails it; `changed-test.sh` checks each path group against what its job builds.
`[workspace.lints]` in the root `Cargo.toml` denies the Clippy lints the code already passes.

The design guidance behind them, from ADR 0046, is judged in review and not by a script: plain
data and exhaustive `match` first; a function that reads as `x.verb()` is a method; `trait` and
`dyn` appear at real boundaries; a module is named for its responsibility; a file has at most
6,000 lines and aims for about 1,000.
