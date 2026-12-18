# ADR 0046 — Clean architecture and file-size policy

- Status: accepted (2026-12-16)
- Builds on: [ADR 0037](0037-the-proofs-cover-the-whole-language.md) (the proof gate, which
  CI's structure lints keep pointed at real files).
- Context: the clean-code refactor, milestone A.

## Context

Several files have grown past what a reader can hold: `unify/src/plain.rs` is 25,176 lines, and
51 tracked text files are over 1,000. Splitting them is safe only if the guard rails hold through
the splits: the proof gate must still see `checker/src/infer.rs` once it becomes
`checker/src/infer/`, and nothing may quietly regrow. This ADR states the design the refactor
moves toward and the limits CI enforces.

## Decision

1. **Plain data and free functions.** Types are structs and enums; behaviour is free functions
   over them, with exhaustive `match`. Prefer a function to a method-heavy type.
2. **No `dyn` or trait hierarchies, except at real boundaries**: FFI, hardware (`Board`), a host
   the compiler calls back (`Host`, `SceneSink`), and the query interfaces Verus proofs are
   stated against (`Outside`, `Env`). A trait for one implementation is a function in disguise.
3. **Functional core, imperative shell.** The compiler crates compute values; I/O, clocks and
   processes live in the hosts and the CLI. Errors are values (`Result`, diagnostic lists), not
   panics; user-facing ones still come only from the checker, with spans.
4. **Deep modules with one responsibility.** A module hides a real decision behind a small
   surface. A module imported once is fine when its purpose is clear. Each is named by the
   responsibility it holds, never by its size or position (`part2.rs`).
5. **Rule of three.** An abstraction waits for its third use; two similar pieces of code stay
   two.
6. **One canonical definition per concept.** A type, a table or a list of paths is defined once
   and read everywhere else; CI's path groups (`.github/path-groups`) are one example.
7. **File size.** A file may have at most 6,000 lines; the target is about 1,000. A file is split
   only along a responsibility it holds, never to meet the number. Lockfiles, the vendored WAMR
   (`wamr/vendor/`), generated tables (`proofs/Syntax/Printer/Table.v`) and binaries are exempt.
   A file already over the limit is listed with its line count in
   `.github/structure/file-size-exceptions`; it may shrink but not grow, and its entry leaves
   when it is split.

## Enforcement

CI's `check` job runs these on every PR (`.github/scripts/`):

| Lint | Fails when |
|---|---|
| `file-size.sh` | a file passes 6,000 lines, an excepted file grows past its count, or an exception is stale; warns over 1,000 |
| `gate-paths.sh` | a proof-gate or path-group pattern matches no tracked file, so a rename would switch it off |
| `path-includes.sh` | a new `#[path]` reaches into another crate (12 today; the count only falls) |
| `dyn-trait.sh` | a `trait` or `dyn` site is missing from `.github/structure/dyn-trait-allowlist`, or an entry is stale |

`structure-test.sh` runs each lint on a scratch repository and checks that an injected violation
fails it. `[workspace.lints]` in the root `Cargo.toml` denies the Clippy lints that hold with zero
violations today; a lint joins it once the code passes it.

## Consequences

- The allowlist and the exceptions record today's tree. They are a ratchet: the refactor removes
  entries, and adding one needs a reason in the PR.
- A split of a proof-gated file keeps its gate, because a gated path is a file or a directory of
  the same name (ADR 0037, 2026-12-16 amendment).

## Amendment (2026-12-17): host vocabularies live outside the runtime crate

The shipped hosts' declarations and vocabularies (`goat::host`) are their own crate,
`goat_interface` (`interface/`), which depends only on `goat_checker` and `goat_parser`; `goat`
re-exports it as `goat::host`. Cargo unifies features across a workspace build, and `cli`, `wamr`
and `conformance` turn on `goat`'s `native` feature, so any crate that depends on `goat` links
wasmtime and cranelift into its test binaries. When `goat_testkit` depended on `goat` to reach the
turtle vocabulary (#1180), the share of test executables that linked wasmtime rose from 63 of 166
to 146 of 170. On the Linux CI runners, where each debug binary carries its own debug info, that
exhausted the runner and killed the `check` and `native` jobs. A crate that tests or the compiler
crates depend on therefore does not depend on `goat`.

## Amendment (2026-12-18): borrowed bundles and recursive cores

Two rules for narrowing the big context structs (`Inferer`, `Lower`, `Mono`) to the parts a
function uses (#1139):

- **A borrowed bundle is a view, not a god object.** Where passing the raw parts would exceed
  Clippy's `too_many_arguments`, a family of functions MAY take a struct of borrows that holds
  exactly the parts the family needs, built on demand (for example `Deriver` in mono's
  `structural.rs`, made by `Mono::deriver()`). It owns nothing and lives no longer than the call.
- **A recursive core keeps its whole context.** A function that recurses through all of its
  context, such as the expression cores of mono, lowering and inference, keeps that context as its
  parameter, because its signature then says truthfully that it touches all of it. Such a core is
  split only along a responsibility, never to shorten a signature.
