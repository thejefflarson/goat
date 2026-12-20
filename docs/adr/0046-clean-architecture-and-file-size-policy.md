# ADR 0046 — Code structure guidance and the file-size limit

- Status: accepted (2026-12-16); revised 2026-12-19 to state guidance, not rules.
- Builds on: [ADR 0037](0037-the-proofs-cover-the-whole-language.md) (the proof gate, which
  CI's structure lints keep pointed at real files).
- Context: the clean-code refactor, milestone A.

## Context

Several files had grown past what a reader can hold: `unify/src/plain.rs` was 25,176 lines, and
51 tracked text files were over 1,000. Splitting them is safe only if the guard rails hold through
the splits: the proof gate must still see `checker/src/infer.rs` once it becomes
`checker/src/infer/`, and nothing may quietly regrow. The first version of this ADR also tried to
enforce taste with scripts (an allowlist of `trait` and `dyn` sites, a count of cross-crate
`#[path]` includes). A script cannot tell a real boundary from a convenient one, so the taste
rules are guidance that review applies, and CI keeps only the checks that have a right answer.

## Decision

These are guidance. A reviewer applies them with judgement, and a departure needs a reason in
the PR, not an exception list.

1. **Plain data and exhaustive `match` first.** Types are structs and enums, and a `match` over
   them names every case. A function that reads as `x.verb()` is a method on `x`. A long
   argument list (more than about five) becomes a struct, or a method on the part that owns the
   state. Pass a whole value, not its fields. A big type MAY group its state into named parts,
   and a part is passed alone only when a disjoint borrow needs it.
2. **Traits and `dyn` at real boundaries.** FFI, hardware (`Board`), a host the compiler calls
   back (`Host`, `SceneSink`), and the query interfaces Verus proofs are stated against
   (`Outside`, `Env`) are boundaries. A trait with one implementation is a function in disguise.
   Review checks this; no script does.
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
7. **File size is the one hard limit.** A file may have at most 6,000 lines; the target is about
   1,000. A file is split only along a responsibility it holds, never to meet the number.
   Lockfiles, the vendored WAMR (`wamr/vendor/`), generated tables
   (`proofs/Syntax/Printer/Table.v`) and binaries are exempt.

## Enforcement

CI's `check` job runs these on every PR (`.github/scripts/`):

| Lint | Fails when |
|---|---|
| `file-size.sh` | a file passes 6,000 lines; warns over 1,000 |
| `gate-paths.sh` | a proof-gate or path-group pattern matches no tracked file, so a rename would switch it off |
| `workspace-docs.sh` | a workspace member's package name is missing from `docs/architecture.md` |

`structure-test.sh` runs each lint on a scratch repository and checks that an injected violation
fails it. `[workspace.lints]` in the root `Cargo.toml` denies the Clippy lints that hold with zero
violations today; a lint joins it once the code passes it.

## Consequences

- A split of a proof-gated file keeps its gate, because a gated path is a file or a directory of
  the same name (ADR 0037, 2026-12-16 amendment).
- Nothing mechanical stops a needless trait or a long argument list; reviewers do.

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
