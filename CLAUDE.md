# goat

A typed, GC-free, embeddable scripting language for creative coding — kids start
with a turtle. See `docs/plan.md` for the roadmap and `docs/adr/` for the
decisions that are expensive to reverse.
`docs/architecture.md` maps the crates and the pipeline; `docs/verification.md` explains
the proof stack.

## Comments: keep them to a minimum

**The source should read as clearly as the language it implements.** Reach for a
clearer name, a smaller function, an extracted constant, or a type that makes the
wrong state unrepresentable *before* you reach for a comment.

- Do **not** write a comment that restates what the code already says.
- A comment earns its place only for what code cannot express: a non-obvious
  *why*, a deliberate tradeoff and its cost, a platform fact, a dated citation.
- Prefer one short line at the load-bearing spot over a paragraph, and over
  decorative `///`/`//!` banners on every item.
- If you can't name what a reader would get wrong without the comment, delete it.

## Code structure

[ADR 0046](docs/adr/0046-clean-architecture-and-file-size-policy.md) is the
design the code follows: plain data and free functions with exhaustive `match`,
traits and `dyn` only at real boundaries, a functional core in an imperative
shell, errors as values, deep single-responsibility modules, the rule of three,
and one canonical definition per concept.

- A file MUST NOT pass 6,000 lines and SHOULD stay near 1,000. Split only along
  a responsibility, and name the module for it.
- A new `trait` or `dyn` MUST be a real boundary and go in
  `.github/structure/dyn-trait-allowlist`; the CI structure lints
  (`.github/scripts/`) enforce both rules.

## Working norms

- **Branches.** Mainline is `main`. Work on short-lived feature branches off
  `main`, open a PR to `main`, and merge on green.
- **Tracker.** GitHub issues (`thejefflarson/goat`). Decisions that outlive a
  ticket go in `docs/adr/`.
- **Gates (CI-enforced).** `cargo fmt --all -- --check`,
  `cargo clippy --all-targets -- -D warnings`, and the tests must all be green
  before a PR merges. CI runs the tests with `cargo nextest run --profile ci`
  plus `cargo test --doc` (nextest skips doctests); locally prefer
  `cargo nextest run` — it runs test binaries in parallel and is several times
  faster than `cargo test`, which still works. Config is `.config/nextest.toml`.
  `coq`, `proof-gate` and `verus` are required too (ADR 0037, ADR 0044).
  `verus` reports on every PR and verifies only when `unify/**`,
  `proofs/verus/**` or `Cargo.lock` changed; a change to `unify/**` needs it
  green.
- **Proof-gate waiver.** Agents MAY apply the `no-semantics-change` label
  themselves (owner-authorized, 2026-11-14) when a PR touches a gated file but
  changes no typing rule, grammar or evaluation semantics, for example a
  diagnostic's wording, a performance change, or a host-reason rejection outside
  the calculus. It does **not** cover `unify/**`, which needs Verus to pass
  (ADR 0037, 2026-12-03 amendment). The PR body MUST carry a
  `No semantics change:` line saying why.
- **Proof gate (ADR 0037).** A PR that changes `grammar/goat.peg`,
  `checker/src/{infer,lower,ty}` (the `.rs` file or a directory of that name)
  or `prelude/prelude.goat` must also change `proofs/` (the calculus's rule and
  its soundness case, or the certificate clause; ADR 0037, 2026-12-19
  amendment). The `proof-gate` check
  (`.github/scripts/proof-gate.sh`) waives this only for a PR with the
  `no-semantics-change` label and a body line starting `No semantics change:`
  followed by the reason. `unify/**` and `cert/**` are gated by `verus`
  instead. The `coq` check runs on every PR and skips its build when nothing it
  depends on changed.
- **CI path groups.** Which changed paths wake which job is defined once, in
  `.github/path-groups`; every workflow asks `.github/scripts/changed.sh
  <group>`. A new crate or a new file a job reads MUST be added there.
- **Errors come only from the checker**, with one deliberate exception: mono may
  raise a spanned *resource-limit* diagnostic ("program too complex") when a
  well-typed program would explode monomorphization — a resource bound, not a
  type or logic error. Otherwise a user never sees an error from mono/MIR/codegen
  — those failing is an internal compiler bug. Every user-facing diagnostic
  carries a source span.
- **Tests.** Every feature gets a checker test and, where it runs, an
  end-to-end run test. Examples go in `examples/`.
- **Portability.** The compiler crates (`parser`, `checker`, `unify`, and the
  future `mir`/`wasm`) must build for `wasm32-unknown-unknown` — keep native-only deps
  (wasmtime, filesystem, `cc`) out of them.
- **Worktrees.** All work MUST live inside this repo. Create every git worktree
  under `.claude/worktrees/` (gitignored, so it never shows in `git status`) —
  never as a sibling directory like `../goat-worktrees/`. A worktree is only a
  checked-out directory; the branch and its commits live in this repo's `.git`
  regardless, so an in-repo worktree loses nothing and keeps the tree self-
  contained.
- **Local Rocq toolchain.** The opam root for building the `proofs/` development
  lives at `coq-toolchain/` in the main checkout's root, i.e.
  `/Users/jeff/dev/goat/coq-toolchain` (gitignored — it is ~1 GB and must never be
  committed). An opam root records absolute paths and breaks when moved, so a
  fresh root is **rebuilt in place** at that path, never relocated from
  elsewhere. The switch is `rocq-9`: OCaml 4.14.2, `opam install coq.9.1.1
  ott.0.34` (Rocq 9.1.1; `coq` is the compatibility metapackage that pulls in
  `rocq-core`, and metalib depends on it), then `opam pin add -n coq-metalib
  <plclub/metalib>#144ddcd0fff6717229140314cf559d85fad6eae0` and `opam install
  coq-metalib`. Build with `opam exec --switch=rocq-9 -- make -C proofs ci`. Rocq
  9.2 and 9.3 do not work yet: metalib's `CoqListFacts.v` fails to compile on
  them. CI runs the same switch on the self-hosted runner image
  (`.github/workflows/coq.yml`), so nothing in the repo depends on this local
  toolchain; it is a convenience for running `make -C proofs ci` locally. Set
  `OPAMROOT` to that directory when it is not the default.
- **Compiled-proof cache.** `make -C proofs coq` (so `ci`) restores each
  unchanged file's `.vo` from `.coq-cache/` at the main checkout's root
  (gitignored; shared by every worktree) before compiling and saves new ones
  after, so a fresh worktree does not rebuild from scratch. Keys hash a file,
  its transitive `Require`s and the Rocq version. `COQ_CACHE=0` turns it off;
  `proofs/cache.sh status|prune` manage it (`proofs/README.md`, "Compiled-proof
  cache").
- **Local Verus toolchain.** A prebuilt Verus release (with its bundled Z3) and
  the rustc it links against are pinned, with per-platform sha256, in
  `proofs/verus/PINS`. `proofs/verus/install.sh` installs them into
  `/verus-toolchain/` at the repo root (gitignored) and installs that rustc
  through rustup. Goat itself stays on stable: there is no repo-root
  `rust-toolchain.toml`, and Verus selects its rustc with `RUSTUP_TOOLCHAIN`.
  `proofs/verus/run.sh` verifies `unify/src/lib.rs` in place: the specs and
  proofs sit inline in its `verus!` block (see `proofs/verus/README.md` and ADR
  0044's 2026-12-01 amendment). A change to `unify/**` needs Verus to pass; the
  `no-semantics-change` waiver does not cover it. CI runs it as `.github/workflows/verus.yml`.
