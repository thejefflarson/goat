# Verus proofs for `goat_unify`

The specifications and proofs live **inline** in `unify/src/lib.rs`, inside the same `verus!`
block as the code they are about. There is no second copy to keep in step: on stable cargo the
`verus!` macro erases every `spec`, `proof`, `requires`, `ensures`, `invariant` and `decreases`,
and what is left is the plain Rust the crate always had.

`unify/src/table.rs` (the trail-stamped table the checker's substitutions and constraint
tables use) and `unify/src/unifier.rs` (the checker's unifier over `Ty`, with the types in
`ty.rs` and `kinds.rs`) sit outside `verus!` and are not verified yet; they have unit tests
only. Verus reads them as external code, and `run.sh` passes `--edition=2024` because they use
let chains.

    proofs/verus/install.sh   # once: Verus + its rustc, pinned in PINS
    proofs/verus/run.sh       # verify unify/src/lib.rs (add --time for a breakdown)

## CI

`.github/workflows/verus.yml` (job `verus`, self-hosted `goat-runners`) runs `run.sh` on a PR or
push to main that changes `unify/**`, `proofs/verus/**`, `Cargo.lock` or the workflow, and on
manual dispatch. Any other PR skips the work and reports success, so the check can be required.
There is no schedule. The Verus release is cached on the hash of `PINS`; the rustc comes from
rustup on the pod.

Measured on the runner (2026-12-01, 121 verified, 0 errors):

| | |
| --- | --- |
| verification (`run.sh`) | 4.6 s |
| peak resident size, largest single process (`getrusage` over children; the image has no `/usr/bin/time`) | 466 MiB, against the pod's 6 GiB limit |
| whole job, cold cache (download, sha256 check, rustc and its `rustc-dev`) | 5 min |

A deliberate false `ensures` in `lemma_fun_is_not_eq` failed the job (`postcondition not
satisfied`, 120 verified, 1 error).

## What inline costs

| | Without Verus | Inline |
| --- | --- | --- |
| dependencies of `goat_unify` | none | `vstd` (8 more crates in `Cargo.lock`: vstd, its macros and their parser) |
| clean `cargo build -p goat_unify` (dev, `-j 2`, no sccache) | 0.3 s | 10 s; a rebuild of the crate alone is 0.4 s |
| `cargo build --target wasm32-unknown-unknown` | works | works, unchanged |
| `cargo clippy --all-targets -D warnings` | clean | clean |
| `cargo fmt --check` | formats the crate | passes, but rustfmt does not look inside `verus!`: the body is formatted by hand |

Ghost-only client code (`read_after_write_example`, `unify_var_with_int_example`) is behind
`#[cfg(verus_keep_ghost)]`, so a normal build does not compile it. The crate declares that cfg.
The capacity checks call `check_room`, which panics at the limit; the crate silently wrapped at
2^32 before.

## What Verus forced in the executable code

| Construct | Result |
| --- | --- |
| `?`, `is_none`, `is_empty`, `Result::err`, `&[T]` parameters | Accepted by this release; the crate uses them. |
| `Vec::pop` in `match`, `vec![a, b]`, `matches!`, derived `PartialEq` | Accepted (vstd specs). |
| `as u32` / `as usize` casts | Accepted; the proof needs the vector lengths bounded. |
| `v[i]` and `v[i] = x` | Accepted; each becomes a precondition that `wf` discharges. |
| unbounded `while` | Needs `invariant` and `decreases`. |
| recursion | Needs `decreases fuel` (and `fuel, 0` / `fuel, 1` for the `occurs` / `occurs_either` pair). |
| `u32` ids from `len() as u32` | The proof needs `len < u32::MAX`; `push`, `fresh_var`, `bind` and `require_eq` call `check_room` first, which panics at the limit. The crate silently wrapped at 2^32 before. |
| `&mut self` in `ensures` | Written `final(self)`. |
| private fields in a public contract | Not allowed; `closed spec fn` accessors stand in. |

## What is proved

- `wf`: every id and variable stored in the arena points inside it, the parallel vectors have one
  length, no vector outgrows `u32`, and the bindings are consistent with the trail. Every
  constructor, `rollback` and all of `unify_*`, `bind`, `require_eq` preserve it, which also
  proves the absence of out-of-bounds indexing, overflow and non-termination.
- `wf` includes two facts about bindings that the soundness proof needs. A bound variable has its
  `Bound` entry in the trail at position `bound_at`. A variable is bound to a node whose own
  variable, if still bound, was bound later. Together they make chains of bound variables repeat
  no variable, so `resolve_at`'s `len + 1` step cap is never hit (`lemma_resolve_short`).
- `extends`: every call grows the arena without changing a node or rebinding a bound variable.
- `resolve_at` equals a recursive spec, `resolve_spec`, and `resolve` returns a stuck node
  (not a variable, or an unbound one).
- The calculus on the base-and-function fragment, with unbound variables: `teq`, `sat`, with
  `lemma_teq_refl/sym/trans`, `lemma_teq_is_structural_equality`, `lemma_sat_respects_teq`,
  `lemma_fun_is_not_eq`.
- **Soundness** on that fragment. `Store::den(id, n)` reads a node as a `Ty`, `n` levels deep
  (`None` for a record, a row, or a type deeper than `n`). `unify` and `unify_with_fuel`
  ensure that on `Ok`, `final.teq_at(a, b, fuel)`: the two inputs read, in the final store, as
  `teq` types (or as the same non-type). The proof has no assumption about the inputs. The core
  is `lemma_den_eq_mono`: readings that agree stay equal when bindings are added, which is what
  lets the second recursive call of `unify_ty` not undo the first.
- `unify_var_with_int_example` shows the statement is not vacuous: after `unify(var, int)` succeeds,
  the variable reads as `Int`.

Not proved:

- That a successful unify leaves finite types. `den` is cut off at depth `fuel`, so a cyclic
  binding would read as `None` on both sides. The occurs check is only used for what the
  proof needs: a variable is never bound to itself.
- `Eq`-sort soundness (an `Eq` variable never reads as a function), rows and records, and that
  the final store is the most general one.

## Relation to the Rocq calculus

`teq` restates the syntax-directed rules of `proofs/goat.ott` (`teq_int`, `teq_float`,
`teq_bool`, `teq_string`, `teq_arrow` with one argument), plus reflexivity on variables. Rocq
states `teq_sym` and `teq_trans` as rules; here they are lemmas, because the fragment's `teq` is
already an equivalence. `sat` restates `GoatDefs.v`'s `sat` for sorts Any and Eq; a variable
satisfies only Any because `Ty::Var` does not record its sort. Missing from the fragment: Unit,
`mu`, bound variables, multi-argument arrows, rows and `teq_swap`. The restatement is by hand;
nothing checks it against Rocq. ADR 0044's amendment requires that the audit be redone, by
reading both sides, on every change to a Verus spec function or to the Ott or `GoatDefs.v` rule
it restates; the table below is what the reviewer checks.

| Verus spec fn | Rocq source |
| --- | --- |
| `teq` | `teq_int`, `teq_float`, `teq_bool`, `teq_string`, `teq_arrow` (`goat.ott`) |
| `sat` | `sat` (`GoatDefs.v`) |
| `den`, `teq_at` | none: the reading of an arena node as a `Ty` |
