# Verus verification copy of `goat_unify`

`unify.rs` is `unify/src/lib.rs` inside `verus! { }` with specifications and
proofs added. It is not a crate: stable cargo never sees it, so `goat_unify`
keeps no dependencies and still builds for `wasm32-unknown-unknown`.

    proofs/verus/install.sh   # once: Verus + its rustc, pinned in PINS
    proofs/verus/run.sh       # verify (add --time for a breakdown)

## Why a copy

Inline `verus!` in the crate works on stable cargo (the macro erases ghost code
when Verus is not driving rustc) but costs a `vstd` dependency and about twenty
proc-macro crates in the workspace lockfile, and puts the whole crate body
inside a macro that rustfmt and clippy cannot see into. The copy keeps both
out. The price is drift: the executable lines of `unify.rs` must match
`lib.rs`. Compare them with

    grep -vxFf proofs/verus/unify.rs unify/src/lib.rs

which prints only the lines of `lib.rs` that `unify.rs` changed (signatures that
name their result, the two loop headers, the crate attributes, the test module).

## What Verus forced

Everything below is an edit to the executable code; nothing else in the bodies
changed.

| Construct | Result |
| --- | --- |
| `?` | Accepted by this release. The crate's `#![allow(clippy::question_mark)]` is only for Aeneas's sake. |
| `Vec::pop` in `match` | Accepted (vstd spec). |
| `vec![a, b]` | Accepted. |
| `matches!` | Accepted. |
| derived `PartialEq`, `==` on enums | Accepted, including as a match guard. |
| `as u32` / `as usize` casts | Accepted; the proof needs the vector lengths bounded (below). |
| `v[i]` and `v[i] = x` | Accepted; each becomes a precondition, which the `wf` invariant discharges. |
| unbounded `while` | Needs `invariant` and `decreases`. |
| recursion | Needs `decreases fuel` (and `fuel, 0` / `fuel, 1` for the `occurs` / `occurs_either` pair). |
| `u32` ids from `len() as u32` | Proof needs `len < u32::MAX`; `push`, `fresh_var`, `bind` and `require_eq` now call `capacity_exhausted()` (a trusted, diverging `external_body` panic) first. The crate silently wrapped at 2^32 before. |
| `&mut self` in `ensures` | Must be written `final(self)` (the new mutable-reference model). |
| private fields in a public contract | Not allowed; `closed spec fn` accessors stand in. |

## What is proved

- `wf`: every id and variable stored in the arena points inside it, the parallel
  vectors have one length, and no vector outgrows `u32`. Every constructor,
  `rollback` and all of `unify_*`, `bind`, `require_eq` preserve it, which also
  proves the absence of out-of-bounds indexing, overflow and non-termination.
- `unify*` only grow the arena and keep every old node unchanged (`grows`, `keeps`).
- `resolve_at` equals a recursive spec, `resolve_spec`.
- Read after write: `lemma_read_after_push`, and `read_after_write_example`
  (client code that writes a node, writes more, and reads the first back).
- Resolve of a bound variable: `lemma_resolve_bound_var`,
  `lemma_resolve_unbound_var`; a fresh variable resolves to itself (in the example).
- The calculus on the base-and-function fragment: `teq`, `sat`, with
  `lemma_teq_refl/sym/trans`, `lemma_teq_is_structural_equality`,
  `lemma_sat_respects_teq`, `lemma_fun_is_not_eq`.

Not proved: that `unify` success implies `teq` of the denoted types. That is the
real soundness theorem; the specs here do not yet connect the arena to `Ty`.

## Relation to the Rocq calculus

`teq` restates the syntax-directed rules of `proofs/goat.ott` (`teq_int`,
`teq_float`, `teq_bool`, `teq_string`, `teq_arrow` with one argument). Rocq
states `teq_sym` and `teq_trans` as rules; here they are lemmas, because the
fragment's `teq` is already an equivalence. `sat` restates `GoatDefs.v`'s `sat`
for sorts Any and Eq: a base type satisfies both, a function only Any. Missing
from the fragment: Unit, `mu`, bound variables, multi-argument arrows, rows
and `teq_swap`. The restatement is by hand; nothing checks it against Rocq.
