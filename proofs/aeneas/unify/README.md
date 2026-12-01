# Aeneas model of `goat_unify`

`Unify.v` is `unify/` translated by Charon and Aeneas (`-backend coq -use-fuel`).
`UnifyProofs.v` states three small lemmas and runs `Print Assumptions`. Nothing here is
in `make -C proofs ci`.

    scripts/aeneas-toolchain.sh     # once
    scripts/aeneas-unify.sh         # translate, post-process, compile Primitives, Goat_ott, Unify, UnifyProofs, UnifySound

The generated file is committed and `aeneas-unify.sh` rewrites it, so `git diff` after a
run shows drift between the crate and the model.

## What Charon or Aeneas rejected, and the fix

| Construct | Failure | Fix |
| --- | --- | --- |
| `#[derive(Debug)]` | Aeneas: `Unreachable` on every derived `fmt` | `#[cfg_attr(not(charon), derive(...))]`; the script passes `--cfg=charon` |
| derived `PartialEq`/`Eq` on enums | Aeneas: `Could not find: @discriminant`, plus a "recursive trait implementation" warning | same `cfg_attr`; the crate no longer compares enums with `==` (`matches!`, and `same_base` for `Base`) |
| `vec![a, b]` | `<[T]>::into_vec` and `MaybeUninit` come out as axioms | kept in the crate; `Primitives.patch` defines `alloc_slice_Slice_into_vec`, and the script drops the two declarations |
| `Vec::pop` (in `rollback`) | declared as an axiom | kept in the crate; `Primitives.patch` defines `alloc_vec_Vec_pop` (and `alloc_alloc_Global`, which Aeneas passes as the allocator) |
| `core::panicking::panic_in_cleanup` | axiom for an unwinding lang item | `charon --exclude`; nothing calls it |
| derived `Clone` | instance lacks the `clone_from` field that `Primitives.v` requires | the script adds `clone_from := fun _ y => Ok y` (every type is `Copy`) |
| `while` loops (`rollback`, `resolve_at`) | `Primitives.v` has no `loop` or `control_flow`; Aeneas takes a fuel argument `n` for the function but never passes it to `loop` or to the loop body; the state lambda is `fun ((a, b) : T)`, which Rocq cannot parse | `Primitives.patch` defines `control_flow` and a fuel-counting `loop`; the script passes `n` and rewrites the lambda to `fun '(a, b)` |
| `Import Primitives.` | Rocq 9 Corelib `result` shadows Aeneas's | `Import Primitives.Primitives.` (as for the toy) |

The Verus copy `proofs/verus/unify.rs` carries the same source edits and still verifies.

## Axioms

`Unify.v` declares none. `Print Assumptions` on a lemma that reads the arena
(`node_is_index_usize`), on `unify_ty_out_of_fuel`, on `unify_ok_or_err` and on `store_unify`
itself lists only `usize_max`, `isize_min`, `isize_max` and the three bounds that relate them to
`u32_max`, `i32_min` and `i32_max`.

## Soundness of the patched primitives

`loop` is a fuel-bounded fixpoint: it returns `Fail_ OutOfFuel` after `n` iterations, so a
program that loops longer than `n` has no `Ok` result in the model. `Vec::pop` removes the last
element, and `into_vec` is the identity on the shared subset type.

## Soundness of the base-and-function fragment

`UnifySound.v` proves, against the generated `Unify.v`, that an error-free `store_unify`
on two nodes of a store satisfying `Inv` returns a store satisfying `Inv` in which both nodes
represent `sbs g A` and `sbs g B` for one substitution `g`, and those types are `teq` (Ott's
`teq` from `Goat_ott.v`). `Rep s i T` says node `i` stands for the calculus type `T`: base
types and arrows, with an unbound variable `v` named `nm v` for an injective `nm`
(`nm_exists` shows one exists). `Inv` holds the facts the code relies on: a variable has one
node, and a bound variable's `bound_at` stamp is below the trail length, so `resolve` follows
every binding. The statement holds for every nat fuel, because running out is an error.

What the proof covers: `resolve` (including that its step cap is never hit, a pigeonhole
over the variables on a binding chain, which needs the occurs check to keep bindings
acyclic), `occurs`, `require_eq`, `bind` and `unify_ty` on nodes that represent base types
and arrows. Nodes that represent records or rows are outside it, and so are `fresh_var`,
`rollback` and the constructors: `store_new` builds its arena with `mk_array` and
`array_to_slice`, which `Primitives.v` leaves as axioms, so `Inv` of a fresh store cannot
be derived from the model.

`Print Assumptions unify_sound` lists only the platform-width constants and their bounds.
