# Verus proofs for `goat_unify`

The specifications and proofs live **inline** in `unify/src/lib.rs`, inside the same `verus!`
block as the code they are about. There is no second copy to keep in step: on stable cargo the
`verus!` macro erases every `spec`, `proof`, `requires`, `ensures`, `invariant` and `decreases`,
and what is left is the plain Rust the crate always had.

Beside `lib.rs`, four modules of the real unifier sit inside `verus!` and are verified:
`table.rs` (the trail-stamped table), `store.rs` (the checker's substitutions, constraint
tables and id counter, with the abstraction map to the calculus), and the type definitions in
`ty.rs`, `kinds.rs` and `span.rs`. Their functions, impls and tests, and all of
`unify/src/unifier.rs` (the checker's unifier), sit outside `verus!` and are not verified yet;
they have unit tests only. Verus reads them as external code, and `run.sh` passes
`--edition=2024` because they use let chains.

The spike's arena unifier in `lib.rs` stays as a reference until the soundness proof of the real
unifier lands: it holds the only soundness theorem so far (the base-and-function fragment), and
the real store does not carry that theorem yet.

    proofs/verus/install.sh   # once: Verus + its rustc, pinned in PINS
    proofs/verus/run.sh       # verify unify/src/lib.rs (add --time for a breakdown)

## CI

`.github/workflows/verus.yml` (job `verus`, self-hosted `goat-runners`) runs `run.sh` on a PR or
push to main that changes `unify/**`, `proofs/verus/**`, `Cargo.lock` or the workflow, and on
manual dispatch. Any other PR skips the work and reports success, so the check can be required.
There is no schedule. The Verus release is cached on the hash of `PINS`; the rustc comes from
rustup on the pod.

Measured on the runner (2026-12-01, 121 verified, 0 errors; the local count is 178 after the
store and table work, not yet re-measured on the runner):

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

## The store and its invariant (P1)

`Table<V>` (`table.rs`) is the table the checker already used, now verified:

- `wf` holds after `new`, `untracked`, `insert`, `remove`, `view` and `take_newly_bound`. It
  ties the dense cells and the far map to one history per variable (each slot before the trail
  and in write order), keeps a variable in exactly one of the two, bounds the vectors by `u32`,
  and equates the `live` count with the number of variables whose newest write is a value.
- A write takes the next trail position and changes nothing a reader sees at an earlier
  position or for another variable (`write_ensures`). `view(at)` changes no reading. Together
  these say that rolling the view back to a mark and writing on afterwards never disturbs the
  older states, which is the property the unifier's rollback relies on.
- `get` returns what the model (`reading`, the newest slot written before the view's position)
  says, and `is_empty` is true exactly when no variable holds a value.

The proof found a bug in the old table. A variable far from the dense cells went to the far map;
if later writes grew the dense cells over its index, the dense cell (empty) shadowed it, so `get`
returned `None` and `iter` skipped it. The fix keeps a variable where its history
started: a write goes to `far` if the variable is already there, and a read falls back to `far`
when the dense cell is empty. `a_far_variable_stays_found_when_the_dense_cells_grow_over_it`
pins it. The checker allocates variables in increasing order, so the corner was unlikely, not
impossible.

`Store` (`store.rs`) owns the six tables and the id counter; `Unifier` holds one and derefs to
it, so the checker still reads `u.subst`, `u.kinds` and the rest as before. Its operations
(`take_id`, `bind_ty`, `bind_row`, `define_self`, `set_kinds`, `set_row_kinds`, `ban_labels`,
`take_kinds`, `take_row_kinds`, `mark`, `view`) are the code `unifier.rs` calls. `Store::wf`
says, at every trail position of every table:

- a variable that holds a value exists (its id is below `next`, or any id once ids are spent);
- a stored type or row reads (through `typ_of` and `rw_of`) as a `typ` or `row` that mentions
  only variables that exist, binders and presence variables included;
- a kind set names no number kind together with `Appendable`;
- `ids_spent` holds exactly when `next` is `u32::MAX`.

Each operation preserves `wf` given the precondition that its argument fits (`var < limit`,
`typ_below(typ_of(ty), limit)`), grows no earlier reading, and reads back what it wrote
(`typ_at`, `row_at`, `sort_at`, `row_sort_at` at `u32::MAX`). The abstraction map is the family
`typ_at`, `row_at`, `sort_at`, `row_sort_at`, `lacks_at`: the substitution, the sorts and the
lacks sets at a trail position, as the calculus states them.

Not in P1: that the unifier's own code meets the preconditions (that is the soundness proof,
P2), and presence variables bound only to presence types.

## Trusted assumptions

Everything the proofs rest on beyond the Verus kernel:

| Assumption | Where | What it claims |
| --- | --- | --- |
| `check_room` | `lib.rs`, `table.rs` (`external_body`) | returns only if the length is below `u32::MAX`; otherwise it panics. It is one `assert!` |
| vstd specs for `Vec`, `Option`, `u32` arithmetic and `wrapping_add` | `vstd` | the standard library behaves as vstd's `assume_specification`s say |
| vstd specs for `BTreeMap<u32, _>` and its `btree_map_inv` | `vstd::std_specs::btree` | `get`, `insert`, `remove`, `contains_key`, `len` and `is_empty` match the map view, for `u32` keys, whose ordering vstd's `obeys_cmp` axioms cover |
| `#[verifier::external_derive]` on `Ty`, `Row`, `Origin`, `Kinds`, `Span`, `FileId`, `Marks` | `ty.rs`, `kinds.rs`, `span.rs`, `store.rs` | the derived `Clone`, `PartialEq`, `Hash` and `Debug` are ordinary Rust and carry no spec; the proofs never call them on `Ty` or `Row`. `Table::remove` relies on `V::clone` only through vstd's `cloned` |
| `Table::iter`, `Default for Table`, `Default for Store` | `table.rs`, `store.rs` (outside `verus!`) | unverified; `iter` reads through `get` |
| `Unifier`'s other code | `unifier.rs` | unverified. It reaches the store through `Deref`, so a field it or the checker writes directly (`u.next = ...`, `u.lacks.insert(...)`, `mem::take(&mut u.ids_spent)`) bypasses `Store::wf` |
| the abstraction map | `store.rs` | restates `typ` and `row` of `goat.ott` by hand (table below); nothing machine-checks it against Rocq |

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
| `Typ`, `Rw` (`store.rs`) | `typ`, `row` (`Goat_ott.v`) | a function keeps its arguments together (Rocq curries); `Variant` has no Rocq constructor (Rocq models tags with `typ_Grp`); a `mu` binder is a named variable (Rocq uses `typ_Bvar`); `Float`, `Bool`, `Unit`, `String` are `typ_Float`, `typ_Bool`, `typ_Unit`, `typ_String` |
| `typ_of`, `args_of`, `rw_of` | `typ_Var`, `typ_Arrow`, `typ_Record`, `typ_Mu`, `row_Empty`, `row_Var`, `row_Ext`, `row_Maybe` | an `Extend` entry's method flag is erased (ADR 0034); a `Maybe` entry's presence variable becomes `row_Maybe`'s first type, as a `typ_Var`; `Origin` is dropped |
| `typ_below`, `rw_below` | `Ftv_typ`, `Frv_typ` (`GoatDefs.v`), bounded | every variable a type mentions, binders and row variables included, is below a bound: the support of the type lies inside the variables that exist |
| `Kinds::sort` | `sort` (`GoatDefs.v`: `k_Any`, `k_Eq`, `k_Numeric`, `k_Literal`, `k_Quot`) | the finest of the set's kinds that has a sort; `Appendable` and `Ordered` have no sort in `GoatDefs.v` and read as `Any` |
| `Kinds::conflict_free` | none | `Numeric`, `Ordered` and `Literal` exclude `Appendable` (`Kinds::conflicts`) |
| `Store::typ_at`, `row_at` | `tsub`, `rsub` (`GoatDefs.v`) | the substitution at a trail position, partial where the calculus is total (an unbound variable is `None`, not the identity) |
| `Store::sort_at`, `row_sort_at` | `dsort`, `rk_sort` (`denv`, `rkind` in `GoatDefs.v`) | the sort map at a trail position, `Any` outside its support |
| `Store::lacks_at` | `rk_lacks` (`GoatDefs.v`) | the labels a row variable lacks, at a trail position |
| `Store::wf`, `limit` | `supp_ok` (`GoatDefs.v`), loosely | the store's support is inside the variables handed out |
| `Table::reading_at`, `reading`, `holds`, `write_ensures` | none (store semantics) | specify the table, not the calculus |
