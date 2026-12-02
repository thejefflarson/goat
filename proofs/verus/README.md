# Verus proofs for `goat_unify`

The specifications and proofs live **inline** in `unify/src/*.rs`, inside `verus!` blocks next
to the code they are about. There is no second copy to keep in step: on stable cargo the
`verus!` macro erases every `spec`, `proof`, `requires`, `ensures`, `invariant` and `decreases`,
and what is left is the plain Rust the crate always had.

Four modules of the real unifier sit inside `verus!` and are verified: `table.rs` (the
trail-stamped table), `store.rs` (the checker's substitutions, constraint tables and id counter,
with the abstraction map to the calculus), `plain.rs` (the plain fragment of the unifier and its
soundness theorem), and the type definitions in `ty.rs`, `kinds.rs` and `span.rs`. Their
impls and tests, and the rest of `unify/src/unifier.rs` (everything outside the plain
fragment), sit outside `verus!` and are not verified yet; they have unit tests only. Verus reads
them as external code, and `run.sh` passes `--edition=2024` because they use let chains.
`unify/src/lib.rs` only declares the modules.

The spike's arena unifier, which held the only soundness theorem until P2 (base types and
functions over a toy arena), is gone: `plain.rs` proves the same fragment over the real store
and the real `Ty`.

    proofs/verus/install.sh   # once: Verus + its rustc, pinned in PINS
    proofs/verus/run.sh       # verify the crate (add --time for a breakdown)

## CI

`.github/workflows/verus.yml` (job `verus`, self-hosted `goat-runners`) runs `run.sh` on a PR or
push to main that changes `unify/**`, `proofs/verus/**`, `Cargo.lock` or the workflow, and on
manual dispatch. Any other PR skips the work and reports success, so the check can be required.
There is no schedule. The Verus release is cached on the hash of `PINS`; the rustc comes from
rustup on the pod.

Measured on the runner (2026-12-01, 121 verified, 0 errors; the local count is 160 after the
plain unifier replaced the arena spike, P3 added most-generality and the occurs check, and P4a
added records, about 4 s of verification, not yet re-measured on the runner):

| | |
| --- | --- |
| verification (`run.sh`) | 4.6 s |
| peak resident size, largest single process (`getrusage` over children; the image has no `/usr/bin/time`) | 466 MiB, against the pod's 6 GiB limit |
| whole job, cold cache (download, sha256 check, rustc and its `rustc-dev`) | 5 min |

A deliberate false `ensures` failed the job (`postcondition not satisfied`, 120 verified,
1 error) when the arena spike was still in the crate.

## What inline costs

| | Without Verus | Inline |
| --- | --- | --- |
| dependencies of `goat_unify` | none | `vstd` (8 more crates in `Cargo.lock`: vstd, its macros and their parser) |
| clean `cargo build -p goat_unify` (dev, `-j 2`, no sccache) | 0.3 s | 10 s; a rebuild of the crate alone is 0.4 s |
| `cargo build --target wasm32-unknown-unknown` | works | works, unchanged |
| `cargo clippy --all-targets -D warnings` | clean | clean |
| `cargo fmt --check` | formats the crate | passes, but rustfmt does not look inside `verus!`: the body is formatted by hand |

Ghost-only items (the spec types `Typ`, `Rw`, `Sort`, and the imports of spec functions) are
behind `#[cfg(verus_keep_ghost)]`, so a normal build does not compile them. The crate declares
that cfg. The capacity checks call `check_room`, which panics at the limit; the crate silently
wrapped at 2^32 before.

## What Verus forced in the executable code

| Construct | Result |
| --- | --- |
| `?`, `is_none`, `is_empty`, `Result::err`, `&[T]` parameters | Accepted by this release; the crate uses them. |
| `Vec::pop` in `match`, `vec![a, b]`, `matches!`, derived `PartialEq` | Accepted (vstd specs). |
| `as u32` / `as usize` casts | Accepted; the proof needs the vector lengths bounded. |
| `v[i]` and `v[i] = x` | Accepted; each becomes a precondition that `wf` discharges. |
| unbounded `while` | Needs `invariant` and `decreases`. |
| recursion | Needs `decreases`. The plain unifier recurses on a `fuel` that it hands to the rest of the unifier when it runs out, so the real code needs no depth bound of its own. |
| a quantifier inside a recursive spec function | Its trigger does not fire on the function's own fuel-indexed copy, so `eqv` and `reads` keep the pairwise argument check in a second recursive function (`eqv_args`, `reads_args`) and prove the quantified form separately. |
| `unsafe` | `assume_specification` expands to `unsafe`, which `#![forbid(unsafe_code)]` rejects; `copy_ty` is an `external_body` function instead. |
| `u32` ids from `len() as u32` | The proof needs `len < u32::MAX`; `push`, `fresh_var`, `bind` and `require_eq` call `check_room` first, which panics at the limit. The crate silently wrapped at 2^32 before. |
| `&mut self` in `ensures` | Written `final(self)`. |
| private fields in a public contract | Not allowed; `closed spec fn` accessors stand in. |

## What is proved

`unify_plain` (`plain.rs`) is the plain fragment of `Unifier::unify_ty`: variables, constructors
(`Int`, `Float`, `Str`, `Bool`, `Unit`), functions, and closed records whose rows line up (P4a,
below), over the real `Store` and the real `Ty`.
`Unifier::unify_ty` calls it first, and hands the pair to the rest of the unifier
(`Unifier::unify_node`, the unchanged old code) through `Outside::escape` whenever the pair
leaves the fragment. The pair leaves it when:

- either head is a variant or a recursive type;
- both heads are records and `same_shape` fails: a row has a row variable or an entry of
  uncertain presence (`Row::Var`, `Row::Maybe`), the two rows have different labels or the same
  labels in a different order, or a pair of method flags is not the same constant (`PLAIN` and
  `PLAIN`, or `METHOD` and `METHOD`);
- the variable to bind has kinds, or the occurs check hits (which ties a knot or raises a cycle).
  The check is `occurs_plain`, verified: it walks the type through the substitution, through
  functions and through the fields of closed records, and answers "hit" also when it meets a
  variant, a recursive type, or a record with a row variable or an uncertain entry, or runs
  past `OCCURS_WORK` nodes or `OCCURS_DEPTH` levels, so "no hit" is a proof that no reading of
  the type ends in the variable. The old `occurs_deep` also looked inside the rest; a pair that
  needs that goes to the old code, which does it as before;
- a receiver variable is being defined (`self_defs` is not empty);
- the recursion is 256 deep (the rest of the unifier restarts it).

Theorem, for a call `unify_plain(store, out, a, b, fuel)` whose inputs mention only variables
that exist (`typ_below(typ_of(a), limit)`). Below, `sg` ranges over every substitution
(`Subst`, a map from variables to types), `apply(sg, t)` is `t` with its variables replaced
(a record, variant or recursive type is left alone), `respects(sg, s)` says `sg` extends the
store's bindings (each bound variable stands for what its binding stands for), and
`unifies(sg, a, b)` says `teq(apply(sg, a), apply(sg, b))`:

- always: the store stays well formed (`wf`) and read as of now (`now`), and no id is lost
  (`limit` does not shrink);
- if `r.plain` (no pair escaped): `good(old, final)`, which says the substitution only grew
  (`extends`: every binding of the old store is still there), no kind changed
  (`final.kinds == old.kinds`, so every sort at every trail position is as before), no id was
  handed out, and every variable the call bound was unbound and of sort `Any` before
  (`binds_only_any`);
- if `r.plain && r.clean` (no failure was raised either): `sound(final, a, b)`, which says
  `eqv(final, a, b, n)` for every depth `n`;
- if `r.plain`, most general: every `sg` that `respects` the old store and `unifies` the inputs
  `respects` the final store. This holds also when a failure was raised (`too_complex`, or a
  clash or arity failure, where the claim below makes it vacuous). `lemma_factors` turns it into
  the usual form: `reads(final, t, u, n)` (the final store reads `t` as the finite type `u`)
  gives `apply(sg, t) == apply(sg, u)`, so `sg` is `sg` composed with the final substitution;
- if `r.plain && r.refuted` (a clash or an arity failure was raised): no `sg` that `respects`
  the old store `unifies` the inputs, so there is no unifier to be more general than;
- if the old store is finite (`fin`: every type reads as a finite type, that is, no chain of
  bindings is endless and no type contains itself) and `r.plain`: the final store is finite.
  `lemma_finite_unifier` then says that two types made equal (`sound`) read as one finite
  type.

`eqv` reads each side through the substitution (`res`: follow bindings until a constructor or an
unbound variable) and compares heads. Two functions are equal when their arguments and results
are, to one level less; any other pair of heads is equal when it is the same type; so an unbound
variable equals only itself. `lemma_reads_agree` links this to `teq`: if both sides also read as
finite types (`reads`, which substitutes bindings to depth `n`), those types are `teq`, which on
this fragment is structural equality. The proof of the theorem has no assumption about the
inputs besides existence of their variables.

The core lemmas are `lemma_eqv_ext` (readings that agree keep agreeing when bindings are
added, which is what lets the second recursive call not undo the first), `lemma_bind_sound`
(binding the unbound variable one side reads as, to the head of the other side, makes the two
read the same), and `lemma_func_sound`. For most-generality, `lemma_apply_res` (a substitution
that extends the store treats a type as it treats its head), `lemma_func_unifies` (one that
makes two functions the same makes their parts the same) and `lemma_clash`. For finiteness,
`lemma_fin_bind`: binding a variable to a type that no finite reading ends in the variable
(`occ_free`, which `occurs_plain` proves) keeps every type finite.

What the theorem does not say:

- That the types are finite unless the old store is. A chain of bindings that never ends reads
  as any type (`res` is `None`, and `eqv` is true), and `reads` is then false on both sides.
  The theorem is conditional: `fin(old)` gives `fin(final)`. That `fin` holds when a top-level
  unification starts is trusted (see the table): the old code's occurs check and knot tying
  keep it, and a plain call, which this crate proves, cannot break it.
- Anything about a call where a pair escaped. The rest of the unifier is trusted only to keep
  the store well formed (see the table of trusted assumptions); it may rebind, change kinds and
  take ids.
- Anything about variants, recursive types, a record whose row has a row variable or an entry of
  uncertain presence (P4b), or about a variable that has kinds (P5). Those pairs escape.
- Anything about a substitution that treats a variant or recursive type other than as a
  constant: `apply` leaves one alone, so a substitution counts only if it does too. The row
  variable of an open record is left alone as well, because the row substitution is not modelled
  yet.
- Anything about records that line up only after reordering. `req_swap` equates `{x, y}` and
  `{y, x}`; `eqv_rw` and `teq` do not, and such a pair escapes. So `eqv` is a sufficient
  condition for `req`, and `unifies` is "makes the two types the same type with the labels in
  the order written", not the calculus's `req`-closed equivalence. The most-general and
  failure claims are about that relation: a substitution that equates two records only through
  a swap is outside what they cover.

### Records (P4a)

Two heads that are records go to `unify_rows` once `same_shape` holds, which unifies the rows
entry by entry and in order, field against field (`unify_plain` on `(field_a, field_b)`, so the
failures come in the order the old `unify_row` raises them), and carries on past a failed field.
The theorem holds for it as for functions, with `eqv_rw` for `eqv` and `unifies_rw` for `unifies`:

- `eqv_rw(s, ra, rb, n)`: two extensions with the same label are equal when their fields read the
  same (`eqv`, to `n` levels) and their rests are equal; any other pair of rows is equal when it is
  the same row. `eqv` calls it for two records, one level down.
- `unifies_rw(sg, ra, rb)`: `apply_rw(sg, ra) == apply_rw(sg, rb)`, where `apply_rw` applies `sg`
  to the field of each `Ext` and `Maybe` entry and leaves a row variable alone.
- `reads_rw` and `occ_rw` extend `reads` and `occ_free` to closed rows, so finiteness
  (`lemma_fin_bind`) and `lemma_factors` cover records: a variable binds to a closed record
  exactly when `occurs_plain` walks every field of it and finds no hit.
- A clash between a record and a function, a constant, or `Unit` is raised and `refuted` as for
  any two heads; the record's row is not looked at.

What the code does that no proof checks: the method flag of each entry (ADR 0034) is erased from
`Typ`, so the proofs never see it. `same_shape` admits a pair only when both flags are the same
constant, in which case the old `unify_method` changes nothing and `unify_rows` does not call it;
a flag that is a variable, or two constants that differ, sends the whole pair to the old code.
`checker/tests/equivalence.rs` covers that equivalence, as it does the order of decisions.

The rest of the unifier is not called when a pair is plain, so a plain call raises only the
failures `unify_plain` itself raises (`clash`, `arity`, `too_complex`). The unit tests in
`unifier_tests.rs` (`plain_fragment`) pin each of those, and each escape.

Behaviour is unchanged by construction: `unify_plain` makes the same decisions in the same order
as the old `unify_ty` for every pair it keeps (the swap that binds the newer variable to the
older, the budget check before the occurs check before the kinds check, the argument pairs
unified as `(b_i, a_i)`, then the result), and a pair it does not keep reaches the old code
whole. `checker/tests/equivalence.rs` is the gate for that claim.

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
it read-only, so the checker reads `u.subst`, `u.kinds` and the rest as before and writes them
only through the store's operations (`take_id`, `bind_ty`, `bind_row`, `define_self`,
`remove_self`, `set_kinds`, `set_row_kinds`, `ban_labels`, `take_kinds`, `take_row_kinds`,
`take_bound_tys`, `take_bound_rows`, `forget_new_kinds`, `skip_ids_to`, `report_spent`, `mark`,
`view`), which are the code `unifier.rs` and the checker call. The ids the checker reports as
spent are a flag beside `ids_spent` (`spent_reported`), so reporting them does not break
`ids_spent <==> next == u32::MAX`. `Store::wf`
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

P2 shows that the plain unifier meets the preconditions of the operations it calls (a variable
it binds is below `limit`; the type it binds mentions only variables below `limit`). Not
proved: that the rest of the unifier and the checker meet them, and that presence variables are
bound only to presence types.

## Trusted assumptions

Everything the proofs rest on beyond the Verus kernel:

| Assumption | Where | What it claims |
| --- | --- | --- |
| `check_room` | `table.rs` (`external_body`) | returns only if the length is below `u32::MAX`; otherwise it panics. It is one `assert!` |
| vstd specs for `Vec`, `Option`, `u32` arithmetic and `wrapping_add` | `vstd` | the standard library behaves as vstd's `assume_specification`s say |
| vstd specs for `BTreeMap<u32, _>` and its `btree_map_inv` | `vstd::std_specs::btree` | `get`, `insert`, `remove`, `contains_key`, `len` and `is_empty` match the map view, for `u32` keys, whose ordering vstd's `obeys_cmp` axioms cover |
| `#[verifier::external_derive]` on `Ty`, `Row`, `Origin`, `Kinds`, `Span`, `FileId`, `Marks` | `ty.rs`, `kinds.rs`, `span.rs`, `store.rs` | the derived `Clone`, `PartialEq`, `Hash` and `Debug` are ordinary Rust and carry no spec; the proofs never call them on `Ty` or `Row`. `Table::remove` relies on `V::clone` only through vstd's `cloned` |
| `Table::iter`, `Default for Table`, `Default for Store` | `table.rs`, `store.rs` (outside `verus!`) | unverified; `iter` reads through `get` |
| `copy_ty` | `plain.rs` (`external_body`) | `Ty::clone` returns a type that reads as the original (`typ_of(r) == typ_of(*t)`); the derived `Clone` copies every field |
| `same_label` | `plain.rs` (`external_body`) | `String`'s `==` returns whether the two labels are equal as character sequences (`a@ == b@`) |
| method flags of equal constants | `plain.rs` (`same_shape`), `unifier.rs` | the old `unify_method` does nothing for two flags that are both `PLAIN` or both `METHOD`, so `unify_rows` may skip it. Unverified; the equivalence gate covers it |
| `Outside::entry_start`, `entry_done` | `plain.rs` (trait), `unifier.rs` | read and write the raised-failure log (`settled`, the element note); they take no store, so they cannot change it |
| `Outside` and its implementation `Rest` | `plain.rs` (trait), `unifier.rs` (outside `verus!`) | `within_budget`, `too_complex`, `clash` and `arity` leave the store as it was (`Rest::with` swaps it in for the call and swaps it back). `escape`, which runs the old `unify_node`, leaves the store well formed (`wf`), read as of now, with `limit` no smaller. Nothing else is assumed of `escape`: it may rebind a variable, change kinds, or take ids, so a call that escaped claims no soundness |
| finite store at entry | `Unifier::unify_ty`, the checker | the store is finite (`fin`) when a top-level unification starts. A plain call keeps it (proved), the old code is trusted to keep it with its occurs check and knot tying, and the checker's own `bind_ty` calls are trusted to bind only where the occurs check passed. The theorem is an implication, so a store that is not finite voids only the finiteness claim, not the other claims |
| entry preconditions | `Unifier::unify_ty`, the checker | the types handed to `unify` mention only variables that exist (`typ_below`), the checker's own writes through `Store::bind_ty`, `bind_row`, `set_kinds`, `set_row_kinds`, `define_self` and `ban_labels` meet those operations' `requires` (a variable below `limit`, a stored type whose variables exist, a conflict-free kind set), and `Store::now` holds while the checker unifies (`view` is used to render messages, then `view_now`). Rust does not check a `requires` when unverified code calls it. An entry check in `unify_ty` would not retire this: Verus cannot see `unify_ty`, so the check would stand on an unverified walk of the type (records and rows included) paid on every call, for no gain in what is proved |
| the rest of `Unifier` | `unifier.rs` | unverified. The checker no longer writes the store except through the `Store` operations above (`DerefMut` is gone), so `wf` cannot be bypassed by a direct field write, but the operations' preconditions are the caller's |
| the abstraction map | `store.rs` | restates `typ` and `row` of `goat.ott` by hand (table below); nothing machine-checks it against Rocq |

## Relation to the Rocq calculus

`teq` restates the syntax-directed rules of `proofs/goat.ott` (`teq_int`, `teq_float`,
`teq_bool`, `teq_string`, `teq_arrow`), plus reflexivity on variables, for the plain fragment. On
it, those rules hold exactly between types that are the same once functions are curried, so
`teq` is structural equality. Rocq's `typ_Arrow` takes one argument and `Func` takes several;
`curry` states the correspondence once, as the arrows folded right (a function with no
arguments reads as an arrow from `Unit`, which Rocq has no rule for: DECISION NEEDED if the
calculus gains nullary arrows). Missing from the fragment: `mu`, bound variables, row variables, uncertain entries and
`req_swap` (`teq_rec` is there for closed rows in order only). `sat` of `GoatDefs.v` is no longer restated: a plain call binds only variables of
sort `Any` (`binds_only_any`), for which `sat` holds of every type. The restatement is by hand;
nothing checks it against Rocq. ADR 0044's amendment requires that the audit be redone, by
reading both sides, on every change to a Verus spec function or to the Ott or `GoatDefs.v` rule
it restates; the table below is what the reviewer checks.

| Verus spec fn | Rocq source | Notes |
| --- | --- | --- |
| `teq` (`plain.rs`) | `teq_int`, `teq_float`, `teq_bool`, `teq_string`, `teq_arrow`, `teq_rec` (`goat.ott`) | structural equality on the fragment; reflexivity on variables; a record is equal to one with the same fields in the same order |
| `curry` (`plain.rs`) | `typ_Arrow` | the n-ary `Func` of `Typ` as Rocq's arrows folded right; a nullary function is an arrow from `Unit` |
| `res`, `res_k`, `is_stuck` | `tsub` (`GoatDefs.v`), followed to a fixed point | the end of a chain of bindings; a chain that never ends is `None`, where `tsub` is total |
| `eqv`, `eqv_args`, `sound` | `teq` under `tsub` | two types read through the substitution agree to every depth (records through `eqv_rw`); a chain with no end agrees with anything |
| `reads`, `reads_args` | `tsub` | a type read as a finite type to depth `n` (records through `reads_rw`); `lemma_reads_agree` ties it to `teq` |
| `extends`, `good`, `binds_only_any` | `tsub` growing; `dsort` (`GoatDefs.v`) | the substitution only grows; the variables bound had sort `Any` |
| `Subst`, `apply` (`plain.rs`) | `tsub` (`GoatDefs.v`) | a substitution as a map from variables to types, applied once; a variant or recursive type is a constant, where `tsub` goes inside |
| `apply_rw`, `unifies_rw` (`plain.rs`) | `rsub`, `tsub` (`GoatDefs.v`), `req_head` (`goat.ott`) | applies `sg` to each field of an `Ext` or `Maybe` entry in place; a row variable is left alone, where `rsub` replaces it. Two rows are made the same when the results are equal, which is `req_head` all the way down and never `req_swap` |
| `eqv_rw` (`plain.rs`) | `req_empty`, `req_var`, `req_head` (`goat.ott`) | the same labels in the same order and fields that read the same, or the same row; a sufficient condition for `req`, since `req_swap` is not used |
| `reads_rw` (`plain.rs`) | `tsub`, `rsub` (`GoatDefs.v`) | a row read entry by entry; a row that is not an extension reads as itself, so a row variable is rigid |
| `leaf_free_rw`, `occ_rw` (`plain.rs`) | `Ftv_typ`, `Frv_typ` (`GoatDefs.v`) | `x` shows in no field of the row; `occ_rw` holds only for a closed row of `Ext` entries, so a row variable or a `Maybe` entry is never claimed free |
| `shape_rw` (`plain.rs`) | none (code shape) | two closed rows with the same labels in the same order; the precondition of `unify_rows` |
| `unifies`, `respects` | `tsub`, `teq` | the substitution makes the two types `teq`; it extends the store's bindings. No Rocq statement of most-generality for the plain fragment exists to compare with (`GoatCompleteUnify.v` has the Rocq W's) |
| `fin`, `has_reading`, `occ_free`, `leaf_free`, `rebinds` | `Ftv_typ` and `tsub` terminating | every type reads as a finite type; no finite reading of a type ends in a variable; the store differs in one bound variable |
| `occurs_plain` (code) | `Ftv_typ` (occurs check) | the verified plain occurs check, through functions and the fields of closed records; `false` implies `occ_free` |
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

## P4b design: absent entries (settled before P4a, for P4b to start from)

Phase 7 of the Rocq development (stages 7.8m to 7.8o, `docs/design/phase7-proof-plan.md`) stopped
at four open items for the unifier that handles absent entries. The Verus proof is about the code
and its store, not about an abstract substitution `Sg`, and that changes what each item means.
These are the decisions; P4b implements them, and an item that does not hold up there is
reported as a DECISION NEEDED, not worked around.

An entry of a row is `Maybe` when it carries a presence variable `pres`: the store binds `pres`
to `PRESENT` (`Unit`, the entry is there), to `ABSENT` (`Bool`, it is not) or leaves it unbound
(not known yet).

| Open item in 7.8m to 7.8o | Decision for the Verus kernel |
| --- | --- |
| Pairs 2 and 3, `bind_row_blocks_absent_tail` and `bind_prop_blocks_absent` (an occurs check that counts an occurrence behind an absent entry; Rocq states them as `OccT`/`OccR`, "every variable with an occurrence also has one under a present entry") | Not hypotheses. The verified walks (`occurs_plain`, `occ_rw`, and their row twin) visit the field of every entry whatever its presence. An occurrence behind an absent entry is a hit, and the pair escapes to the old code, which ties the knot. It costs the verified path some inputs and costs the theorem nothing. |
| Pair 1, `SideOk` (the front entry's rest and the other row end in the same row variable, which the guard refuses) and pair 4, `FieldAgree` (two entries of one label, both of open presence, whose fields cannot be equal: `must_be_absent`) | Branch conditions, not hypotheses. The verified code evaluates the old code's own tests (`same tail variable`, `must_be_absent`) on the current store at each call, and escapes when one fires. The theorem is about calls that stayed, so no `SideOk` or `FieldAgree` has to be re-established step by step, which is the part Rocq could not do. |
| `fld`'s first half (`af`: the field of an entry made absent has sort `Eq`, so the fresh field variable of a row variable passes `rsat`) | Vacuous until P5. A row variable with kinds escapes, and one without has sort `Any`. It becomes an obligation when row kinds enter the kernel (P5). |
| `PkgB`, `na`, obstructions 1 and 3 (the package cannot carry the occurrence predicates for fresh atoms; `nfR` keeps a syntactic `Bool`) | Not needed. The store has no `na`. A presence is whatever `bound` says, and the reading `rd` of a row drops an entry whose presence is bound to `ABSENT`, as `Unifier::resolved_row` and `Unifier::peel` do. |
| Obstruction 4, `reqD` (plain `req` is not preserved when `nfR` drops an absent entry whose rest does not lack the label syntactically) | The code already follows option C of 7.8o: it drops an absent entry by the resolved presence alone, with no lacks test, so the proof states what the code does. The calculus's `req_abs` drops an entry only when its rest lacks the label. P4b closes the gap with a store invariant `absent_lacks`: every entry whose presence is bound to `ABSENT` has a rest that lacks its label (a closed row without it, or a row variable whose lacks set holds it). The code binds `ABSENT` in three places (`surface` returning none on a closed row, `settle_absent` after `row_lacks` has checked both rests, and the `(Empty, Maybe)` arm, which unifies the rest with `Empty` straight after), and P4b proves the invariant at each. If the third arm does not hold the invariant between its two steps, P4b verifies the two steps as one. |
| The induction measure at an absent front (`(rsz, cnt)` does not decrease because the front has size 0 and `cnt` counts present entries) | No measure. The verified recursion is on `fuel`, which every call spends, and a call that runs out escapes whole. Soundness and most-generality are partial correctness of the calls that stayed, so they need no decreasing measure on the rows. A measure is needed only to prove that the verified path does not run out of fuel on a well-sized input; that is a performance claim, outside P4b. |

What P4b adds to `plain.rs`, in order: `bound_row` and `extends` over row bindings; the row
reading `rd` with the dropping of absent entries; `eqv_rw` and `reads_rw` on `Maybe` and on a row
variable's binding; the occurrence walk over rows; `unify_row`'s arms for `Maybe` against an
entry, against `Empty` and against a row variable (`surface`, which takes fresh ids, so `good`
learns to allow them); and `unify_presence` through the presence variable's binding.

P4a stops short of row variables, and with them `bind_row`, the row occurs check, `surface`, the
lacks sets and label reordering (`req_swap`). Those are the remaining half of the ticket's first
sentence and come before `Maybe`.
