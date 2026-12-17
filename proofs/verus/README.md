# Verus proofs

Two crates are verified with [Verus](https://github.com/verus-lang/verus): `unify/` (`goat_unify`,
the unifier and the pieces of the inference engine around it) and `cert/` (`goat_cert`, the
certificate checker of [ADR 0045](../../docs/adr/0045-certified-acceptance.md)). The
specifications and proofs sit **inline**, in `verus!` blocks next to the code they are about.
There is no second copy to keep in step: on stable cargo the macro erases every `spec`, `proof`,
`requires`, `ensures`, `invariant` and `decreases`, and what remains is the plain Rust the crate
always had. Both crates build for `wasm32-unknown-unknown`.

The decisions behind this are in [ADR 0044](../../docs/adr/0044-verify-the-real-unifier-with-verus.md);
how it fits with Rocq, certified acceptance and the differential tests is in
[`docs/verification.md`](../../docs/verification.md). This file says what is proved, what is
trusted, and what is not covered.

```
proofs/verus/install.sh         # once: Verus and its rustc, pinned in PINS
proofs/verus/run.sh             # verify unify/src/lib.rs (add --time for a breakdown)
proofs/verus/run.sh cert        # verify cert/src/lib.rs
```

`run.sh` passes `--edition=2024`, because the crates use let chains. `VERUS_HOME` overrides where
the toolchain is installed (default `verus-toolchain/` at the repository root, gitignored).
`PINS` holds the Verus release, its sha256 per platform and the rustc it links; only a PR bumps it.
Goat itself stays on stable Rust, and Verus selects its own rustc with `RUSTUP_TOOLCHAIN`.

## CI

[`.github/workflows/verus.yml`](../../.github/workflows/verus.yml) runs both `run.sh` and
`run.sh cert` on a PR or push to `main` that changes `unify/**`, `cert/**`, `proofs/verus/**`,
`Cargo.lock` or the workflow, and on manual dispatch. Any other PR skips the work and reports
success, so the check can be required. There is no schedule. The Verus release is cached on the
hash of `PINS`. A change to `unify/**` or `cert/**` needs the check green; the
`no-semantics-change` label does not waive it, because a performance edit there can still need a
proof repair.

## What inline costs

| | Without Verus | Inline |
| --- | --- | --- |
| dependencies of `goat_unify` | none | `vstd`, and its macros and their parser (8 more crates in `Cargo.lock`) |
| clean `cargo build -p goat_unify` (dev, `-j 2`, no sccache) | 0.3 s | 10 s; a rebuild of the crate alone is 0.4 s |
| `cargo build --target wasm32-unknown-unknown` | works | works, unchanged |
| `cargo clippy --all-targets -D warnings` | clean | clean |
| `cargo fmt --check` | formats the crate | passes, but rustfmt does not look inside `verus!`, so those bodies are formatted by hand |

Ghost-only items (the spec types `Typ`, `Rw`, `Sort`, and imports of spec functions) are behind
`#[cfg(verus_keep_ghost)]`, so a normal build does not compile them. The capacity checks call
`check_room`, which panics at the limit, where the crate once wrapped silently at 2^32.

What Verus accepts in executable code shapes the Rust:

| Construct | Result |
| --- | --- |
| `?`, `is_none`, `is_empty`, `Result::err`, `&[T]` parameters, `Vec::pop` in `match`, `vec![a, b]`, `matches!`, derived `PartialEq`, `as u32` / `as usize` | Accepted; the proof needs vector lengths bounded. |
| `v[i]`, `v[i] = x` | Accepted; each becomes a precondition that `wf` discharges. |
| unbounded `while`, recursion | Need `invariant` and `decreases`. The plain unifier recurses on a `fuel` that it hands to the rest of the unifier when it runs out, so the real code needs no depth bound of its own. |
| a quantifier inside a recursive spec function | Its trigger does not fire on the function's own fuel-indexed copy, so `eqv` and `reads` keep the pairwise argument check in a second recursive function (`eqv_args`, `reads_args`) and prove the quantified form separately. |
| `unsafe` | `assume_specification` expands to `unsafe`, which `#![forbid(unsafe_code)]` rejects, so wrappers are `external_body` functions instead. |
| `&mut self` in `ensures` | Written `final(self)`. |
| private fields in a public contract | Not allowed; `closed spec fn` accessors stand in. |

## What is verified

Everything below sits inside `verus!` in `unify/src/` unless a path says otherwise.

| Module | What it proves |
| --- | --- |
| `subst/table.rs` | The trail-stamped table: `wf` holds after every operation; a write takes the next trail position and changes nothing a reader sees at an earlier position or for another variable; `get` returns the model's newest slot before the view's position. |
| `subst/store.rs` | The checker's substitutions, kinds, lacks, receiver definitions and id counter, behind operations whose preconditions are the caller's. `Store::wf` ties each table to the variables that exist, and keeps type-to-type bindings acyclic. The abstraction map is `typ_at`, `row_at`, `sort_at`, `row_sort_at`, `lacks_at`. |
| `plain/`, `equiv/` | The plain fragment of the unifier (below), and finished types and rows up to `req` as an equivalence relation. |
| `scheme/inst.rs` | Instantiating a scheme: fresh ids, inherited kinds and lacks, the renamed body (`rename_ty`, `instantiate`), and `reheld_ty`, which re-opens the entries of uncertain presence a scheme carried. |
| `scheme/quantify.rs` | Generalization: the variables a scheme quantifies, and `quantify_group`, which gives every member of a recursive group the same withheld set. |
| `env/index.rs`, `env/track.rs`, `free_vars.rs` | The environment index (which symbols mention which variables), its sync after the substitution changes, and the variables a type still ends in. |
| `rec.rs` | `close_rec`, the recursive type a record literal's receiver is bound to. |
| `widen.rs` | Numeric widening: the least assignment of `Int` and `Float` to the variables of a binding, and the narrowing flows it reports. |
| `cut.rs` | Reachability for the held-equation cycle cut. |
| `types/ty.rs`, `types/kinds.rs`, `span.rs` | The type definitions the proofs name. |
| `cert/src/` | `check` implements the specification `vtyping` in `cert/src/spec/`, rule for rule. The audit is [`docs/design/vtyping-audit.md`](../../docs/design/vtyping-audit.md). |

The rest of `unify/src/unifier/` (everything outside the plain fragment), the unit tests and the
checker's use of the unifier sit outside `verus!`. Verus reads them as external code. They have
unit tests, not proofs.

## The plain unifier

`unify_plain` (`plain/mod.rs`, with the arms in `plain/*.rs` and `plain/rows/*.rs`) is the plain
fragment of `Unifier::unify_ty`: variables, constructors (`Int`, `Float`, `Str`, `Bool`, `Unit`),
functions, and records and variants whose rows line up entry by entry, closed or ending in a row
variable, over the real `Store` and the real `Ty`. `Unifier::unify_ty` calls it first and hands the
pair to the rest of the unifier (`unify_node`, the old code) through `Outside::escape` whenever the
pair leaves the fragment. A pair leaves it when:

- the variable to bind has kinds and the type it meets is neither a constructor with no parts, a
  foreign type, a variable, a record nor a variant; or the kinds do not fit; or the occurs check
  hits (which ties a knot or raises a cycle). `occurs_plain` is verified and answers "hit" also on
  an uncertain entry or past its work and depth limits, so "no hit" proves no reading of the type
  ends in the variable;
- two records or two variants meet and their rows reach a pair outside the fragment: the rest of
  that pair, from that entry on, goes to `Unifier::unify_row` through `Outside::escape_row`;
- either side's head is a receiver variable;
- the recursion is 256 deep (the rest of the unifier restarts it).

### The theorem

For a call `unify_plain(store, out, a, b, fuel)` whose inputs mention only variables that exist
(`typ_below(typ_of(a), limit)`). Here `sg` ranges over substitutions (`Subst`: maps from variables
to types and rows, with the sorts of the variables its images mention), `apply(sg, t)` replaces
variables in `t` and leaves a recursive type alone, `respects(sg, s)` says `sg` extends the store's
bindings up to `req` and gives every variable an image that satisfies its sort and every row
variable a well-kinded row that lacks what the variable lacks, and `unifies(sg, a, b)` says
`kall(apply(sg, a), apply(sg, b))`: the two images are equal to every depth, with the rows of
records and variants equal up to reordering (`req`, below).

- **Always:** the store stays well formed (`wf`) and read as of now (`now`), and no id is lost.
- **If `r.plain` (no pair escaped): `good(old, final)`.** The substitution only grew (`extends`);
  no variable's sort got coarser (`sorts_ok`); no row kind changed; every type variable the call
  bound reads as satisfying the sort it had.
- **If `r.plain && r.clean` (no failure either): `gives(final, e0, e1, a, b)`.** In every store that
  extends `final`, for every depth `n`, if each pair of the assumed set `e0` is `eqv` at `n`, then
  `a` and `b` are `eqv` at `n`, and so is each pair of `e1`. With `e0` empty, which is how
  `Unifier::unify` starts, this is soundness: `eqv(final, a, b, n)` for every `n`.
- **If `r.plain && !r.unclaimed`: most general.** Every `sg` that respects the old store and unifies
  the inputs has an extension `sg2` that respects the final store and agrees with `sg` below the
  old `limit`. The extension is `sg` itself unless the call took fresh ids (`surface`).
  `lemma_factors` turns this into the usual form: `sg` is `sg` composed with the final substitution,
  up to `req`.
- **If additionally `r.refuted` (a clash or arity failure): no `sg` unifies the inputs.** There is
  no unifier to be more general than.
- **If the old store is finite (`fin`: no endless chain of bindings, no type contains itself):** the
  final store is finite. `lemma_finite_unifier` then says two types made equal read as finite types
  that are equal up to `req`, when neither reading holds a recursive type.
- **If `r.plain && r.clean && mg_arm(old, a, b)`: the claim of `UnifierMostGeneral`**, under its
  premises and up to its re-choice, with the premises carried to the next call (`mg_out`, read as
  `most_general` by `lemma_most_general`). `mg_arm` is a variable against a non-record, or two
  inputs whose readings hold no entry of uncertain presence and no recursive type. `plain_on_fragment`
  adds that on the fragment of statement A a run is plain unless `Run.gap` names why.

`r.unclaimed` withholds the claims that ask `!r.unclaimed`: the call unfolded a recursive pair, met
one again, or unified an entry of uncertain presence. `apply` and `reads` treat a recursive type as a
constant, and unfolding does not, so the most-general and refutation claims are restricted to runs
and readings without one. Soundness (`gives`), `good`, `fin` and `wf` hold of every plain run.

`eqv` reads each side through the substitution (`res`: follow bindings until a constructor or an
unbound variable) and compares heads. Two functions are equal when their arguments and results are,
one level less; a recursive type that meets a constructor or another recursive type is equal when
the two, unfolded to their constructors (`open_head`), are equal one level less; any other pair of
heads is equal when it is the same type; so an unbound variable equals only itself.
`lemma_reads_agree` links this to Rocq: if both sides also read as finite types (`reads`), those
types are `teq_req`.

### Up to `req`

Two rows are related (`rperm`, in `equiv/kt.rs`) when they end alike (the first row variable or `Empty`,
and it must be the same one) and, for each label, the entries with that label, in order, are
related pairwise, field and method flag. An entry of uncertain presence is read as `req` reads it:
present as an extension, absent as no entry when the row behind it lacks the label, and absent with
free field and flag otherwise. On terms with no such entry `kall` is `teq_req`
(`lemma_kall_teq_req`), the relation of the Rocq calculus on finished terms, and unlike the one-level
`teq_to` it is reflexive, symmetric and transitive (`lemma_kt_refl`, `lemma_kt_sym`,
`lemma_kt_trans`), so `lemma_req_trans` derives `req_trans` for it. Taking a row apart one label at a
time (`lemma_rperm_find`, `lemma_kr_all_find`) is what the most-general and refutation proofs use.

`respects` asks for well-kinded rows (`rwf`: no entry shares its label with a later entry, and none
is followed by a row variable that does not lack its label). A substitution may give a row variable
an image with two entries of one label, and the unifier's result, which gives the variable that
follows a grown row the lack of that label, would not be more general than such a substitution.

### What the theorem does not say

- That types are finite unless the old store is. The theorem is conditional: `fin(old)` gives
  `fin(final)`. That `fin` holds when a top-level unification starts is trusted: the old code's
  occurs check and knot tying keep it, and a plain call cannot break it.
- Anything about a call where a pair escaped. The rest of the unifier is trusted only to keep the
  store well formed.
- Anything about substitutions (most general, refuted) for a run that unified an entry of uncertain
  presence, except on the `mg_arm` class. This is the gap `UnifierMostGeneralUncertain` names
  ([ADR 0044](../../docs/adr/0044-verify-the-real-unifier-with-verus.md), 2026-12-14, fourth part).
  Entries of uncertain presence that escape: one whose presence is already decided absent, a pair of
  entries with different labels, an entry whose presence has kinds, a row variable against a row
  holding such an entry, and two entries whose fields could clash.
- Anything about a type variable that has kinds and meets a type with parts other than a record
  whose fields are variables or constructors with no parts, or a row variable whose kinds include
  `Appendable`; those pairs escape. A variable that meets a recursive type it occurs in (a knot to
  tie) escapes too.
- Anything about a substitution that is not well kinded, or that treats a recursive type other than
  as a constant.

## Subjects within the plain unifier

**Sorts.** A type variable carries a sort (`Any`, `Eq`, `Numeric`, `Literal`, `Quot`) from the
built-in constraints (`types/kinds.rs`). A plain bind refuses a type that does not satisfy the variable's
sort. `sat_b` and `rsat_b` restate the calculus's `sat` and `rsat` for `respects`; `ssat` and `rssat`
are conservative readings that imply them and that the bind step proves (`binds_sorted`). `Appendable`
and `Ordered` have no sort in the calculus and read as `Any`; the plain code checks them as the old
code does and escapes on a pair they reject. A `Literal` and a `Quot` variable that meet bind to
`Float`, and so does a `Literal` field of a `Quot` record.

**Records, rows and lacks.** Records and variants share one row walk (`unify_rows`). A row variable
at the end of a row is bound to the other row's remaining entries; if the labels at the front
differ, `surface` finds the entry further down the other row or, for an unkinded row variable, grows
it with a fresh entry (three fresh ids: field, rest, flag) and gives the new rest the lack of the
label. The labels a row variable lacks end up on the unbound end of whatever it is bound to
(`lacks_kept`). Method flags are unified alongside fields, and a flag mismatch raises the failure
through `Outside::method_flag`. Variants are unified as records, with the row kind carried to the
rest of the unifier.

**Entries of uncertain presence.** An entry `l^p: T` carries a presence variable `p`, bound to `Unit`
(present), `Bool` (absent) or nothing yet. The reading `rd` of a row drops an entry whose presence is
bound absent, as `Unifier::resolved_row` does; the store invariant `absent_lacks` says every such
entry's rest lacks its label, which closes the gap between the code (drops by presence alone) and
the calculus's `req_abs` (also needs the rest to lack the label). `unify_pres`, `unify_entries`,
`unify_absent`, `settle_absent` and `unify_mirror` prove soundness for these arms; the
most-general claim for them is the part nothing proves.

**Recursive types.** A recursive type that meets a constructor or another recursive type is unfolded
(`open_head`, `unfold_head`), spending a level, and the unifier keeps a set of assumed pairs
(`Outside::assume`) so that unification terminates. The set is cleared after each top-level call,
which is where `gives` becomes soundness. A variable that meets a type it occurs in escapes, since
the old code ties the knot.

**Receivers.** A receiver variable (the `self` of a method) escapes: `unify_selves` and
`(r.f)(x)` are old code.

## Around the unifier

**Instantiation (`scheme/inst.rs`).** `instantiate(store, vars, binders, skip_bound)` takes one fresh id per
quantified variable and returns the renaming. After it, `wf` and `now` hold, the substitutions are
unchanged (every type reads as before), the fresh ids are `next_id ..` in order while ids last, and
each fresh variable inherits the kinds, row kinds and lacks of the one it replaces. `reheld_ty`
renames a scheme whose entries of uncertain presence are open again: each such entry takes a field
variable of its own and an equation from that variable to the renamed field is appended to the
caller's list, with ids taken in the order the checker mints them. Outside: origins, spans, which
equations a scheme carries, and the choice of the variables.

**Generalization and groups (`scheme/quantify.rs`, `rec.rs`).** `quantify_group` gives every member of a
recursive group the same withheld answer, so none depends on the order members are taken in;
`lemma_members_row` ties this to the calculus (quantifying the group as one record quantifies what the
members' sets together do). `close_rec(binder, receiver, body)` is `Rec(binder, sub_typ(body, receiver,
binder))`. Outside: which members form a group, `solve_flows`, the held equations, the receiver's
budget checks, and that the binder is fresh (the contract of `Store::take_id`).

**The environment index (`env/index.rs`, `env/track.rs`, `free_vars.rs`).** The index equals "the free
variables of the open environment schemes, after the store's current bindings"; the sync follows only
the variables bound since the last one. `EnvTracker::sync` has a precondition the checker owes
(`owed`): a symbol not marked open still has the scheme the last sync read, and a quantified variable
has been bound since only to a presence constant or to another quantified variable. The checker meets
it through `bind_env` and `unbind_env` in `checker/src/infer/`. What generalizing withholds (a literal
variable, a receiver-record variable, a variable the environment holds) is answered by the checker's
`Unquantifiable` (`Withheld`), which is trusted below; the verified parts are the environment
reading, the literal test (`Store::is_literal`) and the receiver set (`envtrack::receiver_vars`).

**Held equations (`cut.rs`, `env/track.rs`).** A spread that may or may not extend a record holds
equations `p => field = value`, discharged when the presence `p` settles. Verified: reachability for
the cycle cut, that deciding a presence only shrinks what a type ends in, and `decide_absent` (which
binds a presence to `Bool` and nothing else). The decision of which equations to apply, drop or unify
is the checker's.

**Flows (`widen.rs`).** `solve_values` computes the least assignment of widening flows
(ADR 0040): a variable's value is nothing, `Int` or `Float`, and a flow into a `Float` that would
narrow is reported.

## The checker above the unifier

These parts of `checker/src/infer/` are not verified, and are tied to Rocq W only by the differential
test (`differential/README.md`). The Verus theorems say what each verified step does once the checker
has chosen it.

- **`decide_held`** and its helpers (`sweep_held`, `decide_clashing`, `decide_free`, the trial run on
  `reachable_unifier`, `cut_self_holding`, `cut_cycles`): which equations are applied, dropped, unified
  or decided absent. Rocq W's twin is `dis` (`Inference/Held/Held.v`).
- **`settle`** (which members form a recursive group) and `generalize_members`; Rocq W infers the
  `letrec` the program writes.
- **`solve_flows`'s collection**, `flow_end` and the order; Rocq W has no flows and inserts coercions
  (`unify_coD`).
- **`carry`'s selection** of which held equations a scheme keeps; Rocq W has no carrying.
- **The order of `unify` calls.** Each call is verified alone when it stays plain; nothing relates two
  calls, and the checker's result can depend on statement order in ways the differential does not
  see. `checker/tests/order_fuzz.rs` permutes statements.
- **Every `Inferer::unify` and `unify_method` call** from `checker/src/infer/` (`unify_use`,
  `infer_binding`, `infer_kind`, `infer_record`, `infer_spread`, `override_field`, `keep_field_type`,
  `infer_match`, the host-contract checks, and others) is verified only when `unify_plain` keeps the
  whole pair. A pair that leaves the fragment goes to old code (`unify_node`, `unify_row`,
  `unify_selves`, `unify_through`, `constrain_row`). `stats::Escape` names the reasons.
- **Writes that bypass `unify_plain`:** `Unifier::constrain` (sorts), `Unifier::lack`, and
  `Unifier::bind_var` (a presence constant reaches the verified `envtrack` step; any other binding goes
  to `Store::bind_ty`).

The Rocq side of this gap, and the differential that checks it, are in
[`docs/verification.md`](../../docs/verification.md).

## Trusted items

Everything the proofs rest on beyond the Verus kernel. The tables list every item the proofs
trust without checking: each `#[verifier::external_body]` function, method and struct, each
`#[verifier::external_type_specification]` type, each `#[verifier::external_derive]` type, and
every trait whose contract the proofs assume. The counts below are exact:

| Attribute | `unify/src` | `cert/src` | Where listed |
| --- | --- | --- | --- |
| `#[verifier::external_body]` | 45 functions | 14 items: the structs `AtomMap` and `ExCertError`, 4 `AtomMap` methods, `replace`, 5 `set_*` functions, `fail`, `host_ty_ok` | the `external_body` tables below, and "`cert/src/`" |
| `#[verifier::external_type_specification]` | 0 | 1 (`ExCertError`) | "`cert/src/`" |
| `#[verifier::external_derive]` | 8 types | 0 | "Libraries" |
| `#[verifier::external_fn_specification]`, `assume_specification`, `assume(...)`, `admit` | 0 | 0 | none appear |

`grep -rn 'verifier::external_body' unify/src cert/src` prints 59 lines (45 and 14), one per row
item above. `grep -rn 'verifier::external_type_specification\|verifier::external_derive' unify/src cert/src`
prints the 9 type attributes. The `Outside::assume` method is a contract of the trait, not a proof
assumption. A PR that adds any of these MUST say why in its description (ADR 0045, decision 7) and
add it here.

### Libraries

| Item | What is assumed |
| --- | --- |
| vstd specifications for `Vec`, `Option`, `u32` arithmetic and `wrapping_add` | The standard library behaves as vstd's `assume_specification`s say. |
| vstd specifications for `BTreeMap<u32, _>` and `btree_map_inv` | `get`, `insert`, `remove`, `contains_key`, `len` and `is_empty` match the map view for `u32` keys, whose ordering vstd's `obeys_cmp` axioms cover. |
| `#[verifier::external_derive]` on `Ty`, `Row`, `Origin` (`types/ty.rs`), `Kinds`, `Leaf` (`types/kinds.rs`), `Span`, `FileId` (`span.rs`), `Marks` (`subst/store.rs`) | The derived `Clone`, `PartialEq`, `Hash` and `Debug` are ordinary Rust and carry no specification; the proofs never call them on `Ty` or `Row`. `Table::remove` relies on `V::clone` only through vstd's `cloned`. |
| `Table::iter`, `Default for Table`, `Default for Store` (outside `verus!`) | Unverified; `iter` reads through `get`. |

### `external_body` functions in `unify/src/`

Each states in its `ensures` what it builds or returns, and its body is one standard-library call or
one constructor.

| File | Functions | Claim |
| --- | --- | --- |
| `subst/table.rs` | `check_room` | Returns only if the length is below `u32::MAX`; otherwise panics. One `assert!`. |
| `subst/store.rs` | `check_unbound`, `check_acyclic` | Return only if the variable is unbound, or the chain of variable bindings is not a circle; otherwise panic. Each is one `assert!`, so no caller can break the invariant. |
| `subst/store.rs` | `merge_labels`, `has_label`, `with_label` | `BTreeSet<String>`'s `contains`, `is_empty`, `clone` and `extend` return the union and membership their specifications say. The verified `Store::inherit_lacks` and `Store::lacks_has` call them. |
| `plain/outside.rs` | `copy_ty`, `var_ty` | `Ty::clone` returns a type that reads as the original (`typ_of(r) == typ_of(*t)`); `var_ty` builds a variable type. |
| `plain/rows/mod.rs` | `copy_row`, `kept_entry`, `kept_maybe`, `grown_row`, `var_row` | Build or copy a row that reads as their specifications say: `kept_entry` an `Extend` of the label, field, flag and rest; `kept_maybe` a `Maybe` of those and the presence variable; `grown_row` the entry `surface` binds a row variable to (field and flag are the ids `first` and `first + 2`, the rest is the row variable `first + 1`). |
| `plain/rows/mod.rs` | `same_label` | `String`'s `==` returns whether two labels are equal as character sequences. |
| `plain/rows/mod.rs` | `list_tag` | Returns `is_list_tag(label)` with no `ensures`; the proofs read it as an arbitrary answer and rely only on the old code's check for agreement. |
| `plain/unfold.rs` | `unfold_head` | `Ty::unfold_head` returns a type that reads as `open_head` of the original (one unfolding per stacked binder at the head, and once more). |
| `scheme/inst.rs` | `func_ty`, `record_ty`, `variant_ty`, `rec_ty`, `var_ty`, `var_row`, `empty_row`, `extend_row`, `maybe_row`, `copy_const`, `copy_row`, `copy_label`, `plain_flag`, `no_origin` | Build a type or row from parts and read as their specifications say; `copy_*` copy what they are given; `plain_flag` is the `Str` flag type. |
| `scheme/quantify.rs` | `new_set`, `add` | `BTreeSet<u32>` creation and insertion do what their `ensures` say. |
| `free_vars.rs` | `add` | `BTreeSet<u32>` insertion. |
| `env/index.rs` | `users_add`, `users_remove`, `users_vec`, `users_any`, `new_set` | `BTreeSet<u32>` insert, remove, listing and `any` do what their `ensures` say. |
| `env/track.rs` | `no_stack`, `empty_set`, `members`, `once_each`, `union_into`, `add_one` | Empty list and set, members of a set, a list without duplicates, union and insert, as stated. |
| `rec.rs` | `copy_ty` | As `plain/outside.rs`'s `copy_ty`; used where a shadowing binder keeps its body. |

### Trait contracts (the seam to unverified code)

| Trait | Implemented in | What is assumed |
| --- | --- | --- |
| `Outside` (`plain/outside.rs`) | `Rest` in `unifier/unify.rs` | `within_budget`, `within_row_budget`, `too_complex`, `clash`, `not_number`, `arity`, `method_flag`, `unexpected_label`, `missing_label`, `fields_clash` and `forced_absent` leave the store as it was (`Rest::with` swaps it in and back). `binding`, `row_binding`, `note_bound`, `surfaced`, `note_rows`, `entry_start` and `entry_done` take no store they could change. All of them leave the assumed set as it was. `escape` and `escape_row`, which run the old `unify_node` and `Unifier::unify_row`, leave the store well formed, read as of now, with `limit` no smaller, and keep `lacks_kept` (every bound row variable that lacks `l` is bound to a row that reads as lacking `l`; `Unifier::lack_resolved` is the code to audit). Nothing else is assumed of them: they may rebind a variable, change kinds or take ids, so a call that escaped claims no soundness. |
| `Outside::assume`, `assumed` | `Rest` | `assume(a, b)` is `Same` only when `typ_of(a) == typ_of(b)`, `TooMany` when the set is full, `Hit` only when the pair is in the set, `New` when it was not and now is. The ghost `assumed()` is the set of pairs the unifier holds; `Unifier::unify` clears it after each top-level call. The set is shared with the old code. |
| `Env` (`env/index.rs`), `Schemes` (`env/track.rs`) | `checker/src/infer/scheme.rs` | `ty_of`, `vars_of` and `counts_exec` read the checker's environment map, and are pure lookups. |
| `Withheld` (`scheme/quantify.rs`) | `Unquantifiable` in `checker/src/infer/scheme.rs` | `is_withheld(v)` returns `holds(v)` and never changes an answer. The checker's reasons (literal, environment, receiver) are outside the proof. |

### `cert/src/`

| Item | What is assumed |
| --- | --- |
| `trusted::set_new`, `set_insert`, `set_contains`, `set_clone`, `set_items` (`trusted.rs`) | `BTreeSet<u32>` does what its documentation says, stated against vstd's `Set` view. |
| `trusted::AtomMap` (`new`, `get`, `insert`, `remove`) and `trusted::replace` | `BTreeMap<u32, usize>` and `std::mem::replace` do what their documentation says, against a `Map<u32, usize>` view (`map`, left uninterpreted) and a plain value swap. |
| `trusted::AtomMap` itself (`trusted.rs`, a struct, `external_body`) | Its field, a `BTreeMap<u32, usize>`, is hidden from Verus; the proofs see only the uninterpreted `map()` view and the four methods above. |
| `check::fail` (`check/mod.rs`) | Builds a `CertError` and returns `Err`; the postcondition is `r is Err`. |
| `ExCertError` (`check/mod.rs`, `external_type_specification` and `external_body`) | The struct wrapping `CertError` is opaque to Verus: its fields and constructors are unspecified. |
| `check::host_ty_ok` (`check/mod.rs`) | No postcondition. It only rejects a host entry whose type is not a curried arrow over boundary types, so it narrows what `check` accepts, and no proof relies on it. |

No `assume`, `admit` or axiom appears in `cert/`.

### Obligations on callers

| Obligation | Where | What it says |
| --- | --- | --- |
| Finite store at entry | `Unifier::unify_ty`, the checker | The store is finite when a top-level unification starts. The theorem is an implication, so a store that is not finite voids only the finiteness claim. |
| Entry preconditions | `Unifier::unify_ty`, the checker | The types handed to `unify` mention only variables that exist; the checker's own writes through `Store::bind_ty`, `bind_row`, `set_kinds`, `set_row_kinds`, `define_self` and `ban_labels` meet those operations' `requires`; `Store::now` holds while the checker unifies. Rust does not check a `requires` when unverified code calls it. |
| `owed` | `EnvTracker::sync`'s precondition | See "The environment index" above. |
| The fragment | `plain/mod.rs` | Nothing proves that the checker's stores stay inside `frag_store` (no `Appendable`, no receiver, the row kinds a record takes). The final lemma takes it as a hypothesis, so a store outside it voids only the claims that use it. |
| The abstraction map | `subst/model.rs` (`typ_of`, `args_of`, `rw_of`), `subst/store.rs` (`typ_at`, `row_at`, `sort_at`, `row_sort_at`, `lacks_at`) | Restates `typ` and `row` of `goat.ott` by hand (the table below). Nothing machine-checks it against Rocq. |

## Relation to the Rocq calculus

The Verus specification functions restate rules of the Rocq calculus by hand, and nothing
machine-checks the restatement. ADR 0044 (decision 2) requires a human audit: a PR that changes a
specification function in `unify/src/` or the matching rule in `proofs/goat.ott` or
`proofs/Calculus/Defs.v` MUST update the table below in the same PR, and the reviewer reads both
sides. The functions live in `unify/src/plain/` (and its submodules), `equiv/`, `subst/model.rs`,
`subst/store.rs` and `types/kinds.rs`.

`teq` restates the syntax-directed rules of `proofs/goat.ott` (`teq_int`, `teq_float`, `teq_bool`,
`teq_string`, `teq_arrow`), plus reflexivity on variables, for the plain fragment; on it, those rules
hold exactly between types that are the same once functions are curried, so `teq` is structural
equality. Rocq's `typ_Arrow` takes one argument and `Func` takes several; `curry` states the
correspondence once, as the arrows folded right. A function with no arguments reads as an arrow from
`Unit`, which Rocq has no rule for; the calculus would need nullary arrows for it to be exact.
`sat` of `Calculus/Defs.v` is not restated for binds: a plain call binds only variables of sort
`Any`, or a constructor or variable that satisfies its sort (`binds_sorted`); `sat_b` restates `sat`
for `respects`.

| Verus spec fn | Rocq source | Notes |
| --- | --- | --- |
| `teq` (`equiv/req.rs`) | `teq_int`, `teq_float`, `teq_bool`, `teq_string`, `teq_arrow`, `teq_rec` (`goat.ott`) | structural equality on the fragment; reflexivity on variables; a record is equal to one with the same fields in the same order. `unifies` no longer uses it: it uses `kall`, below |
| `teq_to`, `req_to`, `req_swap_to`, `teq_req` (`equiv/req.rs`), `rfind_t` (`equiv/kt.rs`) | `teq_arrow`, `teq_rec`, `req_empty`, `req_var`, `req_head`, `req_swap`, closed under `req_sym` and `req_trans` (`goat.ott`) | the finished-term twin of `eqv`: the same shape with rows equal up to `req`, to `n` levels; `teq_req` is every level. `lemma_reads_agree` and `lemma_finite_unifier` conclude it. Every derivation of `req` from `req_empty`, `req_var`, `req_head` and `req_swap` is a `teq_req`, because `teq_req` has those rules and is closed under symmetry and transitivity (`lemma_kall_sym`, `lemma_kall_trans`, through `lemma_teq_req_kall`), so `teq_req` is `req` on finished terms, and `lemma_req_trans` is `req_trans` derived. What is not checked is the correspondence of the rules themselves with `goat.ott`, which this table is |
| `kt`, `kt_args`, `kall`, `rperm`, `rcols`, `rtail`, `erel`, `rfind_t`, `kr_all` (`equiv/kt.rs`) | the same rules as `teq_req`, and `req_pre`, `req_abs`, `req_absf`, `req_swap_em`, `req_swap_mm` (`goat.ott`), which `teq_req` has no rule for | `kt` is `teq_to` with the rows of records and variants matched up to reordering label by label (`rperm`: the same end, and the entries of each label, in order, related pairwise) instead of by the swap rule, which spends a level on every entry. It is an equivalence at every depth (`lemma_kt_refl`, `lemma_kt_sym`, `lemma_kt_trans`), `kall` is every depth, and on terms with no entry of uncertain presence (`rec_free`) `kall` is `teq_req` (`lemma_kall_teq_req` for `kall` implies `teq_req`, `lemma_teq_req_kall` for the converse). An entry of uncertain presence reads by its presence: `Unit` is an extension, `Bool` is no entry when the normal form of the rest lacks the label and ends in `Empty` (with `rlacks` under `d_any`: a row variable lacks nothing, as `teqD d_any` has it), and otherwise has a free field and flag; the five rules are `lemma_kr_all_pre`, `_abs`, `_absf`, `_swap_em`, `_swap_mm`. Presences are compared with `==`, not `teq`, which differ only for a presence `psA` excludes. A row that starts with an entry is related to another exactly when the other has an entry with that label, the entries are related and the rests are (`lemma_kr_all_find`, `lemma_rperm_find`) |
| `curry` (`plain/`) | `typ_Arrow` | the n-ary `Func` of `Typ` as Rocq's arrows folded right; a nullary function is an arrow from `Unit` |
| `res`, `res_k`, `is_stuck` | `tsub` (`Calculus/Defs.v`), followed to a fixed point | the end of a chain of bindings; a chain that never ends is `None`, where `tsub` is total |
| `eqv`, `eqv_args`, `sound` | `teq` under `tsub`, `unroll_eq` (`Calculus/Defs.v`) | two types read through the substitution agree to every depth (records through `eqv_rw`); a chain with no end agrees with anything. A recursive head against a constructor or another recursive head is replaced by its unfolding, one level down (`unroll_eq`'s `UE_unfold`, `UE_fold` and its congruence rules, each unfolding paid for by a level). `sound` is equality of the possibly infinite unfoldings, to every depth, so it contains `unroll_eq n` for every `n` (a derivation of `unroll_eq` is a finite unfolding that the two types share) and is larger: `unroll_eq` has no coinduction rule, so two types that only an assumed pair can equate (`μa. Int -> a` and `μb. Int -> Int -> b`) are `sound` and not `unroll_eq`. That inclusion is argued, not proved; Rocq's incompleteness on recursive types is the issue it inherits |
| `subst_ty`, `subst_args`, `subst_rw`, `unf`, `stacked`, `unf_k`, `open_head` (`plain/`) | `open_typ`, `unroll` (`goat.ott`, `Calculus/Defs.v`) | the unfolding `μv. B` to `B[v := μv. B]` with a named binder (`open_typ 0 (typ_Mu B) B` with a de Bruijn index); a binder for `v` shadows `v` and is not renamed, as `Ty::substitute` does it (Rocq's indices need no renaming). `open_head` unfolds to a constructor, as `Ty::unfold_head` does; a vacuous `μv. v` stays folded |
| `hyp`, `gives`, `gives_rw` (`plain/`) | none (the algorithm's assumed set) | the pairs the unifier assumed hold to `n` levels, and a call that took them as given, in every extension of its store, makes its two types hold to `n` levels and the pairs it added hold to `n` levels. With no pair assumed this is `sound` |
| `rec_free`, `rec_free_rw` (`plain/`) | none | the type holds no recursive type; `lemma_reads_agree` and `lemma_finite_unifier` need it of the readings, since `reads` leaves a recursive type as a constant and `eqv` unfolds it |
| `reads`, `reads_args` | `tsub` | a type read as a finite type to depth `n` (records through `reads_rw`); `lemma_reads_agree` ties it to `teq` |
| `extends`, `good`, `sorts_ok`, `rsorts_ok`, `binds_sorted`, `binds_only_any` | `tsub`, `rsub` growing; `dsort`, `rk_sort`, `rk_lacks` (`Calculus/Defs.v`) | both substitutions only grow, every label a row variable lacked it still lacks (`lacks_grow`), no unbound variable's sort, type or row, got coarser (`finer`), each type variable bound reads as satisfying its old sort (`ssat`), and each row variable bound has a row that satisfies its old sort (`rssat`) (`binds_only_any` is the shape most steps establish, with every sort `Any`, which `lemma_good_of_plain` turns into `good`) |
| `finer`, `leaf_sat` (`types/kinds.rs`) | `finer`, and the `typ_Int`, `typ_Float`, `typ_String`, `typ_Bool`, `typ_Unit` arms of `sat` (`Calculus/Defs.v`) | `finer` is the relation of `Calculus/Defs.v` (`finer_refl`, `finer_any`, `finer_lit`, `finer_numeric_eq`, `finer_quot_numeric`, `finer_quot_eq`) written as a boolean; `leaf_sat` is `sat` at a constructor with no parts: `Int` is any sort but `Quot`, `Float` any, `String`, `Bool` and `Unit` `Any` or `Eq` |
| `sat_b`, `rsat_b`, `sorted_by` (`plain/`) | `sat`, `rsat`, `kres`, `rkres` (`Calculus/Defs.v`) | `sat` over `Typ` with the target environment in `Sub` (`tsort`, `rsort`) for `D'`. A `Variant` is `Any`, and `Eq` when its row is, since the checker treats it as a record (Rocq has `typ_Grp`, `spine_sat`, which is `Eq` when the group's parameters are; not restated). A `Maybe` entry is `(P = typ_Bool \/ sat D k T)`, with `ABSENT = Bool`. A function is `Any` only. A `Rec` binder counts as `Eq` in its body, as `typ_Bvar` does |
| `ssat` (`plain/`) | `sat` (`Calculus/Defs.v`), conservatively | a read type satisfies a sort: a variable the store leaves alone is at least as fine as it, a constructor with no parts satisfies it, a record satisfies `Eq`, `Numeric` or `Quot` when each field does and its row ends in `Empty` or a row variable of a finer sort, a variant satisfies `Eq` on the same terms and a foreign type satisfies `Eq`, any other constructor satisfies only `Any`. It implies `sat` (it is false where `sat` is true of a function, a recursive type or a record with an entry of uncertain presence under a sort above `Any`) |
| `rssat`, `rssat_n`, `row_pushed`, `rows_pushed` | `rsat` (`Calculus/Defs.v`), conservatively; the kinds step of `Unifier::constrain_row` for the code | `rssat` is `ssat` for a row: every entry's field satisfies the sort and the row variable it ends in is at least as fine; an entry of uncertain presence is read as satisfying only `Any`. It implies `rsat`. `row_pushed` and `rows_pushed` state what the kinds step left, checked against the old code by the unit tests |
| `kind_step`, `Kinds::merge`, `Kinds::allows` | `kres` (`Calculus/Defs.v`) for the bind; `Unifier::constrain` for the code | the kinds step of a bind (above); `allows` and `merge` mirror `constrain_kind` and `add_kind` for a constructor and a variable, and the unit tests compare them with the old code |
| `Sub`, `Subst`, `apply` (`plain/`) | `tsub`, `rsub`, `dsort`, `drk` (`Calculus/Defs.v`) | a substitution as a pair of maps, from type variables to types and from row variables to rows, applied once; a recursive type is a constant, where `tsub` goes inside; a variant is applied through its row as a record is. It also holds the sorts of the variables its images mention, which is the `D'` of `kres` |
| `apply_rw`, `unifies_rw` (`plain/`) | `rsub`, `tsub` (`Calculus/Defs.v`), `req` (`goat.ott`) | applies `sg` to each field of an `Ext` or `Maybe` entry in place and replaces a row variable by the row `sg` gives it, as `rsub` does. Two rows are made the same when the results are `req`-equal (`kr_all`), so a substitution that equates two records only through `req_swap` counts |
| `rbound`, `rres`, `rres_k`, `is_rstuck` | `rsub` (`Calculus/Defs.v`), followed to a fixed point | the end of a chain of row bindings; a chain that never ends is `None`, where `rsub` is total |
| `eqv_rw`, `eqv_swap`, `rfind_k` (`plain/`) | `req_empty`, `req_var`, `req_head`, `req_swap`, `req_sym` (`goat.ott`) | after reading both rows through the row substitution: the same label and equal fields and rests (`req_head`), or the head entry of one is the first entry with its label in the other, behind entries with other labels, and the fields and the rows without it are equal (`req_swap` moves the entries ahead of it past it; either row may be the one whose head is found, which is `req_sym`), or the same row. A sufficient condition for `req`: `req_trans` is not a rule of it, and the unifier never needs it, but the finished-term twin it implies (`lemma_reads_agree`) is `req` (see `teq_req` above). Each entry takes a level, which only changes the depth at which a claim is read, since `sound` is for every depth |
| `rfind_m`, `lemma_swap_head_l`, `_r` (`plain/`) | `req_swap` (`goat.ott`) | `rfind_k` that also passes an entry of uncertain presence with another label; `eqv_swap` finds through it, so `eqv_rw` of an extension against an open entry of uncertain presence is the swap of the extension into the other row. `rfind_k` itself stays Ext-only |
| `reads_rw` (`plain/most_general/reading.rs`) | `tsub`, `rsub` (`Calculus/Defs.v`) | a row read through the row substitution, entry by entry, an entry of uncertain presence as an extension with its presence read too; a row that is neither reads as itself, so an unbound row variable is rigid. `lemma_factors` now needs `rec_free` of the reading, which excludes a `Maybe`: `equiv/req.rs` still reads one as the end of its row |
| `leaf_free`, `leaf_free_rw`, `Tgt` (`plain/`) | `Ftv_typ`, `Frv_typ` (`Calculus/Defs.v`) | the target, a type variable or a row variable, shows in no leaf of the type or row |
| `unifies`, `respects`, `agree` | `tsub`, `teq`, `req`, `kres`, `rkres` | the substitution makes the two types `teq_req` (`kall`), rows up to `req` wherever they sit; it extends the store's bindings up to `req`, and each variable's image is `req`-equal to a type that satisfies its sort (`sorted_by`, which makes the sort clause independent of the order of entries without a proof that `sat` respects `req`), as `kres` and `rkres` say of a substitution. `agree(sg, sg2, lim)` says `sg2` gives every variable below `lim` the image `sg` does and has the same sorts: the extension of a unifier to the ids a call took. No Rocq statement of most-generality for the plain fragment exists to compare with (`Completeness/Unifier/Unify.v` has the Rocq W's) |
| `rwf` (`plain/`) | the kinding of rows (`rlacks` on the rest of each entry, `Calculus/Defs.v`) | a row has no entry that shares a label with a later entry, and none is followed by a row variable that does not lack its label. A substitution that `respects` a store gives every row variable such a row. Without it the most-general claim fails for a call that grows a row (`surface`) with a substitution that gives the grown variable an image with two entries of the label |
| `fin`, `has_reading`, `occ_free`, `occ_free_rw`, `grows`, `bnd_ok`, `rebinds`, `rrebinds` | `Ftv_typ`, `Frv_typ` and `tsub`, `rsub` terminating | every type reads as a finite type; no finite reading of a type or row ends in the target; the store differs in one bound variable, of either kind |
| `occurs_plain`, `occurs_row_plain` (code) | `Ftv_typ`, `Frv_typ` (occurs check) | the verified plain occurs check, through functions, the fields (and presence variables) and tail of records, and both substitutions; `false` implies `occ_free` or `occ_free_rw` |
| `row_head`, `RHead` (code) | `rsub` | follows the row substitution from a row to an extension, `Empty` or an unbound row variable; the row twin of `head` |
| `Typ`, `Rw` (`subst/model.rs`) | `typ`, `row` (`Goat_ott.v`) | a function keeps its arguments together (Rocq curries); `Variant` has no Rocq constructor (Rocq models tags with `typ_Grp`), and the checker's row unification treats it as a record, so the proofs do too; an `Ext` entry carries its method flag, which `row_Ext` does not (ADR 0034); a `mu` binder is a named variable (Rocq uses `typ_Bvar`); `Float`, `Bool`, `Unit`, `String` are `typ_Float`, `typ_Bool`, `typ_Unit`, `typ_String` |
| `typ_of`, `args_of`, `rw_of` | `typ_Var`, `typ_Arrow`, `typ_Record`, `typ_Mu`, `row_Empty`, `row_Var`, `row_Ext`, `row_Maybe` | an `Extend` entry's method flag is kept after the field, where `row_Ext` has none (ADR 0034), and a `Maybe` entry's flag is erased; a `Maybe` entry's presence variable becomes `row_Maybe`'s first type, as a `typ_Var`; `Origin` is dropped |
| `typ_below`, `rw_below` | `Ftv_typ`, `Frv_typ` (`Calculus/Defs.v`), bounded | every variable a type mentions, binders and row variables included, is below a bound: the support of the type lies inside the variables that exist |
| `Kinds::sort` | `sort` (`Calculus/Defs.v`: `k_Any`, `k_Eq`, `k_Numeric`, `k_Literal`, `k_Quot`) | the finest of the set's kinds that has a sort, in the order `Quot`, `Literal`, `Numeric`, `Eq`; `Appendable` and `Ordered` have no sort in `Calculus/Defs.v` and read as `Any`, and that is kept: they get no Rocq counterpart: the plain code checks them (`Kinds::allows`, `Kinds::merge`) as the old code does and escapes on a pair they reject, and no claim about substitutions needs them, since `respects` is stated over the sorts of `Calculus/Defs.v`. A set with both `Literal` and `Quot` reads as `Quot`, which is weaker than the set (`Literal` is `Int` or `Float`, so the set is `Float` only); a merge that would need it escapes |
| `Kinds::conflict_free` | none | `Numeric`, `Ordered` and `Literal` exclude `Appendable` (`Kinds::conflicts`) |
| `Store::typ_at`, `row_at` | `tsub`, `rsub` (`Calculus/Defs.v`) | the substitution at a trail position, partial where the calculus is total (an unbound variable is `None`, not the identity) |
| `Store::sort_at`, `row_sort_at` | `dsort`, `rk_sort` (`denv`, `rkind` in `Calculus/Defs.v`) | the sort map at a trail position, `Any` outside its support |
| `Store::lacks_at` | `rk_lacks` (`Calculus/Defs.v`) | the labels a row variable lacks, at a trail position |
| `rl`, `lacks_grow`, `respects` (lacks clause), `tail_goal` (`plain/`) | `rlacks`, `rlacksD`, `LK` (`Calculus/Defs.v`, `Goat_ott.v`) | a substituted row has no entry of the label and ends in `Empty`; a substitution gives each lacking variable such a row, so a row variable lacks nothing in `rl`, as `rlacks` has it under `d_any`. `rl_d` reads a variable's lacks set from the store, as `rlacksD` of `Calculus/Defs.v` reads it from the kind environment `D`, and is what `ld_t` uses. `rl` treats a `Maybe` entry of the label as an absent entry with `rlacks_t` behind it. The bound row lacks the labels of the variable bound to it, read through the store, as `lacks_kept` |
| `rl_rd`, `rl_ex`, `closed_rd`, `closed_ex`, `lacks_kept`, `rebind_keeps` (`plain/`) | `rlacksD`, `req_abs` (`Calculus/Defs.v`) | `rl_rd` reads a row through its row variables' bindings, dropping an entry that reads absent (`gone`), and lacks a label when no entry of it is left and the row ends in `Empty` or an unbound row variable that lacks it; `closed_rd` is the same ending in `Empty` only; `lacks_kept` is `absent_lacks`: a bound row variable's binding lacks what the variable lacked. The calculus has the strict `rlacks` (a `Maybe` entry of the label is not allowed), which `rl_rd` relaxes to an entry that reads absent, so that a row that `eqv_rw` reads as `Empty` counts. `req_abs` itself is still not stated: nothing here says the entries other than the one `unify_absent` binds keep a rest that lacks their label |
| `rwf_rd`, `rows_wf`, `binds_wf`, `rebind_wf` (`plain/`) | `rlacksD` on each entry, `row_Maybe`, `req_abs` (`Calculus/Defs.v`) | every entry on the spine of a row, read through the row bindings, has a row behind it that lacks its label, whatever its presence; every bound row variable is bound to such a row. The calculus builds rows this way; the unifier proves it kept, for `surface` and for the entries `settle_absent` and `unify_absent` bind, and takes it of the rows it is given |
| `pres_in`, `kept`, `gone`, `rest_of` (`plain/`) | `row_Maybe`, `req_abs` (`Calculus/Defs.v`), `PRESENT` | a presence that reads as `Unit` makes its entry the extension it stands for; one that reads as `Bool` (absent) is dropped by `eqv_rw`, a level per entry, on the presence alone: `req_abs` also needs the row behind the entry to lack its label, which is `absent_lacks`, not yet proved; `settle_absent` binds it for two entries whose rests `row_lacks` has checked |
| `eqv_rw` (Maybe cases), `unify_pres`, `unify_entries`, `absent_pres`, `unify_absent` (`plain/`) | `rsat` for `row_Maybe`, `unify_presence` in the old code | the `Maybe` entry's presence variable binds only to a presence: `Unit`, or another presence variable; the Rocq `rsat` for `row_Maybe` (`P = Bool \/ sat D k T`) is the one `rsat_b` states |
| `Tgt::None` (`plain/`) | none | "no variable": a store that agrees with another on every binding, for `lemma_fin_bind` |
| `Store::wf`, `limit` | `supp_ok` (`Calculus/Defs.v`), loosely | the store's support is inside the variables handed out |
| `Table::reading_at`, `reading`, `holds`, `write_ensures` | none (store semantics) | specify the table, not the calculus |

### The audit of `UnifierMostGeneral`

Statement A takes `UnifierMostGeneral` (`Completeness/UnifierSpec.v`) as a hypothesis, and the Verus
theorem for `Unifier::unify` is meant to restate it (ADR 0044, amendment 2026-12-11). One row per premise and conclusion names the Verus spec function that states it today.
"none" means no spec function exists yet; the last column says what is open. As
with every row of the table above, nothing machine-checks the correspondence, and the reviewer
reads both sides.

| `UnifierMostGeneral` part | Coq text (`Completeness/UnifierSpec.v`) | Verus spec fn today | Until |
| --- | --- | --- | --- |
| input shape: `pf`, `atT n`, `DOk D n` | `pf`, `atT` (`Completeness/Unifier/RecordRows.v`), `DOk` (`Inference/Sorts.v`) | `typ_below`, `rw_below`, `Store::wf` | nothing |
| the class of the inputs (amendment 2026-12-14, fourth part) | `UnifierMostGeneralOn C`; `UnifierMostGeneralCertain` at `verusClass` (`certainT`, `bindsTo`), `UnifierMostGeneralUncertain` at its complement | `mg_arm` (`xf_in`: `xf_t`, `xf_rw` of the two `full`s; or `res` of one side a variable and of the other neither it nor a record). `certainT` also excludes `typ_Grp` and `typ_Mu`; `xf_t` excludes `Rec` and admits `Variant` | done; `UnifierMostGeneralUncertain` is not covered |
| premise 1, `KR D d_any Sg` | `KR` (`Inference/Sorts.v`): `kres`, `rkres` | `respects`: sorts (`sat_b`, `rsat_b`) and lacks (`rl`: syntactic, a row variable lacks nothing, as `rkok d_any` reads it) | nothing |
| `DsrtA D Sg` (row sorts `Any` or `Eq`, no `Numeric` or `Quot` atom sent to a record) | `DsrtA`, `DrowA`, `NNA` | none. As a premise it is not needed: `most_general` holds without it. As a conclusion (`PkgF`'s `DsrtA D' S2`) it is not restated: `carries` does not say it of `sg2` | open (conclusion half) |
| premise 2, `psA Sg Ti` | `psA`, `psAr` | `ps_a`, `psr_a`, `ps_args` (an index recursion over a function's arguments, `lemma_ps_func`); `prem_one` asks it of `full(s, t)`, `lemma_prem_one_func` hands it to the parts (second part), asked by `mg_pre`, so by `most_general`; presences compared with `==`, not `teq` (the same on `Unit`, `Bool` and a variable) | done on `mg_arm`; the rest is the gap |
| premise 3, `ldT D Sg Ti` | `ldT`, `ldR` | `ld_t`, `ldr_d`, `rl_d` (`rlacksD`, the lack read from the store), `prem_one` asks it of `full(s, t)`, asked by `mg_pre`, so by `most_general`; `rwf` on row-variable images, with `rl` read as `rlacks` | done on `mg_arm`; the rest is the gap |
| premise 4, `af d_any Sg Ti` | `af`, `afr` | `af_t`, `afr_t` (`sat_b` at `Eq`), in `prem_one`, carried across a call by `lemma_prem_carry` (`lemma_sat_kall`: `sat_b` is invariant under `kall`), asked by `mg_pre` | done on `mg_arm`; the rest is the gap |
| premise 5, `RowsAgree Sg T1 T2` | `RowsAgree`, `AgT`, `AgL`, `rents` | `rows_agree`, `ag_n`, `ag_args`, `ag_l`, `ag_rows`, `rents` (depth-indexed `AgT`; the three Coq examples are `example_rows_agree_*`), `prem_pair` asks it of the two `full`s, asked by `mg_pre`. `example_rows_agree_not_through_binding` shows it does not pass from a variable to its binding. `ag_l` also asks a dead pair's flags to agree, which has no Coq twin: the calculus has no flags | done on `mg_arm`; the rest is the gap |
| premise 5b, `MeetsAgree D Sg T1 T2` (amendment 2026-12-14, second part) | `MeetsAgree`, `Meets`, `junction`, `covered`, `rtail`, `rless`, `rdrop`, `rkeep` | `meets_agree`, `meets_ag`, `meets`, `meets_eq`, `meets_from`, `meet_part`, `row_part`, `junction`, `covered`, `row_tail`, `rw_less`, `rw_drop`, `rw_keep`; `mg_pre` asks it of the two `full`s with the store's lacks. `meet_part` also pairs flags and enters variants, which the calculus does not have | done on `mg_arm`; the rest is the gap |
| premise `nodupT T1`, `nodupT T2` (added 2026-12-12) | `nodupT`, `nodupR`, `spine` | `rows_nodup`, `nodup_fields`, `spine` (`no_duplicates` at each record), asked by `mg_pre` | done on `mg_arm`; the rest is the gap |
| (no Coq premise) the flag discipline `fd`: flag variables and type variables are disjoint | none: the calculus has no method flags | `flag_disc` (`fd_t`, `fd_rw`, `fd_flag` of `full(s, a)` and `full(s, b)`, over a set `fs` of flag variables), carried by `fd_carries` inside `carries`; the checker meets it; asked by `mg_pre` | done on `mg_arm`; the rest is the gap |
| premise 6, `teqD d_any (apT Sg T1) (apT Sg T2)` | `teqD` (`Calculus/Defs.v`) | `unifies` (`kall`), which reads a `Maybe` as `req_pre`, `req_abs`, `req_absf`, `req_swap_em` and `req_swap_mm` do (`lemma_kr_all_pre`, `_abs`, `_absf`, `_swap_em`, `_swap_mm`), with `d_any`'s lacks (a row variable lacks nothing) and presences compared with `==` | done on `mg_arm`; the rest is the gap |
| success: `Stable (unify_tD f ... = Some (s, D', n'))` | `Stable` (`Completeness/Core/Fuel.v`) | `r.plain && !r.refuted`, no escape; `plain_on_fragment`: under `respects`, `unifies` and `in_fragment`, a run with no `Gap` among `Limit`, `Cycle`, `Ordered`, `Maybe`, `Mirror`, `Open` is plain | `Maybe`, `Mirror`, `Open` emptied; `Open` lost `bind_var` |
| (no Coq premise) the fragment of statement A's inputs | the paper's restriction to non-recursive types, no receivers, no `Appendable`; kinds read as sorts, so `Ordered` is `Any` and `Quot` beats `Literal` | `in_fragment`, `frag_store`, `no_rec`, `Kinds::fragment`, `Kinds::fits`. The checker types a list as a recursive type, so `no_rec` leaves out list programs, which `plain e` keeps | the final lemma assumes it of the first store and pair; every plain step keeps it, so no later step leaves it |
| conclusion 1, the re-choice `Sg'` at atoms dead-only in both inputs (amendment 2026-12-14), with `teqD` images | `ReChoice`, `occT`, `deadT`, `deadOnly` | `re_at`, `same_at`, `occ_t`, `occ_args`, `occ_rw`, `dead_t`, `dead_rw`, `dead_only`, `re_free`, `re_bound`, `re_at_s`, `re_choice` (of the two `full`s), in `mg_step` as `exists sg1`: at every atom `sg1` gives `sg`'s type and row images, or the atom stands in `full(s, a)` or `full(s, b)` and every occurrence, as a type or a row variable, is inside a field `sg` reads absent, or (Verus only, amendment 2026-12-14, third part) the atom is bound in the store and `sg1` reads it as its binding's reading, which has such an atom; and `kall` of the images under `sg1` and `sg`. Same atoms as Coq, except that `occ_t` and `dead_t` also walk a method flag (the calculus has none) and neither enters a recursive type (outside the fragment). Every arm closes with `sg1 = sg`. `lemma_dead_frame`, `lemma_re_keeps_parts_dead` and `lemma_re_keeps_seq` give the frame and the composition of re-choices for any images | done on `mg_arm`; the rest is the gap |
| conclusion 2, `kres D D'`, `rkres D D'` | `PkgE` | `good` (`sorts_ok`, `binds_sorted`) | nothing |
| conclusion 3, `KR D' d_any S2`, `Sg'` factors through `s` | `PkgD` (of `Sg'`) | `agree(sg1, sg2, ..)` and `respects(sg2, s)` in `mg_step`, `lemma_factors`, per variable; `lemma_apply_full` (a respecting `sg` makes `t` and `full(s, t)` equal up to `req`, under `ps_a` and `flags_leaf` of the reading) and `lemma_carries_bind` (step 2's bind case) | done on `mg_arm`; the rest is the gap |
| conclusion 4, the images of the old atoms meet premises 2 to 4 at `S2` and `D'` | `PkgE` (`ldT`, `ldR`), `PkgF` (`af`, `afr`, `DsrtA`), `PkgD` (`psA`, `psAr`) | `carries` (`psA`, `ldT`, `af` and the lacks, of the old variables `s` leaves free), used by `lemma_prem_carry` to move premises 2 to 4 to the next sub-call, and composed by `lemma_carries_trans`; a conclusion of `unify_plain` through `mg_step` (`most_general`), except `DsrtA` (row above). `flags_leaf` of what an old variable reads as is not carried by a call without the flag discipline (`example_flag_bound_off_leaf`); `carries` carries the discipline (`fd_carries`), which gives it (`lemma_fd_carries_flags_leaf`) | done on `mg_arm`; the rest is the gap |

The premises `DOk D n` and `DsrtA D Sg` are not in the amendment's list of six; they are the
environment conditions `unify_tD_complete_full` has (`DOk`, `DrowW`) and `PkgF` carries
(`DsrtA`). Premise 5 is the Coq text that `differential/rowfuzz -agree` tests: `hco` without its
scalar-clash disjunct.

