# Verus proofs for `goat_unify`

The specifications and proofs live **inline** in `unify/src/*.rs`, inside `verus!` blocks next
to the code they are about. There is no second copy to keep in step: on stable cargo the
`verus!` macro erases every `spec`, `proof`, `requires`, `ensures`, `invariant` and `decreases`,
and what is left is the plain Rust the crate always had.

Eleven modules of the real engine sit inside `verus!` and are verified: `table.rs` (the
trail-stamped table), `store.rs` (the checker's substitutions, constraint tables and id counter,
with the abstraction map to the calculus), `plain.rs` (the plain fragment of the unifier and its
soundness theorem), `req.rs` (finished types and rows up to `req`, as an equivalence relation), `inst.rs` (instantiating a scheme: step A1 of ADR 0044), `quantify.rs` (the variables a scheme quantifies: step A2), `envindex.rs` (the environment index: step A3), `flow.rs` (numeric widening: step A5), `resolve.rs` (the variables a type ends in: step A3b), `envtrack.rs` (the sync of the environment index),
Eight modules of the real engine sit inside `verus!` and are verified: `table.rs` (the
trail-stamped table), `store.rs` (the checker's substitutions, constraint tables and id counter,
with the abstraction map to the calculus), `plain.rs` (the plain fragment of the unifier and its
soundness theorem), `req.rs` (finished types and rows up to `req`, as an equivalence relation), `inst.rs` (instantiating a scheme: step A1 of ADR 0044), `quantify.rs` (the variables a scheme quantifies: step A2), `cycles.rs` (reachability for the held-equation cycle cut: step A4a),
and the type definitions in `ty.rs`, `kinds.rs` and `span.rs`. Their
impls and tests, and the rest of `unify/src/unifier.rs` (everything outside the plain
fragment), sit outside `verus!` and are not verified yet; they have unit tests only. Verus reads
them as external code, and `run.sh` passes `--edition=2024` because they use let chains.
`unify/src/lib.rs` only declares the modules.

The spike's arena unifier, which held the only soundness theorem until P2 (base types and
functions over a toy arena), is gone: `plain.rs` proves the same fragment over the real store
and the real `Ty`.

    proofs/verus/install.sh   # once: Verus + its rustc, pinned in PINS
    proofs/verus/run.sh       # verify the crate (add --time for a breakdown)
    proofs/verus/run.sh cert  # verify the certificate checker against cert/src/spec.rs (ADR 0045, docs/design/vtyping-audit.md)

## CI

`.github/workflows/verus.yml` (job `verus`, self-hosted `goat-runners`) runs `run.sh` (and `run.sh cert`) on a PR or
push to main that changes `unify/**`, `cert/**`, `proofs/verus/**`, `Cargo.lock` or the workflow, and on
manual dispatch. Any other PR skips the work and reports success, so the check can be required.
There is no schedule. The Verus release is cached on the hash of `PINS`; the rustc comes from
rustup on the pod.

Measured on the runner (2026-12-01, 121 verified, 0 errors; the local count is 160 after the
plain unifier replaced the arena spike, P3 added most-generality and the occurs check, P4a
added records, and P4a2 added row variables; the local count is 196 after P4a3, 199 after P4a4, 221 after P4r (recursive types) and 242 after P5 (sorts) and 243 after P6a (receivers), 373 after P5b (about 48 s locally), 382 after P5c (24 to 50 s locally, the run varies with load), 327 after
most-general and refutation up to `req` (`req.rs`), about 14 s of verification, not yet
re-measured on the runner):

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
(`Int`, `Float`, `Str`, `Bool`, `Unit`), functions, and records whose rows line up entry by
entry, closed or ending in a row variable (P4a and P4a2, below), over the real `Store` and the
real `Ty`. Records and variants share one row walk (`unify_rows`); a variant row is unified as the
old code does, with the row kind carried only to the rest of the unifier.
`Unifier::unify_ty` calls it first, and hands the pair to the rest of the unifier
(`Unifier::unify_node`, the unchanged old code) through `Outside::escape` whenever the pair
leaves the fragment. The pair leaves it when:

- the variable to bind has kinds and the type it meets is not a constructor with no parts, a
  foreign type, a variable, a record or a variant (V4f, below), or
  those kinds do not fit (P5, below), or the occurs check hits (which ties a knot or raises a
  cycle). The check is `occurs_plain`, verified: it walks the type through both substitutions, through
  functions, through the body of a recursive type, and through the fields, method flags and tail
  of records and variants, and answers "hit" also when it meets an uncertain entry, or runs past
  `OCCURS_WORK` nodes or `OCCURS_DEPTH` levels, so "no hit" is a proof that no reading of the
  type ends in the variable. The old `occurs_deep` also looked inside the rest; a pair that needs
  that goes to the old code, which does it as before;
- two records, or two variants, meet, and their rows reach a pair that is not in the fragment (row level, below):
  the rest of that pair, from that entry on, goes to `Unifier::unify_row` through
  `Outside::escape_row`, and the entries before it stay unified by the plain code;
- either side's head is a receiver variable (P6a, "Receivers" below);
- the recursion is 256 deep (the rest of the unifier restarts it).

Theorem, for a call `unify_plain(store, out, a, b, fuel)` whose inputs mention only variables
that exist (`typ_below(typ_of(a), limit)`). Below, `sg` ranges over every substitution
(`Subst`, a map from variables to types), `apply(sg, t)` is `t` with its variables replaced
(a recursive type is left alone), `respects(sg, s)` says `sg` extends the
store's bindings (each bound variable stands for what its binding stands for, up to `req`) and
`unifies(sg, a, b)` says `kall(apply(sg, a), apply(sg, b))`: the two images are equal to every
depth with the rows of records and variants, wherever they sit, equal up to reordering (`req`,
below). A `Subst` also carries the sorts of the variables its images mention (`tsort`, `rsort`),
and `respects` also says each variable's image is, up to `req`, a type that satisfies the sort
the store gives the variable (`sat_b`, `rsat_b`; "Sorts (P5)", below), that the row it gives each
row variable lacks the labels the variable lacks, and that this row is well kinded (`rwf`: no
entry shares its label with a later entry, and none is followed by a row variable that does not
lack its label):

- always: the store stays well formed (`wf`) and read as of now (`now`), and no id is lost
  (`limit` does not shrink);
- if `r.plain` (no pair escaped): `good(old, final)`, which says the substitution only grew
  (`extends`: every binding of the old store is still there), no variable's sort got coarser
  (`sorts_ok`: an unbound variable's sort is finer than or equal to what it was), no row kind
  changed, no id was handed out, and every type variable the call bound reads as satisfying the
  sort it had before (`binds_sorted`: `ssat`; a row variable bound had sort `Any`);
- if `r.plain && r.clean` (no failure was raised either): `gives(final, e0, e1, a, b)`, where
  `e0` and `e1` are the set of assumed pairs (below) before and after the call. It says that in
  every store `sf` that extends `final`, for every depth `n`, if each pair of `e0` is `eqv` at `n`
  in `sf`, then `a` and `b` are `eqv` at `n` and so is each pair of `e1`. With `e0` empty, which
  is the case when `Unifier::unify` starts, this is `sound(final, a, b)`, which says
  `eqv(final, a, b, n)` for every depth `n`;
- if `r.plain && !r.unclaimed`, most general: every `sg` that `respects` the old store and `unifies`
  the inputs has an extension `sg2` that `respects` the final store and agrees with `sg` below
  the old `limit` (`agree`: the same image for every variable that existed, and the same
  sorts). The extension is `sg` itself unless the call took fresh ids (`surface` below). This
  holds also when a failure was raised (`too_complex`, or a clash or arity failure, where the
  claim below makes it vacuous). `lemma_factors` turns it into the usual form: `reads(final, t, u,
  n)` (the final store reads `t` as the finite type `u`) gives `kall(apply(sg, t), apply(sg,
  u))`, so `sg` is `sg` composed with the final substitution up to `req`;
- if `r.plain && !r.unclaimed && r.refuted` (a clash or an arity failure was raised): no `sg` that
  `respects` the old store `unifies` the inputs, so there is no unifier to be more general than.
  A pair whose labels differ at the front is covered: its two rows are equal up to `req` only
  if the label of the first is in the other row, and `surface` looks there;
- if the old store is finite (`fin`: every type reads as a finite type, that is, no chain of
  bindings is endless and no type contains itself) and `r.plain`: the final store is finite.
  `lemma_finite_unifier` then says that two types made equal (`sound`) read as finite types
  that are equal up to `req` (`teq_req`), when neither reading holds a recursive type
  (`rec_free`).

- if `r.plain && r.clean && mg_arm(old, a, b)`: the most-general claim of `UnifierMostGeneral`,
  under its premises and up to its re-choice, with the premises carried to the next call
  (`mg_out`, read without anything opaque as `most_general` by `lemma_most_general`). `mg_arm` is
  a variable against a non-record, or two inputs whose readings hold no entry of uncertain
  presence and no recursive type ("As built, V3d" below).

`r.unclaimed` says the claims that ask `!r.unclaimed` are withheld from the call: it unfolded a recursive pair or
met one again, or it unified an entry of uncertain presence (`req.rs` reads a `Maybe` as the end
of a row, which is the wrong reading once the presence is decided). The most-general and
refutation claims, and `lemma_finite_unifier`'s equality of readings, are restricted to runs and
readings without a recursive type: `apply` and `reads` treat a recursive type as a constant, and unfolding
does not. Soundness (`gives`), `good`, `fin` and well-formedness hold of every plain run, with or
without a recursive type.

Up to `req` means: two rows are related (`rperm`, in `req.rs`) when they end alike (the first
row variable or `Empty`, which must be the same) and, for each label, the entries with that
label, in order, are related pairwise, field and method flag. An entry of uncertain presence is
read as `req` reads it (V3a, "As built, V3a" below): present as an extension, absent as no entry
when the row behind it lacks the label, absent with free field and flag otherwise. This is `req`
of the calculus on finished terms: on terms with no entry of uncertain presence `kall` is
`teq_req` (`lemma_kall_teq_req`, `lemma_teq_req_kall`, which now ask `rec_free`), the relation
`teq_to` of the D5 table to every depth, and, unlike
`teq_to` at one depth, it is reflexive, symmetric and transitive (`lemma_kt_refl`,
`lemma_kt_sym`, `lemma_kt_trans`), so `lemma_req_trans` derives `req_trans` for it. Taking a
row apart one label at a time (`lemma_rperm_find`, `lemma_kr_all_find`, `lemma_kr_all_cons`)
is what the most-general and refutation proofs use: a first entry is looked for in the other
row, and its field, flag and the two rests are related.

Why `respects` asks for well-kinded rows. A substitution may give a row variable an image with
two entries of one label, or one that ends in a variable that does not lack the label. The
unifier's result, which gives the variable that follows a grown row (`surface`) the lack of that
label, would not be more general than such a substitution, and no extension of it would
`respect` the final store (the lack of the fresh variable would fail). The theorem is about
every substitution whose row images are well kinded, which is what the calculus's kinding of
rows lets the checker build.

`eqv` reads each side through the substitution (`res`: follow bindings until a constructor or an
unbound variable) and compares heads. Two functions are equal when their arguments and results
are, to one level less; a recursive type that meets a constructor or another recursive type is
equal when the two, unfolded to their constructors (`open_head`), are equal one level less; any
other pair of heads is equal when it is the same type; so an unbound variable equals only
itself. `lemma_reads_agree` links this to Rocq: if both sides also read as
finite types (`reads`, which substitutes bindings to depth `n`), those types are `teq_req`,
equal with the rows of records and variants equal up to `req`. The proof of the theorem has no
assumption about the inputs besides existence of their variables.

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
- Anything about substitutions (most general, refuted) for a run that unified an entry of
  uncertain presence (P4b, "Entries of uncertain presence" below): such a run is `unclaimed`,
  and `mg_arm` excludes its inputs unless one of them is a variable against a non-record. This is
  the gap V3 leaves ("As built, V3d").
  An entry whose presence is already decided absent, a pair of entries with different
  labels, an entry whose presence has kinds, a row variable against a row holding an entry of
  uncertain presence, and two entries whose fields could clash also escape.
- Anything about a type variable that has kinds and meets a type with parts other than a record
  whose fields are variables or constructors with no parts (P5, P5b, P5c; "Sorts, continued (P5c)"
  below), or about a row variable whose kinds include `Appendable`, or that meets a row with an
  entry of uncertain presence or a field of another shape. Those pairs escape. A variable that
  meets a recursive type it occurs in (a knot to tie) escapes too.
- Anything about a substitution that treats a recursive type other than as a constant:
  `apply` leaves one alone, so a substitution counts only if it does too.
- Anything about a substitution that is not well kinded (`respects` asks for it, above), and
  anything about the lacks of the variables a call took (`surface`'s fresh ids): `sg2` agrees
  with `sg` below the old `limit`, and the final store's lacks of a fresh id hold of `sg2` too,
  which `respects` states and the proof of `surface` shows from the well-kindedness of the
  grown variable's image.

### Recursive types (P4r)

A pair with a recursive type at the head is handled in `unify_plain` as the old `unify_node`
handles it (its `(Ty::Rec(..), _)` arm, which a pair reaches only when it is not a variable
against something):

1. the two are the same type (`Assume::Same`): nothing to do, the types are equal by reflexivity;
2. the set of assumed pairs is full (more than `MAX_UNFOLDINGS_PER_UNIFY`): `too_complex`;
3. the pair is already assumed (`Assume::Hit`): it is being unified further up, or was, so it is
   taken as equal;
4. otherwise the pair is added (`Assume::New`), both heads are checked against the unfolding
   budget (`within_budget`, else `too_complex`), unfolded to their constructors (`unfold_head`),
   and the unfolded pair is unified by a recursive `unify_plain` call with one less fuel.

The assumed set is the unifier's (`Unifier::assumed`); the proof sees it as the ghost
`Outside::assumed`, a set of pairs of `Typ`, which `Outside::assume` reads and extends and every
other `Outside` method that is not an escape leaves as it was. Nothing is known of it after an
escape, which is why a run that escaped claims nothing.

Soundness is coinductive, and `gives` is its guarded form. A call that hits a pair in `e0` takes
`eqv` of the pair at level `n` from the hypothesis `hyp(sf, e0, n)`. For a new pair `p`,
`lemma_rec_levels` shows by induction on `n` that `p` holds at every level when the unfolded call
gives its result under `e0 ∪ {p}`: `p` at level `n + 1` is the unfolding at level `n` (the
`eqv` arm for a recursive head consumes a level, so a hit is always one level further down than
the pair it assumes), and the unfolding at level `n` needs `p` at level `n` only. The call's
claim about the pairs it added (`hyp(sf, e1, n)`) is what lets a later sibling hit a pair a
finished sibling assumed. `hyp` and `gives` quantify over every store `sf` that extends the
call's final store, because a later call can only grow the store, and the hypothesis about the
pairs is read in the last one.

`eqv`'s recursive arm applies when neither head is an unbound variable (a recursive type against
an unbound variable is equal only if they are the same type, as any constructor against one is).
The plain code never meets that pair in the arm: a variable against anything goes to the bind
step, whose occurs check now walks a recursive type's body (`occurs_plain`, `Ty::Rec`) and hits
where the old `occurs_deep` did, so a knot to tie goes to the old code.

What the proof does not cover is `Ty::unfold_head` (`external_body`, in the table of trusted
assumptions): that it computes `open_head` of the type it reads as, which restates `Ty::substitute`
(`subst_ty`: a binder for the variable shadows it and is not renamed, a row variable is not a type
variable, a `Maybe` entry's presence variable is left as it is).

### Sorts (P5)

A type variable with kinds (`Store::kinds`) used to send every pair it met to the old code. It is
now bound in `unify_plain` when the kinds step is simple, as `Unifier::unify_node` does it: the
variable loses its kinds (`take_kinds`) and is bound, after the budget and the occurs check. The
kinds step is `push_kinds`, which has two cases and escapes (writing nothing) for anything else:

1. **The variable meets a constructor with no parts** (`Int`, `Float`, `Str`, `Bool`, `Unit`).
   `Kinds::allows` says whether every kind in the set accepts it, as `Unifier::constrain_kind`
   does (`Eq` any; `Appendable` `Str`; `Numeric`, `Ordered` and `Literal` `Int` and `Float`;
   `Quot` `Float`). A constructor that breaks a kind is a violation, which the old code raises, so
   the pair escapes before anything is written.
2. **The variable meets another variable `y`.** `y` takes on the kinds of both (`Kinds::merge`, a
   field-wise union, which is what `constrain` builds by adding one kind at a time). The pair
   escapes when the union conflicts (`Numeric`, `Ordered` or `Literal` with `Appendable`). When
   one side's sort is `Literal` and the other's `Quot`, no sort of `Calculus/Defs.v` is finer than
   both (`Literal` is `Int` or `Float`, `Quot` is `Float` or a record of such), and both
   variables are bound to `Float` instead ("As built, V4g").

`kind_step(old, final, x, y)` is what the step leaves: `x` has sort `Any`, no other variable's
sort changes, and `y`, the variable `x` is bound to, gets a sort that is one of the two it had
and finer than both. `good` says only that sorts did not get coarser (`sorts_ok`), so the rest of
the theorem is unchanged.

`sat_b` and `rsat_b` restate `sat` and `rsat` of `Calculus/Defs.v` over `Typ`, with the target
environment `kres` takes (`sg.tsort`, `sg.rsort`) in place of `D'`; a binder of a recursive type
counts as `Eq` inside its body (`typ_Bvar`). `respects(sg, s)` now adds `sorted_by(sg, s)`: for
every variable, `sat_b(sg, sort_at(s, v), sg.ty(v))`, and for every row variable `rsat_b`. So the
most-general claim is over the substitutions `kres` accepts: a kinded variable's image has to
satisfy its sort, whatever sorts the variables of the image have (`sg.tsort`). The proof of it
for a kinded bind is `lemma_sorted_step`: `x` has sort `Any` afterwards (`lemma_sat_any`), and `y`
has one of the two sorts, each of whose `sat_b` the old `sorted_by` gave (for `x`'s, using that
`unifies` makes `sg.ty(x) == sg.ty(y)`). A call that kept the kinds as they were
(`lemma_sorted_by_kinds`) carries `sorted_by` over unchanged, since it depends only on the kind
tables.

Soundness is `ssat(s, k, t)`: what `t` reads as (`res`) satisfies `k`, which holds when it ends
in a variable the store leaves alone of sort finer than `k`, or in a constructor with no parts
that satisfies `k`, or (P5b) in a record under `Eq`, `Numeric` or `Quot` whose fields each satisfy `k`
and whose row ends in `Empty` or a row variable of sort finer than `k`; any other constructor is
claimed to satisfy only `Any`. `ssat` is therefore conservative: it implies `sat` and is false on
a variant, a function, a recursive type and a record with an entry of uncertain presence under a
sort above `Any`. A record's fields are reached through the store's bindings, so no structural
measure decreases; `ssat` is `ssat_n` at some depth `d` (`ssat_n`, `rssat_n`), `d` counting every
entry and every record level followed, and `ssat` is `#[verifier::opaque]` (an open `exists` made
`unify_rows` exceed its rlimit). `binds_sorted` says each variable bound had its old sort
satisfied by what it was bound to; `lemma_ssat_ext` and `lemma_ssat_finer` make it survive
later binds and finer sorts, which `lemma_good_trans` needs.

`Appendable` and `Ordered` stay at sort `Any` (the D5 table): `Calculus/Defs.v` has no sort for them
(`Appendable` is about the shape of a list, `Ordered` is `Int` or `Float` without the record case
of `Numeric`). A pair they would reject escapes (`Kinds::allows`, `Kinds::merge`), so the old
code raises the violation as before. What the kernel does not claim for them is that a plain
bind respects them: `Kinds::allows` mirrors `constrain_kind` and the unit test
`the_plain_kinds_step_leaves_what_the_rest_of_the_unifier_leaves` compares the two on every
combination of the six kinds against each leaf and variable. Giving them a sort would need a
`Calculus/Defs.v` change (a new `sort` with `finer` and `sat` cases), which is outside this slice.

Not covered by P5 (P5b and P5c below took part of it): a kinded variable against a function,
variant or recursive type.

### Sorts, continued (P5b)

Two cases of a kinded variable `x` meeting a type with parts are in the fragment.

**A closed record whose fields are variables or constructors with no parts** (`bind_record`).
`Unifier::constrain_row` pushes each kind into the fields in turn; the kernel pushes the whole
set at once with `Kinds::merge`, and the two agree on the final sets (the unit test
`the_plain_kinds_step_leaves_what_the_rest_of_the_unifier_leaves` compares the stores after both
paths on every combination of kinds against records among other types). The steps:

1. `Kinds::fits_record`: no `Appendable`, `Ordered` or `Literal`, which no record satisfies
   (`constrain_kind`); else the pair escapes.
2. `check_row` decides, without writing, that every field takes the kinds: its head (`head`) is a
   variable that is not `x`, not a receiver and whose merge succeeds, or a constructor with no
   parts that `Kinds::allows`; the row ends in `Empty` (through `row_head`) with no entry of
   uncertain presence and no row variable. Anything else escapes before anything is written, so
   a record that fails part-way leaves the store as the old code finds it.
3. `push_row` (with `push_field`) writes the kinds on each field. `pushed(s0, s, ks, x, fs)` is
   what the walk leaves: sorts only got finer (except `x`), a variable other than `x` has sort `ks`
   only if it is the head of a field (else it kept its sort), and every field is a variable at
   least as fine as `ks` or a constructor that satisfies it, never `x`. `entries(s, rw, fs)` says
   the row reads as entries with those fields and then ends.
4. `x` loses its kinds and is bound to the record. `ssat` of the record holds
   (`lemma_ssat_record`) and so does `good` (`lemma_good_of_rec`).
5. Most general: a substitution `sg` that respects the old store and unifies the two gives `x` an
   image `tx` of sort `ks`; up to `req` it is the record, so `kr_all` relates its row to the
   record's (`lemma_kall_rows`) and `lemma_entries_sat` takes the rows apart entry by entry
   (`lemma_kr_all_find`, `lemma_rsat_find`): each field's image satisfies `ks`, the witness a
   field variable's finer sort needs (`lemma_sorted_pushed`). A field variable's new sort is its
   old one or `ks`, as in the variable case.

The run is `clean` and not `unclaimed`: the record has no entry of uncertain presence and no
recursive type, so the most-general claim holds. Not done: a record with an open end (a row
variable at the tail adds a row kind, which P5c below takes), an entry
of uncertain presence (`Unifier::constrain_row` binds its presence variable to `ABSENT` when the
field can never meet the kind, and `held_offender` reads the `held` spreads; neither is modelled,
so such a record escapes), a nested record, variant or recursive field (the walk is flat), and a
list under `Appendable`. A variant under `Eq` takes the same walk (V4f).

**A scalar kind against a type that is not a number** (`refuse_scalar`). When the variable's kinds
are `Literal` alone or `Ordered` alone and the other side is a string, boolean, unit, function,
record, variant or recursive type, `Unifier::unify_node` finds `constrain` failing at once (no
other kind has run, so nothing is written), keeps the kinds, leaves the variable unbound and
raises `NotNumber` (the branch for `Kinds::is_scalar`). The kernel does the same through
`Outside::not_number`, which takes the store and is trusted to leave it unchanged, as `clash` is.
The run is `plain`, not `clean`, and not `unclaimed`: the store is as it was, so a substitution
that respects it still does. With sort `Literal` the run is `refuted` (`lemma_literal_refutes`: a
constructor other than `Var`, `Int` or `Float` is related up to `req` only to a constructor of its
own kind, and none satisfies `Literal`). With `Ordered`, whose sort is `Any`, it is not. A kinds
set that is not one scalar kind alone (an earlier kind would push into a record's fields before
the scalar one fails) still escapes.

A function against `Eq` or `Numeric` is also a violation, but the old code then binds the
variable to the function and raises (the failure is not scalar). `good` cannot say that bind: a
function satisfies only `Any`, so `binds_sorted` fails. That pair escapes.

### Sorts, continued (P5c)

Row variables carry sorts of their own (`Store::row_kinds`, `row_sort_at`), and a bind can now
write them.

**Row sorts in `good`.** `good` no longer says `row_kinds` is unchanged. `rsorts_ok(old, new)`
says an unbound row variable's sort only got finer, as `sorts_ok` does for type variables, and
`binds_sorted` says a row variable bound between the two stores had a sort that its row satisfies
(`rssat`, the row counterpart of `ssat`: `rssat_n` at some depth, or the sort is `Any`;
`#[verifier::opaque]` for the reason `ssat` is). `lemma_rssat_n_ext` follows a row variable that a
later store binds, as `lemma_ssat_n_ext` follows a type variable, so `lemma_good_trans` holds for
both.

**A kinded variable against an open record** (`bind_record`, `check_row`, `push_row`). The
record's row may end in a row variable `rv`. `check_row` gained the arm `Row::Var(rv)`: the kinds
must merge with the row kinds of `rv` (`Store::row_kinds_of`, `Kinds::merge`), as `add_kind`
decides it, and `push_row` writes the merge (`set_row_kinds`). `entries(s, r, fs, e)` now names
the end `e` (`Empty` or `Var(rv)`). `row_pushed(s0, s, ks, e)` says what the walk left of row
sorts: none changed for a closed row, and for an open one `rv` took a sort that is its old sort or
`ks`, and is finer than both (the postcondition of `Kinds::merge`). `lemma_entries_sat` also
returns, for `e = Var(rv)`, a row that is the image of `rv` up to `req` and satisfies `ks`: the
witness `sorted_by` asks of `rv` once its sort is `ks` (`lemma_sorted_pushed_core`).
`lemma_ssat_record` needs `end_ok(s, ks, e)`: the end's row sort is at least as fine as `ks`.

**A row variable with kinds against a row** (`unify_rows`, `push_bound_row`). The variable `x` is
bound first, exactly as an unkinded one is (budget, occurs check, `lack_tail`, `bind_row`,
`pass_lacks`). Before the bind, `Kinds::fits_record` (no `Appendable`, `Ordered` or `Literal`) and
`check_row` decide without writing that the row takes the kinds, and either failing escapes with
nothing written. After the bind, `push_bound_row` walks the row `x` was bound to (`push_row`, with
`u32::MAX` standing for the excluded type variable, since no type variable is bound here) and
takes `x`'s row kinds out (`take_row_kinds`, which now also says nothing else changed).
`rows_pushed(s0, s, x, rw)` is what it leaves: the tables are the same, `good(s0, s)`,
`rssat(s, s0.row_sort_at(x), rw)`, and every substitution that respects `s0` respects `s`.
`respects(sg, s0)` already says `x`'s image is, up to `req`, the row `x` is bound to and satisfies
`x`'s sort, and `lemma_sorted_pushed_core` turns that into the sorts of the fields and the tail.
`lemma_good_rowbind` joins the unkinded bind to the push: the first leaves `x` bound with its old
sort, which the push then shows its row satisfies.

The old code binds `x`, then takes its kinds and runs `constrain_row` on the bound row. The kernel
does the same, in the same order, after every check that could escape. The run is `clean` and not
`unclaimed`: no entry of uncertain presence is involved.

**Still outside.** A row variable with kinds that `surface` would grow into a fresh entry (the
fresh field and tail variables take the kinds) escapes. So do an entry of uncertain presence under
a kinded push (`constrain_row` binds its presence variable to `ABSENT` when the field can never
meet the kind, and reads `held`), kinds with `Appendable` (`constrain_list`), a field that is not
a variable or a constructor with no parts (nested record and variant fields), and a variant or a
function under `Eq` or `Numeric` (ratified as an escape in P5b).

Unit tests: `the_plain_kinds_step_leaves_what_the_rest_of_the_unifier_leaves` now also varies the
kinds of the row variable that ends one of the records and compares the stores after both paths;
`an_open_record_passes_the_kinds_to_its_fields_and_its_row_variable`,
`a_row_variable_with_kinds_binds_to_a_row_whose_fields_take_them` and their refusal counterparts
cover the plain paths and the escapes without writes.

### Records (P4a) and rows with tails (P4a2)

Two heads that are records go to `unify_rows`, which walks the two rows together as
`Unifier::unify_row` does. At each step it follows a row variable that the row substitution binds
(`row_head`, the row twin of `head`), then:

- two closed ends, or one row variable twice, are equal;
- a row variable against any other row binds the variable (`bind_row`), the first row's variable
  when both are variables, as the old code does (no older-to-newer swap for rows). The variable
  may have kinds (P5c below; a lacks set is allowed, see "Lacks sets" below), the other row must be within
  the unfolding budget (`Outside::within_row_budget`; if not, `too_complex` is raised and the
  call stops, as the old code does), and the occurs check `occurs_row_plain` must find no hit;
- two entries with the same label unify their method flags (`unify_flag`, below), then field
  against field (`unify_plain` on `(field_a, field_b)`, so the failures come in the order the old
  `unify_row` raises them, a failed field does not stop the rest), then their rests;
- anything else (an entry of uncertain presence, two labels that differ, a closed end against an
  entry, a flag `unify_flag` cannot settle, a row variable whose kinds the other row cannot take, a label the variable lacks on the row it meets, an occurs hit)
  is handed to `Unifier::unify_row` from that pair on (`Outside::escape_row`), and the call is not
  `plain`. A walk of `ROW_SPINE` entries also hands the rest over.

The theorem holds for it as for functions, with `eqv_rw` for `eqv` and `unifies_rw` for `unifies`:

- `eqv_rw(s, ra, rb, n)`: read both rows through the row substitution (`rres`); two extensions
  with the same label are equal when their fields read the same (`eqv`) and their rests are
  equal, each one level down, as a constructor is; two extensions with different labels are
  equal when one's label is in the other row, behind entries with other labels, and its field
  and the rows without that entry are equal (`eqv_swap`, with `rfind_m` finding the entry); an
  entry of uncertain presence whose presence reads as absent is dropped, one level per dropped
  entry (the left row's first); any other pair of heads is equal when it is the same row, so an
  unbound row variable equals only itself. `eqv` calls it for two records, one level down.
- `Subst` is now a pair of maps, one for type variables and one for row variables, and
  `respects(sg, s)` says it extends both of the store's substitutions. `unifies_rw(sg, ra, rb)`
  is `apply_rw(sg, ra) == apply_rw(sg, rb)`, where `apply_rw` applies `sg` to the field of each
  `Ext` and `Maybe` entry and replaces a row variable by the row `sg` gives it.
- `reads_rw` reads a row through `rres` as `eqv_rw` does. `occ_free_rw` and `leaf_free_rw` extend
  `occ_free` and `leaf_free`; the target of an occurs check is `Tgt::Ty(x)` or `Tgt::Row(x)`, and
  `lemma_fin_bind` covers both kinds of bind (`bnd_ok`), so finiteness holds after `bind_row` too.
  `lemma_factors` covers records with tails.
- `good` also says an unbound row variable's sort only got finer (`rsorts_ok`), that every lacks
  set only grew (`lacks_grow`), and that every row variable bound had a sort its row satisfies
  (`rssat`; P5c). `limit` may grow (`new.limit() >= old.limit()`):
  an id a call took is at or above the old limit, so it was unbound, unkinded and lacked nothing
  in the old store (`lemma_unbound_above`). `Store::now` also holds of the row substitution,
  the row kinds and the lacks table, which the checker's `view_now` already sets.
- A clash between a record and a function, a constant, or `Unit` is raised and `refuted` as for
  any two heads; the record's row is not looked at.

#### Lacks sets (P4a3)

A row variable `x` that lacks labels (`Store::lacks`) is bound as the old code binds it
(`Unifier::lack`, then the budget, the occurs check and the bind):

1. `lack_tail` walks the row `x` is bound to through the row substitution and the entries, with
   the same work and depth bounds as the occurs check. A label `x` lacks on the spine, an entry of
   uncertain presence, or a spent bound is a `Hit`: the pair goes to `Unifier::unify_row` before
   anything is written, which raises `HiddenLabel` as before. A walk that reaches `Empty` is
   `Closed`; one that reaches an unbound row variable `u` is `Tail(u)`.
2. After the budget check, and also when the budget is spent (the old code has already passed the
   labels by then), `pass_lacks` gives `u` every label `x` lacks (`Store::inherit_lacks`, a union
   of the two sets). Nothing is written for `Closed`, or when `x` lacks nothing.
3. The bind (`bind_row`) is as before. The occurs check runs before it, so `u` is not `x`.

`respects(sg, s)` has a third clause: for every row variable `v` and label `l` with
`lacks_at(s, v, l)`, `rl(s, sg.row(v), l)`. `rl` says the row has no entry labeled `l` and ends in
`Empty` or in a row variable that lacks `l` in `s` (`rlacks` of `Goat_ott.v`, with a variable's set
read from the store). So a substitution counts only if it gives each lacking variable a row
without those labels, which is the calculus's side condition on a row variable's image.

`lack_tail` proves `tail_goal(s, row, u)`: a substitution that respects `s` and gives `row` a
substituted form that lacks `l` gives `u` a row that lacks `l`. With the walk's other output,
that `u` receives `x`'s labels, `lemma_inherit_respects` shows that every substitution that
respected the old store and unified the pair respects the store after the labels pass, for both
the bind path and the budget path. The check that no label of `x` shows on the spine is not part
of the proof: a call that finds one escapes, and a call that does not claims only what `respects`
gives it. A substitution that gives `x` a row with such a label does not respect the old store, so
the claims are vacuous for it either way. `rl` does not change under `req` (`lemma_rl_kr`: a row
lacks a label when no entry has it, and the tail lacks it, which rows related up to `req` share),
so the lacks hold of a substitution that equates rows only through a reordering.

Not claimed: that the row `x` is bound to lacks `x`'s labels, read through the store as a fact
about the final store. That claim does not compose (a later call may bind a variable the earlier
reading went through to a row with the label), so it needs a store invariant, `absent_lacks` of
the P4b design, which P4b introduces. Until then the code check and `respects` carry it.

Rows follow the same rule as types for what is not plain: a pair that escapes mid-row claims
nothing, and its `plain` is false, so the claims about substitutions hold only for a call that
met no escape. `bind_row` is the one place the plain code writes a row; it takes no fresh id
(`limit` is unchanged), so `good` did not need to widen for the first half of P4a2.

#### Method flags and variants (P4a4)

An `Ext` entry of `Rw` keeps its method flag (ADR 0034) as a type after its field (`Rw::Ext(label,
field, flag, rest)`; `goat.ott` has no flag, so the abstraction map adds one, and a `Maybe` entry
still has none). `eqv_rw`, `reads_rw`, `apply_rw`, `leaf_free_rw`, `rw_below` and `rl` read it as
they read the field, and `occurs_row_plain` walks it, so every lemma about a field holds of a
flag. A flag is a type, so a flag variable is an ordinary type variable and `Subst` needs no new
component.

`unify_flag` is the old `Unifier::unify_method` for the cases the proof covers: it follows both
flags to their heads (`head`), and
- two equal heads, or one variable twice, change nothing;
- a variable against a variable or a constant (`Int`, `Float`, `Str`, `Bool`, `Unit`) binds the
  first side's variable, as `unify_method` does (no older-to-newer swap), after the occurs
  check and a no-kinds check; it takes no budget, no fresh id and does not note the binding
  (`Outside::note_bound`), as the old code does not;
- two different constants raise `MethodFlag` for the label (`Outside::method_flag`) and the
  call is `refuted`: a constant is left alone by `apply`, so no substitution makes them the same;
- anything else (a flag that is a function or a record, a variable that has kinds, an occurs hit)
  leaves the store as it was (`!r.plain ==> *final == *old`) and `unify_rows` hands the whole
  entry to `Unifier::unify_row`, which runs `unify_method` itself.

`unify_rows` calls `out.entry_start()` before the flag step, so a `MethodFlag` failure is
blamed on the list element as it is in the old code. The unifier raises it before the field's
failures, as `unify_row` does.

A variant is a record whose rows go through the same `unify_rows`. `Typ::Variant` has the
structure of `Typ::Record` in `eqv`, `reads`, `apply`, `leaf_free` and the occurs check, and a
variant against a record or a function is a clash. `Unifier::unify_row` takes the row kind only
for failure wording, the knot it ties and the kinds it checks, none of which a plain pair
reaches, so `Outside::escape_row` takes `variant: bool` and passes the kind through when a pair
escapes. No type is `outside` the fragment now (P4r): a recursive type is unfolded.

What the code does that no proof checks: the flag step and the variant arm are covered by the unit
tests in `unifier_tests.rs` and by `checker/tests/equivalence.rs`, which also covers the order of
decisions.

The rest of the unifier is not called when a pair is plain, so a plain call raises only the
failures `unify_plain` itself raises (`clash`, `arity`, `too_complex`). The unit tests in
`unifier_tests.rs` (`plain_fragment`) pin each of those, and each escape.

Behaviour is unchanged by construction: `unify_plain` makes the same decisions in the same order
as the old `unify_ty` for every pair it keeps (the swap that binds the newer variable to the
older, the budget check before the occurs check before the kinds check, the argument pairs
unified as `(b_i, a_i)`, then the result), and a pair it does not keep reaches the old code
whole. `checker/tests/equivalence.rs` is the gate for that claim.

### Entries of uncertain presence (P4b, first part)

`Rw::Maybe(label, pres, field, flag, rest)` now keeps its method flag, so that an entry whose
presence reads as present is the extension it stands for. `eqv_rw` reads a head through `kept`:
a `Maybe` whose presence variable reads as `Unit` (`pres_in`) is the `Ext` with the same parts.
A `Maybe` whose presence does not read as present is an entry of its own, equal to a `Maybe`
with the same label when the presences read the same (`res(p1) == res(p2)`), the fields and
flags are equal and the rests are; any other pair of heads is equal only when it is the same
row. `lemma_eqv_rw_of_res_eq`, `_sym`, `_mono` and `_ext` carry the new cases (`lemma_pres_in_ext`
and `lemma_pres_same_ext` say that a presence that reads as present, or two that read alike,
keep doing so in a store that extends it).

New verified code:

- `unify_pres` makes two presences agree as `Unifier::unify_presence` does when neither is absent:
  a variable (with no kinds) takes `Unit` or the other variable, the first side's variable first.
  It proves `good`, `fin`, no new id, and that the two presences read as one `Some` head
  afterwards. Anything else, a presence that reads as `Bool` included, leaves the store as it was
  and returns `false`.
- `unify_entries` unifies two entries with one label, at least one of which is a `Maybe`:
  presences, then flags, then fields, then the rows behind them, in the old code's order. It
  proves `wf`, `now`, `good`, `fin` and `gives_rw` (soundness for every store that extends the
  final one). Two `Maybe` entries whose fields could both be taken as the one way out of a clash
  (`Unifier::must_be_absent`) go to the old code: `is_open_var` lets the pair stay only when a
  field reads as a variable with no kinds, for which `fields_clash` is never true; any other
  pair goes to `settle_absent` (below), which hands it to the old code unless the fields clash. `unify_rows`
  calls it for `(Maybe, Maybe)`, `(Maybe, Ext)` and `(Ext, Maybe)` heads.

Held equations (`Unifier::held`, ADR 0033): the list is only read, by `held_offender` inside
`constrain_row`, which runs when a row variable with kinds is bound; the kernel takes that case
only for a row with no entry of uncertain presence (P5c), and `unify_pres` writes no list. It binds a presence variable, which `held_offender`
resolves when it reads, so nothing has to be preserved.

What is proved is soundness, `good`, `fin`, `wf` and `now`. The run's `unclaimed` flag is true on any
`unify_entries` path, so the most-general and refutation claims leave it out. `req.rs` now reads a
`Maybe` as `req` does (V3a), but the arms that unify entries are not yet proved against that
reading, and `respects` does not yet ask the premises `psA`, `ldT`, `af` and `RowsAgree` (V3b, V3c).
`rec_free_rw` is false for a `Maybe`, so `lemma_finite_unifier` and
`lemma_reads_agree` do not speak of readings that hold one.

### Absent entries (P4b, second part)

`eqv_rw` drops an entry whose presence reads as `Bool` (`gone`): the entry on the left goes first,
and each drop takes one level, so `eqv_rw(s, Maybe(..p..| r), rb, n)` is `eqv_rw(s, r, rb, n - 1)`
when `p` reads as absent. The right row's absent head is dropped the same way once the left's is
not, and `lemma_drop_right` says that drop is available whatever the left row is.

A level per dropped entry keeps `lemma_eqv_rw_ext` at a fixed depth. A store that extends `s`
drops no fewer entries than `s` does, and each costs a level, so a pair needs no more depth in
`s2` than in `s`: a pair of entries that was equal while its presence was open takes one level in
`s` and two in `s2`, where both are dropped, and the rows behind them were equal one level deeper
than `s2` asks. The earlier worry that this breaks `lemma_eqv_rw_ext` had the inequality
backwards. `lemma_eqv_rw_of_res_eq`, `_sym`, `_mono` and `_ext` carry the new case, with
`lemma_gone_ext` (a presence that reads as absent keeps doing so) and `lemma_drop_right`.

New verified code: `absent_pres` binds a presence that reads as a variable with no kinds to
`Bool` and proves `good`, `fin` and that the presence reads as absent afterwards. `unify_absent`
unifies an entry of uncertain presence with the closed end of the other row, as the old code does
where it meets a closed end (`surface` finding nothing in `Empty`) and at its `(Empty, Maybe)`
arm: it binds the presence and unifies the row behind the entry with the closed end. It proves
`wf`, `now`, `good`, `fin` and `gives_rw`, and the run is `unclaimed`. A presence that is not a
variable with no kinds escapes.

`settle_absent` unifies two entries of uncertain presence with one label whose fields clash
(`Outside::fields_clash`, the old `Unifier::fields_clash`) and whose rows behind them both lack
the label (`row_lacks`, a walk through the store that answers `false` where the old code would
answer `true` only because the row is longer than the walk, which hands the pair to the old
code). Presences that read as variables are joined (`unify_pres`) and bound to absent
(`absent_pres`, which also proves that every type reading as the presence reads as `Bool`
afterwards), `Outside::forced_absent` records the `forced_absent` diagnostic (read through the
store, like `clash`, because the diagnostic shows the fields as they resolve), and the rows
behind the entries are unified. It proves `wf`, `now`, `good`, `fin` and `gives_rw`, and the run
is `unclaimed`. The check `fields_clash` is trusted and not proved: soundness does not depend on
it, since two entries that are both decided absent are dropped by `eqv_rw` whatever their fields
are. Whether the decision is the most general one is a claim the run leaves out.

`absent_lacks`. The calculus drops an entry only when the row behind it lacks the label
(`req_abs`); the code, and `eqv_rw`, drop on the presence alone. `rl` reads a row variable's lacks
set, not its binding, so it cannot say that a row variable that lacks `l` keeps lacking it once it
is bound. Two things close that gap, both proved.

- `lacks_kept(s)`: every row variable that lacks `l` and is bound has a binding that reads as
  lacking `l` (`rl_ex`, from `rl_rd`: the row read through the row bindings, with an entry whose
  presence reads as absent dropped, has no entry of `l` and ends in `Empty` or an unbound row
  variable that lacks `l`; the fuel `n` counts the bindings followed, and `rl_ex` hides it). Every
  verified write keeps it, as an implication (`lacks_kept(old) ==> lacks_kept(final)`, so no caller
  has to establish it): `bind_row` through `lack_tail`, which now proves that a row it does not
  `Hit` on lacks every label the variable lacks, once the variable the spine ends in has been given
  them (`pass_lacks`); `surface`'s grown variable, whose entry is not the label (`lacks_has`
  checked) and whose rest inherits the lacks; and every step that writes neither row bindings nor
  lacks sets (`lemma_kept_same_rows`). `unify_rows` refuses to bind `x` to a row that ends in `x`
  itself, before `bind_row`, with the escape the occurs check takes anyway; the lemma needs it, and
  the check is never true after `occurs_row_plain` answers no, so no verdict changes.
  `lemma_rl_persist` is where the invariant is used: a row that lacks `l` still does after more row
  variables are bound, as long as each one that lacked `l` is bound to a row that lacks it.
- `unify_absent` proves, for `r.plain && r.clean`, that the entry reads as absent (`gone`), that
  the row behind it reads as lacking its label (`rl_ex`), and that both rows read as closed
  (`closed_ex`: `closed_rd` is `rl_rd`'s counterpart, a row read through the bindings with absent
  entries dropped that ends in `Empty`). `unify_rows` proves the claim it needs for that: when one
  row reads as `Empty` and the call is plain and clean, both read as closed afterwards. The claim
  is structural, not an `eqv` one, so it does not depend on the assumed pairs.

Row variables bound to rows with entries of uncertain presence (V2a). `reads_rw` reads a `Maybe`
entry as an `Ext`, presence variable included, so `occ_free_rw` sees an occurrence behind the entry
(a cycle through the rest of the row would otherwise pass the check, since the old `reads_rw` read
a `Maybe` as itself). `lemma_reads_rw_mono`, `_bind`, `lemma_fin_rw` and `lemma_occ_free_rw_maybe`
carry the new case; `lemma_factors` and `lemma_factors_rw` gain `rec_free`, since `rperm` takes the
tail of a row that ends in a `Maybe` as is. `occurs_row_plain` and `lack_tail` walk the entry
(`lack_tail` still answers `Hit` for a label the variable lacks, which the old code binds absent).
The binding of a row variable to such a row is now plain: the six corpus pairs of a row variable
against a `Maybe` front no longer escape, and four type-variable occurs escapes went with them
(`plain_coverage`: presence 8 to 2, type variable occurs 7 to 3).

#### As built, V2 (the swap case)

An extension against an entry of uncertain presence with another label (`Ext{y} | Empty` against
`Maybe{x} | r`) is now plain (`unify_swap_maybe`, called from `unify_rows`), as the old code's
`Extend` arm does it: `surface` finds the extension's label in the other row, past the entry, and
the flags, the fields and the rows without the entry are unified. What changed in the proofs:

- `surface` takes `maybe_ok` and, when it is set, walks and grows through an entry of uncertain
  presence whose label is not the one asked for (a `Maybe` with that label still escapes). The
  `Ext`/`Ext` arm passes `false`, so its proofs are as before; the run reports `rfind_m`, not
  `rfind_k`, when it passed an entry.
- `rfind_m` is `rfind_k` passing such entries, and `eqv_swap` finds through `rfind_m`. `lemma_rfind_k_m`
  says `rfind_m` agrees where `rfind_k` finds, and `lemma_rfind_m_k` says the converse for a row that
  reads as one with no entry of uncertain presence, which is what `lemma_reads_rw_agree` needs.
  `rfind_k` stays Ext-only because `lemma_rfind_apply` and `lemma_reads_rw_find` are false past a
  `Maybe` (`rperm` takes the tail of a row that ends in a `Maybe` as it is).
- `eqv_rw` has two arms for an extension against an entry of uncertain presence that is still open
  (the swap, `eqv_swap` on the entry's row). `lemma_eqv_rw_sym` needed nothing (the arm reads the
  same from either side), `lemma_eqv_rw_mono` and `lemma_eqv_rw_ext` carry the arm, and
  `lemma_swap_head_l` and `_r` show that a swap found in the other row, passing entries, makes the rows
  equal, whether the entry at the head of the other row is dropped, open or present.
- The run is `unclaimed`, as every run that holds an entry of uncertain presence.

What is left, and why. `plain_coverage` counts 2 "row escape, presence" on the equivalence corpus, both
`Ext{y} | Empty` against `Maybe{x} | Var r` where `r` has row kinds (`Some`, not appendable): `surface`
returns none on a row variable with kinds. They go with the `af` obligation. The mirrored order
(an entry of uncertain presence on the left, an extension on the right) is taken up in "As built,
V4b".

#### As built, V1b (presence variables shared by entries, `settle_absent`)

A presence variable that `absent_pres` binds to `Bool` makes absent every entry that reads it, in
rows the call never looked at. The calculus drops such an entry only when the row behind it lacks the
label (`req_abs`), so those rows must already have that shape. The store has no list of entries to
state it over, so it is a property of a row: `rows_wf(s, r)` says every entry on the spine of `r`,
read through the row bindings, has a row behind it that lacks its label (`rl_ex`), and does not
depend on any presence. What is proved:

- `lemma_rwf_persist`, `lemma_rows_wf_good`: a row that is well formed stays so through a step
  that is `good`, keeps `lacks_kept` and binds only well formed rows (`rebind_wf`), whatever
  presence it binds. So binding a presence variable to `Bool` leaves every well formed row's absent
  entries with a lacking rest. `lemma_wf_gone_lacks` states that for the head entry of a row.
- `binds_wf(s)`: every bound row variable is bound to a well formed row. `surface` keeps it
  (`lemma_binds_wf_step`: the row it grows a variable into ends in a variable that lacks the label),
  and gives a well formed row behind the entry it found when the row it searched was well formed (it
  also keeps what the other labels lacked, `rl_ex`, which `lemma_rl_to_rres` carries through
  `rres`).
- `settle_absent` proves, for a plain run, that both entries read absent and that the rows behind them
  lack their labels in the final store: `row_lacks` now says `rl_ex` of what it checked, and
  `lemma_rl_stays` carries it through the run (it needs `lacks_kept`, which every write keeps).

The limit: `rows_wf` is about the spine of a row. `unify_rows` binds a row variable to whatever row
the pair holds, and a field's own record meets `unify_plain` with a row nobody told the unifier is
well formed, so `binds_wf` is kept by `surface` only; keeping it through `unify_rows` and
`unify_plain` needs a well formedness of types (`rows_wf` of each record in a type) as a premise of
the run, which is what V3 states about its inputs. The old code is not assumed to keep it either.

Not done, in the order the next step would take them:

1. Closed by V1b for the part the unifier can state (see "As built, V1b"). What it does not cover is
   the part that needs the checker: that every row handed to the unifier, and every record in a
   field, is well formed to begin with.
2. `surface` of a row variable that has row kinds still returns none (the fresh field has to take
   the kinds, which needs the `af` obligation of "P4b design" first); the two "row escape,
   presence" pairs left in the equivalence corpus are of this shape (see "As built, V2" below).
3. Most-general and refuted for runs that hold an entry of uncertain presence. `req.rs` now reads
   `Maybe` through `apply` (V3a, "As built, V3a" below); `unclaimed` stays true on every such run
   until the arms are proved against it (V3c). It depends on 1: `apply` can drop an entry as
   `req_abs` does only where the rest lacks the label.

#### As built, V3a (`req.rs` reads an entry of uncertain presence as `req` does)

`rcols`, `rtail`, `rfind_t`, `rperm` and `kr_all` no longer take a `Maybe` as the end of a row.

- `rtail` walks through a `Maybe`: a row ends in `Empty` or a row variable.
- `rcols(r, l)` lists the entries of `r` labeled `l` as (presence, field, flag), an extension with
  presence `Unit`. A `Maybe` with presence `Unit` is such an entry too (`req_pre`). A `Maybe` with
  presence `Bool` is no entry when `rcols` of its rest is empty and its rest ends in `Empty`
  (`req_abs`, with `rlacks` read as the calculus reads it under `d_any`: a row variable lacks
  nothing); otherwise it is an entry with presence `Bool`. Any other presence is an entry of its
  own. The test reads the rest as `rcols` reads it, so it is bottom-up, as `nfR` in `Calculus/Defs.v`.
- `erel` relates two entries when their presences are the same and, unless that presence is
  `Bool`, their fields and flags are related (`req_absf`: an absent entry's field and flag are
  free). Presences are compared with `==`, not with `teq`: the two agree on `Unit`, `Bool` and a
  variable, which are the presences `psA` lets through (V3b).
- Entries of different labels do not constrain each other, which is `req_swap`, `req_swap_em`
  and `req_swap_mm`.
- `rfind_t(r, l)` finds the first entry labeled `l` only when it reads as an extension. An entry
  of uncertain presence ahead of it, with another label, is kept in the row that is left. A `Maybe`
  with the label that is not `Unit` ends the search (`None`), whether it reads as an entry or
  not. `lemma_rfind_cols` and `lemma_rperm_find` carry this, and `lemma_kr_all_find` and
  `lemma_kr_all_cons` keep their statements.
- `lemma_kr_all_pre`, `_abs`, `_absf`, `_swap_em` and `_swap_mm` state the five rules of
  `Goat_ott.v` for `kr_all`. `lemma_kr_all_end` now says a row related to `Empty` or a variable
  ends in it and has no entry that reads as one, since a row that is not itself an end can read as one.

What this changed in `plain.rs`:

- `rl` reads a `Maybe` with the row's label as `rlacks` of the normal form does: it lacks the
  label when its presence is `Bool` and `rlacks_t` of its rest holds, and holds an entry
  otherwise. `lemma_rl_kr` needs this (`kr_all` rows lack the same labels). `rwf` now asks of a
  `Maybe` what it asks of an extension (its rest lacks the label and is itself `rwf`), which is
  the row half of the type-level `rows_wf` that V3b adds.
- `lemma_rl_remove`, `lemma_rwf_find`, `lemma_rsat_find`, `lemma_rfind_len` and `lemma_rwf_mono`
  carry the `Maybe` case; `lemma_rl_maybe_rest` is new.
- `surface` claims the most-general step only when `!maybe_ok`. Under the new reading a row
  that passes a `Maybe` has an `rfind_t` the proof no longer makes vacuous, and the claim for such a
  row is V3c's.
- The `teq_to` mirror (`lemma_kt_teq_to`, `lemma_kall_teq_req`, `lemma_req_trans`) asks `rec_free`
  of its types: `teq_to` has no rule for an entry of uncertain presence, so it is the twin of
  `req_empty`, `req_var`, `req_head` and `req_swap` only. The five rules above are stated on
  `kr_all` directly.

#### As built, V3b, first part (the spec predicates, and `respects` reads a lack syntactically)

`rl`, the lack that `respects` asks of the image of a row variable (and `rwf` of a row's entries),
no longer reads the store: a row variable lacks nothing, and a row that ends in one lacks no
label. That is `rlacks` of `Goat_ott.v` under `d_any`, which `KR D d_any` asks of `sg`
(`rkok`). Before, an image that ended in `Var(w)`, where the store gave `w` the label, was
accepted by `respects`, while `kr_all` keeps an absent entry that ends in a variable. No proof
changed: `rl` already had no other reader of the store (`lemma_respects_lack_syntactic` states
the result). The store's own reading, which `ldT` needs, is `rl_d`.

Spec functions added, each a restatement of the Coq text named in the D5 table; none is used by
`respects` or `unify_plain` yet (V3c, see "As built, V3b, second part"):

- `ps_a`, `psr_a` (`psA`), `ld_t`, `ldr_d`, `rl_d` (`ldT`, `rlacksD`), `af_t`, `afr_t` (`af`).
  They read a variant's row as a record's and ignore a method flag, as the calculus has neither.
  Presences are compared with `==`, which is `teq` on `Unit` and `Bool`, the two presences `psA`
  allows. `af_t` reads `sat_b` at the sorts `sg` gives its variables, as `respects` does for
  `sat`.
- `rows_agree`, `ag_n`, `ag_args`, `ag_l`, `ag_rows`, `ag_l_eq`, `rents` (`RowsAgree`, `AgT`,
  `AgL`, `rents`). `AgT` is inductive, so `ag_n` is indexed by the depth of the derivation and
  `rows_agree` asks for some depth. The quantifier over labels sits in `ag_rows`, which takes
  `ag_l` as a function value (`ag_l_eq`), as `rperm` takes `kt_eq`: a quantifier whose trigger is
  a call in its own recursion never fires at the fuel the caller asks for. The entries `AgL` pairs are the k-th of each side; a pair with a dead side asks
  `kall` (`teqD d_any`) of its fields, and of its flags (V3c; the calculus has no flags). Two functions of different arity are not related (the
  calculus has none). The three examples at the end of `Completeness/UnifierSpec.v` are proved as
  `example_rows_agree_*`.
- `rwf_ty`, `rwf_fields`: removed in V3b, second part (see below). `nodupT` replaced them.

#### As built, V3b, second part (`nodupT`, and what the threading needs)

The premise on the run's inputs is `nodupT`, not the type-level `rows_wf`. Measured on the
extracted W, `rows_wf` read with `rlacksD` is false at W's calls (`fn(r) r.0` builds `{0:a | r5}`
with a fresh `r5` that lacks nothing; 57% of sampled programs), while `nodupT` held at all 328,278
`unify_tD`/`unify_rD` calls on every fifth program, with 0 violations.

- Coq: `spine`, `nodupT` and `nodupR` in `Completeness/UnifierSpec.v`, and `nodupT T1 -> nodupT T2 ->` in
  `UnifierMostGeneral`. The owed obligation and the measurement are in `proofs/README.md` and in
  ADR 0044's amendment of 2026-12-12.
- Verus: `spine`, `rows_nodup` and `nodup_fields`, with `spine(r).no_duplicates()` at each record
  (a variant's row is read as a record's). `rwf_ty` and `rwf_fields` are gone. `rows_nodup` is
  not yet asked by `unify_plain`: see the next item.

**Not done: threading `ps_a`, `ld_t`, `af_t` and `rows_agree` through `respects` and the `ensures`
of `unify_plain`.** The transfer across a binding that the ticket suspected is false, and it is
mechanized as `example_rows_agree_not_through_binding`:

- The store binds `v` to `{l: Int | rho}` and `rho` lacks `l`. `sg` sends `v` to `{l: Int}` and
  `rho` to `{l absent: Bool}`. Then `respects` holds: `{l: Int}` and `{l: Int, l absent: Bool}`
  are `kall`-related by `req_abs`, and `rl` lets an absent entry stand where a lack is asked.
- The other input is `{l: Int | sigma}` where `sigma` lacks `l` and `sg` sends it to
  `{l absent: Int}`. Both inputs are `nodupT`.
- `rows_agree(sg, v, other)` holds: the lists of `l` are `[live Int]` and `[live Int, dead Int]`,
  and the pairing stops at the shorter. `unifies` holds by `req_abs`.
- At the binding's target the lists are `[live Int, dead Bool]` and `[live Int, dead Int]`. The
  second pair is two dead entries, so `AgDead` asks `kall(Bool, Int)`, which fails. No depth
  works: `forall n. !ag_n(n, ..)`.

So `rows_agree(sg, a, b)` on the inputs as given does not give `rows_agree` on the resolved
heads the recursive calls see, and the recursive `ensures` would be vacuous for this `sg`. The
outer claim is still true there (`sg` itself respects the final store, as `req_absf` makes two
absent entries equal whatever their fields), so the counterexample refutes the proof route, not
the unifier. `ps_a` and `ld_t` have the same shape: `ps_a` reads a variable as true, so it says
nothing of the presences in what the variable is bound to.

What the threading needs instead, left for the next session. In Coq, W applies its substitution
before it calls `unify_tD`, so `psA`, `ldT`, `af` and `RowsAgree` are about the inputs with every
binding applied. The Verus premises should be stated the same way, on `full(s, t)`, the type with
every binding of the store applied (a spec fn that does not exist yet), and each recursive call
asks them of its sub-pair's `full`. That avoids a transfer lemma, since `full` of a function or
a record is made of `full` of its parts. The cost is that a binding made by one sub-call changes
`full` of the next sub-pair, so the premise has to be re-derived after each call from the claim
that `sg2` agrees with `sg` below the old limit, and from `PkgF`'s statement that the images of
the old atoms still meet the premises. That is V3c's `PkgF` work, so V3c and the threading are
one piece.

#### As built, V3c, first part (`full`, the premises on it, the re-choice)

The definitions the threading needs, with no change to `respects` or `unify_plain` yet. All sit
beside `reads` in `plain.rs`.

- `full(s, t)` is `t` with the store's bindings applied: the `choose` of `is_full(s, t, u)`, which
  says `u` is a finite reading of `t` (`reads` to some depth). It is what Coq's W hands to
  `unify_tD` (W applies its substitution first). `lemma_reads_unique` (with `_rw_` and `_args_`)
  says a type has at most one reading, so `full` is a function; `lemma_full_reads` gives one in a
  `fin` store.
- `full` of a function or record is built from `full` of its parts: `lemma_full_func`,
  `lemma_full_record`, `lemma_full_rw_ext` and `lemma_full_rw_maybe` (the last two need the row to
  have a reading, which a record in a finite store gives).
- `prem_one(s, sg, t)` is `ps_a`, `ld_t` and `af_t` of `full(s, t)`; `prem_pair` adds `rows_agree`
  of the two `full`s. Neither is asked by `respects` or `unify_plain` yet. `rows_nodup` stays an
  input premise, as decided (V3b); it is stated on the inputs as given, and Coq states `nodupT`
  of the type W passes, which is `full`. See the D5 table.
- Handing `prem_one` of a function to its parts came in the second part (below).
- The re-choice is `re_b(sg, ps)` (`reB Sg ps`: the atoms of `ps` read `Bool`, rows and sorts as in
  `sg`) with `pres_t`, `pres_r` (`presT`: `p` is the presence variable of an entry of uncertain
  presence, through functions, records and rows). `re_choice(s, sg, ps, a, b)` is conclusion 1 of
  `UnifierMostGeneral`: every atom of `ps` is a presence atom of `full(s, a)` or `full(s, b)`, and
  `re_b(sg, ps)` and `sg` make each `full` the same type (`kall`). `lemma_re_b_empty` and
  `lemma_re_choice_empty` check the definition on the empty set. The claims of V3c are stated up to
  this re-choice, never pointwise: the extension of the substitution agrees with `re_b(sg, ps)`
  below the old limit, for some `ps`, and not with `sg`.

#### The re-choice across the parts of a call (frame, and what it does not give)

The question: a call with two parts (a function's arguments, a record's entries) gets `ps1` from
part 1 against `sg`, and `ps2` from part 2 against `sg2`, where `sg2` agrees with
`re_b(sg, ps1)` below the limit. The whole call needs `re_b(sg, ps1 ∪ ps2)` to make the whole
inputs the same types as `sg` does.

What was checked. `differential/rowfuzz` decides, for a ground `sg` in the class, whether W's
answer factors `sg` exactly, with no re-choice. 20,000 draws on each of 7 seeds in the
`-agree` class, and 7 more with `-sharedpres` (one presence variable for every entry that has
one), gave no `UNSOUND`, `INCOMPLETE` or `NONPRINCIPAL`; the full counts are in the PR. So for a
ground `sg`, `ps = {}` works on all of these, and no counterexample to conclusion 1 turned up.
The oracle has no arrows and no non-ground `sg`, which is where a re-choice is not empty.

What does not compose. The re-choice of part 1 is known to keep part 1's input types
(`re_keeps(sg, ps1, t)` for `t` in part 1) and nothing more. Part 2's claim is about
`full(s1, A2)` under `sg2`, which relates to `re_b(sg, ps1)` applied to the original `A2`; no
fact says `re_b(sg, ps1)` keeps `A2` as `sg` does. It fails exactly when an atom `p` of `ps1`
occurs in `A2` where `sg` reads it live. The class is meant to exclude that case through the `af`
premise (a variable of a dead field whose entries disagree under the witness must occur only in
dead fields of the two whole inputs), and `sp1` in rowfuzz pins the shape:
`{k^x: {m^p: Int}, l^p: Int} ~ {k^y: {m^Bool: Int}, l: Int}` with `p = Unit`, `x = y = Bool` is a
unifier, W refuses it, and the oracle's verdict is `excluded_hco_fsw`: the witness fails the
`hco`/`FsW` filter (by the code, `FsW`'s `AO` clause, since `p` occurs in the live `l` entry; the
verdict does not separate the two), so it is outside the class.

So the per-part route needs one more fact per atom, that `p` occurs in the whole inputs only
where `sg` reads it dead (inside a dead entry, or read `Bool` already). A re-choice of atoms like
that keeps every type they occur in, and the union over the parts is the union of the atoms.
That fact is the `af` premise of the whole call; the Coq conclusion does not say it of `ps`. It
is not proved here and is the thing for the Coq side to state (an extra conjunct of conclusion 1,
`forall p, In p ps -> p occurs in T1 or T2 only where Sg reads it dead`) or for V3c to derive from
`af`.

Proved here:

- `typ_avoids(t, ps)`: no variable of `ps` occurs where `apply` reads `t`.
- `lemma_apply_re_b_avoid`: `apply(re_b(sg, ps ∪ qs), t) == apply(re_b(sg, ps), t)` when `t`
  avoids `qs`. This is the frame: what a re-choice does to a type depends on the atoms that
  occur in it.
- `re_keeps(sg, ps, t)`: `kall(apply(re_b(sg, ps), t), apply(sg, t))`, one input's half of
  `re_choice`. `lemma_re_keeps_avoid` grows `ps` by atoms `t` avoids.
- `lemma_re_keeps_parts`: two parts that mention disjoint atoms; each part's re-choice is a
  re-choice of both.
- `lemma_re_b_union`: `re_b(re_b(sg, ps), qs) == re_b(sg, ps ∪ qs)`.

#### As built, V3c, second part (the premises read through a function)

`ps_a`, `ld_t`, `af_t` and `rows_nodup` read a function's arguments by a recursion on the index
(`ps_args(sg, t, i)`, `ld_args`, `af_args`, `nodup_args`: argument `i`, then the rest), not by a
`forall` triggered on a call of the function being defined. The `forall` could not be used from
outside, because a trigger on a call inside its own recursion does not fire. The ticket named
the depth-indexed device of `ag_rows` (`x = exists n. x_n(n, ..)`); it is not needed here and
would cost something later. Rows are already structural, so a depth would exist only to carry the
quantifier, and a premise stated as `exists n` cannot be rebuilt from the premises of its parts
without taking a common depth (a `max` over a sequence, and a monotonicity lemma). The index
recursion keeps each premise a plain recursive function, with the same meaning as before: the
four have exactly the old values, so nothing that Rust runs, and nothing in a claim, changes.

- `lemma_ps_func`, `lemma_ld_func`, `lemma_af_func`, `lemma_nodup_func`: the premise on a function
  holds exactly when it holds on every argument and on the result (`<==>`, so both directions).
- `lemma_prem_one_func`: `prem_one` of a type that reads to a function is `prem_one` of its
  arguments and result (through `lemma_full_func`). `lemma_prem_one_record` hands a record to its
  row, and `prem_rw` (the three premises on `full_rw(s, r)`) goes through a row with
  `lemma_prem_rw_ext` and `lemma_prem_rw_maybe` (through `lemma_full_rw_ext` and
  `lemma_full_rw_maybe`). The `Maybe` lemma states the presence condition of each premise on
  `apply(sg, full(s, p))`.
- Not done: the variant versions (no `lemma_full_variant` yet), and the direction that builds a
  premise on the substituted type from the premises on the leaves (step 2).

#### As built, V3c, the dead-only conjunct

The coordinator's decision of 2026-12-12 made explicit what `reB` always meant: a re-choice changes
only atoms that `Sg` reads dead in the two inputs. Conclusion 1 of `UnifierMostGeneral` gained
`forall p, In p ps -> deadOnly Sg p T1 /\ deadOnly Sg p T2`, and `re_choice` gained the same on
`full(s, a)` and `full(s, b)`.

`deadT Sg p d T` reads `T` itself (not `apT Sg T`: `reB` changes the atoms that stand in `T`, not the
atoms inside the images `Sg` gives its variables). An occurrence of `p` is allowed when the walk is
inside a dead place `d`: the field of an entry whose presence `apT Sg P` is `Bool`, or the whole
type when `sT Sg p` is `Bool` already. A `Maybe`'s presence position is not inside its own field,
so the presence of a live entry is a live occurrence. The method flag (the extra type of `Ext` and
`Maybe` in Verus) is walked as a type at the surrounding `d`; it is a constant in every use.

Checked: `statementA_loopfree` and `statementA_joinfree` still close with the stronger conclusion
(nothing destructures it). `example_dead_only_live_presence` and `example_dead_only_in_dead_field`
pin the two sides of the definition, and `lemma_dead_avoids` says an atom a type does not mention
(`typ_avoids`) is dead-only in it.

#### As built, V3c, the dead-only frame

`lemma_dead_frame`: when every atom of `qs` is dead-only in `t` under `sg`, `t`'s images under
`re_b(sg, ps ∪ qs)` and `re_b(sg, ps)` are the same type (`kall`). It goes through `kt` and
`rperm` (`lemma_kt_dead`, `lemma_rperm_dead`): the two substitutions differ only at the atoms of
`qs` and both read `Bool` wherever `sg` does (`frame_ok`), so every presence reads the same, and
an entry whose presence reads `Bool` is not compared by `erel`, which is where a re-chosen atom
may stand. An atom that `sg` already reads `Bool` changes nothing, so the walk starts at
`d = false` over the others.

It asks two more things of `t`:

- `ps_a(sg, t)`: a presence is then a variable, `Unit` or `Bool`, and a variable that `dead_t`
  keeps a re-chosen atom out of reads the same under both. Without it a presence could be a
  record with a dead field of its own, which `rcols` compares by `==`. It is premise 2.
- `flags_leaf(t)`: every method flag is a leaf (`METHOD`, `PLAIN` or a flag variable). `erel`
  compares a live entry's flag, `ps_a` says nothing of flags, and the calculus has none. This is
  a new premise, and the threading owes it of `full(s, a)`: a flag variable is bound only to a
  flag.

The compositions step 2 needs: `lemma_re_keeps_dead` (a re-choice that keeps `t` keeps it when
it grows by atoms dead-only in `t`), `lemma_re_keeps_parts_dead` (two parts whose re-choices are
dead-only in each other: the union keeps both, even when an atom occurs in both), and
`lemma_re_keeps_seq` (a re-choice against `re_b(sg, ps1)` after one against `sg` is the
re-choice of the union, by `lemma_re_b_union`).

`dead_t`'s quantifier over a function's arguments is triggered on `xs[i]`, as `typ_avoids` is; on
the recursive call it never fired from outside.

#### As built, V3c, the premises carried across a call

A call's premises are stated on `full(s, x)`. After a call that left the store `s2`, the next
sub-call reads its inputs as `full(s2, x)`. `lemma_prem_carry` takes `ps_a` and `ld_t` from
`full(s, x)` under `sg` to `full(s2, x)` under `sg2`, given `carries(s, s2, sg, sg2, lim)`, the
Verus side of `PkgD`'s `psA` and `PkgE`'s `ldT` for the old variables (below `lim`):

- each old variable `v` reads in `s2` as a type whose image under `sg2` is `(sg.ty)(v)` up to
  `req`, and that meets `ps_a` and `ld_t` under `sg2`;
- each old row variable reads in `s2` as a row that meets `psr_a` and `ldr_d`, and that lacks, as
  `rl_d` reads it in `s2`, every label the variable lacked in `s`.

The proof is two pieces:

- `lemma_full_full`: `full(s2, full(s, x)) == full(s2, x)` when `s2` extends `s`
  (`lemma_reads_ext_full`: a reading in `s` reads on in `s2` at the depth `x` itself does).
- `lemma_carry_t`, `lemma_carry_rw`, `lemma_carry_rl`: the premises on any type below `lim` pass to
  its `full` in `s2`. A presence under `ps_a` is a variable, `Unit` or `Bool`. For a variable,
  `kall` with `Unit` or `Bool` is equality (`lemma_kall_pres`), so the presence reads the same
  and `ld_t`'s lack is asked in the same places.

Also added: `lemma_full_variant`, `rw_fin` (a row has a reading) with `lemma_row_fin` and
`lemma_rest_fin`, and `lemma_full_leaf` and `lemma_full_rw_leaf`.

Not carried yet:

- `rows_nodup`, which stays a premise on the inputs as given (V3b).
- `rows_agree`, which does not pass across a binding (`example_rows_agree_not_through_binding`)
  and is asked of each call's own pair.

`carries` is not yet a conclusion of `unify_plain`; establishing it is part of step 2.

#### As built, V3c, `af` carried

`lemma_prem_carry` now carries all of `prem_one` (premises 2 to 4) from `full(s, x)` to
`full(s2, x)`.

- `lemma_sat_kall`: a type `kall`-equal to one that satisfies a sort satisfies it
  (`lemma_rsat_kall` for rows). It goes through `rcols`: `rsat_b` holds exactly when every entry
  `rcols` reads, unless its presence is `Bool`, has a field that satisfies the sort (`cols_sat`),
  and the row variable does (`tail_sat`); `lemma_rsat_of_cols` and `lemma_rsat_tail` are the two
  directions used. `rperm` pairs the `i`-th entries of a label and relates their fields unless
  the presence is `Bool`. The measure is the catch the ticket named: a field `rcols` returns is
  not a syntactic subterm, so the step from a row to a field is `lemma_cols_sat_kall`, which
  walks the row itself to the `i`-th entry of the label and calls `lemma_sat_kall` on the field
  it finds there. No depth bound was needed.
- `lemma_sat_carry` and `lemma_rsat_carry`: a sort that `apply(sg, t)` satisfies,
  `apply(sg2, full(s2, t))` satisfies. They walk `t`; at a variable they use `lemma_sat_kall`, and
  at a row variable `lemma_rsat_kall`. `lemma_carry_pres` is the presence step that `ps_a` gives.
- `carries` gained four things: the sorts of `sg2` are those of `sg` (`sat_b` reads them); each
  old row variable's image is `(sg.row)(w)` up to `req` (`kr_all`), as a type variable's already
  was; and `af_t`, `afr_t` on what the old variables read as.
- `carries` now speaks only of the old variables that `s` leaves free (`bound(s, v) is None`,
  `rbound(s, w) is None`). For a variable `s` binds, `ps_a` of what it reads as is not a premise
  of anything, so no call could establish it. The carry lemmas ask `free_t(s, t)` (every
  variable `apply` reads in `t` is free in `s`), and `lemma_full_free` gives it of `full(s, x)`
  (`lemma_reads_free`).

#### As built, V3c, step 2: the bind case and the factoring through `full`

Interim lemmas for the `respects` claim in `unify_plain`, not yet wired in:

- `lemma_apply_full`: when `sg` respects `s`, `apply(sg, t)` and `apply(sg, full(s, t))` are equal
  up to `req` (`lemma_apply_reads` walks the reading). It asks `ps_a(sg, full(s, t))` and
  `flags_leaf(full(s, t))`. The first is needed because `rcols` compares presences by `==`, and
  a presence `kall`-equal to `Unit` or `Bool` is that presence (`lemma_kall_pres`), while one
  `kall`-equal to a record need not be the same record. The second is needed because `ps_a` does
  not look inside a flag, so a flag that is not a leaf could hold a presence of any kind.
  `lemma_kr_all_cons_maybe` is the `kr_all` form of `lemma_rperm_cons_maybe`.
- `lemma_carries_bind`: a bind of `x` to `tt` (`bnd_ok`) carries, with `sg` unchanged, from `s0`
  to the new store, given `respects(sg, s)`, `prem_one(s0, sg, tt)` and `flags_leaf(full(s0,
  tt))`. The occurs check (`occ_free` in `bnd_ok`) keeps `x` out of `full(s0, tt)`, so `x` now
  reads as exactly that (`lemma_reads_bind`, `lemma_res_step`, `lemma_full_res_eq`), and its
  premises are those of `tt`'s side. Every other old variable `s0` left free is still free and
  reads as itself.
- `lemma_full_self` (a type with no bound variable is its own `full`, by `lemma_reads_free_self`),
  `lemma_full_res_eq`, and `lemma_ld_mono` (`ld_t` holds on when lacks sets only grow).

What step 2 still owes, and the obstacle found:

- Joining two sub-calls needs `carries` to compose: `carries(s0, s1, sg, sg1, lim)` and
  `carries(s1, s2, sg1, sg2, lim1)` give `carries(s0, s2, sg, sg2, lim)`. For a variable `v` that
  the first call bound, the `kall` conjunct needs `apply(sg1, full(s1, v))` and
  `apply(sg2, full(s2, v))` equal up to `req`, which is the congruence `lemma_apply_reads` proves
  for a respecting substitution, here across a call. That congruence needs
  `flags_leaf(full(s1, v))` for the same reason `lemma_apply_full` does, and `carries` does not
  say it. Adding `flags_leaf` of what each old variable reads as to `carries` is not enough on
  its own: carrying it further asks that a flag variable read as a leaf in the later store,
  which is the "flag variables bind only to flags" invariant the ticket names. It is a fact about
  where a variable occurs, not about one variable's reading, so it is stated per call: the next
  piece is a conclusion of `unify_plain` that `flags_leaf(full(s2, x))` follows from
  `flags_leaf(full(s0, x))` for every `x` below the old limit. `unify_flag` binds a flag variable
  to the other flag, which is a leaf when both inputs' flags are.

#### As built, V3c, the flag invariant does not hold

The per-call conclusion above is false. Nothing keeps a variable that stands in a flag position
out of a type position, and two paths bind a type variable to a type that is not a leaf:

- `unify_plain`'s bind arm: `f ~ () -> Int` binds `f` to the function (no kinds, the occurs
  check passes);
- `bind_record`, which binds a kinded variable to a record.

`example_flag_bound_off_leaf` pins it: after that bind, the record `{l^f: Int}`, whose `full` was
itself and had leaf flags, reads with `() -> Int` as its flag. No premise of the class excludes
the inputs, since `ps_a`, `ld_t`, `af_t`, `rows_agree` and `rows_nodup` do not read a flag. Inside
one call it bites `carries`: `(y, f) -> Unit ~ ({l^f: Int}, () -> Int) -> Unit` binds `y` to the
record in the first argument and `f` to the function in the second, so the old variable `y` ends
reading as a record whose flag is a function.

The other binding paths keep flags leaves: `unify_flag` binds to a leaf (`is_leaf`), `unify_pres`
to a presence, `absent_pres` to `Bool`, and a row binding binds no type variable (the grown row of
`surface` takes a fresh flag variable). So `flags_leaf` cannot be added to `carries` as a fact the
call establishes; it needs a premise that rules the shape out. The flag discipline, next, is that
premise.

#### As built, V3c, the flag discipline

The premise that rules out `example_flag_bound_off_leaf` is a sort discipline: a set `fs` of flag
variables, disjoint from the variables that stand at a type or a presence. The calculus has no
flags, so the premise has no Rocq twin; it is an input premise of the Verus statement beside
`ps_a`, `ld_t` and `af_t` (the D5 table below).

- `fd_t(fs, t)`, `fd_rw` and `fd_flag`: in `t`, read at a type position, every method flag is a
  constant or a variable of `fs`, and every variable at a type or a presence is not in `fs`.
  `flag_disc(s, fs, a, b)` asks it of `full(s, a)` and `full(s, b)`.
- `fd_carries(s, s2, fs, fs2, lim)`: each old variable that `s` leaves free reads in `s2` by its
  sort under `fs2` (`fd_var`: a flag variable as a flag, any other as a type), and each old row
  variable as a row under the discipline. `carries` gains it, and with it the two parameters `fs`
  and `fs2`.
- Each binding path keeps it:
  - `lemma_fd_bind`: a bind of a type variable to a target of the variable's sort, with `fs`
    unchanged. The bind arm and `bind_record` bind a variable that stands at a type, so the
    discipline keeps it out of `fs`; `unify_flag` binds a flag variable to the other flag, a
    leaf; `unify_pres` and `absent_pres` bind a presence to `Unit`, `Bool` or a presence variable.
  - `lemma_fd_bind_row`: a bind of a row variable, under any `fs2` that agrees with `fs` below the
    old limit. `lemma_fd_grown` is `surface`'s grown row: its fresh flag variable joins `fs2` and
    its fresh field variable does not.
- `lemma_fd_carries_trans` composes two calls. It asks that what each old variable reads as after
  the first call lie below the second call's limit, which `lemma_full_vars_below` gives (below).
- `lemma_fd_carry_t` takes the discipline from a type to its reading in a later store, and
  `lemma_prem_carry` now carries it with premises 2 to 4.
- `lemma_fd_flags_leaf` and `lemma_fd_carries_flags_leaf` give the `flags_leaf` that
  `lemma_apply_full` and the frame lemmas ask, from the discipline. `lemma_carries_bind` asks
  `!fs.contains(x)` and `fd_t(fs, full(s0, tt))` in place of `flags_leaf(full(s0, tt))`.

The checker keeps the two sorts apart, so the inputs it hands the unifier meet the discipline
(read 2026-12-12). A flag position holds `METHOD` or `PLAIN`, a variable minted by `fresh()` at
that flag position (`infer.rs`'s field access, `infer_restrict` and a record pattern;
`Unifier::surface`'s grown entry), or a flag copied from another flag position (a spread's
override, `tie_methods`). Instantiation renames each quantified variable to its own fresh one,
and `Unifier::unify_method` and `check_take` bind a flag variable only to a flag. No path puts a
variable minted for a flag at a type.

The discipline is not yet a conclusion of `unify_plain`; it is wired in with step 2.

#### As built, V3c, `carries` composes

`lemma_carries_trans`: `carries(s0, s1, fs, fs1, sg, sg1, lim)` and
`carries(s1, s2, fs1, fs2, sg1, sg2, lim1)` give `carries(s0, s2, fs, fs2, sg, sg2, lim)`, when `s2`
extends `s1`. For an old variable `v`, let `u1 = full(s1, v)`:

- `lemma_full_full` (and `lemma_full_rw_full` for a row variable, through a record) makes
  `full(s2, u1)` the variable's reading after both calls.
- `lemma_carry_t` (and `lemma_carry_rw`, `lemma_carry_rl`) moves `ps_a`, `ld_t`, `af_t` and the
  lacks from `u1` under `sg1` to that reading under `sg2`.
- `lemma_carry_kall` (and `lemma_carry_kall_rw`) is `lemma_apply_reads` across a call: the images
  of `u1` under `sg1` and of `full(s2, u1)` under `sg2` are equal up to `req`. It asks
  `flags_leaf(u1)`, which the first call's discipline gives (`lemma_fd_carries_flags_leaf`), and
  `ps_a(sg1, u1)`, which presences need (`lemma_carry_pres`). Chained with the first call's
  `kall((sg.ty)(v), apply(sg1, u1))`, it gives the `kall` conjunct.
- `lemma_fd_carries_trans` composes the discipline.

Like `lemma_fd_carries_trans`, it needs every old variable's reading after the first call to lie
below `lim1`. Both lemmas ask only that `s1` be well formed, with `lim <= s1.limit() <= lim1`, and
derive the rest with `lemma_full_vars_below`.

#### As built, V3c, `full` stays below the limit

`lemma_full_below`: in a well-formed finite store, `full(s, t)` is below any limit `lim` that `t`
and the store's own variables (`s.limit() <= lim`) are below; `lemma_full_rw_below` is the same for
a row with a reading. The store binds only variables below its limit, to types below it
(`Store::lemma_bound_below`), so a chain of bindings stays below (`lemma_res_k_below`,
`lemma_rres_k_below`), and the proof walks the reading (`lemma_reads_below` and its row and
argument forms). `lemma_full_vars_below` states it for the old variables of a call, in the form
the two `trans` lemmas use.

#### As built, V3c, step 2 stated, and its bind case

`mg_step(s0, s, fs, sg, a, b)` is step 2 for one call from `s0` to `s`: some re-choice `ps` of the
inputs' presence atoms (`re_choice`) and some `sg2` that respects `s`, agrees with `re_b(sg, ps)`
below the old limit, and carries the premises and the flag discipline from `s0` to `s` (`carries`,
with some `fs2`). `lemma_mg_bind` proves it for `unify_plain`'s bind arm: the re-choice is empty
and `sg` is its own witness (`lemma_carries_bind`). "As built, V3c, step 2 wired into the bind
arm" wires it in.

#### As built, V3c, `unify_plain` split by arm

Three arms of `unify_plain` are their own functions, each with `unify_plain`'s ensures over `a`
and `b`: `unify_funcs` (two functions, with the loop over the arguments), `unify_rec` (a recursive
type at either head) and `bind_var` (the bind once the occurs check passes, beside `bind_record`).
Each takes what `unify_plain` knew at that arm as requires: `a` and `b` resolve to `p` and `q`, or
one of them to `x` and the other to `t`. The code runs the same steps in the same order. Verus checks
a function's body as one query, so a body that holds every arm makes Z3 carry all of their facts
at once; the split is what leaves room to wire step 2 in. Measured on CI (`verus` job, `--time-expanded --output-json`, whole crate):

| function | before: time | before: rlimit | after: time | after: rlimit |
| --- | --- | --- | --- | --- |
| `unify_plain` | 318.8 s | 1,231,302,181 | 2.1 s | 5,104,255 |
| `unify_funcs` | | | 0.3 s | 951,118 |
| `unify_rec` | | | 0.2 s | 564,724 |
| `bind_var` | | | 0.1 s | 230,289 |

Seconds vary with the runner's load; the rlimit counts are Z3's resource units and do not.

#### As built, V3c, step 2 wired into the bind arm

`mg_call(s0, s, a, b)` is step 2 for a call: `mg_step` under every `fs` and `sg` that `mg_pre`
admits (`sg` respects `s0` and unifies the inputs, the store is finite, and the flag discipline,
premises 2 to 5 and `rows_nodup` hold of their readings). `bind_var` ensures it on every clean
plain run, through `lemma_mg_bind_arm`. `unify_plain` ensures it when its run is clean and plain
and `mg_arm` holds of the inputs: one side reads as a variable and the other as neither that
variable nor a record, so a clean run on them is `bind_var`'s. `refuse_scalar` now says it never
runs clean. As each later arm is proved, `mg_arm` widens, until it is `true` and goes.
`mg_step`, `mg_pre` and `mg_call` are opaque, so `unify_plain` does not unfold them.

`mg_arm` replaces a flag on the run. A flag cost far more than the claim it carried. A `Ghost<bool>`
field on `Run` cost `unify_plain` 184,632,304 with no wiring; wired, it cost 227,880,489, and
`unify_rows` ran out at 1,500,000,000. A flag returned beside `Run`, as `(Run, Ghost<bool>)` or
`(Run, bool)`, cost `unify_plain` 118,876,435 to 129,241,175. Measured on CI as above:

| function | split | gated by `mg_arm` |
| --- | --- | --- |
| `unify_plain` | 5,104,255 | 3,225,120 |
| `unify_funcs` | 951,118 | 1,056,704 |
| `unify_rec` | 564,724 | 731,757 |
| `bind_record` | 1,638,354 | 1,662,247 |
| `unify_rows` | 169,150,113 | 209,569,634 |

`unify_rows` does not change; Z3's count for it moves with the rest of the file.

#### As built, V3c, the row arms split out

The record and variant arms of `unify_plain` are one function, `unify_row_arm`, with
`unify_plain`'s ensures over `a` and `b` less the `mg_arm` conjunct, which those arms never meet
(neither input reads as a variable). `variant` picks the kind of row. Measured on CI as above:

| function | gated by `mg_arm` | row arms split out |
| --- | --- | --- |
| `unify_plain` | 3,225,120 | 2,007,914 |
| `unify_funcs` | 1,056,704 | 1,056,704 |
| `unify_rec` | 731,757 | 731,757 |
| `bind_record` | 1,662,247 | 1,662,247 |
| `bind_var` | | 235,033 |
| `unify_row_arm` | | below 276,923 (not in the 40 largest) |
| `unify_rows` | 209,569,634 | 209,569,634 |

#### As built, V3c, step 2 for function pairs with no rows

`mg_arm` now also admits a pair whose inputs, read through a finite store, have no record,
variant or recursive type in them (`rf_t` of both `full`s, `rf_in`). A clean run on such a pair
takes only the bind arm, the function arm and the arms that leave the store as it was. The
function arm's sub-pairs are such pairs too, provided no binding puts a row into what an old
variable reads as. So the claim `unify_plain` makes on an admitted pair is `mg_out`, which is
`mg_call` and, when the inputs have no rows, two more facts:

- `mg_call_rf`: step 2 under `mg_pre_rf`, which is `mg_pre` without `rows_agree` and
  `rows_nodup`. The parts of a call do not inherit `rows_agree`
  (`example_rows_agree_not_through_binding`), and on types with no rows no arm asks either.
  `mg_call_rf` implies `mg_call`.
- `rf_keeps`: every old variable the store left free reads in the new store with no rows.

Each arm proves it:

- `bind_var`, through `lemma_mg_bind_arm`. The bind proof asked only `prem_one` and the flag
  discipline, so it serves `mg_pre_rf` unchanged. `lemma_rf_keeps_bind` gives `rf_keeps`: the bound
  variable reads as the target's reading, and every other old variable reads as itself.
- The constant arms and a variable against itself, through `lemma_mg_refl`: `sg` is its own
  witness (`lemma_carries_refl`).
- `unify_funcs` ensures `mg_out` whenever its run is clean and `rf_in` holds. The loop carries
  `mg_mid` (opaque): under every `fs` and `sg` that `mg_pre_rf` admits for the whole pair, some
  `sg2` respects the current store, agrees with `sg` below the old limit, and carries from the
  start. `lemma_mg_func_sub` shows that the `k`-th sub-pair (`fn_sub`) is admitted in the store
  where its call starts. `lemma_mg_func_step` hands the whole pair's premises to the sub-pair
  (`lemma_prem_one_func`, the flag discipline through `full`, `lemma_prem_carry`). It reads the
  sub-call's `mg_step` with an empty re-choice, because a type with no rows has no presence atom
  (`lemma_rf_no_pres`). It joins the two calls with `lemma_carries_trans` and
  `lemma_agree_trans`. `lemma_mg_func_done` closes the loop.
- The record, variant and recursive arms and `bind_record` are never admitted:
  `lemma_rf_head` shows that a type resolving to one of those has a row in its reading.

`pres_t` reads a function's arguments by a recursion on the index (`pres_args`), as `ps_a` does.
With an `exists` triggered on `pres_t` inside its own body, Z3 never unfolded `pres_t` of a
function from outside, even at fuel 2. The meaning is unchanged.

Not covered: any pair with a row anywhere, so the re-choice of a sub-call is still never
non-empty here. The re-choices join only when each part's atoms are dead in the other parts
(see "The re-choice across the parts of a call"), and records need `rows_agree` on each
sub-pair. Measured on CI as above:

| function | row arms split out | function pairs |
| --- | --- | --- |
| `unify_plain` | 2,007,914 | 5,295,330 |
| `unify_funcs` | 1,056,704 | 1,114,125 |
| `unify_rec` | 731,757 | 528,633 |
| `bind_record` | 1,662,247 | 1,677,149 |
| `bind_var` | 235,033 | 235,033 |
| `lemma_mg_func_step` | | 331,622 |
| `unify_rows` | 209,569,634 | 267,493,109 |

`unify_rows` is not edited. Its count moves with the rest of the file; it is at 18% of its limit
of 1,500,000,000.

#### As built, V3c, step 2 for closed rows of present entries

The class `mg_arm` admits grows from "no rows" to `xf_t`: no recursive type, and every record and
variant closed (its row ends in the empty row) with only entries of certain presence (`Ext`, no
`Maybe`). A flag is not asked about. The names follow the class: `rf_t`, `rf_in`, `rf_keeps`,
`mg_pre_rf` and `mg_call_rf` are now `xf_t`, `xf_in`, `xf_keeps`, `mg_pre_xf` and `mg_call_xf`,
and `lemma_mg_func_done` is `lemma_mg_mid_done`.

The decision on `rows_agree`: the class needs nothing in its place, so `mg_arm` stays a predicate on
the store and the inputs. `rows_agree` constrains only the fields of entries a substitution reads
absent. Every entry of an input in the class is present, so `unifies` alone (through `rperm`)
pairs each entry's field with the other side's, and `mg_pre_xf`, which leaves out `rows_agree` and
`rows_nodup`, serves records as it serves functions. An absent entry can still sit inside what `sg`
gives a variable, but no arm compares it: the arms compare only the entries of the inputs
themselves. `rows_nodup` is not needed either: `lemma_unify_rows_swap` takes the first entry of the
label off both sides, which keeps the pairing whatever the duplicates.

The class is closed under a clean run: with no row variable no row is bound, and `surface` never
grows a row (it now ensures the store is unchanged on a row in the class). The bindings are of type
variables (`bind_var`, `bind_record`), whose targets are in the class, and of flag variables
(`unify_flag`), whose targets are leaves.

- `unify_rows` ensures `mg_out` of the two rows as records whenever its run is clean and the
  records are in the class. `lemma_xf_rows_head` rules out the row-variable and `Maybe` arms (a row
  in the class resolves to an extension or the empty row); the empty pair is `lemma_mg_refl`.
- The two extension arms are their own functions, `unify_ext_same` (one label) and
  `unify_ext_swap` (labels that differ, through `surface`), each with `unify_rows`' ensures. They
  carry `mg_mid` across the flags, the fields and the rests: `lemma_xf_rows_flag`,
  `lemma_xf_rows_field` and `lemma_xf_rows_rest`.
- The parts: `xf_part` (a pair of types below the limit, in the class, made the same and meeting
  the premises and the discipline under every `fs` and `sg` that `mg_pre_xf` admits for the whole
  pair) and `flag_part` (the same for flags). `lemma_xf_rows_parts` gives them for the fields, the
  flags and the records of the rows without the entries, through `lemma_rfind_xf` (what `rfind_k`
  finds in a row in the class, and the premises on it) and `lemma_unify_rows_swap`.
  `lemma_mg_part_sub` and `lemma_mg_part_step` are the function arm's sub-pair and step with the
  part's facts abstracted; `lemma_mg_func_sub` and `lemma_mg_func_step` are unchanged.
- `unify_flag` ensures `flag_out`: every `sg` that respects the store, makes the flags the same
  and reads them as flags is its own witness, and the class is kept (`lemma_mg_flag_bind`,
  `lemma_flag_out_refl`). `lemma_mg_flag_step` carries `mg_mid` across it, with
  `lemma_fd_flag_carry` for the flags' discipline in the later store. `lemma_carries_bind` now asks
  `fd_var` (the target reads by the variable's sort) and `flags_leaf` of the target in place of
  `!fs.contains(x)` and `fd_t`, so it serves a flag bind too.
- `bind_record` ensures `mg_out` through `lemma_mg_bind_arm`, as `bind_var` does.
- `unify_row_arm` ensures `mg_out` on a clean run in the class: `lemma_mg_out_res` reads `mg_out`
  through the store (a pair that resolves to the two records has their `mg_out`), and
  `lemma_mg_out_variant` takes a pair of records to the pair of variants of the same rows.

Not covered: rows with a row variable (row binds, lacks, kinds on rows, `surface` growing a row),
entries of uncertain presence, and recursive types (`lemma_xf_head`). Measured on CI as above:

| function | function pairs | closed rows |
| --- | --- | --- |
| `unify_plain` | 5,295,330 | 3,812,107 |
| `unify_funcs` | 1,114,125 | 1,120,789 |
| `unify_rec` | 528,633 | 528,478 |
| `bind_record` | 1,677,149 | 1,653,083 |
| `unify_flag` | | 885,656 |
| `surface` | | 5,396,339 |
| `unify_rows` | 267,493,109 | 4,645,787 |
| `unify_ext_swap` | | 4,246,943 |
| `unify_ext_same` | | 1,520,393 |
| `lemma_mg_func_step` | 331,622 | 330,210 |
| `lemma_rfind_xf` | | 302,096 |

Every other new function is below 196,905. Before the extension arms were split out, with the
claim wired in, `unify_rows` took 579,391,737 (records only) and 560,790,250 (records and
variants): most of its count was the two extension arms, not the rest of the function.

#### As built, V3c, step 2 for rows with a tail variable

The class `xf_t` now admits a record or variant whose row ends in a row variable as well as in
the empty row. Every entry is still of certain presence (`Ext`). `xf_keeps` gained a row half:
every old row variable that `s` leaves free reads in `s2` as a row in the class.

- The row-variable arm of `unify_rows` is its own function, `unify_row_var`, with `unify_rows`'
  ensures. On a clean bind of `x` to the row `h` that the other side resolves to,
  `lemma_mg_bind_row_arm` gives `mg_out`. The re-choice is empty and `sg` is its own witness:
  `lemma_carries_bind_row` is `lemma_carries_bind` for a row. It sits on `lemma_fd_bind_row` and
  `lemma_full_rw_bind`: `x` now reads as `h` read before, and so does `h`, since the occurs check
  keeps `x` out of that reading. Its premises are those of `h` (`prem_rw`, through
  `lemma_prem_one_record`). What `x` lacked, `h` lacks in the final store: `lack_tail`'s `rl_ex`,
  with `pass_lacks` giving the tail variable the lacks, and `lemma_rl_full` reads that as `rl_d`
  of `h`'s reading. Kinds need nothing more: `push_bound_row` changes no binding, and `respects`
  of the final store was already proved.
- `surface` hands on `grow_out(s0, s, row, l)` (opaque) for a row in the class. The old variables
  keep the class, and every `sg` that respects `s0` and has `l` in the row's image has a witness
  (`grow_wit`: respects `s`, agrees below the old limit, carries). When the row is grown,
  `lemma_grow_out_grown` builds the witness from what `sg`'s image of the variable has at `l` (the
  same `Sub` that `surface` already built for `respects`). The fresh flag variable joins the flag
  set (`lemma_fd_grown`, which now also gives the grown row's reading). The fresh rest variable
  lacks what the grown one lacked, so `rl_d` holds. `lemma_grow_out_past` steps over an entry of
  another label, and `lemma_grow_out_refl` covers a store that is unchanged.
- `unify_ext_swap` states its claim from the store `ss` after `surface`, not from `s0`.
  `lemma_mg_mid_grow` carries the pair from `s0` to `ss` (the first row's head has `l`, so the
  second row's image has it). The flag, field and rest lemmas run unchanged from `ss`.
  `lemma_mg_out_seq` joins `s0` to `ss` and `ss` to the end, through `lemma_xf_part_self` (a pair
  in the class is a part of itself) and `lemma_mg_part_step`.
- `unify_ext_same`, `unify_row_arm`, `unify_plain`, `bind_record` and the function arm needed no
  change. `lemma_xf_rows_head` now rules out only the `Maybe` arms.

The decision on `rows_agree`: it still needs no replacement. `mg_pre_xf` leaves it out, and the
proof closes without it for this class. An image under `sg` can now hold absent entries, inside
what `sg` gives a row variable. No arm compares them. A row bind takes `sg` as its own witness,
and a grown row takes the entry that `rfind_t` finds in `sg`'s image, which is present.

Not covered: entries of uncertain presence (the `Maybe` arms) and recursive types. Measured on CI
as above:

| function | closed rows | tail variables |
| --- | --- | --- |
| `unify_plain` | 3,812,107 | 3,811,843 |
| `unify_funcs` | 1,120,789 | 1,137,178 |
| `unify_rec` | 528,478 | 528,476 |
| `bind_record` | 1,653,083 | 1,581,366 |
| `unify_flag` | 885,656 | 857,441 |
| `surface` | 5,396,339 | 4,747,424 |
| `unify_rows` | 4,645,787 | 855,685 |
| `unify_row_var` | | 1,162,684 |
| `unify_ext_swap` | 4,246,943 | 3,037,660 |
| `unify_ext_same` | 1,520,393 | 1,470,939 |
| `lemma_mg_func_step` | 330,210 | 332,350 |
| `lemma_rfind_xf` | 302,096 | 299,949 |

Every new lemma is below 217,307 (not in the 40 largest).

#### As built, V3c, step 2 for an entry of uncertain presence against an extension or a closed end

Two of the `Maybe` arms now prove step 2 on their own, before the class `xf_t` admits `Maybe`:
`unify_absent` (an entry of uncertain presence against the empty row) and `unify_entries` when
exactly one of the two entries has uncertain presence. Each ensures `mg_res` (opaque: `mg_call`,
`mg_call_xf` and `xf_keeps`, which is `mg_out` without the `xf_in` guard) on a clean run whose
sub-pairs are in the class: the field and the record of the row behind each entry (`ent_xf`), or
the record behind the entry for `unify_absent`. `unify_rows` does not state it yet, so `mg_arm` is
unchanged.

The decision on `rows_agree`: these two arms need nothing in its place, and `mg_pre_xf` serves
them as it is. `rows_agree` constrains only the fields of entries that `sg` reads absent. In both
arms `unifies` alone fixes the entry's presence under `sg`. Against an extension of its label the
entry is present (`lemma_kr_maybe_ext`: the extension is the first of the label's entries on its
side, so the entry is the first on the other, and `erel` makes their presences equal, `Unit`).
Against the empty row it is absent with a closed rest (`lemma_kr_all_end`, then `req_abs`). So the
re-choice is empty and `sg` is its own witness for the presence bind. Two entries of uncertain
presence (`unify_entries` on `(Maybe, Maybe)` and `settle_absent`) are where `rows_agree` is
needed: when `sg` reads both absent, only `AgDead` makes their fields the same, and the unifier
unifies them.

- `pres_out` is `flag_out` for a presence bind, with the discipline read as a type (`fd_t`), since
  a presence variable is not a flag variable. `unify_pres` and `absent_pres` ensure it:
  `lemma_mg_pres_bind` is `lemma_mg_flag_bind` with `respects` proved as `unify_flag` proves it,
  and `lemma_pres_out_refl` covers the runs that bind nothing.
- `pres_part` is `flag_part` for the presences, and `lemma_mg_pres_step` carries `mg_mid` across a
  presence bind as `lemma_mg_flag_step` does across a flag.
- `lemma_absent_parts` and `lemma_entries_parts` give the parts. `lemma_entry_side` hands the
  premises and the discipline of a record to the parts of the entry it resolves to (`as_ext`,
  `pres_of`; an extension's presence is `Unit`).
- `lemma_mg_mid_res` closes an arm whose inputs are not in the class.

Not covered: the swap and mirror arms (`unify_swap_maybe`, `unify_mirror`), two entries of
uncertain presence, and wiring the two arms into `unify_rows` under a class that admits `Maybe`.
That class has to keep every arm it lets through proved, so it waits for the other three.
Measured on CI as above:

| function | tail variables | extension or closed end |
| --- | --- | --- |
| `unify_entries` | 2,249,253 | 3,974,634 |
| `unify_absent` | 516,774 | 717,795 |
| `unify_pres` | 422,281 | 628,142 |
| `lemma_absent_parts` | | 484,734 |
| `unify_plain` | 3,811,843 | 3,811,843 |
| `unify_rows` | 855,685 | 863,463 |

Every other new lemma is below 307,575 (not in the 40 largest).

#### As built, V3c, step 2 for two entries of uncertain presence

`unify_entries` on two entries of uncertain presence, and `settle_absent`, now prove step 2 on
their own, still before the class `xf_t` admits `Maybe`. They ensure `mg_res_ag` (opaque:
`mg_call` and `xf_keeps`), not `mg_res`. `mg_call_xf` is false of such a call. Under `mg_pre_xf`,
which leaves out `rows_agree`, `{l^p: y} ~ {l^q: Int}` with `p = q = Bool` and `y = Bool` is a
unifier; the unifier binds `y` to `Int`, and no re-choice changes `y`, since `y` is not a
presence atom.

The arm claims step 2 when its condition holds (`mm_ok` for the unified path, `settle_ok` for the
settled one):

- `mm_ok`: the field and rest of each entry are in the class `xf_t`, one field reads as an open
  variable (`open_t`, what `is_open_var` finds), and the flags read alike in the store.
- `settle_ok`: the fields' heads clash (`clash_t`), and the records behind the entries are in the
  class `xf_t`.

How the arm is threaded. The parts lemmas and `mg_mid` quantify over `mg_pre_xf` of one pair.
For these arms that pair is a stand-in, `vpair(us) ~ vpair(vs)`: the function from the parts to
`Unit`. `mg_pre_xf` of two `vpair`s is `part_ok` of each pair of arguments (`lemma_vpair`), so a
part of the stand-in is an argument of it (`lemma_vpair_part`), and a part of a smaller pair
passes to it (`lemma_part_weaken`). For `unify_entries` the arguments are the entry read as an
extension and the presence (`mm_v`); `lemma_entries_parts` on the extensions gives the flag,
field and rest. For `settle_absent` they are the presences, the first presence against `Bool`,
and the rests (`settle_v`). `lemma_mm_pre` and `lemma_settle_pre` show that `mg_pre` of the
inputs gives `mg_pre_xf` of the stand-in. The existing step lemmas then run unchanged, and
`lemma_mm_res` turns `mg_mid` of the stand-in into `mg_res_ag` of the inputs.

What `mg_pre` gives, for any `sg` it admits:

- `lemma_kr_maybes`: two related rows that start with entries of uncertain presence of one label
  have the same presence under `sg`, related rests, and, unless that presence is `Bool`, related
  fields and flags. An entry that `rcols` drops (absent, with nothing of its label after it and a
  closed end) is dropped on both sides or on neither.
- When both read absent, `lemma_ag_dead_head` reads `AgDead` of `rows_agree` at the head label:
  the fields are the same.

The decision on the rest's agreement. `rows_agree` is read once, at the call's own pair, before
anything is bound. No sub-pair asks for it, because every sub-pair is in the class `xf_t`, where
`mg_pre_xf` serves (the decision recorded for closed rows). Carrying `rows_agree` of the rests
across the field call was not taken. `carries` relates what an old variable reads as only up to
`kall`. `kall` ignores absent entries and `ag_n` reads them, so agreement does not pass along a
`kall` (`example_rows_agree_not_through_binding` is exactly that case). When the class admits
`Maybe` in a rest, the dead-only conjunct (`dead_t`, `lemma_dead_frame`) is the route left to
try.

Two findings:

- Flags. Nothing makes the flags of two absent entries the same: `erel` compares a flag only when
  the presence is not `Bool`, and `rows_agree` reads fields only. With `{l^p: y @f} ~ {l^q: y}`,
  `p = q = Bool` and `f = METHOD`, `sg` is a unifier, `unify_flag` binds `f` to `PLAIN`, and no
  re-choice changes `f`. So `mm_ok` asks that the flags read alike. Lifting that condition needs a
  change to the statement: a flag clause in `rows_agree`, or a re-choice that also covers the
  flags of dead entries. The calculus has no flags, so neither has a Rocq twin. The flag clause
  was taken ("As built, V3c, the mirror arm, and flags in `AgDead`").
- `fields_clash`. It is sound for the checker's kinds: a head clash, two variables whose joined
  kinds conflict (`Numeric`, `Ordered` or `Literal` with `Appendable`), and a variable whose
  kinds a type's shape never meets each rule out every substitution that meets the kinds. The
  model is coarser (`Appendable` and `Ordered` stay at sort `Any`, as P5 records). With `v`
  `Appendable`, `fields_clash(v, Int)` holds, while in the model `p = q = Unit` and `v = Int` is a
  unifier, so step 2 is false there. So `settle_ok` takes only the head clash (`clash_t`,
  `lemma_clash_sound`), which is `fields_clash` exactly when neither field reads as a variable.
  The checker's verdict is not affected.

`is_open_var` now ensures what it finds. `head`'s `Lost` case ensures that `t` does not settle
within `u32::MAX` bindings, and `Store::is_unkinded` that it reads the kinds table.

Not covered: the swap and mirror arms, flags that read differently, a clash through kinds, and
wiring both arms into `unify_rows` under a class that admits `Maybe`. Measured on CI as above:

| function | extension or closed end | two of uncertain presence |
| --- | --- | --- |
| `unify_entries` | 3,974,634 | 5,820,133 |
| `settle_absent` | | 1,864,845 |
| `unify_absent` | 717,795 | 657,137 |
| `unify_pres` | 628,142 | 625,825 |
| `lemma_absent_parts` | 484,734 | 483,881 |
| `lemma_settle_one` | | 377,429 |
| `unify_plain` | 3,811,843 | 3,780,817 |
| `unify_rows` | 863,463 | 885,696 |

Every other new lemma is below 278,424 (not in the 40 largest).

#### As built, V3c, the mirror arm, and flags in `AgDead`

Flags in `AgDead`. `rows_agree`'s dead-entry clause now constrains flags as it constrains fields:
`rents` lists each entry's flag beside its field, and `ag_l` asks, for a pair of entries with a
dead side, `kall` of the flags as well as of the fields. A dead entry's flag, like its field,
carries no meaning, and the unifier unifies both, so this is the premise shape the statement
already used for fields. It changes no checker verdict, since `rows_agree` is a premise of the
Verus statement and nothing that runs reads it, and no Rocq statement, since the calculus has no
flags. The four `example_rows_agree_*` lemmas verify unchanged in substance (their flags are all
`Unit`).

With the clause, `unify_entries` on two entries of uncertain presence no longer asks that the
flags read alike. `mm_ok` lost that conjunct, and `lemma_mm_pre` its requirement.
`lemma_ag_dead_head` now also gives `kall` of the two flags when one entry reads absent, and
`lemma_mm_unifies` reads the flags from it in that case and from `lemma_kr_maybes` otherwise.
The counterexample of the last section, `{l^p: y @f} ~ {l^q: y}` with `p = q = Bool` and
`f = METHOD`, is no longer in the class: `AgDead` asks `kall(METHOD, PLAIN)`.

The mirror arm. `unify_mirror` (an entry of uncertain presence against an extension of another
label) ensures `mg_res` on a clean run when the field and the rest of the entry are in the class
`xf_t` (`ent_xf`) and so is the other record. It needs nothing in place of `rows_agree`:
`unifies` alone fixes the entry's presence under `sg`, as for `unify_absent`.

- Found (`surface` finds the label in the other row). The entry is present under every `sg` the
  pair admits: `lemma_rfind_apply` puts the found entry at the head of the other row's image, and
  `lemma_kr_maybe_ext` reads the presence as `Unit`. So `sg` makes the entry, read as an
  extension, the same as the other record (`lemma_kr_all_pre`), and the parts of that pair are
  those of the extension arm (`lemma_xf_rows_parts`), handed to the inputs by
  `lemma_part_weaken`. `lemma_mirror_found_parts` states it. `surface` now ensures `rfind_k` of
  what it finds also when it may pass entries of uncertain presence but does not grow, on a row
  in the class (`!grow` and `xf_t`): such a row has no entry of uncertain presence, and an
  ungrown row variable ends the search.
- Not found, and the other row lacks the label (`row_lacks`). The entry is absent: the other
  row's reading lacks the label as `rl_d` reads it (`lemma_rl_full`), so its image lacks it
  (`lemma_rl_apply`, through `respects`' lacks clause), and so does the entry's side
  (`lemma_rl_kr`), which reads the presence as `Bool` with a rest that lacks the label. The rest
  then meets the other record (`lemma_kr_all_abs`). `lemma_mirror_absent_parts` states it.

Each path threads `mg_mid` over the inputs themselves, as `unify_absent` does, and closes with
`lemma_mg_mid_res`. The re-choice is empty.

The swap arm. `unify_swap_maybe` (an extension against an entry of uncertain presence of another
label) is not proved. After the flags and fields it unifies the extension's rest with the other
row less the found entry, and that row still holds the entry of uncertain presence. `unify_rows`
claims step 2 only for rows in the class `xf_t`, so the arm has no claim on its last sub-call
until the class admits `Maybe` and every arm `unify_rows` dispatches to is proved for it. The
same holds for `surface`'s growth past an entry of uncertain presence: `grow_out` is stated only
for `!maybe_ok`, and a `maybe_ok` growth of a kinded row variable (`set_kinds`,
`set_row_kinds`) is not covered by `lemma_grow_out_grown`.

Not covered: the swap arm, kinded growth, and wiring the `Maybe` arms into `unify_rows` under a
class that admits `Maybe`. Measured on CI as above:

| function | two of uncertain presence | mirror arm |
| --- | --- | --- |
| `unify_entries` | 5,820,133 | 6,251,558 |
| `surface` | 4,747,424 | 6,318,324 |
| `unify_mirror` | below 278,424 | 4,439,221 |
| `unify_plain` | 3,780,817 | 3,780,817 |
| `settle_absent` | 1,864,845 | 2,518,952 |
| `unify_rows` | 885,696 | 888,055 |
| `lemma_mm_unifies` | | 548,135 |
| `lemma_mirror_found_parts` | | 430,825 |

Every other new lemma is below 321,661 (not in the 40 largest). `unify_mirror` was below the
40 largest before.

#### As built, V3c, the re-choice widened to dead-only atoms

The counterexample (#1021). Step 2 with a re-choice of presence atoms is false for rows that hold
entries of uncertain presence. Take `T1 = {a: v, b: v}` and `T2 = {a: {l^r: y}, b: {l^q: Bool}}`,
and the witness `sg = {v ↦ {}, r ↦ Bool, q ↦ Bool, y ↦ Int}`. It meets every premise of `mg_pre`
and of `UnifierMostGeneral`: both `l` entries read absent with a closed rest, so `req_abs` drops
them and `sg` unifies the inputs, and `rows_agree` passes because each `l` entry of `T2` is paired
with the empty record `sg` gives `v` (`AgNilL`). The unifier binds `v := {l^r: y}`, then
`r := q` and `y := Bool`. `y` is no presence atom, so no re-choice `re_b(sg, ps)` changes it;
`agree` then needs `sg2(y) = Int`, and `respects` of the final store needs `Bool`. Coq's `PkgD`
fails the same way, at `teqD (sT Sg y) (apT S2 (sT s y))`.
`example_presence_rechoice_misses_dead_field` pins it: under any `sg1` that differs from `sg`
only at presence atoms of the inputs, `sg` unifies the two and no `sg2` that respects a store
binding `y` to `Bool` agrees with `sg1` at `y`.

The decision (owner, 2026-12-14): ignore dead-only variables. The re-choice may change any atom
that is dead-only in both inputs under `Sg`, to any image. This is the 2026-12-11 decision that
absent fields' types are ignored, applied to the re-choice. No checker verdict changes; only the
statement does.

The new re-choice, in both developments:

| | Coq (`Completeness/UnifierSpec.v`) | Verus (`plain.rs`) |
| --- | --- | --- |
| the atom stands in the type, as a type or a row variable | `occT`, `occR` | `occ_t`, `occ_args`, `occ_rw` (a flag included) |
| every occurrence is inside a field read absent | `deadT`, `deadR`, now also at `row_Var` | `dead_t`, `dead_rw`, now also at `Rw::Var` |
| dead-only | `deadOnly Sg p T := deadT Sg p False T` | `dead_only(sg, p, t) := dead_t(sg, p, false, t)` |
| the re-choice | `ReChoice Sg Sg' T1 T2`: at every atom `p`, `Sg'` gives `sT` and `sR` the images `Sg` gives, or `p` stands in `T1` or `T2` and is dead-only in both | `re_at(sg, sg1, a, b)` (with `same_at`), and the sorts of `sg` |
| conclusion 1 | `exists ... Sg', ... ReChoice Sg Sg' T1 T2 /\ teqD (apT Sg' Ti) (apT Sg Ti) /\ PkgF ... Sg' ...` | `re_choice(s, sg, sg1, a, b)`: `re_at` of the two `full`s and `kall` of their images; `mg_step` has `exists sg1, sg2, fs2` with `agree(sg1, sg2, ..)` and `carries(.., sg1, sg2, ..)` |

Three points of the definition go past the decision's wording. Each is needed for the statement
to hold or for re-choices to compose:

- Row variables count. The same counterexample with `y` replaced by a row variable,
  `{a: {l^r: {| rho}}, b: {l^q: {}}}` with `sg(rho) = {x: Int}`, makes the unifier bind
  `rho := Empty`. So `deadT` and `dead_rw` walk row variables, and the re-choice may change `sR`.
- The walk starts at `d = False`. The old `deadOnly` started at "`Sg` reads `p` as `Bool`", which
  is harmless when the only new image is `Bool`. With any image it would let a re-choice revive an
  absent entry by changing its live presence, and the frame lemmas below would fail.
- A re-chosen atom must stand in an input (`occT`), as `presT` asked before. An atom that stands
  in neither is dead-only for nothing, and allowing it would let a sub-call's re-choice change
  atoms its caller relies on; `lemma_re_choice_xf` uses it to read the re-choice of a call in the
  class `xf_t` as `sg` itself.

`reB`, `presT` (Coq) and `re_b` with its lemmas (Verus) are gone. `pres_t` stays for the
counterexample.

Every existing arm closes with the empty re-choice, `sg` itself (`lemma_re_choice_empty`). The
function arm and the variant arm read a sub-call's re-choice as `sg` itself through
`lemma_re_choice_xf`: in the class `xf_t` a type has no entry of uncertain presence, so with leaf
flags an atom dead from the top does not stand in it (`lemma_xf_dead_no_occ`).

The dead-only lemmas, restated for any images:

- `lemma_dead_frame(sg, sg1, t)`: if `sg1` differs from `sg` only at atoms dead-only in `t`, then
  `re_keeps(sg, sg1, t)` (`kall` of the images), under `ps_a` and `flags_leaf`. `lemma_kt_dead` and
  `lemma_rperm_dead` compare `sg1` with `sg` directly (`off_dead`); a row variable is a leaf of the
  walk, so a re-chosen one stands only inside a field read absent.
- `lemma_re_keeps_parts_dead(sg, sg1, sg2, t1, t2)`: two re-choices on the inputs join atom by atom
  (`re_join`: `sg1`'s images where it re-chooses, `sg2`'s elsewhere), and the join is a re-choice
  that keeps both inputs. An atom may be re-chosen by both.
- `lemma_re_keeps_seq(sg, sg1, sg2, a, b)`: a re-choice against a re-choice is a re-choice against
  `sg`. `lemma_dead_re` is why: a re-choice changes no presence at a live place, so it reads the
  same atoms dead.

`example_rechoice_dead_field_var` shows the counterexample meets the new conclusion 1: `sg` with
`y` read `Bool` is a re-choice and keeps both inputs (through `lemma_dead_frame`). Coq's
`rechoice_dead_field_var` checks the `ReChoice` half.

No function this section edits is among the 40 largest. Measured on CI as above, against `main`
at `8b3960c0`, the largest moves are in functions it does not edit:

| function | `main` | re-choice widened |
| --- | --- | --- |
| `surface` | 6,318,324 | 12,396,601 |
| `unify_entries` | 11,097,918 | 5,686,321 |
| `unify_mirror` | 5,228,593 | 6,011,889 |
| `lemma_fin_rw` | 2,342,431 | 3,294,122 |
| `bind_record` | 2,211,643 | 1,802,066 |

#### As built, V3c, entries that meet through a variable agree

The counterexample (#1021, `example_rechoice_misses_live_copy`). Take `T1 = {a: v, b: v, c: y}`
and `T2 = {a: {l^r: y}, b: {l^q: Int}, c: w}`, and the witness `sg = {v ↦ {}, r, q ↦ Bool,
y, w ↦ Bool}`. It meets every premise, `rows_agree` included: the two `l` entries sit in
different fields of `T2` and meet only once `v` is bound, so `AgDead` never pairs them. The
unifier binds `v := {l^r: y}`, `r := q`, `y := Int` and `w := Int`. `y` stands live in the `c`
entry, so the dead-only re-choice cannot reach it, and step 2 fails. Coq's W fails the same way:
`differential/rowfuzz` reports the pinned `lc1` (the same shape with `c: Bool` on the right)
`INCOMPLETE` under `-agree`.

The decision (owner, 2026-12-14): the unifier is right, since an optional field keeps one type
whether or not it is present. The agreement premise is strengthened so that entries that meet
through a shared variable agree too, stated over the inputs, the lacks and `sg`, not over the
run.

The premise, in both developments:

| | Coq (`Completeness/UnifierSpec.v`) | Verus (`plain.rs`) |
| --- | --- | --- |
| the pairs the inputs meet | `Meets D T1 T2 A B`, an inductive | `meets(s, n, t1, t2, a, b)`, by depth, through `meets_eq` and `meets_from` |
| one decomposition step | `MeArrowL`, `MeArrowR`, `MeEntry`, `MeTail` | `meet_part`, `row_part` (fields and flags; variants too) |
| meeting through a variable | `MeJunction` with `junction` | the `junction` disjunct of `meets_from` |
| a row variable against the rest | `rtail`, `rless`, `rdrop`, `rkeep`, `covered` | `row_tail`, `rw_less`, `rw_drop`, `rw_keep`, `covered` |
| the premise | `MeetsAgree D Sg T1 T2`: some `Sg'` with `ReChoice Sg Sg' T1 T2` makes `AgT` hold of every pair that meets | `meets_agree(s, sg, t1, t2)`: some `sg1` with `re_at` makes `rows_agree` hold of every pair (`meets_ag`); `mg_pre` asks it of the two `full`s |

`UnifierMostGeneral` takes `MeetsAgree D Sg T1 T2` beside `RowsAgree Sg T1 T2`, and `mg_pre`
takes `meets_agree` beside `prem_pair`'s `rows_agree`. `RowsAgree` stays: every existing arm
reads it, and it is about `sg` itself, where `MeetsAgree` is about a re-choice of it.

Four points of the definition go past the decision's wording. Each came from a witness of an
input W accepts that a plainer form excluded (`differential/rowfuzz -meetscount`):

- Only a variable, or a record or variant whose row is a variable, is a junction. Two copies of
  one ground type are not, since the unifier keeps no state for them: `{a: {}, b: {}}` against
  `{a: {l^r: y}, b: {l^q: Int}}` unifies with `y` left free.
- A row variable meets the other row less the first row's entries only when `covered` holds:
  each label of the first row has as many entries in the second, or the second's end is closed
  or lacks the label. Otherwise both row variables meet rows that end in one fresh variable, and
  no pair of the inputs names it. `{l^p: Bool, m: Int | s} ~ {m: Int | r}` sends `s` to a row
  that shares only its tail with `r`, not to `r`.
- The rest a row variable meets drops the labels it lacks (`rkeep`, `rw_keep`): the unifier
  settles such an entry absent and hands it to no one.
- The agreement is asked of a re-choice of `sg`, not of `sg`. A witness that differs from an
  agreeing one only at atoms dead-only in both inputs is the same witness for the theorem, and
  `{k^q: x, l: {k^p: Int, l^p: x} | s} ~ {l: {| r} | r}` with `s` lacking `k` and `x = Bool`
  is such a case: `x` stands only in dead fields, and W binds it to `Int`. So the earlier
  counterexample (`example_presence_rechoice_misses_dead_field`, `y = Int` in a dead field) stays
  in the class, and conclusion 1's re-choice (`example_rechoice_dead_field_var`) still carries it.

Pinned. `example_meets_agree_excludes_live_copy` (Coq `meetsagree_excludes_live_copy`): the two
`l` entries both meet `v`, so they meet each other; `r`, `q` and `y` each stand where `sg` reads
them live, so every re-choice keeps them, and `{l^Bool: Bool}` against `{l^Bool: Int}` fails
`AgDead`. `lemma_meets_sym`, `lemma_meets_part`, `lemma_meets_junction` and `lemma_meets_step`
build a derivation one step at a time. A trigger on `meets` inside its own recursion does not
fire, so the quantifiers sit in the non-recursive `meets_from`, reached through `meets_eq`, as
`ag_l_eq` does for `ag_rows`.

Non-vacuity (`differential/rowfuzz -agree -meetscount`, against W extracted from `main` at
`e0adaf17`). For each random input in the fragment, up to 30 witnesses of the class without
`MeetsAgree` (full `ld`, `RowsAgree` with `FsW`, the cut filter), and how many meet it:

| draws | inputs W accepts that have a class witness | witnesses | meet `MeetsAgree` | inputs that lose every witness |
| --- | --- | --- | --- | --- |
| seeds 1 to 7, 20,000 each | 32,309 | 205,561 | 205,560 | 1 |
| seeds 11 to 17 with `-sharedpres` | 31,546 | 193,088 | 193,088 | 0 |

No input that W refuses had a class witness under either class. The one input that loses its
witness is `{m: {| r} | r} ~ {k^p: Bool, m^q: {m^p: Int, k^p: Int, l: Int}, l^q: Int}` with
`q = Unit`, `p = Bool`, `r = {l: Int}`: the two `k` entries meet through `r`, both read absent,
with fields `Bool` and `Int`. W settles two dead entries whose fields' heads clash instead of
failing; `RowsAgree` leaves out `hco`'s scalar-clash disjunct, so it would exclude the same pair
if the inputs paired it syntactically. `MeetsAgree` inherits that choice. The classification
itself (`-agree -meets`, the same 14 seeds) gives the same counts as `-agree` on seeds 1 to 7
and no `UNSOUND`, `INCOMPLETE` or `NONPRINCIPAL` on any seed.

What the fuzzer does not show. Its generator draws two type variables and up to six row
variables, so shared-variable shapes like `lc1` are rare; none turned up at random in the 280,000
draws behind the earlier `-agree` runs. The witnesses come from the oracle's ground universe, not
from typing derivations of corpus programs: the checker corpus yields no witness, and a witness
read off W's own answer says little, since W unifies the pairs that meet (up to the head-clash
settling above). A proof of `StatementA` owes `MeetsAgree` at each `unify_tD` call, as it owes
`RowsAgree`. The nearest program-level premise is `JoinAgree` (`Completeness/Loops/Free.v`); whether it
gives `MeetsAgree` is not checked.

Nothing else changed: every arm re-verifies with the conjunct added (`mg_pre` is consumed, never
established), and `statementA_loopfree` and `statementA_joinfree` close unchanged. No new function
is among the 40 largest (all below 296,244). Measured on CI as above, against the last section:

| function | re-choice widened | meets agree |
| --- | --- | --- |
| `surface` | 12,396,601 | 5,754,492 |
| `unify_entries` | 5,686,321 | 5,322,962 |
| `unify_mirror` | 6,011,889 | 3,285,857 |
| `unify_plain` | 3,780,817 | 3,780,817 |
| `lemma_fin_rw` | 3,294,122 | 2,977,173 |
| `bind_record` | 1,802,066 | 2,008,068 |

#### As built, V3c, a re-choice re-reads bound copies

The counterexample (#1021). Step 2 (`mg_step` under `mg_pre`) was false for inputs with an entry
of uncertain presence once the store binds an old variable to a type that mentions a re-chosen
atom. Take the inputs of the first counterexample, `T1 = {a: v, b: v}` and
`T2 = {a: {l^r: y}, b: {l^q: Bool}}`, a store `s0` that binds an old variable `x` to `y`, and
`sg = {v ↦ {}, r, q ↦ Bool, y, x ↦ Int}`. `sg` respects `s0` and unifies the inputs,
`rows_agree` passes, and `meets_agree` passes at the re-choice that reads `y` as `Bool`
(`example_meets_agree_dead_field_var`, which enumerates every pair the inputs meet through
`lemma_meets_in`). The unifier binds `y := Bool`. `x` stands in neither input's reading, so the
old re-choice (`re_at`) kept `sg`'s image of it, `Int`; `agree`, which covers every old variable
below the limit, bound ones included, then fixed `sg2(x) = Int`, while `respects` of the final
store reads `x` as `y` and `y` as `Bool`.

The decision (owner, 2026-12-14): the re-choice re-reads bound variables. It is Verus-side only:
Coq's `UnifierMostGeneral` has no prior store, so its re-choice never meets a bound variable, and
no checker verdict changes.

| | before | now |
| --- | --- | --- |
| an atom the re-choice may change | `re_at`'s disjunct: stands in a reading, dead-only in both | `re_free(sg, p, a, b)`, the same disjunct named |
| a bound copy | kept at `sg`'s image | `re_bound(s, sg, sg1, a, b, p)`: `p` is bound in `s` (as a type or a row variable), the reading of its binding (`full(s, Var(p))`) has an atom `re_free` on the inputs, `sg1` reads `p` as that reading under `sg1`, and keeps `sg`'s image of `p` in the other sort |
| the re-choice of a call | `re_at` of the two `full`s | `re_at_s(s, sg, sg1, a, b)`: the sorts of `sg`, and at every atom `same_at`, `re_free` or `re_bound` |

`re_choice` is `re_at_s` of the two `full`s with `kall` of their images, as before. `re_at` stays,
unchanged, for `meets_agree` (whose readings have no bound variable) and for the composition
lemmas `lemma_re_keeps_parts_dead` and `lemma_re_keeps_seq`.

Two points of the definition go past the decision's wording:

- A bound copy may move only when its binding's reading has a re-choosable atom. Without that,
  a re-choice on inputs in the class `xf_t` could still move a bound copy to a type only `kall`
  to `sg`'s image, and `lemma_re_choice_xf`, which reads such a re-choice as `sg` itself for the
  function, variant and record arms, would fail.
- The moved image is the reading under `sg1`, compared with `==`, not up to `kall`: `agree` is
  `==`, so this is the image any `sg2` must give the copy. An unmoved bound copy whose binding's
  reading has no `re_free` atom reads, under `sg1`, as its binding up to `kall` already, since `sg` respects the
  store.

Pinned. `example_rechoice_reaches_bound_copy` takes the store's readings as premises and shows
that `sx`, `sg` with `y` and `x` read as `Bool`, is a re-choice of `sg` on the inputs (`re_bound`
at `x`, through `y`) and meets the binding clauses of `respects` of the final store at `x` and
`y`, the two clauses no re-choice met before.

Every arm re-verifies with the new `re_choice`: each closes with `sg` itself
(`lemma_re_choice_empty`) or reads a sub-call's re-choice as `sg` through `lemma_re_choice_xf`,
which now also rules out `re_bound` in the class `xf_t`, since there no atom is `re_free`.

#### As built, V3d: what V3 proves, and the gap it leaves (#1021)

V3 stops here (owner, 2026-12-14). It ships what is proved and names the rest.

**The theorem.** `unify_plain` ensures
`r.plain && r.clean && mg_arm(old(s), a, b) ==> mg_out(old(s), final(s), a, b)`, and
`lemma_most_general` reads `mg_out` as `most_general(s0, s, a, b)`, which has nothing opaque in it:

> for every flag set `fs` and every substitution `sg` such that `sg` respects `s0` and unifies `a`
> and `b`, `s0` is finite, and the flag discipline (`flag_disc`), premises 2 to 5 (`prem_pair`:
> `ps_a`, `ld_t`, `af_t`, `rows_agree`), `meets_agree` and `rows_nodup` hold of the inputs'
> readings `full(s0, a)` and `full(s0, b)`, there are a re-choice `sg1` of `sg` on the inputs
> (`re_choice`), an `sg2` that respects `s` and agrees with `sg1` below `s0.limit()`, and a flag
> set `fs2`, such that `carries(s0, s, fs, fs2, sg1, sg2, s0.limit())`.

`mg_arm(s0, a, b)` is the class the theorem covers. It holds when

- one input reads as a variable `x` and the other as a type that is neither `x` nor a record (the
  bind arm; the type may hold anything, entries of uncertain presence included), or
- both readings are in `xf_t`: no recursive type, and every record and variant, at any depth,
  has only entries of certain presence (`Ext`) and ends in the empty row or a row variable.

Every run on such a pair takes only arms that are proved: the bind arm (`bind_var`,
`bind_record`), the function arm, the constant arms, and the record and variant arms through
`unify_rows`' extension, row-variable and empty arms, with `surface` growing an unkinded row
variable. Each arm closes with the empty re-choice, `sg1 = sg`.

**Proved on their own, not reached through `unify_rows`.** Four arms that meet an entry of
uncertain presence prove step 2 when their sub-pairs are in `xf_t`. `unify_rows` does not
dispatch to them under a claim, because the rest of a row that holds such an entry is not in
`xf_t`, so no row pair with an entry of uncertain presence is covered by the theorem above:

| arm | claim on a clean plain run | condition |
| --- | --- | --- |
| `unify_absent` (an entry against the empty row) | `mg_res` | `xf_t` of the record behind the entry |
| `unify_entries`, one entry of uncertain presence | `mg_res` | `ent_xf` of both entries |
| `unify_entries`, two entries of uncertain presence | `mg_res_ag` | `mm_ok` (fields and rests in `xf_t`, one field an open variable) or `settle_ok` |
| `settle_absent` | `mg_res_ag` | `settle_ok` (the fields' heads clash, the rests in `xf_t`) |
| `unify_mirror` (an entry against an extension of another label) | `mg_res` | `ent_xf` of the entry and `xf_t` of the other record |

`unify_swap_maybe` (an extension against an entry of uncertain presence of another label) has no
claim.

**The gap.** Not covered, by the theorem or by anything else:

- the most-general claim for any pair whose readings hold an entry of uncertain presence, other
  than a variable against a non-record: rows holding `Maybe` entries reached through `unify_rows`
  (the class this note calls `xm_t`);
- the refutation claim for the same runs: they are still `unclaimed`, so
  `!r.unclaimed && r.refuted ==> ...` says nothing of them;
- pairs with a recursive type, which were never in the class (`rec_free`).

In Rocq the hypothesis is split to match (`Completeness/UnifierSpec.v`): `UnifierMostGeneralCertain` is
`UnifierMostGeneral` restricted to `verusClass T1 T2 = true` (a variable against a non-record, or
both inputs free of `row_Maybe`, tag groups and recursive types), which is what this theorem
restates through the D5 table; `UnifierMostGeneralUncertain` is the rest, which nothing proves.
`unifier_most_general_of_parts` puts them together, and `statementA_loopfree` and
`statementA_joinfree` take the two as separate premises. A tag group is excluded whole on the
Rocq side because no row of the D5 table maps `typ_Grp` to a variant or a recursive type.

**How much of the corpus reaches it.** `core_corpus -- --maybe-calls` classes every top-level
`Unifier::unify` call by `mg_arm`, reading through the store as `full` does (a decided entry of
uncertain presence still counts). Measured 2026-12-14 on `main` at `b7318aa2` plus this change,
debug build:

| | count |
| --- | --- |
| sources collected | 82,044 |
| sources with a call outside `mg_arm` because of an entry of uncertain presence | 5,079 (6.2%) |
| programs written to the differential corpus (in the calculus's fragment, deduplicated) | 51,862 |
| of those, with such a call | 4,801 (9.3%), of which the checker accepts 1,199 |
| of those, with a call outside `mg_arm` because of a recursive type and none of the first kind | 6,533 (12.6%) |
| top-level calls: in `mg_arm` / outside, uncertain presence / outside, recursive type | 761,381 / 15,500 / 56,405 |

`plain_coverage` reports the same split on its smaller corpus (86 files): 5 of them make such a
call (`examples/spread_update.goat` and four `equivalence/reject_*` programs). The count is of
the checker's calls, not Coq W's. W grows a row with an entry of uncertain presence
(`rewrite_row` builds `row_Maybe` with a fresh presence) where `surface` grows an extension, so W's
own calls meet `row_Maybe` more often, and on W the Rocq class covers fewer calls than the Rust
count suggests. That was not measured.

The recursive-type count is a second gap on statement A's own fragment. `plain e` excludes
`fold`, `unfold` and methods, not tags or lists, and the checker types a list as a recursive type
(`vocab::list`: `μb. [Empty, Link: {0: item, 1: b}]`), where Rocq has a tag group. The D5 row
"the fragment of statement A's inputs" reads that fragment as non-recursive, which it is not for
list programs: 6,533 of the written programs make a call that only a recursive type keeps out of
`mg_arm`.

**What finishing it would take** (the `xm_t` brief, not started):

1. A class `xm_t` that admits `Maybe` entries, with `xm_keeps` (the old variables keep it).
2. `mg_out` split for it, as `mg_res` and `mg_res_ag` already split it for the arms.
3. The central lemma: the meets premise (`meets_agree`, `rows_agree` at the call's own pair)
   threaded from a row pair to its sub-pairs. It does not pass along a binding
   (`example_rows_agree_not_through_binding`); the dead-only re-choice and `lemma_dead_frame` are
   the route left.
4. All eight `unify_rows` arms proved under `xm_t`, `unify_swap_maybe` included.
5. `grow_out` for a `surface` that grows past an entry of uncertain presence.
6. `mg_arm` widened to `xm_t`.
7. Kinded growth: `surface` on a kinded row variable (`maybe_ok`, V4c), whose `respects` claim
   is guarded by `!maybe_ok`.
8. `Run::unclaimed` no longer set by a `Maybe` run except through `settle_absent`, which also
   gives the refutation claim for those runs.

#### As built, V4a (closed rows that lack a label)

`unify_rows` no longer hands a pair to the old code when the failure is a label that a closed row
does not have. Three arms now raise the failure and return a plain run:

- `(Extend, Empty)` raises `Unexpected` for the extension's label, as the old `unify_row` does
  after `surface` finds nothing in the empty row.
- `(Empty, Extend)` raises `Missing` for the entry's label.
- `(Extend, Extend)` with different labels, where `surface` of the first label in the other row
  gave `None`, asks `row_lacks` (the walk that `settle_absent` uses) whether the other row has no
  such entry and ends in `Empty` or in a row variable that lacks the label. When it does, the old
  `surface` returns `None` as well, so the old code would raise `Unexpected`; the arm raises it.
  Any other `None` (a kinded tail, a walk that ran out, the end of the ids) still escapes.

The failures come through two new `Outside` methods, `unexpected_label` and `missing_label`, that
leave the store as it was (trusted table). They carry the rows the old code held at that point,
which are the heads `row_head` returned, and `variant` picks the `RowKind`. The run is
`clean: false, plain: true, refuted: false, unclaimed: true`: the store is untouched, so `good` is
`lemma_good_refl`, and the claims about substitutions and refutation are left out. A refutation
(`req` of an extension against a row that lacks the label) is the one thing V5 would add.

Why the other failure paths stay escapes. A failure that the old code raises *after* it has
written the store cannot be a plain run, because `good` says every bound variable satisfies the
sort it had. A kinded variable `x` of sort `Numeric` or `Eq` against `Bool` or a function is bound
to it by the old code (`Unifier::unify_node` binds, then raises the violation), which leaves
`binds_sorted` false. Only `refuse_scalar` (the scalar kinds) leaves the variable unbound, and so
stays plain. The way to put those into statement A's lemma is not to move them but to show they
cannot occur there: `UnifierMostGeneral` assumes a substitution that respects the sorts and
unifies the pair, and at each such escape no such substitution exists (the same fact `refuted`
states, for a plain run). The lemma then reads `respects(sg, s0) && unifies(sg, a, b) && fragment
==> r.plain`, and each remaining escape owes a refutation at its site. That statement is the next
step (see "Open for V4").

`plain_coverage` on the equivalence corpus, before and after (3,133 record pairs):

| escape | before | after |
| --- | --- | --- |
| `LabelsDiffer` | 4 | 0 |
| `ClosedAgainstEntry` | 1 | 0 |
| kept plain | 3,126 | 3,131 |

The test now asserts both counts are 0. The other escapes there, with the cause of each, are in
"Open for V4" below.

#### As built, V4b (the mirrored order)

An entry of uncertain presence against an extension with another label (`Maybe{x} | r` against
`Ext{y} | s`) is plain for two of the three outcomes of the old `Unifier::unify_row`, which looks
the entry's label up in the other row (`unify_mirror`, called from `unify_rows`):

- `surface` finds the label as an extension, past entries with other labels. The entry becomes
  present (`unify_pres` against `Unit`, so `kept` reads it as the extension), and the flags, the
  fields and the rows without the entry are unified. `must_be_absent` cannot hold, because the
  found presence is `PRESENT`, so no `settle_absent`. The equality claim is `lemma_swap_head_l`
  again, with the entry as the head of `ra` and `rfind_m` on `rb`.
- `surface` finds nothing and `row_lacks` says the other row has no entry of the label and ends
  in `Empty` or a row variable that lacks it, which is when the old `surface` gives `None`. The
  presence is bound absent (`absent_pres`) and the row behind the entry meets the other row.
  `eqv_rw` drops the entry (`gone`) in every extension of the final store, so the claim is the
  recursive call's.

The third outcome stays an escape: the other row ends in an open row variable, so the old `surface`
grows it with an entry of uncertain presence on fresh ids (`optional`), and a presence that is
fresh and open afterwards. `surface` takes a `grow` flag for this: with it unset a row variable
is never grown and the store is untouched, which is how `unify_mirror` finds out, before it
writes anything, that it would have to. Taking this outcome plain needs `rfind_m` to find an
entry of uncertain presence whose presence reads as present (it passes entries of the label
today) and a lemma that takes an equal pair of rows apart at a label found as such an entry,
since `eqv_rw`'s arm for an entry against an extension finds the extension's label in the entry's
row, and nothing yet produces that from `eqv_rw` of the rests. The run is `unclaimed`, as every
run that holds an entry of uncertain presence.

#### As built, V4c (`surface` on a kinded row variable)

The Var arm of plain `surface` used to give up on a row variable with row kinds. It now grows one
as `Unifier::surface_resolved` does, when `maybe_ok` is set:

- it returns `None` when `maybe_ok` is unset, or when the kinds are appendable and the label is no
  list tag (`list_tag`, an `external_body` call of `is_list_tag`, in the trusted table);
- otherwise it grows the row as for an unkinded variable, then gives the fresh field the kinds
  `for_fields` (the kinds without `Appendable`) and the fresh rest the kinds of the variable. The
  grown variable keeps its kinds, as in the old code (`take_row_kinds` is not called).

`Kinds::for_fields` and `appendable` moved into the `verus!` block: `for_fields(k).sort() ==
k.sort()` (the sort ignores `Appendable`) and it keeps `conflict_free`, which `set_kinds` and
`set_row_kinds` require.

`good` is proved directly (`lemma_good_kinded_grow`), not through `lemma_good_of_plain`, which
needs the variable's row sort to be `Any`. The bound variable is bound to the entry whose field is
a variable of sort `k.sort()` and whose rest is a row variable of row sort `k.sort()`, so the entry
satisfies `rssat` of `k.sort()` at depth 2; the two fresh variables are above the old limit, where
the sorts were `Any`, so every sort only got finer. `set_kinds` and `set_row_kinds` keep the
tables, `lacks` and the limit, so `lacks_kept`, `fin`, `binds_wf`, `rl_ex`, `rows_wf` and `rfind_m`
carry over from the unkinded proof.

Substitutions: `lemma_grow_respects` assumes the kinds tables are unchanged, so the `respects`
postcondition is proved for an unkinded variable only. A kinded variable is grown only when
`maybe_ok` is set, and the `respects` claim is guarded by `!maybe_ok`. The full claim, for the
`af` obligation (`rsat_b` on a `Maybe` is `p == Bool || sat_b(t)`), is V3c's debt (#1021): the
extension of a substitution to the fresh field and rest must satisfy the kinds they now carry.

`plain_coverage` reports `Presence` 0 (it was 2); the test asserts it. Pairs: `Ext{y} | Empty`
against `Maybe{x} | r`, `r` with row kinds, through `unify_swap_maybe`, `unify_absent`,
`unify_rows(Empty, Var r')`.

#### As built, V4d (refutations on the error paths)

`Run::refuted` used to be a claim of plain runs only. It now reads: no substitution that respects
the store unifies the pair, for any run that is not `unclaimed`, plain or not. A non-plain run is
one whose escape the proof has shown to be a refusal the calculus agrees with. The runs before an
escape stay plain, so a compound call carries the claim up with the `agree` machinery it already
has for a plain refutation, and a run that is not plain carries it only from an earlier step that
was: `refuted: run.refuted || (run.plain && c.refuted)` in the argument loop of a function type,
and `e.refuted || c.refuted || (c.plain && d.refuted)` in the two extension arms of `unify_rows`.
After an escape the store is only well formed, so nothing after it can be carried. `unify_rows`
and `unify_plain` state the claim with `!r.unclaimed && r.refuted`; the functions that handle an
entry of uncertain presence return `unclaimed` when plain, and say `(r.plain || r.refuted) ==>
r.unclaimed`, so they claim nothing new.

Refuted at the escape (all four sort through `sorted_by`: a respecting substitution gives the
variable an image `t` with `kall(sg x, t)` and `sat_b(sort, t)`, and the pair makes `sg x` the same
as the other side, which `lemma_sort_clash` shows cannot be):

| escape site | refuted when | proof |
| --- | --- | --- |
| `unify_plain`, `push_kinds` returns `false` (`TyVarKinds`, the violation path) | the kinds of the variable rule out the head of the other side: `Kinds::refutes_leaf` (`Quot` against a type but `Float`, `Numeric`, `Literal` against `Str`, `Bool`, `Unit`) or `Kinds::refutes_func` (any sort but `Any` against a function). `kinds_block` decides it, `sort_blocks` states it | `lemma_sort_unify_false` |
| `bind_record`, `!fits_record` | the sort is `Literal` (`Kinds::refutes_record`), which no record satisfies | `lemma_sort_unify_false` |
| `bind_record`, `check_row` returns `false`: `constrain_row`'s held path | a field on the record's spine is a constructor the sort rules out (`row_blocks`) | `lemma_row_cons_sat` per entry, then `lemma_sort_clash`; `lemma_row_blocks_false` |
| `unify_rows`, `lack_tail` returns `Clash` (new case of `Lack`, split from `Hit`) | an extension on the spine of the other row has a label the row variable lacks. `lack_tail` ensures that no respecting `sg` makes the other row lack that label, and `sg x` lacks it | `lemma_rl_kr` |

The old code binds the kinded variable before it raises the violation, so these stay escapes and
do not become plain; the refutation shows that no respecting `sg` reaches them.

Not a refutation, a fragment exclusion. `frag_store` and `in_fragment` (spec functions in
`plain.rs`) define statement A's fragment once: no recursive type in either input or in a bound
type (`no_rec`), no receiver (`self_defs` empty), no variable with `Appendable`
(`Kinds::fragment`), and no row variable with row kinds a record cannot take (`Kinds::fits`).
The variable half was narrower until V4e. A measurement of the real checker over `core_corpus`
(59,797 sources) found it builds `Numeric`+`Ordered` (`--3`, 26,773 programs), `Eq`+`Ordered`
(`1 < 2`, 11,865) and `Numeric`+`Ordered`+`Literal`+`Quot` (`7 / 2`, 2,293) from inputs inside
it, so it is stated at the sorts, as the calculus reads kinds: `Ordered` has no sort and reads
as `Any` (P5), and `sort` prefers `Quot` to `Literal`. Two escapes assert that the
fragment fails there, in the proof body: `is_receiver_head` (`Receivers`, `assert(!frag_store)`)
and `!kinds_fit` in `unify_rows` (the row kinds name `Appendable`, `Ordered` or `Literal`).
`Kinds::allows` and `Kinds::fits_record` ensure that inside the fragment a refusal is a
refutation (`rules_out_leaf`, `rules_out_record`) or one the sorts do not carry: `Ordered` against
a string, boolean or unit, `Ordered` or `Literal` with `Quot` against a record. Those are not
refutations: a respecting `sg` can bind the variable to such a type, since `Ordered` reads as
`Any` and `Quot` is satisfied by a record. `refuse_scalar` has already taken `Ordered` alone and
`Literal` alone. The final lemma excludes the rest as a named hypothesis (`Gap::Ordered`, see
"As built, V4i"). `kinds.rs` has a unit test that checks the same over every kind set.

`plain_coverage` is unchanged, as it must be: no run changes what the unifier accepts, rejects or
types. Before and after: 3,133 record pairs, 3,132 kept plain; `Receivers` 29, `Rec` 3,
`TyVarKinds` 5, `TyVarOccurs` 3, every other escape 0. What changed is what each escape claims.

Verus: 675 verified, 0 errors.

What is left, by cause:

- `TyVarOccurs` and `Rec`: outside the fragment (a type that contains itself needs a recursive
  type). No proof is asked for; the occurs walk's budget (`OCCURS_WORK`, `OCCURS_DEPTH`) is a
  limit the final lemma assumes.
- (Taken plain by V4g, below.) `push_kinds`, a kinded variable against a variable whose kinds do not merge (`Kinds::merge`
  returns `None`): a conflict with `Appendable` is outside the fragment, and over fragment sets
  `merge` fails exactly when a `Literal` set without `Quot` meets a set with `Quot` (a unit test
  in `kinds.rs` checks it over all pairs). The checker does not refuse these: `add_kind` fails
  only on `Appendable`, so it joins the sets (`NOL` with `NOQ` gives `NOLQ`, sort `Quot`), and
  `goat check` accepts `f = program(x) do y = x / 2; 0 + x done; 0 + f(3)`, `(program(a) do a / a
  done)(3)` and `f = program(a, b) do a / b done; f(1, 2)` as `Number`. The measurement saw
  `NOL`+`NOQ` 33, `NOQ`+`NOL` 994, `NOQ`+`OL` 149, `OL`+`NOLQ` 83. So the escape is plain's own
  (`merge` gives up because no sort of `Calculus/Defs.v` is finer than both), and it is not a checker
  over-rejection and not refutable: a respecting `sg` gives both `Float`. Decided: the join is
  taken plain, at `Float` (V4g, V4h).
- `Kinds::allows` and `Kinds::fits_record` refuse what the sorts let through: `Ordered` with `Eq`
  against a string, boolean or unit (`1 < 2` builds `Eq`+`Ordered`; the variable is then
  bound to `"a"`), and `Ordered` or `Literal` with `Quot` against a record. These are not
  refutations, and the calculus without `Ordered` accepts them. Decided (coordinator,
  2026-12-14): the final lemma excludes these pairs from its fragment as a named hypothesis
  (`Gap::Ordered`), and `respects` does not read `Ordered`. The reason: `respects` restates the
  sorts of `Calculus/Defs.v`, which has no `Ordered`, and a Verus spec that read it would no longer
  line up with the Coq calculus it stands for. No program the rules type is lost: comparisons
  ask only `Eq` in the checker and in the rules (`sig_cmp`), and `Ordered` comes only from
  arithmetic next to a numeral, where the rules already fix the type to `Int` or `Float`
  (#1048).
- `push_kinds`, a kinded variable against `Foreign` or a variant: taken plain under `Eq`, refuted
  under `Numeric`, `Literal` or `Quot`, and under `Ordered` with `Eq` a refusal the sorts do not
  carry (see "As built, V4f").
- `check_row`, a row variable whose row kinds do not merge with the kinds, a `Lost` walk, and a
  spine that ran out; `push_row`, which gives up on an entry of uncertain presence: not refutable.
  The entry case waits for V3c, which reads `Maybe` through `apply`.
- `lack_tail`, `Hit`: the walk spent its budget (a limit), or the label is lacked and the row has
  an entry of uncertain presence for it, which a respecting `sg` can make absent (V3c).
- The mirrored order with an open row variable (V4b), which must become plain.
- The final lemma (item 4), which needs the limits as hypotheses and the fragment kept through each
  plain step: with the fragment stated at the sorts, `Kinds::merge` of two fragment sets stays in
  it (the only refusal is `Literal` meeting `Quot`, which V4g binds to `Float`, and V4h too for
  a record's field), so `frag_store` is kept by the variable half; the row half (`Kinds::fits`)
  held on every row-kinds write of `core_corpus` ("As built, V4h").

#### As built, V4f (a kinded variable against a foreign type or a variant)

`Unifier::constrain` lets a foreign type and a variant meet `Eq` and nothing else: a foreign type
needs no more, and a variant pushes `Eq` into its fields and its row variable, as a record does
(`constrain_row` with no `whole`, so no held path). `Kinds::asks_only_eq` is that test, and both
now stay plain when it holds:

- a foreign type is one more case of `allows_head` (with the leaves), which `push_kinds`,
  `push_field` and `check_field` share. So a foreign field of a record under `Eq` is plain too.
  `leaf_ok` gains `Foreign` at `Any` and `Eq`, which `ssat_n` already read it as.
- a variant goes through `bind_record` with `variant` set: the gate is `asks_only_eq` in place of
  `fits_record`, then the same `check_row`, `push_row` and bind. `ssat_n` reads a variant as
  satisfying `Eq` when its row does, as `sat_b` does, and `lemma_ssat_record`,
  `lemma_sorted_pushed` and `lemma_row_blocks_false` take `row_typ(variant, r)`.

The refusals are refuted where the sorts carry them: `sort_blocks` rules out a foreign type and a
variant at `Numeric`, `Literal` and `Quot` (`Kinds::refutes_eq_types`), in `kinds_block` and in
`row_blocks`, so a variant under `Eq` with a function field is refuted as a record is. `Ordered` with
`Eq` against either is refused and not refuted, the same D5 hypothesis as `Ordered` against a
string. The differential test (`the_plain_kinds_step_leaves_what_the_rest_of_the_unifier_leaves`)
covers a foreign type, a foreign field and five variants against every kind set it tries.

`plain_coverage` is unchanged (3,133 pairs, 3,132 plain, `TyVarKinds` 5): no corpus pair is a
kinded variable against a foreign type or a variant.

Measured on CI as above: `bind_record` 2,770,883 (1,802,066 at `e0adaf17`, the V3c
measurement), `unify_plain` 2,034,331, `row_blocks` 535,548, `push_field` 208,214; the other
functions this section edits are not among the 40 largest.

#### As built, V4g (a `Literal` and a `Quot` variable meet at `Float`)

When a variable of sort `Literal` meets one of sort `Quot` (`NOL` against `NOQ`, as in
`f = program(x) do y = x / 2; 0 + x done`), `Kinds::merge` gives `None`: no sort is finer than
both, so no kinds the merged variable could keep would leave `good` true. Both sides now bind the
two variables to `Float`, the one type that satisfies both sorts, as W does (`meet_float` in
`Inference/Infer.v`, whose comment says the two "meet at `Float`"):

- `Kinds::meet_at_float` decides the case: one set reads as `Literal`, the other as `Quot`, and
  neither names `Appendable` (a conflict with `Appendable` is outside the fragment and still
  escapes). Over fragment sets it holds exactly when `merge` fails (unit test in `kinds.rs`).
- `float_join` names the `Quot` variable `q` and the `Literal` one `l`, and `bind_join` runs
  `bind_var` twice: `q` to `Float`, then `l` to `Float`. `q` goes first because `l` keeps sort
  `Literal` across the first bind (`sorts_ok`), and a `Literal` set has no `Appendable`
  (`Store::lemma_literal_not_app`), which is what `push_kinds` needs to accept `Float`
  (`float_ok`). `Unifier::unify_node` does the same two binds in the same order, so the stores and
  `bound` agree (`the_plain_kinds_step_leaves_what_the_rest_of_the_unifier_leaves` now has `NOL`,
  `NOQ` and `NOLQ` among its kind sets).
- `bind_var` now also states, for a clean run, `bnd_ok`, `lacks_grow`, and that a substitution
  that respects the old store and unifies the pair respects the new one (the same `sg`, which its
  proof already showed); and that a bind to `Float` of a variable with `float_ok` is clean.

`good` is unchanged: each bind is an ordinary leaf bind, and `lemma_good_trans` joins them. The
most-general claim is `lemma_literal_quot_float`: a type that satisfies `Literal` is `Int`,
`Float` or a variable of sort `Literal`, one that satisfies `Quot` is `Float`, a record or a
variable of sort `Quot`, and two types related up to `req` with no record, function or variant
between them are equal (`lemma_kall_clash`), so a respecting `sg` that unifies `q` and `l` gives
both an image related to `Float` (`lemma_join_float`). `sg` then unifies each variable with
`Float`, so each `bind_var` keeps it respecting, and `sg` is its own witness. Step 2
(`lemma_mg_join_step`) composes `lemma_carries_bind` for the two binds with `lemma_carries_trans`;
`q` and `l` are not flag variables because `flag_disc` reads them as types. `xf_keeps` composes
the same way (`lemma_xf_keeps_bind`, `lemma_xf_keeps_trans`).

What programs goat accepts is unchanged, and so are the types: `Float` prints as `Number`, and
the variable `NOLQ` the old code kept could only ever be a `Float` (it is a `Literal`, which no
record satisfies, and a `Quot`, which `Int` does not). Over `core_corpus` (51,862 lines) every
verdict is the same. The reader (`checker/examples/core_corpus.rs`) wrote `float(e)` on both
operands of every `/`; it now writes it only on an operand that is not a `Float`. Without that, an
operand the checker now types `Float` (it was a variable, which the reader leaves bare) got a
coercion that hides from W that the operand must be a `Float`, and W typed two programs
`Number` where the checker says `Float`. The extracted W agrees with the checker on all 50,382
compared programs of the new corpus (`differential/driver.ml`, 0 mismatches), whose terms differ
from the old corpus on 2,560 lines. `cargo nextest run` passes with no snapshot changed.

A single variable that takes both kinds one at a time through `add_kind` (`7 / 2`) still keeps
the set `NOLQ`, which `sort` reads as `Quot`; this slice does not change that path.

`plain_coverage`: `TyVarKinds` 5 to 4 (3,133 record pairs, 3,132 kept plain, as before).

#### As built, V4h (a `Literal` field of a `Quot` record meets at `Float`)

The meeting V4g binds at `Float` also happens one level down: a variable `x` of sort `Quot` meets
a record whose field is a variable `w` of sort `Literal`. `push_field` asks `Kinds::merge` for
`w`'s new kinds, `merge` gives `None`, and the pair escaped. On `core_corpus` that is 4 pairs.
`bind_record` now handles it before the kinds step:

- `check_row` takes a flag `float`. With it set, `check_field` also accepts a field that is a
  variable (not `x`, not a receiver) whose kinds meet `x`'s at `Float` (`Kinds::meet_at_float`).
  `bind_record` takes the new path only for a record, when `x` reads as `Quot`
  (`Kinds::has_quot_sort`) and fits a record, and `check_row` refuses the row without the flag and
  takes it with the flag. So a record with another field that fails still escapes with nothing
  written. Every other record goes straight to the kinds step, which is now `bind_fields`
  (the old `bind_record`, unchanged apart from three more postconditions).
- `float_fields` walks the row and, for each such field, runs `bind_var` of `w` to `Float`
  (`float_field`). `bind_var`'s `float_ok` case keeps the bind clean, and `bind_var` now also
  states `kind_step`, so `x`'s sort and binding are kept (`floated`).
- The occurs check runs again on the store the binds left: `bind_fields` needs `occ_free` there,
  and binding `w` to `Float` cannot make `x` occur. A hit escapes.
- `bind_fields` then pushes the kinds into the fields, which now read as `Float`, and binds `x`.

The proof: a `sg` that respects the store and unifies `x` with the record gives the row an image
whose entries satisfy `Quot` (`lemma_quot_row`, `quot_row`). `lemma_row_cons_sat` takes that
entry by entry down the row, and for a field that reads as `w`, `lemma_float_of_quot` reads the
image of `w` as a type of sort `Literal` (from `respects`) and one of sort `Quot` (from the row),
so `lemma_literal_quot_float` relates it to `Float`. `sg` therefore unifies `w` with `Float`, and
`bind_var` keeps it respecting. `good` keeps its shape: each bind is an ordinary leaf bind, and
`lemma_good_trans` joins them with `bind_fields`'s. Step 2 is `lemma_mg_float_bind`: `sg` is its own
witness, `lemma_carries_bind` for each field's bind composes with `lemma_carries_trans`, and
`lemma_prem_carry` takes the record's premises from the first store to the store after the binds
for the bind of `x`. `bind_fields` now states the bind (`bnd_ok`, `lacks_grow`) and that `sg`
stays respecting, which `lemma_mg_float_out` needs, because `bind_fields`'s own `mg_out` asks
`mg_pre` of the store after the binds, and `rows_agree` does not pass through a bind.
`xf_keeps` composes the same way.

`Unifier::constrain_row` makes the same binds, so both paths agree: for an entry of certain
presence, `constrain_field` binds a field that is a `Literal` variable to `Float` when the kind
being pushed is `Quot` (it is the last kind `Kinds::iter` gives), and pushes `w` onto `bound`, as
`float_field`'s `note_bound` does. Before the change it added `Quot` to `w`'s kinds, which gives
`NOLQ`, the same set V4g describes, which only `Float` satisfies. The differential test
(`the_plain_kinds_step_leaves_what_the_rest_of_the_unifier_leaves`) has three more records: a
`Literal` field with an open row, one after another field, and one beside a `Str` field that
`Quot` refuses.

What goat accepts is unchanged, and so are the types. Over `core_corpus` (51,862 lines) the output
is byte-identical to `main`'s, with and without `--cycles`; the checker gives up 4 fewer pairs
with a kinded variable to the old code (8,858 to 8,854, counted where `Unifier` classifies an
escape). The extracted W agrees with the checker on all 50,382 compared programs and on the 30,818
accepted programs of the loop differential (`make -C proofs differential`, 0 mismatches each). `cargo
nextest run` passes with no snapshot changed.

`plain_coverage` is unchanged (3,133 record pairs, 3,132 kept plain, `TyVarKinds` 4): the
equivalence corpus has no such record.

The row half of the final lemma (`frag_store` asks `Kinds::fits` of every row variable's kinds)
was measured by counting each `Store::set_row_kinds` on `core_corpus`: 24,530 writes, all of which
fit (22,227 empty sets, 2,072 `Numeric`, 148 `Eq`, 83 `Eq` with `Numeric`; none with
`Appendable`, `Ordered` or `Literal`). The equivalence corpus writes 15, all empty.

Verus: 922 verified, 0 errors (with #1073 merged in). `example_rechoice_reaches_bound_copy` (V3c) runs
in its own prover context (`spinoff_prover`): with this slice's functions in the module context the
solver no longer found `dead_only(sg, y, t1)`.

#### As built, V4i (statement A's lemma)

`unify_plain` now ensures `plain_on_fragment(old(s), a, b, r)`:

```
forall|sg: Subst|
    respects(sg, s0) && unifies(sg, a, b) && in_fragment(s0, a, b) && r.gap@ != Gap::Limit
        && r.gap@ != Gap::Cycle && r.gap@ != Gap::Ordered && r.gap@ != Gap::Maybe
        && r.gap@ != Gap::Mirror && r.gap@ != Gap::Open ==> r.plain
```

This is premise 6 of `UnifierMostGeneral` with the fragment and the limits as hypotheses. Each
hypothesis is a value of a ghost field, `Run::gap`, that the escape writes where it gives up:

| `Gap` | where it is written |
| --- | --- |
| `Limit` | `fuel == 0`; `Head::Lost` (in `unify_plain`, `unify_flag`, `unify_rows`); a spent spine in `unify_rows` |
| `Cycle` | the occurs walk hit the variable or spent `OCCURS_WORK` or `OCCURS_DEPTH` (`occurs_plain` does not tell the two apart): `unify_plain`, `bind_record`, `unify_flag`, `unify_row_var` (also a row that ends in the variable itself) |
| `Ordered` | `Ordered` (or `Literal` with `Quot`, against a record) refuses what its reading as `Any` lets through: `bind_var` (`ordered_refuses_ty`) and `bind_fields` |
| `Maybe` | V3c's gap (#1021): every non-plain run of `settle_absent`, `unify_entries`, `unify_swap_maybe`, `unify_mirror` and `unify_absent` (their refutations claim nothing, the run is `unclaimed`), and `lack_tail`'s `Hit` (a lacked label held by an entry of uncertain presence, or a spent walk) |
| `Mirror` | `unify_mirror`, when the other row has no entry of the label and `row_lacks` says it does not end in `Empty` or a lacking variable: the third outcome of V4b |
| `Open` | an arm not yet moved or refuted, listed in "Open for V4" |

The decision on `Ordered` (coordinator, 2026-12-14) is the `Gap::Ordered` row: the pairs
`Kinds::allows`, `Kinds::fits_record` and `Kinds::asks_only_eq` refuse and the sorts let through
are excluded by a named hypothesis, and `respects` is not changed. `respects` restates the sorts
of `Calculus/Defs.v`, which has no `Ordered`; a Verus spec that read `Ordered` would no longer line up
with the Coq calculus it stands for. No program the rules type is lost (#1048).

How it is proved. Every function that returns a `Run` now ensures `excused(r)`: the run is plain,
refuted with a claim (`r.refuted && !r.unclaimed`), or has a gap. The functions with an escape
whose cause is outside the fragment (`unify_plain` for a receiver, `unify_row_var` for row kinds
a record cannot take, `bind_var` and `bind_fields` for `Appendable`, `unify_rec` and the
`Rec` arm for a recursive type) state it under `in_fragment` of their own inputs, and prove the
fragment fails at that site. A compound run takes its gap from its first part that is not plain
(`gap_after`), and names it `Gap::Left` when that part was outside the fragment at its own store,
or `Gap::Maybe` when an earlier part was unclaimed and so its refutation claims nothing for the
whole. `unify_plain`'s refutation claim then rules out the refuted case under `respects` and
`unifies`, which leaves the gaps.

`Gap::Left` is not a hypothesis, because every function also ensures, under `in_fragment` of its
inputs, that a plain run leaves `frag_store` true and that its gap is not `Left`. So `frag_store` is
kept through each plain step, both halves, proved rather than measured:

- the variable half: `Kinds::merge` of two fragment sets is a fragment set, and when it gives
  `None` the sets meet at `Float` (`meet_at_float_spec`; this was a unit test), which V4g and
  V4h bind; `take_kinds` only removes; `surface` gives a grown field `for_fields(k)`, which has no
  `Appendable`;
- the row half: `Kinds::merge` of two sets that `fits` is a set that `fits`, `push_row` writes
  only such a merge (its kinds passed `fits_record` or `asks_only_eq`), and `surface` gives a
  grown rest the kinds of a row variable of the store, which fit;
- the bindings: a type or row bound is the reading of an input (`lemma_res_no_rec`,
  `lemma_rres_no_rec`: in a fragment store a type with no recursive type resolves to one with
  none), a grown row of fresh variables, `Bool`, `Unit` or `Float`;
- receivers: no plain step writes `self_defs` (the store's writers now say so).

The per-write lemmas are `lemma_frag_kinds`, `lemma_frag_row_kinds`, `lemma_frag_bind`,
`lemma_frag_bind_row` and `lemma_frag_lacks`. The measurement of `Store::set_row_kinds` on
`core_corpus` (V4h) agrees with the row half and is no longer needed as a hypothesis.

One combinator changed, in `unify_funcs`, `unify_ext_swap` and `unify_ext_same`: a part that
runs after a part that was not plain no longer makes the whole unclaimed
(`unclaimed: run.unclaimed || (run.plain && c.unclaimed)`). The claim it keeps is the earlier
part's refutation, which holds on the first store whatever the later parts did; without the
change an entry of uncertain presence after a refuted argument would drop that refutation.

Two escapes were split so each writes one gap: `unify_flag`'s `occurs_plain(..) ||
!is_unkinded(x)` and `unify_mirror`'s `!row_lacks(..) || !absent_pres(..)`. Each makes the same
calls in the same order and escapes the same way, so what goat accepts is unchanged; the run
fields other than `gap` are unchanged everywhere, and `cargo nextest run` passes with no
snapshot changed. `unify_rows`' last match arm is unreachable (proved).

`plain_coverage` (the equivalence corpus, 3,133 record pairs, 3,132 kept plain) is unchanged.
To check that every pair in the fragment is plain or excused, the escapes were counted by site
once, with a temporary print at each `Outside::escape` (not committed): 42 escapes, at three
sites.

| site | count | `gap` |
| --- | --- | --- |
| `unify_plain`, a receiver | 29 | outside the fragment |
| `bind_var`, `push_kinds` refuses | 6: 3 against a recursive type (outside the fragment), 3 a `Numeric` set against `Bool` (`blocked`, refuted) | `None` |
| `unify_plain`, the occurs walk | 4 | `Cycle` |

So on the corpus every escape inside the fragment is refuted or `Cycle`; none is `Limit`,
`Ordered`, `Maybe`, `Mirror` or `Open`. (`Unifier`'s own classification reports the same 42 as
`Receivers` 29, `Rec` 3, `TyVarKinds` 4 and `TyVarOccurs` 3, which sorts by the heads rather than
the site.)

Verus: 934 verified, 0 errors (with #1075 merged in). `surface` runs in its own prover context (`spinoff_prover`): with
the new postcondition the module context ran out of rlimit.

#### As built, V4j (`bind_var`'s `Open` retired)

`bind_var` no longer writes `Gap::Open`. Its refusal branch writes `None` or `Ordered` when the
refusal is a refutation or an `Ordered` refusal, and `Gap::Left` otherwise, which is proved
unreachable inside the fragment. `push_kinds` now ensures `push_refused` when it gives `false`
and both variables' kinds are in the fragment (`frag_kinds`): a variable against itself, two
kinded variables whose kinds meet only at `Float`, a record, variant or recursive type against a
kinded variable, or a head that `kind_blocks` (the refutation `kinds_block` computes, now an
`ensures` of it) or `ordered_refuses_ty` names. Each leftover case is excluded at the site:

- a variable against itself: `occ_free` of the bound type (`reads` at depth 0 reads the stuck
  variable as itself);
- two variables whose kinds meet at `Float`: `float_join` takes them first. `float_join` ensures
  `no_float_meet` when it gives `None`, and `bind_var` requires `bind_only`, which `unify_plain`
  establishes from that and from the order of its arms (`bind_record` takes a record or variant
  against a kinded variable first). `bind_join`'s two calls pass `Float`, for which `bind_only`
  holds;
- a recursive type: `lemma_res_no_rec`;
- a function against a kinded variable: `Unifier::constrain_kind` accepts a function only when the
  set is empty, so `push_kinds` takes that case (`Kinds::takes_func`) and `Kinds::ordered_refuses_func`
  names the other fragment case, `Ordered`, as `Gap::Ordered` (`ordered_refuses_ty` gains `Func`).
  A fragment set that is not empty and does not rule out a function has `Ordered`
  (`Kinds::takes_func` ensures it). `Kinds::rules_out_func` is the `refutes_func` spec.

Behaviour changes in one place: an empty kind set stored for a variable that meets a function is
now taken on the plain path, where it used to escape; the old unifier accepts it too, and the
checker stores no empty set. `kinds.rs` has a unit test of the new refusal split over every kind
set. Verus: 935 verified, 0 errors.

#### Open for V4

The proof work stopped here (ADR 0044, amendment 2026-12-14, fifth part); what follows is the
follow-up's scope. Statement A's lemma is stated and proved ("As built, V4i"); what is left is to empty its gaps.
`Limit` and `Cycle` stay hypotheses by design (a resource bound, and a type that contains itself
needs a recursive type). `Ordered` stays by decision (D5). The rest, by arm:

- `Mirror`: the mirrored order against a row that ends in an open row variable (V4b). It needs
  `surface` with `optional`, `rfind_m` finding an entry whose presence reads as present, and a
  lemma that takes two equal rows apart at an entry of uncertain presence (#1022, decision of
  2026-12-12).
- `Maybe`: the arms that hold an entry of uncertain presence, whose refutations claim nothing,
  and `lack_tail`'s `Hit`. V3 stopped before those runs were claimed ("As built, V3d"), so this
  stays a named hypothesis: the Maybe-row gap.
- `Open`, each an escape inside the fragment that is neither moved nor refuted (`bind_var`'s is
  retired, "As built, V4j"). What each one needs:
  - `unify_ext_swap`: `surface` gives `None` on a row variable with row kinds when `maybe_ok` is
    unset, though the old `surface_resolved` grows it. Growing it plain needs the `respects`
    postcondition for a kinded variable (`lemma_grow_respects` assumes the kinds tables are
    unchanged: the fresh field and rest must satisfy the sort they now carry, from `rsat_b` of the
    row the substitution gives the variable, as `lemma_row_cons_sat` does), and `grow_out`,
    `rfind_k` and `lemma_grow_out_grown` for it too, which are all guarded by `ks is None`. The
    other `None` causes (a spent walk, the end of the ids) are `Limit`, and a label the variable
    lacks is the caller's `unexpected_label`;
  - `unify_row_var`: `check_row` refuses a row for the variable's row kinds, or `push_bound_row`
    refuses after it took the row. `check_row` has no ensures: it mirrors `push_row` and
    `push_field` by shape, and no lemma says that a row it takes is one `push_row` takes. It also
    refuses a field that is a record, variant or function with an empty set (`allows_head` gives
    `None`), which `Unifier::constrain_kind` takes by recursing into the row;
  - `bind_fields`: the same two sites (`check_row` refuses and `row_blocks` does not refute,
    `push_row` refuses after `check_row` took the row);
  - `unify_flag` (three sites): a flag variable against a flag that is not a leaf, a flag variable
    with kinds, and a pair of flags of which neither is a variable and one is not a leaf. The old
    `unify_method` calls the low-level `Unifier::bind_var`, which checks no kinds and no occurs, so
    a plain bind would not be the old store's, and `flags_leaf` is not an invariant of a call (a
    flag variable that is also a field can be bound to a function).

Corpus escapes (`plain_coverage`, 3,133 record pairs): 32 outside the fragment, 3 refuted,
4 `Cycle` ("As built, V4i"); none in a gap this list names.

### Receivers (P6a)

While a record literal with methods is inferred, `Store::self_defs` maps a receiver variable to the
record it stands for. The unifier never binds such a variable: `Unifier::unify_selves` unifies the
record instead (ADR 0034, decision 2). Until P6a, any non-empty `self_defs` sent every pair to the
old code, although the plain steps differ from the old ones only where a receiver variable is met.
`unify_plain` now escapes only when the head of either side (after following bindings) is a
receiver variable (`Store::is_receiver`, which `ensures` it reads `self_defs`). A pair that never
meets one, such as `Int` against `Int` or a variable against a function, stays plain while a
receiver is being defined; a receiver met inside a function or a record field escapes at that pair
only, and its siblings stay plain.

What the theorem says about receivers: nothing. The abstraction map (`Store` to the calculus)
ignores `self_defs`, so a receiver variable is an ordinary unbound variable to every claim, and
the plain steps stay sound whether or not a step is taken on one. The escape is there for
agreement with the old code, which unifies a receiver through its record. That agreement is
covered by the equivalence gate and the unit tests, not by a proof. Neither the occurs check nor
the kinds step looks inside `self_defs`, in the plain code or the old: `occurs_in` and
`push_kinds` meet a receiver variable only as an unbound variable, so a bind of `x` to a type that
mentions one is the same bind in both.

In the calculus, `T_Obj` types a literal whose methods all share one receiver type `Rs`
(`meths_shared`), and the receiver holds the method's own entry, so every typing of an object
literal goes through a recursive type; Phase 7 left it to statement B (`Completeness/Fragment/ObjectLiteral.v`:
`meths_flat` is the version without unrolling, and no literal with a method field satisfies it).
A receiver variable has no counterpart in the calculus: it is the algorithm's name for `Rs` while
the literal is open. So `unify_selves` is not verified, and nothing here says anything about it.
It is the next step (P6b), together with knots and the `(r.f)(x)` slots.

## Most general and refuted up to `req`

`unifies` and `respects` are up to `req` (`kall`, `kr_all` of `req.rs`), so a substitution that
makes two records equal only through a reordering of their labels is a unifier, and the
claims about a pair whose labels differ at the front say something. Three things carry it.

**Reading through the store.** `respects` says a bound variable's image is `req`-equal to the
image of its binding, so `lemma_apply_res` and `lemma_apply_rres` give `kall` and `kr_all` between
a type and the head it reads as, by transitivity along the chain. `lemma_unify_var` and
`lemma_unify_rvar` turn "a variable and a type unify" into the binding the bind step makes, and
`lemma_unify_rows_cons` and `lemma_unify_rows_swap` take two rows that unify apart: through the
heads when the labels agree, and through the entry `surface` found (`lemma_rfind_apply`: a row
that `rfind_k` finds an entry in is `req`-equal to that entry in front of the rest) when they do
not.

**Fresh ids.** `surface` grows an unkinded row variable `v` that does not lack the label with the
entry `l: first, rest: first + 1, flag: first + 2`, three ids at or above the old limit: unbound,
unkinded, lacking nothing there (`lemma_unbound_above`). A unifier `sg` gives `v` a row with an
entry `l` (`rfind_t` finds it, as the two rows are `req`-equal), and `sg2` gives the three fresh
ids that entry's field and flag and the row without it, and is `sg` elsewhere
(`lemma_grow_respects`: it `respects` the final store, the lack of `l` at `first + 1` holding
because the image of `v` is well kinded, `lemma_rwf_find`). `agree(sg, sg2, limit)` composes
(`lemma_agree_trans`), and `lemma_apply_agree` says images of inputs that existed do not change.
So the claim is stated with an extension, and each call's extension is chosen from its parts'.

**Refuted.** A clash or an arity failure on a plain, recursive-type-free run means no `sg` that
`respects` the old store `unifies` the inputs, for a pair of rows too: a sub-call's refutation
is about the extension, whose unifying of the sub-pair is derived from the unifying of the whole.

Not changed: `unifies` still treats a recursive type as a constant, so the claims stay
restricted to runs and readings without one (`r.unclaimed`, `rec_free`). Soundness, `good`, `fin` and
well-formedness do not depend on any of this.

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
- `ids_spent` holds exactly when `next` is `u32::MAX`;
- the type bindings of a variable to a variable have no cycle (`acyclic`): a ranking of the
  variables, bounded above, falls along each such binding. `bind_ty` keeps this by following the
  chain from a variable it binds to a variable (`chain_hits`, verified) and stopping when the
  chain leads back (`check_acyclic`, a checked assertion like `check_unbound`), so no caller,
  verified or not, can break it. Only chains of variables are ranked, not a type that mentions
  its own variable below a constructor: a record's receiver is bound to a recursive type
  that names its own binder, which a ranking over every mention would refuse.

Each operation preserves `wf` given the precondition that its argument fits (`var < limit`,
`typ_below(typ_of(ty), limit)`), grows no earlier reading, and reads back what it wrote
(`typ_at`, `row_at`, `sort_at`, `row_sort_at` at `u32::MAX`). The abstraction map is the family
`typ_at`, `row_at`, `sort_at`, `row_sort_at`, `lacks_at`: the substitution, the sorts and the
lacks sets at a trail position, as the calculus states them.

P2 shows that the plain unifier meets the preconditions of the operations it calls (a variable
it binds is below `limit`; the type it binds mentions only variables below `limit`). Not
proved: that the rest of the unifier and the checker meet them, and that presence variables are
bound only to presence types.

## Instantiation (A1)

`inst.rs` is the instantiation of a type scheme, which `Inferer::instantiate` calls (ADR 0044,
"As built, A1"). It does not unify; it takes ids and copies constraints.

- `rename_ty(t, m)` and `rename_row(r, m)` rename every variable of `t` by the table `m`, a
  recursive binder included, and prove `typ_of(rename_ty(t, m)) == rn_typ(m, typ_of(t))`.
- `instantiate(store, vars, binders, skip_bound)` takes one fresh id for each variable of
  `vars` and `binders` that `taken` selects (all, or those the substitution leaves alone when
  `skip_bound`), and returns the variables taken (`quantified`, in the order `taken_of` defines),
  the ids (`minted.fresh`) and the renaming (`minted.renaming`: each variable to its newest
  fresh id). The theorem: `wf` and `now` hold after; `subst` and `row_subst` are unchanged (every
  type reads as before); while `next_id + n < u32::MAX`, the fresh ids are `next_id .. next_id +
  n`, and each fresh variable has the kinds, row kinds and lacks of the variable it replaces
  (when that variable is below `next_id` and the renaming keeps that entry: a variable listed twice is renamed to the second), and
  no other variable's kinds, row kinds or lacks changed.
- A variable at or above `next_id` (from another store) carries nothing to its fresh variable.
- `reheld_ty(t, m, store, out)` (A4c) is `rename_ty` for a scheme whose entries of uncertain
  presence are open again: each `Maybe` entry whose presence variable `m` renames takes a field
  variable of its own, and an equation from that variable to the renamed field is appended to
  `out`. `rh_typ(m, t, n)` is the specification: the type, the id after, and the equations, with
  the counter threaded in the order the checker mints (the entry's field, its method, its rest,
  then its own variable; `sat` saturates at `u32::MAX` as `take_id` does). It proves the result,
  the next id and the appended equations are `rh_typ`'s, and that nothing but the id counter
  changes (`only_ids`). The ids taken are `n, n + 1, ...` while ids last, in the order of the
  equations.
- Outside: origins (and the span of each equation, which `Inferer::reheld_ty` fills in), the
  carried equations a scheme re-opens, and the choice of `vars` and `binders`.

## Recursive groups and `Rec` introduction (A6f)

- `quantify_group(tys, h)` (`quantify.rs`) runs `quantify_ty` on each member of a recursive group
  against one `Withheld`: member `i`'s set is `unheld(h, fv_t(typ_of(tys[i]), {}))`, and `h`'s
  answers are unchanged, so every member sees the same answer and none depends on the order the
  members are taken in. `lemma_members_row` ties this to the calculus: `fv_r(members_row(ls, ts))`,
  the free variables of the record of the members (`group_row` of `Inference/Recursion.v`), is the union
  of the members' (`fv_members`), so quantifying the group as one record (`gen_vars_t G (Record
  R)`) quantifies what the members' sets together do. The checker keeps one scheme per member,
  each with its own variables; the union is the group's.
- `close_rec(binder, receiver, body)` (`rec.rs`) is the type a record literal's receiver is bound
  to: `typ_of(r) == close_typ(typ_of(body), receiver, binder)`, which is `Rec(binder,
  sub_typ(body, receiver, binder))`. `sub_typ` restates `Ty::substitute` exactly: a binder named
  `receiver` shadows its body, row variables and the presence variable of an entry are not
  touched. `subst_ty` and `subst_row` prove the executable substitution reads as `sub_typ`.
- Outside: which members form a group (`Deferred`, the union-find in `settle`), `solve_flows`, the
  held equations (`decide_held`, `carry`), the receiver's budget checks and `fresh_id` for the
  binder. That `binder` is fresh (so that nothing captures it) is `Store::take_id`'s contract, not
  a precondition of `close_rec`; the proof of `close_typ` does not need it, a reading of the
  result as `Rec` binding every occurrence does, and no lemma states that reading yet.

## The gap above the unifier (V6)

ADR 0044's amendment of 2026-12-11 (stage V6) asks for an inventory of what `checker/src/infer.rs`
does around the unifier that no Verus theorem covers, and of what Coq W does in its place. Coq
W is `proofs/Inference/ElaboratingW.v` (the algorithm) with `Inference/Held/Held.v` (`dis`, the discharge of held
equations) and `Inference/Elaboration/Coerce.v`. The *W differential* is `make -C proofs differential`
(`differential/driver.ml`): it runs the extracted W on every program of
`checker/examples/core_corpus.rs` (50,370 compared, 0 mismatches on `main` when this was written)
and compares acceptance and the type up to renaming. Its `--loops` run compares the number of
entries the checker decided absent for a loop (`Forced::Cycle`) with `loops_count` of
`Completeness/Loops/Decide.v` (30,807 programs agree, 43 of them with a cut). It compares verdicts, not the
sequence of `unify` calls and not error messages. No counter says how many corpus programs reach
each function below. "Exercised" means the corpus has programs that must go through it (spreads
onto records of three labels, `let`s of functions, recursive groups, numeric widening), not that
its branches are counted.

This section lists; it verifies nothing. Whether to verify any of it is decided after V5 (#1023).

R1″ (PR #1029, ADR 0033's 2026-12-11 amendment) is on `main`. The rows below describe it.

- *Trial run.* At a generalizing `let`, recursive group or end of the program, `decide_held` runs
  the equations of the free presences strictly, first on a unifier that holds only the slice of the
  store they can reach (`reachable_unifier`), and for real only when that run holds. The trial is
  another unverified use of `Unifier::unify`, on a copy, so the claim "unification visits only
  such variables" rests on the code, not on a proof. The store has no rollback.
- *Skip-list.* The W differential skips the seven corpus programs on which W's per-`let` runs and
  R1″ disagree (`R1_DIFFERS`, marked `~`, skipped in both comparisons), and one program in the loop
  comparison only (`R1_FALLBACK_LOOPS`, marked `^`). The refusal ceiling and the `K!` guard are
  unchanged.
- *Cuts.* The `must_be_absent` cut is gone. `cut_cycles` now reads an open row variable as a
  variable of its loop graph, so a row that would have to contain itself through an optional entry
  is cut before the equations are applied.

| Piece (`infer.rs`) | What it does | What Coq W does instead | W differential | Verus |
| --- | --- | --- | --- | --- |
| `decide_held` (with `sweep_held`, `decide_clashing`, `decide_free`, `present_run`, `reachable_unifier`, `cut_self_holding`, `cut_cycles`, `clashing_pair`, `LoopGraph`) | at a binding that generalizes, a recursive group or the end of the program: applies the equations whose presence settled present, drops those settled absent, decides absent the presences whose equations clash, then for the presences it frees: cuts the self-holding ones and the loops, unifies the rest (`keep_field_type`) strictly, and if that fails decides all of them absent (`decide_all_absent`) | `dis` (`Inference/Held/Held.v`) walks the equations in list order. A `Bool` presence is skipped. Otherwise it unifies the equation's field with its value (`unify_tD`). If that fails and the presence is a variable, `decides_bool` decides it `Bool` only when the pair clashes, the sort allows `Bool` and the rest lacks the label, or the requirement is an absent one; otherwise `dis` fails. There is no counterpart of the loop cuts: statement A assumes `CutLoops` (`Completeness/Loops/Free.v`). A `let` of a value runs `dis` on the equations the context does not own, and runs the owned ones twice (`let_absent`, `let_present`) | exercised; `--loops` compares the count of loop cuts | none for the selection, the grouping or the order. Verified pieces it calls: `cycles::reaches` (the reachability `cut_cycles` asks), and `envtrack::decide_absent`, `decide_present` and `settle_present` through `Unifier::bind_var` (a decided presence only shrinks what a type ends in; `decide_clashing` binds `ABSENT` through the same route) |
| `keep_field_type` | unifies an override's old field type with the new one (`Inferer::unify`), then replaces a mismatch of two fully known types with a message about the kept field | the discharge of one equation in `dis`: `unify_tD` of `h_fld` and `h_val`. W has no messages | exercised for acceptance and type (spreads of records). The rewrite of the message is not compared | only through `unify_plain` on the plain fragment; its escapes are old code |
| callers of `decide_absent` | `decide_held` (through `decide_all_absent`), `cut_self_holding`, `cut_cycles`: each picks the presence and records a `ForcedAbsent` for the diagnostic, then calls `envtrack::decide_absent` | `decides_bool` in `dis` (above), or `absent_req` for an owned equation of a `let` | exercised; `--loops` counts the `Forced::Cycle` ones | `envtrack::decide_absent` is verified (binds the presence to `Bool` and nothing else; `mono`, `wf`). Which presence is picked, the `row_lacks` condition on the rests (`Unifier::row_lacks`) and the `ForcedAbsent` record are not |
| `settle` (with `Deferred`, `generalize_members`) | a union-find over the pending members of a recursive block. A group is the members that mention each other, directly or through a third, among those not yet generalized. It generalizes the group when all are inferred | `e_letrec` with `is_fn_group`: the group is the `letrec` the program writes, inferred whole, `dis` on its equations, one `gen_ren` | exercised: the corpus writes each group as one `letrec`, placed after the last binding its members mention (`core_corpus.rs`), so the checker's grouping must agree with the writer's for the types to match | `quantify::quantify_group` (every member sees one withheld set) and `rec::close_rec` (A6f). The grouping itself is not |
| `solve_flows` (with `unify_flows_without_numbers`, `flow_end`, `solve_all_flows`) | numeric widening (ADR 0040): unifies every flow whose end is not a number or a variable, then binds each variable to the join of what flows in, joins the undecided ones, and reports a `Float` that would become an `Int` | no flows. Numerals have sort `Literal`; `unify_coD`, `coerce` and `param_co` insert `float(e)` where a number widens | exercised: the reader inserts coercions from the checker's node types, so the places the checker widens must be the places W coerces | `flow::solve_values`: the least assignment and the narrowing flows, from lists of ends. Not verified: collecting the flows, `flow_end`, the order, and the four `Inferer::unify` sites it makes (two in `unify_flows_without_numbers`, two in `solve_flows`) |
| `carry` | keeps with a scheme the held equations whose presence the environment owns and that mention its quantified variables, and whether its type has entries to re-open; a use of the symbol holds them again | no carrying. `let_absent` puts a requirement `absent_req` on the result for each owned equation, `let_present` unifies them, and a use of a scheme re-opens its quantified presences (`inst_pres`, `rh_t`) | exercised by `let`s of functions that spread onto an unknown record and are used twice | `inst::reheld_ty` (A4c) renames a scheme's type and makes the equations of its re-opened entries. Which equations `carry` keeps (`mentions`) and `has_open_entry` are not |
| the order of `unify` calls | `infer.rs` walks the program, defers flows to the binding, sweeps held equations after each binding, and unifies in the order it meets expressions | W's own recursion (`infer`): sub-terms left to right, `unify_coD` at the use, `dis` at the `let` | tied only through the verdict and the type. A statement-order dependence of the checker (#1000: accepted in 6 of 24 orders) was invisible to it. R1″ adds `checker/tests/order_fuzz.rs`, which permutes statements | none. Each call is verified alone, when it stays plain; nothing relates two calls |

### Every unverified `unify` call from `infer.rs`

`Inferer::unify` and `Inferer::unify_method` forward to `Unifier::unify` and
`Unifier::unify_method`. `Unifier::unify` runs `plain::unify_plain` first, which Verus proves, so
a call is verified only when the whole pair stays in the plain fragment. A pair that leaves it goes
to the old code (`unify_node`, `unify_row`, `unify_selves`, `unify_through`, `constrain_row`),
which is unverified and counts here as unverified. `stats::Escape` names the reasons: for rows
`VarConstrained`, `VarOccurs`, `Presence`, `LabelsDiffer`, `ClosedAgainstEntry`, `MethodFlags`,
`Other`; for types `Receivers`, `Variant`, `Rec`, `TyVarKinds`, `TyVarOccurs`, `FuelOrLost`.
`Unifier::unify_method` lies outside `verus!`: it binds a method-flag variable or raises
`MethodFlag`. The sites, at `66799d38`:

| Function | Lines | Pair unified |
| --- | --- | --- |
| `unify_use` | 883 | an operand's type against what its context needs; called for a unary operand (1912), an `if` condition (1972), a binary operator's right side (2397, 2540) and a callee (2605) |
| `check_shapes`, `unify_vocab`, `unify_contract` | 1567, 1621, 1638 | host contract and vocabulary checks against their declared types |
| `infer_binding` | 1771, 1781 | a binding's value against the seed its recursion or group gave it |
| `infer_kind` | 1980, 1985, 2031 | the two branches of an `if`; a `then` against `Unit`; a record against the entry a field access demands |
| `unify_flows_without_numbers`, `solve_flows` | 2143, 2163, 2208, 2212 | a flow that is plain unification; a variable against `Int` or `Float`; two variables joined |
| `construct_grouped`, `unify_fields` | 2244, 2274, 2284, 2295 | a tag's payload against its group's slot; each field of a positional payload |
| `infer_app` | 2610 | a hole against a receiver |
| `require_float_fields` | 2794 | a field type against `Float` |
| `infer_record`, `settle_updater`, `tie_methods` | 3017, 3046, 3090 | a field slot against its value; an updater's slot; a method's receiver |
| `infer_spread`, `override_field` | 3142, 3293 | a base against a record tail; a record variable against the `Maybe` entry a spread opens |
| `keep_field_type` | 3318, 3322 | an override's old and new field types (also reached from `override_field`, `sweep_held` and `decide_held`) |
| `infer_restrict` | 3676 | a record against the entries a restriction removes |
| `infer_match`, `constrain_arm`, `join_branch` | 3695, 3716, 3822, 3854 | a scrutinee against an open or a whole variant; an arm against its pattern; the arms' types with each other |
| `unify_method` sites: `misused_field_message`, `override_field` | 2665, 3207, 3241 | a method flag against `METHOD` or an entry's flag |

Other writes from `infer.rs` into the unifier that bypass `unify_plain`: `Unifier::constrain`
(`require`, `require_number`, the slot kinds at 2511; sorts, in `unifier.rs`, unverified),
`Unifier::lack` (3280, 3678: labels a row variable may not have) and `Unifier::bind_var` (1389,
2868, and `decide_clashing`; a presence constant reaches the verified `envtrack` step, any other
binding goes to `Store::bind_ty`). The rest of `Unifier` stays in the trusted table.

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
| `list_tag` | `plain.rs` (`external_body`) | returns `is_list_tag(label)`; it has no `ensures`, so the proofs read it as an arbitrary answer and rely only on the old code's check for agreement |
| `same_label` | `plain.rs` (`external_body`) | `String`'s `==` returns whether the two labels are equal as character sequences (`a@ == b@`) |
| `Outside::method_flag` | `plain.rs` (trait), `unifier.rs` | raises the `MethodFlag` failure for a label; it leaves the store as it was (`Rest::with` swaps the store in and out) |
| `copy_row` | `plain.rs` (`external_body`) | `Row::clone` returns a row that reads as the original (`rw_of(r) == rw_of(*t)`), as `copy_ty` does for types |
| `Outside::within_row_budget`, `Outside::escape_row` | `plain.rs` (trait), `unifier.rs` | `within_row_budget` leaves the store as it was. `escape_row`, which runs `Unifier::unify_row` on the rest of a row pair, leaves the store well formed (`wf`), read as of now, with `limit` no smaller; nothing else is assumed of it, as of `escape` |
| `Outside::escape_row`, `Outside::escape`: `lacks_kept` | `plain.rs` (trait), `unifier.rs` | a run that starts from a store with `lacks_kept` ends in one: every row variable that is bound and lacks `l` is bound to a row that reads as lacking `l`. The old code keeps it where it binds a row variable: `Unifier::unify_row` calls `Unifier::lack` with the labels `x` lacks on the row before `bind_row` (the labels go to the unbound end of the resolved spine through `Store::ban_labels`, and a `Maybe` entry of such a label is bound absent with its rest checked for the label too, which is why `rl_rd` drops absent entries). `Unifier::lack_resolved` is the code to audit. The contract is an implication, so a store that starts without the invariant voids only the claims that use it |
| `kept_entry`, `kept_maybe`, `grown_row`, `var_ty`, `var_row` | `plain.rs` (`external_body`) | build a row or type from parts and read as their specs say: `kept_entry` an `Extend` of the label, field, flag and rest it is given (`at` is not read by `rw_of`), `kept_maybe` a `Maybe` of those and the presence variable, `grown_row` the entry `surface` binds a row variable to (the field and flag are the variables `first` and `first + 2`, what follows is the row variable `first + 1`) |
| `func_ty`, `record_ty`, `variant_ty`, `rec_ty`, `var_ty`, `var_row`, `empty_row`, `extend_row`, `maybe_row`, `copy_const` | `inst.rs` (`external_body`) | build a type or row from parts and read as their specs say, as `kept_entry` and `grown_row` do |
| `Unquantifiable` (`Withheld::is_withheld`) | `infer.rs` | answers `holds(v)` and never changes an answer. What is verified of it: the environment part (`EnvTracker::mentioned`, proved equal to "some symbol's type ends in `v` without quantifying it"). The literal test is `Store::is_literal`, verified against the kinds table. The receiver-record set is `envtrack::receiver_vars`, verified against `Store::self_defs` (via `Store::receivers`, which `Store::wf` keeps covering every definition). What is not: the memo of answers |
| `copy_row`, `copy_label` | `inst.rs` (`external_body`) | `Row::clone` reads as the original (`rw_of`), `String::clone` has the same characters. They copy the remainder and label an equation of `reheld_ty` keeps |
| `add`, `new_set`, `Withheld::is_withheld` | `quantify.rs` (`external_body`; trait implemented in `checker/src/infer.rs`) | `add` inserts into a `BTreeSet<u32>`; `is_withheld(v)` returns `holds(v)` and never changes any answer. The checker's reasons (literal, environment, receiver) are outside the proof |
| `copy_ty` | `rec.rs` (`external_body`) | `Ty::clone` returns a type that reads as the original, as `plain.rs`'s `copy_ty` does; used where a shadowing binder keeps its body |
| `users_add`, `users_remove`, `users_vec`, `users_any`, `new_set` | `envindex.rs` (`external_body`) | `BTreeSet<u32>` insert, remove, listing and `any` do what their `ensures` say |
| `owed` (precondition of `EnvTracker::sync`) | `envtrack.rs`, `infer.rs` (`bind_env`, `unbind_env`) | what the checker owes a sync beyond what the sync keeps true itself (`tracked_inv`: index well formed; the substitution's last take was the last sync). (1) A symbol not marked open still has the scheme the last sync read: `bind_env` marks a symbol open and `unbind_env` unindexes it. (2) A variable a scheme quantifies has been bound since the last sync only to a constant a presence is decided to (`Unit` or `Bool`, no row binding), or to another variable the scheme quantifies that the last sync left unbound (`settled`, with `settled_in` for the whole quantified set), so closed stays closed: a type that ends in a settled variable ends in less, or in a quantified variable (`lemma_shrink`, at `nn + 1` more levels of depth, where `nn` bounds the rank of the store's variable-to-variable bindings, `Store::wf`'s `acyclic`), and a closed symbol's entry, which lists nothing, stays right. `decide_absent` (verified) is the checker's `ABSENT` binding and satisfies the clause; `settle_present` (verified) binds one quantified presence to another and proves that, given every quantified variable bound since the last sync is settled, it still is (`settled_in`, with `q` unbound and `r` unbound now, so unbound at the last sync). Every write the unifier and the checker make to a type variable goes through `Unifier::bind_var`: a presence constant through `decide_present` or `decide_absent`, a quantified variable bound to a variable through `settle_present` after a checked assertion that the other is quantified and unbound, and a quantified variable bound to anything else stops (an internal bug, not a user error, like `bind_ty`'s acyclicity check; never fired on the test suite or the equivalence run). The set of quantified variables is `Unifier::quantified`, kept by `bind_env` and `unbind_env`. What stays trusted: that set is the union of the environment's schemes' variables (the checker's two functions keep it); the ghost snapshot and quantified set `settle_present` is called with, which the tracker holds and the call assumes. The verified plain unifier's binds (`unify_pres`, `absent_pres`, the `bind_ty` in `bind_record` and the row binds) call `Outside::binding` and `Outside::row_binding` just before writing; their contracts say only that nothing else changes, and `Unifier::check_binding` makes the same assertion there. So clause 2 is a proof for `decide_*` and `settle_present` and a checked assertion for every other write. The termination of the chain from a variable bound to a variable is not trusted: `bind_ty` stops on a binding that would close a circle. (3) No binder variable a scheme's type looks up as free (`bnd`) has been bound since. A recursive type's binder is shielded inside its own body, so only a type that mentions a binder outside the recursive type that introduces it could break this, and the checker never builds one. The step from these to `consistent` (an entry stays right until a variable it lists is bound) is proved (`lemma_stable`, `lemma_tracked_consistent`), using that bindings are never replaced (`Store::wf`) and that the substitution's pending list covers every change since the last take. A new tracker starts from a store with no bindings and no take (`EnvTracker::default`, trusted, as is the `snap` ghost it starts with) |
| `Environment` (`Schemes`, `Env`) | `infer.rs` | `ty_of`, `vars_of` and `counts_exec` read the checker's environment map; `has`, `sty`, `sq` are what they return |
| `Env::counts_exec` | `envindex.rs` (trait, implemented in `checker/src/infer.rs`) | answers `counts(symbol, var)`: the symbol is bound in the environment and does not quantify the variable. A pure lookup |
| `with_label` | `store.rs` (`external_body`) | the set it returns holds the labels of the set it is given and the label, and no other |
| `Outside::surfaced` | `plain.rs` (trait), `unifier.rs` | records the origins of the three ids `surface` took (`Unifier::note_surfaced`, which is what `fresh_id` and the old `surface` do); it takes no store |
| `merge_labels`, `has_label` | `store.rs` (`external_body`) | `BTreeSet<String>`'s `contains`, `is_empty`, `clone` and `extend` return the union and the membership their specs say: `merge_labels(from, into)` is `None` when `from` has no label and otherwise holds the labels of both; `has_label` is membership. The verified `Store::inherit_lacks` and `Store::lacks_has` call them |
| `Outside::assume`, `Outside::assumed` | `plain.rs` (trait), `unifier.rs` | `assume(a, b)` is `Same` only when `typ_of(a) == typ_of(b)` (derived `PartialEq` on `Ty`, which compares more than `typ_of` reads), `TooMany` when the set is full, `Hit` only when the pair is in the set, `New` when it was not and now is; the ghost `assumed()` is the set of pairs of `Typ` the unifier's `Assumed<Ty>` holds, and each of the other methods that is not an escape leaves it as it was. `Unifier::unify` clears the set after each top-level call, so a top-level call starts with `assumed() == {}`, which is where `gives` becomes `sound`. The set is shared with the old code (`unify_node`, `unify_through`), which adds pairs the proof does not know; a plain run that claims anything met no escape, so none of those can be in the set it started with, and the claim of a nested call is conditional on its set (`gives`), which nothing uses |
| `unfold_head` | `plain.rs` (`external_body`) | `Ty::unfold_head` returns a type that reads as `open_head` of the original: it unfolds a recursive type once per binder stacked at its head and once more, with `Ty::substitute`, and leaves a type whose head is not a recursive type as it is. `subst_ty` restates `Ty::substituted` by hand |
| `Outside::note_rows` | `plain.rs` (trait), `unifier.rs` | counts a record pair for the debug-only coverage statistics (`stats.rs`); it takes no store |
| `Store::now` over the row tables | `store.rs`, the checker | the row substitution, the row kinds and the lacks table are read as they stand now, as the type tables are. `view` rolls the first two back for rendering and `view_now` restores them; `lacks` is never rolled back |
| `Outside::entry_start`, `entry_done` | `plain.rs` (trait), `unifier.rs` | read and write the raised-failure log (`settled`, the element note); they take no store, so they cannot change it |
| `Outside` and its implementation `Rest` | `plain.rs` (trait), `unifier.rs` (outside `verus!`) | `within_budget`, `too_complex`, `clash`, `not_number` (P5b), `arity`, `unexpected_label` and `missing_label` (V4a) leave the store as it was (`Rest::with` swaps it in for the call and swaps it back). `escape`, which runs the old `unify_node`, leaves the store well formed (`wf`), read as of now, with `limit` no smaller. Nothing else is assumed of `escape`: it may rebind a variable, change kinds, or take ids, so a call that escaped claims no soundness |
| finite store at entry | `Unifier::unify_ty`, the checker | the store is finite (`fin`) when a top-level unification starts. A plain call keeps it (proved), the old code is trusted to keep it with its occurs check and knot tying, and the checker's own `bind_ty` calls are trusted to bind only where the occurs check passed. The theorem is an implication, so a store that is not finite voids only the finiteness claim, not the other claims |
| entry preconditions | `Unifier::unify_ty`, the checker | the types handed to `unify` mention only variables that exist (`typ_below`), the checker's own writes through `Store::bind_ty`, `bind_row`, `set_kinds`, `set_row_kinds`, `define_self` and `ban_labels` meet those operations' `requires` (a variable below `limit`, a stored type whose variables exist, a conflict-free kind set), and `Store::now` holds while the checker unifies (`view` is used to render messages, then `view_now`). Rust does not check a `requires` when unverified code calls it. An entry check in `unify_ty` would not retire this: Verus cannot see `unify_ty`, so the check would stand on an unverified walk of the type (records and rows included) paid on every call, for no gain in what is proved |
| the rest of `Unifier` | `unifier.rs` | unverified. The checker no longer writes the store except through the `Store` operations above (`DerefMut` is gone), so `wf` cannot be bypassed by a direct field write, but the operations' preconditions are the caller's |
| the checker above the unifier: `decide_held` and its helpers (including the trial run on the reachable slice), `keep_field_type`, the callers of `decide_absent`, `settle`, `solve_flows`'s collection, `carry`'s selection, and the order of `unify` calls | `infer.rs` | unverified, and tied to Coq W only by the W differential. Which equations are decided absent or unified, which members form a group, which flows exist, which equations a scheme carries and the sequence of calls are what the checker chooses. The Verus theorems state what each verified step does once chosen (`decide_absent`, `reaches`, `solve_values`, `reheld_ty`, `quantify_group`, `close_rec`). "The gap above the unifier (V6)" lists each piece and its Coq counterpart |
| every `Inferer::unify` and `unify_method` site, and `Unifier::constrain`, `lack` and `unify_method` | `infer.rs`, `unifier.rs` | each call is verified only when `unify_plain` keeps the whole pair; a pair that escapes runs old, unverified code. The sites are listed in "The gap above the unifier (V6)" |
| the fragment (`in_fragment`) as a hypothesis of statement A | `plain.rs` | nothing proves that the checker's stores stay inside `frag_store` (no `Appendable`, no receiver, row kinds a record takes). `kinds` merges stay inside the variable half (`Kinds::fragment` is `!appendable`), but nothing measures the row half. The final lemma takes it as a hypothesis, so a store outside it voids only the claims that use it |
| the abstraction map | `store.rs` | restates `typ` and `row` of `goat.ott` by hand (table below); nothing machine-checks it against Rocq |

## Relation to the Rocq calculus

`teq` restates the syntax-directed rules of `proofs/goat.ott` (`teq_int`, `teq_float`,
`teq_bool`, `teq_string`, `teq_arrow`), plus reflexivity on variables, for the plain fragment. On
it, those rules hold exactly between types that are the same once functions are curried, so
`teq` is structural equality. Rocq's `typ_Arrow` takes one argument and `Func` takes several;
`curry` states the correspondence once, as the arrows folded right (a function with no
arguments reads as an arrow from `Unit`, which Rocq has no rule for: DECISION NEEDED if the
calculus gains nullary arrows). Missing from the fragment: a knot tied (a variable bound to a type that mentions it becomes a `mu`), bound variables, uncertain entries and
`req_swap` (`teq_rec` is there for rows in order only, with row variables rigid or bound). `sat` of `Calculus/Defs.v` is no longer restated: a plain call binds only variables of
sort `Any` or a constructor or variable that satisfies its sort (`binds_sorted`). `sat_b` restates `sat` for `respects`, by hand;
nothing checks it against Rocq. ADR 0044's amendment requires that the audit be redone, by
reading both sides, on every change to a Verus spec function or to the Ott or `Calculus/Defs.v` rule
it restates; the table below is what the reviewer checks.

| Verus spec fn | Rocq source | Notes |
| --- | --- | --- |
| `teq` (`plain.rs`) | `teq_int`, `teq_float`, `teq_bool`, `teq_string`, `teq_arrow`, `teq_rec` (`goat.ott`) | structural equality on the fragment; reflexivity on variables; a record is equal to one with the same fields in the same order. `unifies` no longer uses it: it uses `kall`, below |
| `teq_to`, `req_to`, `req_swap_to`, `teq_req` (`plain.rs`), `rfind_t` (`req.rs`) | `teq_arrow`, `teq_rec`, `req_empty`, `req_var`, `req_head`, `req_swap`, closed under `req_sym` and `req_trans` (`goat.ott`) | the finished-term twin of `eqv`: the same shape with rows equal up to `req`, to `n` levels; `teq_req` is every level. `lemma_reads_agree` and `lemma_finite_unifier` conclude it. Every derivation of `req` from `req_empty`, `req_var`, `req_head` and `req_swap` is a `teq_req`, because `teq_req` has those rules and is closed under symmetry and transitivity (`lemma_kall_sym`, `lemma_kall_trans`, through `lemma_teq_req_kall`), so `teq_req` is `req` on finished terms, and `lemma_req_trans` is `req_trans` derived. What is not checked is the correspondence of the rules themselves with `goat.ott`, which this table is |
| `kt`, `kt_args`, `kall`, `rperm`, `rcols`, `rtail`, `erel`, `rfind_t`, `kr_all` (`req.rs`) | the same rules as `teq_req`, and `req_pre`, `req_abs`, `req_absf`, `req_swap_em`, `req_swap_mm` (`goat.ott`), which `teq_req` has no rule for | `kt` is `teq_to` with the rows of records and variants matched up to reordering label by label (`rperm`: the same end, and the entries of each label, in order, related pairwise) instead of by the swap rule, which spends a level on every entry. It is an equivalence at every depth (`lemma_kt_refl`, `lemma_kt_sym`, `lemma_kt_trans`), `kall` is every depth, and on terms with no entry of uncertain presence (`rec_free`) `kall` is `teq_req` (`lemma_kall_teq_req` for `kall` implies `teq_req`, `lemma_teq_req_kall` for the converse). An entry of uncertain presence reads by its presence: `Unit` is an extension, `Bool` is no entry when the normal form of the rest lacks the label and ends in `Empty` (with `rlacks` under `d_any`: a row variable lacks nothing, as `teqD d_any` has it), and otherwise has a free field and flag; the five rules are `lemma_kr_all_pre`, `_abs`, `_absf`, `_swap_em`, `_swap_mm`. Presences are compared with `==`, not `teq`, which differ only for a presence `psA` excludes. A row that starts with an entry is related to another exactly when the other has an entry with that label, the entries are related and the rests are (`lemma_kr_all_find`, `lemma_rperm_find`) |
| `curry` (`plain.rs`) | `typ_Arrow` | the n-ary `Func` of `Typ` as Rocq's arrows folded right; a nullary function is an arrow from `Unit` |
| `res`, `res_k`, `is_stuck` | `tsub` (`Calculus/Defs.v`), followed to a fixed point | the end of a chain of bindings; a chain that never ends is `None`, where `tsub` is total |
| `eqv`, `eqv_args`, `sound` | `teq` under `tsub`, `unroll_eq` (`Calculus/Defs.v`) | two types read through the substitution agree to every depth (records through `eqv_rw`); a chain with no end agrees with anything. A recursive head against a constructor or another recursive head is replaced by its unfolding, one level down (`unroll_eq`'s `UE_unfold`, `UE_fold` and its congruence rules, each unfolding paid for by a level). `sound` is equality of the possibly infinite unfoldings, to every depth, so it contains `unroll_eq n` for every `n` (a derivation of `unroll_eq` is a finite unfolding that the two types share) and is larger: `unroll_eq` has no coinduction rule, so two types that only an assumed pair can equate (`μa. Int -> a` and `μb. Int -> Int -> b`) are `sound` and not `unroll_eq`. That inclusion is argued, not proved; Rocq's incompleteness on recursive types is the issue it inherits |
| `subst_ty`, `subst_args`, `subst_rw`, `unf`, `stacked`, `unf_k`, `open_head` (`plain.rs`) | `open_typ`, `unroll` (`goat.ott`, `Calculus/Defs.v`) | the unfolding `μv. B` to `B[v := μv. B]` with a named binder (`open_typ 0 (typ_Mu B) B` with a de Bruijn index); a binder for `v` shadows `v` and is not renamed, as `Ty::substitute` does it (Rocq's indices need no renaming). `open_head` unfolds to a constructor, as `Ty::unfold_head` does; a vacuous `μv. v` stays folded |
| `hyp`, `gives`, `gives_rw` (`plain.rs`) | none (the algorithm's assumed set) | the pairs the unifier assumed hold to `n` levels, and a call that took them as given, in every extension of its store, makes its two types hold to `n` levels and the pairs it added hold to `n` levels. With no pair assumed this is `sound` |
| `rec_free`, `rec_free_rw` (`plain.rs`) | none | the type holds no recursive type; `lemma_reads_agree` and `lemma_finite_unifier` need it of the readings, since `reads` leaves a recursive type as a constant and `eqv` unfolds it |
| `reads`, `reads_args` | `tsub` | a type read as a finite type to depth `n` (records through `reads_rw`); `lemma_reads_agree` ties it to `teq` |
| `extends`, `good`, `sorts_ok`, `rsorts_ok`, `binds_sorted`, `binds_only_any` | `tsub`, `rsub` growing; `dsort`, `rk_sort`, `rk_lacks` (`Calculus/Defs.v`) | both substitutions only grow, every label a row variable lacked it still lacks (`lacks_grow`), no unbound variable's sort, type or row, got coarser (`finer`), each type variable bound reads as satisfying its old sort (`ssat`), and each row variable bound has a row that satisfies its old sort (`rssat`, P5c) (`binds_only_any` is the shape most steps establish, with every sort `Any`, which `lemma_good_of_plain` turns into `good`) |
| `finer`, `leaf_sat` (`kinds.rs`) | `finer`, and the `typ_Int`, `typ_Float`, `typ_String`, `typ_Bool`, `typ_Unit` arms of `sat` (`Calculus/Defs.v`) | `finer` is the relation of `Calculus/Defs.v` (`finer_refl`, `finer_any`, `finer_lit`, `finer_numeric_eq`, `finer_quot_numeric`, `finer_quot_eq`) written as a boolean; `leaf_sat` is `sat` at a constructor with no parts: `Int` is any sort but `Quot`, `Float` any, `String`, `Bool` and `Unit` `Any` or `Eq` |
| `sat_b`, `rsat_b`, `sorted_by` (`plain.rs`) | `sat`, `rsat`, `kres`, `rkres` (`Calculus/Defs.v`) | `sat` over `Typ` with the target environment in `Sub` (`tsort`, `rsort`) for `D'`. A `Variant` is `Any`, and `Eq` when its row is, since the checker treats it as a record (Rocq has `typ_Grp`, `spine_sat`, which is `Eq` when the group's parameters are; not restated). A `Maybe` entry is `(P = typ_Bool \/ sat D k T)`, with `ABSENT = Bool`. A function is `Any` only. A `Rec` binder counts as `Eq` in its body, as `typ_Bvar` does |
| `ssat` (`plain.rs`) | `sat` (`Calculus/Defs.v`), conservatively | a read type satisfies a sort: a variable the store leaves alone is at least as fine as it, a constructor with no parts satisfies it, a record satisfies `Eq`, `Numeric` or `Quot` when each field does and its row ends in `Empty` or a row variable of a finer sort (P5b), a variant satisfies `Eq` on the same terms and a foreign type satisfies `Eq` (V4f), any other constructor satisfies only `Any`. It implies `sat` (it is false where `sat` is true of a function, a recursive type or a record with an entry of uncertain presence under a sort above `Any`) |
| `rssat`, `rssat_n`, `row_pushed`, `rows_pushed` | `rsat` (`Calculus/Defs.v`), conservatively; the kinds step of `Unifier::constrain_row` for the code | `rssat` is `ssat` for a row: every entry's field satisfies the sort and the row variable it ends in is at least as fine; an entry of uncertain presence is read as satisfying only `Any`. It implies `rsat`. `row_pushed` and `rows_pushed` state what the kinds step left, checked against the old code by the unit tests |
| `kind_step`, `Kinds::merge`, `Kinds::allows` | `kres` (`Calculus/Defs.v`) for the bind; `Unifier::constrain` for the code | the kinds step of a bind (above); `allows` and `merge` mirror `constrain_kind` and `add_kind` for a constructor and a variable, and the unit tests compare them with the old code |
| `Sub`, `Subst`, `apply` (`plain.rs`) | `tsub`, `rsub`, `dsort`, `drk` (`Calculus/Defs.v`) | a substitution as a pair of maps, from type variables to types and from row variables to rows, applied once; a recursive type is a constant, where `tsub` goes inside; a variant is applied through its row as a record is. It also holds the sorts of the variables its images mention, which is the `D'` of `kres` |
| `apply_rw`, `unifies_rw` (`plain.rs`) | `rsub`, `tsub` (`Calculus/Defs.v`), `req` (`goat.ott`) | applies `sg` to each field of an `Ext` or `Maybe` entry in place and replaces a row variable by the row `sg` gives it, as `rsub` does. Two rows are made the same when the results are `req`-equal (`kr_all`), so a substitution that equates two records only through `req_swap` counts |
| `rbound`, `rres`, `rres_k`, `is_rstuck` | `rsub` (`Calculus/Defs.v`), followed to a fixed point | the end of a chain of row bindings; a chain that never ends is `None`, where `rsub` is total |
| `eqv_rw`, `eqv_swap`, `rfind_k` (`plain.rs`) | `req_empty`, `req_var`, `req_head`, `req_swap`, `req_sym` (`goat.ott`) | after reading both rows through the row substitution: the same label and equal fields and rests (`req_head`), or the head entry of one is the first entry with its label in the other, behind entries with other labels, and the fields and the rows without it are equal (`req_swap` moves the entries ahead of it past it; either row may be the one whose head is found, which is `req_sym`), or the same row. A sufficient condition for `req`: `req_trans` is not a rule of it, and the unifier never needs it, but the finished-term twin it implies (`lemma_reads_agree`) is `req` (see `teq_req` above). Each entry takes a level, which only changes the depth at which a claim is read, since `sound` is for every depth |
| `rfind_m`, `lemma_swap_head_l`, `_r` (`plain.rs`) | `req_swap` (`goat.ott`) | `rfind_k` that also passes an entry of uncertain presence with another label; `eqv_swap` finds through it, so `eqv_rw` of an extension against an open entry of uncertain presence is the swap of the extension into the other row. `rfind_k` itself stays Ext-only |
| `reads_rw` (`plain.rs`) | `tsub`, `rsub` (`Calculus/Defs.v`) | a row read through the row substitution, entry by entry, an entry of uncertain presence as an extension with its presence read too; a row that is neither reads as itself, so an unbound row variable is rigid. `lemma_factors` now needs `rec_free` of the reading, which excludes a `Maybe`: `req.rs` still reads one as the end of its row (V3) |
| `leaf_free`, `leaf_free_rw`, `Tgt` (`plain.rs`) | `Ftv_typ`, `Frv_typ` (`Calculus/Defs.v`) | the target, a type variable or a row variable, shows in no leaf of the type or row |
| `unifies`, `respects`, `agree` | `tsub`, `teq`, `req`, `kres`, `rkres` | the substitution makes the two types `teq_req` (`kall`), rows up to `req` wherever they sit; it extends the store's bindings up to `req`, and each variable's image is `req`-equal to a type that satisfies its sort (`sorted_by`, which makes the sort clause independent of the order of entries without a proof that `sat` respects `req`), as `kres` and `rkres` say of a substitution. `agree(sg, sg2, lim)` says `sg2` gives every variable below `lim` the image `sg` does and has the same sorts: the extension of a unifier to the ids a call took. No Rocq statement of most-generality for the plain fragment exists to compare with (`Completeness/Unifier/Unify.v` has the Rocq W's) |
| `rwf` (`plain.rs`) | the kinding of rows (`rlacks` on the rest of each entry, `Calculus/Defs.v`) | a row has no entry that shares a label with a later entry, and none is followed by a row variable that does not lack its label. A substitution that `respects` a store gives every row variable such a row. Without it the most-general claim fails for a call that grows a row (`surface`) with a substitution that gives the grown variable an image with two entries of the label |
| `fin`, `has_reading`, `occ_free`, `occ_free_rw`, `grows`, `bnd_ok`, `rebinds`, `rrebinds` | `Ftv_typ`, `Frv_typ` and `tsub`, `rsub` terminating | every type reads as a finite type; no finite reading of a type or row ends in the target; the store differs in one bound variable, of either kind |
| `occurs_plain`, `occurs_row_plain` (code) | `Ftv_typ`, `Frv_typ` (occurs check) | the verified plain occurs check, through functions, the fields (and presence variables) and tail of records, and both substitutions; `false` implies `occ_free` or `occ_free_rw` |
| `row_head`, `RHead` (code) | `rsub` | follows the row substitution from a row to an extension, `Empty` or an unbound row variable; the row twin of `head` |
| `Typ`, `Rw` (`store.rs`) | `typ`, `row` (`Goat_ott.v`) | a function keeps its arguments together (Rocq curries); `Variant` has no Rocq constructor (Rocq models tags with `typ_Grp`), and the checker's row unification treats it as a record, so the proofs do too; an `Ext` entry carries its method flag, which `row_Ext` does not (ADR 0034); a `mu` binder is a named variable (Rocq uses `typ_Bvar`); `Float`, `Bool`, `Unit`, `String` are `typ_Float`, `typ_Bool`, `typ_Unit`, `typ_String` |
| `typ_of`, `args_of`, `rw_of` | `typ_Var`, `typ_Arrow`, `typ_Record`, `typ_Mu`, `row_Empty`, `row_Var`, `row_Ext`, `row_Maybe` | an `Extend` entry's method flag is kept after the field, where `row_Ext` has none (ADR 0034), and a `Maybe` entry's flag is erased; a `Maybe` entry's presence variable becomes `row_Maybe`'s first type, as a `typ_Var`; `Origin` is dropped |
| `typ_below`, `rw_below` | `Ftv_typ`, `Frv_typ` (`Calculus/Defs.v`), bounded | every variable a type mentions, binders and row variables included, is below a bound: the support of the type lies inside the variables that exist |
| `Kinds::sort` | `sort` (`Calculus/Defs.v`: `k_Any`, `k_Eq`, `k_Numeric`, `k_Literal`, `k_Quot`) | the finest of the set's kinds that has a sort, in the order `Quot`, `Literal`, `Numeric`, `Eq`; `Appendable` and `Ordered` have no sort in `Calculus/Defs.v` and read as `Any`, and that is kept (P5): they get no Rocq counterpart: the plain code checks them (`Kinds::allows`, `Kinds::merge`) as the old code does and escapes on a pair they reject, and no claim about substitutions needs them, since `respects` is stated over the sorts of `Calculus/Defs.v`. A set with both `Literal` and `Quot` reads as `Quot`, which is weaker than the set (`Literal` is `Int` or `Float`, so the set is `Float` only); a merge that would need it escapes |
| `Kinds::conflict_free` | none | `Numeric`, `Ordered` and `Literal` exclude `Appendable` (`Kinds::conflicts`) |
| `Store::typ_at`, `row_at` | `tsub`, `rsub` (`Calculus/Defs.v`) | the substitution at a trail position, partial where the calculus is total (an unbound variable is `None`, not the identity) |
| `Store::sort_at`, `row_sort_at` | `dsort`, `rk_sort` (`denv`, `rkind` in `Calculus/Defs.v`) | the sort map at a trail position, `Any` outside its support |
| `Store::lacks_at` | `rk_lacks` (`Calculus/Defs.v`) | the labels a row variable lacks, at a trail position |
| `rl`, `lacks_grow`, `respects` (lacks clause), `tail_goal` (`plain.rs`) | `rlacks`, `rlacksD`, `LK` (`Calculus/Defs.v`, `Goat_ott.v`) | a substituted row has no entry of the label and ends in `Empty`; a substitution gives each lacking variable such a row, so a row variable lacks nothing in `rl`, as `rlacks` has it under `d_any` (V3b). `rl_d` reads a variable's lacks set from the store, as `rlacksD` of `Calculus/Defs.v` reads it from the kind environment `D`, and is what `ld_t` uses. `rl` treats a `Maybe` entry of the label as an absent entry with `rlacks_t` behind it (V3a). The bound row lacks the labels of the variable bound to it, read through the store, as `lacks_kept` (see "Absent entries (P4b, second part)") |
| `rl_rd`, `rl_ex`, `closed_rd`, `closed_ex`, `lacks_kept`, `rebind_keeps` (`plain.rs`) | `rlacksD`, `req_abs` (`Calculus/Defs.v`) | `rl_rd` reads a row through its row variables' bindings, dropping an entry that reads absent (`gone`), and lacks a label when no entry of it is left and the row ends in `Empty` or an unbound row variable that lacks it; `closed_rd` is the same ending in `Empty` only; `lacks_kept` is `absent_lacks`: a bound row variable's binding lacks what the variable lacked. The calculus has the strict `rlacks` (a `Maybe` entry of the label is not allowed), which `rl_rd` relaxes to an entry that reads absent, so that a row that `eqv_rw` reads as `Empty` counts. `req_abs` itself is still not stated: nothing here says the entries other than the one `unify_absent` binds keep a rest that lacks their label (V2) |
| `rwf_rd`, `rows_wf`, `binds_wf`, `rebind_wf` (`plain.rs`) | `rlacksD` on each entry, `row_Maybe`, `req_abs` (`Calculus/Defs.v`) | every entry on the spine of a row, read through the row bindings, has a row behind it that lacks its label, whatever its presence; every bound row variable is bound to such a row. The calculus builds rows this way; the unifier proves it kept, for `surface` and for the entries `settle_absent` and `unify_absent` bind, and takes it of the rows it is given |
| `pres_in`, `kept`, `gone`, `rest_of` (`plain.rs`) | `row_Maybe`, `req_abs` (`Calculus/Defs.v`), `PRESENT` | a presence that reads as `Unit` makes its entry the extension it stands for; one that reads as `Bool` (absent) is dropped by `eqv_rw`, a level per entry, on the presence alone: `req_abs` also needs the row behind the entry to lack its label, which is `absent_lacks`, not yet proved ("Absent entries (P4b, second part)"); `settle_absent` binds it for two entries whose rests `row_lacks` has checked |
| `eqv_rw` (Maybe cases), `unify_pres`, `unify_entries`, `absent_pres`, `unify_absent` (`plain.rs`) | `rsat` for `row_Maybe`, `unify_presence` in the old code | the `Maybe` entry's presence variable binds only to a presence: `Unit`, or another presence variable; the Rocq `rsat` for `row_Maybe` (`P = Bool \/ sat D k T`) is the one `rsat_b` states |
| `Tgt::None` (`plain.rs`) | none | "no variable": a store that agrees with another on every binding, for `lemma_fin_bind` |
| `Store::wf`, `limit` | `supp_ok` (`Calculus/Defs.v`), loosely | the store's support is inside the variables handed out |
| `Table::reading_at`, `reading`, `holds`, `write_ensures` | none (store semantics) | specify the table, not the calculus |

### The audit of `UnifierMostGeneral` (D5, stage C1)

Statement A takes `UnifierMostGeneral` (`Completeness/UnifierSpec.v`) as a hypothesis, and the Verus
theorem for `Unifier::unify` is meant to restate it (ADR 0044, amendment 2026-12-11, stages V3
to V5). One row per premise and conclusion names the Verus spec function that states it today.
"none" means no spec function exists yet; the stage that adds it is in the last column. As
with every row of the table above, nothing machine-checks the correspondence, and the reviewer
reads both sides.

| `UnifierMostGeneral` part | Coq text (`Completeness/UnifierSpec.v`) | Verus spec fn today | Until |
| --- | --- | --- | --- |
| input shape: `pf`, `atT n`, `DOk D n` | `pf`, `atT` (`Completeness/Unifier/RecordRows.v`), `DOk` (`Inference/Sorts.v`) | `typ_below`, `rw_below`, `Store::wf` | nothing |
| the class of the inputs (amendment 2026-12-14, fourth part) | `UnifierMostGeneralOn C`; `UnifierMostGeneralCertain` at `verusClass` (`certainT`, `bindsTo`), `UnifierMostGeneralUncertain` at its complement | `mg_arm` (`xf_in`: `xf_t`, `xf_rw` of the two `full`s; or `res` of one side a variable and of the other neither it nor a record). `certainT` also excludes `typ_Grp` and `typ_Mu`; `xf_t` excludes `Rec` and admits `Variant` | done; `UnifierMostGeneralUncertain` is not covered (V3d) |
| premise 1, `KR D d_any Sg` | `KR` (`Inference/Sorts.v`): `kres`, `rkres` | `respects`: sorts (`sat_b`, `rsat_b`) and lacks (`rl`: syntactic, a row variable lacks nothing, as `rkok d_any` reads it) | nothing |
| `DsrtA D Sg` (row sorts `Any` or `Eq`, no `Numeric` or `Quot` atom sent to a record) | `DsrtA`, `DrowA`, `NNA` | none. As a premise it is not needed: `most_general` holds without it. As a conclusion (`PkgF`'s `DsrtA D' S2`) it is not restated: `carries` does not say it of `sg2` | open (conclusion half) |
| premise 2, `psA Sg Ti` | `psA`, `psAr` | `ps_a`, `psr_a`, `ps_args` (an index recursion over a function's arguments, `lemma_ps_func`); `prem_one` asks it of `full(s, t)` (V3c, first part), `lemma_prem_one_func` hands it to the parts (second part), asked by `mg_pre`, so by `most_general`; presences compared with `==`, not `teq` (the same on `Unit`, `Bool` and a variable) | done on `mg_arm` (V3d); the rest is the gap |
| premise 3, `ldT D Sg Ti` | `ldT`, `ldR` | `ld_t`, `ldr_d`, `rl_d` (`rlacksD`, the lack read from the store), `prem_one` asks it of `full(s, t)`, asked by `mg_pre`, so by `most_general`; `rwf` on row-variable images, with `rl` read as `rlacks` | done on `mg_arm` (V3d); the rest is the gap |
| premise 4, `af d_any Sg Ti` | `af`, `afr` | `af_t`, `afr_t` (`sat_b` at `Eq`), in `prem_one`, carried across a call by `lemma_prem_carry` (`lemma_sat_kall`: `sat_b` is invariant under `kall`), asked by `mg_pre` | done on `mg_arm` (V3d); the rest is the gap |
| premise 5, `RowsAgree Sg T1 T2` | `RowsAgree`, `AgT`, `AgL`, `rents` | `rows_agree`, `ag_n`, `ag_args`, `ag_l`, `ag_rows`, `rents` (depth-indexed `AgT`; the three Coq examples are `example_rows_agree_*`), `prem_pair` asks it of the two `full`s, asked by `mg_pre`. `example_rows_agree_not_through_binding` shows it does not pass from a variable to its binding. `ag_l` also asks a dead pair's flags to agree, which has no Coq twin: the calculus has no flags (see "As built, V3c, the mirror arm, and flags in `AgDead`") | done on `mg_arm` (V3d); the rest is the gap |
| premise 5b, `MeetsAgree D Sg T1 T2` (amendment 2026-12-14, second part) | `MeetsAgree`, `Meets`, `junction`, `covered`, `rtail`, `rless`, `rdrop`, `rkeep` | `meets_agree`, `meets_ag`, `meets`, `meets_eq`, `meets_from`, `meet_part`, `row_part`, `junction`, `covered`, `row_tail`, `rw_less`, `rw_drop`, `rw_keep`; `mg_pre` asks it of the two `full`s with the store's lacks. `meet_part` also pairs flags and enters variants, which the calculus does not have (see "As built, V3c, entries that meet through a variable agree") | done on `mg_arm` (V3d); the rest is the gap |
| premise `nodupT T1`, `nodupT T2` (added 2026-12-12) | `nodupT`, `nodupR`, `spine` | `rows_nodup`, `nodup_fields`, `spine` (`no_duplicates` at each record), asked by `mg_pre` | done on `mg_arm` (V3d); the rest is the gap |
| (no Coq premise) the flag discipline `fd`: flag variables and type variables are disjoint | none: the calculus has no method flags | `flag_disc` (`fd_t`, `fd_rw`, `fd_flag` of `full(s, a)` and `full(s, b)`, over a set `fs` of flag variables), carried by `fd_carries` inside `carries`; the checker meets it (see "As built, V3c, the flag discipline"); asked by `mg_pre` | done on `mg_arm` (V3d); the rest is the gap |
| premise 6, `teqD d_any (apT Sg T1) (apT Sg T2)` | `teqD` (`Calculus/Defs.v`) | `unifies` (`kall`), which reads a `Maybe` as `req_pre`, `req_abs`, `req_absf`, `req_swap_em` and `req_swap_mm` do (`lemma_kr_all_pre`, `_abs`, `_absf`, `_swap_em`, `_swap_mm`), with `d_any`'s lacks (a row variable lacks nothing) and presences compared with `==` | done on `mg_arm` (V3d); the rest is the gap |
| success: `Stable (unify_tD f ... = Some (s, D', n'))` | `Stable` (`Completeness/Core/Fuel.v`) | `r.plain && !r.refuted`, no escape; `plain_on_fragment` (V4i): under `respects`, `unifies` and `in_fragment`, a run with no `Gap` among `Limit`, `Cycle`, `Ordered`, `Maybe`, `Mirror`, `Open` is plain | `Maybe`, `Mirror`, `Open` emptied (V3c, V4b, "Open for V4"); `Open` lost `bind_var` (V4j) |
| (no Coq premise) the fragment of statement A's inputs | the paper's restriction to non-recursive types, no receivers, no `Appendable`; kinds read as sorts, so `Ordered` is `Any` and `Quot` beats `Literal` (V4e) | `in_fragment`, `frag_store`, `no_rec`, `Kinds::fragment`, `Kinds::fits`. The checker types a list as a recursive type, so `no_rec` leaves out list programs, which `plain e` keeps (V3d) | the final lemma assumes it of the first store and pair; every plain step keeps it (V4i), so no later step leaves it |
| conclusion 1, the re-choice `Sg'` at atoms dead-only in both inputs (amendment 2026-12-14), with `teqD` images | `ReChoice`, `occT`, `deadT`, `deadOnly` | `re_at`, `same_at`, `occ_t`, `occ_args`, `occ_rw`, `dead_t`, `dead_rw`, `dead_only`, `re_free`, `re_bound`, `re_at_s`, `re_choice` (of the two `full`s), in `mg_step` as `exists sg1`: at every atom `sg1` gives `sg`'s type and row images, or the atom stands in `full(s, a)` or `full(s, b)` and every occurrence, as a type or a row variable, is inside a field `sg` reads absent, or (Verus only, amendment 2026-12-14, third part) the atom is bound in the store and `sg1` reads it as its binding's reading, which has such an atom; and `kall` of the images under `sg1` and `sg`. Same atoms as Coq, except that `occ_t` and `dead_t` also walk a method flag (the calculus has none) and neither enters a recursive type (outside the fragment). Every arm closes with `sg1 = sg`. `lemma_dead_frame`, `lemma_re_keeps_parts_dead` and `lemma_re_keeps_seq` give the frame and the composition of re-choices for any images (see "As built, V3c, the re-choice widened to dead-only atoms") | done on `mg_arm` (V3d); the rest is the gap |
| conclusion 2, `kres D D'`, `rkres D D'` | `PkgE` | `good` (`sorts_ok`, `binds_sorted`) | nothing |
| conclusion 3, `KR D' d_any S2`, `Sg'` factors through `s` | `PkgD` (of `Sg'`) | `agree(sg1, sg2, ..)` and `respects(sg2, s)` in `mg_step`, `lemma_factors`, per variable; `lemma_apply_full` (a respecting `sg` makes `t` and `full(s, t)` equal up to `req`, under `ps_a` and `flags_leaf` of the reading) and `lemma_carries_bind` (step 2's bind case) | done on `mg_arm` (V3d); the rest is the gap |
| conclusion 4, the images of the old atoms meet premises 2 to 4 at `S2` and `D'` | `PkgE` (`ldT`, `ldR`), `PkgF` (`af`, `afr`, `DsrtA`), `PkgD` (`psA`, `psAr`) | `carries` (`psA`, `ldT`, `af` and the lacks, of the old variables `s` leaves free), used by `lemma_prem_carry` to move premises 2 to 4 to the next sub-call, and composed by `lemma_carries_trans`; a conclusion of `unify_plain` through `mg_step` (`most_general`), except `DsrtA` (row above). `flags_leaf` of what an old variable reads as is not carried by a call without the flag discipline (`example_flag_bound_off_leaf`); `carries` carries the discipline (`fd_carries`), which gives it (`lemma_fd_carries_flags_leaf`) | done on `mg_arm` (V3d); the rest is the gap |

The premises `DOk D n` and `DsrtA D Sg` are not in the amendment's list of six; they are the
environment conditions `unify_tD_complete_full` has (`DOk`, `DrowW`) and `PkgF` carries
(`DsrtA`). Premise 5 is the Coq text that `differential/rowfuzz -agree` tests: `hco` without its
scalar-clash disjunct.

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
| Pairs 2 and 3, `bind_row_blocks_absent_tail` and `bind_prop_blocks_absent` (an occurs check that counts an occurrence behind an absent entry; Rocq states them as `OccT`/`OccR`, "every variable with an occurrence also has one under a present entry") | Not hypotheses. The verified walks (`occurs_plain` and `occurs_row_plain`) visit the field of every entry whatever its presence. An occurrence behind an absent entry is a hit, and the pair escapes to the old code, which ties the knot. It costs the verified path some inputs and costs the theorem nothing. |
| Pair 1, `SideOk` (the front entry's rest and the other row end in the same row variable, which the guard refuses) and pair 4, `FieldAgree` (two entries of one label, both of open presence, whose fields cannot be equal: `must_be_absent`) | Branch conditions, not hypotheses. The verified code evaluates the old code's own tests (`same tail variable`, `must_be_absent`) on the current store at each call, and escapes when one fires. The theorem is about calls that stayed, so no `SideOk` or `FieldAgree` has to be re-established step by step, which is the part Rocq could not do. |
| `fld`'s first half (`af`: the field of an entry made absent has sort `Eq`, so the fresh field variable of a row variable passes `rsat`) | Vacuous still. P5c took row variables with kinds, but only against rows with no entry of uncertain presence, and `surface`, which grows a row variable into a fresh entry, still escapes for a row variable with kinds. It becomes an obligation when `surface` takes one. |
| `PkgB`, `na`, obstructions 1 and 3 (the package cannot carry the occurrence predicates for fresh atoms; `nfR` keeps a syntactic `Bool`) | Not needed. The store has no `na`. A presence is whatever `bound` says, and the reading `rd` of a row drops an entry whose presence is bound to `ABSENT`, as `Unifier::resolved_row` and `Unifier::peel` do. |
| Obstruction 4, `reqD` (plain `req` is not preserved when `nfR` drops an absent entry whose rest does not lack the label syntactically) | The code already follows option C of 7.8o: it drops an absent entry by the resolved presence alone, with no lacks test, so the proof states what the code does. The calculus's `req_abs` drops an entry only when its rest lacks the label. P4b closes the gap with a store invariant `absent_lacks`: every entry whose presence is bound to `ABSENT` has a rest that lacks its label (a closed row without it, or a row variable whose lacks set holds it). The code binds `ABSENT` in three places (`surface` returning none on a closed row, `settle_absent` after `row_lacks` has checked both rests (verified as of P4b3, as soundness only), and the `(Empty, Maybe)` arm, which unifies the rest with `Empty` straight after), and P4b proves the invariant at each. If the third arm does not hold the invariant between its two steps, P4b verifies the two steps as one. |
| The induction measure at an absent front (`(rsz, cnt)` does not decrease because the front has size 0 and `cnt` counts present entries) | No measure. The verified recursion is on `fuel`, which every call spends, and a call that runs out escapes whole. Soundness and most-generality are partial correctness of the calls that stayed, so they need no decreasing measure on the rows. A measure is needed only to prove that the verified path does not run out of fuel on a well-sized input; that is a performance claim, outside P4b. |

What P4b adds to `plain.rs`, in order: `bound_row` and `extends` over row bindings; the row
reading `rd` with the dropping of absent entries; `eqv_rw` and `reads_rw` on `Maybe` and on a row
variable's binding; the occurrence walk over rows; `unify_row`'s arms for `Maybe` against an
entry, against `Empty` and against a row variable (`surface` for an entry is built, see ADR 0044
"As built, P6b"; for a `Maybe` it is not); and `unify_presence` through the presence variable's
binding.

P4a2 built the first half of what P4a stopped short of: row variables, `bind_row`, the row
occurs check and the row substitution. P4a3 built lacks sets, P4a4 method flags and variants, and
P6b `surface`, label reordering and the soundness claim up to `req`; most-general and failure
claims up to `req`, including the ids `surface` takes, came after (see ADR 0044, "As built,
P6b" and "Most general and refuted up to `req`").
