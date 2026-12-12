# ADR 0044 — Verify the real checker with Aeneas, starting with the unifier

- Status: accepted (2026-11-30). Step 2 is gated on the spike's go criteria.
- Amends: [ADR 0037](0037-the-proofs-cover-the-whole-language.md) decision 6
  (the Rust checker is tied to the proofs by testing). Once step 2 lands, the
  unifier is tied by proof.
- Brief: [docs/ideas/aeneas-verified-unifier.md](../ideas/aeneas-verified-unifier.md)

## Context

The proofs cover a hand-written Rocq model of Algorithm W, not the shipped Rust
checker. The two are tied by a differential over about 50,000 programs and by a
nightly fuzz. Semantic fixes land twice: since 2026-11-01, 14 of the 68 commits
that touched `infer.rs` also changed `proofs/`. Aeneas, with its frontend
Charon, translates safe Rust into a functional model a proof assistant can reason
about. The owner wants the theorems to be about the code that ships.

## Decision

1. **Backend: Rocq.** The calculus, Ott and metalib stay where they are, and the
   declarative rules are stated once. If only the Lean backend works, this plan
   stops there and the owner decides separately whether to port the calculus.
2. **Order: spike, then the unifier, then reconsider the whole engine.**
   - The spike has four go criteria (the brief lists them). If any fails, the
     fallback is to mirror W in Rust and fuzz at the unifier level.
   - The verified boundary is the substitution store and the unifier, including
     sort and lacks propagation and `drop_abs`.
   - Generalization, instantiation, held equations, flows and recursive groups
     stay outside it until the unifier is done and its maintenance cost is
     measured.
3. **Representation: an internal arena.** Inside the core, types live in an
   arena and are addressed by `u32` ids. Type variables index a `Vec`, labels
   are interned, caches are explicit `&mut`, and there is no `Rc` or `RefCell`.
   The public `ty::Ty` and `Row` do not change, and the core converts at its
   boundary, so mono, MIR and the wasm32 build are untouched.
4. **Errors as data.** The core returns `Result<_, UnifyError>` with
   id-carrying variants. The Rust shell maps ids to spans and writes the
   messages. Errors still come only from the checker, and every diagnostic still
   carries a span. Diagnostic snapshot tests must not change.
5. **Termination by fuel.** The core's existing budgets become explicit fuel,
   which matches Aeneas's Rocq backend and W's `Stable` reading.
6. **Proof gate.** Once the verified module lands, it joins ADR 0037's gate list.
   The `no-semantics-change` waiver no longer applies to it, because a
   performance-only change there needs a proof repair.
7. **Toolchain.** Charon runs on a pinned nightly compiler in a CI job only. The
   checker still builds on stable and for `wasm32-unknown-unknown`. The generated
   `.v` files are committed and diffed.
8. **Phase 7 continues.** Its statement A stands. The completeness work on the
   Rocq W's absent-field unifier (7.8m–o) is paused, because step 2 re-proves
   that unifier against the real code. Closed theorems that need no absent
   entries go on.

## Consequences

- The most change-heavy part of the checker gets theorems about the code that
  ships.
- Edits to the verified core, performance-only ones included, need proof
  repair. That cost is accepted and is measured by the spike's fourth criterion.
- The Rocq W remains the model for the rest of inference until the whole-engine
  step is decided.
- Aeneas is research software, so its version is pinned and updated
  deliberately.

## Amendment 2026-12-01: Verus

Status: accepted by the owner, 2026-12-01. This amendment supersedes decisions 1, 5, 7 and the
Aeneas clauses of 2 above. The text above is the record of the original decision and is kept
as written.

### Decision

**Verus verifies goat's real unifier. The Aeneas to Rocq path is retired.** The spike ran both
tools on one crate (`goat_unify`, issues #743, #745, #746) and the owner chose Verus after the
head-to-head below. The fallback in the spike's go criteria (mirror W in Rust and fuzz it,
issue #761) is closed unneeded.

The cost the owner accepted: the calculus stays in Rocq, but the rules the Rust proofs target
are restated in Verus, and nothing machine-checks that restatement against Rocq. Decision D5
below says how a human audits it.

### Head-to-head

| Measure | Verus (inline in `unify/src/lib.rs`) | Aeneas to Rocq |
| --- | --- | --- |
| S3 soundness of the base-and-function fragment (#776, #777) | about 630 added lines, about 1 session | about 570 proof lines plus about 175 lines of plumbing, about 1 session |
| What the proof covers beyond soundness | memory safety, overflow, termination and `wf` for the whole crate | the fragment's soundness only; rows lie outside the proof |
| Churn E1, path compression (#784) | +477 / -11 spec and proof lines, about 3 min | +220 / -149 hand-proof lines, about 12 min, about 25 compile iterations |
| Churn E2, label-ordered rows (#784) | +256 / -19 lines proving bounds, termination and `wf` of the new code | 0 proof lines, but 6 constructs rejected, so the Rust was bent (no early `return` in loops, no `is_none`, `err`, `is_empty`, `&mut [T]`) |
| Tool friction | none beyond writing the proofs | 8 or more scripted fixups, 4 Aeneas-only clippy allows, a patched `Primitives.v` with axioms left over |
| Speed (#784 benchmark, Apple M1 Pro) | 1000 reversed fields: 0.44 ms against the checker's 78 ms | same code |
| Inline cost | `vstd` plus 7 crates; clean dev build 0.3 s to 10 s; wasm32 build unchanged | a pinned nightly, Charon built from source, generated `.v` committed |

Both tools proved the fragment in about one session, so the choice turned on churn and
friction, where Verus proved more code with fewer workarounds.

### Decisions restated for Verus

- **D1. Separate crate.** `unify/` (`goat_unify`) holds the unifier, with specs and proofs
  inline in `verus!` in `unify/src/lib.rs`. A normal stable build erases them, so the crate
  still builds for `wasm32-unknown-unknown`.
- **D2. Proofs claim error-free calls.** A theorem says what holds on `Ok`. Error values carry
  no soundness claim beyond `wf` and `extends`.
- **D3. Trail store.** Bindings live in a store with a trail: each write takes the next
  position and nothing is deleted, so the store can be read as it stood at an earlier mark.
  The store has no rollback. The checker's held-equation decision (ADR 0033, 2026-12-11
  amendment) tries a run on a unifier holding only the slice it can reach instead. The `wf`
  invariant ties each binding to its trail entry, which makes `resolve` terminate.
- **D4. Outside the first theorems.** Knots (`mu`), receivers and methods are in the code and
  keep `wf`, but the first soundness theorems cover the base-and-function fragment only.
  Rows are verified for bounds, termination and `wf`, not yet for soundness.
- **D5. Targets and the audit.** The targets are soundness against `teq`/`req` and
  `sat`/`kres`, and most-general results. The Verus spec functions restate those rules, so
  each one MUST be audited against the Rocq calculus. The audit is a correspondence table in
  `proofs/verus/README.md` (section "Relation to the Rocq calculus") that maps each Verus spec
  function to the Ott rule or `GoatDefs.v` definition it restates. A PR that changes a spec
  function in `unify/src/*.rs`, or the matching rule in `proofs/goat.ott` or
  `proofs/GoatDefs.v`, MUST update the table in the same PR, and the reviewer checks the two
  sides against each other:

  | Verus spec fn (`unify/src/plain.rs`; see `proofs/verus/README.md` for the current table) | Rocq source | Notes |
  | --- | --- | --- |
  | `teq` | `teq_int`, `teq_float`, `teq_bool`, `teq_string`, `teq_arrow` in `proofs/goat.ott` | one-argument arrows; reflexivity on variables; `teq_sym` and `teq_trans` are lemmas here |
  | `sat_b`, `rsat_b`, `ssat`, `rssat`, `finer` | `sat`, `rsat`, `finer` in `proofs/GoatDefs.v` | all five sorts; a variable satisfies the sorts its own is finer than (`sg.tsort` for a substitution's image, the store's sort for a read type). Appendable and Ordered have no sort and read as Any (P5) |
  | `den`, `teq_at` | none (a reading of the arena as a `Ty`) | the bridge from nodes to the calculus; audit by reading |
  | `resolve_spec` | none (store semantics) | specifies the code, not the calculus |

  Rules for rows, `req`, `kres` and `mu` join the table as their theorems land.
- **D6. One pins file.** `proofs/verus/PINS` holds the Verus release, its sha256 per platform
  and its rustc. Only a PR bumps it.
- **D7. Gate.** A PR that touches `unify/**` requires Verus to pass. The `no-semantics-change`
  waiver does not apply to `unify/**`, because a performance edit there still needs a proof
  repair (E1 and E2 above measured it). Wiring this check into CI is a follow-up; until then
  the PR author runs `proofs/verus/run.sh` and reports the count.
- **D8. Phase 7.** The pause on the completeness work for the Rocq W's absent-field unifier
  (decision 8 above) is superseded by priority P4 of the verified-unifier plan: Phase 7's
  `psA` line is not the target for the real unifier, and Verus proofs against the real code
  replace it.

### Revised estimates

The brief estimated step 2 (B) at 25 to 40 sessions. The spike measured the first fragment at
about 1 session in each tool, against the brief's "2 sessions or fewer". With that ratio the
estimate for B drops, and the P phases (sorts, rows with soundness, `drop_abs`, the shell) are
about 1 session for the first fragment each, with row and sort soundness expected to cost
more per phase than the base fragment. These are estimates, to be replaced by measurement as
each phase lands.

### Removed

`scripts/aeneas-*.sh`, `proofs/aeneas/`, the `/aeneas-toolchain/` gitignore entries and the
Aeneas paragraph of `CLAUDE.md`. In `unify/`, the `cfg(charon)` derives, the crate-level
clippy allows for Aeneas's missing models (`len_zero`, `redundant_pattern_matching`,
`manual_ok_err`, `ptr_arg`, `question_mark`) and the `charon` check-cfg are gone; the code now
uses `?`, `is_none`, `is_empty`, `Result::err`, `&[Field]` and `panic!`-style assertion in
`check_room`, all of which Verus accepts. Git history holds the Aeneas artifacts.

### As built, P2 (plain soundness)

- **The toy arena is retired.** `unify/src/lib.rs` held the spike's arena unifier and the
  only soundness theorem; `unify/src/plain.rs` now proves the same fragment (variables,
  constructors, functions) over the real `Store` and the real `Ty`, and the spike, its tests and
  its benchmark are gone.
- **Shape.** `Unifier::unify_ty` calls `plain::unify_plain`, a verified recursive function that
  takes the store by `&mut` and the rest of the unifier through a trait (`Outside`). A pair
  outside the fragment (a record, variant or recursive type; a variable with kinds; an occurs
  hit; a receiver being defined; recursion deeper than 256) goes to `Unifier::unify_node`, the
  old `unify_ty` body, whole and before any change, so the old code decides it as it did. This
  is the "split it so the plain path is verified" option of the ticket, and it keeps
  `checker/tests/equivalence.rs` unchanged.
- **Theorem.** On a call in which no pair escaped and no failure was raised, the final
  substitution makes the inputs read the same to every depth (`sound`), the substitution only
  grew, no kind changed, and every variable bound had sort `Any`. It does not say the types are
  finite: that needs the occurs check verified.
- **Trusted.** `Outside`'s implementation and the old code behind `escape` are assumed only to
  keep the store well formed; the entry preconditions on the checker's writes are the caller's.
  The list is in `proofs/verus/README.md`.
- **Direct writes are gone.** `Unifier` derefs to `Store` read-only; the checker writes through
  `Store`'s verified operations, so `wf` cannot be bypassed.
- **Arrows.** `Func` keeps several arguments in code and map; `curry` states the correspondence
  to Rocq's one-argument `typ_Arrow` once. A nullary function reads as an arrow from `Unit`,
  which the calculus has no rule for.

### As built, P3 (most general, finite)

- **Most general.** For a call that stayed in the fragment, every substitution that extends the
  old store and makes the two types the same also extends the final store (`respects`), so it
  factors through the result (`lemma_factors`). A call that raised a clash or an arity failure
  (`Run::refuted`) proves that no such substitution exists.
- **The occurs check is verified.** `occurs_plain` replaces `Outside::occurs` on the plain path.
  It answers "hit" for anything it cannot decide (a record, variant or recursive type, more than
  `OCCURS_WORK` nodes, deeper than `OCCURS_DEPTH`), and a pair it will not decide goes to the old
  code whole, which also looks inside records. `OCCURS_WORK` and `OCCURS_DEPTH` exceed the
  unfolding budget, which a unit test pins, so the walk finishes on every type the budget lets
  through. `Unifier::occurs_deep` remains for the old code.
- **Finiteness.** `fin(old)` and a plain call give `fin(final)`, and the caveat that a
  never-ending chain reads as anything is gone for a finite store. `fin` at the start of a
  top-level unification is a trusted invariant of the old code (listed in
  `proofs/verus/README.md`); the claims other than finiteness do not depend on it.
- **Nullary functions.** Still read as an arrow from `Unit` (`curry`), in the correspondence
  table.

### As built, P4a (closed records)

- **Scope.** The first slice of P4. Two records whose rows are closed (`Row::Extend` ending in
  `Row::Empty`), have the same labels in the same order, and whose method flags are the same
  constant, unify field against field inside `unify_plain` (`unify_rows`). Everything else about
  rows still goes to the old code whole: a row variable, an entry of uncertain presence
  (`Row::Maybe`), labels that differ or come in another order, a variant, a recursive type.
  Row variables with their binding, occurs check and lacks sets are the rest of what the ticket
  calls rows with tails, and are the next slice; `Maybe` and presence are P4b.
- **Theorems.** The P2 and P3 statements hold unchanged for a call that met records: soundness
  (`eqv_rw` extends `eqv`), most-general (`unifies_rw` extends `unifies`), the failure direction
  (`refuted`, now also when a field clashes), and finiteness (`reads_rw`, `occ_rw`). `eqv` is
  a sufficient condition for the calculus's `req`: it uses `req_head` and never `req_swap`, so it
  holds of fewer pairs than `req`, and the most-general claim is about substitutions that equate
  the records label by label in the order written.
- **Occurs check.** `occurs_plain` walks the fields of a closed record. A record with a row
  variable or a `Maybe` entry is a hit, so a variable never binds to a type that holds an open
  record, as before.
- **Method flags.** `Typ` erases them (this ADR's D5 table, `typ_of`). `same_shape` admits a pair
  only when each pair of flags is `PLAIN` and `PLAIN` or `METHOD` and `METHOD`, for which the old
  `unify_method` is a no-op, and any other pair of flags goes to the old code. That equivalence is
  not proved; the equivalence gate covers it. It is in the README's table of trusted assumptions.
- **Trusted, new.** `same_label` (`String ==`, `external_body`) and the two `Outside` hooks that
  carry the element note of a failed field (`entry_start`, `entry_done`; they take no store).
- **Superseded in part by P4a2.** The row-variable half of the scope and the occurs-check
  paragraph above no longer hold: see the next section.
- **P4b design.** The README section "P4b design: absent entries" settles the open items of Phase
  7's stages 7.8m to 7.8o for the Verus kernel: occurrence checks walk every entry and escape on a
  hit instead of becoming hypotheses, the old code's own guards become branch conditions, absent
  entries are read as dropped by the resolved presence as the code does, backed by a store
  invariant that the rest lacks the label, and the induction is on fuel, so no row measure is
  needed.

### As built, P4a2 (row variables; reordering not yet)

- **Scope.** Records whose rows end in a row variable, and `bind_row`, inside `unify_plain`.
  `unify_rows` now walks two rows as the old `unify_row` does, following bound row variables
  (`row_head`), binding an unconstrained row variable (no kinds, no lacks set) to the other row
  after the budget and the verified row occurs check, and unifying entries of the same label field
  against field. It no longer checks the shape of the whole pair first. A pair of entries it cannot
  take (an entry of uncertain presence, labels that differ, a closed end against an entry, method
  flags that are not the same constant, a row variable with kinds or lacks, an occurs hit, or a
  walk past `ROW_SPINE` entries) goes to `Unifier::unify_row` from that pair on, through a new
  `Outside::escape_row`; the entries before it stay unified by the plain code.
- **Not built.** `surface`, label reordering (`req_swap`) and the fresh ids `surface` takes; with
  them `good` widening to allow fresh unbound ids, and `eqv_rw` and the most-general and failure
  claims becoming statements up to `req`. Two labels that differ escape at that entry, so the
  claims stay about the relation "the same type with the labels in the order written", as in P4a.
  Lacks sets are not modelled: a row variable that has one escapes. `surface` gives every variable
  it grows a lacks set, so open records that went through `surface` keep escaping until lacks are
  modelled (built in P4a3, below).
- **Statement changes.** `Subst` is a pair of maps (type variables to types, row variables to
  rows) and `respects` extends both of the store's substitutions. `eqv_rw` and `reads_rw` read rows
  through `rres`, the row twin of `res`; each entry now takes a level, like a constructor, because
  the rest of a bound row is no longer a subterm of the row, so the recursion needs the level to
  decrease (`sound` is for every level, so nothing is lost). `occ_rw` and `shape_rw` are gone;
  the occurs check targets a type variable or a row variable (`Tgt`) and `lemma_fin_bind` covers
  both kinds of bind, so `fin` survives `bind_row`. `good` also keeps `row_kinds` and `lacks`, and
  `binds_only_any` also covers row variables.
- **Trusted, new.** `copy_row` (`external_body`, the twin of `copy_ty`), `Outside::within_row_budget`
  and `Outside::escape_row` (the second leaves the store well formed, as `escape` does), and
  `Store::now` over the row substitution, the row kinds and the lacks table, which the checker's
  `view_now` already restores.
- **Lesson for the next slice.** A loop over a row with `decreases rw_of(*cur)` fails to verify
  unless some spec function that recurses on `Rw` is in scope of the loop body; `occurs_row_plain`
  mentions `leaf_free_rw` for that reason.

### As built, P4a3 (lacks sets; `surface`, reordering and `req` not yet)

- **Scope.** A row variable with a lacks set is bound inside `unify_plain`, as `Unifier::unify_row`
  binds it: `lack_tail` walks the row it meets, `pass_lacks` gives the unbound row variable that
  ends the row the labels the bound variable lacks (the old `Unifier::lack`), and the bind,
  budget and occurs check are as in P4a2. A label the variable lacks on the row, an entry of
  uncertain presence, or a spent walk budget escapes before anything is written, so the old code
  raises `HiddenLabel` as before. A row variable with kinds still escapes.
- **Statement changes.** `respects` has a third clause (`rl`): a substitution gives each lacking
  row variable a row without those labels. `good` says lacks sets only grow (`lacks_grow`) where
  it said they did not change, and `binds_only_any` no longer asks a bound row variable to have no
  lacks. `Tgt::None` lets `lemma_fin_bind` say a store that changes only lacks keeps every type
  finite. New trusted code: `merge_labels` and `has_label` (`BTreeSet<String>` operations, in the
  README's table). Not stated: that the bound row lacks the bound variable's labels as a fact about
  the final store; it does not compose, and P4b's `absent_lacks` invariant is where it belongs.
- **Not built, and what blocks it.** `surface` and label reordering, the fresh ids `surface` takes
  (`good` widened to allow ids above the old limit that are fresh and unbound), and `eqv_rw` and
  the most-general and failure claims stated up to `req`. Method flags block the coverage these
  were meant to buy. `surface` gives each entry it grows a fresh flag variable, and `Typ` erases
  flags, so a grown entry meeting a written one has a flag variable against `PLAIN` or `METHOD`:
  `unify_rows` sends that pair to the old code, as it sends any flag that is not the same
  constant. On the equivalence corpus, flags are 70 of the 136 row escapes and a differing label
  is 47. A flag variable's binding is invisible to `Typ`, so the most-general claim, which says a
  substitution that unifies the types respects the final store, cannot hold of a store that
  binds one. DECISION NEEDED: model the flag in `Rw::Ext` (an `unify_method` step in
  `unify_rows` with its own failure, and `apply_rw`, `eqv_rw` and `reads_rw` reading it), then
  `surface`, then `req`. The first is a change of every `Rw::Ext` pattern in `store.rs` and
  `plain.rs`.
- **Measured** (debug build, the equivalence corpus, `checker/tests/plain_coverage.rs`, which
  prints the numbers; the counters are in `unify/src/stats.rs`): 563 record pairs reached
  `unify_rows`, 24 stayed plain before and after P4a3. Most pairs leave through a field, not a
  row: 2103 escapes of a variant or recursive type, 998 of a type variable with kinds or an occurs
  hit, 233 under a receiver definition. Of the 136 escapes of a row pair, P4a3 removes 2 (the
  7 pairs with a constrained row variable became 5).

### As built, P4a4 (method flags and variants; `surface`, reordering and `req` not yet)

- **Slices now follow traffic.** The coverage counters (`unify/src/stats.rs`,
  `checker/tests/plain_coverage.rs`) are split so the next slice is chosen by data: a variant
  head is counted apart from a recursive type, and a type variable with kinds apart from an
  occurs hit.
- **Method flags are in the model.** `Rw::Ext` carries the flag as a type after the field, and
  `eqv_rw`, `reads_rw`, `apply_rw`, `leaf_free_rw`, `rw_below`, `rl` and the occurs check read it.
  A flag is a type, so a flag variable is an ordinary type variable and `Subst` has no new
  component; this settles the P4a3 DECISION NEEDED. `unify_flag` is `Unifier::unify_method` for
  a variable against a variable or a constant (bound as `unify_method` binds, first side's
  variable, no budget, binding not noted), two equal heads, and two different constants (a
  `MethodFlag` failure through `Outside::method_flag`, `refuted`). A flag it cannot settle (not
  a leaf, a variable with kinds, an occurs hit) leaves the store as it was and the entry goes to
  the old code whole.
- **Variants are in the fragment.** The old `unify_node` sends a variant pair to the same
  `unify_row` as a record pair, so a variant is a record in `eqv`, `reads`, `apply`, `leaf_free`
  and the occurs check, and `unify_rows` takes `variant: bool` only to hand the right row kind to
  `Outside::escape_row`. Only a recursive type is `outside` now. Variant against record is a
  clash, as before.
- **Theorem statements.** Unchanged in form. `unifies_rw` now includes the flags, so a
  substitution that unifies two records makes their flags the same too.
- **Trusted.** `Outside::method_flag` is added (leaves the store as it was). The README's entry
  "method flags of equal constants" is gone: the flag step is verified.
- **Measured** (debug build, the equivalence corpus, `plain_coverage`). Record pairs that
  reached `unify_rows` and stayed plain, and the escapes by reason:

  | | P4a3 | P4a4 |
  | --- | --- | --- |
  | row pairs reaching `unify_rows` (records; P4a4 also counts variants) | 563 | 1124 |
  | of which wholly plain | 24 | 118 |
  | escape, variant head | 624 | 6 |
  | escape, recursive-type head | 1479 | 1479 |
  | escape, type variable with kinds | 897 | 897 |
  | escape, type variable occurs hit | 101 | 93 |
  | escape, receiver definition | 233 | 233 |
  | row escape, method flags | 70 | 0 |
  | row escape, labels differ | 47 | 108 |
  | row escape, row variable occurs hit | 1 | 89 |
  | row escape, row variable constrained | 5 | 8 |
  | row escape, presence | 10 | 10 |

  The row counts grew because variant rows now reach `unify_rows`; most of the new row escapes
  are a variant row (a list's tag set) meeting an open one.
- **Next, by escape count.** (1) recursive types, 1479: unfolding and knots, which a verified
  `assumed` set must cover. (2) kinds on a type variable, 897 (P5). (3) receiver definitions,
  233. (4) differing labels, 108, which is `surface`: it takes fresh ids (`good` widened to
  allow fresh unbound ids above the old limit) and reorders entries, so `eqv_rw` and the
  most-general and failure claims become statements up to `req_swap`. (5) a row variable that
  occurs in the row it meets, 89 (knot tying for variant rows). (6) presence, 10 (P4b).

### As built, P4r (recursive types; knots not yet)

- **Slices follow traffic.** P4a4's counters put recursive-type heads first, 1479 of the escapes
  on the equivalence corpus, so this slice takes them: a pair with a recursive head is unified in
  `unify_plain` and no longer escapes.
- **What is in the fragment.** A recursive head against a constructor or another recursive head
  is unfolded (`Ty::unfold_head`) and the unfolded pair unified, with the old assumed-pair set
  (`Unifier::assumed`) breaking the cycle exactly as `unify_node` does: the same type, a full set
  (`too_complex`), a pair already there (taken as equal), a new pair (budget, unfold, recurse).
  The decisions and their order are the old code's. A variable against a recursive type is the
  ordinary bind, whose occurs check (`occurs_plain`) now walks the recursive type's body and
  hits where `occurs_deep` does; a hit is a knot to tie and goes to the old code.
- **Statement changes.** `eqv` has an arm for a recursive head (neither head an unbound
  variable): both sides unfolded to their constructors (`open_head`, which mirrors
  `unfold_head`), compared one level down. `sound` is therefore equality of the infinite
  unfoldings. A call's soundness claim is now `gives(final, e0, e1, a, b)`: relative to the
  assumed pairs `e0` it started with, in every store that extends its final one, and it also
  says the pairs it added (`e1`) hold. `lemma_rec_levels` is the induction that closes a new
  pair. `unify_plain` and `unify_rows` thread the set through every step. With `e0` empty,
  which is how `Unifier::unify` starts, `gives` is `sound`.
- **Restricted to runs without a recursive type.** `Run::unclaimed` is true when a recursive pair was
  unfolded or met again, or an entry of uncertain presence was unified (P4b). The most-general and
  refutation claims are stated for `plain && !unclaimed` only, since `apply` treats a recursive type as a constant and unfolding does not;
  `lemma_finite_unifier`'s `teq` of the two readings needs both readings `rec_free`. Soundness
  (`gives`), `good`, `fin`, `wf` and `now` hold of every plain run.
- **Trusted.** `Outside::assume` and the ghost `Outside::assumed` (the unifier's set, read and
  extended as the trait says), and `unfold_head`, an `external_body` function that returns
  `open_head` of its argument; `subst_ty` restates `Ty::substituted` by hand (README, D5 table).
- **Rocq correspondence, stated.** `sound` is equality of the unfoldings to every depth; Rocq's
  `unroll_eq n` is a finite derivation of equality up to `n` unfoldings, with no coinduction
  rule, so it implies `sound` (argued, not proved) and `sound` is larger. Types that need an
  assumed pair to be equated, such as `μa. Int -> a` and `μb. Int -> Int -> b`, are `sound` and
  have no `unroll_eq` derivation. That gap is the incompleteness of Coq W on recursive types
  (issue 606), seen from the other side.
- **Measured** (debug build, the equivalence corpus, `plain_coverage`):

  | | P4a4 | P4r |
  | --- | --- | --- |
  | record and variant pairs reaching `unify_rows` | 1124 | 1124 |
  | of which wholly plain | 118 | 928 |
  | escape, recursive-type head | 1479 | 19 |
  | escape, type variable with kinds | 897 | 897 |
  | escape, receiver definition | 233 | 233 |
  | row escape, labels differ | 108 | 108 |
  | escape, type variable occurs hit | 93 | 5 |
  | row escape, row variable occurs hit | 89 | 0 |
  | row escape, presence | 10 | 10 |
  | row escape, row variable constrained | 8 | 8 |
  | escape, variant head | 6 | 0 |

  The occurs-hit escapes fell with the recursive heads: most hit because the occurs check met a
  recursive type, which it now walks.
- **Next, by escape count.** (1) kinds on a type variable, 897 (P5). (2) receiver definitions,
  233. (3) differing labels, 108 (`surface`, reordering). (4) the 19 recursive-head and 5 occurs-hit
  escapes that remain, 24, not yet classified (knots to tie, P6, are the likely cause). (5) presence, 10 (P4b). (6) a row variable with
  kinds or lacks the plain code cannot bind, 8.

### As built, P5 (sorts: a type variable with kinds)

- **Slices follow traffic.** The P4r counters put kinds on a type variable first, 897 of the
  escapes on the equivalence corpus, so this slice takes them. Nearly all are a variable with
  kinds meeting a constructor with no parts (a numeral against `Int` or `Float`, `==` against a
  scalar) or another variable; those two cases are in the fragment now.
- **What is in the fragment.** `push_kinds` (the kinds step of a bind) takes the variable's
  kinds out and, when it meets another variable, gives that variable the union of both sets;
  `unify_plain` then binds as before. The pair escapes, with nothing written, when the type is a
  function, record, variant or recursive type, when a kind rejects the constructor, or when the
  union conflicts or has no sort finer than both (`Literal` with `Quot`). The decisions and their
  order are the old code's (the budget, the occurs check, then the kinds).
- **Statement changes.** `Subst` carries the sorts of the variables its images mention, and
  `respects` adds `sorted_by`: each variable's image satisfies the store's sort for it
  (`sat_b`, `rsat_b`, which restate `sat` and `rsat`). `good` replaces "no kind changed" with "no
  unbound variable's sort got coarser" (`sorts_ok`) and `binds_only_any` with `binds_sorted`:
  each type variable bound reads as satisfying the sort it had (`ssat`, conservative: a record,
  variant, function or recursive type satisfies only `Any`). The most-general, refutation,
  soundness (`gives`) and finiteness claims keep their form; the proofs of the earlier steps
  needed only `lemma_good_of_plain` (a step that changes no kind and binds sort-`Any` variables
  is `good`) and `lemma_sorted_by_kinds` (`sorted_by` depends only on the kind tables).
- **Decision: `Appendable` and `Ordered` stay at sort `Any`** (README, D5 table). `GoatDefs.v`
  has no sort for either, so a Rocq counterpart would be a change to the calculus; the plain code
  checks them as the old code does (`Kinds::allows`, `Kinds::merge`) and escapes on a rejection,
  and a differential unit test runs every combination of the six kinds against each constructor
  and variable through both paths.
- **Trusted.** Nothing new: `Kinds::allows` and `Kinds::merge` are verified against `leaf_sat` and
  `finer`; that they mirror `Unifier::constrain_kind` and `add_kind` is covered by the unit tests
  and the equivalence gate, not by a proof.
- **Not done.** A kinded variable against a type with parts needs the push into its fields
  (`constrain_row`, which also binds presence variables and reads `held` spreads, outside
  `GoatDefs.v`'s `rsat`), and a row variable with kinds needs the same on the row side.
- **Measured** (debug build, the equivalence corpus, `plain_coverage`):

  | | P4r | P5 |
  | --- | --- | --- |
  | record and variant pairs reaching `unify_rows` | 1124 | 1124 |
  | of which wholly plain | 928 | 990 |
  | escape, type variable with kinds | 897 | 82 |
  | escape, receiver definition | 233 | 233 |
  | row escape, labels differ | 108 | 108 |
  | escape, recursive-type head | 19 | 19 |
  | row escape, presence | 10 | 10 |
  | row escape, row variable constrained | 8 | 8 |
  | escape, type variable occurs hit | 5 | 5 |

- **Next, by escape count.** (1) receiver definitions, 233. (2) differing labels, 108 (`surface`,
  reordering). (3) kinds on a type variable against a type with parts, 82. (4) the 19
  recursive-head and 5 occurs-hit escapes. (5) presence, 10 (P4b). (6) a row variable with kinds
  or lacks the plain code cannot bind, 8.

### As built, P6a (receivers: escape only at a receiver variable)

- **Why a receiver definition escaped everything.** `Store::self_defs` maps a receiver variable
  to the record it stands for, and `Unifier::unify_selves` unifies through that record instead of
  binding the variable (ADR 0034, decision 2). `unify_plain` did not know which pairs that
  touched, so it handed every pair to the old code while `self_defs` was not empty. Reading the
  old code showed the receiver matters at one place only: `unify_node`'s first step, where a head
  is a receiver variable. Its occurs check (`occurs_in`) and kinds step (`add_kind`) treat a
  receiver variable as an unbound variable, as the plain code does.
- **Decision: escape where either head is a receiver variable.** `unify_plain` checks the two
  heads, after following bindings, with `Store::is_receiver` (verified to read `self_defs`), and
  escapes the pair untouched. Every other pair is unified as before, so a program that defines a
  receiver keeps the rest of its pairs on the verified path, and a receiver inside a function or
  a record field escapes at that field only.
- **What is verified.** No new theorem: the soundness, most-general and finiteness claims are
  unchanged and hold of every plain run, because the abstraction map ignores `self_defs` and a
  receiver variable is an ordinary unbound variable to it. The verified fact is
  `is_receiver`'s postcondition; that escaping at it reproduces the old code is the equivalence
  gate's job.
- **Rocq.** `T_Obj` types an object literal against a shared receiver type (`meths_shared`), and
  Phase 7 puts it in statement B, since every typing goes through a recursive type
  (`GoatCompleteQObj.v`). A receiver variable has no counterpart in the calculus; it is the
  algorithm's name for that shared type while the literal is open.
- **Trusted.** Nothing new.
- **Not done.** `unify_selves` itself (unifying through the definition under the shared-receiver
  rule), knots and the method slots. Verifying them needs the receiver in the abstraction, which
  is a calculus-level decision.
- **Measured** (debug build, the equivalence corpus, `plain_coverage`):

  | | P5 | P6a |
  | --- | --- | --- |
  | record and variant pairs reaching `unify_rows` | 1124 | 1167 |
  | of which wholly plain | 990 | 1029 |
  | escape, receiver definition | 233 | 29 |
  | row escape, labels differ | 108 | 112 |
  | escape, type variable with kinds | 82 | 82 |
  | escape, recursive-type head | 19 | 23 |
  | row escape, presence | 10 | 10 |
  | row escape, row variable constrained | 8 | 8 |
  | escape, type variable occurs hit | 5 | 5 |

  Pairs that used to hide behind the receiver now reach the plain code and the counters behind
  it, so labels differ and recursive heads each rose by a few.
- **Next, by escape count.** (1) differing labels, 112 (`surface`, reordering). (2) kinds on a
  type variable against a type with parts, 82. (3) the 29 receiver-head escapes (`unify_selves`).
  (4) the 23 recursive-head and 5 occurs-hit escapes. (5) presence, 10 (P4b). (6) a row variable
  with kinds or lacks, 8.

### As built, P6b (`surface`, reordering, soundness up to `req`)

- **Slices follow traffic.** The P6a counters put differing labels first, 112 of the escapes on
  the equivalence corpus, so this slice takes them. `Unifier::surface` is `plain::surface`: the
  label of the first row's head is looked for in the other row, walking the entries ahead of it
  (at most `ROW_SPINE`), and an unkinded row variable at the end that does not lack the label is
  grown with it, on three fresh ids (the field, the row that follows, the flag) in the order
  the old code takes them. The variable that follows lacks what the grown one lacks and the
  label. Anything else (a `Maybe` entry, a closed row, a kinded variable, a label the variable
  lacks, ids within eight of being spent) leaves the store as it was and escapes the pair, so
  the old code raises the failure. A row over `Budget::for_unfolding` raises `too_complex`
  first, as `surface_bounded` does.
- **What is verified.** `eqv_rw` is equality up to `req`: two entries with one label as before
  (`req_head`), two with different labels when one's label is in the other row behind entries
  with other labels, its field and flag read the same and the rows without it are equal
  (`eqv_swap`, found by `rfind_k`; either row's head may be the one found, which is `req_sym`).
  `gives` of `unify_rows` holds for a surfaced pair: the witness is the entry `surface` found.
  `good` widened: `new.limit() >= old.limit()`, since an id a call took is at or above the old
  limit and `lemma_unbound_above` says it was unbound, unkinded and lacked nothing then.
  `surface` proves `good`, `fin` (the grown row mentions only fresh variables, `occ_free_rw`)
  and the `rfind_k` fact. `lemma_reads_agree` and `lemma_finite_unifier` conclude `teq_req`, the
  finished-term twin of `eqv` with rows up to `req`; the proof needs the eqv level to exceed
  the reading levels by their sum, since a swap compares an entry at a depth the other row's
  reading spent differently.
- **Most-general and failure claims up to `req`: done afterwards** ("Most general and refuted up
  to `req`", below). When P6b landed, `unifies` and `unifies_rw` said equal in the order
  written, so for a pair whose labels differ at the front no substitution satisfied the
  hypothesis and the claims held of the surfaced branch without saying anything.
- **Trusted.** `kept_entry`, `grown_row`, `var_ty`, `var_row`, `with_label` (README) and
  `Outside::surfaced`, which records origins only.
- **Measured** (debug build, the equivalence corpus, `plain_coverage`):

  | | P6a | P6b |
  | --- | --- | --- |
  | record and variant pairs reaching `unify_rows` | 1167 | 1167 |
  | of which wholly plain | 1029 | 1151 |
  | row escape, labels differ | 112 | 4 |
  | escape, receiver definition | 29 | 29 |
  | escape, type variable with kinds | 82 | 17 |
  | escape, recursive-type head | 23 | 3 |
  | row escape, presence | 10 | 10 |
  | row escape, row variable constrained | 8 | 0 |
  | escape, type variable occurs hit | 5 | 5 |

  Pairs that used to stop at a differing label reach the pairs behind them, so the kinds,
  recursive-head and constrained-row escapes fell too.
- **Next, by escape count.** (1) kinded type variable against a type with parts, 17. (2) the 29
  receiver-head escapes. (3) presence, 10 (P4b). (4) 5 occurs hits, 4 differing labels, 3
  recursive heads.

### Most general and refuted up to `req`

- **`unifies` is `teq_req`.** A substitution unifies two types when the images are equal to every
  depth with rows up to `req` (`kall`). This is `unify/src/req.rs`:
  `rperm` relates two rows when they end alike and, label by label, their entries in order are
  related pairwise, and `kt` is `teq_to` with that in place of the swap rule, which spends a
  level on every entry and so is not transitive at a fixed depth. `kt` is reflexive, symmetric
  and transitive at every depth; `kall` is `teq_req` (both directions are proved), so `teq_req`
  is an equivalence and `lemma_req_trans` is `req_trans`, derived. `respects` is up to `req` too:
  a bound variable's image is `req`-equal to its binding's image.
- **Most general.** Every `sg` that `respects` the old store and `unifies` the inputs has an
  extension `sg2` that `respects` the final store and agrees with `sg` on every variable that
  existed (`agree`). The extension is `sg` itself unless `surface` took ids; for those, `sg2`
  gives the field, the flag and the row that follows what the entry of the label and the rest
  of the image `sg` gives the grown variable are. Each call's extension is chosen from its
  parts' and composes by `lemma_agree_trans`. A row's lacks sets and sorts are carried through
  reordering (`rl` and the sorts are unchanged by it; `sorted_by` says "`req`-equal to a type
  that satisfies the sort", so no proof that `sat` respects `req` is needed).
- **Refuted.** A clash or arity failure on a plain, recursive-type-free run means no substitution
  that `respects` the old store unifies the inputs, a pair with differing front labels included.
- **Decision: well-kinded images.** `respects` also asks that the row a substitution gives a row
  variable be well kinded (`rwf`: no entry shares its label with a later entry, none is
  followed by a row variable that does not lack its label). Without it the most-general claim is
  false for a call that grows a row: take `{l1: int | r}` against `{l2: bool | s}`, and the
  substitution that gives `s` the row `{l1: int, l1: bool | t}` and `r` the row `{l2: bool, l1:
  bool | t}` (neither variable lacks anything). It unifies the two records, the code binds `s`
  to `{l1: f | s'}` with `s'` lacking `l1`, and no extension of that substitution gives `s'` a
  row that lacks `l1`, since the row it must give it has an `l1` entry. The same happens when
  `s` gets `{l1: int | t}` and `t` does not lack `l1`: `s'` would have to be `t`. The claim is
  therefore about the substitutions
  the calculus's kinding of rows admits; the checker builds no others. The code does not change.
- **Not done.** Recursive types stay constants in `apply` and `unifies`, so the claims keep the
  `!unclaimed` restriction. `req` on records that contain a `Maybe` entry is syntactic equality at and
  after that entry, as `teq_to`.

### As built, P4b (first part: entries of uncertain presence, soundness)

- `Rw::Maybe` keeps its method flag. `eqv_rw` reads a `Maybe` whose presence reads as `Unit` as
  the extension it stands for, and compares any other `Maybe` entry with another of the same
  label by presence, field, flag and rest.
- `unify_pres` and `unify_entries` are verified; `unify_rows` calls `unify_entries` for heads that
  are `(Maybe, Maybe)`, `(Maybe, Ext)` or `(Ext, Maybe)` (same label), after the old code's own
  test for two fields that could clash (`must_be_absent`) is ruled out. They prove soundness
  (`gives_rw`), `good`, `fin`, `wf` and `now`. A run through them is `unclaimed`, so the
  most-general and refutation claims leave it out.
- A presence decided absent is not dropped by `eqv_rw` in this part; the second part below drops it.
- Held equations are read only by `constrain_row`, which the kernel escapes (a row variable with
  kinds); nothing needs preserving.
- Coverage on the equivalence corpus (`checker/tests/plain_coverage.rs`): 1,151 of 1,167 record
  pairs kept plain before, 1,152 after; presence escapes 10 before, 7 after.

### As built, P4b (second part: absent entries)

- `eqv_rw` drops an entry whose presence reads as absent (`Bool`), the left row's first, one level
  per dropped entry. Decision (architect: the counted reading, `rd` carrying a count of dropped
  entries): the levels spent are the count, and a recursion on the depth that drops one entry per
  level already spends them, so no separate `rd` is needed, and `gives` stays quantified as it was.
  `lemma_eqv_rw_ext` holds at a fixed depth: the worry that a level per dropped entry breaks it had
  the inequality backwards (a pair equal while its presence was open costs one level, and two once
  both are dropped, so the store that extends it needs less, not more, of the rows behind).
  `lemma_drop_right` and `lemma_gone_ext` carry the new case; `lemma_eqv_rw_of_res_eq`, `_sym`,
  `_mono` and `_ext` were redone.
- `unify_absent` is verified: an entry of uncertain presence against the closed end of the other
  row binds the presence to absent (`absent_pres`, a variable with no kinds only) and unifies the
  row behind the entry with the closed end. It proves soundness, `good`, `fin`, `wf` and `now`; the
  run is `unclaimed`. `Run::rec` is renamed `Run::unclaimed`: it now also marks runs that unified
  an entry of uncertain presence, which "rec" misdescribed.
- **Not done.** `absent_lacks`, `surface` and the occurs and lacks walks through `Maybe` entries, and
  `req.rs` with `Maybe` read through `apply`. See the README, "Absent entries (P4b, second part)".
- Coverage on the equivalence corpus (`checker/tests/plain_coverage.rs`): unchanged, 1,152 of
  1,167 record pairs kept plain and 7 presence escapes: the corpus has no pair that meets an entry
  of uncertain presence with a closed end.

### As built, P4b3 (`settle_absent`)

- `settle_absent` is in the kernel: two entries of uncertain presence with one label whose fields
  clash and whose rows behind them lack the label are both decided absent, as the old
  `Unifier::settle_absent` does, and the rows behind them are unified. Soundness, `good`, `fin`,
  `wf` and `now` are proved; the run is `unclaimed`.
- `Outside` gains `fields_clash` and `forced_absent`. Both take `&mut Store` and prove it
  unchanged, as `clash` does: the diagnostic shows the fields as they resolve in the store the
  kernel holds, so a hook without the store could not record it. DECISION (architect to ratify):
  the ticket said "taking no store"; a store-free hook would show the fields as the unifier's own
  empty placeholder store resolves them, which changes the diagnostic text. `fields_clash` is
  trusted: the proof of soundness does not read its answer.
- `row_lacks` answers `false` for a row longer than the walk (`ROW_SPINE`), where the old code
  has no bound; the pair then goes to the old code, which decides it, so the answers agree.
- `unify_rows` now decreases on `(fuel, 1, spine, 2)`, `unify_entries` on `(.., 1)`, and
  `unify_absent` and `settle_absent` on `(.., 0)`, so `unify_entries` can call `settle_absent`.
- Not done (the rest of #756): `absent_lacks` (it needs a store invariant that a bound row
  variable's binding lacks what the variable lacked, and a structural claim about the row behind
  an entry made absent against a closed end), `surface` through `Maybe` entries, and `req.rs`
  for `Maybe` runs. The README, "Absent entries (P4b, second part)", lists what each needs.
- Coverage on the equivalence corpus: unchanged, 1,152 of 1,167 pairs kept plain and 7
  presence escapes. The corpus has no pair of entries whose fields clash, so the unit tests in
  `unifier_tests.rs` (`two_entries_whose_fields_clash_are_both_decided_absent` and its two
  negatives) cover the path.

### As built, P5b (a kinded variable against a record; scalar kinds refused)

- **Slices follow traffic.** The counters put 17 escapes under a type variable with kinds.
  Printing them showed nearly all are errors: a `Literal` variable (an integer literal) against a
  record, a function, a string or a boolean. None meets a record that would succeed, so the push
  into a record's fields is built and tested but the corpus does not exercise it, and the
  refusal of a scalar kind is what moves the counter.
- **What is in the fragment.** (1) A kinded variable against a closed record whose fields are
  variables or constructors with no parts (`bind_record`): the kinds go into each field
  (`check_row` decides first, `push_row` writes), the variable is bound, and the proof widens
  `ssat` (`ssat_n` and `rssat_n`, depth-indexed because the fields are reached through bindings
  and no structural measure decreases) and takes the record's image apart with
  `lemma_kr_all_find` (`lemma_sorted_pushed`). (2) `Literal` alone or `Ordered` alone against a
  type that is not a number (`refuse_scalar`): the old code keeps the kinds, leaves the variable
  unbound and raises `NotNumber`; the kernel does the same through the new `Outside::not_number`,
  and the run is `refuted` when the sort is `Literal` (`lemma_literal_refutes`).
- **Decision: a function against `Eq` or `Numeric` escapes.** The old code binds the variable to
  the function and raises (the failure is not scalar), which `good` cannot say: `binds_sorted`
  needs the bound type to satisfy the variable's sort, and a function satisfies only `Any`.
  Modelling the error path would need `good` to allow a bind that raised, which touches every
  other step.
- **Decision: the held-equation path, entries of uncertain presence and open records stay
  outside.** `constrain_row` binds a presence variable to `ABSENT` when a field can never meet the
  kind and reads `held` (`held_offender`). A record with an open end adds a row kind, and
  `kind_step`, `good` and `ssat` keep row kinds fixed. Each escapes.
- **Not done.** Row variables with kinds (bind with the kinds pushed into the bound row) and the
  nested, open and `Maybe` records above. Row kinds need `sorts_ok` for row variables and a
  `binds_sorted` that lets a row variable with a sort above `Any` be bound.
- **Proof structure.** `unify_plain` stays under its rlimit because the record and scalar
  branches live in `bind_record` and `refuse_scalar`. `unify_rows` gained
  `#[verifier::spinoff_prover]`: it verified alone and exceeded its rlimit of 100 in the shared
  context once the module grew, so it now has its own solver, with the rlimit unchanged. `ssat` is
  `#[verifier::opaque]`.
- **Trusted.** `Outside::not_number` leaves the store as it was, as `clash` does. That it mirrors
  the old `NotNumber` branch is covered by the unit tests and the equivalence gate, not by a
  proof.
- **Measured** (debug build, the equivalence corpus, `plain_coverage`):

  | | before | P5b |
  | --- | --- | --- |
  | record and variant pairs reaching `unify_rows` | 2935 | 2935 |
  | of which wholly plain | 2920 | 2921 |
  | escape, type variable with kinds | 17 | 5 |

### As built, P5c (open records and row variables with kinds)

- **What is in the fragment.** (1) A kinded type variable against an open record: the kinds go
  into the fields as before and into the row variable the row ends in (the new `Row::Var` arm of
  `check_row`, and `push_row`). (2) A row variable with kinds against a row (`unify_rows`,
  `push_bound_row`): the variable is bound as an unkinded one is, then loses its kinds, and the
  bound row's fields and tail take them. The walk of a row (`push_row`) is shared.
- **`good` changed.** It no longer fixes `row_kinds`: `rsorts_ok` lets an unbound row variable's
  sort get finer, and `binds_sorted` asks the row a bound row variable took to satisfy its old
  sort (`rssat`, opaque for the reason `ssat` is). `entries` names the end of the row, and
  `row_pushed` says which row sort the walk changed.
- **Decision: the push follows the bind.** The unkinded bind and its proof stay as they were, and
  the kinds are pushed afterwards (`push_bound_row`). The old code binds first and takes the kinds
  after, and every escape decision (`fits_record`, `check_row`, the budget, the occurs check)
  then precedes the first write. Pushing before the bind would have meant restating the lacks
  proof (`tail_goal`) over a store with other kinds.
- **Outside.** Kinds with `Appendable`, `Ordered` or `Literal` against a row; entries of
  uncertain presence and held equations; nested fields (the walk is flat); `surface` for a row
  variable with kinds; a function against `Eq` or `Numeric` (ratified in P5b).
- **Proof structure.** `push_bound_row` is its own function, so `unify_rows`, which has its own
  prover, adds only the call and `lemma_good_rowbind`. `lemma_sorted_pushed_core` serves both the
  type-variable bind and the row-variable bind: it takes the image of the bound row as an
  argument.
- **Trusted.** Unchanged. `take_row_kinds` and `set_row_kinds` gained frame conditions in
  `store.rs`, proved there.
- **Measured** (debug build, the equivalence corpus, `plain_coverage`; the corpus now has 3035
  record and variant pairs, against 2935 at the P5b measurement):

  | | P5b | P5c |
  | --- | --- | --- |
  | wholly plain | 2921 of 2935 | 3022 of 3035 |
  | escape, row variable constrained | 2 | 0 |
  | escape, type variable with kinds | 5 | 5 |

## Step A plan: the whole engine, in slices (2026-12-05)

Owner 2026-12-05 waived the evidence gate of step A0 ("start in on it, I don't think it actually
takes 8 weeks"). #760's go criteria stay as things to measure along the way, not gates: proof
effort against the estimates below, the repair cost of a PR touching `unify/**`, how often
`infer.rs` commits outside the verified part still co-change `proofs/`, the cost of a tool
version bump, performance, and the absence of hand-written axioms. Each slice's PR records them.

### What the engine is made of

`checker/src/infer.rs` (about 4300 lines) holds, besides the walk over the program (spans,
messages, the HIR, which stay outside): `instantiate`, `generalize` with its environment index
(`open_env`, `var_users`, `lone_vars`, `sync_env_vars`), `hold` and `decide_held` for held
equations, the flow analysis of `flow.rs`, and recursive groups and `letrec`. The Rocq hand model
is `proofs/GoatInfer*.v` (W and its soundness), `GoatComplete*` (completeness, in progress), and
the differential that ties the model to the checker.

### The slices

Each slice moves one piece into `unify/` behind the existing checker API, with a Verus
specification restated from the Rocq calculus and audited by hand, as the unifier's was. The
piece's escapes to unverified code are `Outside`-style trait calls or caller-supplied lists, and
each slice's "As built" section lists them. "Sessions" counts one agent session of the kind
P2 to P5c took.

| Slice | Moves into `unify/` | Specification | Stays outside | Sessions |
| --- | --- | --- | --- | --- |
| A1 instantiation | fresh ids for a scheme's variables, inheritance of lacks and kinds, renaming of the body (`unify/src/inst.rs`) | `rn_typ`: the instance is the body with quantified variables renamed to ids that did not exist; the store gains nothing but those ids and their inherited constraints (`subst` and `row_subst` unchanged, so every reading is stable) | origins (spans), carried held equations and `reheld_ty` (the held equation escape) | 2 (done) |
| A2 generalization | `Unifier::finish` result's free variables, `retain` against the environment, the scheme record | `gen`: the scheme quantifies exactly the free variables of the resolved type that no environment entry, receiver definition or literal holds; instantiating it again is a renaming of a closed type | the literal and receiver tests (`is_literal`, `self_def_vars`) as caller-supplied predicates | 3 to 4 |
| A3 the environment index | `open_env`, `var_users`, `lone_vars`, `sync_env_vars` | the index equals "the free variables of the open environment schemes, after the store's current bindings" (`env_mentions` exact); the update follows only the variables bound since the last sync | symbols, the HIR | 3 to 5 |
| A4 held equations | `hold`, `decide_held` (the joint cycle cut is in flight in another PR; A4 starts after it lands), `Held`, `reheld_ty` | `held_ok`: a held equation is discharged when its presence variable settles, to the equation or to nothing; no discharge order changes a verdict (ADR 0033, `GoatInferHeld.v`) | which spans a failure blames; the cycle report text | 5 to 8 |
| A5 flows | `flow.rs` analysis over the typed expressions | the flow's edges are the data flow of the typed program (`Edge`, `End`, `Scalar`); soundness of the scalar classification | HIR walk | 3 to 5 |
| A6 recursive groups, `letrec` | group instantiation (`Group::instantiate_with`), `generalize_members`, `Rec` introduction | the group's members read as one type under the group binder (the `Group` calculus of ADR 0031, `GoatInferRec.v`) | group naming, the readable-groups printer | 6 to 10 |
| A7 retire | delete the Rocq W's soundness proofs the Verus specs replace; keep the calculus, Ott and the lemmas about the calculus's own relations; shrink the differential to the walk the checker keeps | `proofs/` keeps `goat.ott`, typing, metatheory and the audited correspondence table | the walk itself (spans, messages, error recovery) | 4 to 6 |

Total: 26 to 39 sessions, against the 80 to 150 of the idea doc and the 150 to 400 of #760's
"honest size". The estimate rests on A1 measured at 2 sessions, and on P2 to P5c averaging 1 to
2 per phase. A4 and A6 are the ones to doubt: they carry the unifier's own difficulty again
(held equations interleave with unification; groups are recursive types).

### Order and its reasons

- **Instantiation first.** It is a pure function of the scheme and the store, has no
  environment, and was the part of `infer.rs` the verified kernel could host with only new ids
  and inherited constraints, which `store.rs` already specifies.
- **Generalization before the environment index.** `generalize` needs the index only through
  `env_mentions`, which A2 takes as a caller-supplied predicate; A3 then replaces it with the
  verified index, so A2 proves "quantifies what no environment entry holds" and A3 proves the
  index is what A2 assumed.
- **Held equations after the other agent's `decide_held` change** to avoid proving a function
  that is being rewritten.
- **Flows are independent** of A2 to A4 and can move earlier if a slice blocks.
- **Retire last**, as the ticket says: the Rocq W and the differential stay as the check until
  the Verus side covers each piece.

### Constraints that hold in every slice

- **Performance.** `checker/tests/scale.rs` and `method_scale.rs` budgets stay. A slice that
  replaces a hash map with a verified table checks the scale tests and the equivalence run
  (`checker/tests/equivalence.rs`) before and after.
- **wasm32.** `goat_unify` already builds for `wasm32-unknown-unknown`; no slice adds a native-only
  dependency.
- **Diagnostics byte-identical.** `equivalence.baseline` does not change in a slice's PR unless the
  slice is an intended change, which then says so.
- **Proof gate.** A slice that edits `infer.rs` only to call the verified function is a
  refactor outside the calculus and may use the `no-semantics-change` label (never for `unify/**`,
  which needs Verus green).

### As built, A1 (instantiation)

- **What moved.** `unify/src/inst.rs`, inside `verus!`:
  - `instantiate` picks the scheme's variables an instance takes (all of them, or those the
    substitution leaves alone when the scheme carries held equations), takes one fresh id for
    each, and gives each fresh variable the labels its original lacks and its original's kinds
    and row kinds.
  - `rename_ty` and `rename_row` rename a body; this replaces `subst_vars` and `subst_row` on the
    instantiation path (they stay for the held-equation path).
  - `Inferer::instantiate` calls them, then records origins (spans stay in the checker) and
    handles carried held equations as before.
- **Specification** (restated from `inst_sub` and `inst_den` of `GoatInfer.v`: the quantified
  variables become fresh ids numbered from the next free one, and each fresh variable has the
  sort its original had; the Rocq version numbers type variables before row variables, while
  the checker takes ids in list order, which the correspondence table records):
  - `rn_typ(m, t)` renames every variable of `t`, a recursive binder included, by `m`, and
    `rename_ty` proves `typ_of(rename_ty(t, m)) == rn_typ(m, typ_of(t))` (the read of the result
    is the renaming of the read of the input, to every depth).
  - `instantiate` proves, for a store with `wf` and `now`: the result is `wf`; `subst` and
    `row_subst` are unchanged, so every type reads as it did; the quantified list is the
    variables taken, in order, as `taken_of` defines it; while ids last, the fresh ids are the
    next `n` ids, one per quantified variable; the renaming sends each variable (its last
    occurrence, for a variable listed twice) to its fresh id and every other variable to
    itself; each fresh variable's kinds, row kinds and lacks equal those of the variable it
    replaces; every other variable's are unchanged.
- **No precondition on the scheme's variables.** A scheme inferred in another store (the pruned
  prelude) can mention ids at or above this store's next id. Such a variable carries nothing to
  its fresh variable (the store has no entry for it; `inherits` requires it below the first
  fresh id), which also keeps the proof free of an aliasing case: a variable never reads an
  entry that an earlier fresh variable just wrote. The old loop read and wrote in hash-map
  order, so a collision of that kind had no defined result.
- **Escapes.** Held equations a carried scheme re-opens (`reheld_ty`, the `Held` push) and
  origins stay in the checker, unverified. Once ids are within `n` of `u32::MAX` the new
  variables keep neither lacks nor kinds (the proof needs distinct ids); the old code copied
  them while aliasing every id past the limit, which needs 4 billion variables and an
  out-of-memory table first, so no reachable state differs.
- **Store changes.** `take_id` and the kind/lack writes gained frame conditions; `peek_id`,
  `lemma_unused_id` and `lemma_limit_is_next` are new; `Table::lemma_write_reads` states a write
  in the present.

### As built, A2 (generalization)

- **What moved.** `unify/src/quantify.rs`, inside `verus!`: `quantify_ty` and `quantify_row` walk
  a finished type and add to a `BTreeSet` each free variable that the checker does not withhold.
  `Inferer::generalize` calls them on `Unifier::finish`'s result in place of `Ty::free_vars`
  followed by two `retain` passes.
- **Specification** (restated from `gen_vars_t` of `GoatInfer.v`: the quantified variables are
  `ftv T` minus `ftv G`): `fv_t(t, bound)` is the free variables of `t` that no recursive binder
  in `bound` binds (a binder binds in its body only; a `Maybe` entry's presence variable is
  free), and `quantify_ty` proves `out_final == out_old` union the variables of
  `fv_t(typ_of(t), bound)` that `Withheld::holds` is false for. A variable is quantified exactly
  when it is free and not withheld, and a binder is never quantified.
- **Outside, by `Withheld`.** The checker's reasons not to quantify: a literal variable (unless
  literals are open), an environment mention (`env_mentions`, `lone_vars`), a variable inside a
  receiver's record. `Withheld::is_withheld` is trusted to answer `holds` and never to change
  an answer; `Unquantifiable` in `infer.rs` memoizes answers, and brings the environment index
  up to date at the first question that needs it, as the old code did once, after the literal
  filter and only when some variable survived it. A3 replaces `env_mentions` with a verified
  index and proves it equals what A2 assumes.
- **Not moved.** The receiver early return (`Scheme::mono`), `Unifier::finish`, and the
  `Scheme` record's variable order (the `BTreeSet`'s ascending order, which the fresh ids of
  instantiation follow): the ascending order is the set's, not proved here.
- **Trusted.** `add` (`external_body`: `BTreeSet::insert` adds the element), the checker's
  `Withheld` implementation.

### As built, A3 (the environment index)

- **What moved.** `unify/src/envindex.rs`, inside `verus!`: `EnvIndex` holds the two tables
  the checker kept as `open_vars` and `var_users` (the variables each indexed symbol mentions,
  and the symbols mentioning each variable) with `new`, `index`, `unindex`, `users_list` and
  `mentions`. `Inferer::env_mentions`, `sync_env_vars` and `unindex` call it.
- **Specification.** `wf` says the tables are well formed and inverse: a symbol lists a variable
  exactly when the variable lists the symbol. Proved: `index` (for a symbol that mentioned
  nothing, and a variable list without repeats) adds the symbol to exactly its variables' lists
  and nothing else; `unindex` removes the symbol from every list and leaves every other
  symbol's variables alone; `mentions` answers whether some symbol listed for the variable
  counts for the environment (`Env::counts`: the symbol is bound and does not quantify the
  variable itself), which is the old `env_mentions`.
- **What stays outside.** What a symbol mentions: `sync_env_vars` still resolves each stale
  symbol's scheme and collects its free variables (`Ty::free_vars`), and decides which symbols
  are stale (the `open_env` set and the variables bound since the last sync). So A2's
  `Withheld` is still trusted for the claim that the index lists what the environment
  mentions; this slice proves the index is a consistent inverse pair and that the lookup reads
  it. The remaining step is the stale-set protocol and the resolution, which needs the
  verified `resolve` (the substitution read of a type): see the estimate below.
- **Performance.** The old sets became lists, so removing a symbol from a variable's list costs
  that list's length; the scale tests are unchanged in time.
- **Trusted.** `Env::counts_exec` in the checker (a lookup in `env`).

### As built, A5 (flows)

- **What moved.** `unify/src/flow.rs`, inside `verus!`: `solve_values` decides each variable of
  a binding's scalar flows (ADR 0040) and lists the flows that carry a `Float` into an `Int`.
  `checker/src/flow.rs`'s `solve` numbers the variables, calls it, and builds `Solution`. The
  grouping of variables nothing decides (`undecided_groups`, a union-find) stays outside.
- **Encoding.** An end is a `u32`: a variable `v < n`, or the fixed scalar `n + 1` (`Int`) or
  `n + 2` (`Float`); a value is `0` (nothing decides it), `1` or `2`.
- **Specification** (restated from ADR 0040: each variable takes the join of what flows into
  it, and a producer no fixed end reaches takes what its slots want):
  - `det(v)`: `v` is in every set closed under "a fixed end flows into the slot" and "a flow
    from a member reaches its slot", that is, a fixed end reaches `v` going forward.
  - `satisfies(w)`: for every flow, a slot variable is at least the value of its producer, and
    an undetermined producer variable is at least the value of its slot.
  - Proved: `solve_values` returns values that `satisfies`, and they are `least`: no assignment
    that satisfies the flows is below them at any variable. The flows it lists as narrowing are
    exactly those with a `Float` producer and an `Int` slot.
- **Proof.** Adjacency lists are built in verified code (`adjacency`, `incidence`) and the
  reachability search (`reached_from_fixed`) and the worklist (`propagate`) are loops with
  explicit invariants: every constraint holds, or the variable it waits on is queued or being
  processed; every raise is justified by a satisfying assignment (leastness); a measure of
  unreached variables plus queued ones decreases (termination).
- **Performance.** The first version kept the adjacency lists in a `Table` and was quadratic on
  a variable with many incoming flows (`add_to` clones the list). They are now rows of a
  `Vec<Vec<u32>>`; the checker's tests gained a 100,000-flow star and the 200,000-flow chain
  stays linear.
- **Trusted.** Nothing new beyond vstd's `Vec` specifications.

### As built, A3b-0 (the index without clone-on-update)

- **What changed.** `EnvIndex` held its two tables in `Table<Vec<u32>>`, where each update
  removes the list (a clone), edits it and puts it back, so a variable shared by `k` symbols cost
  `k` per update and `k^2` to index or clear them all. The tables are now `Vec<Vec<u32>>`
  (variables per symbol) and `Vec<BTreeSet<u32>>` (symbols per variable): a removal is
  logarithmic in the set. The proof statements are unchanged in meaning (`wf`: inverse tables;
  `index`, `unindex` and `mentions` as before), and simpler, since the users of a variable are
  a set.
- **Trusted.** Thin `external_body` wrappers of `BTreeSet`: `users_add`, `users_remove`,
  `users_vec`, `users_any` (insert, remove, list, and an `any` over the set that stops at the
  first hit) and `new_set`; each says in its `ensures` what the std call does.
- **Tests.** A 50,000-symbol unit test in `envindex.rs` and a scale test in
  `checker/tests/scale.rs` (many bindings mentioning one variable) so the quadratic cannot
  return.

### As built, A3b (a): the variables a type ends in

- **What moved.** `unify/src/resolve.rs`, inside `verus!`: `free_through` adds to a set the
  variables a type still mentions once the substitution is followed, which is `free_vars` of
  `Unifier::resolve` without building the resolved type. `sync_env_vars` calls it first and
  falls back to `resolve` plus `free_vars` when it reports that it could not.
- **Specification.** `fvr(s, t, k)` is the set of variables `t` ends in when bindings are
  followed `k` levels deep: an unbound variable ends in itself, a bound one in what its binding
  ends in (type and row substitutions alike), a function in the union over its parts, a record
  or variant row in the union over its fields, method flags and tail. `short(s, t, k)` says some
  part needs more than `k` levels, or is a recursive type or an entry of uncertain presence,
  neither of which this version reads. Proved: `free_through` reports `ok` exactly when
  `!short`, and then the set it built is the old set union `fvr`. Hand audit: this restates
  `resolved_ty` and `resolved_row` (a bound variable is replaced by its resolved binding;
  `free_vars` then collects the leaves).
- **No memo.** The old code cached each variable's resolution, but `free_vars` then walked the
  resolved type as a tree, so its cost was already the tree's size. This traversal costs the
  same, so it needs no memo. (A later slice that adds recursive types has to keep the binder
  contexts straight; that is where a memo could matter.)
- **Fallback.** Depth fuel (`RESOLVE_DEPTH`, 2,048 bindings) is the termination argument, so the
  proof does not assume the store is finite; a deeper chain, a recursive type or a `Maybe` row
  takes the old path. The next slices read recursive types and `Maybe` rows so the fallback
  disappears.
- **Trusted.** `add` (`external_body`, as in `quantify.rs`).

### As built, A3b (a2): recursive types

- `free_through` and `fvr` now read a recursive type. A binder is in two sets while its body is
  read: `sh`, which the substitution leaves alone (`resolved_ty`'s `shadowed` list; emptied
  inside a binding's own type, as `resolve_bound` does), and `bd`, which `free_vars` removes
  (never emptied). A leaf variable in `bd` contributes nothing, which is what removing the
  binder from the body's set at each `Rec` does. The checker's stack of binders is a `Vec`;
  `sh` is its part from an index on.
- Still not read: an entry of uncertain presence (next slice).

### As built, A3b (a3): entries of uncertain presence

- `fvr` and `short` read a `Maybe` row. `head_v(s, v, shit, k)` follows the presence variable's
  bindings to where it ends (`resolve(&Ty::Var(pres))`: a binder that shields the variable
  stops the substitution at once; a binding's own type is read with no shield), as an `End`:
  `Present` (the constant `Unit`), `Absent` (`Bool`), a variable, or another type, which a
  presence variable is never bound to and which takes the old path (the old code would
  `unreachable!`).
- **Specification** (restates `resolved_row`'s `Maybe` arm). `Present`: the entry becomes an
  `Extend`, so the variables are those of its field, method flag and rest. `Absent`: the entry
  is dropped, so only the rest counts, and the field's and flag's variables do not. A variable
  `w`: the entry stays, so `w` (unless a binder removes it) and the parts count.
- What still takes the old path: a chain deeper than the fuel, and a presence variable bound to
  something other than the two constants.

### As built, A3b (b0): what a table says it has not yet listed

- **Invariant added to `Table::wf`.** A tracked table remembers, as a ghost, what each variable
  held when its writes were last taken (`taken_val`), and `wf` says that every variable that
  holds something else now is in `pending()`, the list the next `take_newly_bound` returns.
  `write` pushes the variable before it writes, so the clause holds throughout; `take_newly_bound`
  sets the ghost to the current readings. `Store::wf` now also says its type and row
  substitutions are tracked, and `take_bound_tys` and `take_bound_rows` say what they return
  (the old pending list), that the new list is empty, and what the ghost becomes.
- **Why.** A cache of what the substitution says, such as the environment index, is correct
  after a sync if everything bound since the last sync is in the list the sync drains.
  `Store::lemma_bound_since_take` and `lemma_row_bound_since_take` give that fact for any store
  that is `wf`, so it holds however unverified code wrote the tables.
- **Cost.** Ghost only; no change to the executable code.

### As built, A3b (b1): `lone_vars` is gone, and the index no longer falls back

- **`lone_vars` deleted.** It kept the symbols whose type was exactly one unbound variable out
  of the environment index, so that generalizing could ask for that variable directly. The
  index answers the same question at the same cost, and it learns of a binding from the
  substitution's own list of writes (`Table::pending`, now covered by an invariant) instead of
  from the unifier's `bound` list, so `settle_unified` only clears that list and `bind_var` is a
  plain bind. One mechanism where there were two.
- **No fallback.** `Inferer::free_through` retries `resolve::free_through` at 2,048, 65,536 and
  1,048,576 bindings deep, and panics beyond that or on a presence variable bound to anything
  but a presence, as resolving did (`unreachable!`). The unverified `resolve` plus `free_vars`
  path in `sync_env_vars` is gone, so the set a symbol is indexed under is what `fvr` says.

### As built, A3b (b2): the sync of the environment index

- **What moved.** `unify/src/envtrack.rs`, inside `verus!`: `EnvTracker` (the index and the
  symbols marked open) and its `sync`, which `Inferer::sync_env_vars` now calls. `sync` drains
  the substitution's lists of bound variables, collects the marked symbols and every symbol
  listed under a bound variable, drops duplicates, and reads each one again (`reindex`):
  unindex it, find what its type ends in (`resolve::free_through`, retried at greater depths),
  and index it unless everything it ends in is quantified (a closed symbol is not listed).
  `Environment` in `infer.rs` presents the checker's `HashMap<Symbol, Scheme>` as `Schemes`.
- **Specification.** `fresh(store, env, index, s)`: the index lists exactly `entry` of what
  `s`'s type ends in (`reads_free`: a set that `fvr` gives at some depth with nothing cut
  short), and lists nothing for a symbol with no scheme. `sync`'s theorem: if the symbols not
  marked open and not listed under a variable pending in the substitution are `fresh` before
  (`consistent`), then after it every symbol is `fresh` against the store, the index is well
  formed and nothing is left open. `lemma_fvr_congr` says what a type ends in depends only on
  how the store binds, which is how the sync's own takes of the pending lists do not disturb
  the symbols it leaves alone.
- **What `consistent` asks of the checker** (trusted, listed in `proofs/verus/README.md`):
  `bind_env` marks the symbol open and `unbind_env` unindexes it; no other code takes the
  substitution's pending lists; and a symbol left alone is still right because (1) a bound type
  variable is never rebound or unbound, (2) a variable a scheme quantifies is never bound, and
  (3) a recursive type's binder is never bound. The first two follow when binding moves into the
  verified crate (the group and `letrec` slice); the third is `Group::SELF`'s and a binder's
  freshness (ty.rs). `Table`'s invariant (#902) is the premise the proof of those will use.
- **No longer assumed.** That a presence variable is bound only to a presence: `sync` reports
  failure and the checker panics, as resolving did.

### As built, A3b (c): what generalizing withholds

- **`EnvTracker::mentioned`** answers `Inferer::env_mentions`, and is proved equal to
  `env_mentions_spec`: some symbol of the environment has a type that ends in the variable and
  does not quantify it. It needs the index synced (every symbol `fresh`) and `Env::counts` to
  be "bound, and not quantifying" (`Environment`'s lookup). The proof turns on two lemmas:
  what a type ends in is one set however deep it is read (`lemma_fvr_stable`: a type not cut
  short at `k` levels reads the same at any depth beyond), and the index lists a variable
  under a symbol exactly when the entry says so.
- **What `Withheld` is now.** `quantify_ty` (verified, A2) returns the free variables of a
  finished type that are not withheld. A variable is withheld when it stands for a literal
  (unless literals are open), when the environment mentions it (`mentioned`, verified above),
  or when it lies inside a receiver's record. What stays trusted is the glue: the literal test
  (a lookup in the kinds table), the receiver-record set (`self_def_vars`), the memo of
  answers, and the `consistent` precondition of `sync`. The environment part of the answer,
  which was the whole index and its upkeep, is verified.

### As built, A3b (c2): the literal test

- `Store::is_literal` (verified) answers `Inferer::is_literal` from the kinds table: the
  variable has kinds and they name `Literal` (`Kinds::is_lit`). `Kinds::is_literal` moved inside
  `verus!` with that contract. Both generalizing and the `Int` default for unconstrained
  literals use it.

### As built, A3b (c3): the receiver-record set

- `Store` keeps `receivers`, a list that covers every variable with a receiver definition
  (`wf` says so; `define_self` adds, `remove_self` drops), so the definitions can be listed
  without scanning a table. `Store::now` also says the definitions are read in the present.
- `envtrack::receiver_vars` (verified) is `Inferer::self_def_vars`: each receiver variable and
  what its record ends in (`sel_part`, the same reading as the environment's). It is not done
  on the same two conditions as a sync, and generalizing panics there, as resolving did.
- What `Withheld` still trusts of `Unquantifiable`: the memo of its answers.

### As built, A6a (a group as a type)

- `inst::instantiate_group` (verified) is `Group::instantiate_with`: the group's tags as a
  closed variant, each payload renamed so that `Group::SELF` becomes the binder and the
  `i`th parameter placeholder becomes `args[i]` (`rename_ty`, as for a scheme), every method
  flag plain, closed over the binder when the group is recursive. `group_typ` is the
  specification: `Rec(binder, Variant(row))` or `Variant(row)` with the row built entry by
  entry from the tags in order.
- Why a slice of the group work: the group's instance is the same renaming as a scheme's, and
  the checker builds one at each use of a tag and at each recursive-group member, so the first
  thing the recursive-group slices need is that it is a renaming of a closed row. Group
  naming, the readable-groups printer and the member bookkeeping of `generalize_members` stay
  outside; moving them is the rest of A6.

### As built, A6b (bindings are never replaced)

- `Store::bind_ty` and `bind_row` require the store to be read in the present and stop (a
  checked assertion, as `check_room` does) when the variable is already bound; their contract
  says it was unbound. `Store::wf` gains, for the type and the row substitution: a variable
  that held something when the writes were last taken holds the same now. Nothing else writes
  either substitution, so every later reading agrees with every earlier one. This is the
  first of the three assumptions `consistent` rested on, now an invariant instead of a
  promise. The tests that rebound a variable to check a table's trail now do it on the table.

### As built, A6c (an index entry stays right)

- `consistent`, the precondition of `sync_from`, is now derived. `EnvTracker` keeps a ghost
  snapshot of the store as the last sync left it. `tracked_inv` (kept by `sync` itself): the index
  is well formed, and the substitution's last take was the last sync. `owed` (the checker's): a
  symbol not marked open still has the scheme the last sync read; and no variable a scheme
  quantifies, and no recursive-type binder met in a scheme's type, has been bound since.
- `lemma_stable`: what a type ends in (`fvr`, and that it is not cut short) is the same in a
  later store when that store binds everything the earlier one did and none of the variables
  bound since is among the ones the type ends in, a binder it meets, or a binder in scope.
  `lemma_tracked_consistent` supplies the hypotheses: bindings never replaced (A6b) gives the
  first; `Table::pending` covering every change since the last take (A3b b0) gives that a
  listed variable bound since is pending; `owed` covers quantified variables (a closed symbol
  is not listed) and binders.
- What remains trusted of the environment sync is `owed`, and `EnvTracker::default`'s
  starting snapshot. The first assumption of the earlier list (bindings never replaced) is
  gone; the two that are left are the ones about scheme variables and binders.

### A6d (binders in the stability lemma; why not a frozen-id registry)

- A registry of frozen ids refused by `bind_ty` and `bind_row` was proposed to discharge the
  assumptions that a scheme's quantified variables and a recursive type's binders are never
  bound. It does not fit the first: a scheme with held equations has quantified presence
  variables that `decide_held` binds. That assumption is really "a closed symbol stays closed",
  which holds because a binding only removes variables or replaces a presence variable by one
  already quantified; the held-equations slice (A4) is the place to prove it.
- The binder assumption was stronger than needed: the receiver of a record literal is bound to a
  recursive type whose binder is that very variable. `bnd` now collects only the binder variables
  a type looks up as free, outside the body that introduces the binder, where the substitution
  leaves them alone. `lemma_stable` asks only that none of those was bound since the snapshot.
  The set is empty for every type the checker builds.

### As built, A4d (deciding a presence only shrinks what a type ends in)

- **What was proved.** `resolve::lemma_shrink`: when every variable bound since a snapshot that a
  type ends in is decided (`decided`: bound to `Unit` or `Bool`, the constants of `PRESENT` and
  `ABSENT`, and no row binding), and no binder the type looks up as free is bound, the type is
  still not cut short at one more level of depth, and what it ends in is a subset of what it ended
  in. `lemma_tracked_consistent` uses it for a closed symbol (all it ends in is quantified): its
  index entry lists nothing, so shrinking leaves the entry right. `owed`'s second clause is now "a
  quantified variable bound since the last sync is decided", where it was "no quantified variable
  is bound".
- **`decide_absent`** (`envtrack.rs`, verified) binds a presence variable to `ABSENT` and proves
  that nothing else is bound, so the clause holds of it. `Inferer::decide_absent` calls it in place
  of the direct `bind_ty`.
- **Not covered, and the reason.** The plan also listed binding a presence variable to *another
  variable*. That is not a shrink: the type then ends in the other variable, which closes the
  symbol only if the other variable is quantified too, and it can lengthen a chain of bindings
  without a bound the store's `wf` gives (nothing in the store rules out a cycle of bindings). A
  proof needs the unifier's occurs check as a store invariant or a rank on variables, which
  belongs with verifying the unifier's presence unification into the engine (A6e, below, gives
  the invariant and the lemma; the unification itself is A4e). Until then
  the clause trusts that `Unifier::unify`, in the held-equation sweep (`keep_field_type`) and in
  the unification of two entries' presences, binds a quantified variable only to a constant.
  The README's trust table says so.
### As built, A6e (bindings from variable to variable are acyclic)

- **The invariant.** `Store::wf` gains `acyclic(subst)`: a ranking `rho` of the variables, at most `n`
  everywhere, that falls along every binding of a type variable to a type variable. Only chains
  of variables are ranked. A ranking over every mention of a variable inside a bound type is
  the occurs check proper, and the checker breaks it on purpose: a record literal's receiver is
  bound to a recursive type whose binder is that very variable. The chains are what
  `res`, `head_v` and the fuel of `fvr` follow, so they are what termination needs.
- **How it is kept.** `bind_ty` follows the chain from the variable it binds to (when the type is
  a variable `y`) and stops when the chain arrives at the variable being bound (`chain_hits`,
  verified equal to the spec `reach`, then `check_acyclic`, a checked assertion beside
  `check_unbound`). `lemma_acyclic_bind` builds the new ranking from the old: every variable that
  reaches the bound variable rises by `rho(y) + 1`. The first design threaded an occurs-free
  precondition from `occurs_plain` and `bind_record` to each of the seven verified bind sites,
  and left the unverified callers (`unifier.rs`, `infer.rs`) trusted. The check costs one
  table read per bind of a variable to an unbound variable, and it covers every caller, so
  the unverified ones are no longer an assumption of the invariant. **DECISION NEEDED
  (ratify):** the contract of `bind_ty` has no occurs-free precondition; the check is
  executable, not a `requires`.
- **What it buys.** `lemma_shrink` now allows the variables bound since a snapshot to be bound
  to a variable of the quantified set `q` that the snapshot left unbound (`settled`), not only
  to a constant (`decided`). With `rho` and `nn` taken from `wf`, a type that was not cut short
  is not cut short at `nn + 1` more levels, and what it ends in is some of what it ended in or
  a variable of `q` (`lemma_chain` follows the chain from a settled variable; the head of an
  entry of uncertain presence ends in a constant or a variable of `q` the same way). `owed`'s
  second clause now says `settled`, and `lemma_tracked_consistent` uses the larger depth. The
  trusted clause "`Unifier::unify` binds a quantified variable only to a constant" is replaced by
  "only to a constant, or to a quantified variable the last sync left unbound".
- **Still trusted.** That `Unifier::unify` binds a quantified variable only in those two ways
  (`owed`). A presence variable may still be bound to a variable outside the scheme's
  quantified set by the checker's trusted code; `owed` would then be false and the sync's
  entry could go stale. Nothing verified binds a quantified variable to another one yet; A4e
  (`decide_held` with the settling and the unification of two presences) is where that moves
  in.
- **Not done.** `free_through` keeps its fuel. A proved bound would need the ranking over
  structure (the occurs check proper) with an exception for the receiver's binder, which is not
  in this invariant.

### As built, A4e (settling one presence to another, proved)

- **What was proved.** `envtrack::settle_present(store, q, r, snap, qset)` (verified) binds the quantified
  presence `q` to `Var(r)`, `r` another variable of `qset` that is unbound now, and nothing else
  (`nb(old, final, x)` implies `x == q` and `settled(old, final, x, qset)`). With the ghost
  snapshot `snap` of the last sync, it also proves `settled_in(snap, old, qset)` implies
  `settled_in(snap, final, qset)`: `r` is unbound in `snap` because bindings are never replaced
  (`mono`), `q` is unbound in both substitutions by its precondition, and variables bound earlier
  keep the binding they were settled by. Together with `decide_absent` this is the whole of
  `owed`'s second clause as a postcondition of verified code. `bind_ty` supplies the rest: a bind of
  `q` to itself or round a circle stops there (A6e), so no ranking argument is repeated.
- **Routing.** `Unifier::bind_var` is now the one way the unifier and the checker bind a type
  variable (`unify_presence`, `unify_method`, the `ABSENT` bindings, `check_take`, the sweep's
  clash). It sends `Unit` and `Bool` through `decide_present` and `decide_absent` (new, verified
  with `decide_absent` over a shared private `decide`), a quantified variable bound to a variable
  through `settle_present`, and refuses a quantified variable bound to anything else. The
  quantified set is `Unifier::quantified`, a count per variable kept by `bind_env` and
  `unbind_env`. The refusal and the check that the other variable is quantified and unbound are
  assertions, the same rule as A6e's acyclicity check: an internal compiler bug, no new
  diagnostic, no change to any accepted or rejected program. None fires on the workspace suite.
- **Still trusted.** That `quantified` is the union of the environment's schemes' variables;
  the ghost snapshot and set handed to `settle_present`, which only the tracker holds. The verified
  plain unifier's binders (`unify_pres`, `absent_pres`, `settle_absent`'s bind, `bind_record`'s
  and the two row binds) call the new `Outside::binding` and `Outside::row_binding` before they
  write; the hooks are specified to change nothing, and `Rest` implements them with the same
  assertion as `bind_var` (`unify_pres` and `absent_pres` gained an `out` parameter for it). A
  proof there would thread the quantified set through the contract of `unify_plain`, which this
  slice does not do, so those writes are asserted, not proved. `checker/src/infer.rs` changes only
  in who it calls to bind.

### As built, A6f (generalizing a group; introducing `Rec`)

- **What moved.** `quantify::quantify_group` (verified) runs `quantify_ty` on every member of a
  group against one `Withheld`, and `rec::close_rec` (verified, with `subst_ty` and `subst_row`)
  builds `Rec(binder, body[receiver := binder])`. `Inferer::generalize_group` finishes the members,
  asks `quantify_group` once, and builds the schemes; `generalize` is its one-type case, and
  `generalize_members` takes every member out of the environment, generalizes them together, then
  binds the schemes. `infer_record` builds the receiver's recursive type with `close_rec` in place
  of `Ty::substitute`.
- **Specification** (restated from `gen_vars_t` and `group_row` of `GoatInferRec.v`; audited by
  hand): member `i` quantifies `unheld(h, fv_t(typ_of(tys[i]), {}))`, the same predicate for every
  member, and `lemma_members_row` proves the free variables of the group's record equal the
  union over the members, so the members' sets together are what the calculus quantifies at the
  group. `close_rec` reads as `close_typ`, a substitution that stops at a binder named like the
  variable and leaves row variables and presence variables alone, as `Ty::substitute` does.
- **Order of binding.** The old loop generalized a member and bound its scheme before taking the
  next, so a later member was generalized against the earlier members' schemes. A scheme
  withholds from the environment only what it does not quantify, and what it does not quantify
  is already withheld for any member that shares the variable, so no answer changes; the group
  now binds after all are generalized, and one memo of answers serves them all. The workspace
  suite, the equivalence run and the scale budgets are unchanged.
- **Not proved.** That the binder of `close_rec` is fresh and so captures nothing (`take_id`'s
  contract, used by the caller); a lemma that `receiver` is not free in the result (it needs that
  no row or presence variable has the receiver's id, which the store's one id counter gives but
  `wf` does not state); the grouping itself (`Deferred`, `settle`), `solve_flows`, `decide_held`
  and `carry`; the receiver's budget checks. Each is checker code, trusted.
- **Remains of step A.** A5 follow-ups (the flow analysis over typed expressions, not only the
  numeric widening), A7 (retiring the Rocq W soundness proofs the Verus specs replace), and the
  `plain.rs` binds that A4e asserts but does not prove (they need the quantified set threaded
  through `unify_plain`).

### As built, A4a (held equations: reachability for the cycle cut)

- **Plan for A4.** Held equations (`hold`, `reheld_ty`, `decide_held`, `cut_cycles`, `decide_clashing`)
  move in slices: (a) the graph walk of `cut_cycles`; (b) the pruning that precedes it, proved to
  keep every node on a cycle; (c) the equations as data in `unify` (`Held`, `hold`, `reheld_ty` as
  a renaming that gives each reopened presence its own field, proved like `instantiate`);
  (d) `decide_held` and the clash grouping, which discharge the quantified-presence-variable clause
  of `owed` (a decided presence only shrinks what a type ends in).
- **What moved.** `unify/src/cycles.rs`, inside `verus!`: `reaches(g, from, to)` over adjacency rows
  is proved equal to `reachable` (a walk of one step or more), with a marked-set loop whose
  termination is the number of marked nodes, then the stack length. `cut_cycles` in
  `checker/src/infer.rs` builds the rows from its pruned edges and calls it; the old
  `Inferer::reaches` is gone. Nothing else changed, so diagnostics are byte-identical.
- **Trusted.** Nothing new: the caller passes rows whose entries are indices below the row count
  (`closed`, a precondition checked by construction) and fewer than `u32::MAX` rows (asserted).

### As built, A4b (the pruning before the cycle cut)

- **What moved.** `cyclic(g)` in `unify/src/cycles.rs` returns, for each node, whether it can reach
  itself, proved equal to `reachable(g, a, a)`. It prunes nodes with no kept successor or no kept
  predecessor, in at most as many passes as nodes and stopping at the first pass that changes
  nothing, then walks from each node that stays over the edges between kept nodes. The proof needs
  only that a node on a cycle is never pruned (its neighbours on the cycle are on cycles too, by
  concatenating walks) and that a closed walk uses only such nodes, so how far the pruning gets
  affects speed, not the answer. `cut_cycles` builds one row per equation and calls it, replacing
  the `BTreeMap` pruning loop; the equations it cuts and their order (ascending) are unchanged.
- **Cost.** A chain of `n` equations needs about `n` passes (a pass peels the tail, and the
  head of the next pass), so the worst case stays quadratic as before; real bindings hold a handful.
- **Follow-up (not done): linear time.** A strongly-connected-components pass (Tarjan or
  Kosaraju) would make `cyclic` linear in nodes plus edges. The proof is the cost: Tarjan's
  low-link invariant and Kosaraju's finishing-order argument each need the same
  marked-set-and-stack machinery as `reaches` plus an argument about components, several times
  the size of A4a and A4b together. Peeling with a worklist and degree counts would make the
  pruning linear but leaves the per-node walk quadratic on a long chain between two cycles.
  Neither is worth it while a binding holds a handful of held equations; revisit if a scale test
  shows `cut_cycles` in a profile.
- **2026-12-07: `cyclic` removed (#968).** `cut_cycles` now builds a `LoopGraph` over the classes
  of type variables the held equations and the substitution join (#967) and calls `reaches` once
  per step that crosses an undecided entry, so `cyclic` and the lemmas only it used are gone from
  `unify/src/cycles.rs`. The linear-time follow-up above no longer applies.

### As built, A4c (`reheld_ty`)

- **What moved.** `inst::reheld_ty` and `reheld_row`, inside `verus!`, rename a scheme's type by a
  `Minted` renaming (the checker's `mapping` is the same table: a variable listed twice goes to
  the second). Each `Maybe` entry whose presence variable the renaming renames takes a field
  variable of its own from the store and appends a `HeldEq` (label, presence, own variable,
  renamed field, renamed rest) to a caller-supplied vector. `Inferer::reheld_ty` calls it, then
  notes each own variable's origin and calls `hold` on each equation in order; the old recursion
  is gone.
- **Specification.** `rh_typ(m, t, n)` (with `rh_args`, `rh_rw`) returns the renamed type, the id
  after, and the equations, threading the counter in the order the checker mints: the entry's
  field, its method, its rest, then its own variable. Proved: the result, the next id and the
  appended equations are `rh_typ`'s; `subst`, `row_subst`, kinds, row kinds, lacks and receiver
  definitions are untouched (`only_ids`). The counter is `take_id`'s own, saturating at
  `u32::MAX`, so the statement needs no condition on how many ids are left.
- **Not proved.** The plan also listed "undoing the replacement of each own variable by its
  equation's value gives `rn_typ`". Stating it needs a lookup of an equation by its own id, which
  is unsound for a scheme that mentions an id the store has not seen (such an id can equal an own
  id), or a positional pairing of equations with entries, which is a second spec of the same
  traversal. A unit test states it for the shapes the checker builds
  (`reholding_gives_each_renamed_entry_a_field_and_an_equation_in_the_order_made`); the
  equivalence run and the checker's held-equation tests cover the rest.
- **Trusted.** `copy_row` and `copy_label` (`external_body`), in the README table.

### Plan for A4c and A4d (as decided; both are built above)

- **A4c.** `reheld_ty` becomes `inst::reheld_ty(t, m, store, out)` over the renaming `Minted`
  already holds (the checker's `mapping` is the same renaming: quantified variables zipped with
  the fresh ones, a variable listed twice renamed to the second). Specification: a spec function
  `rh_typ(m, t, n)` returns the renamed type, the next free id and the equations, threading the
  counter in the order the checker mints: a `Maybe` entry's field first, then its method, then its
  rest, then the entry's own field variable; the equation is `(label, pres', own, field', rest')`.
  Proved: the result and the equations are `rh_typ`'s; the ids taken are consecutive from the
  store's next id; the substitution, kinds and lacks tables are untouched; undoing the
  replacement of each `own` by its equation's value gives `rn_typ(m, t)`. The span and the
  `Copied::Instance` tag stay in the checker, which fills them in from the returned equations.
  About the size of A1.
- **A4d.** Not the whole of `decide_held`: its end is `keep_field_type`, which calls the
  unverified `Unifier::unify` and reports errors, and `decide_absent`, which binds through the
  checker. What can be proved is the narrow fact that discharges the quantified-presence clause
  of `owed`: binding a presence variable to `ABSENT`, `PRESENT` or another variable never
  un-closes a symbol whose scheme ends in that variable, because the type it ends in only shrinks
  (`lemma_stable` with the binding classified by what it binds to). A verified `decide_absent`
  wrapper states that and calls `bind_ty`; the `unify` call and the error reporting stay trusted
  and go in the README table.
