# Equi-recursive conversion in the calculus: design (S5)

Governed by ADR 0045 decision 5 and the 2026-12-14 amendment to ADR 0037. Issue #1086.

## Baseline

`core_corpus -- --certify` on `main` (a5ea9b07): accepted 32416, certified 32319, failed 97.
69 failures are `recursive type`; the other 28 are other causes (calculus gaps, one
`V_Conv` mismatch) and are out of scope for S5.

## What the metatheory leans on today

- `teq` (proofs/goat_ln.ott) has no unrolling equation, so `teq (Mu B) T` forces `T = Mu B'`.
  `teqD_Arrow_inv`, `teqD_Record_inv`, `teqD_Mu_teq` and the thirteen-odd `teq_*_inv` lemmas
  (`Calculus/Rows`, `Calculus/Conversion`, `Calculus/TagGroups`, `Soundness/Meta`'s `canon_*`) read that shape off a conversion.
- `typing` is inverted at `T_ConvD` in about 60 files (`Soundness/Meta`, `Calculus/Conversion`, `Soundness/Sound`, the
  `Examples/` files, `Calculus/SpreadRestrict`, the `Syntax/Groups/` files).
- `unroll_eq n` (`Calculus/Defs`, `Calculus/UnrollInv`, `Calculus/UnrollEqb`) already gives a bounded unrolling
  conversion, with observation-preservation inversion (`unroll_obs`) and a verified decision
  (`unroll_eqb_sound`). `T_Obj` uses it. It has no mu/mu congruence for unequal bodies, so
  it is incomplete for the coinductive case (`mu a. A -> a` against `mu b. A -> A -> b`).

## Chosen formulation (superseded 2026-12-16)

This section and "Plan" record the first design, which keeps `T_Fold` and `T_Unfold`. The
finding below shows it unsafe; "Decision 2026-12-16" replaces it.

A new relation `ceq` beside `teq`, not an edit of `teq`:

1. Semantic definition: two types are `ceq` when their head forms agree after unfolding
   guarded `mu`s, and their components are `ceq` (greatest fixed point, over contractive
   types). `teq` (rows, presence, reordering) is the base, so row equivalence is not redone.
2. The rule: `T_ConvR` (or `T_ConvD` over `ceq` of the normal forms): `typing e T`, `ceq T T'`
   gives `typing e T'`. `T_Fold` and `T_Unfold` stay; every existing derivation stays valid.
3. Decision (for the certificate checker): Brandt and Henglein's algorithm, an inductive
   judgment with an assumption set of pairs; its soundness against the semantic `ceq` is the
   Rocq bridge lemma the cert crate mirrors (as `proofs/Certificate/CanonicalForms.v` does for `teq`).

Why not extend `teq` in place: every `teq` inversion (`teq (Arrow ..) T` gives `T` an arrow)
becomes false, and the Rocq completeness files that invert `teq` break with it. Why not
bounded `unroll_eq` alone: incomplete for mu against mu with different bodies.

## Re-proof obligations (inversion lemmas)

| Lemma family | New statement |
| --- | --- |
| `canon_arrow`, `canon_record`, `canon_grp`, `canon_mu` | conclude from `ceq T (Arrow ..)` that `T` unfolds to an arrow; the value is still a lambda by induction on typing |
| `abs_inv`, `app_inv`, `proj_inv`, `unfold_inv`, `match_inv` | conversion yields `ceq`, not `teqD` equality, of components (injectivity of constructors under `ceq`) |
| `typing_tsubst_gen_mut`, `typing_weaken` | one `T_ConvR` case; needs `ceq` closed under `ap_typ` (`ap_open_mut` already commutes unrolling with substitution) |
| `sat` lemmas (`teqD_sat`) | `sat` of a `mu` is `k_Any` only, so `ceq` preserves `k_Any` and `k_Literal` sat by head observation |

## Plan (superseded 2026-12-16)

- PR 1 (this): baseline, design, ADR note. No proof or checker change.
- PR 2: `proofs/Calculus/Equi.v` (definition, refl/sym/trans, congruence, `ap` closure, unfold equation,
  head inversions) and the `T_ConvR` rule with the re-proved metatheory. No new axioms; the
  `check-assumptions` count (45) must not grow.
- PR 3: `cert/src/spec/`, the exec decision with a Verus proof, a Rocq bridge lemma, and
  the exporter, to take the 69 to 0.

## Finding from PR 2: `typing_eq` with `T_Fold`/`T_Unfold` kept is unsafe

The orchestrator's ruling on PR #1103 puts the conversion in a new relation `typing_eq`
holding every `typing` constructor plus `T_ConvR` over `ceq`, leaving `typing` and `teq`
alone. Safety for that relation is false, so the Coq work stopped before any definition
landed.

Counterexample. Take `B = Arrow Int Int`. It has no `Bvar`, so `guarded B` and
`lct 0 (Mu B)` hold vacuously.

1. `T_Abs`, `T_Var` give `e_abs (e_fvar_b 0) : Arrow Int Int`, which is
   `open_typ 0 (Mu B) B`.
2. `T_Fold` gives `e_fold (e_abs (e_fvar_b 0)) : Mu (Arrow Int Int)`.
3. `ceq (Mu (Arrow Int Int)) (Arrow Int Int)` holds by one unfolding, so `T_ConvR` gives
   the `e_fold` term the type `Arrow Int Int`.
4. `T_App` with `e_num 1` types `e_app (e_fold (e_abs (e_fvar_b 0))) (e_num 1) : Int`.

At runtime `e_fold v` is a value (`v_fold`) and the only application rules are `st_beta`
(needs `e_abs`), `st_app1` and `st_app2` (need a step in a subterm). No `htraps` rule
applies. The term is neither a value, nor steps, nor traps: progress fails.

The cause is that `fold` and `unfold` are runtime boxes. Under an equi-recursive conversion a
box can sit at a type whose head is not `Mu`, and no canonical-forms lemma can recover a
lambda from it. The ratified decision ("`T_Fold` and `T_Unfold` stay") and the ruling's
`typing_eq` both keep the boxes, so both inherit the failure. `typing`'s own `teq`-based
conversion is safe only because `teq (Mu B) T` forces `T = Mu B'`.

Ways out, each needing a decision above this PR:

- **Fold-free `typing_eq`.** Omit `T_Fold` and `T_Unfold` (and so every term containing
  `e_fold` or `e_unfold`). Prove `typing e T` implies `typing_eq e T` for fold-free `e`.
  The exporter emits no folds, so the certificate only needs this fragment. Reduction
  preserves fold-freeness. Safety is then plausible, but it needs the soundness development
  (progress, the inversion lemmas, `typing_tsubst_gen_mut`, weakening, substitution,
  preservation) re-proved for the new relation, several thousand lines.
- **Transparent boxes.** Change the semantics so `e_fold v` and `e_unfold v` erase, which
  edits `step` and every theorem over it. This contradicts "no existing theorem's
  statement changes".
- **Restrict `ceq`.** Never unfold a `Mu` against a non-`Mu` head. That is the existing
  iso-recursive calculus and does not fix the 69 corpus failures.

## Stop conditions recorded

A premise of an existing rule changing, a type-safety failure for the new rule, or a new axiom
halts S5 and goes to the owner.

## Decision 2026-12-16: fold-free equi-recursion

The owner chose the first way out above. The pieces:

- `ceq`, an equality under which `mu B` equals its unfolding (`proofs/Calculus/Equi.v`, this PR).
- `typing_eq`, a new typing relation with every `typing` constructor except `T_Fold` and
  `T_Unfold`, plus a conversion rule over `ceq` (PR 2).
- Type safety re-proved for `typing_eq`, and `typing e T` implies `typing_eq e T` when `e` has no
  `fold` or `unfold` (PR 2).
- The exporter emits conversions where it would emit folds, and the certificate checker decides
  `ceq` (PR 3).
- `typing`, `teq` and the `Complete*` development stay as they are. ADR 0045 decision 5 carries
  the amendment.

### The definition of `ceq`

`ceq` is a greatest fixed point, defined as the union of all bisimulations so that it needs no
Rocq coinduction and no axiom: `ceq a b` holds when some relation `S` containing `(a, b)` is a
bisimulation, and `S` is one when `step S x y` holds of every pair in it. One round, `step S a b`,
says:

- every head of `a` is matched by a head of `b`, and the other way round, where `hnf T H` means
  `T` unrolls through its leading `mu`s to the head `H`, which is not a `mu`; and
- two matched heads `H`, `H'` satisfy `cteq S H H'`.

`cteq S` is the equality of two heads in one layer. Its rules are `teq` (all the base types, the
type variable and index heads, and every row rearrangement), arrow and group congruence with `S`
on the components, record congruence `crq S` (the rows are equal up to `req`, with `S` on each
entry's types), and symmetry and transitivity. A `mu` with no head, such as `mu a. a`, matches
only another headless type.

Why this formulation:

1. Reflexivity, symmetry and transitivity of `ceq` are three short coinductions. Putting
   symmetry and transitivity into `cteq` as rules is what makes them short: composing two
   bisimulations needs no commuting lemma between `req` and the component relation.
2. The unfolding equation is one step and holds for every `B`, guarded or not.
3. `teq` is a rule, so `teq -> ceq` is immediate and rows (reordering, presence, absent
   entries) are not redone.
4. Inversion is a lemma about heads (`ceq_hnf_hrel`): matched heads are built by the same
   constructor with `ceq` on the components. The arrow, group, record and clash lemmas below
   are corollaries. The statement is about `hnf`, not about the syntax of the two types, because
   a recursive type has an arrow head only after unrolling.
5. An observation-based definition (`ceq T T'` iff every finite path agrees) would have to
   re-derive row equivalence at every path. The bounded `unroll_eq` does not relate
   `mu a. Int -> a` to `mu b. Int -> Int -> b`; `ceq_streams` proves `ceq` does.

Two conventions to know:

- A presence entry in a `Maybe` row is related by `ceq`, but `req_abs` (drop an absent entry
  whose label the rest lacks) still reads the literal `Bool`. So `Maybe l (mu a. Bool) T R` is
  not dropped. This makes `ceq` smaller than a full semantic equality, which is the safe
  direction.
- `ceq` is defined on all types, including types with free indices, but the substitution lemmas
  below need no closure hypothesis only because they substitute type variables, never indices.
  `open_typ` does not shift, so unrolling a `mu` with a free index can capture it; no lemma
  here unrolls an open type for that reason.

### The lemma interface for PR 2

All in `proofs/Calculus/Equi.v`, assumption-free (`Print Assumptions` says "Closed under the global
context").

| Lemma | Statement |
| --- | --- |
| `ceq_refl`, `ceq_sym`, `ceq_trans` | `ceq` is an equivalence |
| `ceq_teq` | `teq T T'` gives `ceq T T'` |
| `ceqD_teqD`, `ceqD_refl`, `ceqD_sym`, `ceqD_trans` | `ceqD D T T'` is `ceq (nfT D T) (nfT D T')`; it contains `teqD` and is an equivalence |
| `ceq_unfold`, `ceq_fold` | `ceq (Mu B) (open_typ 0 (Mu B) B)` and its converse, for every `B` |
| `ceq_unroll_iff` | `ceq (Mu B) (Mu B')` iff the unrollings are `ceq` |
| `ceq_arrow`, `ceq_grp`, `ceq_record` | congruence for the three constructors; `ceq_record` takes `crow` |
| `crow_refl`, `crow_sym`, `crow_trans`, `crow_req`, `crow_ext`, `crow_maybe` | `crow R R'` (`crq ceq`) is an equivalence on rows containing `req`, congruent on entries |
| `ceq_ap`, `crow_ap` | closure under `ap_typ st sr` and `ap_row st sr` for `lc_sub st sr`, with no closure hypothesis on the types |
| `hnf_ap` | unrolling commutes with substitution |
| `ceq_hnf_hrel` | `ceq a b` and `hnf a H` give `hnf b H'` with `H`, `H'` built by the same constructor and `ceq` on the components |
| `ceq_arrow_inv`, `ceq_grp_inv`, `ceq_record_inv` | the arrow, group and record forms of the above |
| `ceq_Arrow_inv`, `ceq_Grp_inv`, `ceq_Record_inv` | `ceq (Arrow A B) (Arrow A' B')` gives `ceq A A'` and `ceq B B'`; likewise group and (as `crow`) record |
| `ceq_head_tag`, `ceq_arrow_record`, `ceq_arrow_grp`, `ceq_record_grp`, `ceq_arrow_base_head` | clashes: `ceq a b` with `hnf a H`, `hnf b H'` gives `thead_tag H = thead_tag H'` |
| `ceqD_Arrow_inv`, `ceqD_Grp_inv`, `ceqD_Record_inv` | the same at `nfT` |
| `hnf_mu_body` | `Mu B` has the head `open_typ 0 (Mu B) B` when `B` is neither a `mu` nor an index |
| `ceq_streams` | `ceq (Mu (Int -> a)) (Mu (Int -> Int -> a))`, which `unroll_eq` cannot relate |

What PR 2 still has to prove, because it does not hold or is not in this PR:

- **`ceq` is not closed under `nfT`.** Take `D` with a row variable `r` that lacks `l`,
  `B = Arrow (Record (Ext f (Bvar 0) (Maybe l Bool Int (Var r)))) Int`. Then `Mu B` unrolls to an
  arrow, and `nfT D` of that arrow drops the absent entry, because `rlacksD` reads `r`'s kind.
  But `nfT D (Mu B) = Mu B` (`nfT` stops at a `mu`), and no `ceq` rule drops the entry, because
  `req_abs` needs `rlacks l (Var r) = true`. So `ceqD D (Mu B) (open_typ 0 (Mu B) B)` can fail.
  The rule for PR 2 should therefore have two conversions, `ceq` (no `D`, includes unfolding) and
  the existing `teqD`, applied one after the other. `ceqD` stays defined as asked and holds
  every statement it can.
- **A mu congruence over `ceq` on open bodies is not stated.** `ceq (Mu B) (Mu B')` from
  `ceq B B'` needs an unrolling of types with free indices, and `open_typ` captures those. The
  needed content is covered by `ceq_unroll_iff`, `ceq_ap` and `ceq_teq` (which gives
  `teq B B'` to `ceq (Mu B) (Mu B')`). A version over a fresh type variable is possible if PR 2
  finds it needs one.
- **Row lookup under `crow`.** The statement `crow R R'` and `rm l R T R0` give `T'`, `R0'` with
  `rm l R' T' R0'`, `ceq T T'` and `crow R0 R0'` is the analogue of the `Calculus/Rows` label-surfacing
  lemmas. It is the one inversion `T_Proj` and `T_Restrict` will want, and needs the two-sided
  statement of `teq_shape` to go through symmetry.
- **Productivity of a closed `mu`.** A guarded closed `Mu B` can still have no head (`B` is a
  `mu` whose own body is its own index), so `hnf` existence is a hypothesis, or a side condition
  on the types the exporter emits, not a theorem about `guarded`.

### Plan

- PR 1: `proofs/Calculus/Equi.v` and this note.
- PR 2 (below): `typing_eq`, its conversion, type safety, and `typing` implies `typing_eq` on
  fold-free terms.
- PR 3: `vtyping`, the Verus decision for `ceq`, the Rocq bridge lemma, and the exporter, to
  take the 69 recursive failures to 0.

## PR 2: `typing_eq` and its safety

All assumption-free (`Print Assumptions` says "Closed under the global context").
About 3500 lines over `proofs/Calculus/ConvEq.v`, `proofs/Calculus/TypingEq.v`, `proofs/Soundness/TypingEqMeta.v`,
`proofs/Calculus/TypingEqSpread.v`, `proofs/Calculus/TypingEqSubst.v` and `proofs/Soundness/TypingEqSound.v`.

### One conversion, `geq D`, not two rules

The ruling asked for two conversion rules, `T_ConvR` over `ceq` and the existing `teqD` rule.
`typing_eq` has one rule, `TQ_Conv`, over `geq D` (`proofs/Calculus/ConvEq.v`), and `TQ_ConvD` (over
`teqD`) and `TQ_Conv_teq` are lemmas. Reason: two rules compose in any order, so every
inversion would have to read a head off a chain of mixed conversions. A single relation that
contains both has head inversions directly. `geq D` is the greatest fixed point of the game
of `proofs/Calculus/Equi.v` with `teqD D` as the base of a round: both sides unroll through their leading
`mu`s to a head (`hnf`), and the heads are related by `teqD D` or, for an arrow, by the same
constructor with `geq D` on the components.

### Deviation: records and tag groups are rigid in `geq`

`geq D` does not contain `ceq` (and `ceq` does not contain `teqD D`, which reads the row environment). A record, a base type, a variable and a
tag group are compared by `teqD D` alone, so their component types are equal up to `teq`, not up
to unrolling. `mu a. {f: a}` against `{f: mu a. {f: a}}` is still `geq` (one unrolling, the
heads are the same record), but `{f: mu a. {f: a}}` against `{f: {f: mu a. {f: a}}}` is not.
Two reasons:

1. Congruence of `ceq` under a record needs `crow`, and the row lemmas the safety proof leans
   on (`req_surface`, `presence_inv`, `rm_req`) are about `req`, not `crow`. A presence entry
   `Maybe l P T R` related by `ceq` with `P` a `mu` that unrolls to `Unit` breaks every one of
   them, since `pi`, `rm` and `req_pre` read the literal `Unit`.
2. `tag_payload w Ts tg` is a record built from `Ts`; congruence of `geq` in `Ts` through it needs
   the same.

With records and groups rigid, every row lemma is reused unchanged. The cost is completeness of
the certificate, not soundness: PR 3 either shows the exporter's conversions stay inside `geq`
(they do when no conversion is needed under a record or a tag group), or extends `geq` with a
record congruence and proves the row lemmas for `crow`. DECISION NEEDED, recorded in the PR.

### What was proved

| Theorem | Statement |
| --- | --- |
| `typing_eq` | `typing` without `T_Fold` and `T_Unfold`, converting over `geq D` |
| `typing_typing_eq` | `typing D G e T -> fold_free e -> typing_eq D G e T` |
| `progress_q`, `progress_host_q` | a closed (host-context) `typing_eq` term is a value, steps, or traps |
| `preservation_q`, `preservation_host_q` | `typing_eq D G e T`, a step: `typing_eq D G e' T` |
| `soundness_q`, `soundness_host_q` | the combined statement |
| `soundness_fold_free` | `typing d_any nil e T`, `fold_free e`, a run to `e'`: `e'` is a value, steps, or traps |
| `no_fold_q`, `no_unfold_q` | a term with `fold` or `unfold` has no `typing_eq` derivation |
| `geq_*` (`proofs/Calculus/ConvEq.v`) | equivalence, contains `teqD`, unfolds `mu`, head inversions, closed under substitution and equal environments |

The counterexample of #1104 cannot be written in `typing_eq`: `e_fold f` has no derivation.
`unrolled_identity` types the identity at `mu (Int -> Int)` by one conversion.

Reduction does not need to preserve `fold_free`: `typing_eq` has no rule for a `fold`, so a
`typing_eq` derivation already says the term has none, and `preservation_q` stays inside it.

### How the proof is built

The soundness proof of `proofs/Soundness/Meta.v`, `proofs/Calculus/SpreadRestrict.v`, `proofs/Calculus/Subst.v` and `proofs/Soundness/Sound.v` is re-run
over `typing_eq`. It is not generic in the conversion: those lemmas are inductions on the
`typing` inductive, so a second inductive needs its own copies. What carries over unchanged is
everything that does not induct on `typing`: `tsubst_gen_core`, `tr_compat`, the row and `nfT`
lemmas, `teqD_ap`, `teqD_tag_payload`, `rec_zip`, and the cofinite machinery. In the copies the
conversion case is `TQ_Conv` with `geq_ap`, `geq_pw`, `geq_trans`; canonical forms
(`canon_*_q`) take a `geq` to the target type, with a clash by `thead_tag` through `hnf`; the
`mu` case of `cmp_total` reduces the type to its head first (`canon_hnf_q`).

### Remaining for PR 3

- `vtyping` (`proofs/Certificate/VTyping.v`) with a `V_ConvR` into `typing_eq`.
- A Verus spec and an exec decision for `ceq`, with a Rocq bridge to `ceq`, and the choice
  above: rigid records in `geq`, or `crow` with the row lemmas.
- The exporter emits a conversion where it emitted a `fold`, and drops `unfold`.
