# Equi-recursive conversion in the calculus: design (S5, first PR)

Governed by ADR 0045 decision 5 and the 2026-12-14 amendment to ADR 0037. Issue #1086.

## Baseline

`core_corpus -- --certify` on `main` (a5ea9b07): accepted 32416, certified 32319, failed 97.
69 failures are `recursive type`; the other 28 are other causes (calculus gaps, one
`V_Conv` mismatch) and are out of scope for S5.

## What the metatheory leans on today

- `teq` (proofs/goat_ln.ott) has no unrolling equation, so `teq (Mu B) T` forces `T = Mu B'`.
  `teqD_Arrow_inv`, `teqD_Record_inv`, `teqD_Mu_teq` and the thirteen-odd `teq_*_inv` lemmas
  (GoatRows, GoatConv, GoatTags, GoatMeta's `canon_*`) read that shape off a conversion.
- `typing` is inverted at `T_ConvD` in about 60 files (GoatMeta, GoatConv, GoatSound, the
  Phase files, GoatMethods, GoatSpread, the Group files).
- `unroll_eq n` (GoatDefs, GoatUnrollInv, GoatUnrollEqb) already gives a bounded unrolling
  conversion, with observation-preservation inversion (`unroll_obs`) and a verified decision
  (`unroll_eqb_sound`). `T_Obj` uses it. It has no mu/mu congruence for unequal bodies, so
  it is incomplete for the coinductive case (`mu a. A -> a` against `mu b. A -> A -> b`).

## Chosen formulation

A new relation `ceq` beside `teq`, not an edit of `teq`:

1. Semantic definition: two types are `ceq` when their head forms agree after unfolding
   guarded `mu`s, and their components are `ceq` (greatest fixed point, over contractive
   types). `teq` (rows, presence, reordering) is the base, so row equivalence is not redone.
2. The rule: `T_ConvR` (or `T_ConvD` over `ceq` of the normal forms): `typing e T`, `ceq T T'`
   gives `typing e T'`. `T_Fold` and `T_Unfold` stay; every existing derivation stays valid.
3. Decision (for the certificate checker): Brandt and Henglein's algorithm, an inductive
   judgment with an assumption set of pairs; its soundness against the semantic `ceq` is the
   Rocq bridge lemma the cert crate mirrors (as `GoatCanon.v` does for `teq`).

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

## Plan

- PR 1 (this): baseline, design, ADR note. No proof or checker change.
- PR 2: `GoatEqui.v` (definition, refl/sym/trans, congruence, `ap` closure, unfold equation,
  head inversions) and the `T_ConvR` rule with the re-proved metatheory. No new axioms; the
  `check-assumptions` count (45) must not grow.
- PR 3: `cert/src/spec.rs`, the exec decision with a Verus proof, a Rocq bridge lemma, and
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
