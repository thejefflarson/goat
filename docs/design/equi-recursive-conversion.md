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

## Stop conditions recorded

A premise of an existing rule changing, a type-safety failure for the new rule, or a new axiom
halts S5 and goes to the owner.
