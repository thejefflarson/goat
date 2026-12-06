(* Completeness of algorithm W, stage 7.8ar: the cut hypothesis read at a substitution that
   agrees with the derivation's (docs/design/phase7-proof-plan.md, stage 7.8ag and the
   ruling after 7.8aq).

   Statement A's one named hypothesis, [CycleCutAll DT Sd], is stated of the substitution
   [Sd] of the whole derivation.  The induction's call at level [n] works with a
   substitution [Sg] that agrees with [Sd] up to [teqD]/[reqD] on the atoms below [n].
   [cut_of_agree] and [rcut_of_agree] read the premise of the binding leaves at [Sg] off
   [CycleCutAll DT Sd]: a variable [Sg] makes equal to a type below [n] that it occurs in is
   one [Sd] makes equal to it, so [Sd] cuts every presence on the way, and [Sg] agrees.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteCut.
Require Import Stdlib.Lists.List.

Section Agree.

Variable DT : denv.

Definition AgreeOld (n : nat) (Sg Sd : sub) : Prop :=
  (forall x, old n x -> teqD DT (sT Sg x) (sT Sd x)) /\ (forall q, old n q -> reqD DT (sR Sg q) (sR Sd q)).

Lemma cut_of_agree : forall n Sg Sd a T,
  CycleCutAll DT Sd -> AgreeOld n Sg Sd -> old n a -> pf T -> atT n T ->
  a `in` ftv_typ T -> teqD DT (sT Sg a) (apT Sg T) ->
  forall p, In p (occ_pres a T) -> sT Sg p = typ_Bool.
Proof.
  intros n Sg Sd a T Hc [Ax Aq] Ha HT [A1 A2] Hin Heq p Hp.
  assert (Hag : teqD DT (apT Sg T) (apT Sd T))
    by exact (proj1 (ap_cong_onD DT Sg Sd) T HT (fun x Hx => Ax x (A1 x Hx)) (fun q Hq => Aq q (A2 q Hq))).
  assert (HeqD : teqD DT (sT Sd a) (apT Sd T))
    by exact (teqD_trans _ _ _ _ (teqD_sym _ _ _ (Ax a Ha)) (teqD_trans _ _ _ _ Heq Hag)).
  pose proof (proj1 Hc a T Hin HeqD p Hp) as Hb.
  pose proof (Ax p (A1 p (occ_pres_ftv a T p Hp))) as Hpp. rewrite Hb in Hpp.
  exact (teqD_Bool_inv _ _ (teqD_sym _ _ _ Hpp)).
Qed.

Lemma rcut_of_agree : forall n Sg Sd r R,
  CycleCutAll DT Sd -> AgreeOld n Sg Sd -> old n r -> prf R -> atR n R ->
  r `in` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
  forall p, In p (rocc_pres_row r R) -> sT Sg p = typ_Bool.
Proof.
  intros n Sg Sd r R Hc [Ax Aq] Hr HR [A1 A2] Hin Heq p Hp.
  assert (Hag : reqD DT (apR Sg R) (apR Sd R))
    by exact (proj2 (ap_cong_onD DT Sg Sd) R HR (fun x Hx => Ax x (A1 x Hx)) (fun q Hq => Aq q (A2 q Hq))).
  assert (HeqD : reqD DT (sR Sd r) (apR Sd R))
    by exact (reqD_trans _ _ _ _ (reqD_sym _ _ _ (Aq r Hr)) (reqD_trans _ _ _ _ Heq Hag)).
  pose proof (proj2 Hc r R Hin HeqD p Hp) as Hb.
  pose proof (Ax p (A1 p (rocc_pres_row_ftv r R p Hp))) as Hpp. rewrite Hb in Hpp.
  exact (teqD_Bool_inv _ _ (teqD_sym _ _ _ Hpp)).
Qed.

End Agree.
