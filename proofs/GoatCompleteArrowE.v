(* Completeness of algorithm W, stage 7.8ak (fifth slice of the induction): the arrow and
   group cases at [PkgF] (docs/design/phase7-proof-plan.md).

   [unify_tD] on two arrows unifies the arguments, then the results read through the first
   step.  [pkg_next_T] says what that second call needs of a type [T] after a step: it is
   in the fragment over the new atoms, satisfies the field condition and the D-lacks
   invariant, and the old substitution's image of [T] is [teqD] to the new one's of the
   image.  [arrow_second_call] applies it to the two results and turns the old
   [teqD] of the arrows into the [teqD] the second call is stated at.  The arrow case's
   package is then [PkgF_comp] of the two calls'.  The group case reads the contents at the
   same step ([grp_inv]).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteUnifyE.

Section Arrow.

Variable DT : denv.

Lemma PkgF_PkgD : forall D Sg n s D' n' S2, PkgF DT D Sg n s D' n' S2 -> PkgD DT Sg n s D' n' S2.
Proof. intros D Sg n s D' n' S2 H. exact (proj1 (proj1 H)). Qed.

(* What a call after a step reads of a type. *)
Lemma pkg_next_T : forall D Sg n s D' n' S2 T,
  PkgF DT D Sg n s D' n' S2 -> pf T -> atT n T -> psA Sg T -> af DT Sg T -> ldT D Sg T ->
  pf (apT s T) /\ atT n' (apT s T) /\ psA S2 (apT s T) /\ af DT S2 (apT s T) /\
  ldT D' S2 (apT s T) /\ teqD DT (apT Sg T) (apT S2 (apT s T)).
Proof.
  intros D Sg n s D' n' S2 T Pk HT AT PT FT LT.
  destruct (pkg_apD_T DT Sg n s D' n' S2 T (PkgF_PkgD _ _ _ _ _ _ _ Pk) HT AT PT) as (A & B & C).
  exact (conj A (conj B (conj C (conj (pkg_afF_T DT D Sg n s D' n' S2 T Pk HT AT FT)
    (conj (pkg_ldE_T DT D Sg n s D' n' S2 T (proj1 Pk) HT AT LT)
          (pkg_facD_T DT Sg n s D' n' S2 T (PkgF_PkgD _ _ _ _ _ _ _ Pk) HT AT)))))).
Qed.

(* The second call of an arrow: the results after the argument step, with the old
   [teqD] of the results moved across it. *)
Lemma arrow_second_call : forall D Sg n s1 D1 n1 S2 B B',
  PkgF DT D Sg n s1 D1 n1 S2 ->
  pf B -> pf B' -> atT n B -> atT n B' -> psA Sg B -> psA Sg B' ->
  af DT Sg B -> af DT Sg B' -> ldT D Sg B -> ldT D Sg B' ->
  teqD DT (apT Sg B) (apT Sg B') ->
  pf (apT s1 B) /\ pf (apT s1 B') /\ atT n1 (apT s1 B) /\ atT n1 (apT s1 B') /\
  psA S2 (apT s1 B) /\ psA S2 (apT s1 B') /\ af DT S2 (apT s1 B) /\ af DT S2 (apT s1 B') /\
  ldT D1 S2 (apT s1 B) /\ ldT D1 S2 (apT s1 B') /\
  teqD DT (apT S2 (apT s1 B)) (apT S2 (apT s1 B')).
Proof.
  intros D Sg n s1 D1 n1 S2 B B' Pk HB HB' AB AB' PB PB' FB FB' LB LB' Heq.
  destruct (pkg_next_T D Sg n s1 D1 n1 S2 B Pk HB AB PB FB LB) as (a1 & a2 & a3 & a4 & a5 & a6).
  destruct (pkg_next_T D Sg n s1 D1 n1 S2 B' Pk HB' AB' PB' FB' LB') as (b1 & b2 & b3 & b4 & b5 & b6).
  exact (conj a1 (conj b1 (conj a2 (conj b2 (conj a3 (conj b3 (conj a4 (conj b4 (conj a5 (conj b5
    (teqD_trans _ _ _ _ (teqD_sym _ _ _ a6) (teqD_trans _ _ _ _ Heq b6)))))))))))).
Qed.

(* The arrow's two argument types and two result types, from the arrows. *)
Lemma arrow_inv : forall A B A' B' Sg,
  teqD DT (apT Sg (typ_Arrow A B)) (apT Sg (typ_Arrow A' B')) ->
  teqD DT (apT Sg A) (apT Sg A') /\ teqD DT (apT Sg B) (apT Sg B').
Proof.
  intros A B A' B' Sg H.
  change (apT Sg (typ_Arrow A B)) with (typ_Arrow (apT Sg A) (apT Sg B)) in H.
  change (apT Sg (typ_Arrow A' B')) with (typ_Arrow (apT Sg A') (apT Sg B')) in H.
  destruct (teqD_Arrow_inv _ _ _ _ H) as (A2 & B2 & E & H1 & H2). injection E as <- <-.
  exact (conj H1 H2).
Qed.

(* A tag group's hypotheses are its contents'. *)
Lemma grp_inv : forall D Sg n w A A',
  pf (typ_Grp w A) -> pf (typ_Grp w A') -> atT n (typ_Grp w A) -> atT n (typ_Grp w A') ->
  psA Sg (typ_Grp w A) -> psA Sg (typ_Grp w A') -> af DT Sg (typ_Grp w A) -> af DT Sg (typ_Grp w A') ->
  ldT D Sg (typ_Grp w A) -> ldT D Sg (typ_Grp w A') ->
  teqD DT (apT Sg (typ_Grp w A)) (apT Sg (typ_Grp w A')) ->
  pf A /\ pf A' /\ atT n A /\ atT n A' /\ psA Sg A /\ psA Sg A' /\ af DT Sg A /\ af DT Sg A' /\
  ldT D Sg A /\ ldT D Sg A' /\ teqD DT (apT Sg A) (apT Sg A').
Proof.
  intros D Sg n w A A' [HA _] [HA' _] AT AT' PA PA' FA FA' LA LA' H.
  change (apT Sg (typ_Grp w A)) with (typ_Grp w (apT Sg A)) in H.
  change (apT Sg (typ_Grp w A')) with (typ_Grp w (apT Sg A')) in H.
  exact (conj HA (conj HA' (conj AT (conj AT' (conj PA (conj PA' (conj FA (conj FA' (conj LA (conj LA'
    (teqD_Grp_teq _ _ _ _ H))))))))))).
Qed.

End Arrow.
