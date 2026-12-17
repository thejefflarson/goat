(* Completeness of algorithm W, stage 7.9g3: the generalizing [let]'s comparison scheme
   (docs/archive/phase7-proof-plan.md).

   [gen_monoT] (Completeness/Conversion/GenMono.v) compares the derivation's generalization with an instance
   of the one the run builds, through a predicate [Pt] on the instance's images.  Over the
   fragment the comparison is [sch_leQ] (Completeness/Conversion/ImageClass.v), whose instances are in [PQ] and
   carry the presence, sort and row-kind facts the run's use of a scheme reads.  This file
   builds those from the derivation's instance and the run's images.

   - [teq_pf_er]: conversion preserves whether the representative is in the fragment, because
     [teq] relates a [mu] only to a [mu] and reorders or erases only rows.  So the images of the
     atoms of a type in the fragment, whose image is convertible to the derivation's type, have
     representatives in the fragment ([pf_img], Completeness/Fragment/LetRunContext.v).
   - [er_ap_lct]: a substitution of closed images keeps the representative closed.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Conversion.Representatives.
Require Import Goat.Completeness.Conversion.Schemes.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma spn_er : forall w, (forall A j, spn w j (erT A) <-> spn w j A).
Proof.
  intros w A. induction A as [ | | | | | A1 IH1 A2 IH2 | R | a | i | B IHB | v B IHB ]; intros j; cbn [erT spn]; try tauto.
  rewrite IH2. tauto.
Qed.

Lemma teq_spn : (forall A B, teq A B -> forall w j, spn w j A <-> spn w j B) /\
                (forall R R' : row, req R R' -> True).
Proof.
  apply teq_req_mutind; cbn [spn]; try (intros; tauto).
  - intros T1 T2 T1' T2' _ _ _ H2 w j. rewrite (H2 w (S j)). tauto.
  - intros T1 T3 T2 _ H1 _ H2 w j. rewrite (H1 w j), (H2 w j). tauto.
  - intros T2 T1 _ H w j. rewrite (H w j). tauto.
Qed.

Lemma pf_er : (forall T, pf T -> pf (erT T)) /\ (forall R, prf R -> prf (erR R)).
Proof.
  apply typ_row_mutind; cbn [pf prf erT erR]; try (intros; contradiction); try (intros; exact I).
  - intros A IHA B IHB [PA PB]. exact (conj (IHA PA) (IHB PB)).
  - intros R IH H. exact (IH H).
  - intros w A IH [PA Hn]. exact (conj (IH PA) (proj2 (spn_er w A 0) Hn)).
  - intros l T IHT R IHR [PT PR]. exact (conj (IHT PT) (IHR PR)).
  - intros l P IHP T IHT R IHR [PP [PT PR]]. destruct (is_abs P) eqn:E.
    + apply abs_is_bool in E. subst P. cbn [pf]. exact (conj I (conj I (IHR PR))).
    + exact (conj (IHP PP) (conj (IHT PT) (IHR PR))).
Qed.

Lemma teq_pf_er : (forall A B, teq A B -> (pf (erT A) <-> pf (erT B))) /\
                  (forall R R', req R R' -> (prf (erR R) <-> prf (erR R'))).
Proof.
  apply teq_req_mutind; cbn [erT erR pf prf]; try (intros; tauto).
  - intros w T T' H IH. rewrite IH.
    assert (Hs : spn w 0 (erT T) <-> spn w 0 (erT T')).
    { rewrite (spn_er w T 0), (spn_er w T' 0). exact (proj1 teq_spn T T' H w 0). }
    rewrite Hs. tauto.
  - intros l T1 T2 R T1' T2' R' H1 IH1 H2 IH2 H3 IH3.
    pose proof (teq_is_abs _ _ H1) as Ha. rewrite <- Ha.
    destruct (is_abs T1) eqn:E.
    + apply abs_is_bool in E. subst T1. assert (E' : is_abs T1' = true) by (rewrite <- Ha; reflexivity).
      apply abs_is_bool in E'. subst T1'. cbn [is_abs pf prf]. tauto.
    + cbn [pf prf]. tauto.
  - intros l T R. cbn [is_abs pf prf]. tauto.
  - intros l T R Hl. cbn [is_abs pf prf].
    split; [ intros [_ [_ H]]; exact H | intros H; exact (conj I (conj I H)) ].
  - intros l T1 T l' T' R Hne. destruct (is_abs T1) eqn:E.
    + apply abs_is_bool in E. subst T1. cbn [is_abs pf prf]. firstorder.
    + cbn [pf prf]. firstorder.
  - intros l T1 T l' T1' T' R Hne. destruct (is_abs T1) eqn:E, (is_abs T1') eqn:E'.
    + apply abs_is_bool in E. apply abs_is_bool in E'. subst T1 T1'. cbn [is_abs pf prf]. firstorder.
    + apply abs_is_bool in E. subst T1. cbn [is_abs pf prf]. firstorder.
    + apply abs_is_bool in E'. subst T1'. cbn [is_abs pf prf]. firstorder.
    + cbn [pf prf]. firstorder.
Qed.

Lemma er_ap_lct : forall st sr, lc_sub st sr ->
  (forall T k, lct k (erT T) -> lct k (erT (ap_typ st sr T))) /\
  (forall R k, lcr k (erR R) -> lcr k (erR (ap_row st sr R))).
Proof.
  intros st sr Hl. apply typ_row_mutind; cbn [erT erR ap_typ ap_row lct lcr];
    try (intros; exact I); try (intros; assumption).
  - intros A IHA B IHB k [HA HB]. exact (conj (IHA k HA) (IHB k HB)).
  - intros R IH k H. exact (IH k H).
  - intros a k _. exact (lct_mono _ 0 k (proj1 er_lc _ 0 (proj1 Hl a)) (Nat.le_0_l k)).
  - intros B IHB k H. exact (IHB (S k) H).
  - intros w A IH k H. exact (IH k H).
  - intros r k _. exact (lcr_mono _ 0 k (proj2 er_lc _ 0 (proj2 Hl r)) (Nat.le_0_l k)).
  - intros l T IHT R IHR k [HT HR]. exact (conj (IHT k HT) (IHR k HR)).
  - intros l P IHP T IHT R IHR k H.
    destruct (is_abs P) eqn:E.
    + apply abs_is_bool in E. subst P. cbn [ap_typ is_abs lct]. destruct H as [_ [_ HR]].
      exact (conj I (conj I (IHR k HR))).
    + destruct H as [HP [HT HR]].
      destruct (is_abs (ap_typ st sr P)) eqn:E2.
      * apply abs_is_bool in E2. rewrite E2. exact (conj I (conj I (IHR k HR))).
      * exact (conj (IHP k HP) (conj (IHT k HT) (IHR k HR))).
Qed.
