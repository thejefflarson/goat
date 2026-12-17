(* What [unroll_eq] preserves (ADR 0034, proof addendum).

   [unroll_eq] is symmetric and transitive through arbitrary middle types, so
   its derivations have no shape to invert.  What it does have is a set of
   observations that every rule preserves.  [Unf Q T] says T satisfies Q after
   unrolling some leading [mu]s.  Three observations are built on it:

     [OU T]     T is [Unit] after unrolling      (a row entry's presence)
     [OL l T]   T is a record with a present [l] field after unrolling
     [OD l T]   T is an arrow whose domain satisfies [OL l]

   [unroll_obs] says [unroll_eq] preserves all three, and [obs_teqD] says the
   same of [teqD], the conversion typing uses.  A record literal's method
   type [T] is [unroll_eq] to a function from the receiver, so [OD] reads
   which fields the receiver has off the method's type, whatever middle types
   the equality went through.

   Assumption-free (no axioms, no admits). *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.

(* ---- unrolling at the head ---- *)

Inductive Unf (Q : typ -> Prop) : typ -> Prop :=
 | Unf_here : forall T, Q T -> Unf Q T
 | Unf_mu : forall B, Unf Q (open_typ 0 (typ_Mu B) B) -> Unf Q (typ_Mu B).

Lemma Unf_not_mu : forall Q T, (forall B, T <> typ_Mu B) -> (Unf Q T <-> Q T).
Proof.
  intros Q T Hn. split; intros H.
  - inversion H; subst; [ assumption | exfalso; eapply Hn; reflexivity ].
  - apply Unf_here. exact H.
Qed.

Lemma Unf_mu_iff : forall Q B, (forall B', ~ Q (typ_Mu B')) ->
  (Unf Q (typ_Mu B) <-> Unf Q (open_typ 0 (typ_Mu B) B)).
Proof.
  intros Q B Hq. split; intros H.
  - inversion H; subst; [ exfalso; eapply Hq; eassumption | assumption ].
  - apply Unf_mu. exact H.
Qed.

(* Unrolling the two sides of [teq] reaches the same observations: [teq] has no
   unrolling rule, so equal mus have equal bodies and equal unrollings. *)
Lemma Unf_teq : forall Q, (forall T T', teq T T' -> Q T -> Q T') ->
  forall T, Unf Q T -> forall T', teq T T' -> Unf Q T'.
Proof.
  intros Q HQ T H. induction H as [T HT | B H IH]; intros T' Ht.
  - apply Unf_here. eapply HQ; eassumption.
  - destruct (teq_Mu_inv _ _ Ht) as (B' & -> & _). apply Unf_mu. apply IH.
    apply teq_unroll. exact Ht.
Qed.

Lemma Unf_teq_iff : forall Q, (forall T T', teq T T' -> Q T -> Q T') ->
  forall T T', teq T T' -> (Unf Q T <-> Unf Q T').
Proof.
  intros Q HQ T T' H. split; intros Hu.
  - eapply Unf_teq; eassumption.
  - eapply Unf_teq; [ exact HQ | exact Hu | apply teq_sym; exact H ].
Qed.

(* ---- the observations ---- *)

Definition QU (T : typ) : Prop := T = typ_Unit.
Definition OU : typ -> Prop := Unf QU.

(* A present entry: an [Ext], or a [Maybe] whose presence is [Unit]. *)
Fixpoint rpres_unroll_inv (l : label) (R : row) {struct R} : Prop :=
  match R with
  | row_Empty => False
  | row_Var _ => False
  | row_Ext l' _ R' => l = l' \/ rpres_unroll_inv l R'
  | row_Maybe l' P _ R' => (l = l' /\ OU P) \/ rpres_unroll_inv l R'
  end.

Definition QR (l : label) (T : typ) : Prop := exists R, T = typ_Record R /\ rpres_unroll_inv l R.
Definition OL (l : label) : typ -> Prop := Unf (QR l).

Definition QA (l : label) (T : typ) : Prop := exists A B, T = typ_Arrow A B /\ OL l A.
Definition OD (l : label) : typ -> Prop := Unf (QA l).

Definition obs (T T' : typ) : Prop :=
  (OU T <-> OU T') /\ (forall l, OL l T <-> OL l T') /\ (forall l, OD l T <-> OD l T').

Lemma obs_refl : forall T, obs T T.
Proof. intros T. repeat split; intros; tauto. Qed.

Lemma obs_sym : forall T T', obs T T' -> obs T' T.
Proof.
  intros T T' (H1 & H2 & H3). split; [ | split ]; intros; [ symmetry; apply H1 | symmetry; apply H2 | symmetry; apply H3 ].
Qed.

Lemma obs_trans : forall T1 T2 T3, obs T1 T2 -> obs T2 T3 -> obs T1 T3.
Proof.
  intros T1 T2 T3 (A1 & A2 & A3) (B1 & B2 & B3). split; [ | split ]; intros.
  - rewrite A1. apply B1.
  - rewrite A2. apply B2.
  - rewrite A3. apply B3.
Qed.

Lemma obs_OL : forall T T', obs T T' -> forall l, OL l T <-> OL l T'.
Proof. intros T T' H. exact (proj1 (proj2 H)). Qed.

Lemma obs_OD : forall T T', obs T T' -> forall l, OD l T <-> OD l T'.
Proof. intros T T' H. exact (proj2 (proj2 H)). Qed.

Arguments obs_OL {T T'} _ _.
Arguments obs_OD {T T'} _ _.

(* ---- heads other than [mu] ---- *)

Lemma OU_unit : OU typ_Unit.
Proof. apply Unf_here. reflexivity. Qed.

Lemma OU_bool : ~ OU typ_Bool.
Proof. intros H. apply (Unf_not_mu QU) in H; [ discriminate H | intros B; discriminate ]. Qed.

Lemma OU_arrow : forall A B, ~ OU (typ_Arrow A B).
Proof. intros A B H. apply (Unf_not_mu QU) in H; [ discriminate H | intros B'; discriminate ]. Qed.

Lemma OU_record : forall R, ~ OU (typ_Record R).
Proof. intros R H. apply (Unf_not_mu QU) in H; [ discriminate H | intros B'; discriminate ]. Qed.

Lemma OU_grp : forall w A, ~ OU (typ_Grp w A).
Proof. intros w A H. apply (Unf_not_mu QU) in H; [ discriminate H | intros B'; discriminate ]. Qed.

Lemma OL_record : forall l R, OL l (typ_Record R) <-> rpres_unroll_inv l R.
Proof.
  intros l R. unfold OL. rewrite Unf_not_mu; [ | intros B; discriminate ].
  split; [ intros (R' & E & H); inversion E; subst; exact H | intros H; exists R; split; [ reflexivity | exact H ] ].
Qed.

Lemma OL_arrow : forall l A B, ~ OL l (typ_Arrow A B).
Proof.
  intros l A B H. apply (Unf_not_mu (QR l)) in H; [ | intros B'; discriminate ].
  destruct H as (R & E & _). discriminate E.
Qed.

Lemma OL_grp : forall l w A, ~ OL l (typ_Grp w A).
Proof.
  intros l w A H. apply (Unf_not_mu (QR l)) in H; [ | intros B'; discriminate ].
  destruct H as (R & E & _). discriminate E.
Qed.

Lemma OD_arrow : forall l A B, OD l (typ_Arrow A B) <-> OL l A.
Proof.
  intros l A B. unfold OD. rewrite Unf_not_mu; [ | intros B'; discriminate ].
  split; [ intros (A' & B' & E & H); inversion E; subst; exact H | intros H; exists A, B; split; [ reflexivity | exact H ] ].
Qed.

Lemma OD_record : forall l R, ~ OD l (typ_Record R).
Proof.
  intros l R H. apply (Unf_not_mu (QA l)) in H; [ | intros B'; discriminate ].
  destruct H as (A & B & E & _). discriminate E.
Qed.

Lemma OD_grp : forall l w A, ~ OD l (typ_Grp w A).
Proof.
  intros l w A H. apply (Unf_not_mu (QA l)) in H; [ | intros B'; discriminate ].
  destruct H as (A' & B & E & _). discriminate E.
Qed.

Lemma obs_unfold : forall B, obs (typ_Mu B) (open_typ 0 (typ_Mu B) B).
Proof.
  intros B. split; [ | split ]; intros.
  - apply Unf_mu_iff. intros B' H. discriminate H.
  - apply Unf_mu_iff. intros B' [R [E _]]. discriminate E.
  - apply Unf_mu_iff. intros B' [A [C [E _]]]. discriminate E.
Qed.

(* ---- [teq] and [req] preserve them ---- *)

Lemma OU_teq : forall T T', teq T T' -> (OU T <-> OU T').
Proof.
  intros T T' H. apply Unf_teq_iff; [ | exact H ].
  intros A B Hab HA. unfold QU in *. subst A. exact (teq_Unit_inv _ Hab).
Qed.

Lemma req_pres_mut :
  (forall T T' : typ, teq T T' -> True) /\
  (forall R R', req R R' -> forall l, rpres_unroll_inv l R <-> rpres_unroll_inv l R').
Proof.
  apply teq_req_mutind; intros; try exact I.
  all: repeat match goal with
         | H : teq ?a ?b |- _ => pose proof (OU_teq a b H); clear H
         end.
  all: match goal with
       | |- rpres_unroll_inv ?l _ <-> _ =>
           repeat match goal with
                  | H : forall l', rpres_unroll_inv l' _ <-> rpres_unroll_inv l' _ |- _ => specialize (H l)
                  end;
           simpl; pose proof OU_unit; pose proof OU_bool; tauto
       end.
Qed.

Lemma req_pres_unroll_inv : forall l R R', req R R' -> (rpres_unroll_inv l R <-> rpres_unroll_inv l R').
Proof. intros l R R' H. exact (proj2 req_pres_mut R R' H l). Qed.

Lemma OL_teq : forall T T', teq T T' -> forall l, (OL l T <-> OL l T').
Proof.
  intros T T' H l. apply Unf_teq_iff; [ | exact H ].
  intros A B Hab (R & -> & HR). destruct (teq_Record_inv _ _ Hab) as (R' & -> & Hq).
  exists R'. split; [ reflexivity | apply (req_pres_unroll_inv l _ _ Hq); exact HR ].
Qed.

Lemma OD_teq : forall T T', teq T T' -> forall l, (OD l T <-> OD l T').
Proof.
  intros T T' H l. apply Unf_teq_iff; [ | exact H ].
  intros X Y Hxy (A & B & -> & HA). destruct (teq_Arrow_inv _ _ _ Hxy) as (A' & B' & -> & Ha & _).
  exists A', B'. split; [ reflexivity | apply (OL_teq _ _ Ha); exact HA ].
Qed.

Lemma obs_teq : forall T T', teq T T' -> obs T T'.
Proof.
  intros T T' H. split; [ | split ]; intros.
  - apply OU_teq. exact H.
  - apply OL_teq. exact H.
  - apply OD_teq. exact H.
Qed.

(* ---- [unroll_eq] preserves them ---- *)

Theorem unroll_obs :
  (forall n T T', unroll_eq n T T' -> obs T T') /\
  (forall n R R', unroll_row n R R' -> forall l, rpres_unroll_inv l R <-> rpres_unroll_inv l R').
Proof.
  apply unroll_mutind.
  - intros n T T' H. apply obs_teq. exact H.
  - intros m n T1 T2 T3 _ H1 _ H2. eapply obs_trans; eassumption.
  - intros n B. apply obs_unfold.
  - intros n B. apply obs_sym. apply obs_unfold.
  - intros n T1 T1' T2 T2' _ (_ & H1 & _) _ _. split; [ | split ]; try intros l.
    + split; intros H; exfalso; eapply OU_arrow; exact H.
    + split; intros H; exfalso; eapply OL_arrow; exact H.
    + rewrite !OD_arrow. apply H1.
  - intros n R R' _ IH. split; [ | split ]; try intros l.
    + split; intros H; exfalso; eapply OU_record; exact H.
    + rewrite !OL_record. apply IH.
    + split; intros H; exfalso; eapply OD_record; exact H.
  - intros n w T T' _ _. split; [ | split ]; try intros l.
    + split; intros H; exfalso; eapply OU_grp; exact H.
    + split; intros H; exfalso; eapply OL_grp; exact H.
    + split; intros H; exfalso; eapply OD_grp; exact H.
  - intros n R R' H l. apply req_pres_unroll_inv. exact H.
  - intros m n R1 R2 R3 _ H1 _ H2 l. rewrite (H1 l). apply H2.
  - intros n l T T' R R' _ _ _ IH l0. simpl. rewrite (IH l0). tauto.
  - intros n l P P' T T' R R' _ HP _ _ _ IH l0. simpl. rewrite (IH l0).
    destruct HP as (HU & _). rewrite HU. tauto.
Qed.

Theorem unroll_eq_obs : forall n T T', unroll_eq n T T' -> obs T T'.
Proof. exact (proj1 unroll_obs). Qed.

(* ---- [teqD] preserves them ---- *)

Lemma OU_nfT : forall D T, OU (nfT D T) <-> OU T.
Proof.
  intros D T. destruct T; cbn [nfT]; try tauto;
    split; intros H; exfalso; first [ eapply OU_arrow; eassumption | eapply OU_record; eassumption | eapply OU_grp; eassumption ].
Qed.

Lemma rpres_nfR : forall D l R, rpres_unroll_inv l (nfR D R) <-> rpres_unroll_inv l R.
Proof.
  intros D l R. induction R as [ | | l0 T R IHR | l0 P T R IHR ]; cbn [nfR]; try tauto.
  - cbn [rpres_unroll_inv]. rewrite IHR. tauto.
  - destruct (is_abs P && rlacksD D l0 (nfR D R)) eqn:E.
    + apply andb_prop in E as [Ha _]. destruct P; cbn in Ha; try discriminate.
      cbn [rpres_unroll_inv]. pose proof OU_bool. tauto.
    + cbn [rpres_unroll_inv]. rewrite IHR, (OU_nfT D P). tauto.
Qed.

Lemma OL_nfT : forall D l T, OL l (nfT D T) <-> OL l T.
Proof.
  intros D l T. destruct T; cbn [nfT]; try tauto.
  - split; intros H; exfalso; eapply OL_arrow; exact H.
  - rewrite !OL_record. apply rpres_nfR.
  - split; intros H; exfalso; eapply OL_grp; exact H.
Qed.

Lemma obs_nfT : forall D T, obs T (nfT D T).
Proof.
  intros D T. split; [ | split ]; intros.
  - symmetry. apply OU_nfT.
  - symmetry. apply OL_nfT.
  - destruct T; cbn [nfT]; try tauto.
    + rewrite !OD_arrow. symmetry. apply OL_nfT.
    + split; intros H; exfalso; eapply OD_record; exact H.
    + split; intros H; exfalso; eapply OD_grp; exact H.
Qed.

Theorem obs_teqD : forall D T T', teqD D T T' -> obs T T'.
Proof.
  intros D T T' H. eapply obs_trans; [ apply obs_nfT | ].
  eapply obs_trans; [ apply obs_teq; exact H | apply obs_sym, obs_nfT ].
Qed.
