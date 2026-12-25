(* A check for [geq_conv_eq] over a finite set of assumed pairs
   (docs/design/equi-recursive-conversion.md), the shape the certificate
   checker can run.

   To compare [a] with [b]: accept when [teqD D a b] or the pair is already
   assumed.  Otherwise unroll both to their heads, assume the pair, and compare
   the heads: components recursively, records by their canonical forms entry by
   entry.  A run that succeeds leaves a set of pairs [V] that is [checked]:
   every pair's heads match, given [V].  [checked_sound] says such a set holds
   only of equal types.

   A pair is assumed only once both sides have a head.  A [mu] with no head
   ([no_head]) never enters [V]; assuming it before unrolling would let
   [mu a. a] equal every type.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.RowNormalForm.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.ConvEq.
Require Import Stdlib.Lists.List.
Import ListNotations.
From Stdlib Require Import Lia.

(* ================================================================== *)
(* The check                                                            *)
(* ================================================================== *)

(* Two rows entry for entry, as two canonical forms are compared. *)
Inductive row_pw (C : typ -> typ -> Prop) : row -> row -> Prop :=
 | pw_empty : row_pw C row_Empty row_Empty
 | pw_var : forall r, row_pw C (row_Var r) (row_Var r)
 | pw_ext : forall l T T' R R', C T T' -> row_pw C R R' ->
     row_pw C (row_Ext l T R) (row_Ext l T' R')
 | pw_maybe : forall l P P' T T' R R', C P P' -> C T T' -> row_pw C R R' ->
     row_pw C (row_Maybe l P T R) (row_Maybe l P' T' R').

(* One head against another.  A record is first rewritten to a canonical form:
   any row [req] to its normal form. *)
Inductive hmatch (D : denv) (C : typ -> typ -> Prop) : typ -> typ -> Prop :=
 | hm_int : hmatch D C typ_Int typ_Int
 | hm_float : hmatch D C typ_Float typ_Float
 | hm_bool : hmatch D C typ_Bool typ_Bool
 | hm_unit : hmatch D C typ_Unit typ_Unit
 | hm_string : hmatch D C typ_String typ_String
 | hm_var : forall a, hmatch D C (typ_Var a) (typ_Var a)
 | hm_bvar : forall i, hmatch D C (typ_Bvar i) (typ_Bvar i)
 | hm_arrow : forall A B A' B', C A A' -> C B B' ->
     hmatch D C (typ_Arrow A B) (typ_Arrow A' B')
 | hm_grp : forall w A A', C A A' -> hmatch D C (typ_Grp w A) (typ_Grp w A')
 | hm_record : forall R1 R2 C1 C2,
     req (nfR D R1) C1 -> req (nfR D R2) C2 -> row_pw C C1 C2 ->
     hmatch D C (typ_Record R1) (typ_Record R2).

Definition agree (D : denv) (V : list (typ * typ)) (a b : typ) : Prop :=
  teqD D a b \/ In (a, b) V.

Definition checked (D : denv) (V : list (typ * typ)) : Prop :=
  forall a b, In (a, b) V ->
    exists H H', hnf a H /\ hnf b H' /\ hmatch D (agree D V) H H'.

(* ================================================================== *)
(* Soundness                                                            *)
(* ================================================================== *)

Lemma row_pw_rrel : forall D (C S : typ -> typ -> Prop) R R',
  (forall x, S x x) -> (forall x y, C x y -> S x y) -> row_pw C R R' -> rrel D S R R'.
Proof.
  intros D C S R R' Hr Hs H. induction H.
  - apply rrel_refl. exact Hr.
  - apply rrel_refl. exact Hr.
  - apply rrel_ext; auto.
  - destruct IHrow_pw as [Ht He]. apply rr_intro; [ exact Ht | ]. intros m. cbn [raw rtail].
    destruct (Nat.eqb m l); [ | apply He ].
    apply er_cons; [ auto | right; auto | apply He ].
Qed.

(* A canonical form is equal to its row. *)
Lemma canonical_rrel : forall D R C, req (nfR D R) C -> rrel D (geq_conv_eq D) R C.
Proof.
  intros D R C H. apply geq_Record_inv, geq_teqD, teqD_Record.
  apply (req_reqD D) in H. unfold reqD in H. rewrite nfR_idem in H. exact H.
Qed.

Theorem checked_sound : forall D V, checked D V ->
  forall a b, agree D V a b -> geq_conv_eq D a b.
Proof.
  intros D V HV.
  set (S := fun x y => In (x, y) V).
  assert (Ha : forall x y, agree D V x y -> gclo D S x y).
  { intros x y [Hq | Hi]; [ apply gc_geq, geq_teqD; exact Hq | apply gc_base; exact Hi ]. }
  assert (Hr : forall x, gclo D S x x) by (intros; apply gc_geq, geq_refl).
  assert (K : keeps_absent (gclo D S)).
  { apply gclo_keeps_absent. intros x y Hxy. destruct (HV _ _ Hxy) as (X & Y & HX & HY & J).
    split; intros Hb.
    - rewrite (hnf_det _ _ HX _ Hb) in J. inversion J; subst. exact HY.
    - rewrite (hnf_det _ _ HY _ Hb) in J. inversion J; subst. exact HX. }
  assert (Hstep : forall x y, S x y -> stepG D (gclo D S) x y).
  { intros x y Hxy. destruct (HV _ _ Hxy) as (X & Y & HX & HY & J).
    assert (Hh : hrel D (gclo D S) X Y).
    { destruct J as [ | | | | | a0 | i | A B A' B' H1 H2 | w A A' H1 | R1 R2 C1 C2 H1 H2 Hp ];
        try (constructor; auto; fail).
      constructor.
      (* [R1] to its canonical form, across, and back: the outer steps are
         [geq_conv_eq], the middle one is the assumed pairs. *)
      assert (Hg : forall p q, geq_conv_eq D p q -> gclo D S p q) by (intros; apply gc_geq; assumption).
      assert (Hrow : rrel D (gclo D S) C1 C2) by (eapply row_pw_rrel; [ exact Hr | exact Ha | exact Hp ]).
      assert (Hl : rrel D (gclo D S) R1 C1)
        by (eapply rrel_mono; [ exact Hg | apply canonical_rrel; exact H1 ]).
      assert (Hrr : rrel D (gclo D S) C2 R2).
      { eapply rrel_mono; [ | apply rrel_flip, canonical_rrel; exact H2 ].
        intros p q G. apply Hg, geq_sym. exact G. }
      assert (Ht : forall M1 M2 M3, rrel D (gclo D S) M1 M2 -> rrel D (gclo D S) M2 M3 ->
                rrel D (gclo D S) M1 M3).
      { intros M1 M2 M3. apply rrel_trans; try exact K. intros; eapply gc_trans; eassumption. }
      eauto. }
    split; intros Z Hz.
    - rewrite (hnf_det _ _ Hz _ HX). eauto.
    - rewrite (hnf_det _ _ Hz _ HY). eauto. }
  intros a b [Hq | Hi]; [ apply geq_teqD; exact Hq | ].
  exact (geq_upto D S Hstep a b Hi).
Qed.

(* ================================================================== *)
(* A [mu] with no head                                                  *)
(* ================================================================== *)

(* The body under the leading [mu]s, and how many there are. *)
Fixpoint strip (T : typ) : typ := match T with typ_Mu B => strip B | _ => T end.
Fixpoint mus (T : typ) : nat := match T with typ_Mu B => S (mus B) | _ => 0 end.

(* The body is one of the [mu]s' own variables: unrolling never ends. *)
Definition no_head (T : typ) : Prop := exists i, strip T = typ_Bvar i /\ i < mus T.

Lemma strip_open : forall T k U, (forall i, strip T <> typ_Bvar i) ->
  strip (open_typ k U T) = open_typ (k + mus T) U (strip T) /\ mus (open_typ k U T) = mus T.
Proof.
  induction T; intros k U H; cbn [strip mus];
    try (rewrite Nat.add_0_r; split; reflexivity).
  - exfalso. eapply H. reflexivity.
  - cbn [open_typ strip mus]. destruct (IHT (S k) U H) as [E1 E2]. rewrite E1, E2. split; [ f_equal; lia | reflexivity ].
Qed.

Lemma open_not_index : forall k U T, (forall i, T <> typ_Bvar i) ->
  forall i, open_typ k U T <> typ_Bvar i.
Proof. intros k U T H i. destruct T; try discriminate. exfalso. eapply H. reflexivity. Qed.

Lemma has_head : forall T, (forall i, strip T <> typ_Bvar i) -> exists H, hnf T H.
Proof.
  intros T. remember (mus T) as n eqn:En. revert T En.
  induction n as [ | n IH ]; intros T En H.
  - exists T. apply hnf_here. destruct T; try exact I. discriminate En.
  - destruct T; try discriminate En. cbn [mus strip] in En, H.
    destruct (strip_open T 0 (typ_Mu T) H) as [E1 E2].
    destruct (IH (open_typ 0 (typ_Mu T) T)) as [X HX].
    + congruence.
    + rewrite E1. apply open_not_index. exact H.
    + exists X. apply hnf_mu. exact HX.
Qed.

Fixpoint mu_n (n : nat) (T : typ) : typ :=
  match n with 0 => T | S m => typ_Mu (mu_n m T) end.

Lemma mu_n_strip : forall T, T = mu_n (mus T) (strip T).
Proof. induction T; try reflexivity. cbn [mus strip mu_n]. f_equal. exact IHT. Qed.

Lemma open_mu_n : forall n k U T, open_typ k U (mu_n n T) = mu_n n (open_typ (k + n) U T).
Proof.
  induction n as [ | n IH ]; intros k U T; cbn [mu_n open_typ].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. do 3 f_equal. lia.
Qed.

Lemma mu_n_add : forall n m T, mu_n n (mu_n m T) = mu_n (n + m) T.
Proof. induction n; intros m T; cbn [mu_n Nat.add]; [ reflexivity | rewrite IHn; reflexivity ]. Qed.

(* Unrolling an own-variable body gives another one. *)
Lemma no_head_hnf : forall T H, hnf T H -> ~ no_head T.
Proof.
  intros T H D. induction D as [ T Hn | B H D IH ]; intros (i & Es & Hi).
  - destruct T; try (simpl in Hi; lia). contradiction.
  - cbn [strip mus] in Es, Hi. apply IH.
    set (n := mus B) in *.
    assert (EB : B = mu_n n (typ_Bvar i)) by (unfold n; rewrite <- Es; apply mu_n_strip).
    assert (Eo : open_typ 0 (typ_Mu B) B = mu_n n (open_typ n (typ_Mu B) (typ_Bvar i))).
    { rewrite EB at 2. rewrite open_mu_n. reflexivity. }
    assert (Hj : exists j m, open_typ 0 (typ_Mu B) B = mu_n m (typ_Bvar j) /\ j < m).
    { rewrite Eo. cbn [open_typ]. destruct (lt_eq_lt_dec i n) as [[Hlt | He] | Hgt]; [ | | lia ].
      - exists i, n. split; [ reflexivity | exact Hlt ].
      - exists i, (n + S n). split; [ | lia ].
        rewrite <- mu_n_add. cbn [mu_n]. rewrite <- EB. reflexivity. }
    destruct Hj as (j & m & E & Hj). rewrite E.
    assert (Em : forall m0, strip (mu_n m0 (typ_Bvar j)) = typ_Bvar j
                            /\ mus (mu_n m0 (typ_Bvar j)) = m0).
    { induction m0 as [ | m0 [E1 E2] ]; cbn [mu_n strip mus]; [ split; reflexivity | ].
      split; [ exact E1 | congruence ]. }
    exists j. destruct (Em m) as [-> ->]. split; [ reflexivity | exact Hj ].
Qed.

(* A type with no head equals no type with one, so no value has such a type
   (Soundness/TypingEqMeta.v, [canon_hnf_q]). *)
Lemma no_head_apart : forall D a b H, no_head a -> hnf b H -> ~ geq_conv_eq D a b.
Proof.
  intros D a b H Ha Hb Hg.
  destruct (geq_hnf_hrel _ _ _ _ (geq_sym _ _ _ Hg) Hb) as (X & HX & _).
  exact (no_head_hnf _ _ HX Ha).
Qed.

(* Two types with no head have nothing to disagree on. *)
Lemma no_head_equal : forall D a b, no_head a -> no_head b -> geq_conv_eq D a b.
Proof.
  intros D a b Ha Hb. apply geq_of_step. split; intros H Hh; exfalso.
  - exact (no_head_hnf _ _ Hh Ha).
  - exact (no_head_hnf _ _ Hh Hb).
Qed.

(* ================================================================== *)
(* Examples                                                             *)
(* ================================================================== *)

(* [mu a. Int -> a] and [mu b. Int -> Int -> b], whose bodies differ. *)
Example geq_streams : forall D,
  geq_conv_eq D (typ_Mu (typ_Arrow typ_Int (typ_Bvar 0)))
                (typ_Mu (typ_Arrow typ_Int (typ_Arrow typ_Int (typ_Bvar 0)))).
Proof.
  intros D.
  set (T1 := typ_Mu (typ_Arrow typ_Int (typ_Bvar 0))).
  set (T2 := typ_Mu (typ_Arrow typ_Int (typ_Arrow typ_Int (typ_Bvar 0)))).
  set (V := [(T1, T2); (T1, typ_Arrow typ_Int T2)]).
  assert (H1 : hnf T1 (typ_Arrow typ_Int T1)) by (apply hnf_mu, hnf_here; exact I).
  assert (H2 : hnf T2 (typ_Arrow typ_Int (typ_Arrow typ_Int T2)))
    by (apply hnf_mu, hnf_here; exact I).
  apply (checked_sound D V); [ | right; left; reflexivity ].
  intros a b [E | [E | []]]; inversion E; subst a b.
  - exists (typ_Arrow typ_Int T1), (typ_Arrow typ_Int (typ_Arrow typ_Int T2)).
    repeat split; try assumption.
    apply hm_arrow; [ left; apply teqD_refl | right; right; left; reflexivity ].
  - exists (typ_Arrow typ_Int T1), (typ_Arrow typ_Int T2).
    repeat split; [ exact H1 | apply hnf_here; exact I | ].
    apply hm_arrow; [ left; apply teqD_refl | right; left; reflexivity ].
Qed.

(* A recursive record type unrolled under a record field:
   [{f: R}] against [{f: {f: R}}], where [R] is [mu a. {f: a}]. *)
Example geq_under_field : forall D l,
  let R := typ_Mu (typ_Record (row_Ext l (typ_Bvar 0) row_Empty)) in
  let once := typ_Record (row_Ext l R row_Empty) in
  geq_conv_eq D once (typ_Record (row_Ext l once row_Empty)).
Proof.
  intros D l R once. apply geq_record, rr_intro; [ reflexivity | ].
  intros m. cbn [raw rtail]. destruct (Nat.eqb m l).
  - apply er_cons; [ apply geq_refl | right; apply geq_unfold | ].
    apply er_end; [ constructor | constructor | auto ].
  - apply er_end; [ constructor | constructor | auto ].
Qed.

(* [mu a. a] has no head, so it is not [Int]. *)
Example geq_mu_var_not_int : forall D, ~ geq_conv_eq D (typ_Mu (typ_Bvar 0)) typ_Int.
Proof.
  intros D. apply no_head_apart with (H := typ_Int); [ | apply hnf_here; exact I ].
  exists 0. split; [ reflexivity | apply Nat.lt_0_succ ].
Qed.
