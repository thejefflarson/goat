(* A check for [geq_conv_eq] over a finite set of assumed pairs
   (docs/design/equi-recursive-conversion.md), the relation the certificate
   checker decides ([cert/src/spec/env.rs], clause for clause).

   To compare [a] with [b]: accept when [teqD D a b] or the pair is already
   assumed.  Otherwise unroll both to their heads, assume the pair, and compare
   the canonical forms of the two heads' normal forms: the same constructor,
   components compared the same way, rows entry for entry.  A run that succeeds
   leaves a set of pairs [V] that is [checked]: every pair's heads match, given
   [V].  [checked_sound] says such a set holds only of equal types.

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
Require Import Goat.Calculus.Typing.
Require Import Goat.Calculus.ConvEq.
Require Import Goat.Certificate.CanonicalForms.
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

(* One head against another. *)
Inductive hmatch (C : typ -> typ -> Prop) : typ -> typ -> Prop :=
 | hm_int : hmatch C typ_Int typ_Int
 | hm_float : hmatch C typ_Float typ_Float
 | hm_bool : hmatch C typ_Bool typ_Bool
 | hm_unit : hmatch C typ_Unit typ_Unit
 | hm_string : hmatch C typ_String typ_String
 | hm_var : forall a, hmatch C (typ_Var a) (typ_Var a)
 | hm_bvar : forall i, hmatch C (typ_Bvar i) (typ_Bvar i)
 | hm_arrow : forall A B A' B', C A A' -> C B B' ->
     hmatch C (typ_Arrow A B) (typ_Arrow A' B')
 | hm_grp : forall w A A', C A A' -> hmatch C (typ_Grp w A) (typ_Grp w A')
 | hm_record : forall R1 R2, row_pw C R1 R2 ->
     hmatch C (typ_Record R1) (typ_Record R2).

(* A head as it is compared. *)
Definition canon_head (D : denv) (H : typ) : typ := canon_typ (nfT D H).

Definition agree (D : denv) (V : list (typ * typ)) (a b : typ) : Prop :=
  teqD D a b \/ In (a, b) V.

Definition checked (D : denv) (V : list (typ * typ)) : Prop :=
  forall a b, In (a, b) V ->
    exists H H', hnf a H /\ hnf b H' /\
      hmatch (agree D V) (canon_head D H) (canon_head D H').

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
  - apply rrel_maybe; auto.
Qed.

Lemma hmatch_hrel : forall D (C S : typ -> typ -> Prop) X Y,
  (forall x, S x x) -> (forall x y, C x y -> S x y) -> hmatch C X Y -> hrel D S X Y.
Proof.
  intros D C S X Y Hr Hs H. destruct H; constructor; eauto using row_pw_rrel.
Qed.

Lemma geq_canon_head : forall D H, geq_conv_eq D H (canon_head D H).
Proof.
  intros D H. apply geq_trans with (b := nfT D H).
  - apply geq_teqD. unfold teqD. rewrite nfT_idem. apply teq_refl.
  - apply geq_teqD, teq_teqD, (proj1 canon_teq_mut).
Qed.

(* The canonical form keeps the head. *)
Lemma canon_head_Bool : forall D H, canon_head D H = typ_Bool <-> H = typ_Bool.
Proof.
  intros D H. split; intros E; [ | subst; reflexivity ].
  destruct H; try discriminate E; reflexivity.
Qed.

Lemma hmatch_Bool : forall C X Y, hmatch C X Y -> X = typ_Bool <-> Y = typ_Bool.
Proof. intros C X Y H. destruct H; split; intros E; congruence. Qed.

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
    apply hmatch_Bool in J. rewrite !canon_head_Bool in J. split; intros Hb.
    - rewrite <- (proj1 J (hnf_det _ _ HX _ Hb)). exact HY.
    - rewrite <- (proj2 J (hnf_det _ _ HY _ Hb)). exact HX. }
  assert (Hstep : forall x y, S x y -> stepG D (gclo D S) x y).
  { intros x y Hxy. destruct (HV _ _ Hxy) as (X & Y & HX & HY & J).
    assert (Hn : nmu (canon_head D X) /\ nmu (canon_head D Y)).
    { eapply hrel_nmu, (hmatch_hrel D _ _ _ _ Hr Ha J). }
    assert (Hc : forall Z, nmu Z -> nmu (canon_head D Z) -> hrel D (geq_conv_eq D) Z (canon_head D Z)).
    { intros Z Hz Hz'. destruct (geq_step _ _ _ (geq_canon_head D Z)) as [F _].
      destruct (F Z (hnf_here _ Hz)) as (W & HW & Q).
      rewrite (hnf_nmu_eq _ _ Hz' HW) in Q. exact Q. }
    assert (Hh : hrel D (gclo D S) X Y).
    { assert (H1 : hrel D (geq_conv_eq D) X (canon_head D X))
        by (apply Hc; [ eapply hnf_nmu; exact HX | apply Hn ]).
      assert (H3 : hrel D (geq_conv_eq D) (canon_head D Y) Y).
      { eapply hrel_mono; [ | apply hrel_flip, Hc; [ eapply hnf_nmu; exact HY | apply Hn ] ].
        intros p q G. apply geq_sym. exact G. }
      assert (H2 : hrel D (gclo D S) (canon_head D X) (canon_head D Y))
        by (eapply hmatch_hrel; [ exact Hr | exact Ha | exact J ]).
      assert (H12 : hrel D (gclo D S) X (canon_head D Y)).
      { eapply hrel_trans; [ apply geq_keeps_absent | exact K | | exact H1 | exact H2 ].
        intros p q s P Q. eapply gc_trans; [ apply gc_geq; exact P | exact Q ]. }
      eapply hrel_trans; [ exact K | apply geq_keeps_absent | | exact H12 | exact H3 ].
      intros p q s P Q. eapply gc_trans; [ exact P | apply gc_geq; exact Q ]. }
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
