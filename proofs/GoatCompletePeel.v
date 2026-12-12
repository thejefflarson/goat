(* Completeness of algorithm W, stage 7.8ax: an absent front is peeled
   (docs/design/phase7-proof-plan.md).

   [absent_front] (GoatInfer.v) peels a front entry whose presence is the type [Bool] once
   its rest lacks the label.  The D-lacks invariant [ldR] says exactly that for an entry
   the old substitution makes absent, at [D] itself; recording a lack on the rest's tail
   only adds lacks ([lack_tail_mono]).  So an absent front of a row of the run is always
   peeled ([absent_front_some]) and the arm that needs [SideOk] and [FieldAgree] is not
   reached for it.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompletePkgE.

Lemma lack_tail_mono : forall D n l' R' l R,
  rlacksD D l R = true -> rlacksD (lack_tail D n l' R') l R = true.
Proof.
  intros D n l' R' l R. induction R as [ | q | l0 T R IH | l0 P T R IH ]; intros H.
  - reflexivity.
  - cbn [rlacksD] in H |- *. unfold lack_tail. destruct (row_tail R') as [r|]; [ | exact H ].
    destruct (inb r n); [ | exact H ].
    cbn [drk rupd]. destruct (Atom.eq_dec q r) as [->|Hne]; [ | exact H ].
    cbn [rk_lacks rk_lack]. rewrite H. apply Bool.orb_true_r.
  - cbn [rlacksD] in H |- *. apply Bool.andb_true_iff in H as [H1 H2]. rewrite H1. exact (IH H2).
  - cbn [rlacksD] in H |- *. destruct (Nat.eqb l l0).
    + apply Bool.andb_true_iff in H as [H1 H2]. rewrite H1. cbn [andb]. exact (IH H2).
    + exact (IH H).
Qed.

(* A front whose presence is [Bool] and whose rest lacks its label at [D] is peeled. *)
Lemma absent_front_some : forall D n l P T R',
  is_abs P = true -> rlacksD D l R' = true ->
  exists D1, absent_front D n (row_Maybe l P T R') = Some (D1, R') /\ D1 = lack_tail D n l R'.
Proof.
  intros D n l P T R' Ha Hl. unfold absent_front. rewrite Ha. cbv zeta.
  rewrite (lack_tail_mono D n l R' l R' Hl). eexists. split; reflexivity.
Qed.

(* The same, from the invariant of the run: the front entry is absent under [Sg] and its
   presence is the type [Bool]. *)
Lemma absent_front_of_ld : forall (D : denv) Sg n l P T R',
  is_abs P = true -> ldR D Sg (row_Maybe l P T R') ->
  exists D1, absent_front D n (row_Maybe l P T R') = Some (D1, R').
Proof.
  intros D Sg n l P T R' Ha [Hl _].
  assert (Hab : is_abs (apT Sg P) = true).
  { pose proof (is_abs_is_Bool P Ha) as ->. reflexivity. }
  destruct (absent_front_some D n l P T R' Ha (Hl Hab)) as (D1 & E & _). exists D1. exact E.
Qed.

(* The arm for a presence variable the guard refuses to meet: the derivation's substitution
   sends the variable to [Bool] (so its sort allows it), and the invariant gives the lack. *)
Lemma absent_forced_some : forall (D : denv) (DT : denv) Sg n l p T R',
  KR D DT Sg -> sT Sg p = typ_Bool -> ldR D Sg (row_Maybe l (typ_Var p) T R') ->
  exists D1, absent_forced D n (typ_Var p) l R' = Some (p, D1).
Proof.
  intros D DT Sg n l p T R' Hk Hp [Hl _].
  assert (Hs : sat_b D (D p) typ_Bool = true).
  { apply sat_b_iff. pose proof (proj1 Hk p) as H. rewrite Hp in H. exact H. }
  assert (Hab : is_abs (apT Sg (typ_Var p)) = true)
    by (change (is_abs (sT Sg p) = true); rewrite Hp; reflexivity).
  unfold absent_forced. rewrite Hs. cbv zeta.
  rewrite (lack_tail_mono D n l R' l R' (Hl Hab)). eexists. reflexivity.
Qed.
