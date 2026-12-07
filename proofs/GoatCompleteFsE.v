(* Completeness of algorithm W, stage 7.8ca: the field-succeeds arm
   (docs/design/phase7-proof-plan.md).

   In the found case both entries are read absent, so the field call is not bounded by
   [rsz]; it must count strictly fewer atoms than its caller.  When the presence call binds
   one presence atom to the other, it does not rename the rows' atoms injectively
   ([sbT_not_RenInj]), and [nuT_prog_lt] turns that into the strict bound.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatInfer.
Require Import Goat.GoatCompleteProgress.
Require Import Stdlib.micromega.Lia.

Lemma nuT_prog_lt : forall n n' s Y1 Y2 X1 X2,
  Prog n n' s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2) ->
  ~ RenInj s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2) ->
  ftv_typ X1 `union` ftv_typ X2 [<=] ftv_row Y1 `union` ftv_row Y2 ->
  frv_typ X1 `union` frv_typ X2 [<=] frv_row Y1 `union` frv_row Y2 ->
  nuT (apT s X1) (apT s X2) < nuR Y1 Y2.
Proof.
  intros n n' s Y1 Y2 X1 X2 [B [C1 C2]] Hn H1 H2.
  destruct (Base_apT _ _ _ _ _ X1 B ltac:(intros y Hy; apply H1; clear -Hy; fsetdec) ltac:(intros y Hy; apply H2; clear -Hy; fsetdec))
    as (_ & P1 & Q1).
  destruct (Base_apT _ _ _ _ _ X2 B ltac:(intros y Hy; apply H1; clear -Hy; fsetdec) ltac:(intros y Hy; apply H2; clear -Hy; fsetdec))
    as (_ & P2 & Q2).
  assert (K : nuT (apT s X1) (apT s X2) <=
              nu (imgT s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))
                 (imgR s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))).
  { apply nu_sub; intros y Hy; [ clear -Hy P1 P2 | clear -Hy Q1 Q2 ]; fsetdec. }
  assert (Lt : nu (imgT s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))
                 (imgR s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2)) <> nuR Y1 Y2).
  { intros E. exact (Hn (C2 E)). }
  unfold nuR in *. lia.
Qed.

Lemma sbT_not_RenInj : forall p q A Q, p <> q -> p `in` A -> q `in` A -> ~ RenInj (sbT p (typ_Var q)) A Q.
Proof.
  intros p q A Q Hne Hp Hq (_ & _ & I & _). apply Hne. apply (I p q Hp Hq).
  cbn [sT sbT]. destruct (Atom.eq_dec p p) as [_|C]; [ | contradiction ].
  destruct (Atom.eq_dec q p) as [E|_]; [ symmetry in E; contradiction | reflexivity ].
Qed.
