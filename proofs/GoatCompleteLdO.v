(* Completeness of algorithm W, stage 7.8de: the D-lacks invariant the induction carries
   (stage 7.8dd, docs/design/phase7-proof-plan.md).

   [ldoT D S O T] is [ldT D S T] less the entries whose presence is a variable of [O], the
   re-choice set: the presence atoms that occur only in fields of entries the derivation
   reads absent, fixed at the top-level input.  A re-choice changes only atoms of [O], so
   it keeps [ldoT] ([ldoT_rechoose]).  [blT D T] is BoolLacks: every entry whose presence is
   literally [Bool] has a rest [D] says lacks its label; [ldoT] implies it at every [O]
   because a literal [Bool] is never skipped.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatInfer.
Require Import Goat.GoatCompletePkgE.

Definition oskip (O : atoms) (P : typ) : Prop :=
  match P with typ_Var v => v `in` O | _ => False end.

Fixpoint ldoT (D : denv) (S : sub) (O : atoms) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => ldoT D S O A /\ ldoT D S O B
  | typ_Record R => ldoR D S O R
  | typ_Grp _ A => ldoT D S O A
  | _ => True
  end
with ldoR (D : denv) (S : sub) (O : atoms) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => ldoT D S O T /\ ldoR D S O R'
  | row_Maybe l P T R' =>
      (~ oskip O P -> is_abs (apT S P) = true -> rlacksD D l R' = true)
      /\ ldoT D S O T /\ ldoR D S O R'
  | _ => True
  end.

Fixpoint blT (D : denv) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => blT D A /\ blT D B
  | typ_Record R => blR D R
  | typ_Grp _ A => blT D A
  | _ => True
  end
with blR (D : denv) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => blT D T /\ blR D R'
  | row_Maybe l P T R' =>
      (P = typ_Bool -> rlacksD D l R' = true) /\ blT D T /\ blR D R'
  | _ => True
  end.

Lemma ldT_ldoT : forall D S O,
  (forall T, ldT D S T -> ldoT D S O T) /\ (forall R, ldR D S R -> ldoR D S O R).
Proof.
  intros D S O. apply typ_row_mutind; simpl; intros; intuition.
Qed.

Lemma oskip_empty : forall P, ~ oskip empty P.
Proof. intros [] H; simpl in H; try exact H. clear -H; fsetdec. Qed.

Lemma ldoT_ldT : forall D S,
  (forall T, ldoT D S empty T -> ldT D S T) /\ (forall R, ldoR D S empty R -> ldR D S R).
Proof.
  intros D S. apply typ_row_mutind; simpl; intros; intuition.
  match goal with H : (oskip _ _ -> False) -> _ |- _ => apply H; [ apply oskip_empty | assumption ] end.
Qed.

Lemma ldoT_mono : forall D S O1 O2, O1 [<=] O2 ->
  (forall T, ldoT D S O1 T -> ldoT D S O2 T) /\ (forall R, ldoR D S O1 R -> ldoR D S O2 R).
Proof.
  intros D S O1 O2 Hs. apply typ_row_mutind; simpl; intros; intuition.
  match goal with
  | H : (oskip O1 ?P -> False) -> _, Hn : oskip O2 ?P -> False |- _ =>
      apply H; [ | assumption ]; intro Hv; apply Hn;
      destruct P; simpl in *; try tauto; clear -Hs Hv; fsetdec
  end.
Qed.

Lemma ldoT_blT : forall D S O,
  (forall T, ldoT D S O T -> blT D T) /\ (forall R, ldoR D S O R -> blR D R).
Proof.
  intros D S O. apply typ_row_mutind; simpl; intros; intuition. subst.
  match goal with H : (oskip _ _ -> False) -> _ |- _ => apply H; [ simpl; tauto | reflexivity ] end.
Qed.

(* A re-choice: a substitution that reads absent no presence outside [O] that the old one
   reads present. *)
Lemma ldoT_rechoose : forall D S S' O,
  (forall P, ~ oskip O P -> is_abs (apT S' P) = true -> is_abs (apT S P) = true) ->
  (forall T, ldoT D S O T -> ldoT D S' O T) /\ (forall R, ldoR D S O R -> ldoR D S' O R).
Proof.
  intros D S S' O Hr. apply typ_row_mutind; simpl; intros; intuition.
Qed.
