(* Completeness of algorithm W, stage 7.8aw: re-choosing an atom that occurs only in absent
   fields (docs/design/phase7-proof-plan.md, the decision on [FieldAgree]).

   W joins the field variables of two open entries of one label; a derivation that makes
   both entries absent may give those variables different types.  The derivation's
   substitution is then re-chosen on them.  [OaT Sg a T] says [a] occurs in [T] only inside
   the field of an entry [Sg] makes absent whose rest lacks its label at [DT] (so [nfT DT]
   drops the entry on both sides).  [oa_teqD] says a substitution that differs from [Sg]
   only at [a] reads such a type up to [teqD]: the absent field's content is irrelevant.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatSubst.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompleteBindN.

Section Rechoose.

Variable DT : denv.
Variable Sg : sub.
Variable a : atom.

Fixpoint OaT (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => OaT A /\ OaT B
  | typ_Record R => OaR R
  | typ_Grp _ A => OaT A
  | _ => a `notin` ftv_typ T
  end
with OaR (R : row) {struct R} : Prop :=
  match R with
  | row_Empty => True
  | row_Var _ => True
  | row_Ext _ T R' => OaT T /\ OaR R'
  | row_Maybe l P T R' =>
      a `notin` ftv_typ P /\
      ((is_abs (apT Sg P) = true /\ rlacksD DT l (apR Sg R') = true) \/ OaT T) /\ OaR R'
  end.

Variable Sg' : sub.
Hypothesis Hty : forall x, x <> a -> sT Sg' x = sT Sg x.
Hypothesis Hrw : forall q, sR Sg' q = sR Sg q.

Lemma ap_same_notin :
  (forall T, a `notin` ftv_typ T -> apT Sg' T = apT Sg T) /\
  (forall R, a `notin` ftv_row R -> apR Sg' R = apR Sg R).
Proof.
  split.
  - intros T H. unfold apT. apply ap_typ_ext.
    + intros x Hx. apply Hty. intros ->. exact (H Hx).
    + intros q _. apply Hrw.
  - intros R H. unfold apR. apply (proj2 ap_ext_mut).
    + intros x Hx. apply Hty. intros ->. exact (H Hx).
    + intros q _. apply Hrw.
Qed.

Lemma oa_teqD :
  (forall T, OaT T -> teqD DT (apT Sg T) (apT Sg' T)) /\
  (forall R, OaR R -> reqD DT (apR Sg R) (apR Sg' R)).
Proof.
  apply typ_row_mutind; cbn [OaT OaR].
  1-5: intros H; rewrite (proj1 ap_same_notin _ H); apply teqD_refl.
  - intros A IHA B IHB [HA HB]. change (teqD DT (typ_Arrow (apT Sg A) (apT Sg B)) (typ_Arrow (apT Sg' A) (apT Sg' B))).
    exact (teqD_Arrow _ _ _ _ _ (IHA HA) (IHB HB)).
  - intros R IH H. change (teqD DT (typ_Record (apR Sg R)) (typ_Record (apR Sg' R))).
    exact (teqD_Record_reqD _ _ _ (IH H)).
  - intros b H. rewrite (proj1 ap_same_notin _ H). apply teqD_refl.
  - intros i H. rewrite (proj1 ap_same_notin _ H). apply teqD_refl.
  - intros B IH H. rewrite (proj1 ap_same_notin _ H). apply teqD_refl.
  - intros w A IH H. change (teqD DT (typ_Grp w (apT Sg A)) (typ_Grp w (apT Sg' A))).
    exact (teqD_Grp _ _ _ _ (IH H)).
  - intros _. apply reqD_refl.
  - intros q _. change (reqD DT (sR Sg q) (sR Sg' q)). rewrite Hrw. apply reqD_refl.
  - intros l T IHT R IHR [HT HR]. rewrite !apR_Ext. exact (reqD_ext _ _ _ _ _ _ (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [HP [Hc HR]]. rewrite !apR_Maybe.
    pose proof (proj1 ap_same_notin _ HP) as EP. rewrite EP.
    destruct Hc as [[Hab Hl]|HT].
    + pose proof (is_abs_Bool _ Hab) as Eb. rewrite Eb.
      assert (Hl' : rlacksD DT l (apR Sg' R) = true).
      { rewrite <- (reqD_rlacksD DT _ _ l (IHR HR)). exact Hl. }
      eapply reqD_trans; [ exact (reqD_absD _ _ _ _ Hl) | ].
      eapply reqD_trans; [ exact (IHR HR) | ].
      apply reqD_sym. exact (reqD_absD _ _ _ _ Hl').
    + exact (reqD_maybe _ _ _ _ _ _ _ _ (teqD_refl _ _) (IHT HT) (IHR HR)).
Qed.

End Rechoose.
