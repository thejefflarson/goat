(* Completeness of algorithm W, stage 7.8aw: re-choosing an atom that occurs only in absent
   fields (docs/design/phase7-proof-plan.md, the decision on [FieldAgree]).

   W joins the field variables of two open entries of one label; a derivation that makes
   both entries absent may give those variables different types.  The derivation's
   substitution is then re-chosen on them.  [OaT Sg a T] says [a] occurs in [T] only inside
   the field of an entry [Sg] makes absent whose rest lacks its label at [DT] (so [nfT DT]
   drops the entry on both sides).  [oa_teqD] says a substitution that differs from [Sg]
   only at [a] reads such a type up to [teqD]: the absent field's content is irrelevant.

   Stage 7.8ca generalizes this to a finite set of atoms [AO], row atoms included ([Ao],
   [AoR], [ReAgree], [ao_teqD]).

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
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteOcc.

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

(* The set form (stage 7.8ca): [AO] is a finite set of atoms (type, presence and row atoms
   alike), each occurring in [T] only below an entry the derivation reads absent and whose
   rest lacks the label.  [ReAgree AO Sg Sg'] says [Sg'] differs from [Sg] at most at the
   type atoms of [AO].  A re-choice never moves a row atom, so [AoR] asks nothing of a row
   variable: otherwise every old atom left alone by a step would have to miss the later set.
   [AO] is a finite set rather than a predicate so that a re-choice can be defined by cases
   on membership without classical logic. *)

Definition ReAgree (AO : atoms) (Sg Sg' : sub) : Prop :=
  (forall x, x `notin` AO -> sT Sg' x = sT Sg x) /\ (forall q, sR Sg' q = sR Sg q).

Lemma ReAgree_refl : forall AO Sg, ReAgree AO Sg Sg.
Proof. intros AO Sg. split; reflexivity. Qed.

Lemma ReAgree_sym : forall AO Sg Sg', ReAgree AO Sg Sg' -> ReAgree AO Sg' Sg.
Proof. intros AO Sg Sg' [Ht Hr]. split; intros; symmetry; auto. Qed.

Lemma ReAgree_trans : forall AO Sg S1 S2, ReAgree AO Sg S1 -> ReAgree AO S1 S2 -> ReAgree AO Sg S2.
Proof.
  intros AO Sg S1 S2 [Ht1 Hr1] [Ht2 Hr2]. split.
  - intros x Hx. rewrite (Ht2 x Hx). exact (Ht1 x Hx).
  - intros q. rewrite (Hr2 q). exact (Hr1 q).
Qed.

Lemma ReAgree_mono : forall AO AO' Sg Sg', AO [<=] AO' -> ReAgree AO Sg Sg' -> ReAgree AO' Sg Sg'.
Proof.
  intros AO AO' Sg Sg' Hs [Ht Hr]. split.
  - intros x Hx. apply Ht. intros C. exact (Hx (Hs x C)).
  - exact Hr.
Qed.

Section Ao.

Variable DT : denv.
Variable AO : atoms.
Variable Sg : sub.

Definition AoL (T : typ) : Prop := forall x, x `in` AO -> x `notin` ftv_typ T /\ x `notin` frv_typ T.

Fixpoint Ao (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => Ao A /\ Ao B
  | typ_Record R => AoR R
  | typ_Grp _ A => Ao A
  | _ => AoL T
  end
with AoR (R : row) {struct R} : Prop :=
  match R with
  | row_Empty => True
  | row_Var _ => True
  | row_Ext _ T R' => Ao T /\ AoR R'
  | row_Maybe l P T R' =>
      Ao P /\ ((is_abs (apT Sg P) = true /\ rlacksD DT l (apR Sg R') = true) \/ Ao T) /\ AoR R'
  end.

Variable Sg' : sub.
Hypothesis Hre : ReAgree AO Sg Sg'.

Lemma ao_same : forall T, AoL T -> apT Sg' T = apT Sg T.
Proof.
  intros T H. unfold apT. apply ap_typ_ext.
  - intros x Hx. apply (proj1 Hre). intros C. exact (proj1 (H x C) Hx).
  - intros q _. apply (proj2 Hre).
Qed.

Lemma ao_teqD :
  (forall T, Ao T -> teqD DT (apT Sg T) (apT Sg' T)) /\
  (forall R, AoR R -> reqD DT (apR Sg R) (apR Sg' R)).
Proof.
  apply typ_row_mutind; cbn [Ao AoR].
  1-5: intros H; rewrite (ao_same _ H); apply teqD_refl.
  - intros A IHA B IHB [HA HB]. change (teqD DT (typ_Arrow (apT Sg A) (apT Sg B)) (typ_Arrow (apT Sg' A) (apT Sg' B))).
    exact (teqD_Arrow _ _ _ _ _ (IHA HA) (IHB HB)).
  - intros R IH H. change (teqD DT (typ_Record (apR Sg R)) (typ_Record (apR Sg' R))).
    exact (teqD_Record_reqD _ _ _ (IH H)).
  - intros b H. rewrite (ao_same _ H). apply teqD_refl.
  - intros i H. rewrite (ao_same _ H). apply teqD_refl.
  - intros B IH H. rewrite (ao_same _ H). apply teqD_refl.
  - intros w A IH H. change (teqD DT (typ_Grp w (apT Sg A)) (typ_Grp w (apT Sg' A))).
    exact (teqD_Grp _ _ _ _ (IH H)).
  - intros _. apply reqD_refl.
  - intros q _. change (reqD DT (sR Sg q) (sR Sg' q)). rewrite (proj2 Hre q). apply reqD_refl.
  - intros l T IHT R IHR [HT HR]. rewrite !apR_Ext. exact (reqD_ext _ _ _ _ _ _ (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [HP [Hc HR]]. rewrite !apR_Maybe.
    pose proof (IHP HP) as EP.
    destruct Hc as [[Hab Hl]|HT].
    + pose proof (is_abs_Bool _ Hab) as Eb. rewrite Eb in EP |- *.
      pose proof (teqD_Bool_inv _ _ EP) as Eb'. rewrite Eb'.
      assert (Hl' : rlacksD DT l (apR Sg' R) = true).
      { rewrite <- (reqD_rlacksD DT _ _ l (IHR HR)). exact Hl. }
      eapply reqD_trans; [ exact (reqD_absD _ _ _ _ Hl) | ].
      eapply reqD_trans; [ exact (IHR HR) | ].
      apply reqD_sym. exact (reqD_absD _ _ _ _ Hl').
    + exact (reqD_maybe _ _ _ _ _ _ _ _ EP (IHT HT) (IHR HR)).
Qed.

Lemma ao_tsz : forall T, Ao T -> tsz (apT Sg T) = tsz (apT Sg' T).
Proof. intros T H. exact (teqD_tsz _ _ _ (proj1 ao_teqD T H)). Qed.

Lemma ao_rsz : forall R, AoR R -> rsz (apR Sg R) = rsz (apR Sg' R).
Proof. intros R H. exact (reqD_rsz _ _ _ (proj2 ao_teqD R H)). Qed.

End Ao.

(* A smaller set is absent-only wherever a larger one is. *)
Lemma Ao_mono : forall DT AO AO' Sg, AO' [<=] AO ->
  (forall T, Ao DT AO Sg T -> Ao DT AO' Sg T) /\ (forall R, AoR DT AO Sg R -> AoR DT AO' Sg R).
Proof.
  intros DT AO AO' Sg Hs.
  assert (HL : forall T, AoL AO T -> AoL AO' T) by (intros T H x Hx; exact (H x (Hs x Hx))).
  apply typ_row_mutind; cbn [Ao AoR]; try (intros; apply HL; assumption).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH H. exact (IH H).
  - intros w A IH H. exact (IH H).
  - intros _. exact I.
  - intros q _. exact I.
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [HP [Hc HR]]. refine (conj (IHP HP) (conj _ (IHR HR))).
    destruct Hc as [Hc|HT]; [ left; exact Hc | right; exact (IHT HT) ].
Qed.
