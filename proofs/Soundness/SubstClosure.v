(* Consequences of type-and-row substitution and of term substitution that hold
   for any typing relation with the closure properties below, so that [typing]
   (Soundness/TypeSubst.v, Soundness/TermSubst.v) and [typing_eq]
   (Soundness/TypingEqSound.v) share one proof of each. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.SubstHM.
Require Import Stdlib.Lists.List.
Import ListNotations.
Require Import Goat.Soundness.SchemeSubst.
Require Import Goat.Soundness.ContextSubst.

(* The support of a kinding environment survives extension, and a larger set
   is still a support. *)
Lemma supp_ok_ext : forall D S V k, supp_ok D S -> supp_ok (ext D V k) (S `union` V).
Proof.
  intros D S V k Hs a Ha. unfold ext. simpl.
  destruct (AtomSetImpl.mem a V) eqn:Em.
  - apply AtomSetFacts.mem_iff in Em. exfalso. apply Ha. fsetdec.
  - apply Hs. fsetdec.
Qed.

Lemma supp_ok_extr : forall D S V rk, supp_ok D S -> supp_ok (extr D V rk) (S `union` V).
Proof.
  intros D S V rk Hs a Ha. unfold extr. simpl.
  destruct (AtomSetImpl.mem a V) eqn:Em.
  - apply AtomSetFacts.mem_iff in Em. exfalso. apply Ha. fsetdec.
  - apply Hs. fsetdec.
Qed.

Lemma supp_ok_sub : forall D S S2, supp_ok D S -> S [<=] S2 -> supp_ok D S2.
Proof. intros D S S2 H Hs a Ha. apply H. intro Hc. apply Ha. apply Hs. exact Hc. Qed.

Lemma supp_ok_ext2 : forall D S V k Vr rk, supp_ok D S ->
  supp_ok (extr (ext D V k) Vr rk) (S `union` V `union` Vr).
Proof.
  intros D S V k Vr rk H. eapply supp_ok_sub; [ apply supp_ok_extr; apply supp_ok_ext; exact H | ].
  intros a Ha. fsetdec.
Qed.

Lemma kres_id : forall D, kres D D idt.
Proof. intros D a. unfold idt. simpl. apply finer_refl. Qed.

Lemma rkres_id : forall D, rkres D D idr.
Proof. intros D r. unfold idr. apply rkok_self. Qed.

Section Closure.

Variable has_type : denv -> ctx -> exp -> typ -> Prop.
Variable has_fields : denv -> ctx -> fields -> row -> Prop.

Hypothesis has_type_uniq : forall D G e T, has_type D G e T -> uniq G.
Hypothesis has_type_regular : forall D G e T, has_type D G e T -> lc e.

Hypothesis has_type_tsubst : forall D G e T, has_type D G e T ->
  forall st sr G' D' A S S',
    uniq G' -> supp_ok D S -> supp_ok D' S' -> kres D D' st -> rkres D D' sr ->
    ctx_subst st sr G G' -> tr_supp st sr A -> tr_compat st sr G G' ->
    has_type D' G' e (ap_typ st sr T).

Hypothesis has_type_subst_gen : forall x s u G1 (Agree : denv -> Prop),
  is_gen_value u = true -> lc u ->
  (forall D V k, (forall a, a `in` V -> a `notin` ftv_ctx G1 `union` ftv_sch s) ->
     Agree D -> Agree (ext D V k)) ->
  (forall D V rk, (forall r, r `in` V -> r `notin` frv_ctx G1 `union` frv_sch s) ->
     Agree D -> Agree (extr D V rk)) ->
  (forall D Sd T, supp_ok D Sd -> Agree D -> inst D T s -> has_type D G1 u T) ->
  (forall D Gm e T, has_type D Gm e T -> forall Sd, supp_ok D Sd -> Agree D ->
     forall G2, Gm = G2 ++ (x ~ s) ++ G1 ->
     has_type D (G2 ++ G1) (subst_exp u x e) T) /\
  (forall D Gm fs R, has_fields D Gm fs R -> forall Sd, supp_ok D Sd -> Agree D ->
     forall G2, Gm = G2 ++ (x ~ s) ++ G1 ->
     has_fields D (G2 ++ G1) (subst_fields u x fs) R).

(* Weakening: inserting a middle block preserves typing, as the identity
   substitution into a larger context. *)
Lemma weaken_of_tsubst : forall D S E F G e T,
  supp_ok D S ->
  has_type D (E ++ G) e T ->
  uniq (E ++ F ++ G) ->
  has_type D (E ++ F ++ G) e T.
Proof using has_type_tsubst.
  intros D S E F G e T HS Hty Hu.
  assert (Heq : ap_typ idt idr T = T) by (apply ap_typ_pointwise_id; reflexivity).
  rewrite <- Heq.
  apply (has_type_tsubst D (E ++ G) e T Hty idt idr (E ++ F ++ G) D {} S S).
  - exact Hu.
  - exact HS.
  - exact HS.
  - apply kres_id.
  - apply rkres_id.
  - apply ctx_subst_weaken. intros x s Hb. apply binds_weaken; exact Hb.
  - split; [ intros a Ha; reflexivity | split; [ intros r Hr; reflexivity | apply lc_sub_id ] ].
  - unfold tr_compat. repeat split; intros a Ha.
    + unfold idt; simpl.
      assert (a `in` ftv_ctx (E ++ F ++ G)).
      { rewrite !ftv_ctx_app. rewrite ftv_ctx_app in Ha. fsetdec. }
      fsetdec.
    + unfold idt; simpl. fsetdec.
    + unfold idr; simpl. fsetdec.
    + unfold idr; simpl.
      assert (a `in` frv_ctx (E ++ F ++ G)).
      { rewrite !frv_ctx_app. rewrite frv_ctx_app in Ha. fsetdec. }
      fsetdec.
Qed.

(* A derivation moves between two kinding environments that agree on the
   variables the context and the type mention.  Any other variable the
   derivation uses internally is replaced by [Float] (a type variable) or by the
   empty row (a row variable): [Float] satisfies every sort and the empty row
   every kind.  Only variables in the finite support of the source environment
   can carry a constraint, so only those need replacing. *)
Lemma denv_agree_of_tsubst : forall D0 D Sd0 Sd ST SR G e T,
  has_type D0 G e T -> supp_ok D0 Sd0 -> supp_ok D Sd ->
  ftv_ctx G [<=] ST -> ftv_typ T [<=] ST ->
  frv_ctx G [<=] SR -> frv_typ T [<=] SR ->
  (forall a, a `in` ST -> D a = D0 a) ->
  (forall r, r `in` SR -> drk D r = drk D0 r) ->
  has_type D G e T.
Proof using has_type_uniq has_type_tsubst.
  intros D0 D Sd0 Sd ST SR G e T Hty HS0 HS HG HT HGr HTr Hag Hagr.
  set (A := AtomSetImpl.diff Sd0 ST).
  set (AR := AtomSetImpl.diff Sd0 SR).
  set (st := fun a : typvar => if AtomSetImpl.mem a A then typ_Float else typ_Var a).
  set (sr := fun r : rowvar => if AtomSetImpl.mem r AR then row_Empty else row_Var r).
  assert (Hst : forall a, a `in` ST -> st a = typ_Var a).
  { intros a Ha. unfold st. destruct (AtomSetImpl.mem a A) eqn:Em; [ | reflexivity ].
    apply AtomSetFacts.mem_iff in Em. unfold A in Em. apply AtomSetFacts.diff_iff in Em. tauto. }
  assert (Hsr : forall r, r `in` SR -> sr r = row_Var r).
  { intros r Hr. unfold sr. destruct (AtomSetImpl.mem r AR) eqn:Em; [ | reflexivity ].
    apply AtomSetFacts.mem_iff in Em. unfold AR in Em. apply AtomSetFacts.diff_iff in Em. tauto. }
  assert (Heq : ap_typ st sr T = T).
  { apply ap_typ_fix.
    - intros a Ha. apply Hst. apply HT. exact Ha.
    - intros r Hr. apply Hsr. apply HTr. exact Hr. }
  assert (Hlcst : lc_sub st sr).
  { split.
    - intros a. unfold st. destruct (AtomSetImpl.mem a A); exact I.
    - intros r. unfold sr. destruct (AtomSetImpl.mem r AR); exact I. }
  rewrite <- Heq.
  apply (has_type_tsubst D0 G e T Hty st sr G D (A `union` AR) Sd0 Sd).
  - eapply has_type_uniq; exact Hty.
  - exact HS0.
  - exact HS.
  - intros a. unfold st. destruct (AtomSetImpl.mem a A) eqn:Em.
    + simpl. exact I.
    + apply AtomSetFacts.not_mem_iff in Em. simpl.
      destruct (AtomSetImpl.mem a ST) eqn:Em2.
      * apply AtomSetFacts.mem_iff in Em2. rewrite (Hag a Em2). apply finer_refl.
      * assert (Hnot : a `notin` Sd0).
        { intro Hc. apply Em. unfold A. apply AtomSetFacts.diff_iff. split; [ exact Hc | ].
          apply AtomSetFacts.not_mem_iff in Em2. exact Em2. }
        rewrite (proj1 (HS0 a Hnot)). apply finer_any.
  - intros r. unfold sr. destruct (AtomSetImpl.mem r AR) eqn:Em.
    + split; [ simpl; exact I | intros l _; reflexivity ].
    + apply AtomSetFacts.not_mem_iff in Em.
      destruct (AtomSetImpl.mem r SR) eqn:Em2.
      * apply AtomSetFacts.mem_iff in Em2. rewrite <- (Hagr r Em2). apply rkok_self.
      * assert (Hnot : r `notin` Sd0).
        { intro Hc. apply Em. unfold AR. apply AtomSetFacts.diff_iff. split; [ exact Hc | ].
          apply AtomSetFacts.not_mem_iff in Em2. exact Em2. }
        rewrite (proj2 (HS0 r Hnot)). apply rkok_any.
  - apply ctx_subst_fix; [ | | exact Hlcst ].
    + intros a Ha. apply Hst. apply HG. exact Ha.
    + intros r Hr. apply Hsr. apply HGr. exact Hr.
  - split; [ | split ].
    + intros a Ha. unfold st. destruct (AtomSetImpl.mem a A) eqn:Em; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in Em. exfalso. apply Ha. fsetdec.
    + intros r Hr. unfold sr. destruct (AtomSetImpl.mem r AR) eqn:Em; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in Em. exfalso. apply Hr. fsetdec.
    + exact Hlcst.
  - unfold tr_compat. repeat split; intros a Ha.
    + rewrite (Hst a (HG a Ha)). simpl. fsetdec.
    + rewrite (Hst a (HG a Ha)). simpl. fsetdec.
    + rewrite (Hsr a (HGr a Ha)). simpl. fsetdec.
    + rewrite (Hsr a (HGr a Ha)). simpl. fsetdec.
Qed.

(* Every variable is [Any] in [d_any], so a substitution that fixes the
   context's variables and has finite support preserves typing there. *)
Lemma tsubst_fix_of_tsubst : forall G e T st sr A,
  has_type d_any G e T -> tr_supp st sr A ->
  (forall a, a `in` ftv_ctx G -> st a = typ_Var a) ->
  (forall r, r `in` frv_ctx G -> sr r = row_Var r) ->
  has_type d_any G e (ap_typ st sr T).
Proof using has_type_uniq has_type_tsubst.
  intros G e T st sr A Hty Hsupp Hfa Hfr.
  apply (has_type_tsubst d_any G e T Hty st sr G d_any A {} {}).
  - eapply has_type_uniq; exact Hty.
  - intros a _. split; reflexivity.
  - intros a _. split; reflexivity.
  - intros a. apply sat_any.
  - intros r. apply rkok_any.
  - apply ctx_subst_fix; [ assumption | assumption | exact (proj2 (proj2 Hsupp)) ].
  - exact Hsupp.
  - unfold tr_compat. repeat split.
    + intros a Ha. rewrite (Hfa a Ha). simpl. fsetdec.
    + intros a Ha. rewrite (Hfa a Ha). simpl. fsetdec.
    + intros r Hr. rewrite (Hfr r Hr). simpl. fsetdec.
    + intros r Hr. rewrite (Hfr r Hr). simpl. fsetdec.
Qed.

(* A value typed at the body of a generalization has every instance of the
   generalization.  The bound term is typed under the environment extended
   with the sorts and kinds the scheme records; the instance is typed in an
   environment that agrees with the ambient one on the context. *)
Lemma inst_gen_of_tsubst : forall D0 D Sd0 Sd G P v T1 k rk W,
  ftv_ctx G [<=] ftv_ctx P -> frv_ctx G [<=] frv_ctx P ->
  has_type (extr (ext D0 (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx P)) k)
               (AtomSetImpl.diff (frv_typ T1) (frv_ctx P)) rk) G v T1 ->
  inst D W (gen P T1 k rk) ->
  supp_ok D0 Sd0 -> supp_ok D Sd ->
  (forall a, a `in` ftv_ctx G `union` ftv_sch (gen P T1 k rk) -> D a = D0 a) ->
  (forall r, r `in` frv_ctx G `union` frv_sch (gen P T1 k rk) -> drk D r = drk D0 r) ->
  has_type D G v W.
Proof using has_type_uniq has_type_tsubst.
  intros D0 D Sd0 Sd G P v T1 k rk W HGP HGPr Hv [st [sr [Hst [Hsr [HW [Hsat [Hrks Hlcs]]]]]]] HS0 HS Hag Hagr.
  cbn [gen s_tq s_rq s_body s_sk s_rk] in Hst, Hsr, HW, Hsat, Hrks.
  set (V := AtomSetImpl.diff (ftv_typ T1) (ftv_ctx P)) in *.
  set (Vr := AtomSetImpl.diff (frv_typ T1) (frv_ctx P)) in *.
  set (A := AtomSetImpl.diff Sd0 (ftv_ctx G `union` ftv_sch (gen P T1 k rk))).
  set (AR := AtomSetImpl.diff Sd0 (frv_ctx G `union` frv_sch (gen P T1 k rk))).
  set (st' := fun a : typvar =>
        if AtomSetImpl.mem a V then st a
        else if AtomSetImpl.mem a A then typ_Float else typ_Var a).
  set (sr' := fun r : rowvar =>
        if AtomSetImpl.mem r Vr then sr r
        else if AtomSetImpl.mem r AR then row_Empty else row_Var r).
  assert (Hst'G : forall a, a `in` ftv_ctx G -> st' a = typ_Var a).
  { intros a Ha. unfold st'.
    destruct (AtomSetImpl.mem a V) eqn:E1.
    - apply AtomSetFacts.mem_iff in E1. unfold V in E1. apply AtomSetFacts.diff_iff in E1.
      exfalso. apply (proj2 E1). apply HGP. exact Ha.
    - destruct (AtomSetImpl.mem a A) eqn:E2; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in E2. unfold A in E2. apply AtomSetFacts.diff_iff in E2.
      exfalso. apply (proj2 E2). apply AtomSetFacts.union_iff. left. exact Ha. }
  assert (Hsr'G : forall r, r `in` frv_ctx G -> sr' r = row_Var r).
  { intros r Hr. unfold sr'.
    destruct (AtomSetImpl.mem r Vr) eqn:E1.
    - apply AtomSetFacts.mem_iff in E1. unfold Vr in E1. apply AtomSetFacts.diff_iff in E1.
      exfalso. apply (proj2 E1). apply HGPr. exact Hr.
    - destruct (AtomSetImpl.mem r AR) eqn:E2; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in E2. unfold AR in E2. apply AtomSetFacts.diff_iff in E2.
      exfalso. apply (proj2 E2). apply AtomSetFacts.union_iff. left. exact Hr. }
  assert (Hlc' : lc_sub st' sr').
  { split.
    - intros a. unfold st'.
      destruct (AtomSetImpl.mem a V); [ exact (proj1 Hlcs a) | ].
      destruct (AtomSetImpl.mem a A); exact I.
    - intros r. unfold sr'.
      destruct (AtomSetImpl.mem r Vr); [ exact (proj2 Hlcs r) | ].
      destruct (AtomSetImpl.mem r AR); exact I. }
  assert (HW' : W = ap_typ st' sr' T1).
  { rewrite HW. apply ap_typ_ext.
    - intros a Ha. unfold st'. destruct (AtomSetImpl.mem a V) eqn:E1; [ reflexivity | ].
      apply AtomSetFacts.not_mem_iff in E1.
      assert (HaS : a `in` ftv_ctx G `union` ftv_sch (gen P T1 k rk)).
      { apply AtomSetFacts.union_iff. right. unfold ftv_sch, gen; simpl.
        apply AtomSetFacts.diff_iff. split; [ exact Ha | exact E1 ]. }
      rewrite (Hst a ltac:(intro Hc; apply E1; exact Hc)).
      destruct (AtomSetImpl.mem a A) eqn:E2; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in E2. unfold A in E2. apply AtomSetFacts.diff_iff in E2.
      exfalso. exact (proj2 E2 HaS).
    - intros r Hr. unfold sr'. destruct (AtomSetImpl.mem r Vr) eqn:E1; [ reflexivity | ].
      apply AtomSetFacts.not_mem_iff in E1.
      assert (HrS : r `in` frv_ctx G `union` frv_sch (gen P T1 k rk)).
      { apply AtomSetFacts.union_iff. right. unfold frv_sch, gen; simpl.
        apply AtomSetFacts.diff_iff. split; [ exact Hr | exact E1 ]. }
      rewrite (Hsr r ltac:(intro Hc; apply E1; exact Hc)).
      destruct (AtomSetImpl.mem r AR) eqn:E2; [ | reflexivity ].
      apply AtomSetFacts.mem_iff in E2. unfold AR in E2. apply AtomSetFacts.diff_iff in E2.
      exfalso. exact (proj2 E2 HrS). }
  rewrite HW'.
  apply (has_type_tsubst _ G v T1 Hv st' sr' G D (V `union` A `union` Vr `union` AR)
           (Sd0 `union` V `union` Vr) Sd).
  - eapply has_type_uniq; exact Hv.
  - exact (supp_ok_ext2 _ _ _ _ _ _ HS0).
  - exact HS.
  - intros a. rewrite extr_dsort. unfold st'. destruct (AtomSetImpl.mem a V) eqn:E1.
    + apply AtomSetFacts.mem_iff in E1. rewrite (ext_in D0 V k a E1). apply Hsat. exact E1.
    + apply AtomSetFacts.not_mem_iff in E1. rewrite (ext_out D0 V k a E1).
      destruct (AtomSetImpl.mem a A) eqn:E2.
      * simpl. exact I.
      * apply AtomSetFacts.not_mem_iff in E2. simpl.
        destruct (AtomSetProperties.In_dec a (ftv_ctx G `union` ftv_sch (gen P T1 k rk))) as [H|H].
        -- rewrite (Hag a H). apply finer_refl.
        -- assert (Hnot : a `notin` Sd0).
           { intro Hc. apply E2. unfold A. apply AtomSetFacts.diff_iff. split; assumption. }
           rewrite (proj1 (HS0 a Hnot)). apply finer_any.
  - intros r. unfold sr'. destruct (AtomSetImpl.mem r Vr) eqn:E1.
    + apply AtomSetFacts.mem_iff in E1. rewrite (extr_in _ _ _ r E1). apply Hrks. exact E1.
    + apply AtomSetFacts.not_mem_iff in E1. rewrite (extr_out _ _ _ r E1). rewrite ext_drk.
      destruct (AtomSetImpl.mem r AR) eqn:E2.
      * split; [ simpl; exact I | intros l _; reflexivity ].
      * apply AtomSetFacts.not_mem_iff in E2.
        destruct (AtomSetProperties.In_dec r (frv_ctx G `union` frv_sch (gen P T1 k rk))) as [H|H].
        -- rewrite <- (Hagr r H). apply rkok_self.
        -- assert (Hnot : r `notin` Sd0).
           { intro Hc. apply E2. unfold AR. apply AtomSetFacts.diff_iff. split; assumption. }
           rewrite (proj2 (HS0 r Hnot)). apply rkok_any.
  - apply ctx_subst_fix; [ | | exact Hlc' ].
    + intros a Ha. apply Hst'G. exact Ha.
    + intros r Hr. apply Hsr'G. exact Hr.
  - split; [ | split; [ | exact Hlc' ] ].
    + intros a Ha. unfold st'.
      destruct (AtomSetImpl.mem a V) eqn:E1.
      * apply AtomSetFacts.mem_iff in E1. exfalso. apply Ha. fsetdec.
      * destruct (AtomSetImpl.mem a A) eqn:E2; [ | reflexivity ].
        apply AtomSetFacts.mem_iff in E2. exfalso. apply Ha. fsetdec.
    + intros r Hr. unfold sr'.
      destruct (AtomSetImpl.mem r Vr) eqn:E1.
      * apply AtomSetFacts.mem_iff in E1. exfalso. apply Hr. fsetdec.
      * destruct (AtomSetImpl.mem r AR) eqn:E2; [ | reflexivity ].
        apply AtomSetFacts.mem_iff in E2. exfalso. apply Hr. fsetdec.
  - unfold tr_compat. repeat split; intros a Ha.
    + rewrite (Hst'G a Ha). simpl. fsetdec.
    + rewrite (Hst'G a Ha). simpl. fsetdec.
    + rewrite (Hsr'G a Ha). simpl. fsetdec.
    + rewrite (Hsr'G a Ha). simpl. fsetdec.
Qed.

(* The parameter of a function is replaced by a value of its type. *)
Lemma subst_of_subst_gen : forall D Sd G x U e T u,
  supp_ok D Sd ->
  has_type D ((x ~ sch_mono U) ++ G) e T ->
  is_gen_value u = true ->
  has_type D G u U ->
  has_type D G (subst_exp u x e) T.
Proof using has_type_uniq has_type_tsubst has_type_regular has_type_subst_gen.
  intros D Sd G x U e T u HS Hty Hgu Hu.
  set (S0 := ftv_ctx G `union` ftv_sch (sch_mono U)).
  set (SR := frv_ctx G `union` frv_sch (sch_mono U)).
  refine (proj1 (has_type_subst_gen x (sch_mono U) u G
                   (fun D' => (forall a, a `in` S0 -> D' a = D a) /\ (forall r, r `in` SR -> drk D' r = drk D r))
                   Hgu (has_type_regular _ _ _ _ Hu) _ _ _) D _ e T Hty Sd HS _ nil eq_refl).
  - intros D' V k Hv [Hag Hagr]. split.
    + intros a Ha. rewrite ext_out; [ apply Hag; exact Ha | intro Hav; exact (Hv a Hav Ha) ].
    + intros r Hr. rewrite ext_drk. apply Hagr. exact Hr.
  - intros D' V rk Hv [Hag Hagr]. split.
    + intros a Ha. rewrite extr_dsort. apply Hag. exact Ha.
    + intros r Hr. rewrite extr_out; [ apply Hagr; exact Hr | intro Hrv; exact (Hv r Hrv Hr) ].
  - intros D' Sd' T' HS' [Hag Hagr] Hi. apply inst_mono_eq in Hi. subst T'.
    eapply denv_agree_of_tsubst with (D0 := D) (Sd0 := Sd) (ST := S0) (SR := SR);
      [ exact Hu | exact HS | exact HS' | | | | | exact Hag | exact Hagr ].
    + unfold S0. fsetdec.
    + unfold S0. rewrite ftv_sch_mono. fsetdec.
    + unfold SR. fsetdec.
    + unfold SR. rewrite frv_sch_mono. fsetdec.
  - split; intros; reflexivity.
Qed.

Lemma field_subst_of_subst_gen : forall D Sd G x U fs R u,
  supp_ok D Sd ->
  has_fields D ((x ~ sch_mono U) ++ G) fs R ->
  is_gen_value u = true ->
  has_type D G u U ->
  has_fields D G (subst_fields u x fs) R.
Proof using has_type_uniq has_type_tsubst has_type_regular has_type_subst_gen.
  intros D Sd G x U fs R u HS Hty Hgu Hu.
  set (S0 := ftv_ctx G `union` ftv_sch (sch_mono U)).
  set (SR := frv_ctx G `union` frv_sch (sch_mono U)).
  refine (proj2 (has_type_subst_gen x (sch_mono U) u G
                   (fun D' => (forall a, a `in` S0 -> D' a = D a) /\ (forall r, r `in` SR -> drk D' r = drk D r))
                   Hgu (has_type_regular _ _ _ _ Hu) _ _ _) D _ fs R Hty Sd HS _ nil eq_refl).
  - intros D' V k Hv [Hag Hagr]. split.
    + intros a Ha. rewrite ext_out; [ apply Hag; exact Ha | intro Hav; exact (Hv a Hav Ha) ].
    + intros r Hr. rewrite ext_drk. apply Hagr. exact Hr.
  - intros D' V rk Hv [Hag Hagr]. split.
    + intros a Ha. rewrite extr_dsort. apply Hag. exact Ha.
    + intros r Hr. rewrite extr_out; [ apply Hagr; exact Hr | intro Hrv; exact (Hv r Hrv Hr) ].
  - intros D' Sd' T' HS' [Hag Hagr] Hi. apply inst_mono_eq in Hi. subst T'.
    eapply denv_agree_of_tsubst with (D0 := D) (Sd0 := Sd) (ST := S0) (SR := SR);
      [ exact Hu | exact HS | exact HS' | | | | | exact Hag | exact Hagr ].
    + unfold S0. fsetdec.
    + unfold S0. rewrite ftv_sch_mono. fsetdec.
    + unfold SR. fsetdec.
    + unfold SR. rewrite frv_sch_mono. fsetdec.
  - split; intros; reflexivity.
Qed.

(* A [let]-bound name is replaced by its value.  The bound term was typed
   under the environment extended with the sorts and kinds the scheme records,
   and every instance of the scheme is typed through [inst_gen_of_tsubst]. *)
Lemma subst_poly_of_subst_gen : forall D Sd G P x T1 k rk e T2 v,
  ftv_ctx G [<=] ftv_ctx P -> frv_ctx G [<=] frv_ctx P ->
  supp_ok D Sd ->
  has_type D ((x ~ gen P T1 k rk) ++ G) e T2 ->
  is_gen_value v = true ->
  has_type (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx P)) k)
               (AtomSetImpl.diff (frv_typ T1) (frv_ctx P)) rk) G v T1 ->
  has_type D G (subst_exp v x e) T2.
Proof using has_type_uniq has_type_tsubst has_type_regular has_type_subst_gen.
  intros D Sd G P x T1 k rk e T2 v HGP HGPr HS Hty Hgv Hv.
  set (S0 := ftv_ctx G `union` ftv_sch (gen P T1 k rk)).
  set (SR := frv_ctx G `union` frv_sch (gen P T1 k rk)).
  refine (proj1 (has_type_subst_gen x (gen P T1 k rk) v G
                   (fun D' => (forall a, a `in` S0 -> D' a = D a) /\ (forall r, r `in` SR -> drk D' r = drk D r))
                   Hgv (has_type_regular _ _ _ _ Hv) _ _ _) D _ e T2 Hty Sd HS _ nil eq_refl).
  - intros D' V k' Hvv [Hag Hagr]. split.
    + intros a Ha. rewrite ext_out; [ apply Hag; exact Ha | intro Hav; exact (Hvv a Hav Ha) ].
    + intros r Hr. rewrite ext_drk. apply Hagr. exact Hr.
  - intros D' V rk' Hvv [Hag Hagr]. split.
    + intros a Ha. rewrite extr_dsort. apply Hag. exact Ha.
    + intros r Hr. rewrite extr_out; [ apply Hagr; exact Hr | intro Hrv; exact (Hvv r Hrv Hr) ].
  - intros D' Sd' T' HS' [Hag Hagr] Hi.
    eapply inst_gen_of_tsubst with (D0 := D) (Sd0 := Sd) (P := P);
      [ exact HGP | exact HGPr | exact Hv | exact Hi | exact HS | exact HS' | | ].
    + intros a Ha. apply Hag. unfold S0. fsetdec.
    + intros r Hr. apply Hagr. unfold SR. fsetdec.
  - split; intros; reflexivity.
Qed.

End Closure.
