(* Renaming the variable a binder opens with, for [typing_eq] (the counterpart of
   Calculus/Renaming.v).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Renaming.
Require Import Goat.Calculus.TypingEq.
Require Import Goat.Calculus.TypingEqSubst.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma typing_rename_var_mut_q : forall x y sc G1,
  (forall D Gm e T, typing_eq D Gm e T -> forall G2,
     Gm = G2 ++ (x ~ sc) ++ G1 -> y `notin` dom Gm ->
     typing_eq D (G2 ++ (y ~ sc) ++ G1) (subst_exp (e_fvar_f y) x e) T) /\
  (forall D Gm fs R, field_typing_eq D Gm fs R -> forall G2,
     Gm = G2 ++ (x ~ sc) ++ G1 -> y `notin` dom Gm ->
     field_typing_eq D (G2 ++ (y ~ sc) ++ G1) (subst_fields (e_fvar_f y) x fs) R).
Proof.
  intros x y sc G1.
  apply typing_eq_field_mutind.
  - (* TQ_Var *)
    intros D G z s T Hu Hb Hi G2 Hg Hy. subst G.
    destruct (binds_rename_mid G2 G1 x y z sc s Hb Hu) as [[-> [-> Hb']]|[Hne Hb']].
    + rewrite subst_self. eapply TQ_Var; [ eapply uniq_rename_mid; eauto | exact Hb' | exact Hi ].
    + rewrite subst_neq by congruence.
      eapply TQ_Var; [ eapply uniq_rename_mid; eauto | exact Hb' | exact Hi ].
  - intros D G n T Hu Hs G2 Hg Hy. subst G. cbn [subst_exp]. apply TQ_Num; [ eapply uniq_rename_mid; eauto | exact Hs ].
  - intros D G d Hu G2 Hg Hy. subst G. cbn [subst_exp]. apply TQ_Dec. eapply uniq_rename_mid; eauto.
  - intros D G Hu G2 Hg Hy. subst G. cbn [subst_exp]. apply TQ_True. eapply uniq_rename_mid; eauto.
  - intros D G Hu G2 Hg Hy. subst G. cbn [subst_exp]. apply TQ_False. eapply uniq_rename_mid; eauto.
  - (* TQ_Abs *)
    intros L D G e T1 T2 Hb IH G2 Hg Hy. subst G. cbn [subst_exp].
    apply TQ_Abs with (L := L `union` {{x}} `union` {{y}}).
    intros z Hz.
    assert (Hzx : z <> x) by fsetdec.
    assert (HzL : z `notin` L) by fsetdec.
    assert (Hshape : (z ~ sch_mono T1) ++ G2 ++ (x ~ sc) ++ G1
                     = ((z ~ sch_mono T1) ++ G2) ++ (x ~ sc) ++ G1)
      by (rewrite <- app_assoc; reflexivity).
    assert (Hydom : y `notin` dom ((z ~ sch_mono T1) ++ G2 ++ (x ~ sc) ++ G1))
      by (simpl in *; fsetdec).
    pose proof (IH z HzL ((z ~ sch_mono T1) ++ G2) Hshape Hydom) as IH'.
    rewrite (subst_open_var e (e_fvar_f y) x z Hzx (lc_fvar_f y)) in IH'.
    rewrite <- app_assoc in IH'. exact IH'.
  - (* TQ_App *)
    intros D G e1 e2 T1 T2 H1 IH1 H2 IH2 G2 Hg Hy. subst G. cbn [subst_exp].
    eapply TQ_App; [ eapply IH1 | eapply IH2 ]; eauto.
  - (* TQ_Let *)
    intros L D G e1 e2 T1 T2 k rk Tm Hgv Hlp H1 IH1 Hb IH2 G2 Hg Hy. subst G. cbn [subst_exp].
    apply TQ_Let with (L := L `union` {{x}} `union` {{y}}) (T1 := T1) (k := k) (rk := rk) (Tm := Tm).
    + apply is_gen_subst; [ reflexivity | exact Hgv ].
    + pose proof (ftv_ctx_swap_mid G2 G1 x y sc) as Hsw.
      intros Hc a Ha. apply (Hlp (let_open_subst _ _ _ Hc) a).
      rewrite !ftv_pin_ctx in *. fsetdec.
    + eapply typing_pw_q; [ eapply IH1; eauto | ].
      apply denv_eq_trans with (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (G2 ++ (y ~ sc) ++ G1)))) k)
                                 (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (G2 ++ (x ~ sc) ++ G1)))) rk).
      * apply extr_pw. apply ext_set_eq_d. rewrite !ftv_pin_ctx, (ftv_ctx_swap_mid G2 G1 x y sc). reflexivity.
      * apply extr_set_eq. rewrite !frv_pin_ctx, (frv_ctx_swap_mid G2 G1 x y sc). reflexivity.
    + intros z Hz.
      assert (Hzx : z <> x) by fsetdec.
      assert (HzL : z `notin` L) by fsetdec.
      assert (Hshape : (z ~ gen (pin_ctx Tm (G2 ++ (x ~ sc) ++ G1)) T1 k rk) ++ G2 ++ (x ~ sc) ++ G1
                       = ((z ~ gen (pin_ctx Tm (G2 ++ (x ~ sc) ++ G1)) T1 k rk) ++ G2) ++ (x ~ sc) ++ G1)
        by (rewrite <- app_assoc; reflexivity).
      assert (Hydom : y `notin` dom ((z ~ gen (pin_ctx Tm (G2 ++ (x ~ sc) ++ G1)) T1 k rk) ++ G2 ++ (x ~ sc) ++ G1))
        by (simpl in *; fsetdec).
      pose proof (IH2 z HzL ((z ~ gen (pin_ctx Tm (G2 ++ (x ~ sc) ++ G1)) T1 k rk) ++ G2) Hshape Hydom) as IH'.
      rewrite (subst_open_var e2 (e_fvar_f y) x z Hzx (lc_fvar_f y)) in IH'.
      rewrite <- app_assoc in IH'.
      eapply typing_sch_equiv_ctx_q; [ exact IH' | ].
      apply ctx_equiv_cons; [ apply gen_pin_swap_mid | apply ctx_equiv_refl ].
  - (* TQ_LetMono *)
    intros L D G e1 e2 T1 T2 H1 IH1 Hb IH2 G2 Hg Hy. subst G. cbn [subst_exp].
    apply TQ_LetMono with (L := L `union` {{x}} `union` {{y}}) (T1 := T1).
    + eapply IH1; eauto.
    + intros z Hz.
      assert (Hzx : z <> x) by fsetdec.
      assert (HzL : z `notin` L) by fsetdec.
      assert (Hshape : (z ~ sch_mono T1) ++ G2 ++ (x ~ sc) ++ G1
                       = ((z ~ sch_mono T1) ++ G2) ++ (x ~ sc) ++ G1)
        by (rewrite <- app_assoc; reflexivity).
      assert (Hydom : y `notin` dom ((z ~ sch_mono T1) ++ G2 ++ (x ~ sc) ++ G1))
        by (simpl in *; fsetdec).
      pose proof (IH2 z HzL ((z ~ sch_mono T1) ++ G2) Hshape Hydom) as IH'.
      rewrite (subst_open_var e2 (e_fvar_f y) x z Hzx (lc_fvar_f y)) in IH'.
      rewrite <- app_assoc in IH'. exact IH'.
  - (* TQ_Letrec *)
    intros L D G fs e2 R T k rk Hfg Hf IHf Hb IH2 G2 Hg Hy. subst G. cbn [subst_exp].
    apply TQ_Letrec with (L := L `union` {{x}} `union` {{y}}) (R := R) (k := k) (rk := rk).
    + apply fn_group_subst; exact Hfg.
    + intros z Hz.
      assert (Hzx : z <> x) by fsetdec.
      assert (HzL : z `notin` L) by fsetdec.
      assert (Hshape : (z ~ sch_mono (typ_Record R)) ++ G2 ++ (x ~ sc) ++ G1
                       = ((z ~ sch_mono (typ_Record R)) ++ G2) ++ (x ~ sc) ++ G1)
        by (rewrite <- app_assoc; reflexivity).
      assert (Hydom : y `notin` dom ((z ~ sch_mono (typ_Record R)) ++ G2 ++ (x ~ sc) ++ G1))
        by (simpl in *; fsetdec).
      pose proof (IHf z HzL ((z ~ sch_mono (typ_Record R)) ++ G2) Hshape Hydom) as IH'.
      rewrite (subst_open_fields_var fs (e_fvar_f y) x z Hzx (lc_fvar_f y)) in IH'.
      rewrite <- app_assoc in IH'.
      eapply field_typing_eq_pw; [ exact IH' | ].
      apply denv_eq_trans with (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx (G2 ++ (y ~ sc) ++ G1))) k)
                                 (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx (G2 ++ (x ~ sc) ++ G1))) rk).
      * apply extr_pw. apply ext_set_eq_d. rewrite (ftv_ctx_swap_mid G2 G1 x y sc). reflexivity.
      * apply extr_set_eq. rewrite (frv_ctx_swap_mid G2 G1 x y sc). reflexivity.
    + intros z Hz.
      assert (Hzx : z <> x) by fsetdec.
      assert (HzL : z `notin` L) by fsetdec.
      assert (Hshape : (z ~ gen (G2 ++ (x ~ sc) ++ G1) (typ_Record R) k rk) ++ G2 ++ (x ~ sc) ++ G1
                       = ((z ~ gen (G2 ++ (x ~ sc) ++ G1) (typ_Record R) k rk) ++ G2) ++ (x ~ sc) ++ G1)
        by (rewrite <- app_assoc; reflexivity).
      assert (Hydom : y `notin` dom ((z ~ gen (G2 ++ (x ~ sc) ++ G1) (typ_Record R) k rk) ++ G2 ++ (x ~ sc) ++ G1))
        by (simpl in *; fsetdec).
      pose proof (IH2 z HzL ((z ~ gen (G2 ++ (x ~ sc) ++ G1) (typ_Record R) k rk) ++ G2) Hshape Hydom) as IH'.
      rewrite (subst_open_var e2 (e_fvar_f y) x z Hzx (lc_fvar_f y)) in IH'.
      rewrite <- app_assoc in IH'.
      eapply typing_sch_equiv_ctx_q; [ exact IH' | ].
      apply ctx_equiv_cons; [ apply gen_swap_mid | apply ctx_equiv_refl ].
  - (* TQ_Record *)
    intros D G fs R Hf IH Hnm Hd G2 Hg Hy. subst G. cbn [subst_exp].
    apply TQ_Record; [ eapply IH; eauto | rewrite (no_meth_marks _ _ (marks_subst_fields fs (e_fvar_f y) x)); exact Hnm
                    | rewrite labels_subst_fields; exact Hd ].
  - (* TQ_Obj *)
    intros D G fs R Rt Hf IH Hms Hd G2 Hg Hy. subst G. cbn [subst_exp].
    apply TQ_Obj with (Rt := Rt); [ eapply IH; eauto | eapply meths_shared_marks; [ exact Hms | symmetry; apply marks_subst_fields ]
                                | rewrite labels_subst_fields; exact Hd ].
  - (* TQ_Proj *)
    intros D G e l T R Ht IH G2 Hg Hy. subst G. cbn [subst_exp].
    eapply TQ_Proj. eapply IH; eauto.
  - (* TQ_Conv *)
    intros D G e T T' Ht IH Hteq G2 Hg Hy. subst G.
    eapply TQ_Conv; [ eapply IH; eauto | exact Hteq ].
  - intros D G Hu G2 Hg Hy. subst G. cbn [subst_exp]. apply TQ_Unit. eapply uniq_rename_mid; eauto.
  - intros D G q Hu G2 Hg Hy. subst G. cbn [subst_exp]. apply TQ_Str. eapply uniq_rename_mid; eauto.
  - (* TQ_If *)
    intros D G e1 e2 e3 T Ht1 IH1 Ht2 IH2 Ht3 IH3 G2 Hg Hy. subst G. cbn [subst_exp].
    apply TQ_If; [ eapply IH1 | eapply IH2 | eapply IH3 ]; eauto.
  - (* TQ_ToFloat *)
    intros D G e A Ht IH Hs G2 Hg Hy. subst G. cbn [subst_exp].
    eapply TQ_ToFloat; [ eapply IH; eauto | exact Hs ].
  - (* TQ_Bin *)
    intros D G e1 o e2 A B R Ht1 IH1 Ht2 IH2 Hs G2 Hg Hy. subst G. cbn [subst_exp].
    eapply TQ_Bin; [ eapply IH1 | eapply IH2 | exact Hs ]; eauto.
  - (* TQ_Spread *)
    intros D G e1 l e2 P T R Ht1 IH1 Ht2 IH2 G2 Hg Hy. subst G. cbn [subst_exp].
    eapply TQ_Spread; [ eapply IH1 | eapply IH2 ]; eauto.
  - (* TQ_SpreadL *)
    intros D G e1 l e2 T R Ht1 IH1 Hl Ht2 IH2 G2 Hg Hy. subst G. cbn [subst_exp].
    eapply TQ_SpreadL; [ eapply IH1 | exact Hl | eapply IH2 ]; eauto.
  - (* TQ_Restrict *)
    intros D G e l R0 T R Ht IH Hrm G2 Hg Hy. subst G. cbn [subst_exp].
    eapply TQ_Restrict; [ eapply IH; eauto | exact Hrm ].
  - (* TQ_Con *)
    intros D G w tg e Ts Hlt Ht IH G2 Hg Hy. subst G. cbn [subst_exp].
    eapply TQ_Con; [ exact Hlt | eapply IH; eauto ].
  - (* TQ_Match *)
    intros L D G w Ts e ars T Ht IHe Hwf Harm IHarm Hdef IHdef G2 Hg Hy. subst G. cbn [subst_exp].
    apply TQ_Match with (L := L `union` {{x}} `union` {{y}}) (w := w) (Ts := Ts).
    + eapply IHe; eauto.
    + apply arms_wf_subst. exact Hwf.
    + intros tg b Hf z Hz.
      destruct (arms_find_subst_inv _ _ _ _ _ Hf) as [b0 [-> Hf0]].
      assert (Hzx : z <> x) by fsetdec.
      assert (HzL : z `notin` L) by fsetdec.
      assert (Hshape : (z ~ sch_mono (tag_payload w Ts tg)) ++ G2 ++ (x ~ sc) ++ G1
                       = ((z ~ sch_mono (tag_payload w Ts tg)) ++ G2) ++ (x ~ sc) ++ G1)
        by (rewrite <- app_assoc; reflexivity).
      assert (Hydom : y `notin` dom ((z ~ sch_mono (tag_payload w Ts tg)) ++ G2 ++ (x ~ sc) ++ G1))
        by (simpl in *; fsetdec).
      pose proof (IHarm tg b0 Hf0 z HzL ((z ~ sch_mono (tag_payload w Ts tg)) ++ G2) Hshape Hydom) as IH'.
      rewrite (subst_open_var b0 (e_fvar_f y) x z Hzx (lc_fvar_f y)) in IH'.
      rewrite <- app_assoc in IH'. exact IH'.
    + intros e0 Hd.
      destruct (arms_default_subst_inv _ _ _ _ Hd) as [e1 [-> Hd0]]. eapply IHdef; eauto.
  - intros D G Hu G2 Hg Hy. subst G. cbn [subst_fields]. apply FQ_nil_typing_eq. eapply uniq_rename_mid; eauto.
  - intros D G l e T fs R Ht IH1 Hf IH2 G2 Hg Hy. subst G. cbn [subst_fields].
    eapply FQ_cons_typing_eq; [ eapply IH1 | eapply IH2 ]; eauto.
  - intros D G l e T fs R Ht IH1 Hf IH2 G2 Hg Hy. subst G. cbn [subst_fields].
    eapply FQ_meth; [ eapply IH1 | eapply IH2 ]; eauto.
Qed.

(* The form a single-name derivation uses: a derivation for the body opened at [x]
   carries over to the body opened at any other name fresh for the context. *)
Lemma typing_rename_var_q : forall D G x y sc e T,
  typing_eq D ((x ~ sc) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T ->
  x `notin` fv_exp e -> y `notin` dom G -> y <> x ->
  typing_eq D ((y ~ sc) ++ G) (open_exp_wrt_exp e (e_fvar_f y)) T.
Proof.
  intros D G x y sc e T Hty Hx Hy Hne.
  pose proof (proj1 (typing_rename_var_mut_q x y sc G) _ _ _ _ Hty nil eq_refl) as H.
  simpl in H. rewrite (subst_intro e x (e_fvar_f y) Hx).
  apply H. simpl. fsetdec.
Qed.
