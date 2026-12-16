(* Type safety for [typing_eq]: substitution, weakening and preservation (the
   counterpart of GoatSound.v), and with GoatTypingEqMeta.v's [progress_q], the
   safety theorem of the fold-free equi-recursive calculus.

   The proofs are those of GoatSound.v.  The conversion rule is the only case
   that differs: it is closed under substitution by [geq_ap] where GoatSound.v
   uses [teqD_ap], and the cases for [fold] and [unfold] are gone.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatProofs.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatMu.
Require Import Goat.GoatTags.
Require Import Goat.GoatRecArith.
Require Import Goat.GoatMeta.
Require Import Goat.GoatSpread.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatBij.
Require Import Goat.GoatHM.
Require Import Goat.GoatSound.
Require Import Goat.GoatEqui.
Require Import Goat.GoatConvEq.
Require Import Goat.GoatTypingEq.
Require Import Goat.GoatTypingEqMeta.
Require Import Goat.GoatTypingEqSpread.
Require Import Goat.GoatTypingEqSubst.
Require Import Stdlib.Lists.List.

Lemma typing_uniq_mut_q :
  (forall D G e T, typing_eq D G e T -> uniq G) /\
  (forall D G fs R, field_typing_eq D G fs R -> uniq G).
Proof.
  apply typing_eq_field_mutind; intros; auto;
    (* TQ_Abs / TQ_Let: recover uniq G from the cofinite body premise *)
    try (pick fresh x;
         match goal with
         | H : forall y, y `notin` ?L -> uniq _ |- uniq ?G =>
             specialize (H x ltac:(auto)); apply uniq_cons_iff in H; apply H
         end).
Qed.

Lemma typing_uniq_q : forall D G e T, typing_eq D G e T -> uniq G.
Proof. intros. eapply (proj1 typing_uniq_mut_q); eauto. Qed.

Lemma ftv_sch_gen_sub : forall G T k rk, ftv_sch (gen G T k rk) [<=] ftv_ctx G.
Proof. intros. unfold ftv_sch, gen; simpl. fsetdec. Qed.

Lemma frv_sch_gen_sub : forall G T k rk, frv_sch (gen G T k rk) [<=] frv_ctx G.
Proof. intros. unfold frv_sch, gen; simpl. fsetdec. Qed.

(* a substitution fixing the context's free vars relates the context to itself *)
Lemma ctx_subst_fix : forall st sr G,
  (forall a, a `in` ftv_ctx G -> st a = typ_Var a) ->
  (forall r, r `in` frv_ctx G -> sr r = row_Var r) ->
  lc_sub st sr ->
  ctx_subst st sr G G.
Proof.
  intros st sr G Hf Hfr Hl x s Hb. exists s. split; [exact Hb|].
  apply sch_subst_fix; [ | | exact Hl ].
  - intros a Ha. apply Hf. assert (ftv_sch s [<=] ftv_ctx G) by (eapply binds_ftv_sch; eauto). fsetdec.
  - intros r Hr. apply Hfr. assert (frv_sch s [<=] frv_ctx G) by (eapply binds_frv_sch; eauto). fsetdec.
Qed.

Lemma typing_tsubst_gen_mut_q :
  (forall D G e T, typing_eq D G e T -> forall st sr G' D' A S S',
      uniq G' -> supp_ok D S -> supp_ok D' S' -> kres D D' st -> rkres D D' sr ->
      ctx_subst st sr G G' -> tr_supp st sr A -> tr_compat st sr G G' ->
      typing_eq D' G' e (ap_typ st sr T)) /\
  (forall D G fs R, field_typing_eq D G fs R -> forall st sr G' D' A S S',
      uniq G' -> supp_ok D S -> supp_ok D' S' -> kres D D' st -> rkres D D' sr ->
      ctx_subst st sr G G' -> tr_supp st sr A -> tr_compat st sr G G' ->
      field_typing_eq D' G' fs (ap_row st sr R)).
Proof.
  apply typing_eq_field_mutind.
  - (* TQ_Var: the scheme in [G] has a matching scheme in [G'], and any instance
       of the first becomes an instance of the second. *)
    intros D G x s T Hu Hb Hi st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    destruct (ctx_subst_binds _ _ _ _ _ _ Hcs Hb) as [s' [Hb' Hss]].
    apply TQ_Var with (s := s'); auto. apply (Hss D D' Hk Hkr). exact Hi.
  - intros D G n T Hu Hs st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    apply TQ_Num; auto. eapply sat_ap; eauto.
  - intros D G d Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. apply TQ_Dec; auto.
  - intros D G Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. apply TQ_True; auto.
  - intros D G Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. apply TQ_False; auto.
  - (* TQ_Abs: the body is typed with the parameter added at [T1]. *)
    intros L D G e T1 T2 Ht IH st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    apply TQ_Abs with (L := L `union` dom G'). intros x Hx.
    apply (IH x ltac:(fsetdec) st sr ((x ~ sch_mono (ap_typ st sr T1)) ++ G') D' A S S').
    + constructor; [ assumption | fsetdec ].
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + apply ctx_subst_cons; [ apply sch_subst_mono | assumption ].
    + assumption.
    + apply tr_compat_cons_mono; assumption.
  - (* TQ_App: nothing is bound. *)
    intros D G e1 e2 T1 T2 Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    simpl in *. eapply TQ_App; [ eapply IH1 | eapply IH2 ]; eauto.
  - (* TQ_Let: the renaming of the generalized variables is [tsubst_gen_core];
       here we rebuild the [let] around it. *)
    intros L0 D G e1 e2 T1 T2 k rk Tm Hgv Hlp Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    destruct (tsubst_gen_pin G Tm T1 k rk st sr G' A D D' S S' HS HS' Hk Hkr Hcs Hsupp Hcompat)
      as [s' [st1 [sr1 [A1 [N [Nr [k' [rk' [Hk1 [Hkr1 [Hcs1 [Hsupp1 [Hcompat1 [HN [HNr [HS1 [Hsi [Hbr [Hcx Hlk]]]]]]]]]]]]]]]]]]].
    apply TQ_Let with (L := L0 `union` dom G') (T1 := ap_typ st1 sr1 T1) (k := k') (rk := rk')
      (Tm := ap_typ st sr Tm);
      [ assumption | | | ].
    + intros Hc a Ha. apply (proj2 (HN a)) in Ha.
      destruct (Hlk a Ha) as [b [Hb Hkb]]. rewrite Hkb. apply Hlp; assumption.
    + eapply typing_pw_q.
      * apply (IH1 st1 sr1 G' (extr (ext D' N k') Nr rk') A1
                 (S `union` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))
                    `union` AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G)))
                 (S' `union` N `union` Nr)
                 Hu' (supp_ok_ext2 _ _ _ _ _ _ HS) HS1 Hk1 Hkr1 Hcs1 Hsupp1 Hcompat1).
      * apply denv_eq_trans with (D2 := extr (ext D' (AtomSetImpl.diff (ftv_typ (ap_typ st1 sr1 T1))
                                         (ftv_ctx (pin_ctx (ap_typ st sr Tm) G'))) k') Nr rk').
        -- apply extr_pw. apply ext_set_eq_d. exact HN.
        -- apply extr_set_eq. exact HNr.
    + intros x Hx.
      apply typing_sch_equiv_ctx_q with (G := (x ~ s') ++ G').
      * apply (IH2 x ltac:(fsetdec) st sr ((x ~ s') ++ G') D' A S S').
        -- constructor; [ assumption | fsetdec ].
        -- assumption.
        -- assumption.
        -- assumption.
        -- assumption.
        -- apply ctx_subst_cons; [ exact Hsi | exact Hcs ].
        -- exact Hsupp.
        -- apply Hcx.
      * apply ctx_equiv_cons; [ exact Hbr | apply ctx_equiv_refl ].
  - (* TQ_LetMono: the binding is monomorphic, so it is the function case. *)
    intros L0 D G e1 e2 T1 T2 Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    apply TQ_LetMono with (L := L0 `union` dom G') (T1 := ap_typ st sr T1);
      [ eapply IH1; eauto | ].
    intros x Hx.
    apply (IH2 x ltac:(fsetdec) st sr ((x ~ sch_mono (ap_typ st sr T1)) ++ G') D' A S S').
    + constructor; [ assumption | fsetdec ].
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + apply ctx_subst_cons; [ apply sch_subst_mono | assumption ].
    + assumption.
    + apply tr_compat_cons_mono; assumption.
  - (* TQ_Letrec: the members are typed with the group's record type [R]
       monomorphic, and the body with the group generalized like a [let]. *)
    intros L0 D G fs e2 R T k rk Hfg Hfs IHfs Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    destruct (tsubst_gen_core G (typ_Record R) k rk st sr G' A D D' S S' HS HS' Hk Hkr Hcs Hsupp Hcompat)
      as [s' [st1 [sr1 [A1 [N [Nr [k' [rk' [Hk1 [Hkr1 [Hcs1 [Hsupp1 [Hcompat1 [HN [HNr [HS1 [Hsi [Hbr [Hcx _]]]]]]]]]]]]]]]]]]].
    apply TQ_Letrec with (L := L0 `union` dom G') (R := ap_row st1 sr1 R) (k := k') (rk := rk');
      [ assumption | | ].
    + intros p Hp.
      eapply field_typing_eq_pw.
      * apply (IHfs p ltac:(fsetdec) st1 sr1
                 ((p ~ sch_mono (ap_typ st1 sr1 (typ_Record R))) ++ G') (extr (ext D' N k') Nr rk') A1
                 (S `union` AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)
                    `union` AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G))
                 (S' `union` N `union` Nr)).
        -- constructor; [ assumption | fsetdec ].
        -- apply supp_ok_ext2. exact HS.
        -- exact HS1.
        -- exact Hk1.
        -- exact Hkr1.
        -- apply ctx_subst_cons; [ apply sch_subst_mono | assumption ].
        -- assumption.
        -- apply tr_compat_cons_mono; assumption.
      * apply denv_eq_trans with (D2 := extr (ext D' (AtomSetImpl.diff (ftv_typ (ap_typ st1 sr1 (typ_Record R)))
                                         (ftv_ctx G')) k') Nr rk').
        -- apply extr_pw. apply ext_set_eq_d. exact HN.
        -- apply extr_set_eq. exact HNr.
    + intros p Hp.
      apply typing_sch_equiv_ctx_q with (G := (p ~ s') ++ G').
      * apply (IH2 p ltac:(fsetdec) st sr ((p ~ s') ++ G') D' A S S').
        -- constructor; [ assumption | fsetdec ].
        -- assumption.
        -- assumption.
        -- assumption.
        -- assumption.
        -- apply ctx_subst_cons; [ exact Hsi | exact Hcs ].
        -- exact Hsupp.
        -- apply Hcx.
      * apply ctx_equiv_cons; [ exact Hbr | apply ctx_equiv_refl ].
  - (* TQ_Record *) intros D G fs R Ht IH Hnm Hd st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    apply TQ_Record; [ eapply IH; eauto | exact Hnm | exact Hd ].
  - (* TQ_Obj: the receiver row, the literal's row and every method's type are substituted alike *)
    intros D G fs R Rt Ht IH Hms Hd st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    pose proof (proj2 (proj2 Hsupp)) as Hl.
    apply TQ_Obj with (Rt := ap_row st sr Rt); [ eapply IH; eauto | | exact Hd ].
    rewrite <- (ap_row_tail_with st sr R Rt (field_typing_eq_plain_spine _ _ _ _ Ht)).
    apply meths_shared_ap; assumption.
  - (* TQ_Proj *) intros D G e l T R Ht IH st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    eapply TQ_Proj. simpl in IH. eapply IH; eauto.
  - (* TQ_Conv_teq *) intros D G e T T' Ht IH Hte st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    eapply TQ_Conv; [ eapply IH; eauto | eapply geq_ap; [ exact Hkr | exact (proj2 (proj2 Hsupp)) | exact Hte ] ].
  - (* TQ_Unit *) intros D G Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl. apply TQ_Unit; auto.
  - (* TQ_Str *) intros D G q Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl. apply TQ_Str; auto.
  - (* TQ_If *)
    intros D G e1 e2 e3 T Ht1 IH1 Ht2 IH2 Ht3 IH3 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    simpl in *. eapply TQ_If; [ eapply IH1 | eapply IH2 | eapply IH3 ]; eauto.
  - (* TQ_ToFloat: the operand's sort carries over; [Float] is closed. *)
    intros D G e A0 Ht IH Hs st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply TQ_ToFloat; [ eapply IH; eauto | eapply sat_ap; eauto ].
  - (* TQ_Bin: the signature is stable under a kind-respecting substitution. *)
    intros D G e1 o e2 A0 B0 R0 Ht1 IH1 Ht2 IH2 Hs st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    eapply TQ_Bin; [ eapply IH1; eauto | eapply IH2; eauto | eapply bin_sig_ap; eauto ].
  - (* TQ_Spread: the entry's types are substituted, its label is not. *)
    intros D G e1 l e2 P T R Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply TQ_Spread; [ eapply IH1; eauto | eapply IH2; eauto ].
  - (* TQ_SpreadL: a row that lacks the label by its kind still lacks it after a
       substitution that respects the kinds. *)
    intros D G e1 l e2 T R Ht1 IH1 Hl Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply TQ_SpreadL; [ eapply IH1; eauto | eapply rlacksD_ap; eassumption | eapply IH2; eauto ].
  - (* TQ_Restrict: [rm] is stable under substitution. *)
    intros D G e l R0 T R Ht IH Hrm st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply TQ_Restrict; [ eapply IH; eauto | eapply rm_ap; eauto ].
  - (* TQ_Con: the payload type depends on the parameters alone, and a
       substitution acts on the parameters. *)
    intros D G w tg e Ts Hlt Ht IH st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    rewrite ap_spine. apply TQ_Con; [ exact Hlt | ].
    rewrite <- ap_tag_payload. eapply IH; eauto.
  - (* TQ_Match: the arms bind the payload at its substituted type, as a
       function binds its parameter. *)
    intros L D G w Ts e ars T Ht IHe Hwf Harm IHarm Hdef IHdef
      st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat.
    apply TQ_Match with (L := L `union` dom G') (w := w) (Ts := map (ap_typ st sr) Ts).
    + rewrite <- ap_spine.
      change (typing_eq D' G' e (ap_typ st sr (typ_Grp w (spine Ts)))).
      eapply IHe; eauto.
    + exact Hwf.
    + intros tg b Hf x Hx. rewrite <- ap_tag_payload.
      apply (IHarm tg b Hf x ltac:(fsetdec) st sr
               ((x ~ sch_mono (ap_typ st sr (tag_payload w Ts tg))) ++ G') D' A S S').
      * constructor; [ assumption | fsetdec ].
      * assumption.
      * assumption.
      * assumption.
      * assumption.
      * apply ctx_subst_cons; [ apply sch_subst_mono | assumption ].
      * assumption.
      * apply tr_compat_cons_mono; assumption.
    + intros e0 Hd. eapply IHdef; eauto.
  - intros D G Hu st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl. apply FQ_nil; auto.
  - intros D G l e T fs R Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply FQ_cons; [ eapply IH1 | eapply IH2 ]; eauto.
  - intros D G l e T fs R Ht1 IH1 Ht2 IH2 st sr G' D' A S S' Hu' HS HS' Hk Hkr Hcs Hsupp Hcompat. simpl.
    eapply FQ_meth; [ eapply IH1 | eapply IH2 ]; eauto.
Qed.

Lemma typing_weaken_q : forall D S E F G e T,
  supp_ok D S ->
  typing_eq D (E ++ G) e T ->
  uniq (E ++ F ++ G) ->
  typing_eq D (E ++ F ++ G) e T.
Proof.
  intros D S E F G e T HS Hty Hu.
  assert (Heq : ap_typ idt idr T = T) by (apply ap_typ_pointwise_id; reflexivity).
  rewrite <- Heq.
  apply (proj1 typing_tsubst_gen_mut_q D (E ++ G) e T Hty idt idr (E ++ F ++ G) D {} S S).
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

Lemma typing_denv_agree_q : forall D0 D Sd0 Sd ST SR G e T,
  typing_eq D0 G e T -> supp_ok D0 Sd0 -> supp_ok D Sd ->
  ftv_ctx G [<=] ST -> ftv_typ T [<=] ST ->
  frv_ctx G [<=] SR -> frv_typ T [<=] SR ->
  (forall a, a `in` ST -> D a = D0 a) ->
  (forall r, r `in` SR -> drk D r = drk D0 r) ->
  typing_eq D G e T.
Proof.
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
  apply (proj1 typing_tsubst_gen_mut_q D0 G e T Hty st sr G D (A `union` AR) Sd0 Sd).
  - eapply typing_uniq_q; exact Hty.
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

Lemma typing_tsubst_fix_q : forall G e T st sr A,
  typing_eq d_any G e T -> tr_supp st sr A ->
  (forall a, a `in` ftv_ctx G -> st a = typ_Var a) ->
  (forall r, r `in` frv_ctx G -> sr r = row_Var r) ->
  typing_eq d_any G e (ap_typ st sr T).
Proof.
  intros G e T st sr A Hty Hsupp Hfa Hfr.
  apply (proj1 typing_tsubst_gen_mut_q d_any G e T Hty st sr G d_any A {} {}).
  - eapply typing_uniq_q; exact Hty.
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

Lemma typing_inst_gen_q : forall D0 D Sd0 Sd G P v T1 k rk W,
  ftv_ctx G [<=] ftv_ctx P -> frv_ctx G [<=] frv_ctx P ->
  typing_eq (extr (ext D0 (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx P)) k)
               (AtomSetImpl.diff (frv_typ T1) (frv_ctx P)) rk) G v T1 ->
  inst D W (gen P T1 k rk) ->
  supp_ok D0 Sd0 -> supp_ok D Sd ->
  (forall a, a `in` ftv_ctx G `union` ftv_sch (gen P T1 k rk) -> D a = D0 a) ->
  (forall r, r `in` frv_ctx G `union` frv_sch (gen P T1 k rk) -> drk D r = drk D0 r) ->
  typing_eq D G v W.
Proof.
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
  apply (proj1 typing_tsubst_gen_mut_q _ G v T1 Hv st' sr' G D (V `union` A `union` Vr `union` AR)
           (Sd0 `union` V `union` Vr) Sd).
  - eapply typing_uniq_q; exact Hv.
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

Lemma typing_subst_gen_mut_q : forall x s u G1 (Agree : denv -> Prop),
  is_gen_value u = true -> lc u ->
  (forall D V k, (forall a, a `in` V -> a `notin` ftv_ctx G1 `union` ftv_sch s) ->
     Agree D -> Agree (ext D V k)) ->
  (forall D V rk, (forall r, r `in` V -> r `notin` frv_ctx G1 `union` frv_sch s) ->
     Agree D -> Agree (extr D V rk)) ->
  (forall D Sd T, supp_ok D Sd -> Agree D -> inst D T s -> typing_eq D G1 u T) ->
  (forall D Gm e T, typing_eq D Gm e T -> forall Sd, supp_ok D Sd -> Agree D ->
     forall G2, Gm = G2 ++ (x ~ s) ++ G1 ->
     typing_eq D (G2 ++ G1) (subst_exp u x e) T) /\
  (forall D Gm fs R, field_typing_eq D Gm fs R -> forall Sd, supp_ok D Sd -> Agree D ->
     forall G2, Gm = G2 ++ (x ~ s) ++ G1 ->
     field_typing_eq D (G2 ++ G1) (subst_fields u x fs) R).
Proof.
  intros x s u G1 Agree Hgu Hlc Hext Hextr Hinst.
  (* the generalizing binders only see variables the whole context mentions *)
  assert (HV : forall G2 T V, V = AtomSetImpl.diff (ftv_typ T) (ftv_ctx (G2 ++ (x ~ s) ++ G1)) ->
                forall a, a `in` V -> a `notin` ftv_ctx G1 `union` ftv_sch s).
  { intros G2 T V HVe a Ha. subst V. apply AtomSetFacts.diff_iff in Ha as [_ Hn].
    rewrite ftv_ctx_app in Hn. simpl in Hn. fsetdec. }
  assert (HVp : forall Tm G2 T V,
            V = AtomSetImpl.diff (ftv_typ T) (ftv_ctx (pin_ctx Tm (G2 ++ (x ~ s) ++ G1))) ->
            forall a, a `in` V -> a `notin` ftv_ctx G1 `union` ftv_sch s).
  { intros Tm G2 T V HVe a Ha. subst V. apply AtomSetFacts.diff_iff in Ha as [_ Hn].
    rewrite ftv_pin_ctx, ftv_ctx_app in Hn. simpl in Hn. fsetdec. }
  assert (HVr : forall G2 T V, V = AtomSetImpl.diff (frv_typ T) (frv_ctx (G2 ++ (x ~ s) ++ G1)) ->
                forall r, r `in` V -> r `notin` frv_ctx G1 `union` frv_sch s).
  { intros G2 T V HVe r Hr. subst V. apply AtomSetFacts.diff_iff in Hr as [_ Hn].
    rewrite frv_ctx_app in Hn. simpl in Hn. fsetdec. }
  assert (HVrp : forall Tm G2 T V,
            V = AtomSetImpl.diff (frv_typ T) (frv_ctx (pin_ctx Tm (G2 ++ (x ~ s) ++ G1))) ->
            forall r, r `in` V -> r `notin` frv_ctx G1 `union` frv_sch s).
  { intros Tm G2 T V HVe r Hr. subst V. apply AtomSetFacts.diff_iff in Hr as [_ Hn].
    rewrite frv_pin_ctx, frv_ctx_app in Hn. simpl in Hn. fsetdec. }
  apply typing_eq_field_mutind.
  - (* TQ_Var *) intros D G y s0 T Huq Hb Hi Sd HSd Hag G2 Heq; subst.
    destruct (y == x) as [Hx|Hx].
    + subst y.
      assert (s0 = s) as Hs by (eapply binds_mid_eq; [ exact Hb | exact Huq ]).
      subst s0. rewrite subst_self.
      apply (typing_weaken_q D Sd nil G2 G1 u T HSd).
      * simpl. exact (Hinst D Sd T HSd Hag Hi).
      * simpl_alist. solve_uniq.
    + rewrite subst_neq by congruence.
      apply TQ_Var with (s := s0);
        [ solve_uniq | eapply binds_remove_mid; [ exact Hb | congruence ] | exact Hi ].
  - (* TQ_Num *) intros D G n T Huq Hs Sd HSd Hag G2 Heq; subst. simpl. apply TQ_Num; [ solve_uniq | exact Hs ].
  - (* TQ_Dec *) intros D G d Huq Sd HSd Hag G2 Heq; subst. simpl. apply TQ_Dec. solve_uniq.
  - (* TQ_True *) intros D G Huq Sd HSd Hag G2 Heq; subst. simpl. apply TQ_True. solve_uniq.
  - (* TQ_False *) intros D G Huq Sd HSd Hag G2 Heq; subst. simpl. apply TQ_False. solve_uniq.
  - (* TQ_Abs *) intros L D G e T1 T2 Hr IH Sd HSd Hag G2 Heq; subst. simpl.
    apply TQ_Abs with (L := L `union` dom (G2 ++ G1) `union` {{x}} `union` fv_exp u).
    intros x0 Hx0.
    rewrite <- (subst_open_var e u x x0) by (first [ fsetdec | exact Hlc ]).
    rewrite_env (((x0 ~ sch_mono T1) ++ G2) ++ G1).
    apply (IH x0 ltac:(fsetdec) Sd HSd Hag ((x0 ~ sch_mono T1) ++ G2)). simpl_alist. reflexivity.
  - (* TQ_App *) intros D G e1 e2 T1 T2 Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl. eapply TQ_App.
    + apply (IH1 Sd HSd Hag G2); reflexivity.
    + apply (IH2 Sd HSd Hag G2); reflexivity.
  - (* TQ_Let: removing [x] from the context shrinks it, so a type [Tm'] keeps
       the old context's variables pinned and the [let] quantifies what it did. *)
    intros L D G e1 e2 T1 T2 k rk Tm Hgv Hlp Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl.
    destruct (repin Tm (G2 ++ (x ~ s) ++ G1) (G2 ++ G1)
                (ftv_ctx_mid G2 x s G1) (frv_ctx_mid G2 x s G1)) as [Tm' [HFe HRe]].
    set (V := AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (G2 ++ (x ~ s) ++ G1)))).
    assert (HVe : forall a, a `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm' (G2 ++ G1))) <-> a `in` V)
      by (intro a; unfold V; rewrite HFe; reflexivity).
    set (Vr := AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (G2 ++ (x ~ s) ++ G1)))).
    apply TQ_Let with (L := L `union` dom (G2 ++ G1) `union` {{x}} `union` fv_exp u) (T1 := T1)
      (k := kup D V k) (rk := rkup D Vr rk) (Tm := Tm').
    + apply is_gen_subst; assumption.
    + apply lit_pinned_kup with (V := V); [ | intros a Ha; apply HVe; exact Ha ].
      intros Hc a Ha. apply (Hlp (let_open_subst u x e1 Hc) a Ha).
    + eapply typing_pw_q.
      * apply (IH1 (Sd `union` V `union` Vr) (supp_ok_ext2 _ _ _ _ _ _ HSd)
                 (Hextr _ Vr rk (HVrp Tm G2 T1 Vr eq_refl) (Hext D V k (HVp Tm G2 T1 V eq_refl) Hag)) G2);
          reflexivity.
      * apply denv_eq_trans with (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm' (G2 ++ G1))))
                                         (kup D V k)) Vr rk).
        -- apply extr_pw. apply ext_kup_d. intros b Hb. apply HVe. exact Hb.
        -- apply extr_rkup; [ intros; reflexivity | ].
           intros b Hb. apply AtomSetFacts.diff_iff in Hb as [Hb Hc].
           apply AtomSetFacts.diff_iff. split; [ exact Hb | ].
           intro Hd. apply Hc. apply HRe. exact Hd.
    + intros x0 Hx0.
      rewrite <- (subst_open_var e2 u x x0) by (first [ fsetdec | exact Hlc ]).
      eapply typing_ftv_mono_q.
      * rewrite_env (((x0 ~ gen (pin_ctx Tm (G2 ++ (x ~ s) ++ G1)) T1 k rk) ++ G2) ++ G1).
        apply (IH2 x0 ltac:(fsetdec) Sd HSd Hag
                 ((x0 ~ gen (pin_ctx Tm (G2 ++ (x ~ s) ++ G1)) T1 k rk) ++ G2)).
        simpl_alist. reflexivity.
      * simpl_alist. apply ctx_more_gen_cons; [ | apply ctx_more_gen_refl ].
        apply gen_more_gen; [ rewrite HFe; fsetdec | exact HRe ].
  - (* TQ_LetMono *) intros L D G e1 e2 T1 T2 Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl.
    apply TQ_LetMono with (L := L `union` dom (G2 ++ G1) `union` {{x}} `union` fv_exp u) (T1 := T1).
    + apply (IH1 Sd HSd Hag G2); reflexivity.
    + intros x0 Hx0.
      rewrite <- (subst_open_var e2 u x x0) by (first [ fsetdec | exact Hlc ]).
      rewrite_env (((x0 ~ sch_mono T1) ++ G2) ++ G1).
      apply (IH2 x0 ltac:(fsetdec) Sd HSd Hag ((x0 ~ sch_mono T1) ++ G2)). simpl_alist. reflexivity.
  - (* TQ_Letrec *) intros L D G fs e2 R T k rk Hfg Hfs IHfs Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl.
    set (V := AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx (G2 ++ (x ~ s) ++ G1))).
    set (Vr := AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx (G2 ++ (x ~ s) ++ G1))).
    apply TQ_Letrec with (L := L `union` dom (G2 ++ G1) `union` {{x}} `union` fv_exp u) (R := R)
      (k := kup D V k) (rk := rkup D Vr rk).
    + apply fn_group_subst; assumption.
    + intros p Hp.
      rewrite <- (subst_open_fields_var fs u x p) by (first [ fsetdec | exact Hlc ]).
      eapply field_typing_eq_pw.
      * rewrite_env (((p ~ sch_mono (typ_Record R)) ++ G2) ++ G1).
        apply (IHfs p ltac:(fsetdec) (Sd `union` V `union` Vr) (supp_ok_ext2 _ _ _ _ _ _ HSd)
                 (Hextr _ Vr rk (HVr G2 (typ_Record R) Vr eq_refl)
                    (Hext D V k (HV G2 (typ_Record R) V eq_refl) Hag))
                 ((p ~ sch_mono (typ_Record R)) ++ G2)). simpl_alist. reflexivity.
      * apply denv_eq_trans with (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx (G2 ++ G1)))
                                         (kup D V k)) Vr rk).
        -- apply extr_pw. apply ext_kup_d. intros b Hb. apply AtomSetFacts.diff_iff in Hb as [Hb Hc].
           apply AtomSetFacts.diff_iff. split; [ exact Hb | ].
           intro Hd. apply Hc. apply ftv_ctx_mid. exact Hd.
        -- apply extr_rkup; [ intros; reflexivity | ].
           intros b Hb. apply AtomSetFacts.diff_iff in Hb as [Hb Hc].
           apply AtomSetFacts.diff_iff. split; [ exact Hb | ].
           intro Hd. apply Hc. apply frv_ctx_mid. exact Hd.
    + intros p Hp.
      rewrite <- (subst_open_var e2 u x p) by (first [ fsetdec | exact Hlc ]).
      eapply typing_ftv_mono_q.
      * rewrite_env (((p ~ gen (G2 ++ (x ~ s) ++ G1) (typ_Record R) k rk) ++ G2) ++ G1).
        apply (IH2 p ltac:(fsetdec) Sd HSd Hag
                 ((p ~ gen (G2 ++ (x ~ s) ++ G1) (typ_Record R) k rk) ++ G2)).
        simpl_alist. reflexivity.
      * simpl_alist. apply ctx_more_gen_cons; [ | apply ctx_more_gen_refl ].
        apply gen_more_gen; rewrite ?ftv_ctx_app, ?frv_ctx_app; simpl; fsetdec.
  - (* TQ_Record *) intros D G fs R Hr IH Hnm Hd Sd HSd Hag G2 Heq; subst. simpl. apply TQ_Record;
      [ | rewrite (no_meth_marks _ _ (marks_subst_fields fs u x)); exact Hnm | rewrite labels_subst_fields; exact Hd ].
    apply (IH Sd HSd Hag G2); reflexivity.
  - (* TQ_Obj *) intros D G fs R Rt Hr IH Hms Hd Sd HSd Hag G2 Heq; subst. simpl. apply TQ_Obj with (Rt := Rt);
      [ | eapply meths_shared_marks; [ exact Hms | symmetry; apply marks_subst_fields ] | rewrite labels_subst_fields; exact Hd ].
    apply (IH Sd HSd Hag G2); reflexivity.
  - (* TQ_Proj *) intros D G e l T R Hr IH Sd HSd Hag G2 Heq; subst. simpl. eapply TQ_Proj.
    apply (IH Sd HSd Hag G2); reflexivity.
  - (* TQ_Conv *) intros D G e T T' Hr IH Hteq Sd HSd Hag G2 Heq; subst.
    eapply TQ_Conv; [ apply (IH Sd HSd Hag G2); reflexivity | exact Hteq ].
  - (* TQ_Unit *) intros D G Huq Sd HSd Hag G2 Heq; subst. simpl. apply TQ_Unit. solve_uniq.
  - (* TQ_Str *) intros D G q Huq Sd HSd Hag G2 Heq; subst. simpl. apply TQ_Str. solve_uniq.
  - (* TQ_If *) intros D G e1 e2 e3 T Hr1 IH1 Hr2 IH2 Hr3 IH3 Sd HSd Hag G2 Heq; subst. simpl.
    eapply TQ_If; [ apply (IH1 Sd HSd Hag G2) | apply (IH2 Sd HSd Hag G2) | apply (IH3 Sd HSd Hag G2) ];
      reflexivity.
  - (* TQ_ToFloat *) intros D G e A0 Hr IH Hs Sd HSd Hag G2 Heq; subst. simpl.
    eapply TQ_ToFloat; [ apply (IH Sd HSd Hag G2); reflexivity | exact Hs ].
  - (* TQ_Bin *) intros D G e1 o e2 A0 B0 R0 Hr1 IH1 Hr2 IH2 Hs Sd HSd Hag G2 Heq; subst. simpl.
    eapply TQ_Bin; [ apply (IH1 Sd HSd Hag G2) | apply (IH2 Sd HSd Hag G2) | exact Hs ]; reflexivity.
  - (* TQ_Spread *) intros D G e1 l e2 P T R Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl.
    eapply TQ_Spread; [ apply (IH1 Sd HSd Hag G2) | apply (IH2 Sd HSd Hag G2) ]; reflexivity.
  - (* TQ_SpreadL *) intros D G e1 l e2 T R Hr1 IH1 Hl Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl.
    eapply TQ_SpreadL; [ apply (IH1 Sd HSd Hag G2) | exact Hl | apply (IH2 Sd HSd Hag G2) ]; reflexivity.
  - (* TQ_Restrict *) intros D G e l R0 T R Hr IH Hrm Sd HSd Hag G2 Heq; subst. simpl.
    eapply TQ_Restrict; [ apply (IH Sd HSd Hag G2); reflexivity | exact Hrm ].
  - (* TQ_Con *) intros D G w tg e Ts Hlt Hr IH Sd HSd Hag G2 Heq; subst. simpl.
    eapply TQ_Con; [ exact Hlt | apply (IH Sd HSd Hag G2); reflexivity ].
  - (* TQ_Match: each arm is substituted under its binder, as a function body
       is; the arms of the result are the substituted arms, with the same
       tags, so the exhaustiveness premise carries over. *)
    intros L D G w Ts e ars T Ht IHe Hwf Harm IHarm Hdef IHdef Sd HSd Hag G2 Heq; subst. simpl.
    apply TQ_Match with (L := L `union` dom (G2 ++ G1) `union` {{x}} `union` fv_exp u)
      (w := w) (Ts := Ts).
    + apply (IHe Sd HSd Hag G2); reflexivity.
    + apply arms_wf_subst. exact Hwf.
    + intros tg b Hf x0 Hx0.
      destruct (arms_find_subst_inv _ _ _ _ _ Hf) as [b0 [-> Hf0]].
      rewrite <- (subst_open_var b0 u x x0) by (first [ fsetdec | exact Hlc ]).
      rewrite_env (((x0 ~ sch_mono (tag_payload w Ts tg)) ++ G2) ++ G1).
      apply (IHarm tg b0 Hf0 x0 ltac:(fsetdec) Sd HSd Hag
               ((x0 ~ sch_mono (tag_payload w Ts tg)) ++ G2)).
      simpl_alist. reflexivity.
    + intros e0 Hd.
      destruct (arms_default_subst_inv _ _ _ _ Hd) as [e1 [-> Hd0]].
      apply (IHdef e1 Hd0 Sd HSd Hag G2); reflexivity.
  - (* FQ_nil *) intros D G Huq Sd HSd Hag G2 Heq; subst. simpl. apply FQ_nil. solve_uniq.
  - (* FQ_cons *) intros D G l e T fs R Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl. eapply FQ_cons.
    + apply (IH1 Sd HSd Hag G2); reflexivity.
    + apply (IH2 Sd HSd Hag G2); reflexivity.
  - (* FQ_meth *) intros D G l e T fs R Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl. eapply FQ_meth.
    + apply (IH1 Sd HSd Hag G2); reflexivity.
    + apply (IH2 Sd HSd Hag G2); reflexivity.
Qed.

Lemma typing_subst_q : forall D Sd G x U e T u,
  supp_ok D Sd ->
  typing_eq D ((x ~ sch_mono U) ++ G) e T ->
  is_gen_value u = true ->
  typing_eq D G u U ->
  typing_eq D G (subst_exp u x e) T.
Proof.
  intros D Sd G x U e T u HS Hty Hgu Hu.
  set (S0 := ftv_ctx G `union` ftv_sch (sch_mono U)).
  set (SR := frv_ctx G `union` frv_sch (sch_mono U)).
  refine (proj1 (typing_subst_gen_mut_q x (sch_mono U) u G
                   (fun D' => (forall a, a `in` S0 -> D' a = D a) /\ (forall r, r `in` SR -> drk D' r = drk D r))
                   Hgu (typing_regular_q _ _ _ _ Hu) _ _ _) D _ e T Hty Sd HS _ nil eq_refl).
  - intros D' V k Hv [Hag Hagr]. split.
    + intros a Ha. rewrite ext_out; [ apply Hag; exact Ha | intro Hav; exact (Hv a Hav Ha) ].
    + intros r Hr. rewrite ext_drk. apply Hagr. exact Hr.
  - intros D' V rk Hv [Hag Hagr]. split.
    + intros a Ha. rewrite extr_dsort. apply Hag. exact Ha.
    + intros r Hr. rewrite extr_out; [ apply Hagr; exact Hr | intro Hrv; exact (Hv r Hrv Hr) ].
  - intros D' Sd' T' HS' [Hag Hagr] Hi. apply inst_mono_eq in Hi. subst T'.
    eapply typing_denv_agree_q with (D0 := D) (Sd0 := Sd) (ST := S0) (SR := SR);
      [ exact Hu | exact HS | exact HS' | | | | | exact Hag | exact Hagr ].
    + unfold S0. fsetdec.
    + unfold S0. rewrite ftv_sch_mono. fsetdec.
    + unfold SR. fsetdec.
    + unfold SR. rewrite frv_sch_mono. fsetdec.
  - split; intros; reflexivity.
Qed.

Lemma field_typing_eq_subst : forall D Sd G x U fs R u,
  supp_ok D Sd ->
  field_typing_eq D ((x ~ sch_mono U) ++ G) fs R ->
  is_gen_value u = true ->
  typing_eq D G u U ->
  field_typing_eq D G (subst_fields u x fs) R.
Proof.
  intros D Sd G x U fs R u HS Hty Hgu Hu.
  set (S0 := ftv_ctx G `union` ftv_sch (sch_mono U)).
  set (SR := frv_ctx G `union` frv_sch (sch_mono U)).
  refine (proj2 (typing_subst_gen_mut_q x (sch_mono U) u G
                   (fun D' => (forall a, a `in` S0 -> D' a = D a) /\ (forall r, r `in` SR -> drk D' r = drk D r))
                   Hgu (typing_regular_q _ _ _ _ Hu) _ _ _) D _ fs R Hty Sd HS _ nil eq_refl).
  - intros D' V k Hv [Hag Hagr]. split.
    + intros a Ha. rewrite ext_out; [ apply Hag; exact Ha | intro Hav; exact (Hv a Hav Ha) ].
    + intros r Hr. rewrite ext_drk. apply Hagr. exact Hr.
  - intros D' V rk Hv [Hag Hagr]. split.
    + intros a Ha. rewrite extr_dsort. apply Hag. exact Ha.
    + intros r Hr. rewrite extr_out; [ apply Hagr; exact Hr | intro Hrv; exact (Hv r Hrv Hr) ].
  - intros D' Sd' T' HS' [Hag Hagr] Hi. apply inst_mono_eq in Hi. subst T'.
    eapply typing_denv_agree_q with (D0 := D) (Sd0 := Sd) (ST := S0) (SR := SR);
      [ exact Hu | exact HS | exact HS' | | | | | exact Hag | exact Hagr ].
    + unfold S0. fsetdec.
    + unfold S0. rewrite ftv_sch_mono. fsetdec.
    + unfold SR. fsetdec.
    + unfold SR. rewrite frv_sch_mono. fsetdec.
  - split; intros; reflexivity.
Qed.

Lemma typing_subst_poly_q : forall D Sd G P x T1 k rk e T2 v,
  ftv_ctx G [<=] ftv_ctx P -> frv_ctx G [<=] frv_ctx P ->
  supp_ok D Sd ->
  typing_eq D ((x ~ gen P T1 k rk) ++ G) e T2 ->
  is_gen_value v = true ->
  typing_eq (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx P)) k)
               (AtomSetImpl.diff (frv_typ T1) (frv_ctx P)) rk) G v T1 ->
  typing_eq D G (subst_exp v x e) T2.
Proof.
  intros D Sd G P x T1 k rk e T2 v HGP HGPr HS Hty Hgv Hv.
  set (S0 := ftv_ctx G `union` ftv_sch (gen P T1 k rk)).
  set (SR := frv_ctx G `union` frv_sch (gen P T1 k rk)).
  refine (proj1 (typing_subst_gen_mut_q x (gen P T1 k rk) v G
                   (fun D' => (forall a, a `in` S0 -> D' a = D a) /\ (forall r, r `in` SR -> drk D' r = drk D r))
                   Hgv (typing_regular_q _ _ _ _ Hv) _ _ _) D _ e T2 Hty Sd HS _ nil eq_refl).
  - intros D' V k' Hvv [Hag Hagr]. split.
    + intros a Ha. rewrite ext_out; [ apply Hag; exact Ha | intro Hav; exact (Hvv a Hav Ha) ].
    + intros r Hr. rewrite ext_drk. apply Hagr. exact Hr.
  - intros D' V rk' Hvv [Hag Hagr]. split.
    + intros a Ha. rewrite extr_dsort. apply Hag. exact Ha.
    + intros r Hr. rewrite extr_out; [ apply Hagr; exact Hr | intro Hrv; exact (Hvv r Hrv Hr) ].
  - intros D' Sd' T' HS' [Hag Hagr] Hi.
    eapply typing_inst_gen_q with (D0 := D) (Sd0 := Sd) (P := P);
      [ exact HGP | exact HGPr | exact Hv | exact Hi | exact HS | exact HS' | | ].
    + intros a Ha. apply Hag. unfold S0. fsetdec.
    + intros r Hr. apply Hagr. unfold SR. fsetdec.
  - split; intros; reflexivity.
Qed.

