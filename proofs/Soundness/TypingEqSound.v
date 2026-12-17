(* Type safety for [typing_eq]: substitution, weakening and preservation (the
   counterpart of Soundness/Sound.v), and with Soundness/TypingEqMeta.v's [progress_q], the
   safety theorem of the fold-free equi-recursive calculus.

   The proofs are those of Soundness/Sound.v.  The conversion rule is the only case
   that differs: it is closed under substitution by [geq_ap] where Soundness/Sound.v
   uses [teqD_ap], and the cases for [fold] and [unfold] are gone.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Calculus.RecordArithmetic.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.SpreadRestrict.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Freshening.
Require Import Goat.Calculus.SubstHM.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.Equi.
Require Import Goat.Calculus.ConvEq.
Require Import Goat.Calculus.TypingEq.
Require Import Goat.Soundness.TypingEqMeta.
Require Import Goat.Calculus.TypingEqSpread.
Require Import Goat.Calculus.TypingEqSubst.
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

Lemma typing_of_bool_q : forall D G b, uniq G -> typing_eq D G (of_bool b) typ_Bool.
Proof. intros D G b Hu. destruct b; [ apply TQ_True | apply TQ_False ]; exact Hu. Qed.

(* A numeral whose type is [Quot] and [Literal] up to [geq] is [Float]. *)
Lemma quot_literal_geq : forall D A T0,
  sat D k_Quot A -> sat D k_Literal T0 -> geq D T0 A -> A = typ_Float.
Proof.
  intros D A T0 Hq Hl Hg.
  assert (Hn0 : nmu T0) by (destruct T0; simpl in Hl; try exact I; try contradiction;
                            try (destruct Hl as [Hl | Hl]; discriminate Hl)).
  assert (Ha : forall X B, A = typ_Arrow X B -> False)
    by (intros X B E; subst; simpl in Hq; discriminate Hq).
  assert (Hm : forall B, A = typ_Mu B -> False) by (intros B E; subst; simpl in Hq; contradiction).
  assert (Hgp : forall w X, A = typ_Grp w X -> False) by (intros w X E; subst; simpl in Hq; contradiction).
  pose proof (geq_nmu_base D T0 A Hg Hn0 (fun X B E => Ha X B E) (fun w X E => Hgp w X E) (fun B E => Hm B E)) as Ht.
  apply (quot_literal_float D A Hq). eapply teqD_sat; [ exact Ht | right; reflexivity | exact Hl ].
Qed.

(* A record operand of an arithmetic operator has a record signature type. *)
Lemma bin_sig_rec_head : forall D o A B X R0,
  kind o <> k_cmp -> bin_sig D o A B X -> geq D (typ_Record R0) A -> exists Ra, A = typ_Record Ra.
Proof.
  intros D o A B X R0 Hnc Hs Hg.
  destruct Hs as [ D0 o0 A0 Hk Hsat | D0 A0 Hsat | D0 o0 A0 Hk Hsat | D0 o0 B0 Hk HB ];
    try (exfalso; apply Hnc; exact Hk);
    destruct A0; simpl in Hsat; try contradiction; try (destruct Hsat as [H0 | H0]; discriminate H0);
    try discriminate;
    first [ (eexists; reflexivity)
          | (exfalso; pose proof (geq_clash _ _ _ Hg I I) as E; simpl in E; discriminate E) ].
Qed.

Lemma bin_step_typing_q : forall D G o v1 v2 v A B R,
  bin_sig D o A B R -> value v1 -> value v2 ->
  typing_eq D G v1 A -> typing_eq D G v2 B -> bin_step o v1 v2 v -> typing_eq D G v R.
Proof.
  intros D G o v1 v2 v A B R Hs Hv1 Hv2 H1 H2 Hb.
  assert (Hu : uniq G) by (eapply typing_uniq_q; exact H1).
  destruct (kind_cmp_dec o) as [Hc | Hnc].
  { inversion Hs; subst; try (exfalso; first [ congruence | (simpl in Hc; discriminate) ]).
    inversion Hb; subst;
      try (exfalso; first [ congruence
        | (match goal with Hd : kind _ = _ \/ kind _ = _ |- _ => destruct Hd; congruence end) ]).
    all: apply typing_of_bool_q; exact Hu. }
  assert (HnR : forall R0, A <> typ_Record R0).
  { intros R0 HA. subst A.
    destruct (canon_record_q _ _ _ _ _ Hv1 H1 (geq_refl _ _)) as [fs [Rf [-> _]]].
    inversion Hb; subst; try congruence; try (simpl in *; discriminate);
      try (match goal with Hf : fl_pair _ _ |- _ => inversion Hf end). }
  destruct Hb; inversion Hs; subst;
    try (exfalso; eapply HnR; reflexivity);
    try (exfalso; first [ congruence | (simpl in *; discriminate)
      | (match goal with Hd : kind _ = _ \/ kind _ = _ |- _ => destruct Hd; congruence end) ]);
    try (apply TQ_Dec; exact Hu);
    try (apply typing_of_bool_q; exact Hu);
    try (destruct (num_inv_q _ _ _ _ H1) as [T0 [Hs0 Hg0]];
         eapply TQ_Conv; [ apply TQ_Num; [ exact Hu | exact Hs0 ] | exact Hg0 ]).
  all: try (match goal with Hq : sat ?D0 k_Quot ?A |- typing_eq _ _ (e_dec _) ?A =>
              destruct (num_inv_q _ _ _ _ H1) as [T0 [Hs0 Hg0]];
              rewrite (quot_literal_geq _ A T0 Hq Hs0 Hg0); apply TQ_Dec; exact Hu end).
  all: try (match goal with Hf : fl_pair _ _ |- _ => destruct Hf end).
  all: first
    [ (eapply TQ_Conv; [ apply TQ_Dec; exact Hu | exact (dec_inv_q _ _ _ _ H1) ])
    | (eapply TQ_Conv; [ apply TQ_Dec; exact Hu | exact (dec_inv_q _ _ _ _ H2) ]) ].
Qed.

Lemma binrec_typing_q : forall D G o fs1 fs2 fs A B R, kind o <> k_cmp ->
  bin_sig D o A B R -> typing_eq D G (e_rec fs1) A -> typing_eq D G (e_rec fs2) B ->
  rec_zip o (fs_plain fs1) (fs_plain fs2) fs -> typing_eq D G (e_rec fs) R.
Proof.
  intros D G o fs1 fs2 fs A B R Hnc Hs H1 H2 Hz.
  destruct (rec_inv_ok_q _ _ _ _ H1) as [Rf1 [Hf1 [_ [Hd1 Hq1]]]].
  destruct (rec_inv_q _ _ _ _ H2) as [Rf2 [Hf2 Hq2]].
  destruct (bin_sig_rec_head _ _ _ _ _ _ Hnc Hs Hq1) as [Ra ->].
  pose proof (geq_Record_inv_q _ _ _ Hq1) as Hr1.
  destruct (bin_sig_record _ _ _ _ _ Hnc Hs) as [-> [-> Hrow]].
  pose proof (geq_Record_inv_q _ _ _ Hq2) as Hr2.
  destruct (zip_typing_q _ _ o _ _ (field_typing_eq_fs_plain _ _ _ _ (field_typing_eq_nf _ _ _ _ Hf1))
              (no_meth_plain fs1) _ _ _
              (field_typing_eq_fs_plain _ _ _ _ (field_typing_eq_nf _ _ _ _ Hf2)) Hr1 Hr2
              (row_sig_nf _ _ _ Hrow)) as [fs' [Ro [Hz' [Hf Hq]]]].
  rewrite (rec_zip_det _ _ _ _ Hz _ Hz').
  eapply TQ_ConvD; [ apply TQ_Record;
    [ exact Hf | eapply rec_zip_no_meth; exact Hz'
    | rewrite (rec_zip_labels _ _ _ _ Hz'), labels_plain; exact Hd1 ] | ].
  apply teqD_Record. pose proof (req_reqD D _ _ Hq) as H3. unfold reqD in H3.
  rewrite nfR_idem in H3. exact H3.
Qed.


Lemma no_fold_q : forall D G e T, typing_eq D G (e_fold e) T -> False.
Proof.
  intros D G e T H. remember (e_fold e) as e0 eqn:He.
  induction H; try discriminate He. eapply IHtyping_eq; exact He.
Qed.

Lemma no_unfold_q : forall D G e T, typing_eq D G (e_unfold e) T -> False.
Proof.
  intros D G e T H. remember (e_unfold e) as e0 eqn:He.
  induction H; try discriminate He. eapply IHtyping_eq; exact He.
Qed.



Lemma fvar_inv_q : forall D G x T,
  typing_eq D G (e_fvar_f x) T ->
  exists s T0, binds x s G /\ inst D T0 s /\ geq D T0 T /\ uniq G.
Proof.
  intros D G x T H. remember (e_fvar_f x) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Var *) inversion He; subst. exists s, T. repeat split; auto using geq_refl.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [s [T0 [Hb [Hi [Hq Hu]]]]].
    exists s, T0. repeat split; try assumption. eauto using geq_trans.
Qed.

Lemma host_val_typing_q : forall T v, host_val T v -> forall D G, uniq G -> typing_eq D G v T.
Proof.
  intros T v H. induction H; intros D G Hu.
  - apply TQ_Num; [ exact Hu | simpl; auto ].
  - apply TQ_Dec; exact Hu.
  - apply TQ_True; exact Hu.
  - apply TQ_False; exact Hu.
  - apply TQ_Unit; exact Hu.
  - apply TQ_Str; exact Hu.
  - (* hr_foreign: the one tag of a foreign group, with no payload *)
    apply (TQ_Con D G w 0 e_unit nil).
    + unfold foreign_group in H. rewrite H. simpl. apply Nat.lt_0_succ.
    + unfold tag_payload. unfold foreign_group in H. rewrite H. simpl.
      apply TQ_Unit; exact Hu.
  - apply TQ_Abs with (L := dom G). intros x Hx.
    unfold open_exp_wrt_exp. rewrite (host_val_open _ _ H).
    apply IHhost_val. solve_uniq.
Qed.

Lemma preservation_mut_q : forall G0,
  (forall e e', @hstep G0 e e' -> forall D S G T,
     supp_ok D S -> host_incl G0 G -> typing_eq D G e T -> typing_eq D G e' T) /\
  (forall fs fs', @hstep_fields G0 fs fs' ->
     forall D S G R, supp_ok D S -> host_incl G0 G -> field_typing_eq D G fs R -> field_typing_eq D G fs' R).
Proof.
  intro G0. apply step_step_fields_mutind.
  - (* Case: a function call on a value, [(fun x => e) v] steps to [e] with
       [v] plugged in (st_beta).  The real work.  Plan: read off from [Hty]
       that the function has type [A -> B] and [v] has type [A]; then the
       substitution lemma [typing_subst_q] says plugging [v] into the body keeps
       the type [B]. *)
    intros e v Hv D S G T HS HX Hty.
    apply app_inv_q in Hty. destruct Hty as [A [B [Habs [Harg Hbt]]]].
    apply abs_inv_q in Habs. destruct Habs as [L [A' [B' [Hbody Harr]]]].
    apply geq_Arrow_inv in Harr. destruct Harr as [HA HB].
    pick fresh x for (L \u fv_exp e).
    assert (HxL : x `notin` L) by fsetdec.
    assert (Hxe : x `notin` fv_exp e) by fsetdec.
    assert (Hv' : typing_eq D G v A') by (eapply TQ_Conv; [ exact Harg | apply geq_sym; exact HA ]).
    assert (Hopen : typing_eq D G (subst_exp v x (open_exp_wrt_exp e (e_fvar_f x))) B')
      by (eapply typing_subst_q; [ exact HS | apply Hbody; exact HxL | apply value_gen; exact Hv | exact Hv' ]).
    rewrite <- subst_intro in Hopen by exact Hxe.
    eapply TQ_Conv; [ exact Hopen | ].
    eapply geq_trans; [ exact HB | exact Hbt ].
  - (* st_app1: the function part of a call stepped.  Congruence. *)
    intros e1 e1' e2 Hstep IH D S G T HS HX Hty.
    apply app_inv_q in Hty. destruct Hty as [A [B [Hty1 [Hty2 Hbt]]]].
    eapply TQ_Conv; [ eapply TQ_App; [ eapply IH; [ exact HS | exact HX | exact Hty1 ] | exact Hty2 ] | exact Hbt ].
  - (* st_app2: the argument of a call stepped. *)
    intros v e2 e2' Hv Hstep IH D S G T HS HX Hty.
    apply app_inv_q in Hty. destruct Hty as [A [B [Hty1 [Hty2 Hbt]]]].
    eapply TQ_Conv; [ eapply TQ_App; [ exact Hty1 | eapply IH; [ exact HS | exact HX | exact Hty2 ] ] | exact Hbt ].
  - (* Case: [let x = v in e2] with [v] a value steps to [e2] with [v] plugged
       in for [x] (st_letv).  [x] may be used at several types in [e2], so a
       generalized binding uses the POLYMORPHIC substitution lemma. *)
    intros v e2 Hv D S G T HS HX Hty.
    apply let_inv_q in Hty. destruct Hty as [L [T1 [T2 [Hty1 Hteq]]]].
    pick fresh x for (L \u fv_exp e2).
    assert (HxL : x `notin` L) by fsetdec.
    assert (Hxe : x `notin` fv_exp e2) by fsetdec.
    assert (Hopen : typing_eq D G (subst_exp v x (open_exp_wrt_exp e2 (e_fvar_f x))) T2).
    { destruct Hty1 as [[_ [k [rk [Tm [_ [Hty1 Hbody]]]]]] | [Hty1 Hbody]].
      - eapply typing_subst_poly_q with (P := pin_ctx Tm G);
          [ rewrite ftv_pin_ctx; fsetdec | rewrite frv_pin_ctx; fsetdec | exact HS
          | apply Hbody; exact HxL | apply value_gen; exact Hv | exact Hty1 ].
      - eapply typing_subst_q; [ exact HS | apply Hbody; exact HxL | apply value_gen; exact Hv | exact Hty1 ]. }
    rewrite <- subst_intro in Hopen by exact Hxe.
    eapply TQ_Conv; [ exact Hopen | exact Hteq ].
  - (* st_let1: the bound expression of a [let] stepped.  Congruence.  The
       bound term of a generalized binding is typed under the extended
       environment, which is still [Any] outside a finite set. *)
    intros e1 e1' e2 Hstep IH D S G T HS HX Hty.
    apply let_inv_q in Hty. destruct Hty as [L [T1 [T2 [Hty1 Hteq]]]].
    destruct Hty1 as [[Hgv [k [rk [Tm [Hlp [Hty1 Hbody]]]]]] | [Hty1 Hbody]].
    + eapply TQ_Conv; [ eapply TQ_Let with (L := L) (T1 := T1) (k := k) (rk := rk) (Tm := Tm);
                       [ eapply step_gen; eassumption
                       | intros Hc a Ha; apply (Hlp (step_let_open _ _ _ Hstep Hc) a Ha)
                       | eapply IH; [ apply supp_ok_ext2; exact HS | exact HX | exact Hty1 ]
                       | exact Hbody ]
                     | exact Hteq ].
    + eapply TQ_Conv; [ eapply TQ_LetMono with (L := L) (T1 := T1);
                       [ eapply IH; [ exact HS | exact HX | exact Hty1 ] | exact Hbody ] | exact Hteq ].
  - (* Case: a recursive group unrolls (st_letrec).  Name the group's
       record type [R].  The group itself, [letrec fs in p], has type [R]
       under the environment its members are typed in (the body is the group
       name, typed by an instance of its scheme).  Substituting that group for
       the name inside the members, which were typed with the name at [R],
       types the unrolled members at [R]; those members form a record value,
       and substituting it for the name in the body is the polymorphic
       substitution lemma. *)
    intros fs e2 Hfg D S G T HS HX Hty.
    destruct (letrec_inv_q _ _ _ _ _ Hty) as [L [R [T2 [k [rk [Hfg' [Hfs [Hbody Hteq]]]]]]]].
    set (V := AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)).
    set (Vr := AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G)).
    pick fresh p for (L \u fv_exp e2 \u fv_fields fs).
    assert (HpL : p `notin` L) by fsetdec.
    assert (Hpe : p `notin` fv_exp e2) by fsetdec.
    assert (Hpf : p `notin` fv_fields fs) by fsetdec.
    assert (Hu : uniq G).
    { pose proof (proj2 typing_uniq_mut_q _ _ _ _ (Hfs p HpL)) as Hup.
      eapply uniq_cons_1; exact Hup. }
    assert (HSV : supp_ok (extr (ext D V k) Vr rk) (S `union` V `union` Vr))
      by (apply supp_ok_ext2; exact HS).
    assert (Hgrp : typing_eq (extr (ext D V k) Vr rk) G (e_letrec fs (e_fvar_b 0)) (typ_Record R)).
    { apply TQ_Letrec with (L := L) (R := R) (k := k) (rk := rk); [ exact Hfg' | | ].
      - intros q Hq. eapply field_typing_eq_pw; [ exact (Hfs q Hq) | ].
        apply denv_eq_sym. apply ext_idem_d.
      - intros q Hq. unfold open_exp_wrt_exp. cbn [open_exp_wrt_exp_rec].
        apply TQ_Var with (s := gen G (typ_Record R) k rk).
        + pose proof (proj2 typing_uniq_mut_q _ _ _ _ (Hfs q Hq)) as Huq.
          apply uniq_cons_3; [ eapply uniq_cons_1; exact Huq | eapply uniq_cons_2; exact Huq ].
        + apply binds_cons_2; reflexivity.
        + exists idt, idr. split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
          * intros a _. reflexivity.
          * intros r _. reflexivity.
          * symmetry. apply ap_typ_pointwise_id; reflexivity.
          * intros a Ha. cbn [gen s_tq s_sk] in Ha |- *. unfold idt. cbn [sat].
            rewrite extr_dsort. rewrite (ext_in D V k a Ha). apply finer_refl.
          * intros r Hr. cbn [gen s_rq s_rk] in Hr |- *. unfold idr.
            pose proof (rkok_self (extr (ext D V k) Vr rk) r) as Hself.
            rewrite (extr_in _ _ _ r Hr) in Hself. exact Hself.
          * apply lc_sub_id. }
    assert (Hgengrp : is_gen_value (e_letrec fs (e_fvar_b 0)) = true).
    { simpl. rewrite (fn_group_gen _ Hfg). reflexivity. }
    assert (Hmem : field_typing_eq (extr (ext D V k) Vr rk) G
              (subst_fields (e_letrec fs (e_fvar_b 0)) p (open_fields_wrt_exp fs (e_fvar_f p))) R)
      by (eapply field_typing_eq_subst; [ exact HSV | apply Hfs; exact HpL | exact Hgengrp | exact Hgrp ]).
    rewrite <- subst_intro_fields in Hmem by exact Hpf.
    assert (Hrec : typing_eq (extr (ext D V k) Vr rk) G
              (e_rec (open_fields_wrt_exp fs (e_letrec fs (e_fvar_b 0)))) (typ_Record R))
      by (apply TQ_Record; [ exact Hmem | | ];
          [ rewrite (no_meth_marks _ fs); [ apply fn_group_no_meth; exact Hfg | ];
            unfold open_fields_wrt_exp; apply marks_open_fields
          | unfold open_fields_wrt_exp; rewrite labels_open_fields; apply fn_group_nodup; exact Hfg ]).
    assert (Hrecgen : is_gen_value
              (e_rec (open_fields_wrt_exp fs (e_letrec fs (e_fvar_b 0)))) = true).
    { simpl. apply is_gen_open_fields; [ exact Hgengrp | apply fn_group_gen; exact Hfg ]. }
    assert (Hopen : typing_eq D G
              (subst_exp (e_rec (open_fields_wrt_exp fs (e_letrec fs (e_fvar_b 0)))) p
                 (open_exp_wrt_exp e2 (e_fvar_f p))) T2)
      by (eapply typing_subst_poly_q with (P := G);
            [ fsetdec | fsetdec | exact HS | apply Hbody; exact HpL | exact Hrecgen | exact Hrec ]).
    rewrite <- subst_intro in Hopen by exact Hpe.
    eapply TQ_Conv; [ exact Hopen | exact Hteq ].
  - (* st_proj: the record in a field access stepped.  Congruence. *)
    intros e e' l Hstep IH D S G T HS HX Hty.
    apply proj_inv_q in Hty. destruct Hty as [T0 [R [Hty0 Hteq]]].
    eapply TQ_Conv; [ eapply TQ_Proj; eapply IH; [ exact HS | exact HX | exact Hty0 ] | exact Hteq ].
  - (* st_projrec: field access on a finished record steps to the field. *)
    intros fs l v Hrv Hlook D S G T HS HX Hty.
    apply proj_inv_q in Hty. destruct Hty as [T0 [R [Hrec Hteq]]].
    apply rec_inv_q in Hrec. destruct Hrec as [R' [Hft Hreq]].
    apply geq_Record_inv_q in Hreq.
    rewrite nfR_ext in Hreq.
    apply req_surface in Hreq. destruct Hreq as [T1 [rest [Hpi Hteq1]]].
    rewrite pi_nf in Hpi. destruct (map_cons_inv _ _ _ _ _ _ Hpi) as [T2 [rest2 [Hpi2 [E1 _]]]].
    destruct (field_lookup_some_q _ _ _ _ _ _ _ Hft Hpi2) as [v0 [Hlook0 Hty0]].
    assert (v0 = v) by congruence. subst v0.
    eapply TQ_Conv; [ exact Hty0 | ].
    eapply geq_trans; [ | exact Hteq ]. apply geq_teqD. unfold teqD. rewrite E1. exact Hteq1.
  - (* st_rec: a field inside a record stepped.  Congruence. *)
    intros fs fs' Hstep IHf D S G T HS HX Hty.
    apply rec_inv_ok_q in Hty. destruct Hty as [R [Hft [Hok [Hd Hteq]]]].
    assert (Hmarks : marks fs' = marks fs) by (eapply marks_step_fields; exact Hstep).
    eapply TQ_Conv; [ apply TQ_rec_ok;
      [ eapply IHf; [ exact HS | exact HX | exact Hft ]
      | eapply rec_ok_marks; [ exact Hok | symmetry; exact Hmarks ]
      | rewrite (labels_marks _ _ Hmarks); exact Hd ] | exact Hteq ].
  - (* st_ite1: the condition of an [if] stepped. *)
    intros e1 e1' e2 e3 Hstep IH D S G T HS HX Hty.
    apply ite_inv_q in Hty. destruct Hty as [T' [H1 [H2 [H3 Hteq]]]].
    eapply TQ_Conv; [ eapply TQ_If; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact H2 | exact H3 ] | exact Hteq ].
  - (* st_ite_true *)
    intros e2 e3 D S G T HS HX Hty.
    apply ite_inv_q in Hty. destruct Hty as [T' [H1 [H2 [H3 Hteq]]]].
    eapply TQ_Conv; [ exact H2 | exact Hteq ].
  - (* st_ite_false *)
    intros e2 e3 D S G T HS HX Hty.
    apply ite_inv_q in Hty. destruct Hty as [T' [H1 [H2 [H3 Hteq]]]].
    eapply TQ_Conv; [ exact H3 | exact Hteq ].
  - (* st_bin1: the left operand stepped. *)
    intros e1 e1' o e2 Hstep IH D S G T HS HX Hty.
    destruct (bin_inv_q _ _ _ _ _ _ Hty) as [A [B [R [H1 [H2 [Hs Hteq]]]]]].
    eapply TQ_Conv; [ eapply TQ_Bin; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact H2 | exact Hs ] | exact Hteq ].
  - (* st_bin2: the right operand stepped. *)
    intros v o e2 e2' Hv Hstep IH D S G T HS HX Hty.
    destruct (bin_inv_q _ _ _ _ _ _ Hty) as [A [B [R [H1 [H2 [Hs Hteq]]]]]].
    eapply TQ_Conv; [ eapply TQ_Bin; [ exact H1 | eapply IH; [ exact HS | exact HX | exact H2 ] | exact Hs ] | exact Hteq ].
  - (* st_bin: an operator on two values.  [bin_step_typing_q] shows the result
       has the type the operator's signature gives. *)
    intros v1 o v2 v Hv1 Hv2 Hb D S G T HS HX Hty.
    destruct (bin_inv_q _ _ _ _ _ _ Hty) as [A [B [R [H1 [H2 [Hs Hteq]]]]]].
    eapply TQ_Conv;
      [ exact (bin_step_typing_q _ _ _ _ _ _ _ _ _ Hs Hv1 Hv2 H1 H2 Hb) | exact Hteq ].
  - (* st_binrec: an operator on two records.  The record of operator
       applications, field by field, has the row the operands have
       ([binrec_typing_q]). *)
    intros fs1 o fs2 fs Hnc Hv1 Hv2 Hz D S G T HS HX Hty.
    destruct (bin_inv_q _ _ _ _ _ _ Hty) as [A [B [R [H1 [H2 [Hs Hteq]]]]]].
    eapply TQ_Conv;
      [ exact (binrec_typing_q _ _ _ _ _ _ _ _ _ Hnc Hs H1 H2 Hz) | exact Hteq ].
  - (* st_tofloat1: the operand of a coercion stepped. *)
    intros e e' Hstep IH D S G T HS HX Hty.
    destruct (tofloat_inv_q _ _ _ _ Hty) as [A [H1 [Hsat Hteq]]].
    eapply TQ_Conv; [ eapply TQ_ToFloat; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact Hsat ] | exact Hteq ].
  - (* st_tofloat: [float(n)] steps to a Float.  A Float value has type
       [Float] whatever its payload. *)
    intros z d D S G T HS HX Hty.
    destruct (tofloat_inv_q _ _ _ _ Hty) as [A [H1 [Hsat Hteq]]].
    assert (Hu : uniq G) by (eapply typing_uniq_q; exact H1).
    eapply TQ_Conv; [ apply TQ_Dec; exact Hu | exact Hteq ].
  - (* st_tofloat_dec: [float(d)] of a decimal is the decimal. *)
    intros d D S G T HS HX Hty.
    destruct (tofloat_inv_q _ _ _ _ Hty) as [A [H1 [Hsat Hteq]]].
    assert (Hu : uniq G) by (eapply typing_uniq_q; exact H1).
    eapply TQ_Conv; [ apply TQ_Dec; exact Hu | exact Hteq ].
  - (* st_spread1: the base of a spread stepped. *)
    intros e1 e1' l e2 Hstep IH D S G T HS HX Hty.
    destruct (spread_inv_q _ _ _ _ _ _ Hty) as [T0 [R [H2 [Hteq [[P H1] | [H1 Hl]]]]]].
    + eapply TQ_Conv;
        [ eapply TQ_Spread; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact H2 ] | exact Hteq ].
    + eapply TQ_Conv;
        [ eapply TQ_SpreadL; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact Hl | exact H2 ] | exact Hteq ].
  - (* st_spread2: the new value of a spread stepped. *)
    intros v1 l e2 e2' Hv Hstep IH D S G T HS HX Hty.
    destruct (spread_inv_q _ _ _ _ _ _ Hty) as [T0 [R [H2 [Hteq [[P H1] | [H1 Hl]]]]]].
    + eapply TQ_Conv;
        [ eapply TQ_Spread; [ exact H1 | eapply IH; [ exact HS | exact HX | exact H2 ] ] | exact Hteq ].
    + eapply TQ_Conv;
        [ eapply TQ_SpreadL; [ exact H1 | exact Hl | eapply IH; [ exact HS | exact HX | exact H2 ] ] | exact Hteq ].
  - (* st_spread: a spread of a finished record sets or adds the field.  The
       base's type says which, and [spread_step_typing_q] shows either way the
       result has the type the rule gives. *)
    intros fs l v Hrv Hv D S G T HS HX Hty.
    destruct (spread_inv_q _ _ _ _ _ _ Hty) as [T0 [R [H2 [Hteq [[P H1] | [H1 Hl]]]]]].
    + eapply TQ_Conv; [ eapply spread_step_typing_q; eassumption | exact Hteq ].
    + eapply TQ_Conv; [ eapply spread_step_typing_L_q; eassumption | exact Hteq ].
  - (* st_restrict1: the operand of a restrict stepped. *)
    intros e e' l Hstep IH D S G T HS HX Hty.
    destruct (restrict_inv_q _ _ _ _ _ Hty) as [R0 [T0 [R [H1 [H2 Hteq]]]]].
    eapply TQ_Conv;
      [ eapply TQ_Restrict; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact H2 ] | exact Hteq ].
  - (* st_restrict: a restrict of a finished record takes out its first field. *)
    intros fs l Hrv D S G T HS HX Hty.
    destruct (restrict_inv_q _ _ _ _ _ Hty) as [R0 [T0 [R [H1 [H2 Hteq]]]]].
    eapply TQ_Conv; [ eapply restrict_step_typing_q; eassumption | exact Hteq ].
  - intros e e' Hstep IH D S G T HS HX Hty. exfalso. eapply no_fold_q. exact Hty.
  - intros e e' Hstep IH D S G T HS HX Hty. exfalso. eapply no_unfold_q. exact Hty.
  - intros v Hv D S G T HS HX Hty. exfalso. eapply no_unfold_q. exact Hty.
  - (* st_con1: the payload of a construction stepped. *)
    intros w tg e e' Hstep IH D S G T HS HX Hty.
    destruct (con_inv_q _ _ _ _ _ _ Hty) as [Ts [Hlt [Hp Hteq]]].
    eapply TQ_Conv;
      [ eapply TQ_Con; [ exact Hlt | eapply IH; [ exact HS | exact HX | exact Hp ] ] | exact Hteq ].
  - (* st_match1: the scrutinee of a match stepped. *)
    intros w e e' ars Hstep IH D S G T HS HX Hty.
    destruct (match_inv_q _ _ _ _ _ _ Hty) as [L [Ts [T0 [Hs [Hwf [Harm [Hdef Hteq]]]]]]].
    eapply TQ_Conv;
      [ eapply TQ_Match with (L := L);
          [ eapply IH; [ exact HS | exact HX | exact Hs ] | exact Hwf | exact Harm | exact Hdef ]
      | exact Hteq ].
  - (* st_match_arm: a match on a finished construction runs the arm for its
       tag, with the payload in place of the arm's variable.  The scrutinee's
       type names the group, so the construction is of the same group, and
       its payload has the payload type the arm's variable was given: the
       arguments of the two group types are equal, and equal arguments give
       equal payloads.  Then the substitution lemma plugs the payload in,
       as it does for a function call. *)
    intros w w' tg v ars body Hv Hf D S G T HS HX Hty.
    destruct (match_inv_q _ _ _ _ _ _ Hty) as [L [Ts [T0 [Hs [Hwf [Harm [Hdef Hteq]]]]]]].
    destruct (con_inv_q _ _ _ _ _ _ Hs) as [Ts' [Hlt [Hp Hgrp]]].
    apply geq_Grp_w in Hgrp. destruct Hgrp as [Ew Hsp]. subst w'.
    apply teqD_spine_inv in Hsp.
    assert (Hv' : typing_eq D G v (tag_payload w Ts tg))
      by (eapply TQ_ConvD; [ exact Hp | apply teqD_tag_payload; exact Hsp ]).
    pick fresh x for (L \u fv_exp body).
    assert (HxL : x `notin` L) by fsetdec.
    assert (Hxe : x `notin` fv_exp body) by fsetdec.
    assert (Hopen : typing_eq D G (subst_exp v x (open_exp_wrt_exp body (e_fvar_f x))) T0)
      by (eapply typing_subst_q;
            [ exact HS | exact (Harm tg body Hf x HxL) | apply value_gen; exact Hv | exact Hv' ]).
    rewrite <- subst_intro in Hopen by exact Hxe.
    eapply TQ_Conv; [ exact Hopen | exact Hteq ].
  - (* st_match_else: no arm names the tag, so the else runs. *)
    intros w w' tg v ars e0 Hv Hf Hd D S G T HS HX Hty.
    destruct (match_inv_q _ _ _ _ _ _ Hty) as [L [Ts [T0 [Hs [Hwf [Harm [Hdef Hteq]]]]]]].
    eapply TQ_Conv; [ exact (Hdef e0 Hd) | exact Hteq ].
  - (* st_host: a foreign name steps to a value the host gives back at its
       type.  The typing_eq of the name binds it to that type in [G] (the
       context [G0] of foreign names is part of [G], and a context binds a
       name once), and [host_val_typing_q] types the value there. *)
    intros x T0 v Hb Hh Hv D S G T HS HX Hty.
    destruct (fvar_inv_q _ _ _ _ Hty) as [s [Tx [Hbs [Hinst [Hteq Hu]]]]].
    assert (Hs : s = sch_mono T0) by (eapply binds_unique; [ exact Hbs | apply HX; exact Hb | exact Hu ]).
    subst s. rewrite (inst_mono_eq _ _ _ Hinst) in Hteq.
    eapply TQ_Conv; [ exact (host_val_typing_q _ _ Hv D G Hu) | exact Hteq ].
  - (* stf_here: the FIRST field of a record stepped.  Congruence. *)
    intros l e e' fs Hstep IH D S G R HS HX Hft.
    inversion Hft; subst.
    eapply FQ_cons; [ eapply IH; [ exact HS | exact HX | eassumption ] | eassumption ].
  - (* stf_cons: the first field is a value and a LATER field stepped. *)
    intros l v fs fs' Hv Hstep IHf D S G R HS HX Hft.
    inversion Hft; subst.
    eapply FQ_cons; [ eassumption | eapply IHf; [ exact HS | exact HX | eassumption ] ].
  - (* stf_meth_here *)
    intros l e e' fs Hstep IH D S G R HS HX Hft.
    inversion Hft; subst.
    eapply FQ_meth; [ eapply IH; [ exact HS | exact HX | eassumption ] | eassumption ].
  - (* stf_meth_cons *)
    intros l v fs fs' Hv Hstep IHf D S G R HS HX Hft.
    inversion Hft; subst.
    eapply FQ_meth; [ eassumption | eapply IHf; [ exact HS | exact HX | eassumption ] ].
Qed.

Theorem preservation_q : forall D S G e e' T,
  supp_ok D S -> typing_eq D G e T -> @hstep nil e e' -> typing_eq D G e' T.
Proof.
  intros D S G e e' T HS Hty Hstep. eapply (proj1 (preservation_mut_q nil)); [ exact Hstep | exact HS | | exact Hty ].
  intros x s Hb. inversion Hb.
Qed.

Theorem preservation_host_q : forall G0 D S G e e' T,
  supp_ok D S -> host_incl G0 G -> typing_eq D G e T -> @hstep G0 e e' -> typing_eq D G e' T.
Proof.
  intros G0 D S G e e' T HS HX Hty Hstep.
  eapply (proj1 (preservation_mut_q G0)); [ exact Hstep | exact HS | exact HX | exact Hty ].
Qed.

Theorem soundness_q : forall e T e',
  typing_eq d_any nil e T -> @hmultistep nil e e' ->
  value e' \/ (exists e'', @hstep nil e' e'') \/ (exists k, @htraps nil e' k).
Proof.
  (* Assume the program is well typed ([Hty]) and that it ran from [e] to [e']
     ([Hms]).  Goal: [e'] is a value, can step, or traps.  We prove it by
     induction on HOW the run went, which is a list of steps: either zero
     steps, or one step followed by a shorter run.  ([revert T Hty] just makes
     the typing_eq assumption part of what the induction proves, so it can change
     as the program changes.) *)
  intros e T e' Hty Hms. revert T Hty.
  induction Hms as [ e | e1 e2 e3 Hstep Hms IH ]; intros T Hty.
  - (* Case: zero steps, so [e'] is [e] itself.  It is well typed, so
       [progress_q] says it is a value, can step, or traps.  Done. *)
    eapply progress_q; exact Hty.
  - (* Case: one step [e1 -> e2], then a shorter run [e2 ->* e3].  By
       [preservation_q], [e2] is well typed at the same [T] as [e1] was; so the
       induction hypothesis (the claim for the shorter run) applies to [e2].
       That gives exactly what we need about [e3]. *)
    apply IH with (T := T).
    apply (preservation_q d_any {} nil e1 e2 T); [ | exact Hty | exact Hstep ].
    intros a _. split; reflexivity.
Qed.

Theorem soundness_host_q : forall G e T e',
  host_ctx G -> typing_eq d_any G e T -> @hmultistep G e e' ->
  value e' \/ (exists e'', @hstep G e' e'') \/ (exists k, @htraps G e' k).
Proof.
  intros G e T e' HG Hty Hms. revert T Hty.
  induction Hms as [ e | e1 e2 e3 Hstep Hms IH ]; intros T Hty.
  - eapply progress_host_q; eassumption.
  - apply IH with (T := T).
    apply (preservation_host_q G d_any {} G e1 e2 T);
      [ intros a _; split; reflexivity | intros x s Hb; exact Hb | exact Hty | exact Hstep ].
Qed.


(* The headline over [typing]: a closed fold-free program that [typing]
   accepts is safe under [typing_eq]'s conversion, by [typing_typing_eq]. *)
Theorem soundness_fold_free : forall e T e',
  typing d_any nil e T -> fold_free e -> @hmultistep nil e e' ->
  value e' \/ (exists e'', @hstep nil e' e'') \/ (exists k, @htraps nil e' k).
Proof.
  intros e T e' Hty Hff Hms.
  exact (soundness_q e T e' (typing_typing_eq _ _ _ _ Hty Hff) Hms).
Qed.

(* The identity at [mu (Int -> Int)], which equals [Int -> Int] by one
   unrolling, is typed with no [fold]. *)
Example unrolled_identity : forall D,
  typing_eq D nil (e_abs (e_fvar_b 0)) (typ_Mu (typ_Arrow typ_Int typ_Int)).
Proof.
  intros D. apply TQ_Fold_conv. simpl.
  apply TQ_Abs with (L := {}). intros x Hx. simpl.
  eapply TQ_Var; [ constructor; [ constructor | simpl; fsetdec ] | apply binds_one; reflexivity | apply inst_mono_self ].
Qed.
