(* Environment and context equivalence for [typing_eq] (the counterpart of the
   typing lemmas of Calculus/Subst.v).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Equi.
Require Import Goat.Calculus.ConvEq.
Require Import Goat.Calculus.TypingEq.
Require Import Goat.Soundness.TypingEqMeta.
Require Import Stdlib.Lists.List.

Lemma typing_pw_mut_q :
  (forall D G e T, typing_eq D G e T -> forall D2, denv_eq D D2 -> typing_eq D2 G e T) /\
  (forall D G fs R, field_typing_eq D G fs R -> forall D2, denv_eq D D2 -> field_typing_eq D2 G fs R).
Proof.
  apply typing_eq_field_mutind; intros.
  - eapply TQ_Var; eauto. eapply inst_pw; eauto.
  - apply TQ_Num; auto. eapply sat_pw; eauto.
  - apply TQ_Dec; auto.
  - apply TQ_True; auto.
  - apply TQ_False; auto.
  - eapply TQ_Abs with (L := L). intros. eauto.
  - eapply TQ_App; eauto.
  - eapply TQ_Let with (L := L) (k := k) (rk := rk) (Tm := Tm);
      [ assumption | eassumption | apply H; apply extr_pw; apply ext_pw; assumption | intros; eauto ].
  - eapply TQ_LetMono with (L := L); eauto.
  - eapply TQ_Letrec with (L := L) (k := k) (rk := rk); [ assumption | | intros; eauto ].
    intros p Hp. apply H; auto. apply extr_pw. apply ext_pw. auto.
  - apply TQ_Record; eauto.
  - eapply TQ_Obj; eauto.
  - eapply TQ_Proj; eauto.
  - eapply TQ_Conv; [ eauto | eapply geq_pw; eauto ].
  - apply TQ_Unit; auto.
  - apply TQ_Str; auto.
  - eapply TQ_If; eauto.
  - eapply TQ_ToFloat; eauto. eapply sat_pw; eauto.
  - eapply TQ_Bin; eauto. eapply bin_sig_pw; eauto.
  - eapply TQ_Spread; eauto.
  - eapply TQ_SpreadL; eauto. rewrite <- (rlacksD_pw D D2 l R); auto.
  - eapply TQ_Restrict; eauto.
  - eapply TQ_Con; eauto.
  - eapply TQ_Match with (L := L); intros; eauto.
  - apply FQ_nil_typing_eq; auto.
  - eapply FQ_cons_typing_eq; eauto.
  - eapply FQ_meth; eauto.
Qed.

Lemma typing_pw_q : forall D G e T D2, typing_eq D G e T -> denv_eq D D2 -> typing_eq D2 G e T.
Proof. intros. eapply (proj1 typing_pw_mut_q); eauto. Qed.

Lemma field_typing_eq_pw : forall D G fs R D2, field_typing_eq D G fs R -> denv_eq D D2 -> field_typing_eq D2 G fs R.
Proof. intros. eapply (proj2 typing_pw_mut_q); eauto. Qed.

(* typing_eq respects pointwise scheme-equivalence of the context *)
Lemma typing_sch_equiv_ctx_mut_q :
  (forall D G e T, typing_eq D G e T -> forall G', ctx_equiv G G' -> typing_eq D G' e T) /\
  (forall D G fs R, field_typing_eq D G fs R -> forall G', ctx_equiv G G' -> field_typing_eq D G' fs R).
Proof.
  apply typing_eq_field_mutind; intros.
  - (* TQ_Var *) destruct (ctx_equiv_binds _ _ _ _ H b) as [s' [Hb' Heq]].
    apply TQ_Var with (s := s'); eauto using ctx_equiv_uniq, inst_sch_equiv.
  - (* TQ_Num *) apply TQ_Num; eauto using ctx_equiv_uniq.
  - (* TQ_Dec *) apply TQ_Dec; eauto using ctx_equiv_uniq.
  - (* TQ_True *) apply TQ_True; eauto using ctx_equiv_uniq.
  - (* TQ_False *) apply TQ_False; eauto using ctx_equiv_uniq.
  - (* TQ_Abs *) apply TQ_Abs with (L := L); intros x Hx.
    apply H; auto. apply ctx_equiv_cons; auto using sch_equiv_refl.
  - (* TQ_App *) eapply TQ_App; eauto.
  - (* TQ_Let *)
    assert (Hf : ftv_ctx G [=] ftv_ctx G') by (intro z; apply (ctx_equiv_Ftv _ _ z H1)).
    assert (Hfr : frv_ctx G [=] frv_ctx G') by (intro z; apply (ctx_equiv_Frv _ _ z H1)).
    apply TQ_Let with (L := L) (T1 := T1) (k := k) (rk := rk) (Tm := Tm); auto.
    + intros Hc a Ha. apply (l Hc a). rewrite !ftv_pin_ctx in *. fsetdec.
    + eapply typing_pw_q; [ apply H; exact H1 | ].
      apply denv_eq_trans with (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G'))) k)
                                 (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk).
      * apply extr_pw. apply ext_set_eq_d. rewrite !ftv_pin_ctx, Hf. reflexivity.
      * apply extr_set_eq. rewrite !frv_pin_ctx, Hfr. reflexivity.
    + intros x Hx. apply H0; auto.
      apply ctx_equiv_cons; auto. apply gen_ctx_equiv; auto.
      unfold pin_ctx. apply ctx_equiv_cons; [ apply sch_equiv_refl | exact H1 ].
  - (* TQ_LetMono *) apply TQ_LetMono with (L := L) (T1 := T1); auto.
    intros x Hx. apply H0; auto.
    apply ctx_equiv_cons; auto using sch_equiv_refl.
  - (* TQ_Letrec *) apply TQ_Letrec with (L := L) (R := R) (k := k) (rk := rk); auto.
    + intros p Hp. eapply field_typing_eq_pw.
      * apply H; auto. apply ctx_equiv_cons; auto using sch_equiv_refl.
      * match goal with Hc : ctx_equiv G G' |- _ =>
          assert (Hf : ftv_ctx G [=] ftv_ctx G') by (intro z; apply (ctx_equiv_Ftv _ _ z Hc));
          assert (Hfr : frv_ctx G [=] frv_ctx G') by (intro z; apply (ctx_equiv_Frv _ _ z Hc));
          apply denv_eq_trans with (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G')) k)
                                 (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G)) rk);
          [ apply extr_pw; apply ext_set_eq_d; rewrite Hf; reflexivity
          | apply extr_set_eq; rewrite Hfr; reflexivity ] end.
    + intros p Hp. apply H0; auto.
      apply ctx_equiv_cons; auto. apply gen_ctx_equiv; auto.
  - (* TQ_Record *) apply TQ_Record; eauto.
  - eapply TQ_Obj; eauto.
  - (* TQ_Proj *) eapply TQ_Proj; eauto.
  - (* TQ_Conv_teq *) eapply TQ_Conv; eauto.
  - (* TQ_Unit *) apply TQ_Unit; eauto using ctx_equiv_uniq.
  - (* TQ_Str *) apply TQ_Str; eauto using ctx_equiv_uniq.
  - (* TQ_If *) eapply TQ_If; eauto.
  - (* TQ_ToFloat *) eapply TQ_ToFloat; eauto.
  - (* TQ_Bin *) eapply TQ_Bin; eauto.
  - (* TQ_Spread *) eapply TQ_Spread; eauto.
  - (* TQ_SpreadL *) eapply TQ_SpreadL; eauto.
  - (* TQ_Restrict *) eapply TQ_Restrict; eauto.
  - (* TQ_Con *) eapply TQ_Con; eauto.
  - (* TQ_Match *) eapply TQ_Match with (L := L); [ eauto | assumption | | intros e0 Hd; eauto ].
    intros tg b Hf x Hx. eapply (H0 tg b Hf x Hx).
    apply ctx_equiv_cons; auto using sch_equiv_refl.
  - (* FQ_nil_typing_eq *) apply FQ_nil_typing_eq; eauto using ctx_equiv_uniq.
  - (* FQ_cons_typing_eq *) eapply FQ_cons_typing_eq; eauto.
  - eapply FQ_meth; eauto.
Qed.

Lemma typing_sch_equiv_ctx_q : forall D G G' e T,
  typing_eq D G e T -> ctx_equiv G G' -> typing_eq D G' e T.
Proof. intros. eapply (proj1 typing_sch_equiv_ctx_mut_q); eauto. Qed.
Lemma typing_ftv_mono_mut_q :
  (forall D G e T, typing_eq D G e T -> forall G', ctx_more_gen D G G' -> typing_eq D G' e T) /\
  (forall D G fs R, field_typing_eq D G fs R -> forall G', ctx_more_gen D G G' -> field_typing_eq D G' fs R).
Proof.
  apply typing_eq_field_mutind; intros.
  - (* TQ_Var *) destruct (ctx_more_gen_binds _ _ _ _ _ H b) as [s' [Hb' Hg]].
    apply TQ_Var with (s := s'); eauto using ctx_more_gen_uniq, sch_more_gen_inst.
  - apply TQ_Num; eauto using ctx_more_gen_uniq.
  - apply TQ_Dec; eauto using ctx_more_gen_uniq.
  - apply TQ_True; eauto using ctx_more_gen_uniq.
  - apply TQ_False; eauto using ctx_more_gen_uniq.
  - (* TQ_Abs *) apply TQ_Abs with (L := L); intros x Hx.
    apply H; auto. apply ctx_more_gen_cons; auto using sch_more_gen_refl.
  - eapply TQ_App; eauto.
  - (* TQ_Let *)
    assert (HV : forall a, a `in` ftv_ctx G -> a `notin` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G)))
      by (intros a Ha Hd; apply AtomSetFacts.diff_iff in Hd; rewrite ftv_pin_ctx in Hd; fsetdec).
    assert (HVr : forall a, a `in` frv_ctx G -> a `notin` AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G)))
      by (intros a Ha Hd; apply AtomSetFacts.diff_iff in Hd; rewrite frv_pin_ctx in Hd; fsetdec).
    assert (HF : ftv_ctx G' [<=] ftv_ctx G) by (intros a Ha; eapply ctx_more_gen_Ftv; eauto).
    assert (HR : frv_ctx G' [<=] frv_ctx G) by (intros a Ha; eapply ctx_more_gen_Frv; eauto).
    assert (HF' : ftv_ctx (pin_ctx Tm G') [<=] ftv_ctx (pin_ctx Tm G))
      by (rewrite !ftv_pin_ctx; fsetdec).
    assert (HR' : frv_ctx (pin_ctx Tm G') [<=] frv_ctx (pin_ctx Tm G))
      by (rewrite !frv_pin_ctx; fsetdec).
    destruct (repin Tm G G' HF HR) as [Tm' [HFe HRe]].
    set (V := AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))).
    assert (HVe : AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm' G')) [=] V)
      by (unfold V; rewrite HFe; reflexivity).
    apply TQ_Let with (L := L) (T1 := T1) (Tm := Tm') (k := kup D V k)
      (rk := rkup D (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk); auto.
    + eapply lit_pinned_kup; [ exact l | ]. rewrite HVe. fsetdec.
    + eapply typing_pw_q.
      * apply H. apply ctx_more_gen_extr; [ exact HVr | ].
        apply ctx_more_gen_ext; [ exact HV | exact H1 ].
      * apply denv_eq_trans with
          (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm' G'))) (kup D V k))
                 (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk).
        -- apply extr_pw. apply ext_kup_d. rewrite HVe. fsetdec.
        -- apply extr_rkup; [ intros; reflexivity | ].
           intros b Hb. apply AtomSetFacts.diff_iff in Hb as [Hb Hc].
           apply AtomSetFacts.diff_iff. split; [ exact Hb | intro Hd; apply Hc; apply HRe; exact Hd ].
    + intros x Hx. apply H0; auto.
      apply ctx_more_gen_cons; [ apply gen_more_gen; [ rewrite HFe; fsetdec | exact HRe ] | exact H1 ].
  - (* TQ_LetMono *) apply TQ_LetMono with (L := L) (T1 := T1); auto. intros x Hx.
    apply H0; auto. apply ctx_more_gen_cons; auto using sch_more_gen_refl.
  - (* TQ_Letrec *)
    assert (HV : forall a, a `in` ftv_ctx G -> a `notin` AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G))
      by (intros a Ha Hd; apply AtomSetFacts.diff_iff in Hd; tauto).
    assert (HVr : forall a, a `in` frv_ctx G -> a `notin` AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G))
      by (intros a Ha Hd; apply AtomSetFacts.diff_iff in Hd; tauto).
    assert (HF : ftv_ctx G' [<=] ftv_ctx G) by (intros a Ha; eapply ctx_more_gen_Ftv; eauto).
    assert (HR : frv_ctx G' [<=] frv_ctx G) by (intros a Ha; eapply ctx_more_gen_Frv; eauto).
    apply TQ_Letrec with (L := L) (R := R)
      (k := kup D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)) k)
      (rk := rkup D (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G)) rk); auto.
    + intros p Hp. eapply field_typing_eq_pw.
      * apply H; auto. apply ctx_more_gen_cons; [ apply sch_more_gen_refl | ].
        apply ctx_more_gen_extr; [ exact HVr | ].
        apply ctx_more_gen_ext; [ exact HV | exact H1 ].
      * apply denv_eq_trans with
          (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G')) (kup D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)) k))
                 (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G)) rk).
        -- apply extr_pw. apply ext_kup_d. intros b Hb. apply AtomSetFacts.diff_iff in Hb as [Hb Hc].
           apply AtomSetFacts.diff_iff. split; [ exact Hb | intro Hd; apply Hc; apply HF; exact Hd ].
        -- apply extr_rkup; [ intros; reflexivity | ].
           intros b Hb. apply AtomSetFacts.diff_iff in Hb as [Hb Hc].
           apply AtomSetFacts.diff_iff. split; [ exact Hb | intro Hd; apply Hc; apply HR; exact Hd ].
    + intros p Hp. apply H0; auto.
      apply ctx_more_gen_cons; [ apply gen_more_gen; assumption | exact H1 ].
  - apply TQ_Record; eauto.
  - eapply TQ_Obj; eauto.
  - eapply TQ_Proj; eauto.
  - eapply TQ_Conv; eauto.
  - (* TQ_Unit *) apply TQ_Unit; eauto using ctx_more_gen_uniq.
  - (* TQ_Str *) apply TQ_Str; eauto using ctx_more_gen_uniq.
  - (* TQ_If *) eapply TQ_If; eauto.
  - (* TQ_ToFloat *) eapply TQ_ToFloat; eauto.
  - (* TQ_Bin *) eapply TQ_Bin; eauto.
  - (* TQ_Spread *) eapply TQ_Spread; eauto.
  - (* TQ_SpreadL *) eapply TQ_SpreadL; eauto.
  - (* TQ_Restrict *) eapply TQ_Restrict; eauto.
  - (* TQ_Con *) eapply TQ_Con; eauto.
  - (* TQ_Match *) eapply TQ_Match with (L := L); [ eauto | assumption | | intros e0 Hd; eauto ].
    intros tg b Hf x Hx. eapply (H0 tg b Hf x Hx).
    apply ctx_more_gen_cons; auto using sch_more_gen_refl.
  - apply FQ_nil_typing_eq; eauto using ctx_more_gen_uniq.
  - eapply FQ_cons_typing_eq; eauto.
  - eapply FQ_meth; eauto.
Qed.

Lemma typing_ftv_mono_q : forall D G e T G',
  typing_eq D G e T -> ctx_more_gen D G G' -> typing_eq D G' e T.
Proof. intros. eapply (proj1 typing_ftv_mono_mut_q); eauto. Qed.
