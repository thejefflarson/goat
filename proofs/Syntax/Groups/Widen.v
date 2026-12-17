(* The members of a group, typed with its name at a row that gains a field
   (phase 8, group placement).  The converse of `group_restrict`: members that
   never project the label `l` and are typed with the group's name at a row
   `Ts` are typed with it at the row `Tl` that has `l` as well.  The binding's
   free variables grow by those of the new field's type, which `let` and
   `letrec` inside a member generalize over; the proof first adds that type
   under a fresh name `q`, so the context's free variables already include
   them, and drops `q` at the end. *)

From Stdlib Require Import List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.SubstHM.
Require Import Goat.Completeness.Core.InstanceOrder.
Require Import Goat.Syntax.Groups.Split.
Require Import Goat.Syntax.Groups.Restrict.

(* ---- a field read off a row, and the row with the field put in ---- *)

Lemma teqD_rec_inv : forall D R l T R0, chain_restrict R ->
  teqD D (typ_Record R) (typ_Record (row_Ext l T R0)) ->
  exists T0, row_get l R = Some T0 /\ teqD D T0 T.
Proof.
  intros D R l T R0 HR Ht.
  unfold teqD in Ht. cbn [nfT] in Ht.
  destruct (teq_Record_inv _ _ Ht) as (R2 & Heq & Hreq). injection Heq as <-.
  try rewrite nfR_ext in Hreq.
  pose proof (req_pi _ _ Hreq l) as Hpi. rewrite pi_head in Hpi.
  inversion Hpi as [|T1 T2 L1 L2 Hteq HF E1 E2]; subst.
  destruct (row_get l R) as [T0|] eqn:Hg.
  - exists T0. split; [ reflexivity | ].
    assert (Hg' : row_get l (nfR D R) = Some (nfT D T0))
      by (rewrite row_get_nfR by exact HR; rewrite Hg; reflexivity).
    destruct (pi_get _ _ _ Hg') as (rest & Hpr).
    rewrite Hpr in E1. injection E1 as H1 _. subst T1. exact Hteq.
  - exfalso. pose proof (pi_none l _ (nfR_chain D _ HR)) as Hn.
    rewrite row_get_nfR, Hg in Hn by exact HR. simpl in Hn.
    specialize (Hn eq_refl). rewrite Hn in E1. discriminate.
Qed.

Lemma teqD_rec_get : forall D R l T0 T, chain_restrict R -> row_get l R = Some T0 -> teqD D T0 T ->
  exists R', teqD D (typ_Record R) (typ_Record (row_Ext l T R')).
Proof.
  intros D R l T0 T HR Hg Hte.
  exists (row_del l R).
  unfold teqD. cbn [nfT]. apply teq_rec. rewrite nfR_ext.
  assert (Hg2 : row_get l (nfR D R) = Some (nfT D T0))
    by (rewrite row_get_nfR by exact HR; rewrite Hg; reflexivity).
  eapply req_trans.
  - apply (req_front l _ _ (nfR_chain D _ HR) Hg2).
  - rewrite row_del_nfR by exact HR. apply req_head; [ exact Hte | apply req_refl_ott_lemmas ].
Qed.

(* The converse of `teqD_rows_apart`. *)
Lemma teqD_rows_ins : forall D RA l Tx RB l' T R,
  chain_restrict RA -> chain_restrict RB -> l' <> l ->
  teqD D (typ_Record (row_app RA RB)) (typ_Record (row_Ext l' T R)) ->
  exists R', teqD D (typ_Record (row_app RA (row_Ext l Tx RB))) (typ_Record (row_Ext l' T R')).
Proof.
  intros D RA l Tx RB l' T R HA HB Hne Ht.
  destruct (teqD_rec_inv _ _ _ _ _ (chain_app_restrict _ _ HA HB) Ht) as (T0 & Hg & Hte).
  apply (teqD_rec_get D _ l' T0 T (chain_app_restrict RA (row_Ext l Tx RB) HA HB));
    [ rewrite row_get_app_apart by exact Hne; exact Hg | exact Hte ].
Qed.

(* ---- weakening, for a run of fields ---- *)

Lemma field_typing_weaken : forall D S E F G fs R,
  supp_ok D S -> field_typing D (E ++ G) fs R -> uniq (E ++ F ++ G) ->
  field_typing D (E ++ F ++ G) fs R.
Proof.
  intros D S E F G fs R HS Hty Hu.
  assert (Heq : ap_row idt idr R = R)
    by (apply (proj2 ap_pointwise_id_mut); intros; reflexivity).
  rewrite <- Heq.
  apply (proj2 typing_tsubst_gen_mut D (E ++ G) fs R Hty idt idr (E ++ F ++ G) D {} S S).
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

(* ---- the typing induction ---- *)

Lemma uniq_wctx : forall E p T1 T2 q Tx G,
  uniq (rctx E p T1 q Tx G) -> uniq (rctx E p T2 q Tx G).
Proof. intros E p T1 T2 q Tx G Hu. unfold rctx in *. solve_uniq. Qed.

Lemma binds_wctx : forall E p T1 T2 q Tx G x s,
  binds x s (rctx E p T1 q Tx G) -> x <> p -> binds x s (rctx E p T2 q Tx G).
Proof.
  intros E p T1 T2 q Tx G x s Hb Hne. unfold rctx in *.
  apply binds_app_iff in Hb as [Hb | Hb]; [ apply binds_app_2; exact Hb | apply binds_app_3 ].
  apply binds_app_iff in Hb as [Hb | Hb].
  - apply binds_cons_1 in Hb as [[? ?] | Hb]; [ congruence | inversion Hb ].
  - apply binds_app_3. exact Hb.
Qed.

Lemma ftv_wctx : forall E p Ts Tl q Tx G,
  ftv_typ Tl [=] ftv_typ Ts `union` ftv_typ Tx ->
  ftv_ctx (rctx E p Tl q Tx G) [=] ftv_ctx (rctx E p Ts q Tx G).
Proof.
  intros E p Ts Tl q Tx G H. unfold rctx. rewrite !ftv_ctx_app. simpl.
  unfold ftv_sch. simpl. fsetdec.
Qed.

Lemma frv_wctx : forall E p Ts Tl q Tx G,
  frv_typ Tl [=] frv_typ Ts `union` frv_typ Tx ->
  frv_ctx (rctx E p Tl q Tx G) [=] frv_ctx (rctx E p Ts q Tx G).
Proof.
  intros E p Ts Tl q Tx G H. unfold rctx. rewrite !frv_ctx_app. simpl.
  unfold frv_sch. simpl. fsetdec.
Qed.

Lemma typing_widen_mut : forall p q l Tsm Tl Tx,
  ftv_typ Tl [=] ftv_typ Tsm `union` ftv_typ Tx ->
  frv_typ Tl [=] frv_typ Tsm `union` frv_typ Tx ->
  (forall D l' T R, l' <> l -> teqD D Tsm (typ_Record (row_Ext l' T R)) ->
     exists R', teqD D Tl (typ_Record (row_Ext l' T R'))) ->
  (forall D G0 e T, typing D G0 e T -> forall E G, G0 = rctx E p Tsm q Tx G ->
     pu_exp p l e -> typing D (rctx E p Tl q Tx G) e T) /\
  (forall D G0 fs R, field_typing D G0 fs R -> forall E G, G0 = rctx E p Tsm q Tx G ->
     pu_fields p l fs -> field_typing D (rctx E p Tl q Tx G) fs R).
Proof.
  intros p q l Tsm Tl Tx Hft Hfr Hproj.
  apply typing_field_mutind.
  - (* T_Var *) intros D G x s T Hu Hb Hi E G' -> Hpu. simpl in Hpu.
    apply T_Var with (s := s); [ eapply uniq_wctx; eassumption | | exact Hi ].
    eapply binds_wctx; eassumption.
  - intros D G n T Hu Hsat E G' -> _. apply T_Num; [ eapply uniq_wctx; eassumption | exact Hsat ].
  - intros D G d Hu E G' -> _. apply T_Dec. eapply uniq_wctx; eassumption.
  - intros D G Hu E G' -> _. apply T_True. eapply uniq_wctx; eassumption.
  - intros D G Hu E G' -> _. apply T_False. eapply uniq_wctx; eassumption.
  - (* T_Abs *) intros L D G e T1 T2 Hty IH E G' -> Hpu. simpl in Hpu.
    apply T_Abs with (L := L `union` {{p}} `union` {{q}}). intros x Hx.
    destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
    apply (IH x Hxl ((x ~ sch_mono T1) ++ E) G' eq_refl);
      apply pu_open_exp; assumption.
  - intros D G e1 e2 T1 T2 H1 IH1 H2 IH2 E G' -> Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply T_App; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - (* T_Let *) intros L D G e1 e2 T1 T2 k rk Tm Hgv Hlp H1 IH1 H2 IH2 E G' -> Hpu.
    simpl in Hpu. destruct Hpu as [P1 P2].
    pose proof (ftv_wctx E p Tsm Tl q Tx G' Hft) as Ft. pose proof (frv_wctx E p Tsm Tl q Tx G' Hfr) as Fr.
    assert (HV : AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (rctx E p Tsm q Tx G')))
                 [=] AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (rctx E p Tl q Tx G'))))
      by (rewrite !ftv_pin_ctx, Ft; reflexivity).
    assert (HW : AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (rctx E p Tsm q Tx G')))
                 [=] AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (rctx E p Tl q Tx G'))))
      by (rewrite !frv_pin_ctx, Fr; reflexivity).
    apply T_Let with (L := L `union` {{p}} `union` {{q}}) (T1 := T1) (Tm := Tm) (k := k) (rk := rk);
      [ exact Hgv | | | ].
    + intros Hc a Ha. apply (Hlp Hc a). apply HV. exact Ha.
    + eapply typing_pw; [ eapply IH1; try reflexivity; assumption | ].
      apply denv_eq_ext_drop; assumption.
    + intros x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 x Hxl ((x ~ gen (pin_ctx Tm (rctx E p Tsm q Tx G')) T1 k rk) ++ E) G' eq_refl);
          apply pu_open_exp; assumption
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; [ rewrite !ftv_pin_ctx, Ft | rewrite !frv_pin_ctx, Fr ]; reflexivity.
  - intros L D G e1 e2 T1 T2 H1 IH1 H2 IH2 E G' -> Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    apply T_LetMono with (L := L `union` {{p}} `union` {{q}}) (T1 := T1).
    + eapply IH1; try reflexivity; assumption.
    + intros x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      apply (IH2 x Hxl ((x ~ sch_mono T1) ++ E) G' eq_refl);
        apply pu_open_exp; assumption.
  - (* T_Letrec *) intros L D G fs e2 R T k rk Hfg H1 IH1 H2 IH2 E G' -> Hpu.
    simpl in Hpu. destruct Hpu as [P1 P2].
    pose proof (ftv_wctx E p Tsm Tl q Tx G' Hft) as Ft. pose proof (frv_wctx E p Tsm Tl q Tx G' Hfr) as Fr.
    apply T_Letrec with (L := L `union` {{p}} `union` {{q}}) (R := R) (k := k) (rk := rk);
      [ exact Hfg | | ].
    + intros q' Hq'. destruct (notin3 _ _ _ _ Hq') as (Hxl & Hxp & Hxq).
      eapply field_typing_pw.
      * apply (IH1 q' Hxl ((q' ~ sch_mono (typ_Record R)) ++ E) G' eq_refl);
          apply pu_open_fields; assumption.
      * apply denv_eq_ext_drop; rewrite ?Ft, ?Fr; reflexivity.
    + intros q' Hq'. destruct (notin3 _ _ _ _ Hq') as (Hxl & Hxp & Hxq).
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 q' Hxl ((q' ~ gen (rctx E p Tsm q Tx G') (typ_Record R) k rk) ++ E) G' eq_refl);
          apply pu_open_exp; assumption
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; [ rewrite Ft | rewrite Fr ]; reflexivity.
  - intros D G fs R Hf IH Hn Hnd E G' -> Hpu. simpl in Hpu.
    apply T_Record; [ eapply IH; try reflexivity; assumption | exact Hn | exact Hnd ].
  - intros D G fs R Rt Hf IH Hm Hnd E G' -> Hpu. simpl in Hpu.
    eapply T_Obj; [ eapply IH; try reflexivity; assumption | exact Hm | exact Hnd ].
  - (* T_Proj *) intros D G e l' T R H IH E G' -> Hpu. simpl in Hpu.
    destruct Hpu as [[-> Hne] | Hpu].
    + pose proof (proj1 typing_uniq_mut _ _ _ _ H) as Hu.
      assert (Hb : binds p (sch_mono Tsm) (rctx E p Tsm q Tx G'))
        by (apply binds_app_3, binds_app_2, binds_cons_2; reflexivity).
      pose proof (proj1 typing_fvar_inv_mut _ _ _ _ H p Tsm eq_refl Hb) as Ht.
      destruct (Hproj D l' T R Hne Ht) as [R' Hr'].
      apply T_Proj with (R := R'). eapply T_ConvD; [ | exact Hr' ].
      apply T_Var with (s := sch_mono Tl);
        [ eapply uniq_wctx; eassumption | apply binds_p_rctx | apply inst_mono_self ].
    + eapply T_Proj. eapply IH; try reflexivity; assumption.
  - intros D G e T T' H IH Ht E G' -> Hpu. simpl in Hpu.
    eapply T_ConvD; [ eapply IH; try reflexivity; assumption | exact Ht ].
  - intros D G Hu E G' -> _. apply T_Unit. eapply uniq_wctx; eassumption.
  - intros D G q0 Hu E G' -> _. apply T_Str. eapply uniq_wctx; eassumption.
  - intros D G e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3 E G' -> Hpu. simpl in Hpu. destruct Hpu as (P1 & P2 & P3).
    eapply T_If; [ eapply IH1 | eapply IH2 | eapply IH3 ]; try reflexivity; assumption.
  - intros D G e A H IH Hsat E G' -> Hpu. simpl in Hpu.
    eapply T_ToFloat; [ eapply IH; try reflexivity; assumption | exact Hsat ].
  - intros D G e1 o e2 A B R H1 IH1 H2 IH2 Hb E G' -> Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply T_Bin; [ eapply IH1 | eapply IH2 | exact Hb ]; try reflexivity; assumption.
  - intros D G e1 l' e2 P T R H1 IH1 H2 IH2 E G' -> Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply T_Spread; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - intros D G e1 l' e2 T R H1 IH1 Hl H2 IH2 E G' -> Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply T_SpreadL; [ eapply IH1 | exact Hl | eapply IH2 ]; try reflexivity; assumption.
  - intros D G e l' R0 T R H IH Hrm E G' -> Hpu. simpl in Hpu.
    eapply T_Restrict; [ eapply IH; try reflexivity; assumption | exact Hrm ].
  - intros D G e B Hlc Hgd H IH E G' -> Hpu. simpl in Hpu.
    eapply T_Fold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G e B Hlc Hgd H IH E G' -> Hpu. simpl in Hpu.
    eapply T_Unfold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G w tg e Ts Hlt H IH E G' -> Hpu. simpl in Hpu.
    eapply T_Con; [ exact Hlt | eapply IH; try reflexivity; assumption ].
  - (* T_Match *) intros L D G w Ts e ars T H IH Hwf Ha IHa Hd IHd E G' -> Hpu.
    simpl in Hpu. destruct Hpu as [P1 P2].
    apply T_Match with (L := L `union` {{p}} `union` {{q}}) (w := w) (Ts := Ts); [ | exact Hwf | | ].
    + eapply IH; try reflexivity; assumption.
    + intros tg b Hf x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      apply (IHa tg b Hf x Hxl ((x ~ sch_mono (tag_payload w Ts tg)) ++ E) G' eq_refl).
      apply pu_open_exp; [ eapply pu_arms_find; eassumption | exact Hxp ].
    + intros e0 Hd0. apply (IHd e0 Hd0 E G' eq_refl).
      eapply pu_arms_default; eassumption.
  - intros D G Hu E G' -> _. apply FT_nil. eapply uniq_wctx; eassumption.
  - intros D G l' e T fs R H IH Hf IHf E G' -> Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply FT_cons; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
  - intros D G l' e T fs R H IH Hf IHf E G' -> Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply FT_meth; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
Qed.

(* The members, typed with the name at the smaller row, are typed with it at
   the row that gains `l`, when none of them projects `l`. *)
Theorem group_widen : forall D S G p fs RA l Tx RB R,
  supp_ok D S -> chain_restrict RA -> chain_restrict RB ->
  field_typing D ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G) fs R ->
  pu_fields p l fs ->
  field_typing D ((p ~ sch_mono (typ_Record (row_app RA (row_Ext l Tx RB)))) ++ G) fs R.
Proof.
  intros D S G p fs RA l Tx RB R HS HA HB H Hpu.
  destruct (atom_fresh (dom G `union` {{p}} `union` fv_fields fs)) as [q Hq].
  assert (Hu : uniq ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ (q ~ sch_mono Tx) ++ G)).
  { pose proof (proj2 typing_uniq_mut _ _ _ _ H) as Hu0. simpl in Hu0 |- *.
    solve_uniq. }
  assert (Hft : ftv_typ (typ_Record (row_app RA (row_Ext l Tx RB))) [=]
                ftv_typ (typ_Record (row_app RA RB)) `union` ftv_typ Tx)
    by (simpl; rewrite (ftv_row_app_ins RA l Tx RB HA); fsetdec).
  assert (Hfr : frv_typ (typ_Record (row_app RA (row_Ext l Tx RB))) [=]
                frv_typ (typ_Record (row_app RA RB)) `union` frv_typ Tx)
    by (simpl; rewrite (frv_row_app_ins RA l Tx RB HA); fsetdec).
  pose proof (field_typing_weaken D S (p ~ sch_mono (typ_Record (row_app RA RB))) (q ~ sch_mono Tx) G fs R
                HS H Hu) as Hq1.
  pose proof (proj2 (typing_widen_mut p q l (typ_Record (row_app RA RB))
      (typ_Record (row_app RA (row_Ext l Tx RB))) Tx Hft Hfr
      (fun D l' T R0 Hne Ht => teqD_rows_ins D RA l Tx RB l' T R0 HA HB Hne Ht))
    D _ _ _ Hq1 nil G eq_refl Hpu) as Hw.
  exact (field_typing_drop_mono_mid D (p ~ sch_mono (typ_Record (row_app RA (row_Ext l Tx RB)))) q Tx G _ _ Hw
           ltac:(clear -Hq; fsetdec)).
Qed.
