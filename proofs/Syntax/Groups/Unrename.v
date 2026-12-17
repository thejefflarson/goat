(* The body of a split group, typed back through the rename (phase 8, group
   placement).  `typing_rename_mut` (`Syntax/Groups/Rename.v`) turns a derivation of
   the body under the whole group's scheme into one of its rewrite `rn_body p p' l e`
   under the schemes of the two parts.  This file runs it back: a derivation
   of the rewritten term under the outer part's scheme `sr` (outer name `p`),
   the inner part's `so` (inner name `p'`) is a derivation of the term
   `rn_body p' p l` of it under the whole group's scheme `sf`, and `rn_body p' p l` undoes
   `rn_body p p' l` on a term that does not mention `p'` (`rn_inv`).

   The two parts are instantiated independently while the whole group is
   instantiated once, so a use of `p'.l` at the inner instance becomes a use of
   `p.l` at an instance that sends the outer row's variables to `Float` and
   the empty row, and a use of `p.l'` at the outer instance one that does the
   same for the inner row's (`inst_wide`).  That needs no variable shared by
   the rows, which is what the sorts `k3`, `rk3` of the whole scheme record:
   they agree with the outer part's on its variables and the inner part's on
   its own. *)

From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.SubstHM.
Require Import Goat.Completeness.Core.InstanceOrder.
Require Import Goat.Syntax.Groups.Split.
Require Import Goat.Syntax.Groups.Restrict.
Require Import Goat.Syntax.Groups.Body.
Require Import Goat.Syntax.Groups.Rename.
Require Import Goat.Syntax.Groups.Widen.
Require Import Goat.Syntax.Groups.Sorts.
Require Import Goat.Syntax.Groups.Joint.

(* ---- the rewrite is undone by the opposite one ---- *)

Lemma is_name_rn : forall p p' l a, p' `notin` fv_exp a -> is_name p' (rn_body p p' l a) = false.
Proof.
  intros p p' l a H. destruct a; try reflexivity.
  - simpl in H |- *. unfold is_name.
    match goal with |- context [if ?c then _ else _] => destruct c end; [ exfalso; apply H; subst; fsetdec | reflexivity ].
  - simpl. destruct (is_name p a && Nat.eqb l0 l); reflexivity.
Qed.

Lemma rn_inv_mut : forall p p' l,
  (forall e, p' `notin` fv_exp e -> rn_body p' p l (rn_body p p' l e) = e) /\
  (forall fs, p' `notin` fv_fields fs -> rn_fields p' p l (rn_fields p p' l fs) = fs) /\
  (forall ars, p' `notin` fv_arms ars -> rn_arms p' p l (rn_arms p p' l ars) = ars).
Proof.
  intros p p' l. apply exp_fields_mutind;
    try (intros; simpl in *;
         repeat match goal with H : _ `notin` _ `union` _ |- _ => apply notin_union_two in H; destruct H end;
         f_equal; auto; fail).
  - intros a IH l' Hp. simpl in Hp. cbn [rn_body].
    destruct (is_name p a && Nat.eqb l' l) eqn:Hc.
    + apply andb_prop in Hc as [Ha Hl]. apply is_name_eq in Ha. apply Nat.eqb_eq in Hl. subst a l'.
      cbn [rn_body]. rewrite is_name_self. cbn [andb]. rewrite Nat.eqb_refl. reflexivity.
    + cbn [rn_body]. rewrite (is_name_rn p p' l a Hp). cbn [andb]. f_equal. apply IH. exact Hp.
Qed.

Lemma rn_inv : forall p p' l e, p' `notin` fv_exp e -> rn_body p' p l (rn_body p p' l e) = e.
Proof. intros. exact (proj1 (rn_inv_mut p p' l) e H). Qed.

(* ---- the shapes the rewrite gives ---- *)

Lemma rn_po_outer_mut : forall p p' l, p' <> p ->
  (forall e, po_exp p e -> po_exp p (rn_body p p' l e)) /\
  (forall fs, po_fields p fs -> po_fields p (rn_fields p p' l fs)) /\
  (forall ars, po_arms p ars -> po_arms p (rn_arms p p' l ars)).
Proof.
  intros p p' l Hne. apply exp_fields_mutind;
    try (intros; simpl in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
         repeat split; eauto; fail).
  - intros a IH l' H. cbn [rn_body]. destruct (is_name p a && Nat.eqb l' l) eqn:Hc.
    + simpl. right. exact Hne.
    + simpl in H |- *. destruct H as [-> | H]; [ left; reflexivity | right; apply IH; exact H ].
Qed.

Lemma rn_po_inner_mut : forall p p' l, p' <> p ->
  (forall e, po_exp p e -> p' `notin` fv_exp e -> po_exp p' (rn_body p p' l e)) /\
  (forall fs, po_fields p fs -> p' `notin` fv_fields fs -> po_fields p' (rn_fields p p' l fs)) /\
  (forall ars, po_arms p ars -> p' `notin` fv_arms ars -> po_arms p' (rn_arms p p' l ars)).
Proof.
  intros p p' l Hne. apply exp_fields_mutind;
    try (intros; simpl in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
         repeat match goal with H : _ `notin` _ `union` _ |- _ => apply notin_union_two in H; destruct H end;
         repeat split; eauto; fail).
  - intros a IH l' H Hp. cbn [rn_body]. destruct (is_name p a && Nat.eqb l' l) eqn:Hc.
    + simpl. left. reflexivity.
    + simpl in H, Hp |- *. destruct H as [-> | H]; [ right; intro C; apply Hne; symmetry; exact C | right; apply IH; assumption ].
Qed.

Lemma po_open_body : forall p p' l e,
  po_exp p e -> p' `notin` fv_exp e -> p' <> p ->
  po_exp p (rn_body p p' l e) /\ po_exp p' (rn_body p p' l e).
Proof.
  intros p p' l e H Hp Hne. split;
    [ exact (proj1 (rn_po_outer_mut p p' l Hne) e H) | exact (proj1 (rn_po_inner_mut p p' l Hne) e H Hp) ].
Qed.

(* ---- rows under a substitution ---- *)

Lemma row_get_ap_none : forall st sr l R, chain_restrict R -> row_get l R = None -> row_get l (ap_row st sr R) = None.
Proof. intros st sr l R H Hn. rewrite row_get_ap by exact H. rewrite Hn. reflexivity. Qed.

Lemma row_get_app_none : forall RA l RB, chain_restrict RA -> row_get l RA = None -> row_get l RB = None ->
  row_get l (row_app RA RB) = None.
Proof.
  induction RA as [| rv |a Ta RA IH| ma mP mT mR mIH]; intros l RB H Hn Hb; simpl in H, Hn |- *; try contradiction; auto.
  destruct (Nat.eqb l a); [ discriminate | apply IH; assumption ].
Qed.

Lemma ap_record_split : forall st sr RA l Tx RB, chain_restrict RA ->
  ap_typ st sr (typ_Record (row_app RA (row_Ext l Tx RB))) =
  typ_Record (row_app (ap_row st sr RA) (row_Ext l (ap_typ st sr Tx) (ap_row st sr RB))).
Proof. intros st sr RA l Tx RB H. simpl. rewrite (ap_row_app st sr RA (row_Ext l Tx RB) H). reflexivity. Qed.

Lemma ap_record_join : forall st sr RA RB, chain_restrict RA ->
  ap_typ st sr (typ_Record (row_app RA RB)) =
  typ_Record (row_app (ap_row st sr RA) (ap_row st sr RB)).
Proof. intros st sr RA RB H. simpl. rewrite (ap_row_app st sr RA RB H). reflexivity. Qed.

(* ---- the typing induction, back ---- *)

Section Unrename.

Variables (p p' : var) (l : label) (G : ctx) (RA : row) (Tx : typ) (RB : row)
          (k : sort_fn) (rk : rkind_fn) (k2 : sort_fn) (rk2 : rkind_fn)
          (k3 : sort_fn) (rk3 : rkind_fn).

Local Notation T1 := (typ_Record (row_app RA RB)).
Local Notation T2 := (typ_Record (row_Ext l Tx row_Empty)).
Local Notation T3 := (typ_Record (row_app RA (row_Ext l Tx RB))).
Local Notation sf := (gen G T3 k3 rk3).
Local Notation sr := (gen G T1 k rk).
Local Notation so := (gen G T2 k2 rk2).
Local Notation ctx_old E := (E ++ (p ~ sf) ++ G).
Local Notation ctx_new E := (E ++ (p' ~ so) ++ (p ~ sr) ++ G).

Lemma ftv_ctx_unnew : forall E, ftv_ctx (ctx_new E) [=] ftv_ctx (ctx_old E).
Proof.
  intros E. rewrite !ftv_ctx_app. simpl.
  pose proof (ftv_gen_sub G T3 k3 rk3) as H1. pose proof (ftv_gen_sub G T1 k rk) as H2.
  pose proof (ftv_gen_sub G T2 k2 rk2) as H3. fsetdec.
Qed.

Lemma frv_ctx_unnew : forall E, frv_ctx (ctx_new E) [=] frv_ctx (ctx_old E).
Proof.
  intros E. rewrite !frv_ctx_app. simpl.
  pose proof (frv_gen_sub G T3 k3 rk3) as H1. pose proof (frv_gen_sub G T1 k rk) as H2.
  pose proof (frv_gen_sub G T2 k2 rk2) as H3. fsetdec.
Qed.

Lemma uniq_ctx_old : forall E, uniq (ctx_new E) -> uniq (ctx_old E).
Proof. intros E Hu. solve_uniq. Qed.

Lemma binds_ctx_old : forall E x s, binds x s (ctx_new E) -> x <> p -> x <> p' -> binds x s (ctx_old E).
Proof.
  intros E x s Hb Hp Hq. apply binds_app_iff in Hb as [Hb | Hb]; [ apply binds_app_2; exact Hb | apply binds_app_3 ].
  apply binds_app_iff in Hb as [Hb | Hb].
  - apply binds_cons_1 in Hb as [[? ?] | Hb]; [ congruence | inversion Hb ].
  - apply binds_app_iff in Hb as [Hb | Hb].
    + apply binds_cons_1 in Hb as [[? ?] | Hb]; [ congruence | inversion Hb ].
    + apply binds_app_3. exact Hb.
Qed.

Hypotheses (HA : chain_restrict RA) (HB : chain_restrict RB) (HnA : row_get l RA = None) (HnB : row_get l RB = None)
           (Hne : p' <> p)
           (Hk_out : forall a, a `in` qt G T1 -> k3 a = k a)
           (Hrk_out : forall r, r `in` qr G T1 -> rk3 r = rk r)
           (Hk_in : forall a, a `in` qt G T2 -> k3 a = k2 a)
           (Hrk_in : forall r, r `in` qr G T2 -> rk3 r = rk2 r).

Lemma sub_T1 : ftv_typ T1 [<=] ftv_typ T3 /\ frv_typ T1 [<=] frv_typ T3.
Proof.
  split; simpl; [ rewrite (ftv_row_app_ins RA l Tx RB HA) | rewrite (frv_row_app_ins RA l Tx RB HA) ]; fsetdec.
Qed.

Lemma sub_T2 : ftv_typ T2 [<=] ftv_typ T3 /\ frv_typ T2 [<=] frv_typ T3.
Proof.
  split; simpl; [ rewrite (ftv_row_app_ins RA l Tx RB HA) | rewrite (frv_row_app_ins RA l Tx RB HA) ]; fsetdec.
Qed.

(* A use of `p.l'` at the outer part's instance is a use at the whole
   group's, for a label other than `l`. *)
Lemma use_outer : forall D E T0 l' T R,
  uniq (ctx_new E) -> inst D T0 sr ->
  teqD D T0 (typ_Record (row_Ext l' T R)) ->
  typing D (ctx_old E) (e_proj (e_fvar_f p) l') T.
Proof.
  intros D E T0 l' T R Hu Hi Hte.
  destruct sub_T1 as [Hft Hfr].
  destruct (inst_wide D G T1 T3 k rk k3 rk3 T0 Hft Hfr Hk_out Hrk_out Hi)
    as (st & sr' & st3 & sr3 & HT0 & Hinst & Hag1 & Hag2).
  assert (HT0' : T0 = ap_typ st3 sr3 T1)
    by (rewrite HT0; symmetry; apply ap_typ_ext; assumption).
  rewrite ap_record_join in HT0' by exact HA.
  rewrite ap_record_split in Hinst by exact HA.
  set (RA0 := ap_row st3 sr3 RA) in *. set (RB0 := ap_row st3 sr3 RB) in *.
  set (X := ap_typ st3 sr3 Tx) in *.
  assert (CA0 : chain_restrict RA0) by (apply chain_ap_row; exact HA).
  assert (CB0 : chain_restrict RB0) by (apply chain_ap_row; exact HB).
  rewrite HT0' in Hte.
  destruct (teqD_rec_inv _ _ _ _ _ (chain_app_restrict _ _ CA0 CB0) Hte) as (T4 & Hg & Hte4).
  assert (Hl' : l' <> l).
  { intro Heq. subst l'. rewrite (row_get_app_none RA0 l RB0 CA0 (row_get_ap_none st3 sr3 l RA HA HnA)
                                  (row_get_ap_none st3 sr3 l RB HB HnB)) in Hg. discriminate. }
  destruct (teqD_rows_ins D RA0 l X RB0 l' T R CA0 CB0 Hl' Hte) as (R' & Hr').
  eapply T_Proj. eapply T_ConvD; [ | exact Hr' ].
  apply T_Var with (s := sf); [ apply uniq_ctx_old; exact Hu | | exact Hinst ].
  apply binds_app_3, binds_app_2, binds_cons_2; reflexivity.
Qed.

(* A use of `p'.l` at the inner part's instance is a use of `p.l` at the whole
   group's. *)
Lemma use_inner : forall D E T0 l' T R,
  uniq (ctx_new E) -> inst D T0 so ->
  teqD D T0 (typ_Record (row_Ext l' T R)) ->
  l' = l /\ typing D (ctx_old E) (e_proj (e_fvar_f p) l') T.
Proof.
  intros D E T0 l' T R Hu Hi Hte.
  destruct sub_T2 as [Hft Hfr].
  destruct (inst_wide D G T2 T3 k2 rk2 k3 rk3 T0 Hft Hfr Hk_in Hrk_in Hi)
    as (st & sr' & st3 & sr3 & HT0 & Hinst & Hag1 & Hag2).
  assert (HT0' : T0 = ap_typ st3 sr3 T2)
    by (rewrite HT0; symmetry; apply ap_typ_ext; assumption).
  simpl in HT0'.
  rewrite ap_record_split in Hinst by exact HA.
  set (RA0 := ap_row st3 sr3 RA) in *. set (RB0 := ap_row st3 sr3 RB) in *.
  set (X := ap_typ st3 sr3 Tx) in *.
  assert (CA0 : chain_restrict RA0) by (apply chain_ap_row; exact HA).
  assert (CB0 : chain_restrict RB0) by (apply chain_ap_row; exact HB).
  rewrite HT0' in Hte.
  destruct (teqD_rec_inv _ (row_Ext l X row_Empty) _ _ _ I Hte) as (T4 & Hg & Hte4).
  assert (Hl' : l' = l).
  { simpl in Hg. destruct (Nat.eqb l' l) eqn:Hll; [ apply Nat.eqb_eq in Hll; exact Hll | discriminate ]. }
  subst l'. split; [ reflexivity | ].
  simpl in Hg. rewrite Nat.eqb_refl in Hg. injection Hg as <-.
  assert (Hget : row_get l (row_app RA0 (row_Ext l X RB0)) = Some X)
    by (apply row_get_app_hit; [ exact CA0 | exact (row_get_ap_none st3 sr3 l RA HA HnA) ]).
  destruct (teqD_rec_get D _ l X T (chain_app_restrict RA0 (row_Ext l X RB0) CA0 CB0) Hget Hte4) as (R' & Hr').
  eapply T_Proj. eapply T_ConvD; [ | exact Hr' ].
  apply T_Var with (s := sf); [ apply uniq_ctx_old; exact Hu | | exact Hinst ].
  apply binds_app_3, binds_app_2, binds_cons_2; reflexivity.
Qed.

Lemma typing_unrename_mut :
  (forall D G0 e T, typing D G0 e T -> forall E, G0 = ctx_new E ->
     po_exp p e -> po_exp p' e -> typing D (ctx_old E) (rn_body p' p l e) T) /\
  (forall D G0 fs R, field_typing D G0 fs R -> forall E, G0 = ctx_new E ->
     po_fields p fs -> po_fields p' fs -> field_typing D (ctx_old E) (rn_fields p' p l fs) R).
Proof.
  apply typing_field_mutind.
  - (* T_Var *) intros D G0 x s T Hu Hb Hi E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    simpl. apply T_Var with (s := s); [ apply uniq_ctx_old; assumption | | exact Hi ].
    apply binds_ctx_old; assumption.
  - intros D G0 n T Hu Hsat E -> _ _. apply T_Num; [ apply uniq_ctx_old; assumption | exact Hsat ].
  - intros D G0 d Hu E -> _ _. apply T_Dec. apply uniq_ctx_old; assumption.
  - intros D G0 Hu E -> _ _. apply T_True. apply uniq_ctx_old; assumption.
  - intros D G0 Hu E -> _ _. apply T_False. apply uniq_ctx_old; assumption.
  - (* T_Abs *) intros L D G0 e T1' T2' Hty IH E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    simpl. apply T_Abs with (L := L `union` {{p}} `union` {{p'}}). intros x Hx.
    destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
    rewrite <- rn_open_exp by exact Hxq.
    apply (IH x Hxl ((x ~ sch_mono T1') ++ E) eq_refl);
      [ apply po_open_exp; assumption | apply po_open_exp; assumption ].
  - intros D G0 e1 e2 T1' T2' H1 IH1 H2 IH2 E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    destruct Hpo as [P1 P2]. destruct Hpo' as [Q1 Q2].
    simpl. eapply T_App; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - (* T_Let *) intros L D G0 e1 e2 T1' T2' k0 rk0 Tm Hgv Hlp H1 IH1 H2 IH2 E -> Hpo Hpo'.
    simpl in Hpo, Hpo'. destruct Hpo as [P1 P2]. destruct Hpo' as [Q1 Q2].
    pose proof (ftv_ctx_unnew E) as Ft. pose proof (frv_ctx_unnew E) as Fr.
    assert (HV : AtomSetImpl.diff (ftv_typ T1') (ftv_ctx (pin_ctx Tm (ctx_new E)))
                 [=] AtomSetImpl.diff (ftv_typ T1') (ftv_ctx (pin_ctx Tm (ctx_old E))))
      by (rewrite !ftv_pin_ctx, Ft; reflexivity).
    assert (HW : AtomSetImpl.diff (frv_typ T1') (frv_ctx (pin_ctx Tm (ctx_new E)))
                 [=] AtomSetImpl.diff (frv_typ T1') (frv_ctx (pin_ctx Tm (ctx_old E))))
      by (rewrite !frv_pin_ctx, Fr; reflexivity).
    simpl. apply T_Let with (L := L `union` {{p}} `union` {{p'}}) (T1 := T1') (Tm := Tm) (k := k0) (rk := rk0);
      [ rewrite rn_is_gen; exact Hgv | | | ].
    + unfold lit_pinned in *. rewrite rn_let_open. intros Hc a Ha. apply (Hlp Hc a). apply HV. exact Ha.
    + eapply typing_pw; [ eapply IH1; try reflexivity; assumption | ].
      apply denv_eq_ext_drop; assumption.
    + intros x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      rewrite <- rn_open_exp by exact Hxq.
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 x Hxl ((x ~ gen (pin_ctx Tm (ctx_new E)) T1' k0 rk0) ++ E) eq_refl);
          [ apply po_open_exp; assumption | apply po_open_exp; assumption ]
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; [ rewrite !ftv_pin_ctx, Ft | rewrite !frv_pin_ctx, Fr ]; reflexivity.
  - intros L D G0 e1 e2 T1' T2' H1 IH1 H2 IH2 E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    destruct Hpo as [P1 P2]. destruct Hpo' as [Q1 Q2].
    simpl. apply T_LetMono with (L := L `union` {{p}} `union` {{p'}}) (T1 := T1').
    + eapply IH1; try reflexivity; assumption.
    + intros x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      rewrite <- rn_open_exp by exact Hxq.
      apply (IH2 x Hxl ((x ~ sch_mono T1') ++ E) eq_refl);
        [ apply po_open_exp; assumption | apply po_open_exp; assumption ].
  - (* T_Letrec *) intros L D G0 fs e2 R T k0 rk0 Hfg H1 IH1 H2 IH2 E -> Hpo Hpo'.
    simpl in Hpo, Hpo'. destruct Hpo as [P1 P2]. destruct Hpo' as [Q1 Q2].
    pose proof (ftv_ctx_unnew E) as Ft. pose proof (frv_ctx_unnew E) as Fr.
    simpl. apply T_Letrec with (L := L `union` {{p}} `union` {{p'}}) (R := R) (k := k0) (rk := rk0);
      [ apply rn_fn_group; exact Hfg | | ].
    + intros q Hq'. destruct (notin3 _ _ _ _ Hq') as (Hxl & Hxp & Hxq).
      rewrite <- rn_open_fields by exact Hxq.
      eapply field_typing_pw.
      * apply (IH1 q Hxl ((q ~ sch_mono (typ_Record R)) ++ E) eq_refl);
          [ apply po_open_fields; assumption | apply po_open_fields; assumption ].
      * apply denv_eq_ext_drop; rewrite ?Ft, ?Fr; reflexivity.
    + intros q Hq'. destruct (notin3 _ _ _ _ Hq') as (Hxl & Hxp & Hxq).
      rewrite <- rn_open_exp by exact Hxq.
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 q Hxl ((q ~ gen (ctx_new E) (typ_Record R) k0 rk0) ++ E) eq_refl);
          [ apply po_open_exp; assumption | apply po_open_exp; assumption ]
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; [ rewrite Ft | rewrite Fr ]; reflexivity.
  - intros D G0 fs R Hf IH Hn Hnd E -> Hpo Hpo'. simpl in Hpo, Hpo'. simpl.
    apply T_Record; [ eapply IH; try reflexivity; assumption | | ].
    + rewrite rn_fields_no_meth. exact Hn.
    + rewrite rn_fields_labels. exact Hnd.
  - intros D G0 fs R Rt Hf IH Hm Hnd E -> Hpo Hpo'. simpl in Hpo, Hpo'. simpl.
    eapply T_Obj; [ eapply IH; try reflexivity; assumption | | ].
    + apply rn_meths_shared. exact Hm.
    + rewrite rn_fields_labels. exact Hnd.
  - (* T_Proj *) intros D G0 e1 l' T R H IH E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    pose proof (proj1 typing_uniq_mut _ _ _ _ H) as Hu.
    destruct Hpo as [He | Hpo].
    + (* a read of the outer name *)
      subst e1. cbn [rn_body]. rewrite (po_not_name p' (e_fvar_f p) (fun C => Hne (eq_sym C))). cbn [andb].
      destruct (proj1 typing_fvar_inv_gen _ _ _ _ H p eq_refl) as (s & T0 & Hb & Hi & Hte).
      assert (Hb0 : binds p sr (ctx_new E)) by (apply binds_app_3, binds_app_3, binds_app_2, binds_cons_2; reflexivity).
      rewrite (binds_unique _ _ _ _ _ Hb Hb0 Hu) in Hi.
      exact (use_outer D E T0 l' T R Hu Hi Hte).
    + destruct Hpo' as [He | Hpo'].
      * (* a read of the inner name *)
        subst e1.
        destruct (proj1 typing_fvar_inv_gen _ _ _ _ H p' eq_refl) as (s & T0 & Hb & Hi & Hte).
        assert (Hb0 : binds p' so (ctx_new E)) by (apply binds_app_3, binds_app_2, binds_cons_2; reflexivity).
        rewrite (binds_unique _ _ _ _ _ Hb Hb0 Hu) in Hi.
        destruct (use_inner D E T0 l' T R Hu Hi Hte) as [-> Hty].
        cbn [rn_body]. rewrite is_name_self. cbn [andb]. rewrite Nat.eqb_refl. cbn [andb]. exact Hty.
      * cbn [rn_body]. rewrite (po_not_name p' e1 Hpo'). cbn [andb]. simpl.
        eapply T_Proj. eapply IH; try reflexivity; assumption.
  - intros D G0 e T T' H IH Ht E -> Hpo Hpo'.
    eapply T_ConvD; [ eapply IH; try reflexivity; assumption | exact Ht ].
  - intros D G0 Hu E -> _ _. apply T_Unit. apply uniq_ctx_old; assumption.
  - intros D G0 q Hu E -> _ _. apply T_Str. apply uniq_ctx_old; assumption.
  - intros D G0 e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3 E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    destruct Hpo as (P1 & P2 & P3). destruct Hpo' as (Q1 & Q2 & Q3).
    simpl. eapply T_If; [ eapply IH1 | eapply IH2 | eapply IH3 ]; try reflexivity; assumption.
  - intros D G0 e A H IH Hsat E -> Hpo Hpo'. simpl in Hpo, Hpo'. simpl.
    eapply T_ToFloat; [ eapply IH; try reflexivity; assumption | exact Hsat ].
  - intros D G0 e1 o e2 A B R H1 IH1 H2 IH2 Hb E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    destruct Hpo as [P1 P2]. destruct Hpo' as [Q1 Q2].
    simpl. eapply T_Bin; [ eapply IH1 | eapply IH2 | exact Hb ]; try reflexivity; assumption.
  - intros D G0 e1 l' e2 P T R H1 IH1 H2 IH2 E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    destruct Hpo as [P1 P2]. destruct Hpo' as [Q1 Q2].
    simpl. eapply T_Spread; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - intros D G0 e1 l' e2 T R H1 IH1 Hl H2 IH2 E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    destruct Hpo as [P1 P2]. destruct Hpo' as [Q1 Q2].
    simpl. eapply T_SpreadL; [ eapply IH1 | exact Hl | eapply IH2 ]; try reflexivity; assumption.
  - intros D G0 e l' R0 T R H IH Hrm E -> Hpo Hpo'. simpl in Hpo, Hpo'. simpl.
    eapply T_Restrict; [ eapply IH; try reflexivity; assumption | exact Hrm ].
  - intros D G0 e B Hlc Hgd H IH E -> Hpo Hpo'. simpl in Hpo, Hpo'. simpl.
    eapply T_Fold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G0 e B Hlc Hgd H IH E -> Hpo Hpo'. simpl in Hpo, Hpo'. simpl.
    eapply T_Unfold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G0 w tg e Ts Hlt H IH E -> Hpo Hpo'. simpl in Hpo, Hpo'. simpl.
    eapply T_Con; [ exact Hlt | eapply IH; try reflexivity; assumption ].
  - (* T_Match *) intros L D G0 w Ts e ars T H IH Hwf Ha IHa Hd IHd E -> Hpo Hpo'.
    simpl in Hpo, Hpo'. destruct Hpo as [P1 P2]. destruct Hpo' as [Q1 Q2]. simpl.
    apply T_Match with (L := L `union` {{p}} `union` {{p'}}) (w := w) (Ts := Ts);
      [ | apply rn_arms_wf; exact Hwf | | ].
    + eapply IH; try reflexivity; assumption.
    + intros tg b Hf x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      rewrite rn_arms_find in Hf.
      destruct (arms_find tg ars) as [b0|] eqn:Hf0; simpl in Hf; [ | discriminate ].
      injection Hf as <-.
      rewrite <- rn_open_exp by exact Hxq.
      apply (IHa tg b0 Hf0 x Hxl ((x ~ sch_mono (tag_payload w Ts tg)) ++ E) eq_refl);
        [ apply po_open_exp; [ eapply po_arms_find; eassumption | exact Hxp ]
        | apply po_open_exp; [ eapply po_arms_find; eassumption | exact Hxq ] ].
    + intros e0 Hd0. rewrite rn_arms_default in Hd0.
      destruct (arms_default ars) as [b0|] eqn:Hd1; simpl in Hd0; [ | discriminate ].
      injection Hd0 as <-.
      apply (IHd b0 eq_refl E eq_refl); eapply po_arms_default; eassumption.
  - intros D G0 Hu E -> _ _. apply FT_nil. apply uniq_ctx_old; assumption.
  - intros D G0 l' e T fs R H IH Hf IHf E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    destruct Hpo as [P1 P2]. destruct Hpo' as [Q1 Q2]. simpl.
    eapply FT_cons; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
  - intros D G0 l' e T fs R H IH Hf IHf E -> Hpo Hpo'. simpl in Hpo, Hpo'.
    destruct Hpo as [P1 P2]. destruct Hpo' as [Q1 Q2]. simpl.
    eapply FT_meth; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
Qed.

End Unrename.
