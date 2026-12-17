(* The body of a split group, typed through the rename (phase 8, group
   placement).  The body of `letrec (A ++ [l: m] ++ B) in e` reads the group
   `p` only by projection, at a scheme that generalizes the whole row.  An
   instance of that scheme restricts to an instance of the scheme for the row
   without `l` and to one for the row `[l: Tx]`, so each projection `p.l'` has
   a projection of the outer name (for `l' <> l`) or of the inner name (for `l`)
   at the same instance (`typing_rename`). *)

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

(* ---- what a variable's type can be ---- *)

Lemma typing_fvar_inv_gen :
  (forall D G e T, typing D G e T -> forall x, e = e_fvar_f x ->
     exists s T1, binds x s G /\ inst D T1 s /\ teqD D T1 T) /\
  (forall D G fs R, field_typing D G fs R -> True).
Proof.
  apply typing_field_mutind; try (intros; discriminate); try (intros; exact I).
  - intros D G x s T Hu Hb Hi y Hxy. injection Hxy as <-.
    exists s, T. split; [ exact Hb | split; [ exact Hi | apply teqD_refl ] ].
  - intros D G e T T' H IH Ht y Hxy.
    destruct (IH y Hxy) as (s & T1 & Hb & Hi & Hte).
    exists s, T1. split; [ exact Hb | split; [ exact Hi | eapply teqD_trans; eassumption ] ].
Qed.

(* ---- substitution on a row that is a plain run of fields ---- *)

Lemma chain_ap_row : forall st sr R, chain_restrict R -> chain_restrict (ap_row st sr R).
Proof. induction R as [| rv |l T R IH| ma mP mT mR mIH]; intros H; simpl in *; try contradiction; auto. Qed.

Lemma ap_row_app : forall st sr RA RB, chain_restrict RA ->
  ap_row st sr (row_app RA RB) = row_app (ap_row st sr RA) (ap_row st sr RB).
Proof.
  induction RA as [| rv |l T RA IH| ma mP mT mR mIH]; intros RB H; simpl in H; try contradiction.
  - reflexivity.
  - simpl. f_equal. apply IH. exact H.
Qed.

Lemma row_get_app_hit : forall RA l Tx RB, chain_restrict RA -> row_get l RA = None ->
  row_get l (row_app RA (row_Ext l Tx RB)) = Some Tx.
Proof.
  induction RA as [| rv |a Ta RA IH| ma mP mT mR mIH]; intros l Tx RB H Hn; simpl in H, Hn; try contradiction.
  - simpl. rewrite Nat.eqb_refl. reflexivity.
  - simpl. destruct (Nat.eqb l a); [ discriminate | apply IH; assumption ].
Qed.

Lemma teqD_row_hit : forall D RA l Tx RB T R,
  chain_restrict RA -> chain_restrict RB -> row_get l RA = None ->
  teqD D (typ_Record (row_app RA (row_Ext l Tx RB))) (typ_Record (row_Ext l T R)) -> teqD D Tx T.
Proof.
  intros D RA l Tx RB T R HA HB Hnone Ht.
  assert (HchF : chain_restrict (row_app RA (row_Ext l Tx RB)))
    by (apply chain_app_restrict; [ exact HA | simpl; exact HB ]).
  unfold teqD in Ht. cbn [nfT] in Ht.
  destruct (teq_Record_inv _ _ Ht) as (R2 & Heq & Hreq). injection Heq as <-.
  try rewrite nfR_ext in Hreq.
  pose proof (req_pi _ _ Hreq l) as Hpi. rewrite pi_head in Hpi.
  inversion Hpi as [|T1 T2 L1 L2 Hteq HF E1 E2]; subst.
  assert (Hg : row_get l (row_app RA (row_Ext l Tx RB)) = Some Tx)
    by (apply row_get_app_hit; assumption).
  assert (Hg' : row_get l (nfR D (row_app RA (row_Ext l Tx RB))) = Some (nfT D Tx))
    by (rewrite row_get_nfR by exact HchF; rewrite Hg; reflexivity).
  destruct (pi_get _ _ _ Hg') as (rest & Hpr).
  rewrite Hpr in E1. injection E1 as H1 _. subst T1.
  exact Hteq.
Qed.

(* ---- an instance of a scheme restricts to one of a part of its body ---- *)

Lemma ftv_gen_sub : forall G T k rk, ftv_sch (gen G T k rk) [<=] ftv_ctx G.
Proof. intros. unfold ftv_sch, gen. simpl. fsetdec. Qed.

Lemma frv_gen_sub : forall G T k rk, frv_sch (gen G T k rk) [<=] frv_ctx G.
Proof. intros. unfold frv_sch, gen. simpl. fsetdec. Qed.

Lemma inst_gen_sub : forall D G Tf To k rk T0,
  ftv_typ To [<=] ftv_typ Tf -> frv_typ To [<=] frv_typ Tf ->
  inst D T0 (gen G Tf k rk) ->
  exists st sr, T0 = ap_typ st sr Tf /\ inst D (ap_typ st sr To) (gen G To k rk).
Proof.
  intros D G Tf To k rk T0 Hft Hfr (st & sr & Ht & Hr & Heq & Hk & Hkr & Hl).
  exists st, sr. split; [ exact Heq | ].
  unfold gen in Ht, Hr, Hk, Hkr. simpl in Ht, Hr, Hk, Hkr.
  exists (fun a => if AtomSetImpl.mem a (AtomSetImpl.diff (ftv_typ To) (ftv_ctx G)) then st a else typ_Var a),
         (fun r => if AtomSetImpl.mem r (AtomSetImpl.diff (frv_typ To) (frv_ctx G)) then sr r else row_Var r).
  unfold gen. cbn [s_tq s_rq s_body s_sk s_rk].
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros a Ha. apply AtomSetFacts.not_mem_iff in Ha. rewrite Ha. reflexivity.
  - intros r Hr'. apply AtomSetFacts.not_mem_iff in Hr'. rewrite Hr'. reflexivity.
  - apply ap_typ_ext.
    + intros a Ha.
      destruct (AtomSetImpl.mem a (AtomSetImpl.diff (ftv_typ To) (ftv_ctx G))) eqn:Em.
      * reflexivity.
      * apply AtomSetFacts.not_mem_iff in Em. apply Ht. clear -Em Ha. fsetdec.
    + intros r Hr'.
      destruct (AtomSetImpl.mem r (AtomSetImpl.diff (frv_typ To) (frv_ctx G))) eqn:Em.
      * reflexivity.
      * apply AtomSetFacts.not_mem_iff in Em. apply Hr. clear -Em Hr'. fsetdec.
  - intros a Ha. pose proof Ha as Ha'. apply AtomSetFacts.mem_iff in Ha. rewrite Ha. apply Hk.
    clear -Ha' Hft. apply AtomSetImpl.diff_3; [ apply Hft; apply (AtomSetImpl.diff_1 Ha') | apply (AtomSetImpl.diff_2 Ha') ].
  - intros r Hr'. pose proof Hr' as Hr''. apply AtomSetFacts.mem_iff in Hr'. rewrite Hr'. apply Hkr.
    clear -Hr'' Hfr. apply AtomSetImpl.diff_3; [ apply Hfr; apply (AtomSetImpl.diff_1 Hr'') | apply (AtomSetImpl.diff_2 Hr'') ].
  - split; intros a.
    + destruct (AtomSetImpl.mem a _); [ exact (proj1 Hl a) | exact I ].
    + destruct (AtomSetImpl.mem a _); [ exact (proj2 Hl a) | exact I ].
Qed.

Lemma row_get_ap : forall st sr l R, chain_restrict R ->
  row_get l (ap_row st sr R) = option_map (ap_typ st sr) (row_get l R).
Proof.
  intros st sr l. induction R as [| rv |a Ta R IH| ma mP mT mR mIH]; intros H; simpl in H; try contradiction.
  - reflexivity.
  - simpl. destruct (Nat.eqb l a); [ reflexivity | apply IH; exact H ].
Qed.

Lemma teqD_rec_one : forall D l T1 T2,
  teqD D T1 T2 -> teqD D (typ_Record (row_Ext l T1 row_Empty)) (typ_Record (row_Ext l T2 row_Empty)).
Proof.
  intros D l T1 T2 H. unfold teqD in *. cbn [nfT]. rewrite !nfR_ext. apply teq_rec.
  apply req_head; [ exact H | apply req_refl_ott_lemmas ].
Qed.

Lemma po_not_name : forall p e, po_exp p e -> is_name p e = false.
Proof.
  intros p e H. destruct e; try reflexivity. simpl in H |- *.
  match goal with |- context [if ?c then _ else _] => destruct c end; [ congruence | reflexivity ].
Qed.

Section Rename.

Variables (p p' : var) (l : label) (G : ctx) (RA : row) (Tx : typ) (RB : row)
          (k : sort_fn) (rk : rkind_fn).

Local Notation sf := (gen G (typ_Record (row_app RA (row_Ext l Tx RB))) k rk).
Local Notation sr := (gen G (typ_Record (row_app RA RB)) k rk).
Local Notation so := (gen G (typ_Record (row_Ext l Tx row_Empty)) k rk).
Local Notation ctx_old E := (E ++ (p ~ sf) ++ G).
Local Notation ctx_new E := (E ++ (p' ~ so) ++ (p ~ sr) ++ G).

Lemma ftv_ctx_new : forall E, ftv_ctx (ctx_new E) [=] ftv_ctx (ctx_old E).
Proof.
  intros E. rewrite !ftv_ctx_app. simpl.
  pose proof (ftv_gen_sub G (typ_Record (row_app RA (row_Ext l Tx RB))) k rk) as H1.
  pose proof (ftv_gen_sub G (typ_Record (row_app RA RB)) k rk) as H2.
  pose proof (ftv_gen_sub G (typ_Record (row_Ext l Tx row_Empty)) k rk) as H3.
  fsetdec.
Qed.

Lemma frv_ctx_new : forall E, frv_ctx (ctx_new E) [=] frv_ctx (ctx_old E).
Proof.
  intros E. rewrite !frv_ctx_app. simpl.
  pose proof (frv_gen_sub G (typ_Record (row_app RA (row_Ext l Tx RB))) k rk) as H1.
  pose proof (frv_gen_sub G (typ_Record (row_app RA RB)) k rk) as H2.
  pose proof (frv_gen_sub G (typ_Record (row_Ext l Tx row_Empty)) k rk) as H3.
  fsetdec.
Qed.

Lemma uniq_ctx_new : forall E, uniq (ctx_old E) -> p' `notin` dom (ctx_old E) -> uniq (ctx_new E).
Proof. intros E Hu Hq. solve_uniq. Qed.

Lemma binds_ctx_new : forall E x s, binds x s (ctx_old E) -> x <> p -> binds x s (ctx_new E).
Proof.
  intros E x s Hb Hne. apply binds_app_iff in Hb as [Hb | Hb]; [ apply binds_app_2; exact Hb | apply binds_app_3 ].
  apply binds_app_iff in Hb as [Hb | Hb].
  - apply binds_cons_1 in Hb as [[? ?] | Hb]; [ congruence | inversion Hb ].
  - apply binds_app_3. apply binds_app_3. exact Hb.
Qed.

Lemma typing_rename_mut :
  chain_restrict RA -> chain_restrict RB -> row_get l RA = None ->
  (forall D G0 e T, typing D G0 e T -> forall E, G0 = ctx_old E ->
     p' `notin` dom G0 -> po_exp p e -> typing D (ctx_new E) (rn_body p p' l e) T) /\
  (forall D G0 fs R, field_typing D G0 fs R -> forall E, G0 = ctx_old E ->
     p' `notin` dom G0 -> po_fields p fs -> field_typing D (ctx_new E) (rn_fields p p' l fs) R).
Proof.
  intros HA HB Hnone.
  assert (Fot : ftv_typ (typ_Record (row_Ext l Tx row_Empty)) [<=]
                ftv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
    by (simpl; rewrite (ftv_row_app_ins RA l Tx RB HA); fsetdec).
  assert (For : frv_typ (typ_Record (row_Ext l Tx row_Empty)) [<=]
                frv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
    by (simpl; rewrite (frv_row_app_ins RA l Tx RB HA); fsetdec).
  assert (Frt : ftv_typ (typ_Record (row_app RA RB)) [<=]
                ftv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
    by (simpl; rewrite (ftv_row_app_ins RA l Tx RB HA); fsetdec).
  assert (Frr : frv_typ (typ_Record (row_app RA RB)) [<=]
                frv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
    by (simpl; rewrite (frv_row_app_ins RA l Tx RB HA); fsetdec).
  apply typing_field_mutind.
  - (* T_Var *) intros D G0 x s T Hu Hb Hi E -> Hq Hpo. simpl in Hpo.
    apply T_Var with (s := s); [ apply uniq_ctx_new; assumption | | exact Hi ].
    apply binds_ctx_new; assumption.
  - intros D G0 n T Hu Hsat E -> Hq _. apply T_Num; [ apply uniq_ctx_new; assumption | exact Hsat ].
  - intros D G0 d Hu E -> Hq _. apply T_Dec. apply uniq_ctx_new; assumption.
  - intros D G0 Hu E -> Hq _. apply T_True. apply uniq_ctx_new; assumption.
  - intros D G0 Hu E -> Hq _. apply T_False. apply uniq_ctx_new; assumption.
  - (* T_Abs *) intros L D G0 e T1 T2 Hty IH E -> Hq Hpo. simpl in Hpo.
    simpl. apply T_Abs with (L := L `union` {{p}} `union` {{p'}}). intros x Hx.
    destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
    rewrite <- rn_open_exp by exact Hxp.
    apply (IH x Hxl ((x ~ sch_mono T1) ++ E) eq_refl);
      [ apply notin_dom_cons; [ auto | exact Hq ] | apply po_open_exp; assumption ].
  - intros D G0 e1 e2 T1 T2 H1 IH1 H2 IH2 E -> Hq Hpo. simpl in Hpo. destruct Hpo as [P1 P2].
    simpl. eapply T_App; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - (* T_Let *) intros L D G0 e1 e2 T1 T2 k0 rk0 Tm Hgv Hlp H1 IH1 H2 IH2 E -> Hq Hpo.
    simpl in Hpo. destruct Hpo as [P1 P2].
    pose proof (ftv_ctx_new E) as Ft. pose proof (frv_ctx_new E) as Fr.
    assert (HV : AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (ctx_old E)))
                 [=] AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (ctx_new E))))
      by (rewrite !ftv_pin_ctx, Ft; reflexivity).
    assert (HW : AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (ctx_old E)))
                 [=] AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (ctx_new E))))
      by (rewrite !frv_pin_ctx, Fr; reflexivity).
    simpl. apply T_Let with (L := L `union` {{p}} `union` {{p'}}) (T1 := T1) (Tm := Tm) (k := k0) (rk := rk0);
      [ rewrite rn_is_gen; exact Hgv | | | ].
    + unfold lit_pinned in *. rewrite rn_let_open. intros Hc a Ha. apply (Hlp Hc a). apply HV. exact Ha.
    + eapply typing_pw; [ eapply IH1; try reflexivity; assumption | ].
      apply denv_eq_ext_drop; assumption.
    + intros x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      rewrite <- rn_open_exp by exact Hxp.
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 x Hxl ((x ~ gen (pin_ctx Tm (ctx_old E)) T1 k0 rk0) ++ E) eq_refl);
          [ apply notin_dom_cons; [ auto | exact Hq ] | apply po_open_exp; assumption ]
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; [ rewrite !ftv_pin_ctx, Ft | rewrite !frv_pin_ctx, Fr ]; reflexivity.
  - intros L D G0 e1 e2 T1 T2 H1 IH1 H2 IH2 E -> Hq Hpo. simpl in Hpo. destruct Hpo as [P1 P2].
    simpl. apply T_LetMono with (L := L `union` {{p}} `union` {{p'}}) (T1 := T1).
    + eapply IH1; try reflexivity; assumption.
    + intros x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      rewrite <- rn_open_exp by exact Hxp.
      apply (IH2 x Hxl ((x ~ sch_mono T1) ++ E) eq_refl);
        [ apply notin_dom_cons; [ auto | exact Hq ] | apply po_open_exp; assumption ].
  - (* T_Letrec *) intros L D G0 fs e2 R T k0 rk0 Hfg H1 IH1 H2 IH2 E -> Hq Hpo.
    simpl in Hpo. destruct Hpo as [P1 P2].
    pose proof (ftv_ctx_new E) as Ft. pose proof (frv_ctx_new E) as Fr.
    simpl. apply T_Letrec with (L := L `union` {{p}} `union` {{p'}}) (R := R) (k := k0) (rk := rk0);
      [ apply rn_fn_group; exact Hfg | | ].
    + intros q Hq'. destruct (notin3 _ _ _ _ Hq') as (Hxl & Hxp & Hxq).
      rewrite <- rn_open_fields by exact Hxp.
      eapply field_typing_pw.
      * apply (IH1 q Hxl ((q ~ sch_mono (typ_Record R)) ++ E) eq_refl);
          [ apply notin_dom_cons; [ auto | exact Hq ] | apply po_open_fields; assumption ].
      * apply denv_eq_ext_drop; rewrite ?Ft, ?Fr; reflexivity.
    + intros q Hq'. destruct (notin3 _ _ _ _ Hq') as (Hxl & Hxp & Hxq).
      rewrite <- rn_open_exp by exact Hxp.
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 q Hxl ((q ~ gen (ctx_old E) (typ_Record R) k0 rk0) ++ E) eq_refl);
          [ apply notin_dom_cons; [ auto | exact Hq ] | apply po_open_exp; assumption ]
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; [ rewrite Ft | rewrite Fr ]; reflexivity.
  - intros D G0 fs R Hf IH Hn Hnd E -> Hq Hpo. simpl in Hpo. simpl.
    apply T_Record; [ eapply IH; try reflexivity; assumption | | ].
    + rewrite rn_fields_no_meth. exact Hn.
    + rewrite rn_fields_labels. exact Hnd.
  - intros D G0 fs R Rt Hf IH Hm Hnd E -> Hq Hpo. simpl in Hpo. simpl.
    eapply T_Obj; [ eapply IH; try reflexivity; assumption | | ].
    + apply rn_meths_shared. exact Hm.
    + rewrite rn_fields_labels. exact Hnd.
  - (* T_Proj *) intros D G0 e l' T R H IH E -> Hq Hpo. simpl in Hpo.
    destruct Hpo as [-> | Hpo].
    + pose proof (proj1 typing_uniq_mut _ _ _ _ H) as Hu.
      destruct (proj1 typing_fvar_inv_gen _ _ _ _ H p eq_refl) as (s & T1 & Hb & Hi & Hte).
      assert (Hb0 : binds p sf (ctx_old E)) by (apply binds_app_3, binds_app_2, binds_cons_2; reflexivity).
      pose proof (binds_unique _ _ _ _ _ Hb Hb0 Hu) as Hs. subst s.
      cbn [rn_body]. rewrite is_name_self. cbn [andb].
      destruct (Nat.eq_dec l' l) as [-> | Hne].
      * (* the removed label is read from the inner name *)
        rewrite Nat.eqb_refl. cbn [andb].
        destruct (inst_gen_sub D G _ _ k rk T1 Fot For Hi) as (st & sr' & HT1 & Hio).
        simpl in HT1. rewrite (ap_row_app st sr' RA (row_Ext l Tx RB) HA) in HT1. simpl in HT1.
        subst T1.
        assert (Hnone' : row_get l (ap_row st sr' RA) = None)
          by (rewrite row_get_ap by exact HA; rewrite Hnone; reflexivity).
        pose proof (teqD_row_hit D _ l _ _ T R (chain_ap_row st sr' _ HA) (chain_ap_row st sr' _ HB) Hnone' Hte) as Hx.
        eapply T_Proj with (R := row_Empty). eapply T_ConvD; [ | apply teqD_rec_one; exact Hx ].
        apply T_Var with (s := so); [ apply uniq_ctx_new; assumption | | exact Hio ].
        apply binds_app_3, binds_app_2, binds_cons_2; reflexivity.
      * (* any other label is read from the outer name, now at the smaller row *)
        rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn [andb]. cbn [rn_body].
        destruct (inst_gen_sub D G _ _ k rk T1 Frt Frr Hi) as (st & sr' & HT1 & Hio).
        simpl in HT1, Hio. rewrite (ap_row_app st sr' RA (row_Ext l Tx RB) HA) in HT1.
        rewrite (ap_row_app st sr' RA RB HA) in Hio. simpl in HT1. subst T1.
        destruct (teqD_rows_apart D _ l _ _ l' T R (chain_ap_row st sr' _ HA) (chain_ap_row st sr' _ HB) Hne Hte)
          as (R' & Hr').
        eapply T_Proj. eapply T_ConvD; [ | exact Hr' ].
        apply T_Var with (s := sr); [ apply uniq_ctx_new; assumption | | exact Hio ].
        apply binds_app_3, binds_app_3, binds_app_2, binds_cons_2; reflexivity.
    + cbn [rn_body]. rewrite (po_not_name _ _ Hpo). simpl.
      eapply T_Proj. eapply IH; try reflexivity; assumption.
  - intros D G0 e T T' H IH Ht E -> Hq Hpo.
    eapply T_ConvD; [ eapply IH; try reflexivity; assumption | exact Ht ].
  - intros D G0 Hu E -> Hq _. apply T_Unit. apply uniq_ctx_new; assumption.
  - intros D G0 q Hu E -> Hq _. apply T_Str. apply uniq_ctx_new; assumption.
  - intros D G0 e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3 E -> Hq Hpo. simpl in Hpo. destruct Hpo as (P1 & P2 & P3).
    simpl. eapply T_If; [ eapply IH1 | eapply IH2 | eapply IH3 ]; try reflexivity; assumption.
  - intros D G0 e A H IH Hsat E -> Hq Hpo. simpl in Hpo. simpl.
    eapply T_ToFloat; [ eapply IH; try reflexivity; assumption | exact Hsat ].
  - intros D G0 e1 o e2 A B R H1 IH1 H2 IH2 Hb E -> Hq Hpo. simpl in Hpo. destruct Hpo as [P1 P2].
    simpl. eapply T_Bin; [ eapply IH1 | eapply IH2 | exact Hb ]; try reflexivity; assumption.
  - intros D G0 e1 l' e2 P T R H1 IH1 H2 IH2 E -> Hq Hpo. simpl in Hpo. destruct Hpo as [P1 P2].
    simpl. eapply T_Spread; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - intros D G0 e1 l' e2 T R H1 IH1 Hl H2 IH2 E -> Hq Hpo. simpl in Hpo. destruct Hpo as [P1 P2].
    simpl. eapply T_SpreadL; [ eapply IH1 | exact Hl | eapply IH2 ]; try reflexivity; assumption.
  - intros D G0 e l' R0 T R H IH Hrm E -> Hq Hpo. simpl in Hpo. simpl.
    eapply T_Restrict; [ eapply IH; try reflexivity; assumption | exact Hrm ].
  - intros D G0 e B Hlc Hgd H IH E -> Hq Hpo. simpl in Hpo. simpl.
    eapply T_Fold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G0 e B Hlc Hgd H IH E -> Hq Hpo. simpl in Hpo. simpl.
    eapply T_Unfold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G0 w tg e Ts Hlt H IH E -> Hq Hpo. simpl in Hpo. simpl.
    eapply T_Con; [ exact Hlt | eapply IH; try reflexivity; assumption ].
  - (* T_Match *) intros L D G0 w Ts e ars T H IH Hwf Ha IHa Hd IHd E -> Hq Hpo.
    simpl in Hpo. destruct Hpo as [P1 P2]. simpl.
    apply T_Match with (L := L `union` {{p}} `union` {{p'}}) (w := w) (Ts := Ts);
      [ | apply rn_arms_wf; exact Hwf | | ].
    + eapply IH; try reflexivity; assumption.
    + intros tg b Hf x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      rewrite rn_arms_find in Hf.
      destruct (arms_find tg ars) as [b0|] eqn:Hf0; simpl in Hf; [ | discriminate ].
      injection Hf as <-.
      rewrite <- rn_open_exp by exact Hxp.
      apply (IHa tg b0 Hf0 x Hxl ((x ~ sch_mono (tag_payload w Ts tg)) ++ E) eq_refl);
        [ apply notin_dom_cons; [ auto | exact Hq ]
        | apply po_open_exp; [ eapply po_arms_find; eassumption | exact Hxp ] ].
    + intros e0 Hd0. rewrite rn_arms_default in Hd0.
      destruct (arms_default ars) as [b0|] eqn:Hd1; simpl in Hd0; [ | discriminate ].
      injection Hd0 as <-.
      apply (IHd b0 eq_refl E eq_refl Hq). eapply po_arms_default; eassumption.
  - intros D G0 Hu E -> Hq _. apply FT_nil. apply uniq_ctx_new; assumption.
  - intros D G0 l' e T fs R H IH Hf IHf E -> Hq Hpo. simpl in Hpo. destruct Hpo as [P1 P2]. simpl.
    eapply FT_cons; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
  - intros D G0 l' e T fs R H IH Hf IHf E -> Hq Hpo. simpl in Hpo. destruct Hpo as [P1 P2]. simpl.
    eapply FT_meth; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
Qed.

End Rename.
