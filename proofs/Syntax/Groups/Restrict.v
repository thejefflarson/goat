(* Splitting a member off a recursive group, the members that stay (phase 8,
   group placement).  Taking the member `m` out of `letrec (A ++ [m] ++ B)`
   changes what the others see in two places, both settled here.

   The group's name is read by projection, so the members `A ++ B` type under
   the record without `m`'s label as well as under the whole one
   (`group_restrict`).  A binding whose type loses a field also loses the
   free variables only that field mentioned, which `let` and `letrec` inside a
   member generalize over; the proof keeps the set of free variables fixed by
   binding the removed field's type under a fresh name, then drops that name
   (`typing_restrict_mut`).

   The members were typed in the environment the whole row extends; each is
   retyped in the environment of its own row by a substitution of `Float` and
   the empty row for the variables only the other fields mention
   (`typing_own_row`), which respects the sorts the whole group chose because
   `Float` satisfies every sort and the empty row every kind.  The two meet in
   `group_split_premises`. *)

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
Require Import Goat.Calculus.SubstHM.
Require Import Goat.Completeness.Core.InstanceOrder.
Require Import Goat.Syntax.Groups.Split.

(* ---- a name read only through the projections of its other labels ---- *)

Fixpoint pu_exp (p : var) (l : label) (e : exp) {struct e} : Prop :=
  match e with
  | e_fvar_f x => x <> p
  | e_abs e1 => pu_exp p l e1
  | e_app e1 e2 => pu_exp p l e1 /\ pu_exp p l e2
  | e_let e1 e2 => pu_exp p l e1 /\ pu_exp p l e2
  | e_letrec fs e2 => pu_fields p l fs /\ pu_exp p l e2
  | e_rec fs => pu_fields p l fs
  | e_proj e1 l' => (e1 = e_fvar_f p /\ l' <> l) \/ pu_exp p l e1
  | e_ite e1 e2 e3 => pu_exp p l e1 /\ pu_exp p l e2 /\ pu_exp p l e3
  | e_bin e1 _ e2 => pu_exp p l e1 /\ pu_exp p l e2
  | e_tofloat e1 => pu_exp p l e1
  | e_con _ _ e1 => pu_exp p l e1
  | e_match _ e1 ars => pu_exp p l e1 /\ pu_arms p l ars
  | e_spread e1 _ e2 => pu_exp p l e1 /\ pu_exp p l e2
  | e_restrict e1 _ => pu_exp p l e1
  | e_fold e1 => pu_exp p l e1
  | e_unfold e1 => pu_exp p l e1
  | _ => True
  end
with pu_fields (p : var) (l : label) (fs : fields) {struct fs} : Prop :=
  match fs with
  | fs_nil => True
  | fs_cons _ e fs' => pu_exp p l e /\ pu_fields p l fs'
  | fs_meth _ e fs' => pu_exp p l e /\ pu_fields p l fs'
  end
with pu_arms (p : var) (l : label) (ars : arms) {struct ars} : Prop :=
  match ars with
  | arms_nil => True
  | arms_else e => pu_exp p l e
  | arms_cons _ e ars' => pu_exp p l e /\ pu_arms p l ars'
  end.

Lemma pu_open_mut : forall p l x, x <> p ->
  (forall e k, pu_exp p l e -> pu_exp p l (open_exp_wrt_exp_rec k (e_fvar_f x) e)) /\
  (forall fs k, pu_fields p l fs -> pu_fields p l (open_fields_wrt_exp_rec k (e_fvar_f x) fs)) /\
  (forall ars k, pu_arms p l ars -> pu_arms p l (open_arms_wrt_exp_rec k (e_fvar_f x) ars)).
Proof.
  intros p l x Hx. apply exp_fields_mutind;
    try (intros; simpl in *; repeat match goal with H : _ /\ _ |- _ => destruct H end;
         repeat split; eauto; fail).
  - intros i k _. cbn [open_exp_wrt_exp_rec].
    destruct (lt_eq_lt_dec i k) as [[?|?]|?]; simpl; auto.
  - intros e0 IH l0 k H. simpl in H |- *.
    destruct H as [[-> Hne] | H]; [ left; split; [ reflexivity | exact Hne ] | right; apply IH; exact H ].
Qed.

Lemma pu_open_exp : forall p l x e,
  pu_exp p l e -> x <> p -> pu_exp p l (open_exp_wrt_exp e (e_fvar_f x)).
Proof. intros p l x e H Hx. exact (proj1 (pu_open_mut p l x Hx) e 0 H). Qed.

Lemma pu_open_fields : forall p l x fs,
  pu_fields p l fs -> x <> p -> pu_fields p l (open_fields_wrt_exp fs (e_fvar_f x)).
Proof. intros p l x fs H Hx. exact (proj1 (proj2 (pu_open_mut p l x Hx)) fs 0 H). Qed.

Lemma pu_arms_find : forall p l ars tg body,
  pu_arms p l ars -> arms_find tg ars = Some body -> pu_exp p l body.
Proof.
  induction ars as [|e|tg0 e ars IH]; intros tg body H Hf; simpl in Hf.
  - discriminate.
  - discriminate.
  - destruct H as [H1 H2]. destruct (Nat.eqb tg tg0).
    + injection Hf as <-. exact H1.
    + eapply IH; eassumption.
Qed.

Lemma pu_arms_default : forall p l ars e0,
  pu_arms p l ars -> arms_default ars = Some e0 -> pu_exp p l e0.
Proof.
  induction ars as [|e|tg0 e ars IH]; intros e0 H Hd; simpl in Hd.
  - discriminate.
  - injection Hd as <-. exact H.
  - destruct H as [H1 H2]. eapply IH; eassumption.
Qed.

(* ---- rows that are a plain run of fields ---- *)

Fixpoint chain_restrict (R : row) : Prop :=
  match R with
  | row_Empty => True
  | row_Ext _ _ R' => chain_restrict R'
  | _ => False
  end.

Fixpoint row_get (l : label) (R : row) : option typ :=
  match R with
  | row_Ext l' T R' => if Nat.eqb l l' then Some T else row_get l R'
  | _ => None
  end.

Fixpoint row_del (l : label) (R : row) : row :=
  match R with
  | row_Ext l' T R' => if Nat.eqb l l' then R' else row_Ext l' T (row_del l R')
  | _ => R
  end.

Lemma chain_app_restrict : forall RA RB, chain_restrict RA -> chain_restrict RB -> chain_restrict (row_app RA RB).
Proof.
  induction RA as [| rv |l T RA IH| ma mP mT mR mIH]; intros RB HA HB; simpl in *; try contradiction; auto.
Qed.

Lemma field_typing_chain : forall fs D G R, field_typing D G fs R -> chain_restrict R.
Proof.
  induction fs as [|l e fs IH|l e fs IH]; intros D G R H; inversion H; subst; simpl; eauto.
Qed.

Lemma nfR_chain : forall D R, chain_restrict R -> chain_restrict (nfR D R).
Proof. induction R as [| rv |l T R IH| ma mP mT mR mIH]; intros H; simpl in *; try contradiction; auto. Qed.

Lemma row_get_nfR : forall D l R, chain_restrict R ->
  row_get l (nfR D R) = option_map (nfT D) (row_get l R).
Proof.
  intros D l. induction R as [| rv |l' T R IH| ma mP mT mR mIH]; intros H; simpl in H; try contradiction.
  - reflexivity.
  - rewrite nfR_ext. simpl. destruct (Nat.eqb l l'); [ reflexivity | apply IH; exact H ].
Qed.

Lemma row_del_nfR : forall D l R, chain_restrict R -> row_del l (nfR D R) = nfR D (row_del l R).
Proof.
  intros D l. induction R as [| rv |l' T R IH| ma mP mT mR mIH]; intros H; simpl in H; try contradiction.
  - reflexivity.
  - rewrite nfR_ext. simpl. destruct (Nat.eqb l l'); [ reflexivity | ].
    rewrite nfR_ext. simpl. f_equal. apply IH; exact H.
Qed.

Lemma req_front : forall l R T0, chain_restrict R -> row_get l R = Some T0 ->
  req R (row_Ext l T0 (row_del l R)).
Proof.
  intros l. induction R as [| rv |a Ta R IH| ma mP mT mR mIH]; intros T0 H Hg; simpl in H, Hg; try contradiction.
  - discriminate.
  - simpl. destruct (Nat.eqb l a) eqn:E.
    + injection Hg as <-. apply Nat.eqb_eq in E. subst a. apply req_refl_ott_lemmas.
    + apply Nat.eqb_neq in E.
      eapply req_trans.
      * apply req_head; [ apply teq_refl_ott_lemmas | apply (IH T0 H Hg) ].
      * apply req_swap. congruence.
Qed.

Lemma pi_get : forall l R T0, row_get l R = Some T0 -> exists rest, pi l R = T0 :: rest.
Proof.
  intros l. induction R as [| rv |a Ta R IH| ma mP mT mR mIH]; intros T0 Hg; simpl in Hg; try discriminate.
  simpl. destruct (Nat.eqb l a).
  - injection Hg as <-. eauto.
  - apply IH; exact Hg.
Qed.

Lemma pi_none : forall l R, chain_restrict R -> row_get l R = None -> pi l R = nil.
Proof.
  intros l. induction R as [| rv |a Ta R IH| ma mP mT mR mIH]; intros H Hg; simpl in H, Hg; try contradiction.
  - reflexivity.
  - simpl. destruct (Nat.eqb l a); [ discriminate | apply IH; assumption ].
Qed.

Lemma row_get_app_apart : forall RA l' l Tx RB, l' <> l ->
  row_get l' (row_app RA (row_Ext l Tx RB)) = row_get l' (row_app RA RB).
Proof.
  induction RA as [| rv |a Ta RA IH| ma mP mT mR mIH]; intros l' l Tx RB Hne; simpl; auto.
  - destruct (Nat.eqb l' l) eqn:E; [ apply Nat.eqb_eq in E; congruence | reflexivity ].
  - destruct (Nat.eqb l' a); [ reflexivity | apply IH; exact Hne ].
Qed.

Lemma ftv_row_app_ins : forall RA l Tx RB, chain_restrict RA ->
  ftv_row (row_app RA (row_Ext l Tx RB)) [=] ftv_row (row_app RA RB) `union` ftv_typ Tx.
Proof.
  induction RA as [| rv |a Ta RA IH| ma mP mT mR mIH]; intros l Tx RB H; simpl in H; try contradiction.
  - simpl. fsetdec.
  - simpl. specialize (IH l Tx RB H). fsetdec.
Qed.

Lemma frv_row_app_ins : forall RA l Tx RB, chain_restrict RA ->
  frv_row (row_app RA (row_Ext l Tx RB)) [=] frv_row (row_app RA RB) `union` frv_typ Tx.
Proof.
  induction RA as [| rv |a Ta RA IH| ma mP mT mR mIH]; intros l Tx RB H; simpl in H; try contradiction.
  - simpl. fsetdec.
  - simpl. specialize (IH l Tx RB H). fsetdec.
Qed.

(* ---- what a variable's type can be ---- *)

Lemma typing_fvar_inv_mut :
  (forall D G e T, typing D G e T -> forall x Tb, e = e_fvar_f x -> binds x (sch_mono Tb) G ->
     teqD D Tb T) /\
  (forall D G fs R, field_typing D G fs R -> True).
Proof.
  apply typing_field_mutind; try (intros; discriminate); try (intros; exact I).
  - intros D G x s T Hu Hb Hi y Tb Hxy Hb'. injection Hxy as <-.
    pose proof (binds_unique _ _ _ _ _ Hb Hb' Hu) as Hs. subst s.
    apply inst_mono_eq in Hi. subst T. unfold teqD. apply teq_refl_ott_lemmas.
  - intros D G e T T' H IH Ht y Tb Hxy Hb.
    unfold teqD in *. eapply teq_trans; [ eapply IH; eassumption | exact Ht ].
Qed.

(* ---- the rows of a record and of the record without one label ---- *)

Lemma teqD_rows_apart : forall D RA l Tx RB l' T R,
  chain_restrict RA -> chain_restrict RB -> l' <> l ->
  teqD D (typ_Record (row_app RA (row_Ext l Tx RB))) (typ_Record (row_Ext l' T R)) ->
  exists R', teqD D (typ_Record (row_app RA RB)) (typ_Record (row_Ext l' T R')).
Proof.
  intros D RA l Tx RB l' T R HA HB Hne Ht.
  assert (HchF : chain_restrict (row_app RA (row_Ext l Tx RB)))
    by (apply chain_app_restrict; [ exact HA | simpl; exact HB ]).
  assert (HchR : chain_restrict (row_app RA RB)) by (apply chain_app_restrict; assumption).
  unfold teqD in Ht. cbn [nfT] in Ht.
  destruct (teq_Record_inv _ _ Ht) as (R2 & Heq & Hreq). injection Heq as <-.
  try rewrite nfR_ext in Hreq.
  pose proof (req_pi _ _ Hreq l') as Hpi. rewrite pi_head in Hpi.
  inversion Hpi as [|T1 T2 L1 L2 Hteq HF E1 E2]; subst.
  destruct (row_get l' (row_app RA (row_Ext l Tx RB))) as [T0|] eqn:Hg.
  2: { pose proof (pi_none l' _ (nfR_chain D _ HchF)) as Hn.
       rewrite row_get_nfR, Hg in Hn by exact HchF. simpl in Hn.
       specialize (Hn eq_refl). rewrite Hn in E1. discriminate. }
  assert (Hg' : row_get l' (nfR D (row_app RA (row_Ext l Tx RB))) = Some (nfT D T0))
    by (rewrite row_get_nfR by exact HchF; rewrite Hg; reflexivity).
  destruct (pi_get _ _ _ Hg') as (rest & Hpr).
  rewrite Hpr in E1. injection E1 as H1 _. subst T1.
  rewrite row_get_app_apart in Hg by exact Hne.
  exists (row_del l' (row_app RA RB)).
  unfold teqD. cbn [nfT]. apply teq_rec. rewrite nfR_ext.
  assert (Hg2 : row_get l' (nfR D (row_app RA RB)) = Some (nfT D T0))
    by (rewrite row_get_nfR by exact HchR; rewrite Hg; reflexivity).
  eapply req_trans.
  - apply (req_front l' _ _ (nfR_chain D _ HchR) Hg2).
  - rewrite row_del_nfR by exact HchR. apply req_head; [ exact Hteq | apply req_refl_ott_lemmas ].
Qed.

(* ---- the typing induction ---- *)

Definition rctx (E : ctx) (p : var) (Tr : typ) (q : var) (Tx : typ) (G : ctx) : ctx :=
  E ++ (p ~ sch_mono Tr) ++ (q ~ sch_mono Tx) ++ G.

Lemma notin3 : forall (L : vars) p q x,
  x `notin` L `union` {{p}} `union` {{q}} -> x `notin` L /\ x <> p /\ x <> q.
Proof. intros L p q x H. repeat split; fsetdec. Qed.

Lemma notin_dom_cons : forall q x (s : scheme) (G : ctx),
  q <> x -> q `notin` dom G -> q `notin` dom ((x ~ s) ++ G).
Proof. intros q x s G H1 H2. simpl. fsetdec. Qed.

Lemma uniq_rctx : forall E p T1 T1' G q Tx,
  uniq (E ++ (p ~ sch_mono T1) ++ G) -> q `notin` dom (E ++ (p ~ sch_mono T1) ++ G) ->
  uniq (rctx E p T1' q Tx G).
Proof.
  intros E p T1 T1' G q Tx Hu Hq. unfold rctx. solve_uniq.
Qed.

Lemma binds_rctx : forall E p T1 T1' G q Tx x s,
  binds x s (E ++ (p ~ sch_mono T1) ++ G) -> x <> p ->
  binds x s (rctx E p T1' q Tx G).
Proof.
  intros E p T1 T1' G q Tx x s Hb Hne. unfold rctx.
  apply binds_app_iff in Hb as [Hb | Hb]; [ apply binds_app_2; exact Hb | apply binds_app_3 ].
  apply binds_app_iff in Hb as [Hb | Hb].
  - apply binds_cons_1 in Hb as [[? ?] | Hb]; [ congruence | inversion Hb ].
  - apply binds_app_3. apply binds_app_3. exact Hb.
Qed.

Lemma binds_p_rctx : forall E p T1 G q Tx,
  binds p (sch_mono T1) (rctx E p T1 q Tx G).
Proof.
  intros. unfold rctx. apply binds_app_3. apply binds_app_2. apply binds_cons_2; reflexivity.
Qed.

Lemma ftv_rctx : forall E p Tf Tr q Tx G,
  ftv_typ Tf [=] ftv_typ Tr `union` ftv_typ Tx ->
  ftv_ctx (rctx E p Tr q Tx G) [=] ftv_ctx (E ++ (p ~ sch_mono Tf) ++ G).
Proof.
  intros E p Tf Tr q Tx G H. unfold rctx. rewrite !ftv_ctx_app. simpl.
  unfold ftv_sch. simpl. fsetdec.
Qed.

Lemma frv_rctx : forall E p Tf Tr q Tx G,
  frv_typ Tf [=] frv_typ Tr `union` frv_typ Tx ->
  frv_ctx (rctx E p Tr q Tx G) [=] frv_ctx (E ++ (p ~ sch_mono Tf) ++ G).
Proof.
  intros E p Tf Tr q Tx G H. unfold rctx. rewrite !frv_ctx_app. simpl.
  unfold frv_sch. simpl. fsetdec.
Qed.

Lemma gen_sets_equiv : forall G1 G2 T k rk,
  ftv_ctx G1 [=] ftv_ctx G2 -> frv_ctx G1 [=] frv_ctx G2 ->
  sch_equiv (gen G1 T k rk) (gen G2 T k rk).
Proof.
  intros G1 G2 T k rk Ht Hr. unfold sch_equiv, gen. cbn [s_tq s_rq s_body s_sk s_rk].
  split; [ | split; [ | split; [ reflexivity | split; intros; reflexivity ] ] ]; fsetdec.
Qed.

Lemma typing_restrict_mut : forall p q l Tf Tr Tx,
  ftv_typ Tf [=] ftv_typ Tr `union` ftv_typ Tx ->
  frv_typ Tf [=] frv_typ Tr `union` frv_typ Tx ->
  (forall D l' T R, l' <> l -> teqD D Tf (typ_Record (row_Ext l' T R)) ->
     exists R', teqD D Tr (typ_Record (row_Ext l' T R'))) ->
  (forall D G0 e T, typing D G0 e T -> forall E G, G0 = E ++ (p ~ sch_mono Tf) ++ G ->
     q `notin` dom G0 -> pu_exp p l e -> typing D (rctx E p Tr q Tx G) e T) /\
  (forall D G0 fs R, field_typing D G0 fs R -> forall E G, G0 = E ++ (p ~ sch_mono Tf) ++ G ->
     q `notin` dom G0 -> pu_fields p l fs -> field_typing D (rctx E p Tr q Tx G) fs R).
Proof.
  intros p q l Tf Tr Tx Hft Hfr Hproj.
  apply typing_field_mutind.
  - (* T_Var *) intros D G x s T Hu Hb Hi E G' -> Hq Hpu. simpl in Hpu.
    apply T_Var with (s := s); [ eapply uniq_rctx; eassumption | | exact Hi ].
    eapply binds_rctx; eassumption.
  - intros D G n T Hu Hsat E G' -> Hq _. apply T_Num; [ eapply uniq_rctx; eassumption | exact Hsat ].
  - intros D G d Hu E G' -> Hq _. apply T_Dec. eapply uniq_rctx; eassumption.
  - intros D G Hu E G' -> Hq _. apply T_True. eapply uniq_rctx; eassumption.
  - intros D G Hu E G' -> Hq _. apply T_False. eapply uniq_rctx; eassumption.
  - (* T_Abs *) intros L D G e T1 T2 Hty IH E G' -> Hq Hpu. simpl in Hpu.
    apply T_Abs with (L := L `union` {{p}} `union` {{q}}). intros x Hx.
    destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
    apply (IH x Hxl ((x ~ sch_mono T1) ++ E) G' eq_refl);
      [ apply notin_dom_cons; [ auto | exact Hq ] | apply pu_open_exp; assumption ].
  - intros D G e1 e2 T1 T2 H1 IH1 H2 IH2 E G' -> Hq Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply T_App; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - (* T_Let *) intros L D G e1 e2 T1 T2 k rk Tm Hgv Hlp H1 IH1 H2 IH2 E G' -> Hq Hpu.
    simpl in Hpu. destruct Hpu as [P1 P2].
    pose proof (ftv_rctx E p Tf Tr q Tx G' Hft) as Ft. pose proof (frv_rctx E p Tf Tr q Tx G' Hfr) as Fr.
    assert (HV : AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (E ++ (p ~ sch_mono Tf) ++ G')))
                 [=] AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (rctx E p Tr q Tx G'))))
      by (rewrite !ftv_pin_ctx, Ft; reflexivity).
    assert (HW : AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (E ++ (p ~ sch_mono Tf) ++ G')))
                 [=] AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (rctx E p Tr q Tx G'))))
      by (rewrite !frv_pin_ctx, Fr; reflexivity).
    apply T_Let with (L := L `union` {{p}} `union` {{q}}) (T1 := T1) (Tm := Tm) (k := k) (rk := rk);
      [ exact Hgv | | | ].
    + intros Hc a Ha. apply (Hlp Hc a). apply HV. exact Ha.
    + eapply typing_pw; [ eapply IH1; try reflexivity; assumption | ].
      apply denv_eq_ext_drop; assumption.
    + intros x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 x Hxl ((x ~ gen (pin_ctx Tm (E ++ (p ~ sch_mono Tf) ++ G')) T1 k rk) ++ E) G' eq_refl);
          [ apply notin_dom_cons; [ auto | exact Hq ] | apply pu_open_exp; assumption ]
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; [ rewrite !ftv_pin_ctx, Ft | rewrite !frv_pin_ctx, Fr ]; reflexivity.
  - intros L D G e1 e2 T1 T2 H1 IH1 H2 IH2 E G' -> Hq Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    apply T_LetMono with (L := L `union` {{p}} `union` {{q}}) (T1 := T1).
    + eapply IH1; try reflexivity; assumption.
    + intros x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      apply (IH2 x Hxl ((x ~ sch_mono T1) ++ E) G' eq_refl);
        [ apply notin_dom_cons; [ auto | exact Hq ] | apply pu_open_exp; assumption ].
  - (* T_Letrec *) intros L D G fs e2 R T k rk Hfg H1 IH1 H2 IH2 E G' -> Hq Hpu.
    simpl in Hpu. destruct Hpu as [P1 P2].
    pose proof (ftv_rctx E p Tf Tr q Tx G' Hft) as Ft. pose proof (frv_rctx E p Tf Tr q Tx G' Hfr) as Fr.
    apply T_Letrec with (L := L `union` {{p}} `union` {{q}}) (R := R) (k := k) (rk := rk);
      [ exact Hfg | | ].
    + intros q' Hq'. destruct (notin3 _ _ _ _ Hq') as (Hxl & Hxp & Hxq).
      eapply field_typing_pw.
      * apply (IH1 q' Hxl ((q' ~ sch_mono (typ_Record R)) ++ E) G' eq_refl);
          [ apply notin_dom_cons; [ auto | exact Hq ] | apply pu_open_fields; assumption ].
      * apply denv_eq_ext_drop; rewrite ?Ft, ?Fr; reflexivity.
    + intros q' Hq'. destruct (notin3 _ _ _ _ Hq') as (Hxl & Hxp & Hxq).
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 q' Hxl ((q' ~ gen (E ++ (p ~ sch_mono Tf) ++ G') (typ_Record R) k rk) ++ E) G' eq_refl);
          [ apply notin_dom_cons; [ auto | exact Hq ] | apply pu_open_exp; assumption ]
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_sets_equiv; [ rewrite Ft | rewrite Fr ]; reflexivity.
  - intros D G fs R Hf IH Hn Hnd E G' -> Hq Hpu. simpl in Hpu.
    apply T_Record; [ eapply IH; try reflexivity; assumption | exact Hn | exact Hnd ].
  - intros D G fs R Rt Hf IH Hm Hnd E G' -> Hq Hpu. simpl in Hpu.
    eapply T_Obj; [ eapply IH; try reflexivity; assumption | exact Hm | exact Hnd ].
  - (* T_Proj *) intros D G e l' T R H IH E G' -> Hq Hpu. simpl in Hpu.
    destruct Hpu as [[-> Hne] | Hpu].
    + pose proof (proj1 typing_uniq_mut _ _ _ _ H) as Hu.
      assert (Hb : binds p (sch_mono Tf) (E ++ (p ~ sch_mono Tf) ++ G'))
        by (apply binds_app_3, binds_app_2, binds_cons_2; reflexivity).
      pose proof (proj1 typing_fvar_inv_mut _ _ _ _ H p Tf eq_refl Hb) as Ht.
      destruct (Hproj D l' T R Hne Ht) as [R' Hr'].
      apply T_Proj with (R := R'). eapply T_ConvD; [ | exact Hr' ].
      apply T_Var with (s := sch_mono Tr);
        [ eapply uniq_rctx; eassumption | apply binds_p_rctx | apply inst_mono_self ].
    + eapply T_Proj. eapply IH; try reflexivity; assumption.
  - intros D G e T T' H IH Ht E G' -> Hq Hpu. simpl in Hpu.
    eapply T_ConvD; [ eapply IH; try reflexivity; assumption | exact Ht ].
  - intros D G Hu E G' -> Hq _. apply T_Unit. eapply uniq_rctx; eassumption.
  - intros D G q0 Hu E G' -> Hq _. apply T_Str. eapply uniq_rctx; eassumption.
  - intros D G e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3 E G' -> Hq Hpu. simpl in Hpu. destruct Hpu as (P1 & P2 & P3).
    eapply T_If; [ eapply IH1 | eapply IH2 | eapply IH3 ]; try reflexivity; assumption.
  - intros D G e A H IH Hsat E G' -> Hq Hpu. simpl in Hpu.
    eapply T_ToFloat; [ eapply IH; try reflexivity; assumption | exact Hsat ].
  - intros D G e1 o e2 A B R H1 IH1 H2 IH2 Hb E G' -> Hq Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply T_Bin; [ eapply IH1 | eapply IH2 | exact Hb ]; try reflexivity; assumption.
  - intros D G e1 l' e2 P T R H1 IH1 H2 IH2 E G' -> Hq Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply T_Spread; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - intros D G e1 l' e2 T R H1 IH1 Hl H2 IH2 E G' -> Hq Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply T_SpreadL; [ eapply IH1 | exact Hl | eapply IH2 ]; try reflexivity; assumption.
  - intros D G e l' R0 T R H IH Hrm E G' -> Hq Hpu. simpl in Hpu.
    eapply T_Restrict; [ eapply IH; try reflexivity; assumption | exact Hrm ].
  - intros D G e B Hlc Hgd H IH E G' -> Hq Hpu. simpl in Hpu.
    eapply T_Fold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G e B Hlc Hgd H IH E G' -> Hq Hpu. simpl in Hpu.
    eapply T_Unfold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G w tg e Ts Hlt H IH E G' -> Hq Hpu. simpl in Hpu.
    eapply T_Con; [ exact Hlt | eapply IH; try reflexivity; assumption ].
  - (* T_Match *) intros L D G w Ts e ars T H IH Hwf Ha IHa Hd IHd E G' -> Hq Hpu.
    simpl in Hpu. destruct Hpu as [P1 P2].
    apply T_Match with (L := L `union` {{p}} `union` {{q}}) (w := w) (Ts := Ts); [ | exact Hwf | | ].
    + eapply IH; try reflexivity; assumption.
    + intros tg b Hf x Hx. destruct (notin3 _ _ _ _ Hx) as (Hxl & Hxp & Hxq).
      apply (IHa tg b Hf x Hxl ((x ~ sch_mono (tag_payload w Ts tg)) ++ E) G' eq_refl);
        [ apply notin_dom_cons; [ auto | exact Hq ]
        | apply pu_open_exp; [ eapply pu_arms_find; eassumption | exact Hxp ] ].
    + intros e0 Hd0. apply (IHd e0 Hd0 E G' eq_refl Hq).
      eapply pu_arms_default; eassumption.
  - intros D G Hu E G' -> Hq _. apply FT_nil. eapply uniq_rctx; eassumption.
  - intros D G l' e T fs R H IH Hf IHf E G' -> Hq Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply FT_cons; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
  - intros D G l' e T fs R H IH Hf IHf E G' -> Hq Hpu. simpl in Hpu. destruct Hpu as [P1 P2].
    eapply FT_meth; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
Qed.

(* ---- the members that stay, under the row without the removed field ---- *)

Lemma ctx_le_app : forall D E E' F F',
  ctx_le D E E' -> ctx_le D F F' -> ctx_le D (E ++ F) (E' ++ F').
Proof. intros D E E' F F' H1 H2. unfold ctx_le in *. apply Forall2_app; assumption. Qed.

(* A mono binding that a term does not mention is dropped from the middle of
   the context. *)
Lemma field_typing_drop_mono_mid : forall D E q T G fs R,
  field_typing D (E ++ (q ~ sch_mono T) ++ G) fs R -> q `notin` fv_fields fs ->
  field_typing D (E ++ G) fs R.
Proof.
  intros D E q T G fs R H Hq.
  assert (Hle : ctx_le D (E ++ (q ~ sch_mono T) ++ G) (E ++ (q ~ close_sch D T) ++ G))
    by (apply ctx_le_app; [ apply ctx_le_refl | apply mono_below_closed ]).
  pose proof (proj2 typing_ctx_le_mut _ _ _ _ H _ Hle) as H1.
  destruct (close_sch_closed D T) as [Ht Hr].
  exact (proj2 typing_drop_closed_mut D _ fs R H1 E q (close_sch D T) G eq_refl Hq
           ltac:(rewrite Ht; fsetdec) ltac:(rewrite Hr; fsetdec)).
Qed.

(* The members `A ++ B` of a group, typed with the group's name at the whole
   row, are typed with it at the row without the removed field, when no
   member projects that field from the name. *)
Theorem group_restrict : forall D G p A B RA l Tx RB,
  field_typing D ((p ~ sch_mono (typ_Record (row_app RA (row_Ext l Tx RB)))) ++ G)
    (fs_app A B) (row_app RA RB) ->
  chain_restrict RA -> chain_restrict RB -> pu_fields p l (fs_app A B) ->
  field_typing D ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G) (fs_app A B) (row_app RA RB).
Proof.
  intros D G p A B RA l Tx RB H HA HB Hpu.
  destruct (atom_fresh (dom G `union` {{p}} `union` fv_fields (fs_app A B))) as [q Hq].
  assert (Hqd : q `notin` dom ((p ~ sch_mono (typ_Record (row_app RA (row_Ext l Tx RB)))) ++ G))
    by (simpl; fsetdec).
  pose proof (proj2 (typing_restrict_mut p q l
      (typ_Record (row_app RA (row_Ext l Tx RB))) (typ_Record (row_app RA RB)) Tx
      (ftv_row_app_ins RA l Tx RB HA) (frv_row_app_ins RA l Tx RB HA)
      (fun D l' T R Hne Ht => teqD_rows_apart D RA l Tx RB l' T R HA HB Hne Ht))
    D _ _ _ H nil G eq_refl Hqd Hpu) as Hr.
  unfold rctx in Hr. simpl app in Hr.
  change ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ (q ~ sch_mono Tx) ++ G)
    with (((p ~ sch_mono (typ_Record (row_app RA RB)))) ++ (q ~ sch_mono Tx) ++ G) in Hr.
  exact (field_typing_drop_mono_mid D (p ~ sch_mono (typ_Record (row_app RA RB))) q Tx G _ _ Hr
           ltac:(clear -Hq; fsetdec)).
Qed.

(* ---- the member's own environment ---- *)

Definition grp_env (D : denv) (G : ctx) (T : typ) (k : sort_fn) (rk : rkind_fn) : denv :=
  extr (ext D (AtomSetImpl.diff (ftv_typ T) (ftv_ctx G)) k)
       (AtomSetImpl.diff (frv_typ T) (frv_ctx G)) rk.

Definition drop_t (X : atoms) : tsub := fun a => if AtomSetImpl.mem a X then typ_Float else typ_Var a.
Definition drop_r (Y : atoms) : rsub := fun r => if AtomSetImpl.mem r Y then row_Empty else row_Var r.

Lemma drop_t_in : forall X a, a `in` X -> drop_t X a = typ_Float.
Proof. intros X a H. unfold drop_t. apply AtomSetFacts.mem_iff in H. rewrite H. reflexivity. Qed.

Lemma drop_t_out : forall X a, a `notin` X -> drop_t X a = typ_Var a.
Proof. intros X a H. unfold drop_t. apply AtomSetFacts.not_mem_iff in H. rewrite H. reflexivity. Qed.

Lemma drop_r_in : forall Y r, r `in` Y -> drop_r Y r = row_Empty.
Proof. intros Y r H. unfold drop_r. apply AtomSetFacts.mem_iff in H. rewrite H. reflexivity. Qed.

Lemma drop_r_out : forall Y r, r `notin` Y -> drop_r Y r = row_Var r.
Proof. intros Y r H. unfold drop_r. apply AtomSetFacts.not_mem_iff in H. rewrite H. reflexivity. Qed.

Lemma lc_sub_drop : forall X Y, lc_sub (drop_t X) (drop_r Y).
Proof.
  intros X Y. split; intros a.
  - unfold drop_t. destruct (AtomSetImpl.mem a X); simpl; exact I.
  - unfold drop_r. destruct (AtomSetImpl.mem a Y); simpl; exact I.
Qed.

Lemma grp_env_sort : forall D G Tf To k rk a,
  ftv_typ To [<=] ftv_typ Tf ->
  a `notin` AtomSetImpl.diff (AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx G))
                             (AtomSetImpl.diff (ftv_typ To) (ftv_ctx G)) ->
  grp_env D G Tf k rk a = grp_env D G To k rk a.
Proof.
  intros D G Tf To k rk a Hft Ha. unfold grp_env, ext, extr. simpl.
  destruct (AtomSetImpl.mem a (AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx G))) eqn:E1,
           (AtomSetImpl.mem a (AtomSetImpl.diff (ftv_typ To) (ftv_ctx G))) eqn:E2; try reflexivity;
    exfalso;
    first [ apply AtomSetFacts.mem_iff in E1; apply AtomSetFacts.not_mem_iff in E2; apply Ha;
            apply AtomSetImpl.diff_3; [ exact E1 | exact E2 ]
          | apply AtomSetFacts.mem_iff in E2; apply AtomSetFacts.not_mem_iff in E1; apply E1;
            apply AtomSetImpl.diff_3; [ apply Hft; apply (AtomSetImpl.diff_1 E2) | apply (AtomSetImpl.diff_2 E2) ] ].
Qed.

Lemma grp_env_kind : forall D G Tf To k rk r,
  frv_typ To [<=] frv_typ Tf ->
  r `notin` AtomSetImpl.diff (AtomSetImpl.diff (frv_typ Tf) (frv_ctx G))
                             (AtomSetImpl.diff (frv_typ To) (frv_ctx G)) ->
  drk (grp_env D G Tf k rk) r = drk (grp_env D G To k rk) r.
Proof.
  intros D G Tf To k rk r Hfr Hr. unfold grp_env, ext, extr. simpl.
  destruct (AtomSetImpl.mem r (AtomSetImpl.diff (frv_typ Tf) (frv_ctx G))) eqn:E1,
           (AtomSetImpl.mem r (AtomSetImpl.diff (frv_typ To) (frv_ctx G))) eqn:E2; try reflexivity;
    exfalso;
    first [ apply AtomSetFacts.mem_iff in E1; apply AtomSetFacts.not_mem_iff in E2; apply Hr;
            apply AtomSetImpl.diff_3; [ exact E1 | exact E2 ]
          | apply AtomSetFacts.mem_iff in E2; apply AtomSetFacts.not_mem_iff in E1; apply E1;
            apply AtomSetImpl.diff_3; [ apply Hfr; apply (AtomSetImpl.diff_1 E2) | apply (AtomSetImpl.diff_2 E2) ] ].
Qed.

(* The substitution that sends the variables only the whole row has to `Float`
   and the empty row.  `Float` satisfies every sort and the empty row has
   every kind, so it respects whatever sorts and kinds the whole group chose. *)
Lemma own_row_respects : forall D G Tf To k rk,
  ftv_typ To [<=] ftv_typ Tf -> frv_typ To [<=] frv_typ Tf ->
  kres (grp_env D G Tf k rk) (grp_env D G To k rk)
    (drop_t (AtomSetImpl.diff (AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx G))
                              (AtomSetImpl.diff (ftv_typ To) (ftv_ctx G)))) /\
  rkres (grp_env D G Tf k rk) (grp_env D G To k rk)
    (drop_r (AtomSetImpl.diff (AtomSetImpl.diff (frv_typ Tf) (frv_ctx G))
                              (AtomSetImpl.diff (frv_typ To) (frv_ctx G)))).
Proof.
  intros D G Tf To k rk Hft Hfr. split.
  - intros a. unfold kres.
    destruct (AtomSetImpl.mem a (AtomSetImpl.diff (AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx G))
                                                  (AtomSetImpl.diff (ftv_typ To) (ftv_ctx G)))) eqn:Ex.
    + apply AtomSetFacts.mem_iff in Ex. rewrite (drop_t_in _ _ Ex). exact I.
    + apply AtomSetFacts.not_mem_iff in Ex. rewrite (drop_t_out _ _ Ex).
      pose proof (grp_env_sort D G Tf To k rk a Hft Ex) as Hs. unfold grp_env, ext, extr in Hs. simpl in Hs.
      simpl. rewrite Hs. apply finer_refl.
  - intros r. unfold rkres.
    destruct (AtomSetImpl.mem r (AtomSetImpl.diff (AtomSetImpl.diff (frv_typ Tf) (frv_ctx G))
                                                  (AtomSetImpl.diff (frv_typ To) (frv_ctx G)))) eqn:Ex.
    + apply AtomSetFacts.mem_iff in Ex. rewrite (drop_r_in _ _ Ex).
      split; [ exact I | intros l _; reflexivity ].
    + apply AtomSetFacts.not_mem_iff in Ex. rewrite (drop_r_out _ _ Ex).
      rewrite (grp_env_kind D G Tf To k rk r Hfr Ex). apply rkok_self.
Qed.

Lemma notin_drop_t : forall Tf To G a,
  a `in` ftv_ctx G `union` ftv_typ To ->
  a `notin` AtomSetImpl.diff (AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx G))
                             (AtomSetImpl.diff (ftv_typ To) (ftv_ctx G)).
Proof. intros Tf To G a H. fsetdec. Qed.

Lemma notin_drop_r : forall Tf To G r,
  r `in` frv_ctx G `union` frv_typ To ->
  r `notin` AtomSetImpl.diff (AtomSetImpl.diff (frv_typ Tf) (frv_ctx G))
                             (AtomSetImpl.diff (frv_typ To) (frv_ctx G)).
Proof. intros Tf To G r H. fsetdec. Qed.

(* What `typing_tsubst_gen_mut` asks of the substitution that retypes a
   derivation from the whole row's environment to a sub-row's. *)
Lemma own_row_data : forall D S Gb Gt Tf To k rk,
  supp_ok D S ->
  ftv_typ To [<=] ftv_typ Tf -> frv_typ To [<=] frv_typ Tf ->
  ftv_ctx Gt [<=] ftv_ctx Gb `union` ftv_typ To -> frv_ctx Gt [<=] frv_ctx Gb `union` frv_typ To ->
  supp_ok (grp_env D Gb Tf k rk) (S `union` AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx Gb)
                                    `union` AtomSetImpl.diff (frv_typ Tf) (frv_ctx Gb)) /\
  supp_ok (grp_env D Gb To k rk) (S `union` AtomSetImpl.diff (ftv_typ To) (ftv_ctx Gb)
                                    `union` AtomSetImpl.diff (frv_typ To) (frv_ctx Gb)) /\
  kres (grp_env D Gb Tf k rk) (grp_env D Gb To k rk)
    (drop_t (AtomSetImpl.diff (AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx Gb))
                              (AtomSetImpl.diff (ftv_typ To) (ftv_ctx Gb)))) /\
  rkres (grp_env D Gb Tf k rk) (grp_env D Gb To k rk)
    (drop_r (AtomSetImpl.diff (AtomSetImpl.diff (frv_typ Tf) (frv_ctx Gb))
                              (AtomSetImpl.diff (frv_typ To) (frv_ctx Gb)))) /\
  ctx_subst (drop_t (AtomSetImpl.diff (AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx Gb))
                                      (AtomSetImpl.diff (ftv_typ To) (ftv_ctx Gb))))
            (drop_r (AtomSetImpl.diff (AtomSetImpl.diff (frv_typ Tf) (frv_ctx Gb))
                                      (AtomSetImpl.diff (frv_typ To) (frv_ctx Gb)))) Gt Gt /\
  tr_supp (drop_t (AtomSetImpl.diff (AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx Gb))
                                    (AtomSetImpl.diff (ftv_typ To) (ftv_ctx Gb))))
          (drop_r (AtomSetImpl.diff (AtomSetImpl.diff (frv_typ Tf) (frv_ctx Gb))
                                    (AtomSetImpl.diff (frv_typ To) (frv_ctx Gb))))
          (AtomSetImpl.union (AtomSetImpl.diff (AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx Gb))
                                               (AtomSetImpl.diff (ftv_typ To) (ftv_ctx Gb)))
                             (AtomSetImpl.diff (AtomSetImpl.diff (frv_typ Tf) (frv_ctx Gb))
                                               (AtomSetImpl.diff (frv_typ To) (frv_ctx Gb)))) /\
  tr_compat (drop_t (AtomSetImpl.diff (AtomSetImpl.diff (ftv_typ Tf) (ftv_ctx Gb))
                                      (AtomSetImpl.diff (ftv_typ To) (ftv_ctx Gb))))
            (drop_r (AtomSetImpl.diff (AtomSetImpl.diff (frv_typ Tf) (frv_ctx Gb))
                                      (AtomSetImpl.diff (frv_typ To) (frv_ctx Gb)))) Gt Gt.
Proof.
  intros D S Gb Gt Tf To k rk HS Hft Hfr Hgt Hgr.
  destruct (own_row_respects D Gb Tf To k rk Hft Hfr) as [Hk Hr].
  refine (conj (supp_ok_ext2 _ _ _ _ _ _ HS) (conj (supp_ok_ext2 _ _ _ _ _ _ HS) (conj Hk (conj Hr _)))).
  refine (conj _ (conj _ _)).
  - intros x s Hb. exists s. split; [ exact Hb | ].
    apply sch_subst_fix; [ | | apply lc_sub_drop ].
    + intros a Ha. apply drop_t_out. apply notin_drop_t. apply Hgt.
      eapply binds_ftv_sch; eassumption.
    + intros r Hr'. apply drop_r_out. apply notin_drop_r. apply Hgr.
      eapply binds_frv_sch; eassumption.
  - split; [ | split; [ | apply lc_sub_drop ] ].
    + intros a Ha. apply drop_t_out. clear -Ha. fsetdec.
    + intros r Hr'. apply drop_r_out. clear -Hr'. fsetdec.
  - split; [ | split; [ | split ] ].
    + intros a Ha. rewrite drop_t_out by (apply notin_drop_t; apply Hgt; exact Ha). simpl. fsetdec.
    + intros a Ha. rewrite drop_t_out by (apply notin_drop_t; apply Hgt; exact Ha). simpl. fsetdec.
    + intros r Hr'. rewrite drop_r_out by (apply notin_drop_r; apply Hgr; exact Hr'). simpl. fsetdec.
    + intros r Hr'. rewrite drop_r_out by (apply notin_drop_r; apply Hgr; exact Hr'). simpl. fsetdec.
Qed.

(* A member typed in the environment the whole row extends is typed in the
   environment of its own row, when the variables it keeps are the ones that
   row mentions or the context does. *)
Theorem typing_own_row : forall D S Gb Gt Tf To k rk e T,
  supp_ok D S -> uniq Gt ->
  ftv_typ To [<=] ftv_typ Tf -> frv_typ To [<=] frv_typ Tf ->
  ftv_ctx Gt [<=] ftv_ctx Gb `union` ftv_typ To -> frv_ctx Gt [<=] frv_ctx Gb `union` frv_typ To ->
  ftv_typ T [<=] ftv_ctx Gb `union` ftv_typ To -> frv_typ T [<=] frv_ctx Gb `union` frv_typ To ->
  typing (grp_env D Gb Tf k rk) Gt e T -> typing (grp_env D Gb To k rk) Gt e T.
Proof.
  intros D S Gb Gt Tf To k rk e T HS Hu Hft Hfr Hgt Hgr HTt HTr H.
  destruct (own_row_data D S Gb Gt Tf To k rk HS Hft Hfr Hgt Hgr)
    as (Hsf & Hso & Hk & Hr & Hcs & Htr & Hcp).
  pose proof (proj1 typing_tsubst_gen_mut _ Gt e T H _ _ Gt (grp_env D Gb To k rk) _ _ _
                Hu Hsf Hso Hk Hr Hcs Htr Hcp) as Hres.
  rewrite (ap_typ_fix _ _ T) in Hres; [ exact Hres | | ].
  - intros a Ha. apply drop_t_out. apply notin_drop_t. apply HTt. exact Ha.
  - intros r Hr'. apply drop_r_out. apply notin_drop_r. apply HTr. exact Hr'.
Qed.

Theorem field_typing_own_row : forall D S Gb Gt Tf To k rk fs R,
  supp_ok D S -> uniq Gt ->
  ftv_typ To [<=] ftv_typ Tf -> frv_typ To [<=] frv_typ Tf ->
  ftv_ctx Gt [<=] ftv_ctx Gb `union` ftv_typ To -> frv_ctx Gt [<=] frv_ctx Gb `union` frv_typ To ->
  ftv_row R [<=] ftv_ctx Gb `union` ftv_typ To -> frv_row R [<=] frv_ctx Gb `union` frv_typ To ->
  field_typing (grp_env D Gb Tf k rk) Gt fs R -> field_typing (grp_env D Gb To k rk) Gt fs R.
Proof.
  intros D S Gb Gt Tf To k rk fs R HS Hu Hft Hfr Hgt Hgr HTt HTr H.
  destruct (own_row_data D S Gb Gt Tf To k rk HS Hft Hfr Hgt Hgr)
    as (Hsf & Hso & Hk & Hr & Hcs & Htr & Hcp).
  pose proof (proj2 typing_tsubst_gen_mut _ Gt fs R H _ _ Gt (grp_env D Gb To k rk) _ _ _
                Hu Hsf Hso Hk Hr Hcs Htr Hcp) as Hres.
  rewrite (ap_row_fix _ _ R) in Hres; [ exact Hres | | ].
  - intros a Ha. apply drop_t_out. apply notin_drop_t. apply HTt. exact Ha.
  - intros r Hr'. apply drop_r_out. apply notin_drop_r. apply HTr. exact Hr'.
Qed.

(* ---- both halves, from the premise of the whole group ---- *)

(* From the premise of `T_Letrec` for the group `A ++ [l: m] ++ B` at a
   name `p` that `m` does not mention and that no other member projects `l`
   from: the others are the premise for the group `A ++ B` at the row without
   `m`, and `m` is typed in the context the group sits in, at its field's type,
   in the environment of its own one-field row. *)
Theorem group_split_premises : forall D S G p A l m B R k rk,
  supp_ok D S -> uniq G ->
  field_typing (grp_env D G (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ G)
    (fs_app A (fs_cons l m B)) R ->
  p `notin` fv_exp m -> pu_fields p l (fs_app A B) ->
  exists RA Tx RB, R = row_app RA (row_Ext l Tx RB) /\ chain_restrict RA /\ chain_restrict RB /\
    field_typing (grp_env D G (typ_Record (row_app RA RB)) k rk)
      ((p ~ sch_mono (typ_Record (row_app RA RB))) ++ G) (fs_app A B) (row_app RA RB) /\
    typing (grp_env D G (typ_Record (row_Ext l Tx row_Empty)) k rk) G m Tx /\
    field_typing (grp_env D G (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ G) A RA.
Proof.
  intros D S G p A l m B R k rk HS Hu H Hp Hpu.
  destruct (group_member_apart _ _ _ _ _ _ _ _ H Hp) as (RA & Tx & RB & HR & HA & Hm & HB).
  pose proof (field_typing_chain _ _ _ _ HA) as CA.
  pose proof (field_typing_chain _ _ _ _ HB) as CB.
  exists RA, Tx, RB. subst R.
  refine (conj eq_refl (conj CA (conj CB (conj _ (conj _ HA))))).
  - pose proof (group_restrict _ _ p A B RA l Tx RB (field_typing_app _ _ _ _ _ _ HA HB) CA CB Hpu) as Hg.
    assert (Hftv : ftv_typ (typ_Record (row_app RA RB)) [<=] ftv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
      by (simpl; rewrite (ftv_row_app_ins RA l Tx RB CA); fsetdec).
    assert (Hfrv : frv_typ (typ_Record (row_app RA RB)) [<=] frv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
      by (simpl; rewrite (frv_row_app_ins RA l Tx RB CA); fsetdec).
    eapply field_typing_own_row; [ exact HS | exact (proj2 typing_uniq_mut _ _ _ _ Hg) | exact Hftv | exact Hfrv | | | | | exact Hg ].
    + simpl. unfold ftv_sch. simpl. fsetdec.
    + simpl. unfold frv_sch. simpl. fsetdec.
    + simpl. fsetdec.
    + simpl. fsetdec.
  - assert (Hftv : ftv_typ (typ_Record (row_Ext l Tx row_Empty)) [<=] ftv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
      by (simpl; rewrite (ftv_row_app_ins RA l Tx RB CA); fsetdec).
    assert (Hfrv : frv_typ (typ_Record (row_Ext l Tx row_Empty)) [<=] frv_typ (typ_Record (row_app RA (row_Ext l Tx RB))))
      by (simpl; rewrite (frv_row_app_ins RA l Tx RB CA); fsetdec).
    eapply typing_own_row; [ exact HS | exact Hu | exact Hftv | exact Hfrv | | | | | exact Hm ].
    + fsetdec.
    + fsetdec.
    + simpl. fsetdec.
    + simpl. fsetdec.
Qed.
