(* A recursive group whose member names no other member and is named by none is
   typed apart from the rest (phase 8, group placement). The checker splits a
   run of functions by shared type variables (`settle`), and `Den` places the
   whole least closed prefix as one `letrec`; these lemmas are the member side
   of the equivalence of the two. A derivation under a binding whose scheme has
   no free variable does not use the binding when the term does not mention it
   (`typing_drop_closed`), a mono binding of the group's record is below a
   scheme of that kind (`mono_below_closed`), so the member a group does not
   tie to the others is typed in the group's context alone
   (`group_member_apart`) and conversely (`group_member_joined`). *)

From Stdlib Require Import List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Completeness.Core.InstanceOrder.

(* ---- opening adds at most the opened name ---- *)

Lemma fv_open_upper_mut : forall x,
  (forall e k, fv_exp (open_exp_wrt_exp_rec k (e_fvar_f x) e) [<=] fv_exp e `union` {{x}}) /\
  (forall fs k, fv_fields (open_fields_wrt_exp_rec k (e_fvar_f x) fs) [<=] fv_fields fs `union` {{x}}) /\
  (forall ars k, fv_arms (open_arms_wrt_exp_rec k (e_fvar_f x) ars) [<=] fv_arms ars `union` {{x}}).
Proof.
  intros x. apply exp_fields_mutind.
  - intros i k. cbn [open_exp_wrt_exp_rec].
    destruct (lt_eq_lt_dec i k) as [[?|?]|?]; simpl; fsetdec.
  - intros y k. simpl. fsetdec.
  - intros n k. simpl. fsetdec.
  - intros d k. simpl. fsetdec.
  - intros k. simpl. fsetdec.
  - intros k. simpl. fsetdec.
  - intros e0 IH k. simpl. specialize (IH (S k)). fsetdec.
  - intros a IHa b IHb k. simpl. specialize (IHa k). specialize (IHb k). fsetdec.
  - intros a IHa b IHb k. simpl. specialize (IHa k). specialize (IHb (S k)). fsetdec.
  - intros fs IHfs e2 IHe2 k. simpl. specialize (IHfs (S k)). specialize (IHe2 (S k)). fsetdec.
  - intros fs IH k. simpl. specialize (IH k). fsetdec.
  - intros e0 IH l k. simpl. specialize (IH k). fsetdec.
  - intros k. simpl. fsetdec.
  - intros q k. simpl. fsetdec.
  - intros a IHa b IHb c IHc k. simpl.
    specialize (IHa k). specialize (IHb k). specialize (IHc k). fsetdec.
  - intros a IHa o b IHb k. simpl. specialize (IHa k). specialize (IHb k). fsetdec.
  - intros e0 IH k. simpl. specialize (IH k). fsetdec.
  - intros w0 tg e0 IH k. simpl. specialize (IH k). fsetdec.
  - intros w0 e0 IHe ars IHa k. simpl. specialize (IHe k). specialize (IHa k). fsetdec.
  - intros a IHa l b IHb k. simpl. specialize (IHa k). specialize (IHb k). fsetdec.
  - intros e0 IH l k. simpl. specialize (IH k). fsetdec.
  - intros e0 IH k. simpl. specialize (IH k). fsetdec.
  - intros e0 IH k. simpl. specialize (IH k). fsetdec.
  - intros k. simpl. fsetdec.
  - intros l e0 IHe fs0 IHfs k. simpl. specialize (IHe k). specialize (IHfs k). fsetdec.
  - intros l e0 IHe fs0 IHfs k. simpl. specialize (IHe k). specialize (IHfs k). fsetdec.
  - intros k. simpl. fsetdec.
  - intros e0 IH k. simpl. specialize (IH k). fsetdec.
  - intros tg e0 IHe ars IHa k. simpl. specialize (IHe (S k)). specialize (IHa k). fsetdec.
Qed.

Lemma fv_open_exp : forall e x y,
  y `notin` fv_exp e -> y <> x -> y `notin` fv_exp (open_exp_wrt_exp e (e_fvar_f x)).
Proof.
  intros e x y H1 H2. pose proof (proj1 (fv_open_upper_mut x) e 0) as H. unfold open_exp_wrt_exp. fsetdec.
Qed.

Lemma fv_open_fields : forall fs x y,
  y `notin` fv_fields fs -> y <> x -> y `notin` fv_fields (open_fields_wrt_exp fs (e_fvar_f x)).
Proof.
  intros fs x y H1 H2. pose proof (proj1 (proj2 (fv_open_upper_mut x)) fs 0) as H.
  unfold open_fields_wrt_exp. fsetdec.
Qed.

Lemma arms_find_fv : forall ars tg body,
  arms_find tg ars = Some body -> fv_exp body [<=] fv_arms ars.
Proof.
  induction ars as [|e|tg0 e ars IH]; intros tg body H; simpl in H.
  - discriminate.
  - discriminate.
  - destruct (Nat.eqb tg tg0).
    + injection H as <-. simpl. fsetdec.
    + simpl. specialize (IH _ _ H). fsetdec.
Qed.

Lemma arms_default_fv : forall ars e0,
  arms_default ars = Some e0 -> fv_exp e0 [<=] fv_arms ars.
Proof.
  induction ars as [|e|tg0 e ars IH]; intros e0 H; simpl in H.
  - discriminate.
  - injection H as <-. simpl. fsetdec.
  - simpl. specialize (IH _ H). fsetdec.
Qed.

(* ---- a binding with a closed scheme that the term does not mention ---- *)

Lemma ftv_ctx_drop : forall E p s G,
  ftv_sch s [<=] ftv_ctx G -> ftv_ctx (E ++ (p ~ s) ++ G) [=] ftv_ctx (E ++ G).
Proof.
  intros E p s G H. rewrite !ftv_ctx_app. simpl. fsetdec.
Qed.

Lemma frv_ctx_drop : forall E p s G,
  frv_sch s [<=] frv_ctx G -> frv_ctx (E ++ (p ~ s) ++ G) [=] frv_ctx (E ++ G).
Proof.
  intros E p s G H. rewrite !frv_ctx_app. simpl. fsetdec.
Qed.

Lemma gen_drop_equiv : forall E p s G T k rk,
  ftv_sch s [<=] ftv_ctx G -> frv_sch s [<=] frv_ctx G ->
  sch_equiv (gen (E ++ (p ~ s) ++ G) T k rk) (gen (E ++ G) T k rk).
Proof.
  intros E p s G T k rk Hs Hr.
  pose proof (ftv_ctx_drop E p s G Hs) as Ft. pose proof (frv_ctx_drop E p s G Hr) as Fr.
  unfold sch_equiv, gen. cbn [s_tq s_rq s_body s_sk s_rk].
  split; [ | split; [ | split; [ reflexivity | split; intros; reflexivity ] ] ]; fsetdec.
Qed.

Lemma denv_eq_ext_drop : forall D V V' W W' k rk,
  V [=] V' -> W [=] W' -> denv_eq (extr (ext D V k) W rk) (extr (ext D V' k) W' rk).
Proof.
  intros D V V' W W' k rk HV HW.
  apply denv_eq_trans with (D2 := extr (ext D V' k) W rk).
  - apply extr_pw. apply ext_set_eq_d. exact HV.
  - apply extr_set_eq. exact HW.
Qed.

Local Ltac drop_goal := intros E p s G' Hg Hp Hs Hr; subst.

Lemma notin_union_split : forall (A B : atoms) x,
  x `notin` A `union` B -> x `notin` A /\ x `notin` B.
Proof. intros A B x H. split; fsetdec. Qed.

Lemma notin_with : forall (L : vars) p x, x `notin` L `union` {{p}} -> x `notin` L /\ x <> p.
Proof. intros L p x H. split; fsetdec. Qed.

Lemma neq_notin_fv : forall x p, p `notin` fv_exp (e_fvar_f x) -> x <> p.
Proof. intros x p H Hx. apply H. subst. simpl. fsetdec. Qed.

Local Ltac with_split H :=
  let H1 := fresh "P1" in let H2 := fresh "P2" in
  destruct (notin_union_split _ _ _ H) as [H1 H2].

Lemma typing_drop_closed_mut :
  (forall D G0 e T, typing D G0 e T -> forall E p s G, G0 = E ++ (p ~ s) ++ G ->
     p `notin` fv_exp e -> ftv_sch s [<=] ftv_ctx G -> frv_sch s [<=] frv_ctx G -> typing D (E ++ G) e T) /\
  (forall D G0 fs R, field_typing D G0 fs R -> forall E p s G, G0 = E ++ (p ~ s) ++ G ->
     p `notin` fv_fields fs -> ftv_sch s [<=] ftv_ctx G -> frv_sch s [<=] frv_ctx G -> field_typing D (E ++ G) fs R).
Proof.
  apply typing_field_mutind.
  - (* T_Var *) intros D G x s0 T Hu Hb Hi. drop_goal. simpl in Hp.
    apply T_Var with (s := s0); [ eapply uniq_remove_mid; exact Hu | | exact Hi ].
    eapply binds_remove_mid; [ exact Hb | apply neq_notin_fv; exact Hp ].
  - intros D G n T Hu Hsat. drop_goal. apply T_Num; [ eapply uniq_remove_mid; exact Hu | exact Hsat ].
  - intros D G d Hu. drop_goal. apply T_Dec. eapply uniq_remove_mid. exact Hu.
  - intros D G Hu. drop_goal. apply T_True. eapply uniq_remove_mid. exact Hu.
  - intros D G Hu. drop_goal. apply T_False. eapply uniq_remove_mid. exact Hu.
  - (* T_Abs *) intros L D G e T1 T2 Hty IH. drop_goal. simpl in Hp.
    apply T_Abs with (L := L `union` {{p}}). intros x Hx.
    destruct (notin_with _ _ _ Hx) as [Hxl Hxp].
    apply (IH x Hxl ((x ~ sch_mono T1) ++ E) p s G' eq_refl);
      [ apply fv_open_exp; [ exact Hp | auto ] | exact Hs | exact Hr ].
  - intros D G e1 e2 T1 T2 H1 IH1 H2 IH2. drop_goal. simpl in Hp. with_split Hp.
    eapply T_App; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - (* T_Let *) intros L D G e1 e2 T1 T2 k rk Tm Hgv Hlp H1 IH1 H2 IH2. drop_goal. simpl in Hp.
    with_split Hp.
    pose proof (ftv_ctx_drop E p s G' Hs) as Ft. pose proof (frv_ctx_drop E p s G' Hr) as Fr.
    assert (HV : AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (E ++ G')))
                 [=] AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (E ++ (p ~ s) ++ G'))))
      by (rewrite !ftv_pin_ctx, Ft; reflexivity).
    assert (HW : AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (E ++ G')))
                 [=] AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (E ++ (p ~ s) ++ G'))))
      by (rewrite !frv_pin_ctx, Fr; reflexivity).
    apply T_Let with (L := L `union` {{p}}) (T1 := T1) (Tm := Tm) (k := k) (rk := rk); [ exact Hgv | | | ].
    + intros Hc a Ha. apply (Hlp Hc a). apply (proj1 (HV a)). exact Ha.
    + eapply typing_pw; [ eapply IH1; try reflexivity; assumption | ].
      apply denv_eq_ext_drop; symmetry; assumption.
    + intros x Hx. destruct (notin_with _ _ _ Hx) as [Hxl Hxp].
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 x Hxl ((x ~ gen (pin_ctx Tm (E ++ (p ~ s) ++ G')) T1 k rk) ++ E) p s G' eq_refl);
          [ apply fv_open_exp; [ exact P2 | auto ] | exact Hs | exact Hr ]
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      unfold pin_ctx. change (pin_name ~ sch_mono Tm ++ E ++ (p ~ s) ++ G')
        with ((pin_name ~ sch_mono Tm ++ E) ++ (p ~ s) ++ G').
      change (pin_name ~ sch_mono Tm ++ E ++ G') with ((pin_name ~ sch_mono Tm ++ E) ++ G').
      apply gen_drop_equiv; assumption.
  - intros L D G e1 e2 T1 T2 H1 IH1 H2 IH2. drop_goal. simpl in Hp. with_split Hp.
    apply T_LetMono with (L := L `union` {{p}}) (T1 := T1).
    + eapply IH1; try reflexivity; assumption.
    + intros x Hx. destruct (notin_with _ _ _ Hx) as [Hxl Hxp].
      apply (IH2 x Hxl ((x ~ sch_mono T1) ++ E) p s G' eq_refl);
        [ apply fv_open_exp; [ exact P2 | auto ] | exact Hs | exact Hr ].
  - (* T_Letrec *) intros L D G fs e2 R T k rk Hfg H1 IH1 H2 IH2. drop_goal. simpl in Hp.
    with_split Hp.
    pose proof (ftv_ctx_drop E p s G' Hs) as Ft. pose proof (frv_ctx_drop E p s G' Hr) as Fr.
    apply T_Letrec with (L := L `union` {{p}}) (R := R) (k := k) (rk := rk); [ exact Hfg | | ].
    + intros q Hq. destruct (notin_with _ _ _ Hq) as [Hxl Hxp]. eapply field_typing_pw.
      * apply (IH1 q Hxl ((q ~ sch_mono (typ_Record R)) ++ E) p s G' eq_refl);
          [ apply fv_open_fields; [ exact P1 | auto ] | exact Hs | exact Hr ].
      * apply denv_eq_ext_drop; rewrite ?Ft, ?Fr; reflexivity.
    + intros q Hq. destruct (notin_with _ _ _ Hq) as [Hxl Hxp].
      eapply typing_sch_equiv_ctx;
        [ apply (IH2 q Hxl ((q ~ gen (E ++ (p ~ s) ++ G') (typ_Record R) k rk) ++ E) p s G' eq_refl);
          [ apply fv_open_exp; [ exact P2 | auto ] | exact Hs | exact Hr ]
        | apply ctx_equiv_cons; [ | apply ctx_equiv_refl ] ].
      apply gen_drop_equiv; assumption.
  - intros D G fs R Hf IH Hn Hnd. drop_goal. simpl in Hp.
    apply T_Record; [ eapply IH; try reflexivity; assumption | exact Hn | exact Hnd ].
  - intros D G fs R Rt Hf IH Hm Hnd. drop_goal. simpl in Hp.
    eapply T_Obj; [ eapply IH; try reflexivity; assumption | exact Hm | exact Hnd ].
  - intros D G e l T R H IH. drop_goal. simpl in Hp.
    eapply T_Proj. eapply IH; try reflexivity; assumption.
  - intros D G e T T' H IH Ht. drop_goal. simpl in Hp.
    eapply T_ConvD; [ eapply IH; try reflexivity; assumption | exact Ht ].
  - intros D G Hu. drop_goal. apply T_Unit. eapply uniq_remove_mid. exact Hu.
  - intros D G q Hu. drop_goal. apply T_Str. eapply uniq_remove_mid. exact Hu.
  - intros D G e1 e2 e3 T H1 IH1 H2 IH2 H3 IH3. drop_goal. simpl in Hp.
    with_split Hp. destruct (notin_union_split _ _ _ P2) as [P2' P3].
    eapply T_If; [ eapply IH1 | eapply IH2 | eapply IH3 ]; try reflexivity; assumption.
  - intros D G e A H IH Hsat. drop_goal. simpl in Hp.
    eapply T_ToFloat; [ eapply IH; try reflexivity; assumption | exact Hsat ].
  - intros D G e1 o e2 A B R H1 IH1 H2 IH2 Hb. drop_goal. simpl in Hp. with_split Hp.
    eapply T_Bin; [ eapply IH1 | eapply IH2 | exact Hb ]; try reflexivity; assumption.
  - intros D G e1 l e2 P T R H1 IH1 H2 IH2. drop_goal. simpl in Hp. with_split Hp.
    eapply T_Spread; [ eapply IH1 | eapply IH2 ]; try reflexivity; assumption.
  - intros D G e1 l e2 T R H1 IH1 Hl H2 IH2. drop_goal. simpl in Hp. with_split Hp.
    eapply T_SpreadL; [ eapply IH1 | exact Hl | eapply IH2 ]; try reflexivity; assumption.
  - intros D G e l R0 T R H IH Hrm. drop_goal. simpl in Hp.
    eapply T_Restrict; [ eapply IH; try reflexivity; assumption | exact Hrm ].
  - intros D G e B Hlc Hgd H IH. drop_goal. simpl in Hp.
    eapply T_Fold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G e B Hlc Hgd H IH. drop_goal. simpl in Hp.
    eapply T_Unfold; [ exact Hlc | exact Hgd | eapply IH; try reflexivity; assumption ].
  - intros D G w tg e Ts Hlt H IH. drop_goal. simpl in Hp.
    eapply T_Con; [ exact Hlt | eapply IH; try reflexivity; assumption ].
  - (* T_Match *) intros L D G w Ts e ars T H IH Hwf Ha IHa Hd IHd. drop_goal. simpl in Hp.
    with_split Hp.
    apply T_Match with (L := L `union` {{p}}) (w := w) (Ts := Ts); [ | exact Hwf | | ].
    + eapply IH; try reflexivity; assumption.
    + intros tg b Hf x Hx. destruct (notin_with _ _ _ Hx) as [Hxl Hxp].
      pose proof (arms_find_fv _ _ _ Hf) as Hfv.
      apply (IHa tg b Hf x Hxl ((x ~ sch_mono (tag_payload w Ts tg)) ++ E) p s G' eq_refl);
        [ apply fv_open_exp; [ intro Hin; apply P2; apply Hfv; exact Hin | auto ] | exact Hs | exact Hr ].
    + intros e0 Hd0.
      pose proof (arms_default_fv _ _ Hd0) as Hfv.
      apply (IHd e0 Hd0 E p s G' eq_refl); [ intro Hin; apply P2; apply Hfv; exact Hin | exact Hs | exact Hr ].
  - intros D G Hu. drop_goal. apply FT_nil. eapply uniq_remove_mid. exact Hu.
  - intros D G l e T fs R H IH Hf IHf. drop_goal. simpl in Hp. with_split Hp.
    eapply FT_cons; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
  - intros D G l e T fs R H IH Hf IHf. drop_goal. simpl in Hp. with_split Hp.
    eapply FT_meth; [ eapply IH | eapply IHf ]; try reflexivity; assumption.
Qed.

(* A binding the term does not mention is dropped when the context it leaves
   already mentions every variable the binding's scheme leaves free. *)
Theorem typing_drop_binding : forall D E p s G e T,
  typing D (E ++ (p ~ s) ++ G) e T ->
  p `notin` fv_exp e -> ftv_sch s [<=] ftv_ctx G -> frv_sch s [<=] frv_ctx G ->
  typing D (E ++ G) e T.
Proof.
  intros D E p s G e T H. exact (proj1 typing_drop_closed_mut D _ e T H E p s G eq_refl).
Qed.

Theorem typing_drop_closed : forall D E p s G e T,
  typing D (E ++ (p ~ s) ++ G) e T ->
  p `notin` fv_exp e -> ftv_sch s [=] {} -> frv_sch s [=] {} ->
  typing D (E ++ G) e T.
Proof.
  intros D E p s G e T H Hp Hs Hr. eapply typing_drop_binding; [ exact H | exact Hp | | ];
    [ rewrite Hs | rewrite Hr ]; fsetdec.
Qed.

(* ---- the group's record below a closed scheme ---- *)

Definition close_sch (D : denv) (T : typ) : scheme :=
  Sch (ftv_typ T) (frv_typ T) T (fun a => D a) (fun r => drk D r).

Lemma close_sch_closed : forall D T,
  ftv_sch (close_sch D T) [=] {} /\ frv_sch (close_sch D T) [=] {}.
Proof. intros D T. unfold ftv_sch, frv_sch, close_sch. simpl. split; fsetdec. Qed.

Lemma mono_more_gen : forall D T, sch_more_gen D (sch_mono T) (close_sch D T).
Proof.
  intros D T. unfold sch_more_gen, sch_mono, close_sch, ftv_sch, frv_sch. simpl.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - fsetdec.
  - fsetdec.
  - reflexivity.
  - intros a Ha. fsetdec.
  - intros a Ha Hn. split; [ fsetdec | reflexivity ].
  - intros r Hr. fsetdec.
  - intros r Hr Hn. split; [ fsetdec | reflexivity ].
Qed.

Lemma mono_below_closed : forall D p T G,
  ctx_le D ((p ~ sch_mono T) ++ G) ((p ~ close_sch D T) ++ G).
Proof.
  intros D p T G. apply ctx_le_cons; [ apply sch_more_gen_le; apply mono_more_gen | apply ctx_le_refl ].
Qed.

(* A term that does not mention a mono binding is typed without it. *)
Theorem typing_drop_mono : forall D p T G e T0,
  typing D ((p ~ sch_mono T) ++ G) e T0 -> p `notin` fv_exp e -> typing D G e T0.
Proof.
  intros D p T G e T0 H Hp.
  pose proof (typing_ctx_le _ _ _ _ _ H (mono_below_closed D p T G)) as H1.
  destruct (close_sch_closed D T) as [Ht Hr].
  exact (typing_drop_closed D nil p (close_sch D T) G e T0 H1 Hp Ht Hr).
Qed.

(* ---- the members of a group, as a run of fields ---- *)

Fixpoint fs_app (A B : fields) : fields :=
  match A with
  | fs_nil => B
  | fs_cons l e A' => fs_cons l e (fs_app A' B)
  | fs_meth l e A' => fs_meth l e (fs_app A' B)
  end.

Fixpoint row_app (R1 R2 : row) : row :=
  match R1 with
  | row_Ext l T R' => row_Ext l T (row_app R' R2)
  | row_Empty => R2
  | _ => R1
  end.

Lemma field_typing_app_inv : forall A B D G R,
  field_typing D G (fs_app A B) R ->
  exists RA RB, R = row_app RA RB /\ field_typing D G A RA /\ field_typing D G B RB.
Proof.
  induction A as [|l e A IH|l e A IH]; simpl; intros B D G R H.
  - exists row_Empty, R. split; [ reflexivity | split; [ | exact H ] ].
    apply FT_nil. exact (proj2 typing_uniq_mut _ _ _ _ H).
  - inversion H; subst. destruct (IH _ _ _ _ H7) as (RA & RB & -> & H1 & H2).
    exists (row_Ext l T RA), RB. split; [ reflexivity | split; [ eapply FT_cons; eauto | exact H2 ] ].
  - inversion H; subst. destruct (IH _ _ _ _ H7) as (RA & RB & -> & H1 & H2).
    exists (row_Ext l T RA), RB. split; [ reflexivity | split; [ eapply FT_meth; eauto | exact H2 ] ].
Qed.

Lemma field_typing_app : forall A B D G RA RB,
  field_typing D G A RA -> field_typing D G B RB ->
  field_typing D G (fs_app A B) (row_app RA RB).
Proof.
  induction A as [|l e A IH|l e A IH]; simpl; intros B D G RA RB HA HB.
  - inversion HA; subst. exact HB.
  - inversion HA; subst. eapply FT_cons; [ eauto | apply IH; eauto ].
  - inversion HA; subst. eapply FT_meth; [ eauto | apply IH; eauto ].
Qed.

(* The member of a group that no member names is typed in the context the
   group sits in, at the type its row gives it. *)
Theorem group_member_apart : forall D p R G A l m B,
  field_typing D ((p ~ sch_mono (typ_Record R)) ++ G) (fs_app A (fs_cons l m B)) R ->
  p `notin` fv_exp m ->
  exists RA Tm RB, R = row_app RA (row_Ext l Tm RB) /\
    field_typing D ((p ~ sch_mono (typ_Record R)) ++ G) A RA /\
    typing D G m Tm /\
    field_typing D ((p ~ sch_mono (typ_Record R)) ++ G) B RB.
Proof.
  intros D p R G A l m B H Hp.
  destruct (field_typing_app_inv _ _ _ _ _ H) as (RA & RM & HR & HA & HM).
  inversion HM; subst.
  exists RA, T, R0. split; [ reflexivity | split; [ exact HA | split; [ | assumption ] ] ].
  eapply typing_drop_mono; eassumption.
Qed.

(* Conversely a member typed in the group's context is typed under the
   group's name. *)
Theorem group_member_joined : forall D S p T G m Tm,
  supp_ok D S -> uniq ((p ~ sch_mono T) ++ G) -> typing D G m Tm ->
  typing D ((p ~ sch_mono T) ++ G) m Tm.
Proof.
  intros D S p T G m Tm HS Hu H.
  exact (typing_weaken D S nil (p ~ sch_mono T) G m Tm HS H Hu).
Qed.
