(* Moving an annotated derivation ([ptyping_annotated], Completeness/Loops/Annotated.v) to a
   pointwise equal kinding environment, to a context of equivalent schemes,
   and to another name for one of its context's variables.  The last is what
   lets one annotation serve every name a binder opens with: positions do not
   mention names, so renaming leaves [Sd] and [Sr] as they are. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Calculus.Subst.
Require Import Goat.Inference.Renaming.
Require Import Goat.Completeness.Loops.Equations.
Require Import Goat.Completeness.Loops.Annotated.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- the kinding environment ---- *)

Lemma inst_by_pw : forall D D2 st sr T s, denv_eq D D2 -> inst_by D st sr T s -> inst_by D2 st sr T s.
Proof.
  intros D D2 st sr T s H (A & B & C & E & Er & Hl).
  split; [ exact A | split; [ exact B | split; [ exact C | split; [ | split; [ | exact Hl ] ] ] ] ].
  - intros a Ha. eapply sat_pw; eauto.
  - intros r Hr. eapply rkok_pw; eauto.
Qed.

Lemma ext_env_pw : forall D D2 G Tm T1 k rk, denv_eq D D2 -> denv_eq (ext_env D G Tm T1 k rk) (ext_env D2 G Tm T1 k rk).
Proof. intros. unfold ext_env. apply extr_pw, ext_pw. assumption. Qed.

Lemma grp_env_pw : forall D D2 G R k rk, denv_eq D D2 -> denv_eq (grp_env_annotated D G R k rk) (grp_env_annotated D2 G R k rk).
Proof. intros. unfold grp_env_annotated. apply extr_pw, ext_pw. assumption. Qed.

Theorem ptyping_pw_mut :
  (forall D G A u e T Sd Sr, ptyping_annotated D G A u e T Sd Sr ->
     forall D2, denv_eq D D2 -> ptyping_annotated D2 G A u e T Sd Sr) /\
  (forall D G A u i fs R Sd Sr, pftyping D G A u i fs R Sd Sr ->
     forall D2, denv_eq D D2 -> pftyping D2 G A u i fs R Sd Sr) /\
  (forall D G A u w Ts T i ars Sd Sr, parms D G A u w Ts T i ars Sd Sr ->
     forall D2, denv_eq D D2 -> parms D2 G A u w Ts T i ars Sd Sr).
Proof.
  apply ptyping_mutind; intros.
  - eapply P_Var_annotated; eauto using inst_by_pw.
  - eapply P_Num_annotated; eauto using sat_pw.
  - eapply P_Dec_annotated; eauto.
  - eapply P_True_annotated; eauto.
  - eapply P_False_annotated; eauto.
  - eapply P_Abs_annotated; eauto.
  - eapply P_App_annotated; eauto.
  - eapply P_Let_annotated; eauto using ext_env_pw.
  - eapply P_LetMono_annotated; eauto.
  - eapply P_Letrec; eauto using grp_env_pw.
  - eapply P_Record; eauto.
  - eapply P_Obj; eauto.
  - eapply P_Proj; eauto.
  - eapply P_ConvD; eauto using teqD_pw.
  - eapply P_Unit_annotated; eauto.
  - eapply P_Str_annotated; eauto.
  - eapply P_If_annotated; eauto.
  - eapply P_ToFloat_annotated; eauto using sat_pw.
  - eapply P_Bin; eauto using bin_sig_pw.
  - eapply P_Spread; eauto.
  - eapply P_SpreadL; eauto. rewrite <- (rlacksD_pw D D2 l R); auto.
  - eapply P_Restrict; eauto.
  - eapply P_Fold; eauto.
  - eapply P_Unfold; eauto.
  - eapply P_Con; eauto.
  - eapply P_Match; eauto.
  - eapply PF_nil; eauto.
  - eapply PF_cons; eauto.
  - eapply PF_meth; eauto.
  - eapply PA_nil.
  - eapply PA_else; eauto.
  - eapply PA_cons; eauto.
Qed.

Lemma ptyping_pw_annotated_ren : forall D D2 G A u e T Sd Sr, ptyping_annotated D G A u e T Sd Sr -> denv_eq D D2 ->
  ptyping_annotated D2 G A u e T Sd Sr.
Proof. intros. eapply (proj1 ptyping_pw_mut); eauto. Qed.

Lemma pftyping_pw : forall D D2 G A u i fs R Sd Sr, pftyping D G A u i fs R Sd Sr -> denv_eq D D2 ->
  pftyping D2 G A u i fs R Sd Sr.
Proof. intros. eapply (proj1 (proj2 ptyping_pw_mut)); eauto. Qed.

(* ---- equivalent schemes in the context ---- *)

Lemma inst_by_sch_equiv : forall D st sr T s s', sch_equiv s s' -> inst_by D st sr T s -> inst_by D st sr T s'.
Proof.
  intros D st sr T s s' [Htq [Hrq [Hbody [Hsk Hrk]]]] [Ht [Hr [Heq [Hk [Hkr Hl]]]]].
  split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
  - intros a Ha. apply Ht. fsetdec.
  - intros r Hr0. apply Hr. fsetdec.
  - rewrite <- Hbody. exact Heq.
  - intros a Ha. assert (Hs : a `in` s_tq s) by (apply Htq; exact Ha).
    rewrite <- (Hsk a Hs). apply Hk. exact Hs.
  - intros q Hq0. assert (Hs : q `in` s_rq s) by (apply Hrq; exact Hq0).
    rewrite <- (Hrk q Hs). apply Hkr. exact Hs.
  - exact Hl.
Qed.

Lemma ext_env_ctx : forall D G G' Tm T1 k rk, ctx_equiv G G' ->
  denv_eq (ext_env D G Tm T1 k rk) (ext_env D G' Tm T1 k rk).
Proof.
  intros D G G' Tm T1 k rk H.
  assert (Hf : ftv_ctx G [=] ftv_ctx G') by (intro z; apply (ctx_equiv_Ftv _ _ z H)).
  assert (Hfr : frv_ctx G [=] frv_ctx G') by (intro z; apply (ctx_equiv_Frv _ _ z H)).
  unfold ext_env. eapply denv_eq_trans; [ apply extr_pw, ext_set_eq_d | apply extr_set_eq ];
    rewrite ?ftv_pin_ctx, ?frv_pin_ctx, ?Hf, ?Hfr; reflexivity.
Qed.

Lemma grp_env_ctx : forall D G G' R k rk, ctx_equiv G G' ->
  denv_eq (grp_env_annotated D G R k rk) (grp_env_annotated D G' R k rk).
Proof.
  intros D G G' R k rk H.
  assert (Hf : ftv_ctx G [=] ftv_ctx G') by (intro z; apply (ctx_equiv_Ftv _ _ z H)).
  assert (Hfr : frv_ctx G [=] frv_ctx G') by (intro z; apply (ctx_equiv_Frv _ _ z H)).
  unfold grp_env_annotated. eapply denv_eq_trans; [ apply extr_pw, ext_set_eq_d | apply extr_set_eq ];
    rewrite ?Hf, ?Hfr; reflexivity.
Qed.

Theorem ptyping_sch_equiv_ctx_mut :
  (forall D G A u e T Sd Sr, ptyping_annotated D G A u e T Sd Sr ->
     forall G', ctx_equiv G G' -> ptyping_annotated D G' A u e T Sd Sr) /\
  (forall D G A u i fs R Sd Sr, pftyping D G A u i fs R Sd Sr ->
     forall G', ctx_equiv G G' -> pftyping D G' A u i fs R Sd Sr) /\
  (forall D G A u w Ts T i ars Sd Sr, parms D G A u w Ts T i ars Sd Sr ->
     forall G', ctx_equiv G G' -> parms D G' A u w Ts T i ars Sd Sr).
Proof.
  apply ptyping_mutind; intros.
  - destruct (ctx_equiv_binds _ _ _ _ H b) as [s' [Hb' Heq]].
    apply P_Var_annotated with (s := s') (st := st) (sr := sr); eauto using ctx_equiv_uniq, inst_by_sch_equiv.
  - eapply P_Num_annotated; eauto using ctx_equiv_uniq.
  - eapply P_Dec_annotated; eauto using ctx_equiv_uniq.
  - eapply P_True_annotated; eauto using ctx_equiv_uniq.
  - eapply P_False_annotated; eauto using ctx_equiv_uniq.
  - apply P_Abs_annotated with (L := L); auto. intros x Hx. apply H; auto. apply ctx_equiv_cons; auto using sch_equiv_refl.
  - eapply P_App_annotated; eauto.
  - apply P_Let_annotated with (L := L) (T1 := T1) (k := k) (rk := rk) (Tm := Tm); auto.
    + assert (Hf : ftv_ctx G [=] ftv_ctx G') by (intro z; apply (ctx_equiv_Ftv _ _ z H1)).
      intros Hc a0 Ha0. apply (l Hc a0). rewrite !ftv_pin_ctx in *. fsetdec.
    + eapply ptyping_pw_annotated_ren; [ apply H; exact H1 | apply ext_env_ctx; exact H1 ].
    + intros x Hx. apply H0; auto.
      apply ctx_equiv_cons; auto. apply gen_ctx_equiv; auto.
      unfold pin_ctx. apply ctx_equiv_cons; [ apply sch_equiv_refl | exact H1 ].
  - apply P_LetMono_annotated with (L := L) (T1 := T1); auto.
    intros x Hx. apply H0; auto. apply ctx_equiv_cons; auto using sch_equiv_refl.
  - apply P_Letrec with (L := L) (R := R) (k := k) (rk := rk); auto.
    + intros p1 Hp1. eapply pftyping_pw; [ apply H; auto; apply ctx_equiv_cons; auto using sch_equiv_refl | ].
      apply grp_env_ctx. assumption.
    + intros p1 Hp1. apply H0; auto. apply ctx_equiv_cons; auto. apply gen_ctx_equiv; auto.
  - eapply P_Record; eauto.
  - eapply P_Obj; eauto.
  - eapply P_Proj; eauto.
  - eapply P_ConvD; eauto.
  - eapply P_Unit_annotated; eauto using ctx_equiv_uniq.
  - eapply P_Str_annotated; eauto using ctx_equiv_uniq.
  - eapply P_If_annotated; eauto.
  - eapply P_ToFloat_annotated; eauto.
  - eapply P_Bin; eauto.
  - eapply P_Spread; eauto.
  - eapply P_SpreadL; eauto.
  - eapply P_Restrict; eauto.
  - eapply P_Fold; eauto.
  - eapply P_Unfold; eauto.
  - eapply P_Con; eauto.
  - eapply P_Match; eauto.
  - eapply PF_nil; eauto using ctx_equiv_uniq.
  - eapply PF_cons; eauto.
  - eapply PF_meth; eauto.
  - eapply PA_nil.
  - eapply PA_else; eauto.
  - apply PA_cons with (L := L); auto.
    intros x Hx. apply H; auto. apply ctx_equiv_cons; auto using sch_equiv_refl.
Qed.

Lemma ptyping_sch_equiv_ctx : forall D G G' A u e T Sd Sr, ptyping_annotated D G A u e T Sd Sr -> ctx_equiv G G' ->
  ptyping_annotated D G' A u e T Sd Sr.
Proof. intros. eapply (proj1 ptyping_sch_equiv_ctx_mut); eauto. Qed.

(* ---- renaming a variable of the context ---- *)

Definition pa_ren (x y : atom) (A : pa) : pa :=
  map (fun zu => (if eq_dec (fst zu) x then y else fst zu, snd zu)) A.

Lemma pa_get_ren_new : forall x y A, ~ In y (map fst A) -> pa_get y (pa_ren x y A) = pa_get x A.
Proof.
  intros x y A Hy. induction A as [|[z v] A IH]; [ reflexivity | ].
  cbn [pa_ren map fst snd pa_get] in *. fold (pa_ren x y A).
  destruct (eq_dec z x) as [->|Hzx].
  - destruct (eq_dec y y); [ | contradiction ]. destruct (eq_dec x x); [ reflexivity | contradiction ].
  - destruct (eq_dec y z) as [->|Hyz]; [ exfalso; apply Hy; left; reflexivity | ].
    destruct (eq_dec x z) as [->|Hxz]; [ contradiction | ]. apply IH. intros Hc. apply Hy. right. exact Hc.
Qed.

Lemma pa_get_ren_other : forall x y z A, z <> x -> z <> y -> pa_get z (pa_ren x y A) = pa_get z A.
Proof.
  intros x y z A Hzx Hzy. induction A as [|[w v] A IH]; [ reflexivity | ].
  cbn [pa_ren map fst snd pa_get] in *. fold (pa_ren x y A).
  destruct (eq_dec w x) as [->|Hwx].
  - destruct (eq_dec z y); [ contradiction | ]. destruct (eq_dec z x); [ contradiction | exact IH ].
  - destruct (eq_dec z w); [ reflexivity | exact IH ].
Qed.

Lemma pa_ren_cons : forall x y z v A, z <> x -> pa_ren x y ((z, v) :: A) = (z, v) :: pa_ren x y A.
Proof. intros. cbn [pa_ren map fst snd]. destruct (eq_dec z x); [ contradiction | reflexivity ]. Qed.

Lemma is_gen_subst_var_mut :
  (forall e y x, is_gen_value (subst_exp (e_fvar_f y) x e) = is_gen_value e) /\
  (forall fs y x, is_gen_fields (subst_fields (e_fvar_f y) x fs) = is_gen_fields fs) /\
  (forall (ars : arms) (y x : atom), True).
Proof.
  apply exp_fields_mutind; intros; cbn [subst_exp subst_fields is_gen_value is_gen_fields];
    repeat match goal with H : forall _ _, _ = _ |- _ => rewrite H; clear H end; try reflexivity; try exact I.
  all: destruct (eq_var _ _); reflexivity.
Qed.

Lemma let_pa_subst : forall e1 y x z u A, z <> x ->
  let_pa (subst_exp (e_fvar_f y) x e1) z u (pa_ren x y A) = pa_ren x y (let_pa e1 z u A).
Proof.
  intros. unfold let_pa. rewrite (proj1 is_gen_subst_var_mut).
  destruct (is_gen_value e1); [ symmetry; apply pa_ren_cons; assumption | reflexivity ].
Qed.

Lemma let_pa_dom : forall e1 y z u A, z <> y -> ~ In y (map fst A) -> ~ In y (map fst (let_pa e1 z u A)).
Proof.
  intros. unfold let_pa. destruct (is_gen_value e1); [ | assumption ].
  cbn [map fst]. intros [Hc|Hc]; [ congruence | contradiction ].
Qed.

Lemma pmeths_marks : forall Sd u Rs i fs R fs', pmeths Sd u Rs i fs R -> marks fs = marks fs' ->
  pmeths Sd u Rs i fs' R.
Proof.
  intros Sd u Rs i fs R fs' H. revert fs'. induction H; intros fs' Hm;
    destruct fs'; cbn [marks] in Hm; try discriminate; inversion Hm; subst; econstructor; eauto.
Qed.

Ltac shape_ctx z :=
  match goal with |- context [ (z ~ ?s) ++ ?G2 ++ ?M ] =>
    replace ((z ~ s) ++ G2 ++ M) with (((z ~ s) ++ G2) ++ M) by (rewrite <- app_assoc; reflexivity)
  end.

Theorem ptyping_rename_var_mut : forall x y sc G1,
  (forall D Gm A u e T Sd Sr, ptyping_annotated D Gm A u e T Sd Sr -> forall G2,
     Gm = G2 ++ (x ~ sc) ++ G1 -> y `notin` dom Gm -> ~ In y (map fst A) ->
     ptyping_annotated D (G2 ++ (y ~ sc) ++ G1) (pa_ren x y A) u (subst_exp (e_fvar_f y) x e) T Sd Sr) /\
  (forall D Gm A u i fs R Sd Sr, pftyping D Gm A u i fs R Sd Sr -> forall G2,
     Gm = G2 ++ (x ~ sc) ++ G1 -> y `notin` dom Gm -> ~ In y (map fst A) ->
     pftyping D (G2 ++ (y ~ sc) ++ G1) (pa_ren x y A) u i (subst_fields (e_fvar_f y) x fs) R Sd Sr) /\
  (forall D Gm A u w Ts T i ars Sd Sr, parms D Gm A u w Ts T i ars Sd Sr -> forall G2,
     Gm = G2 ++ (x ~ sc) ++ G1 -> y `notin` dom Gm -> ~ In y (map fst A) ->
     parms D (G2 ++ (y ~ sc) ++ G1) (pa_ren x y A) u w Ts T i (subst_arms (e_fvar_f y) x ars) Sd Sr).
Proof.
  intros x y sc G1.
  apply ptyping_mutind.
  - (* P_Var_annotated *)
    intros D G A u z s T st sr Sd Sr Hu Hb Hi Ha Hc G2 Hg Hy HA. subst G.
    destruct (binds_rename_mid G2 G1 x y z sc s Hb Hu) as [[-> [-> Hb']]|[Hne Hb']].
    + rewrite subst_self. eapply P_Var_annotated; [ eapply uniq_rename_mid; eauto | exact Hb' | exact Hi | exact Ha | ].
      intros u0 Hg. rewrite pa_get_ren_new in Hg by exact HA. exact (Hc u0 Hg).
    + rewrite subst_neq by congruence.
      assert (Hzy : z <> y) by (intros ->; apply Hy; eapply binds_In; exact Hb).
      eapply P_Var_annotated; [ eapply uniq_rename_mid; eauto | exact Hb' | exact Hi | exact Ha | ].
      intros u0 Hg. rewrite pa_get_ren_other in Hg by assumption. exact (Hc u0 Hg).
  - intros D G A u n T Sd Sr Hu Hs Ha G2 Hg Hy HA. subst G. apply P_Num_annotated; [ eapply uniq_rename_mid; eauto | exact Hs | exact Ha ].
  - intros D G A u d Sd Sr Hu Ha G2 Hg Hy HA. subst G. apply P_Dec_annotated; [ eapply uniq_rename_mid; eauto | exact Ha ].
  - intros D G A u Sd Sr Hu Ha G2 Hg Hy HA. subst G. apply P_True_annotated; [ eapply uniq_rename_mid; eauto | exact Ha ].
  - intros D G A u Sd Sr Hu Ha G2 Hg Hy HA. subst G. apply P_False_annotated; [ eapply uniq_rename_mid; eauto | exact Ha ].
  - (* P_Abs_annotated *)
    intros L D G A u e T1 T2 Sd Sr Hb IH Harg Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    apply P_Abs_annotated with (L := L `union` {{x}} `union` {{y}}); [ | exact Harg | exact Ha ].
    intros z Hz.
    pose proof (IH z ltac:(fsetdec) ((z ~ sch_mono T1) ++ G2) ltac:(rewrite <- app_assoc; reflexivity)
                  ltac:(simpl in *; fsetdec) HA) as IH'.
    rewrite (subst_open_var e (e_fvar_f y) x z ltac:(fsetdec) (lc_fvar_f y)) in IH'.
    rewrite <- app_assoc in IH'. exact IH'.
  - (* P_App_annotated *)
    intros D G A u e1 e2 T1 T2 Sd Sr H1 IH1 H2 IH2 Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_App_annotated; [ eapply IH1 | eapply IH2 | exact Ha ]; eauto.
  - (* P_Let_annotated *)
    intros L D G A u e1 e2 T1 T2 k rk Tm Sd Sr Hgv Hlp H1 IH1 Hb IH2 Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    apply P_Let_annotated with (L := L `union` {{x}} `union` {{y}}) (T1 := T1) (k := k) (rk := rk) (Tm := Tm);
      [ apply is_gen_subst; [ reflexivity | exact Hgv ] | | | | exact Ha ].
    + pose proof (ftv_ctx_swap_mid G2 G1 x y sc) as Hsw.
      intros Hc a Hai. apply (Hlp (let_open_subst _ _ _ Hc) a).
      rewrite !ftv_pin_ctx in *. fsetdec.
    + eapply ptyping_pw_annotated_ren; [ eapply IH1; eauto | ].
      unfold ext_env.
      apply denv_eq_trans with (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (G2 ++ (y ~ sc) ++ G1)))) k)
                                 (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (G2 ++ (x ~ sc) ++ G1)))) rk).
      * apply extr_pw. apply ext_set_eq_d. rewrite !ftv_pin_ctx, (ftv_ctx_swap_mid G2 G1 x y sc). reflexivity.
      * apply extr_set_eq. rewrite !frv_pin_ctx, (frv_ctx_swap_mid G2 G1 x y sc). reflexivity.
    + intros z Hz.
      assert (Hzx : z <> x) by fsetdec.
      assert (HA' : ~ In y (map fst ((z, 0 :: u) :: A))) by (cbn [map fst]; intros [Hc|Hc]; [ fsetdec | contradiction ]).
      pose proof (IH2 z ltac:(fsetdec) ((z ~ gen (pin_ctx Tm (G2 ++ (x ~ sc) ++ G1)) T1 k rk) ++ G2)
                    ltac:(rewrite <- app_assoc; reflexivity) ltac:(simpl in *; fsetdec) HA') as IH'.
      rewrite (subst_open_var e2 (e_fvar_f y) x z Hzx (lc_fvar_f y)) in IH'.
      rewrite <- app_assoc in IH'. rewrite pa_ren_cons in IH' by exact Hzx.
      eapply ptyping_sch_equiv_ctx; [ exact IH' | ].
      apply ctx_equiv_cons; [ apply gen_pin_swap_mid | apply ctx_equiv_refl ].
  - (* P_LetMono_annotated *)
    intros L D G A u e1 e2 T1 T2 Sd Sr H1 IH1 Hb IH2 Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    apply P_LetMono_annotated with (L := L `union` {{x}} `union` {{y}}) (T1 := T1); [ eapply IH1; eauto | | exact Ha ].
    intros z Hz.
    assert (Hzx : z <> x) by fsetdec.
    pose proof (IH2 z ltac:(fsetdec) ((z ~ sch_mono T1) ++ G2) ltac:(rewrite <- app_assoc; reflexivity)
                  ltac:(simpl in *; fsetdec) (let_pa_dom e1 y z u A ltac:(fsetdec) HA)) as IH'.
    rewrite (subst_open_var e2 (e_fvar_f y) x z Hzx (lc_fvar_f y)) in IH'.
    rewrite <- app_assoc in IH'. rewrite let_pa_subst by exact Hzx. exact IH'.
  - (* P_Letrec *)
    intros L D G A u fs e2 R T k rk Sd Sr Hfg Hf IHf Hgrp Hb IH2 Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    apply P_Letrec with (L := L `union` {{x}} `union` {{y}}) (R := R) (k := k) (rk := rk);
      [ apply fn_group_subst; exact Hfg | | exact Hgrp | | exact Ha ].
    + intros z Hz.
      assert (Hzx : z <> x) by fsetdec.
      pose proof (IHf z ltac:(fsetdec) ((z ~ sch_mono (typ_Record R)) ++ G2) ltac:(rewrite <- app_assoc; reflexivity)
                    ltac:(simpl in *; fsetdec) HA) as IH'.
      rewrite (subst_open_fields_var fs (e_fvar_f y) x z Hzx (lc_fvar_f y)) in IH'.
      rewrite <- app_assoc in IH'.
      eapply pftyping_pw; [ exact IH' | ].
      unfold grp_env_annotated.
      apply denv_eq_trans with (D2 := extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx (G2 ++ (y ~ sc) ++ G1))) k)
                                 (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx (G2 ++ (x ~ sc) ++ G1))) rk).
      * apply extr_pw. apply ext_set_eq_d. rewrite (ftv_ctx_swap_mid G2 G1 x y sc). reflexivity.
      * apply extr_set_eq. rewrite (frv_ctx_swap_mid G2 G1 x y sc). reflexivity.
    + intros z Hz.
      assert (Hzx : z <> x) by fsetdec.
      assert (HA' : ~ In y (map fst ((z, 0 :: u) :: A))) by (cbn [map fst]; intros [Hc|Hc]; [ fsetdec | contradiction ]).
      pose proof (IH2 z ltac:(fsetdec) ((z ~ gen (G2 ++ (x ~ sc) ++ G1) (typ_Record R) k rk) ++ G2)
                    ltac:(rewrite <- app_assoc; reflexivity) ltac:(simpl in *; fsetdec) HA') as IH'.
      rewrite (subst_open_var e2 (e_fvar_f y) x z Hzx (lc_fvar_f y)) in IH'.
      rewrite <- app_assoc in IH'. rewrite pa_ren_cons in IH' by exact Hzx.
      eapply ptyping_sch_equiv_ctx; [ exact IH' | ].
      apply ctx_equiv_cons; [ apply gen_swap_mid | apply ctx_equiv_refl ].
  - (* P_Record *)
    intros D G A u fs R Sd Sr Hf IH Hnm Hd Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    apply P_Record; [ eapply IH; eauto | rewrite (no_meth_marks _ _ (marks_subst_fields fs (e_fvar_f y) x)); exact Hnm
                    | rewrite labels_subst_fields; exact Hd | exact Ha ].
  - (* P_Obj *)
    intros D G A u fs R Rt Sd Sr Hf IH Hms Hd Ht Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    apply P_Obj with (Rt := Rt); [ eapply IH; eauto | eapply pmeths_marks; [ exact Hms | symmetry; apply marks_subst_fields ]
                                | rewrite labels_subst_fields; exact Hd | exact Ht | exact Ha ].
  - intros D G A u e l T R Sd Sr Ht IH Hr Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_Proj; [ eapply IH; eauto | exact Hr | exact Ha ].
  - intros D G A u e T T' Sd' Sd Sr Ht IH Hteq Hq Ha G2 Hg Hy HA. subst G.
    eapply P_ConvD; [ eapply IH; eauto | exact Hteq | exact Hq | exact Ha ].
  - intros D G A u Sd Sr Hu Ha G2 Hg Hy HA. subst G. apply P_Unit_annotated; [ eapply uniq_rename_mid; eauto | exact Ha ].
  - intros D G A u q Sd Sr Hu Ha G2 Hg Hy HA. subst G. apply P_Str_annotated; [ eapply uniq_rename_mid; eauto | exact Ha ].
  - intros D G A u e1 e2 e3 T Sd Sr H1 IH1 H2 IH2 H3 IH3 Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    apply P_If_annotated; [ eapply IH1 | eapply IH2 | eapply IH3 | exact Ha ]; eauto.
  - intros D G A u e T Sd Sr Ht IH Hs Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_ToFloat_annotated; [ eapply IH; eauto | exact Hs | exact Ha ].
  - intros D G A u e1 o e2 T1 T2 T Sd Sr H1 IH1 H2 IH2 Hs Ho Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_Bin; [ eapply IH1 | eapply IH2 | exact Hs | exact Ho | exact Ha ]; eauto.
  - intros D G A u e1 l e2 P T R Sd Sr H1 IH1 H2 IH2 Hp Hf Hr Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_Spread; [ eapply IH1 | eapply IH2 | exact Hp | exact Hf | exact Hr | exact Ha ]; eauto.
  - intros D G A u e1 l e2 T R Sd Sr H1 IH1 Hl H2 IH2 Hp Hf Hr Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_SpreadL; [ eapply IH1 | exact Hl | eapply IH2 | exact Hp | exact Hf | exact Hr | exact Ha ]; eauto.
  - intros D G A u e l R0 T R Sd Sr Ht IH Hrm Hf Hr Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_Restrict; [ eapply IH; eauto | exact Hrm | exact Hf | exact Hr | exact Ha ].
  - intros D G A u e B Sd Sr Hlc Hgd Ht IH Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_Fold; [ exact Hlc | exact Hgd | eapply IH; eauto | exact Ha ].
  - intros D G A u e B Sd Sr Hlc Hgd Ht IH Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_Unfold; [ exact Hlc | exact Hgd | eapply IH; eauto | exact Ha ].
  - intros D G A u w tg e Ts Sd Sr Hlt Ht IH Hp Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_Con; [ exact Hlt | eapply IH; eauto | exact Hp | exact Ha ].
  - intros D G A u w Ts e ars T Sd Sr Ht IHe Hwf Harm IHarm Hp Ha G2 Hg Hy HA. subst G. cbn [subst_exp].
    eapply P_Match; [ eapply IHe; eauto | apply arms_wf_subst; exact Hwf | eapply IHarm; eauto | exact Hp | exact Ha ].
  - intros D G A u i Sd Sr Hu G2 Hg Hy HA. subst G. cbn [subst_fields]. apply PF_nil. eapply uniq_rename_mid; eauto.
  - intros D G A u i l e T fs R Sd Sr Ht IH1 Hf IH2 G2 Hg Hy HA. subst G. cbn [subst_fields].
    eapply PF_cons; [ eapply IH1 | eapply IH2 ]; eauto.
  - intros D G A u i l e T fs R Sd Sr Ht IH1 Hf IH2 G2 Hg Hy HA. subst G. cbn [subst_fields].
    eapply PF_meth; [ eapply IH1 | eapply IH2 ]; eauto.
  - intros. cbn [subst_arms]. apply PA_nil.
  - intros D G A u w Ts T i e Sd Sr Ht IH G2 Hg Hy HA. subst G. cbn [subst_arms].
    apply PA_else. eapply IH; eauto.
  - intros L D G A u w Ts T i tg e rest Sd Sr Hb IH Hr IHr G2 Hg Hy HA. subst G. cbn [subst_arms].
    apply PA_cons with (L := L `union` {{x}} `union` {{y}}); [ | eapply IHr; eauto ].
    intros z Hz.
    pose proof (IH z ltac:(fsetdec) ((z ~ sch_mono (tag_payload w Ts tg)) ++ G2)
                  ltac:(rewrite <- app_assoc; reflexivity) ltac:(simpl in *; fsetdec) HA) as IH'.
    rewrite (subst_open_var e (e_fvar_f y) x z ltac:(fsetdec) (lc_fvar_f y)) in IH'.
    rewrite <- app_assoc in IH'. exact IH'.
Qed.

Lemma pa_ren_fresh : forall x y A, ~ In x (map fst A) -> pa_ren x y A = A.
Proof.
  intros x y A Hx. induction A as [|[z v] A IH]; [ reflexivity | ].
  cbn [pa_ren map fst snd] in *. fold (pa_ren x y A).
  destruct (eq_dec z x) as [->|_]; [ exfalso; apply Hx; left; reflexivity | ].
  rewrite IH; [ reflexivity | intros Hc; apply Hx; right; exact Hc ].
Qed.

(* The form a binder needs: a derivation of the body_equations opened at [x], with
   [x] bound in [A] to [v] or not at all, carries over to any other fresh
   name, with the same annotation. *)
Lemma ptyping_rename_var : forall D G A A' x y sc u e T Sd Sr,
  ptyping_annotated D ((x ~ sc) ++ G) (A' ++ A) u (open_exp_wrt_exp e (e_fvar_f x)) T Sd Sr ->
  x `notin` fv_exp e -> y `notin` dom G -> y <> x ->
  ~ In x (map fst A) -> ~ In y (map fst A) -> map fst A' = [] \/ map fst A' = [x] ->
  ptyping_annotated D ((y ~ sc) ++ G) (pa_ren x y A' ++ A) u (open_exp_wrt_exp e (e_fvar_f y)) T Sd Sr.
Proof.
  intros D G A A' x y sc u e T Sd Sr Hty Hx Hy Hne HxA HyA HA'.
  pose proof (proj1 (ptyping_rename_var_mut x y sc G) _ _ _ _ _ _ _ _ Hty nil eq_refl) as H.
  simpl in H. rewrite (subst_intro e x (e_fvar_f y) Hx).
  assert (Hm : pa_ren x y (A' ++ A) = pa_ren x y A' ++ A)
    by (rewrite (map_app _ A' A : pa_ren x y (A' ++ A) = pa_ren x y A' ++ pa_ren x y A), (pa_ren_fresh x y A HxA);
        reflexivity).
  rewrite <- Hm. apply H; [ fsetdec | ].
  rewrite map_app. intros Hc. apply in_app_or in Hc as [Hc|Hc]; [ | contradiction ].
  destruct HA' as [E|E]; rewrite E in Hc; [ destruct Hc | destruct Hc as [Hc|[]]; congruence ].
Qed.

Lemma pftyping_rename_var : forall D G A x y sc u i fs R Sd Sr,
  pftyping D ((x ~ sc) ++ G) A u i (open_fields_wrt_exp fs (e_fvar_f x)) R Sd Sr ->
  x `notin` fv_fields fs -> y `notin` dom G -> y <> x ->
  ~ In x (map fst A) -> ~ In y (map fst A) ->
  pftyping D ((y ~ sc) ++ G) A u i (open_fields_wrt_exp fs (e_fvar_f y)) R Sd Sr.
Proof.
  intros D G A x y sc u i fs R Sd Sr Hty Hx Hy Hne HxA HyA.
  pose proof (proj1 (proj2 (ptyping_rename_var_mut x y sc G)) _ _ _ _ _ _ _ _ _ Hty nil eq_refl) as H.
  simpl in H. rewrite (subst_intro_fields fs x (e_fvar_f y) Hx).
  rewrite <- (pa_ren_fresh x y A HxA). apply H; [ fsetdec | exact HyA ].
Qed.
