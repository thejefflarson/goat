(* Typing inversion up to conversion. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.   (* exp_fields_mutind *)
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Num.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Presence.
Require Import Goat.Calculus.RecordArithmetic.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Calculus.Conversion.
Require Import Stdlib.Lists.List.
From Stdlib Require Import Lia.
Require Import Goat.Soundness.LocallyNameless.
Require Import Goat.Soundness.CanonicalForms.
Require Import Goat.Soundness.Progress.

(* ================================================================== *)
(* Typing inversion up to conversion (the T-Conv "induction tax",       *)
(* docs/semantics.md section 9).  Each lemma peels any trailing          *)
(* conversions off a derivation whose subject has a known head.          *)
(* ================================================================== *)

(* Inversion for a call, up to conversion. *)
Lemma app_inv : forall D G e1 e2 T,
  typing D G (e_app e1 e2) T ->
  exists A B, typing D G e1 (typ_Arrow A B) /\ typing D G e2 A /\ teqD D B T.
Proof.
  intros D G e1 e2 T H. remember (e_app e1 e2) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_App *) inversion He; subst. exists T1, T2.
    repeat split; auto using teqD_refl.
  - (* T_Conv *) destruct (IHtyping He) as [A [B [Hty1 [Hty2 Hb]]]].
    exists A, B. repeat split; try assumption. eauto using teqD_trans.
Qed.

Lemma abs_inv : forall D G e T,
  typing D G (e_abs e) T ->
  exists (L : vars) T1 T2,
    (forall x, x `notin` L ->
       typing D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e (e_fvar_f x)) T2) /\
    teqD D (typ_Arrow T1 T2) T.
Proof.
  intros D G e T H. remember (e_abs e) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Abs *) inversion He; subst. exists L, T1, T2.
    split; auto using teqD_refl.
  - (* T_Conv *) destruct (IHtyping He) as [L [T1 [T2 [Hbody Hteq]]]].
    exists L, T1, T2. split; try assumption. eauto using teqD_trans.
Qed.

(* A [let] is typed either with its binding generalized (it is a syntactic
   value) or monomorphic. *)
Lemma let_inv : forall D G e1 e2 T,
  typing D G (e_let e1 e2) T ->
  exists (L : vars) T1 T2,
    ((is_gen_value e1 = true /\ exists (k : sort_fn) (rk : rkind_fn) (Tm : typ),
      lit_pinned e1 (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k /\
      typing (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm G))) k)
                   (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm G))) rk) G e1 T1 /\
      forall x, x `notin` L ->
        typing D ((x ~ gen (pin_ctx Tm G) T1 k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) \/
     (typing D G e1 T1 /\
      forall x, x `notin` L ->
        typing D ((x ~ sch_mono T1) ++ G) (open_exp_wrt_exp e2 (e_fvar_f x)) T2)) /\
    teqD D T2 T.
Proof.
  intros D G e1 e2 T H. remember (e_let e1 e2) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Let *) inversion He; subst. exists L, T1, T2.
    split; [ left; split; [ assumption | exists k, rk, Tm; auto ] | apply teqD_refl ].
  - (* T_LetMono *) inversion He; subst. exists L, T1, T2.
    split; [ right; auto | apply teqD_refl ].
  - (* T_Conv *) destruct (IHtyping He) as [L [T1 [T2 [Hbody Hteq]]]].
    exists L, T1, T2. split; [ assumption | eauto using teqD_trans ].
Qed.

Lemma letrec_inv : forall D G fs e2 T,
  typing D G (e_letrec fs e2) T ->
  exists (L : vars) R T2 (k : sort_fn) (rk : rkind_fn),
    fn_group fs /\
    (forall p, p `notin` L ->
       field_typing (extr (ext D (AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)) k)
                          (AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G)) rk)
         ((p ~ sch_mono (typ_Record R)) ++ G)
         (open_fields_wrt_exp fs (e_fvar_f p)) R) /\
    (forall p, p `notin` L ->
       typing D ((p ~ gen G (typ_Record R) k rk) ++ G) (open_exp_wrt_exp e2 (e_fvar_f p)) T2) /\
    teqD D T2 T.
Proof.
  intros D G fs e2 T H. remember (e_letrec fs e2) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Letrec *) inversion He; subst. exists L, R, T, k, rk.
    repeat split; auto using teqD_refl.
  - (* T_Conv *) destruct (IHtyping He) as [L [R [T2 [kk [rkk [Hfg [Hfs [Hbody Hteq]]]]]]]].
    exists L, R, T2, kk, rkk. repeat split; try assumption. eauto using teqD_trans.
Qed.

Lemma proj_inv : forall D G e l T,
  typing D G (e_proj e l) T ->
  exists T0 R, typing D G e (typ_Record (row_Ext l T0 R)) /\ teqD D T0 T.
Proof.
  intros D G e l T H. remember (e_proj e l) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Proj *) inversion He; subst. exists T, R.
    split; auto using teqD_refl.
  - (* T_Conv *) destruct (IHtyping He) as [T0 [R [Hty Hteq]]].
    exists T0, R. split; try assumption. eauto using teqD_trans.
Qed.

Lemma rec_inv : forall D G fs T,
  typing D G (e_rec fs) T ->
  exists R, field_typing D G fs R /\ teqD D (typ_Record R) T.
Proof.
  intros D G fs T H. remember (e_rec fs) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Record *) inversion He; subst. exists R.
    split; auto using teqD_refl.
  - (* T_Obj *) inversion He; subst. exists R.
    split; auto using teqD_refl.
  - (* T_Conv *) destruct (IHtyping He) as [R [Hft Hteq]].
    exists R. split; try assumption. eauto using teqD_trans.
Qed.

Lemma rec_inv_ok : forall D G fs T,
  typing D G (e_rec fs) T ->
  exists R, field_typing D G fs R /\ rec_ok fs R /\ NoDup (fs_labels fs) /\ teqD D (typ_Record R) T.
Proof.
  intros D G fs T H. remember (e_rec fs) as e0 eqn:He.
  induction H; try discriminate He.
  - inversion He; subst. exists R. repeat split; auto using teqD_refl. left. assumption.
  - inversion He; subst. exists R. repeat split; auto using teqD_refl. right. exists Rt. assumption.
  - destruct (IHtyping He) as [R [Hft [Hok [Hd Hteq]]]].
    exists R. repeat split; try assumption. eauto using teqD_trans.
Qed.

Lemma ite_inv : forall D G e1 e2 e3 T,
  typing D G (e_ite e1 e2 e3) T ->
  exists T', typing D G e1 typ_Bool /\ typing D G e2 T' /\ typing D G e3 T' /\ teqD D T' T.
Proof.
  intros D G e1 e2 e3 T H. remember (e_ite e1 e2 e3) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Conv *) destruct (IHtyping He) as [T0 [A [B [C E]]]].
    exists T0. repeat split; try assumption. eauto using teqD_trans.
  - (* T_If *) inversion He; subst. eexists. repeat split; try eassumption; apply teqD_refl.
Qed.

Lemma fold_inv : forall D G e T,
  typing D G (e_fold e) T ->
  exists B, teqD D (typ_Mu B) T /\ lct 0 (typ_Mu B) /\ guarded B /\
    typing D G e (open_typ 0 (typ_Mu B) B).
Proof.
  intros D G e T H. remember (e_fold e) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Conv *) destruct (IHtyping He) as [B [C [D1 [E F]]]].
    exists B. repeat split; try assumption. eauto using teqD_trans.
  - (* T_Fold *) inversion He; subst. exists B. repeat split; auto using teqD_refl.
Qed.

Lemma unfold_inv : forall D G e T,
  typing D G (e_unfold e) T ->
  exists B, lct 0 (typ_Mu B) /\ guarded B /\
    typing D G e (typ_Mu B) /\ teqD D (open_typ 0 (typ_Mu B) B) T.
Proof.
  intros D G e T H. remember (e_unfold e) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Conv *) destruct (IHtyping He) as [B [C [C' [C'' E]]]].
    exists B. repeat split; [ exact C | exact C' | exact C'' | eauto using teqD_trans ].
  - (* T_Unfold *) inversion He; subst. exists B. repeat split; auto using teqD_refl.
Qed.

Lemma con_inv : forall D G w tg e T,
  typing D G (e_con w tg e) T ->
  exists Ts, tg < length (gtags w) /\ typing D G e (tag_payload w Ts tg) /\
    teqD D (typ_Grp w (spine Ts)) T.
Proof.
  intros D G w tg e T H. remember (e_con w tg e) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Conv *) destruct (IHtyping He) as [Ts [C [E F]]].
    exists Ts. repeat split; try assumption. eauto using teqD_trans.
  - (* T_Con *) inversion He; subst. exists Ts. repeat split; auto using teqD_refl.
Qed.

Lemma match_inv : forall D G w e ars T,
  typing D G (e_match w e ars) T ->
  exists (L : vars) Ts T0,
    typing D G e (typ_Grp w (spine Ts)) /\ arms_wf w ars /\
    (forall tg body, arms_find tg ars = Some body ->
       forall x, x `notin` L ->
         typing D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G)
           (open_exp_wrt_exp body (e_fvar_f x)) T0) /\
    (forall e0, arms_default ars = Some e0 -> typing D G e0 T0) /\
    teqD D T0 T.
Proof.
  intros D G w e ars T H. remember (e_match w e ars) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Conv *) destruct (IHtyping He) as [L [Ts [T0 [A [B [C [E F]]]]]]].
    exists L, Ts, T0.
    refine (conj A (conj B (conj C (conj E _)))). eauto using teqD_trans.
  - (* T_Match *) inversion He; subst. exists L, Ts, T.
    refine (conj _ (conj _ (conj _ (conj _ _)))); auto using teqD_refl.
Qed.

Lemma tofloat_inv : forall D G e T,
  typing D G (e_tofloat e) T ->
  exists A, typing D G e A /\ sat D k_Literal A /\ teqD D typ_Float T.
Proof.
  intros D G e T H. remember (e_tofloat e) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Conv *) destruct (IHtyping He) as [A [B [C E]]].
    exists A. repeat split; [ exact B | exact C | eauto using teqD_trans ].
  - (* T_ToFloat *) inversion He; subst. exists A. repeat split; auto using teqD_refl.
Qed.

(* A numeral's type is a Literal type, through any conversion: the equivalence
   moves only the shape of a record or an arrow, never a base type or a
   variable.  A record's [Numeric] sort is not kept, since [rsat] reads the row
   as it is written, so the lemma excludes it. *)
Lemma teq_sat_iff : forall T T', teq T T' -> forall D k, (k = k_Any \/ k = k_Literal) ->
  (sat D k T <-> sat D k T').
Proof.
  induction 1; intros D kk Hk; try (simpl; tauto);
    try (destruct kk; simpl; first [ tauto | (exfalso; destruct Hk as [Hk | Hk]; discriminate Hk) ]; fail).
  - rewrite (IHteq1 D kk Hk). apply IHteq2. exact Hk.
  - symmetry. apply IHteq. exact Hk.
Qed.

Lemma teq_sat : forall T T' D k, teq T T' -> (k = k_Any \/ k = k_Literal) -> sat D k T -> sat D k T'.
Proof. intros T T' D k H Hk. apply (teq_sat_iff _ _ H D k Hk). Qed.

Lemma teqD_sat : forall D T T' k, teqD D T T' -> (k = k_Any \/ k = k_Literal) ->
  sat D k T -> sat D k T'.
Proof.
  intros D T T' k H Hk Hs. apply sat_nf. eapply teq_sat; [ exact H | exact Hk | ].
  apply sat_nf. exact Hs.
Qed.

Lemma num_inv : forall D G n T, typing D G (e_num n) T -> sat D k_Literal T.
Proof.
  intros D G n T H. remember (e_num n) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Num *) inversion He; subst. assumption.
  - (* T_Conv *) eapply teqD_sat; [ exact H0 | right; reflexivity | apply IHtyping; exact He ].
Qed.

Lemma true_inv : forall D G T, typing D G e_true T -> teqD D typ_Bool T.
Proof.
  intros D G T H. remember e_true as e0 eqn:He.
  induction H; try discriminate He.
  - apply teqD_refl.
  - eapply teqD_trans; [ apply IHtyping; exact He | assumption ].
Qed.

Lemma str_inv : forall D G q T, typing D G (e_str q) T -> teqD D typ_String T.
Proof.
  intros D G q T H. remember (e_str q) as e0 eqn:He.
  induction H; try discriminate He.
  - eapply teqD_trans; [ apply IHtyping; exact He | assumption ].
  - apply teqD_refl.
Qed.

Lemma bin_inv : forall D G e1 o e2 T,
  typing D G (e_bin e1 o e2) T ->
  exists A B R, typing D G e1 A /\ typing D G e2 B /\ bin_sig D o A B R /\ teqD D R T.
Proof.
  intros D G e1 o e2 T H. remember (e_bin e1 o e2) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Conv *) destruct (IHtyping He) as [A [B [R [H1 [H2 [H3 H4]]]]]].
    exists A, B, R. repeat split; try assumption. eauto using teqD_trans.
  - (* T_Bin *) inversion He; subst. exists A, B, R. repeat split; auto using teqD_refl.
Qed.

(* Term substitution (L6a/L6b), preservation and soundness are proved in
   Calculus/Subst.v, after the type/row-substitution theory (L5) they depend on.
   This file supplies the inversion lemmas above and [progress]. *)
