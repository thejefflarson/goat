(* Term substitution preserves typing, and preservation. *)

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
Require Import Stdlib.Lists.List.
Import ListNotations.
Require Import Goat.Soundness.SchemeSubst.
Require Import Goat.Soundness.ContextSubst.
Require Import Goat.Soundness.TypeSubst.

(* ================================================================== *)
(* Term substitution (L6a/L6b).                                          *)
(*                                                                        *)
(* Now we switch from substituting TYPES for type variables to            *)
(* substituting a TERM for a term variable.  Calling a function           *)
(* [(fun x => body) v] steps to [body] with [v] plugged in for [x].       *)
(* The lemma says: if [body] is well typed assuming [x : s], and [v] has  *)
(* every instance of [s], then [body] with [v] in place of [x] is still   *)
(* well typed with the same type.  One lemma covers both uses: [s] is the *)
(* monomorphic scheme of a function parameter (L6a, for ST-Beta), or the  *)
(* generalization of a [let] (L6b, for ST-LetV and ST-Letrec).            *)
(*                                                                        *)
(* The kinding environment changes as the induction goes under a [let]    *)
(* (its bound term is typed under an extension), so the lemma speaks of   *)
(* every environment [D] that satisfies [Agree]; the extensions a [let]   *)
(* adds are on variables the context does not mention, and [Agree] must   *)
(* survive them.                                                          *)
(* ================================================================== *)

Lemma ftv_ctx_mid : forall G2 x s G1,
  ftv_ctx (G2 ++ G1) [<=] ftv_ctx (G2 ++ (x ~ s) ++ G1).
Proof. intros. rewrite !ftv_ctx_app. simpl. fsetdec. Qed.

Lemma frv_ctx_mid : forall G2 x s G1,
  frv_ctx (G2 ++ G1) [<=] frv_ctx (G2 ++ (x ~ s) ++ G1).
Proof. intros. rewrite !frv_ctx_app. simpl. fsetdec. Qed.

Lemma ftv_ctx_mid_pin : forall Tm G2 x s G1,
  ftv_ctx (pin_ctx Tm (G2 ++ G1)) [<=] ftv_ctx (pin_ctx Tm (G2 ++ (x ~ s) ++ G1)).
Proof. intros. rewrite !ftv_pin_ctx, !ftv_ctx_app. simpl. fsetdec. Qed.

Lemma frv_ctx_mid_pin : forall Tm G2 x s G1,
  frv_ctx (pin_ctx Tm (G2 ++ G1)) [<=] frv_ctx (pin_ctx Tm (G2 ++ (x ~ s) ++ G1)).
Proof. intros. rewrite !frv_pin_ctx, !frv_ctx_app. simpl. fsetdec. Qed.

Lemma typing_subst_gen_mut : forall x s u G1 (Agree : denv -> Prop),
  is_gen_value u = true -> lc u ->
  (forall D V k, (forall a, a `in` V -> a `notin` ftv_ctx G1 `union` ftv_sch s) ->
     Agree D -> Agree (ext D V k)) ->
  (forall D V rk, (forall r, r `in` V -> r `notin` frv_ctx G1 `union` frv_sch s) ->
     Agree D -> Agree (extr D V rk)) ->
  (forall D Sd T, supp_ok D Sd -> Agree D -> inst D T s -> typing D G1 u T) ->
  (forall D Gm e T, typing D Gm e T -> forall Sd, supp_ok D Sd -> Agree D ->
     forall G2, Gm = G2 ++ (x ~ s) ++ G1 ->
     typing D (G2 ++ G1) (subst_exp u x e) T) /\
  (forall D Gm fs R, field_typing D Gm fs R -> forall Sd, supp_ok D Sd -> Agree D ->
     forall G2, Gm = G2 ++ (x ~ s) ++ G1 ->
     field_typing D (G2 ++ G1) (subst_fields u x fs) R).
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
  apply typing_field_mutind.
  - (* T_Var *) intros D G y s0 T Huq Hb Hi Sd HSd Hag G2 Heq; subst.
    destruct (y == x) as [Hx|Hx].
    + subst y.
      assert (s0 = s) as Hs by (eapply binds_mid_eq; [ exact Hb | exact Huq ]).
      subst s0. rewrite subst_self.
      apply (typing_weaken D Sd nil G2 G1 u T HSd).
      * simpl. exact (Hinst D Sd T HSd Hag Hi).
      * simpl_alist. solve_uniq.
    + rewrite subst_neq by congruence.
      apply T_Var with (s := s0);
        [ solve_uniq | eapply binds_remove_mid; [ exact Hb | congruence ] | exact Hi ].
  - (* T_Num *) intros D G n T Huq Hs Sd HSd Hag G2 Heq; subst. simpl. apply T_Num; [ solve_uniq | exact Hs ].
  - (* T_Dec *) intros D G d Huq Sd HSd Hag G2 Heq; subst. simpl. apply T_Dec. solve_uniq.
  - (* T_True *) intros D G Huq Sd HSd Hag G2 Heq; subst. simpl. apply T_True. solve_uniq.
  - (* T_False *) intros D G Huq Sd HSd Hag G2 Heq; subst. simpl. apply T_False. solve_uniq.
  - (* T_Abs *) intros L D G e T1 T2 Hr IH Sd HSd Hag G2 Heq; subst. simpl.
    apply T_Abs with (L := L `union` dom (G2 ++ G1) `union` {{x}} `union` fv_exp u).
    intros x0 Hx0.
    rewrite <- (subst_open_var e u x x0) by (first [ fsetdec | exact Hlc ]).
    rewrite_env (((x0 ~ sch_mono T1) ++ G2) ++ G1).
    apply (IH x0 ltac:(fsetdec) Sd HSd Hag ((x0 ~ sch_mono T1) ++ G2)). simpl_alist. reflexivity.
  - (* T_App *) intros D G e1 e2 T1 T2 Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl. eapply T_App.
    + apply (IH1 Sd HSd Hag G2); reflexivity.
    + apply (IH2 Sd HSd Hag G2); reflexivity.
  - (* T_Let: removing [x] from the context shrinks it, so a type [Tm'] keeps
       the old context's variables pinned and the [let] quantifies what it did. *)
    intros L D G e1 e2 T1 T2 k rk Tm Hgv Hlp Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl.
    destruct (repin Tm (G2 ++ (x ~ s) ++ G1) (G2 ++ G1)
                (ftv_ctx_mid G2 x s G1) (frv_ctx_mid G2 x s G1)) as [Tm' [HFe HRe]].
    set (V := AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm (G2 ++ (x ~ s) ++ G1)))).
    assert (HVe : forall a, a `in` AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm' (G2 ++ G1))) <-> a `in` V)
      by (intro a; unfold V; rewrite HFe; reflexivity).
    set (Vr := AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm (G2 ++ (x ~ s) ++ G1)))).
    apply T_Let with (L := L `union` dom (G2 ++ G1) `union` {{x}} `union` fv_exp u) (T1 := T1)
      (k := kup D V k) (rk := rkup D Vr rk) (Tm := Tm').
    + apply is_gen_subst; assumption.
    + apply lit_pinned_kup with (V := V); [ | intros a Ha; apply HVe; exact Ha ].
      intros Hc a Ha. apply (Hlp (let_open_subst u x e1 Hc) a Ha).
    + eapply typing_pw.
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
      eapply typing_ftv_mono.
      * rewrite_env (((x0 ~ gen (pin_ctx Tm (G2 ++ (x ~ s) ++ G1)) T1 k rk) ++ G2) ++ G1).
        apply (IH2 x0 ltac:(fsetdec) Sd HSd Hag
                 ((x0 ~ gen (pin_ctx Tm (G2 ++ (x ~ s) ++ G1)) T1 k rk) ++ G2)).
        simpl_alist. reflexivity.
      * simpl_alist. apply ctx_more_gen_cons; [ | apply ctx_more_gen_refl ].
        apply gen_more_gen; [ rewrite HFe; fsetdec | exact HRe ].
  - (* T_LetMono *) intros L D G e1 e2 T1 T2 Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl.
    apply T_LetMono with (L := L `union` dom (G2 ++ G1) `union` {{x}} `union` fv_exp u) (T1 := T1).
    + apply (IH1 Sd HSd Hag G2); reflexivity.
    + intros x0 Hx0.
      rewrite <- (subst_open_var e2 u x x0) by (first [ fsetdec | exact Hlc ]).
      rewrite_env (((x0 ~ sch_mono T1) ++ G2) ++ G1).
      apply (IH2 x0 ltac:(fsetdec) Sd HSd Hag ((x0 ~ sch_mono T1) ++ G2)). simpl_alist. reflexivity.
  - (* T_Letrec *) intros L D G fs e2 R T k rk Hfg Hfs IHfs Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl.
    set (V := AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx (G2 ++ (x ~ s) ++ G1))).
    set (Vr := AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx (G2 ++ (x ~ s) ++ G1))).
    apply T_Letrec with (L := L `union` dom (G2 ++ G1) `union` {{x}} `union` fv_exp u) (R := R)
      (k := kup D V k) (rk := rkup D Vr rk).
    + apply fn_group_subst; assumption.
    + intros p Hp.
      rewrite <- (subst_open_fields_var fs u x p) by (first [ fsetdec | exact Hlc ]).
      eapply field_typing_pw.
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
      eapply typing_ftv_mono.
      * rewrite_env (((p ~ gen (G2 ++ (x ~ s) ++ G1) (typ_Record R) k rk) ++ G2) ++ G1).
        apply (IH2 p ltac:(fsetdec) Sd HSd Hag
                 ((p ~ gen (G2 ++ (x ~ s) ++ G1) (typ_Record R) k rk) ++ G2)).
        simpl_alist. reflexivity.
      * simpl_alist. apply ctx_more_gen_cons; [ | apply ctx_more_gen_refl ].
        apply gen_more_gen; rewrite ?ftv_ctx_app, ?frv_ctx_app; simpl; fsetdec.
  - (* T_Record *) intros D G fs R Hr IH Hnm Hd Sd HSd Hag G2 Heq; subst. simpl. apply T_Record;
      [ | rewrite (no_meth_marks _ _ (marks_subst_fields fs u x)); exact Hnm | rewrite labels_subst_fields; exact Hd ].
    apply (IH Sd HSd Hag G2); reflexivity.
  - (* T_Obj *) intros D G fs R Rt Hr IH Hms Hd Sd HSd Hag G2 Heq; subst. simpl. apply T_Obj with (Rt := Rt);
      [ | eapply meths_shared_marks; [ exact Hms | symmetry; apply marks_subst_fields ] | rewrite labels_subst_fields; exact Hd ].
    apply (IH Sd HSd Hag G2); reflexivity.
  - (* T_Proj *) intros D G e l T R Hr IH Sd HSd Hag G2 Heq; subst. simpl. eapply T_Proj.
    apply (IH Sd HSd Hag G2); reflexivity.
  - (* T_ConvD *) intros D G e T T' Hr IH Hteq Sd HSd Hag G2 Heq; subst.
    eapply T_ConvD; [ apply (IH Sd HSd Hag G2); reflexivity | exact Hteq ].
  - (* T_Unit *) intros D G Huq Sd HSd Hag G2 Heq; subst. simpl. apply T_Unit. solve_uniq.
  - (* T_Str *) intros D G q Huq Sd HSd Hag G2 Heq; subst. simpl. apply T_Str. solve_uniq.
  - (* T_If *) intros D G e1 e2 e3 T Hr1 IH1 Hr2 IH2 Hr3 IH3 Sd HSd Hag G2 Heq; subst. simpl.
    eapply T_If; [ apply (IH1 Sd HSd Hag G2) | apply (IH2 Sd HSd Hag G2) | apply (IH3 Sd HSd Hag G2) ];
      reflexivity.
  - (* T_ToFloat *) intros D G e A0 Hr IH Hs Sd HSd Hag G2 Heq; subst. simpl.
    eapply T_ToFloat; [ apply (IH Sd HSd Hag G2); reflexivity | exact Hs ].
  - (* T_Bin *) intros D G e1 o e2 A0 B0 R0 Hr1 IH1 Hr2 IH2 Hs Sd HSd Hag G2 Heq; subst. simpl.
    eapply T_Bin; [ apply (IH1 Sd HSd Hag G2) | apply (IH2 Sd HSd Hag G2) | exact Hs ]; reflexivity.
  - (* T_Spread *) intros D G e1 l e2 P T R Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl.
    eapply T_Spread; [ apply (IH1 Sd HSd Hag G2) | apply (IH2 Sd HSd Hag G2) ]; reflexivity.
  - (* T_SpreadL *) intros D G e1 l e2 T R Hr1 IH1 Hl Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl.
    eapply T_SpreadL; [ apply (IH1 Sd HSd Hag G2) | exact Hl | apply (IH2 Sd HSd Hag G2) ]; reflexivity.
  - (* T_Restrict *) intros D G e l R0 T R Hr IH Hrm Sd HSd Hag G2 Heq; subst. simpl.
    eapply T_Restrict; [ apply (IH Sd HSd Hag G2); reflexivity | exact Hrm ].
  - (* T_Fold *) intros D G e B Hlc0 Hg Hr IH Sd HSd Hag G2 Heq; subst. simpl.
    eapply T_Fold; [ exact Hlc0 | exact Hg | apply (IH Sd HSd Hag G2); reflexivity ].
  - (* T_Unfold *) intros D G e B Hlc0 Hg Hr IH Sd HSd Hag G2 Heq; subst. simpl.
    eapply T_Unfold; [ exact Hlc0 | exact Hg | apply (IH Sd HSd Hag G2); reflexivity ].
  - (* T_Con *) intros D G w tg e Ts Hlt Hr IH Sd HSd Hag G2 Heq; subst. simpl.
    eapply T_Con; [ exact Hlt | apply (IH Sd HSd Hag G2); reflexivity ].
  - (* T_Match: each arm is substituted under its binder, as a function body
       is; the arms of the result are the substituted arms, with the same
       tags, so the exhaustiveness premise carries over. *)
    intros L D G w Ts e ars T Ht IHe Hwf Harm IHarm Hdef IHdef Sd HSd Hag G2 Heq; subst. simpl.
    apply T_Match with (L := L `union` dom (G2 ++ G1) `union` {{x}} `union` fv_exp u)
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
  - (* FT_nil *) intros D G Huq Sd HSd Hag G2 Heq; subst. simpl. apply FT_nil. solve_uniq.
  - (* FT_cons *) intros D G l e T fs R Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl. eapply FT_cons.
    + apply (IH1 Sd HSd Hag G2); reflexivity.
    + apply (IH2 Sd HSd Hag G2); reflexivity.
  - (* FT_meth *) intros D G l e T fs R Hr1 IH1 Hr2 IH2 Sd HSd Hag G2 Heq; subst. simpl. eapply FT_meth.
    + apply (IH1 Sd HSd Hag G2); reflexivity.
    + apply (IH2 Sd HSd Hag G2); reflexivity.
Qed.

(* L6a: the parameter of a function is replaced by a value of its type. *)
Lemma typing_subst : forall D Sd G x U e T u,
  supp_ok D Sd ->
  typing D ((x ~ sch_mono U) ++ G) e T ->
  is_gen_value u = true ->
  typing D G u U ->
  typing D G (subst_exp u x e) T.
Proof.
  intros D Sd G x U e T u HS Hty Hgu Hu.
  set (S0 := ftv_ctx G `union` ftv_sch (sch_mono U)).
  set (SR := frv_ctx G `union` frv_sch (sch_mono U)).
  refine (proj1 (typing_subst_gen_mut x (sch_mono U) u G
                   (fun D' => (forall a, a `in` S0 -> D' a = D a) /\ (forall r, r `in` SR -> drk D' r = drk D r))
                   Hgu (typing_regular _ _ _ _ Hu) _ _ _) D _ e T Hty Sd HS _ nil eq_refl).
  - intros D' V k Hv [Hag Hagr]. split.
    + intros a Ha. rewrite ext_out; [ apply Hag; exact Ha | intro Hav; exact (Hv a Hav Ha) ].
    + intros r Hr. rewrite ext_drk. apply Hagr. exact Hr.
  - intros D' V rk Hv [Hag Hagr]. split.
    + intros a Ha. rewrite extr_dsort. apply Hag. exact Ha.
    + intros r Hr. rewrite extr_out; [ apply Hagr; exact Hr | intro Hrv; exact (Hv r Hrv Hr) ].
  - intros D' Sd' T' HS' [Hag Hagr] Hi. apply inst_mono_eq in Hi. subst T'.
    eapply typing_denv_agree with (D0 := D) (Sd0 := Sd) (ST := S0) (SR := SR);
      [ exact Hu | exact HS | exact HS' | | | | | exact Hag | exact Hagr ].
    + unfold S0. fsetdec.
    + unfold S0. rewrite ftv_sch_mono. fsetdec.
    + unfold SR. fsetdec.
    + unfold SR. rewrite frv_sch_mono. fsetdec.
  - split; intros; reflexivity.
Qed.

Lemma field_typing_subst : forall D Sd G x U fs R u,
  supp_ok D Sd ->
  field_typing D ((x ~ sch_mono U) ++ G) fs R ->
  is_gen_value u = true ->
  typing D G u U ->
  field_typing D G (subst_fields u x fs) R.
Proof.
  intros D Sd G x U fs R u HS Hty Hgu Hu.
  set (S0 := ftv_ctx G `union` ftv_sch (sch_mono U)).
  set (SR := frv_ctx G `union` frv_sch (sch_mono U)).
  refine (proj2 (typing_subst_gen_mut x (sch_mono U) u G
                   (fun D' => (forall a, a `in` S0 -> D' a = D a) /\ (forall r, r `in` SR -> drk D' r = drk D r))
                   Hgu (typing_regular _ _ _ _ Hu) _ _ _) D _ fs R Hty Sd HS _ nil eq_refl).
  - intros D' V k Hv [Hag Hagr]. split.
    + intros a Ha. rewrite ext_out; [ apply Hag; exact Ha | intro Hav; exact (Hv a Hav Ha) ].
    + intros r Hr. rewrite ext_drk. apply Hagr. exact Hr.
  - intros D' V rk Hv [Hag Hagr]. split.
    + intros a Ha. rewrite extr_dsort. apply Hag. exact Ha.
    + intros r Hr. rewrite extr_out; [ apply Hagr; exact Hr | intro Hrv; exact (Hv r Hrv Hr) ].
  - intros D' Sd' T' HS' [Hag Hagr] Hi. apply inst_mono_eq in Hi. subst T'.
    eapply typing_denv_agree with (D0 := D) (Sd0 := Sd) (ST := S0) (SR := SR);
      [ exact Hu | exact HS | exact HS' | | | | | exact Hag | exact Hagr ].
    + unfold S0. fsetdec.
    + unfold S0. rewrite ftv_sch_mono. fsetdec.
    + unfold SR. fsetdec.
    + unfold SR. rewrite frv_sch_mono. fsetdec.
  - split; intros; reflexivity.
Qed.

(* L6b: a [let]-bound name is replaced by its value.  The bound term was typed
   under the environment extended with the sorts and kinds the scheme records,
   and every instance of the scheme is typed through [typing_inst_gen]. *)
Lemma typing_subst_poly : forall D Sd G P x T1 k rk e T2 v,
  ftv_ctx G [<=] ftv_ctx P -> frv_ctx G [<=] frv_ctx P ->
  supp_ok D Sd ->
  typing D ((x ~ gen P T1 k rk) ++ G) e T2 ->
  is_gen_value v = true ->
  typing (extr (ext D (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx P)) k)
               (AtomSetImpl.diff (frv_typ T1) (frv_ctx P)) rk) G v T1 ->
  typing D G (subst_exp v x e) T2.
Proof.
  intros D Sd G P x T1 k rk e T2 v HGP HGPr HS Hty Hgv Hv.
  set (S0 := ftv_ctx G `union` ftv_sch (gen P T1 k rk)).
  set (SR := frv_ctx G `union` frv_sch (gen P T1 k rk)).
  refine (proj1 (typing_subst_gen_mut x (gen P T1 k rk) v G
                   (fun D' => (forall a, a `in` S0 -> D' a = D a) /\ (forall r, r `in` SR -> drk D' r = drk D r))
                   Hgv (typing_regular _ _ _ _ Hv) _ _ _) D _ e T2 Hty Sd HS _ nil eq_refl).
  - intros D' V k' Hvv [Hag Hagr]. split.
    + intros a Ha. rewrite ext_out; [ apply Hag; exact Ha | intro Hav; exact (Hvv a Hav Ha) ].
    + intros r Hr. rewrite ext_drk. apply Hagr. exact Hr.
  - intros D' V rk' Hvv [Hag Hagr]. split.
    + intros a Ha. rewrite extr_dsort. apply Hag. exact Ha.
    + intros r Hr. rewrite extr_out; [ apply Hagr; exact Hr | intro Hrv; exact (Hvv r Hrv Hr) ].
  - intros D' Sd' T' HS' [Hag Hagr] Hi.
    eapply typing_inst_gen with (D0 := D) (Sd0 := Sd) (P := P);
      [ exact HGP | exact HGPr | exact Hv | exact Hi | exact HS | exact HS' | | ].
    + intros a Ha. apply Hag. unfold S0. fsetdec.
    + intros r Hr. apply Hagr. unfold SR. fsetdec.
  - split; intros; reflexivity.
Qed.

(* The result of a comparison of two literals of one base type is a boolean. *)
Lemma typing_of_bool : forall D G b, uniq G -> typing D G (of_bool b) typ_Bool.
Proof. intros D G b Hu. destruct b; [ apply T_True | apply T_False ]; exact Hu. Qed.

(* A decimal literal has type [Float], through any conversion. *)
Lemma dec_inv : forall D G d T, typing D G (e_dec d) T -> teqD D typ_Float T.
Proof.
  intros D G d T H. remember (e_dec d) as e0 eqn:He.
  induction H; try discriminate He.
  - apply teqD_refl.
  - eapply teqD_trans; [ apply IHtyping; exact He | assumption ].
Qed.

Lemma ext_idem_d : forall D V k Vr rk,
  denv_eq (extr (ext (extr (ext D V k) Vr rk) V k) Vr rk) (extr (ext D V k) Vr rk).
Proof.
  intros D V k Vr rk. split.
  - intros a. unfold ext, extr. simpl. destruct (AtomSetImpl.mem a V); reflexivity.
  - intros r. unfold ext, extr. simpl. destruct (AtomSetImpl.mem r Vr); reflexivity.
Qed.

(* An operator's result has the type its signature gives.  Pairing each way
   the operator can compute ([bin_step]) with each signature, almost every pair
   is ruled out by the operator's class.  What is left: a ring operation on two
   numerals gives a numeral at the operand type (a [Literal] type, by the
   numeral's own typing); a Float operation has a decimal operand, which fixes
   the operand type to [Float]. *)
Lemma quot_literal_float : forall D A,
  sat D k_Quot A -> sat D k_Literal A -> A = typ_Float.
Proof.
  intros D A H1 H2. destruct A as [ | | | | | T1 T2 | R | a | i | B | w A ]; simpl in H1, H2; try contradiction; try reflexivity;
    try (destruct H1 as [H1 | H1]; discriminate H1); try discriminate H1.
  - exfalso. destruct (D a) eqn:E; inversion H1; subst; try (inversion H2; fail); try congruence.
Qed.

Lemma bin_step_typing : forall D G o v1 v2 v A B R,
  bin_sig D o A B R -> value v1 -> value v2 ->
  typing D G v1 A -> typing D G v2 B -> bin_step o v1 v2 v -> typing D G v R.
Proof.
  intros D G o v1 v2 v A B R Hs Hv1 Hv2 H1 H2 Hb.
  assert (Hu : uniq G) by (eapply typing_uniq; exact H1).
  destruct (kind_cmp_dec o) as [Hc | Hnc].
  { (* a comparison is a Bool whatever its operands are *)
    inversion Hs; subst; try (exfalso; first [ congruence | (simpl in Hc; discriminate) ]).
    inversion Hb; subst;
      try (exfalso; first [ congruence
        | (match goal with Hd : kind _ = _ \/ kind _ = _ |- _ => destruct Hd; congruence end) ]).
    all: apply typing_of_bool; exact Hu. }
  assert (HnR : forall R0, A <> typ_Record R0).
  { intros R0 HA. subst A.
    destruct (canon_record _ _ _ _ Hv1 H1) as [fs [Rf [-> _]]].
    inversion Hb; subst; try congruence; try (simpl in *; discriminate);
      try (match goal with Hf : fl_pair _ _ |- _ => inversion Hf end). }
  destruct Hb; inversion Hs; subst;
    try (exfalso; eapply HnR; reflexivity);
    try (exfalso; first [ congruence | (simpl in *; discriminate)
      | (match goal with Hd : kind _ = _ \/ kind _ = _ |- _ => destruct Hd; congruence end) ]);
    try (apply T_Dec; exact Hu);
    try (apply typing_of_bool; exact Hu);
    try (apply T_Num; [ exact Hu | first [ exact I | exact (num_inv _ _ _ _ H1) ] ]).
  all: try (match goal with Hq : sat ?D0 k_Quot ?A |- typing _ _ (e_dec _) ?A =>
              rewrite (quot_literal_float _ A Hq (num_inv _ _ _ _ H1)); apply T_Dec; exact Hu end).
  all: try (match goal with Hf : fl_pair _ _ |- _ => destruct Hf end).
  all: first
    [ (eapply T_ConvD; [ apply T_Dec; exact Hu | exact (dec_inv _ _ _ _ H1) ])
    | (eapply T_ConvD; [ apply T_Dec; exact Hu | exact (dec_inv _ _ _ _ H2) ]) ].
Qed.


(* The record of operator applications that [st_binrec] steps to has the type
   of the operands. *)
Lemma binrec_typing : forall D G o fs1 fs2 fs A B R, kind o <> k_cmp ->
  bin_sig D o A B R -> typing D G (e_rec fs1) A -> typing D G (e_rec fs2) B ->
  rec_zip o (fs_plain fs1) (fs_plain fs2) fs -> typing D G (e_rec fs) R.
Proof.
  intros D G o fs1 fs2 fs A B R Hnc Hs H1 H2 Hz.
  destruct (rec_inv_ok _ _ _ _ H1) as [Rf1 [Hf1 [_ [Hd1 Hq1]]]].
  destruct (rec_inv _ _ _ _ H2) as [Rf2 [Hf2 Hq2]].
  destruct (teqD_Record_inv _ _ _ Hq1) as [R1 [-> Hr1]].
  destruct (bin_sig_record _ _ _ _ _ Hnc Hs) as [-> [-> Hrow]].
  destruct (teqD_Record_inv _ _ _ Hq2) as [R2 [Heq Hr2]]. inversion Heq; subst R2.
  destruct (zip_typing _ _ o _ _ (field_typing_fs_plain _ _ _ _ (field_typing_nf _ _ _ _ Hf1))
              (no_meth_plain fs1) _ _ _
              (field_typing_fs_plain _ _ _ _ (field_typing_nf _ _ _ _ Hf2)) Hr1 Hr2
              (row_sig_nf _ _ _ Hrow)) as [fs' [Ro [Hz' [Hf Hq]]]].
  rewrite (rec_zip_det _ _ _ _ Hz _ Hz').
  eapply T_ConvD; [ apply T_Record;
    [ exact Hf | eapply rec_zip_no_meth; exact Hz'
    | rewrite (rec_zip_labels _ _ _ _ Hz'), labels_plain; exact Hd1 ] | ].
  apply teqD_Record. pose proof (req_reqD D _ _ Hq) as H3. unfold reqD in H3.
  rewrite nfR_idem in H3. exact H3.
Qed.

Scheme step_mut := Induction for hstep Sort Prop
with   step_fields_mut := Induction for hstep_fields Sort Prop.
Combined Scheme step_step_fields_mutind from step_mut, step_fields_mut.

Lemma is_gen_fs_replace : forall l v fs,
  is_gen_value v = true -> is_gen_fields fs = true ->
  is_gen_fields (fs_replace l v fs) = true.
Proof.
  intros l v. induction fs as [|l' e fs IH|l' e fs IH]; intros Hv Hfs; simpl in *; [ exact Hfs | | ].
  - apply andb_prop in Hfs. destruct Hfs as [He Hfs].
    destruct (Nat.eqb l l'); simpl; [ rewrite Hv | rewrite He ]; [ exact Hfs | ].
    rewrite (IH Hv Hfs). reflexivity.
  - apply andb_prop in Hfs. destruct Hfs as [He Hfs].
    destruct (Nat.eqb l l'); simpl; [ rewrite Hv | rewrite He ]; [ exact Hfs | ].
    rewrite (IH Hv Hfs). reflexivity.
Qed.

Lemma is_gen_fs_plain : forall fs, is_gen_fields fs = true -> is_gen_fields (fs_plain fs) = true.
Proof.
  induction fs as [|l e fs IH|l e fs IH]; intros H; simpl in *; auto;
    apply andb_prop in H; destruct H as [He Hfs]; rewrite He, (IH Hfs); reflexivity.
Qed.

Lemma is_gen_fs_set : forall l v fs,
  is_gen_value v = true -> is_gen_fields fs = true ->
  is_gen_fields (fs_set l v fs) = true.
Proof.
  intros l v fs Hv Hfs. unfold fs_set.
  destruct (lookup_first l fs); [ apply is_gen_fs_replace; assumption | simpl; rewrite Hv; exact Hfs ].
Qed.

(* A syntactic value stays one when it steps (a record of syntactic values
   steps only inside a field that is a recursive group around a value). *)
Lemma host_val_gen : forall T v, host_val T v -> is_gen_value v = true.
Proof. intros T v H. induction H; simpl; auto. Qed.

Lemma step_gen_mut : forall G0,
  (forall e e', @hstep G0 e e' -> is_gen_value e = true -> is_gen_value e' = true) /\
  (forall fs fs', @hstep_fields G0 fs fs' -> is_gen_fields fs = true -> is_gen_fields fs' = true).
Proof.
  intro G0. apply step_step_fields_mutind; try (intros; discriminate).
  - (* st_letrec *) intros fs e2 Hfg Hgen. simpl in Hgen |- *.
    apply andb_prop in Hgen. destruct Hgen as [Hfs He2].
    apply is_gen_open; [ | exact He2 ].
    simpl. apply is_gen_open_fields; [ simpl; rewrite Hfs; reflexivity | exact Hfs ].
  - (* st_rec *) intros fs fs' Hstep IH Hgen. simpl in Hgen |- *. exact (IH Hgen).
  - (* st_tofloat1 *) intros e e' Hstep IH Hgen. simpl in Hgen |- *. exact (IH Hgen).
  - (* st_tofloat *) intros z d Hgen. reflexivity.
  - (* st_tofloat_dec *) intros d Hgen. reflexivity.
  - (* st_spread1 *) intros e1 e1' l e2 Hstep IH Hgen. simpl in Hgen |- *.
    apply andb_prop in Hgen. destruct Hgen as [H1 H2]. rewrite (IH H1), H2. reflexivity.
  - (* st_spread2 *) intros v1 l e2 e2' Hv Hstep IH Hgen. simpl in Hgen |- *.
    apply andb_prop in Hgen. destruct Hgen as [H1 H2]. rewrite H1, (IH H2). reflexivity.
  - (* st_spread *) intros fs l v Hrv Hv Hgen. simpl in Hgen |- *.
    apply andb_prop in Hgen. destruct Hgen as [H1 H2].
    apply is_gen_fs_plain. apply is_gen_fs_set; [ exact H2 | exact H1 ].
  - (* st_fold1 *) intros e e' Hstep IH Hgen. simpl in Hgen |- *. exact (IH Hgen).
  - (* st_unfold1 *) intros e e' Hstep IH Hgen. simpl in Hgen |- *. exact (IH Hgen).
  - (* st_unfold_fold *) intros v Hv Hgen. simpl in Hgen. exact Hgen.
  - (* st_con1 *) intros w tg e e' Hstep IH Hgen. simpl in Hgen |- *. exact (IH Hgen).
  - (* st_host: the host's value is a syntactic value *)
    intros x T v Hb Hh Hv Hgen. exact (host_val_gen _ _ Hv).
  - (* stf_here *) intros l e e' fs Hstep IH Hgen. simpl in Hgen |- *.
    apply andb_prop in Hgen. destruct Hgen as [He Hfs].
    rewrite (IH He), Hfs. reflexivity.
  - (* stf_cons *) intros l v fs fs' Hv Hstep IH Hgen. simpl in Hgen |- *.
    apply andb_prop in Hgen. destruct Hgen as [Hv0 Hfs].
    rewrite Hv0, (IH Hfs). reflexivity.
  - (* stf_meth_here *) intros l e e' fs Hstep IH Hgen. simpl in Hgen |- *.
    apply andb_prop in Hgen. destruct Hgen as [He Hfs].
    rewrite (IH He), Hfs. reflexivity.
  - (* stf_meth_cons *) intros l v fs fs' Hv Hstep IH Hgen. simpl in Hgen |- *.
    apply andb_prop in Hgen. destruct Hgen as [Hv0 Hfs].
    rewrite Hv0, (IH Hfs). reflexivity.
Qed.

Lemma step_gen : forall G0 e e',
  @hstep G0 e e' -> is_gen_value e = true -> is_gen_value e' = true.
Proof. intro G0. apply (step_gen_mut G0). Qed.

(* A function and a numeral are values, so a [let] that pins its literals
   keeps pinning them when its binding steps. *)
Lemma step_let_open : forall G0 e e', @hstep G0 e e' -> let_open e' = false -> let_open e = false.
Proof. intros G0 e e' H Hc. destruct e; simpl; auto; inversion H. Qed.



(* The foreign names of a program are among the bindings of its context. *)
Definition host_incl (G0 G : ctx) : Prop := forall x s, binds x s G0 -> binds x s G.

(* A name is typed by looking it up, through any conversion. *)
Lemma fvar_inv : forall D G x T,
  typing D G (e_fvar_f x) T ->
  exists s T0, binds x s G /\ inst D T0 s /\ teqD D T0 T /\ uniq G.
Proof.
  intros D G x T H. remember (e_fvar_f x) as e0 eqn:He.
  induction H; try discriminate He.
  - (* T_Var *) inversion He; subst. exists s, T. repeat split; auto using teqD_refl.
  - (* T_Conv *) destruct (IHtyping He) as [s [T0 [Hb [Hi [Hq Hu]]]]].
    exists s, T0. repeat split; try assumption. eauto using teqD_trans.
Qed.

(* What the host hands back is a closed literal, or a function that returns
   one, so opening it changes nothing. *)
Lemma host_val_open : forall T v, host_val T v -> forall k u, open_exp_wrt_exp_rec k u v = v.
Proof. intros T v H. induction H; intros k u; simpl; auto; rewrite IHhost_val; reflexivity. Qed.

Lemma host_val_typing : forall T v, host_val T v -> forall D G, uniq G -> typing D G v T.
Proof.
  intros T v H. induction H; intros D G Hu.
  - apply T_Num; [ exact Hu | simpl; auto ].
  - apply T_Dec; exact Hu.
  - apply T_True; exact Hu.
  - apply T_False; exact Hu.
  - apply T_Unit; exact Hu.
  - apply T_Str; exact Hu.
  - (* hr_foreign: the one tag of a foreign group, with no payload *)
    apply (T_Con D G w 0 e_unit nil).
    + unfold foreign_group in H. rewrite H. simpl. apply Nat.lt_0_succ.
    + unfold tag_payload. unfold foreign_group in H. rewrite H. simpl.
      apply T_Unit; exact Hu.
  - apply T_Abs with (L := dom G). intros x Hx.
    unfold open_exp_wrt_exp. rewrite (host_val_open _ _ H).
    apply IHhost_val. solve_uniq.
Qed.

(* Do induction on the step relation: one case per step rule.  Each case
   begins by assuming the term before the step is typed at [T] in context
   [G] under a kinding environment [D] that is [Any] outside the finite set
   [S] (that is the [Hty] below) and must show the stepped term is too. *)
Lemma preservation_mut : forall G0,
  (forall e e', @hstep G0 e e' -> forall D S G T,
     supp_ok D S -> host_incl G0 G -> typing D G e T -> typing D G e' T) /\
  (forall fs fs', @hstep_fields G0 fs fs' ->
     forall D S G R, supp_ok D S -> host_incl G0 G -> field_typing D G fs R -> field_typing D G fs' R).
Proof.
  intro G0. apply step_step_fields_mutind.
  - (* Case: a function call on a value, [(fun x => e) v] steps to [e] with
       [v] plugged in (st_beta).  The real work.  Plan: read off from [Hty]
       that the function has type [A -> B] and [v] has type [A]; then the
       substitution lemma [typing_subst] says plugging [v] into the body keeps
       the type [B]. *)
    intros e v Hv D S G T HS HX Hty.
    apply app_inv in Hty. destruct Hty as [A [B [Habs [Harg Hbt]]]].
    apply abs_inv in Habs. destruct Habs as [L [A' [B' [Hbody Harr]]]].
    apply teq_Arrow_inv in Harr. destruct Harr as [A2 [B2 [Heq [HA HB]]]].
    inversion Heq; subst.
    pick fresh x for (L \u fv_exp e).
    assert (HxL : x `notin` L) by fsetdec.
    assert (Hxe : x `notin` fv_exp e) by fsetdec.
    assert (Hv' : typing D G v A') by (eapply T_ConvD; [ exact Harg | apply teq_sym; exact HA ]).
    assert (Hopen : typing D G (subst_exp v x (open_exp_wrt_exp e (e_fvar_f x))) B')
      by (eapply typing_subst; [ exact HS | apply Hbody; exact HxL | apply value_gen; exact Hv | exact Hv' ]).
    rewrite <- subst_intro in Hopen by exact Hxe.
    eapply T_ConvD; [ exact Hopen | ].
    eapply teq_trans; [ exact HB | exact Hbt ].
  - (* st_app1: the function part of a call stepped.  Congruence. *)
    intros e1 e1' e2 Hstep IH D S G T HS HX Hty.
    apply app_inv in Hty. destruct Hty as [A [B [Hty1 [Hty2 Hbt]]]].
    eapply T_ConvD; [ eapply T_App; [ eapply IH; [ exact HS | exact HX | exact Hty1 ] | exact Hty2 ] | exact Hbt ].
  - (* st_app2: the argument of a call stepped. *)
    intros v e2 e2' Hv Hstep IH D S G T HS HX Hty.
    apply app_inv in Hty. destruct Hty as [A [B [Hty1 [Hty2 Hbt]]]].
    eapply T_ConvD; [ eapply T_App; [ exact Hty1 | eapply IH; [ exact HS | exact HX | exact Hty2 ] ] | exact Hbt ].
  - (* Case: [let x = v in e2] with [v] a value steps to [e2] with [v] plugged
       in for [x] (st_letv).  [x] may be used at several types in [e2], so a
       generalized binding uses the POLYMORPHIC substitution lemma. *)
    intros v e2 Hv D S G T HS HX Hty.
    apply let_inv in Hty. destruct Hty as [L [T1 [T2 [Hty1 Hteq]]]].
    pick fresh x for (L \u fv_exp e2).
    assert (HxL : x `notin` L) by fsetdec.
    assert (Hxe : x `notin` fv_exp e2) by fsetdec.
    assert (Hopen : typing D G (subst_exp v x (open_exp_wrt_exp e2 (e_fvar_f x))) T2).
    { destruct Hty1 as [[_ [k [rk [Tm [_ [Hty1 Hbody]]]]]] | [Hty1 Hbody]].
      - eapply typing_subst_poly with (P := pin_ctx Tm G);
          [ rewrite ftv_pin_ctx; fsetdec | rewrite frv_pin_ctx; fsetdec | exact HS
          | apply Hbody; exact HxL | apply value_gen; exact Hv | exact Hty1 ].
      - eapply typing_subst; [ exact HS | apply Hbody; exact HxL | apply value_gen; exact Hv | exact Hty1 ]. }
    rewrite <- subst_intro in Hopen by exact Hxe.
    eapply T_ConvD; [ exact Hopen | exact Hteq ].
  - (* st_let1: the bound expression of a [let] stepped.  Congruence.  The
       bound term of a generalized binding is typed under the extended
       environment, which is still [Any] outside a finite set. *)
    intros e1 e1' e2 Hstep IH D S G T HS HX Hty.
    apply let_inv in Hty. destruct Hty as [L [T1 [T2 [Hty1 Hteq]]]].
    destruct Hty1 as [[Hgv [k [rk [Tm [Hlp [Hty1 Hbody]]]]]] | [Hty1 Hbody]].
    + eapply T_ConvD; [ eapply T_Let with (L := L) (T1 := T1) (k := k) (rk := rk) (Tm := Tm);
                       [ eapply step_gen; eassumption
                       | intros Hc a Ha; apply (Hlp (step_let_open _ _ _ Hstep Hc) a Ha)
                       | eapply IH; [ apply supp_ok_ext2; exact HS | exact HX | exact Hty1 ]
                       | exact Hbody ]
                     | exact Hteq ].
    + eapply T_ConvD; [ eapply T_LetMono with (L := L) (T1 := T1);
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
    destruct (letrec_inv _ _ _ _ _ Hty) as [L [R [T2 [k [rk [Hfg' [Hfs [Hbody Hteq]]]]]]]].
    set (V := AtomSetImpl.diff (ftv_typ (typ_Record R)) (ftv_ctx G)).
    set (Vr := AtomSetImpl.diff (frv_typ (typ_Record R)) (frv_ctx G)).
    pick fresh p for (L \u fv_exp e2 \u fv_fields fs).
    assert (HpL : p `notin` L) by fsetdec.
    assert (Hpe : p `notin` fv_exp e2) by fsetdec.
    assert (Hpf : p `notin` fv_fields fs) by fsetdec.
    assert (Hu : uniq G).
    { pose proof (proj2 typing_uniq_mut _ _ _ _ (Hfs p HpL)) as Hup.
      eapply uniq_cons_1; exact Hup. }
    assert (HSV : supp_ok (extr (ext D V k) Vr rk) (S `union` V `union` Vr))
      by (apply supp_ok_ext2; exact HS).
    assert (Hgrp : typing (extr (ext D V k) Vr rk) G (e_letrec fs (e_fvar_b 0)) (typ_Record R)).
    { apply T_Letrec with (L := L) (R := R) (k := k) (rk := rk); [ exact Hfg' | | ].
      - intros q Hq. eapply field_typing_pw; [ exact (Hfs q Hq) | ].
        apply denv_eq_sym. apply ext_idem_d.
      - intros q Hq. unfold open_exp_wrt_exp. cbn [open_exp_wrt_exp_rec].
        apply T_Var with (s := gen G (typ_Record R) k rk).
        + pose proof (proj2 typing_uniq_mut _ _ _ _ (Hfs q Hq)) as Huq.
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
    assert (Hmem : field_typing (extr (ext D V k) Vr rk) G
              (subst_fields (e_letrec fs (e_fvar_b 0)) p (open_fields_wrt_exp fs (e_fvar_f p))) R)
      by (eapply field_typing_subst; [ exact HSV | apply Hfs; exact HpL | exact Hgengrp | exact Hgrp ]).
    rewrite <- subst_intro_fields in Hmem by exact Hpf.
    assert (Hrec : typing (extr (ext D V k) Vr rk) G
              (e_rec (open_fields_wrt_exp fs (e_letrec fs (e_fvar_b 0)))) (typ_Record R))
      by (apply T_Record; [ exact Hmem | | ];
          [ rewrite (no_meth_marks _ fs); [ apply fn_group_no_meth; exact Hfg | ];
            unfold open_fields_wrt_exp; apply marks_open_fields
          | unfold open_fields_wrt_exp; rewrite labels_open_fields; apply fn_group_nodup; exact Hfg ]).
    assert (Hrecgen : is_gen_value
              (e_rec (open_fields_wrt_exp fs (e_letrec fs (e_fvar_b 0)))) = true).
    { simpl. apply is_gen_open_fields; [ exact Hgengrp | apply fn_group_gen; exact Hfg ]. }
    assert (Hopen : typing D G
              (subst_exp (e_rec (open_fields_wrt_exp fs (e_letrec fs (e_fvar_b 0)))) p
                 (open_exp_wrt_exp e2 (e_fvar_f p))) T2)
      by (eapply typing_subst_poly with (P := G);
            [ fsetdec | fsetdec | exact HS | apply Hbody; exact HpL | exact Hrecgen | exact Hrec ]).
    rewrite <- subst_intro in Hopen by exact Hpe.
    eapply T_ConvD; [ exact Hopen | exact Hteq ].
  - (* st_proj: the record in a field access stepped.  Congruence. *)
    intros e e' l Hstep IH D S G T HS HX Hty.
    apply proj_inv in Hty. destruct Hty as [T0 [R [Hty0 Hteq]]].
    eapply T_ConvD; [ eapply T_Proj; eapply IH; [ exact HS | exact HX | exact Hty0 ] | exact Hteq ].
  - (* st_projrec: field access on a finished record steps to the field. *)
    intros fs l v Hrv Hlook D S G T HS HX Hty.
    apply proj_inv in Hty. destruct Hty as [T0 [R [Hrec Hteq]]].
    apply rec_inv in Hrec. destruct Hrec as [R' [Hft Hreq]].
    apply teqD_Record_inv in Hreq. destruct Hreq as [R2 [Heq Hreq]].
    inversion Heq; subst.
    rewrite nfR_ext in Hreq.
    apply req_surface in Hreq. destruct Hreq as [T1 [rest [Hpi Hteq1]]].
    rewrite pi_nf in Hpi. destruct (map_cons_inv _ _ _ _ _ _ Hpi) as [T2 [rest2 [Hpi2 [E1 _]]]].
    destruct (field_lookup_some _ _ _ _ _ _ _ Hft Hpi2) as [v0 [Hlook0 Hty0]].
    assert (v0 = v) by congruence. subst v0.
    eapply T_ConvD; [ exact Hty0 | ].
    eapply teqD_trans; [ | exact Hteq ]. unfold teqD. rewrite E1. exact Hteq1.
  - (* st_rec: a field inside a record stepped.  Congruence. *)
    intros fs fs' Hstep IHf D S G T HS HX Hty.
    apply rec_inv_ok in Hty. destruct Hty as [R [Hft [Hok [Hd Hteq]]]].
    assert (Hmarks : marks fs' = marks fs) by (eapply marks_step_fields; exact Hstep).
    eapply T_ConvD; [ apply T_rec_ok;
      [ eapply IHf; [ exact HS | exact HX | exact Hft ]
      | eapply rec_ok_marks; [ exact Hok | symmetry; exact Hmarks ]
      | rewrite (labels_marks _ _ Hmarks); exact Hd ] | exact Hteq ].
  - (* st_ite1: the condition of an [if] stepped. *)
    intros e1 e1' e2 e3 Hstep IH D S G T HS HX Hty.
    apply ite_inv in Hty. destruct Hty as [T' [H1 [H2 [H3 Hteq]]]].
    eapply T_ConvD; [ eapply T_If; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact H2 | exact H3 ] | exact Hteq ].
  - (* st_ite_true *)
    intros e2 e3 D S G T HS HX Hty.
    apply ite_inv in Hty. destruct Hty as [T' [H1 [H2 [H3 Hteq]]]].
    eapply T_ConvD; [ exact H2 | exact Hteq ].
  - (* st_ite_false *)
    intros e2 e3 D S G T HS HX Hty.
    apply ite_inv in Hty. destruct Hty as [T' [H1 [H2 [H3 Hteq]]]].
    eapply T_ConvD; [ exact H3 | exact Hteq ].
  - (* st_bin1: the left operand stepped. *)
    intros e1 e1' o e2 Hstep IH D S G T HS HX Hty.
    destruct (bin_inv _ _ _ _ _ _ Hty) as [A [B [R [H1 [H2 [Hs Hteq]]]]]].
    eapply T_ConvD; [ eapply T_Bin; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact H2 | exact Hs ] | exact Hteq ].
  - (* st_bin2: the right operand stepped. *)
    intros v o e2 e2' Hv Hstep IH D S G T HS HX Hty.
    destruct (bin_inv _ _ _ _ _ _ Hty) as [A [B [R [H1 [H2 [Hs Hteq]]]]]].
    eapply T_ConvD; [ eapply T_Bin; [ exact H1 | eapply IH; [ exact HS | exact HX | exact H2 ] | exact Hs ] | exact Hteq ].
  - (* st_bin: an operator on two values.  [bin_step_typing] shows the result
       has the type the operator's signature gives. *)
    intros v1 o v2 v Hv1 Hv2 Hb D S G T HS HX Hty.
    destruct (bin_inv _ _ _ _ _ _ Hty) as [A [B [R [H1 [H2 [Hs Hteq]]]]]].
    eapply T_ConvD;
      [ exact (bin_step_typing _ _ _ _ _ _ _ _ _ Hs Hv1 Hv2 H1 H2 Hb) | exact Hteq ].
  - (* st_binrec: an operator on two records.  The record of operator
       applications, field by field, has the row the operands have
       ([binrec_typing]). *)
    intros fs1 o fs2 fs Hnc Hv1 Hv2 Hz D S G T HS HX Hty.
    destruct (bin_inv _ _ _ _ _ _ Hty) as [A [B [R [H1 [H2 [Hs Hteq]]]]]].
    eapply T_ConvD;
      [ exact (binrec_typing _ _ _ _ _ _ _ _ _ Hnc Hs H1 H2 Hz) | exact Hteq ].
  - (* st_tofloat1: the operand of a coercion stepped. *)
    intros e e' Hstep IH D S G T HS HX Hty.
    destruct (tofloat_inv _ _ _ _ Hty) as [A [H1 [Hsat Hteq]]].
    eapply T_ConvD; [ eapply T_ToFloat; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact Hsat ] | exact Hteq ].
  - (* st_tofloat: [float(n)] steps to a Float.  A Float value has type
       [Float] whatever its payload. *)
    intros z d D S G T HS HX Hty.
    destruct (tofloat_inv _ _ _ _ Hty) as [A [H1 [Hsat Hteq]]].
    assert (Hu : uniq G) by (eapply typing_uniq; exact H1).
    eapply T_ConvD; [ apply T_Dec; exact Hu | exact Hteq ].
  - (* st_tofloat_dec: [float(d)] of a decimal is the decimal. *)
    intros d D S G T HS HX Hty.
    destruct (tofloat_inv _ _ _ _ Hty) as [A [H1 [Hsat Hteq]]].
    assert (Hu : uniq G) by (eapply typing_uniq; exact H1).
    eapply T_ConvD; [ apply T_Dec; exact Hu | exact Hteq ].
  - (* st_spread1: the base of a spread stepped. *)
    intros e1 e1' l e2 Hstep IH D S G T HS HX Hty.
    destruct (spread_inv _ _ _ _ _ _ Hty) as [T0 [R [H2 [Hteq [[P H1] | [H1 Hl]]]]]].
    + eapply T_ConvD;
        [ eapply T_Spread; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact H2 ] | exact Hteq ].
    + eapply T_ConvD;
        [ eapply T_SpreadL; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact Hl | exact H2 ] | exact Hteq ].
  - (* st_spread2: the new value of a spread stepped. *)
    intros v1 l e2 e2' Hv Hstep IH D S G T HS HX Hty.
    destruct (spread_inv _ _ _ _ _ _ Hty) as [T0 [R [H2 [Hteq [[P H1] | [H1 Hl]]]]]].
    + eapply T_ConvD;
        [ eapply T_Spread; [ exact H1 | eapply IH; [ exact HS | exact HX | exact H2 ] ] | exact Hteq ].
    + eapply T_ConvD;
        [ eapply T_SpreadL; [ exact H1 | exact Hl | eapply IH; [ exact HS | exact HX | exact H2 ] ] | exact Hteq ].
  - (* st_spread: a spread of a finished record sets or adds the field.  The
       base's type says which, and [spread_step_typing] shows either way the
       result has the type the rule gives. *)
    intros fs l v Hrv Hv D S G T HS HX Hty.
    destruct (spread_inv _ _ _ _ _ _ Hty) as [T0 [R [H2 [Hteq [[P H1] | [H1 Hl]]]]]].
    + eapply T_ConvD; [ eapply spread_step_typing; eassumption | exact Hteq ].
    + eapply T_ConvD; [ eapply spread_step_typing_L; eassumption | exact Hteq ].
  - (* st_restrict1: the operand of a restrict stepped. *)
    intros e e' l Hstep IH D S G T HS HX Hty.
    destruct (restrict_inv _ _ _ _ _ Hty) as [R0 [T0 [R [H1 [H2 Hteq]]]]].
    eapply T_ConvD;
      [ eapply T_Restrict; [ eapply IH; [ exact HS | exact HX | exact H1 ] | exact H2 ] | exact Hteq ].
  - (* st_restrict: a restrict of a finished record takes out its first field. *)
    intros fs l Hrv D S G T HS HX Hty.
    destruct (restrict_inv _ _ _ _ _ Hty) as [R0 [T0 [R [H1 [H2 Hteq]]]]].
    eapply T_ConvD; [ eapply restrict_step_typing; eassumption | exact Hteq ].
  - (* st_fold1: the operand of a fold stepped. *)
    intros e e' Hstep IH D S G T HS HX Hty.
    destruct (fold_inv _ _ _ _ Hty) as [B [Hteq [Hlc0 [Hg Hb]]]].
    eapply T_ConvD; [ eapply T_Fold; [ exact Hlc0 | exact Hg | eapply IH; [ exact HS | exact HX | exact Hb ] ] | exact Hteq ].
  - (* st_unfold1: the operand of an unfold stepped. *)
    intros e e' Hstep IH D S G T HS HX Hty.
    destruct (unfold_inv _ _ _ _ Hty) as [B [Hlc0 [Hg [Hb Hteq]]]].
    eapply T_ConvD; [ eapply T_Unfold; [ exact Hlc0 | exact Hg | eapply IH; [ exact HS | exact HX | exact Hb ] ] | exact Hteq ].
  - (* st_unfold_fold: an unfold cancels the fold of a value.  The fold was
       typed at a recursive type equal to the one the unfold opens, and
       equal recursive types have equal unrollings. *)
    intros v Hv D S G T HS HX Hty.
    destruct (unfold_inv _ _ _ _ Hty) as [B [Hlc0 [Hg [Hb Hteq]]]].
    destruct (fold_inv _ _ _ _ Hb) as [B0 [Hmu [Hlc1 [Hg1 Hv0]]]].
    eapply T_ConvD; [ exact Hv0 | ].
    eapply teqD_trans; [ apply teq_teqD; apply teq_unroll; exact (teqD_Mu_teq _ _ _ Hmu) | exact Hteq ].
  - (* st_con1: the payload of a construction stepped. *)
    intros w tg e e' Hstep IH D S G T HS HX Hty.
    destruct (con_inv _ _ _ _ _ _ Hty) as [Ts [Hlt [Hp Hteq]]].
    eapply T_ConvD;
      [ eapply T_Con; [ exact Hlt | eapply IH; [ exact HS | exact HX | exact Hp ] ] | exact Hteq ].
  - (* st_match1: the scrutinee of a match stepped. *)
    intros w e e' ars Hstep IH D S G T HS HX Hty.
    destruct (match_inv _ _ _ _ _ _ Hty) as [L [Ts [T0 [Hs [Hwf [Harm [Hdef Hteq]]]]]]].
    eapply T_ConvD;
      [ eapply T_Match with (L := L);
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
    destruct (match_inv _ _ _ _ _ _ Hty) as [L [Ts [T0 [Hs [Hwf [Harm [Hdef Hteq]]]]]]].
    destruct (con_inv _ _ _ _ _ _ Hs) as [Ts' [Hlt [Hp Hgrp]]].
    apply teqD_Grp_inv in Hgrp. destruct Hgrp as [A [Eg Hsp]].
    injection Eg as Ew EA. subst w' A.
    apply teqD_spine_inv in Hsp.
    assert (Hv' : typing D G v (tag_payload w Ts tg))
      by (eapply T_ConvD; [ exact Hp | apply teqD_tag_payload; exact Hsp ]).
    pick fresh x for (L \u fv_exp body).
    assert (HxL : x `notin` L) by fsetdec.
    assert (Hxe : x `notin` fv_exp body) by fsetdec.
    assert (Hopen : typing D G (subst_exp v x (open_exp_wrt_exp body (e_fvar_f x))) T0)
      by (eapply typing_subst;
            [ exact HS | exact (Harm tg body Hf x HxL) | apply value_gen; exact Hv | exact Hv' ]).
    rewrite <- subst_intro in Hopen by exact Hxe.
    eapply T_ConvD; [ exact Hopen | exact Hteq ].
  - (* st_match_else: no arm names the tag, so the else runs. *)
    intros w w' tg v ars e0 Hv Hf Hd D S G T HS HX Hty.
    destruct (match_inv _ _ _ _ _ _ Hty) as [L [Ts [T0 [Hs [Hwf [Harm [Hdef Hteq]]]]]]].
    eapply T_ConvD; [ exact (Hdef e0 Hd) | exact Hteq ].
  - (* st_host: a foreign name steps to a value the host gives back at its
       type.  The typing of the name binds it to that type in [G] (the
       context [G0] of foreign names is part of [G], and a context binds a
       name once), and [host_val_typing] types the value there. *)
    intros x T0 v Hb Hh Hv D S G T HS HX Hty.
    destruct (fvar_inv _ _ _ _ Hty) as [s [Tx [Hbs [Hinst [Hteq Hu]]]]].
    assert (Hs : s = sch_mono T0) by (eapply binds_unique; [ exact Hbs | apply HX; exact Hb | exact Hu ]).
    subst s. rewrite (inst_mono_eq _ _ _ Hinst) in Hteq.
    eapply T_ConvD; [ exact (host_val_typing _ _ Hv D G Hu) | exact Hteq ].
  - (* stf_here: the FIRST field of a record stepped.  Congruence. *)
    intros l e e' fs Hstep IH D S G R HS HX Hft.
    inversion Hft; subst.
    eapply FT_cons; [ eapply IH; [ exact HS | exact HX | eassumption ] | eassumption ].
  - (* stf_cons: the first field is a value and a LATER field stepped. *)
    intros l v fs fs' Hv Hstep IHf D S G R HS HX Hft.
    inversion Hft; subst.
    eapply FT_cons; [ eassumption | eapply IHf; [ exact HS | exact HX | eassumption ] ].
  - (* stf_meth_here *)
    intros l e e' fs Hstep IH D S G R HS HX Hft.
    inversion Hft; subst.
    eapply FT_meth; [ eapply IH; [ exact HS | exact HX | eassumption ] | eassumption ].
  - (* stf_meth_cons *)
    intros l v fs fs' Hv Hstep IHf D S G R HS HX Hft.
    inversion Hft; subst.
    eapply FT_meth; [ eassumption | eapply IHf; [ exact HS | exact HX | eassumption ] ].
Qed.

(* The headline form of the induction above: with just the first half of the
   combined statement. *)
Theorem preservation : forall D S G e e' T,
  supp_ok D S -> typing D G e T -> step e e' -> typing D G e' T.
Proof.
  intros D S G e e' T HS Hty Hstep. eapply (proj1 (preservation_mut nil)); [ exact Hstep | exact HS | | exact Hty ].
  intros x s Hb. inversion Hb.
Qed.

(* Preservation for a program that calls the host: [G0] lists the foreign
   names, [G] is any context that has them, and the host may hand back any
   value of a function's return type. *)
Theorem preservation_host : forall G0 D S G e e' T,
  supp_ok D S -> host_incl G0 G -> typing D G e T -> @hstep G0 e e' -> typing D G e' T.
Proof.
  intros G0 D S G e e' T HS HX Hty Hstep.
  eapply (proj1 (preservation_mut G0)); [ exact Hstep | exact HS | exact HX | exact Hty ].
Qed.
