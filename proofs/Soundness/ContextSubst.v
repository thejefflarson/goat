(* The context-substitution relation and renamings. *)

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

(* ===================== context substitution relation ==================== *)

(* A scheme absorbs a substitution when, for every pair of kinding
   environments the substitution respects, each instance of the scheme maps to
   an instance of the substituted scheme. *)
Definition sch_subst (st:tsub) (sr:rsub) (s s':scheme) : Prop :=
  forall D D', kres D D' st -> rkres D D' sr -> forall W, inst D W s -> inst D' (ap_typ st sr W) s'.

(* The context-substitution relation: every binding of [G] has a corresponding
   binding in [G'] whose scheme absorbs the substituted instances.  [G'] may
   carry EXTRA bindings (so this relation also expresses weakening, with the
   identity substitution). *)
Definition ctx_subst (st:tsub) (sr:rsub) (G G':ctx) : Prop :=
  forall x s, binds x s G -> exists s', binds x s' G' /\ sch_subst st sr s s'.

Lemma ctx_subst_binds : forall st sr G G' x s,
  ctx_subst st sr G G' -> binds x s G ->
  exists s', binds x s' G' /\ sch_subst st sr s s'.
Proof. intros st sr G G' x s H Hb. apply H; exact Hb. Qed.

Lemma ctx_subst_cons : forall st sr x s0 s0' G G',
  sch_subst st sr s0 s0' -> ctx_subst st sr G G' ->
  ctx_subst st sr ((x ~ s0) ++ G) ((x ~ s0') ++ G').
Proof.
  intros st sr x s0 s0' G G' Hs0 HG y sy Hb.
  apply binds_cons_1 in Hb. destruct Hb as [[Hy Hsy]|Hb].
  - subst. exists s0'. split; [ apply binds_cons_2; reflexivity | exact Hs0 ].
  - destruct (HG y sy Hb) as [s' [Hb' Hss]]. exists s'. split; [ apply binds_cons_3; auto | exact Hss ].
Qed.

Lemma binds_ftv_sch : forall x s G, binds x s G -> ftv_sch s [<=] ftv_ctx G.
Proof.
  induction G as [|[y sy] G IH]; intros Hb; [inversion Hb|].
  apply binds_cons_1 in Hb. simpl. destruct Hb as [[Hy Hs]|Hb].
  - subst. fsetdec.
  - specialize (IH Hb). fsetdec.
Qed.

Lemma binds_frv_sch : forall x s G, binds x s G -> frv_sch s [<=] frv_ctx G.
Proof.
  induction G as [|[y sy] G IH]; intros Hb; [inversion Hb|].
  apply binds_cons_1 in Hb. simpl. destruct Hb as [[Hy Hs]|Hb].
  - subst. fsetdec.
  - specialize (IH Hb). fsetdec.
Qed.

Lemma sch_subst_mono : forall st sr T,
  sch_subst st sr (sch_mono T) (sch_mono (ap_typ st sr T)).
Proof.
  intros st sr T D D' Hk Hr W HW. apply inst_mono_eq in HW. subst W. apply inst_mono_self.
Qed.

(* a substitution fixing a scheme's free vars preserves its instances pointwise:
   this is the [T-Var] "re-chosen instance" with no renaming needed. *)
Lemma sch_subst_fix : forall st sr s,
  (forall a, a `in` ftv_sch s -> st a = typ_Var a) ->
  (forall r, r `in` frv_sch s -> sr r = row_Var r) ->
  lc_sub st sr ->
  sch_subst st sr s s.
Proof.
  intros st sr s Hf Hfr Hl D D' Hk Hkr W [pt [pr [Hpt [Hpr [HW [Hsat [Hrks Hpl]]]]]]].
  exists (fun a => if AtomSetImpl.mem a (s_tq s) then ap_typ st sr (pt a) else typ_Var a),
         (fun r => if AtomSetImpl.mem r (s_rq s) then ap_row st sr (pr r) else row_Var r).
  split; [| split; [| split; [| split; [| split]]]].
  - intros a Ha. destruct (AtomSetImpl.mem a (s_tq s)) eqn:Em;
      [apply AtomSetFacts.mem_iff in Em; contradiction|reflexivity].
  - intros r Hr. destruct (AtomSetImpl.mem r (s_rq s)) eqn:Em;
      [apply AtomSetFacts.mem_iff in Em; contradiction|reflexivity].
  - rewrite HW. rewrite ap_typ_comp. apply ap_typ_ext.
    + intros a Ha. unfold tcomp. destruct (AtomSetImpl.mem a (s_tq s)) eqn:Em.
      * reflexivity.
      * apply AtomSetFacts.not_mem_iff in Em.
        rewrite (Hpt a Em). simpl.
        assert (a `in` ftv_sch s) by (unfold ftv_sch; apply AtomSetImpl.diff_3; auto).
        rewrite (Hf a H). reflexivity.
    + intros r Hr. unfold rcomp. destruct (AtomSetImpl.mem r (s_rq s)) eqn:Em.
      * reflexivity.
      * apply AtomSetFacts.not_mem_iff in Em.
        rewrite (Hpr r Em). simpl.
        assert (r `in` frv_sch s) by (unfold frv_sch; apply AtomSetImpl.diff_3; auto).
        rewrite (Hfr r H). reflexivity.
  - intros a Ha. assert (Hm : AtomSetImpl.mem a (s_tq s) = true)
      by (apply AtomSetFacts.mem_iff; exact Ha).
    rewrite Hm. eapply sat_ap; [ exact Hk | exact Hkr | apply Hsat; exact Ha ].
  - intros r Hr. assert (Hm : AtomSetImpl.mem r (s_rq s) = true)
      by (apply AtomSetFacts.mem_iff; exact Hr).
    rewrite Hm. eapply rkok_ap; [ exact Hk | exact Hkr | apply Hrks; exact Hr ].
  - split.
    + intros a. cbv beta. destruct (AtomSetImpl.mem a (s_tq s));
        [ apply ap_lc; [ exact Hl | apply (proj1 Hpl) ] | exact I ].
    + intros r. cbv beta. destruct (AtomSetImpl.mem r (s_rq s));
        [ apply ap_lcr; [ exact Hl | apply (proj2 Hpl) ] | exact I ].
Qed.

(* A renaming has closed images. *)
Lemma lc_sub_ren : forall g gr, lc_sub (fun a => typ_Var (g a)) (fun r => row_Var (gr r)).
Proof. intros. split; intros; exact I. Qed.

Lemma ren_lc : forall g gr T k, lct k T -> lct k (ren_typ g gr T).
Proof. intros. unfold ren_typ. apply ap_lc; [ apply lc_sub_ren | assumption ]. Qed.

Lemma ren_lcr : forall g gr R k, lcr k R -> lcr k (ren_row g gr R).
Proof. intros. unfold ren_row. apply ap_lcr; [ apply lc_sub_ren | assumption ]. Qed.

(* The environment seen through a renaming of its atoms. *)
Definition dperm (g gr : atom -> atom) (D : denv) : denv :=
  DEnv (fun a => D (g a)) (fun r => drk D (gr r)).

Lemma kres_ren : forall g gr D, (forall a, g (g a) = a) ->
  kres D (dperm g gr D) (fun a => typ_Var (g a)).
Proof.
  intros g gr D Hi a. simpl. unfold dperm. simpl. rewrite Hi. apply finer_refl.
Qed.

Lemma rkres_ren : forall g gr D, (forall r, gr (gr r) = r) ->
  rkres D (dperm g gr D) (fun r => row_Var (gr r)).
Proof.
  intros g gr D Hi r. unfold rkok. simpl. unfold dperm. simpl. rewrite Hi.
  split; [ apply finer_refl | intros l H; exact H ].
Qed.

Lemma sat_ren : forall g gr D k T, (forall a, g (g a) = a) -> (forall r, gr (gr r) = r) ->
  sat D k T -> sat (dperm g gr D) k (ren_typ g gr T).
Proof.
  intros g gr D k T Hi Hri H. unfold ren_typ. eapply sat_ap; [ apply kres_ren; exact Hi | apply rkres_ren; exact Hri | exact H ].
Qed.

(* renaming a scheme's instance along a bijection fixing the scheme's free vars
   lands on another instance of the SAME scheme, in the renamed environment. *)
Lemma inst_ren_same : forall g gr D s W,
  (forall a, a `in` ftv_sch s -> g a = a) ->
  (forall r, r `in` frv_sch s -> gr r = r) ->
  (forall a, g (g a) = a) -> (forall r, gr (gr r) = r) ->
  inst D W s -> inst (dperm g gr D) (ren_typ g gr W) s.
Proof.
  intros g gr D s W Hgf Hgrf Hgi Hgri [pt [pr [Hpt [Hpr [HW [Hsat [Hrks Hpl]]]]]]].
  exists (fun a => if AtomSetImpl.mem a (s_tq s) then ren_typ g gr (pt a) else typ_Var a),
         (fun r => if AtomSetImpl.mem r (s_rq s) then ren_row g gr (pr r) else row_Var r).
  split; [| split; [| split; [| split; [| split]]]].
  - intros a Ha. destruct (AtomSetImpl.mem a (s_tq s)) eqn:Em;
      [apply AtomSetFacts.mem_iff in Em; contradiction|reflexivity].
  - intros r Hr. destruct (AtomSetImpl.mem r (s_rq s)) eqn:Em;
      [apply AtomSetFacts.mem_iff in Em; contradiction|reflexivity].
  - rewrite HW. unfold ren_typ at 1. rewrite ap_typ_comp. apply ap_typ_ext.
    + intros a Ha. unfold tcomp. destruct (AtomSetImpl.mem a (s_tq s)) eqn:Em.
      * unfold ren_typ. reflexivity.
      * apply AtomSetFacts.not_mem_iff in Em.
        rewrite (Hpt a Em). simpl. unfold rt.
        assert (a `in` ftv_sch s) by (unfold ftv_sch; apply AtomSetImpl.diff_3; auto).
        rewrite (Hgf a H). reflexivity.
    + intros r Hr. unfold rcomp. destruct (AtomSetImpl.mem r (s_rq s)) eqn:Em.
      * unfold ren_row. reflexivity.
      * apply AtomSetFacts.not_mem_iff in Em.
        rewrite (Hpr r Em). simpl. unfold rr.
        assert (r `in` frv_sch s) by (unfold frv_sch; apply AtomSetImpl.diff_3; auto).
        rewrite (Hgrf r H). reflexivity.
  - intros a Ha. assert (Hm : AtomSetImpl.mem a (s_tq s) = true)
      by (apply AtomSetFacts.mem_iff; exact Ha).
    rewrite Hm. apply sat_ren; [ exact Hgi | exact Hgri | apply Hsat; exact Ha ].
  - intros r Hr. assert (Hm : AtomSetImpl.mem r (s_rq s) = true)
      by (apply AtomSetFacts.mem_iff; exact Hr).
    rewrite Hm. unfold ren_row.
    eapply rkok_ap; [ apply kres_ren; exact Hgi | apply rkres_ren; exact Hgri | apply Hrks; exact Hr ].
  - split.
    + intros a. cbv beta. destruct (AtomSetImpl.mem a (s_tq s));
        [ apply ren_lc; apply (proj1 Hpl) | exact I ].
    + intros r. cbv beta. destruct (AtomSetImpl.mem r (s_rq s));
        [ apply ren_lcr; apply (proj2 Hpl) | exact I ].
Qed.

(* applying [st,sr] after a renaming equals applying the precomposed subst *)
Lemma ap_precomp : forall st sr g gr X,
  ap_typ (fun a => st (g a)) (fun r => sr (gr r)) X = ap_typ st sr (ren_typ g gr X).
Proof.
  intros. unfold ren_typ. rewrite ap_typ_comp. apply ap_typ_ext; intros.
  - unfold tcomp, rt. simpl. reflexivity.
  - unfold rcomp, rr. simpl. reflexivity.
Qed.

(* the context-substitution relation is stable under precomposing [st,sr] with a
   renaming that fixes the context's free variables. *)
Lemma ctx_subst_precomp : forall st sr g gr G G',
  (forall a, g (g a) = a) -> (forall r, gr (gr r) = r) ->
  ctx_subst st sr G G' ->
  (forall a, a `in` ftv_ctx G -> g a = a) ->
  (forall r, r `in` frv_ctx G -> gr r = r) ->
  ctx_subst (fun a => st (g a)) (fun r => sr (gr r)) G G'.
Proof.
  intros st sr g gr G G' Hgi Hgri HG Hgf Hgrf x s Hb.
  destruct (HG x s Hb) as [s' [Hb' Hss]]. exists s'. split; [exact Hb'|].
  intros D D' Hk Hkr W HW.
  assert (Hk2 : kres (dperm g gr D) D' st).
  { intros a. unfold dperm. unfold kres in Hk. specialize (Hk (g a)). simpl in Hk.
    simpl. rewrite Hgi in Hk. exact Hk. }
  assert (Hkr2 : rkres (dperm g gr D) D' sr).
  { intros r. unfold dperm. unfold rkres in Hkr. specialize (Hkr (gr r)). simpl in Hkr.
    simpl. rewrite Hgri in Hkr. exact Hkr. }
  rewrite ap_precomp. apply (Hss _ _ Hk2 Hkr2). apply inst_ren_same.
  - intros a Ha. apply Hgf.
    assert (ftv_sch s [<=] ftv_ctx G) by (eapply binds_ftv_sch; eauto). fsetdec.
  - intros r Hr. apply Hgrf.
    assert (frv_sch s [<=] frv_ctx G) by (eapply binds_frv_sch; eauto). fsetdec.
  - exact Hgi.
  - exact Hgri.
  - exact HW.
Qed.

(* ================= toward the general type/row substitution lemma ======== *)

Fixpoint lset (l:list atom) : atoms :=
  match l with [] => {} | a :: l' => add a (lset l') end.

Lemma lset_in : forall x l, x `in` lset l <-> List.In x l.
Proof.
  induction l as [|a l IH]; simpl.
  - split; [fsetdec | intros []].
  - rewrite AtomSetFacts.add_iff, IH. split.
    + intros [H|H]; [left; auto | right; auto].
    + intros [H|H]; [left; auto | right; auto].
Qed.

Lemma typing_uniq_mut :
  (forall D G e T, typing D G e T -> uniq G) /\
  (forall D G fs R, field_typing D G fs R -> uniq G).
Proof.
  apply typing_field_mutind; intros; auto;
    (* T_Abs / T_Let: recover uniq G from the cofinite body premise *)
    try (pick fresh x;
         match goal with
         | H : forall y, y `notin` ?L -> uniq _ |- uniq ?G =>
             specialize (H x ltac:(auto)); apply uniq_cons_iff in H; apply H
         end).
Qed.

Lemma typing_uniq : forall D G e T, typing D G e T -> uniq G.
Proof. intros. eapply (proj1 typing_uniq_mut); eauto. Qed.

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

(* identity-substitution instance of [ctx_subst] with extra target bindings:
   this is exactly what weakening needs. *)
Lemma ctx_subst_weaken : forall G G',
  (forall x s, binds x s G -> binds x s G') ->
  ctx_subst idt idr G G'.
Proof.
  intros G G' Hsub x s Hb. exists s. split; [ apply Hsub; exact Hb |].
  apply sch_subst_fix; [ intros; reflexivity | intros; reflexivity | apply lc_sub_id ].
Qed.

Lemma ftv_sch_mono : forall T, ftv_sch (sch_mono T) [=] ftv_typ T.
Proof. intro T. unfold ftv_sch, sch_mono; simpl. fsetdec. Qed.
Lemma frv_sch_mono : forall T, frv_sch (sch_mono T) [=] frv_typ T.
Proof. intro T. unfold frv_sch, sch_mono; simpl. fsetdec. Qed.

Definition tr_supp (st:tsub) (sr:rsub) (A:atoms) : Prop :=
  (forall a, a `notin` A -> st a = typ_Var a) /\
  (forall r, r `notin` A -> sr r = row_Var r) /\
  lc_sub st sr.

Definition tr_compat (st:tsub) (sr:rsub) (G G':ctx) : Prop :=
  (forall a, a `in` ftv_ctx G -> ftv_typ (st a) [<=] ftv_ctx G') /\
  (forall a, a `in` ftv_ctx G -> frv_typ (st a) [<=] frv_ctx G') /\
  (forall r, r `in` frv_ctx G -> ftv_row (sr r) [<=] ftv_ctx G') /\
  (forall r, r `in` frv_ctx G -> frv_row (sr r) [<=] frv_ctx G').
