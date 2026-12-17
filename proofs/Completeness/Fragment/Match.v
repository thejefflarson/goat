(* Completeness of algorithm W, stage 7.9e: [match] over the fragment
   (docs/archive/phase7-proof-plan.md).

   [match] runs its scrutinee, unifies the scrutinee's type with the group at
   one fresh atom per parameter (as [con] does, Completeness/Fragment/TagConstruct.v), takes one
   more fresh atom for the result type, and runs the arms against it
   (Completeness/Fragment/Arms.v).  The parameter atoms and the result atom stand for
   the derivation's parameters and result type.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.Sorts.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Held.Held.
Require Import Goat.Inference.Held.Discharge.
Require Import Goat.Inference.Sound.
Require Import Goat.Inference.Held.Instance.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Inference.Elaboration.Close.
Require Import Goat.Soundness.Meta.
Require Import Goat.Inference.Elaboration.Coerce.
Require Import Goat.Completeness.Conversion.Discharge.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordFree.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Core.Constructs.
Require Import Goat.Completeness.Conversion.Live.
Require Import Goat.Completeness.Conversion.LiveRecordFree.
Require Import Goat.Completeness.Conversion.Bounds.
Require Import Goat.Completeness.Conversion.ContextW.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Conversion.ContextRecords.
Require Import Goat.Completeness.Conversion.Done.
Require Import Goat.Completeness.Fragment.RecordFreeCore.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.Cases.
Require Import Goat.Completeness.Fragment.CasesFunctionCall.
Require Import Goat.Completeness.Fragment.CasesSequence.
Require Import Goat.Completeness.Fragment.RecordLiteral.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Completeness.Fragment.TagPayload.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Goat.Completeness.Fragment.TagConstruct.
Require Import Goat.Completeness.Fragment.Arms.
Import ListNotations.

Lemma lnT_unit_mono : forall s L L' LR U, L [<=] L' -> lnT s L LR typ_Unit [<=] lnT s L' LR U.
Proof.
  intros s L L' LR U Hl y Hy. unfold lnT in *. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
  - apply AtomSetFacts.union_iff. left. exact (limgT_mono s L L' LR LR Hl (fun z Hz => Hz) y Hy).
  - exfalso. simpl in Hy. revert Hy. fsetdec.
Qed.

Lemma lnR_unit_mono : forall s L L' LR U, L [<=] L' -> lnR s L LR typ_Unit [<=] lnR s L' LR U.
Proof.
  intros s L L' LR U Hl y Hy. unfold lnR in *. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
  - apply AtomSetFacts.union_iff. left. exact (limgR_mono s L L' LR LR Hl (fun z Hz => Hz) y Hy).
  - exfalso. simpl in Hy. revert Hy. fsetdec.
Qed.

Lemma FrQ_ext : forall D Dd Sg n U L LR V,
  LOld n L -> pf V -> atT n V -> ps Sg V -> EvT V -> ftv_typ V [<=] L -> frv_typ V [<=] LR ->
  LiveG evA evA (L `union` {{ ea n }}) LR D Dd (supd Sg (ea n) U) ->
  FrQ D Dd (supd Sg (ea n) U) (Datatypes.S n) V.
Proof.
  intros D Dd Sg n U L LR V Hlo Hp Ha Hs He Hl Hr Hlv.
  refine (conj Hp (conj (atT_mono n (Datatypes.S n) V (Nat.le_succ_diag_r n) Ha)
            (conj (ps_fresh Sg n U L V Hlo Hp Hl Hs) (conj He _)))).
  refine (LiveG_mono _ _ _ _ _ _ _ _ _ _ _ Hlv).
  - intros y Hy. apply AtomSetFacts.union_iff. left. exact (Hl y Hy).
  - exact Hr.
Qed.

Lemma F2_factor : forall Sx S3 s L LR Dd n D' n' Vs Us,
  map (apT Sx) Vs = Us -> ftv_typ (spine Vs) [<=] L -> frv_typ (spine Vs) [<=] LR ->
  SemW evA evA L LR Dd Sx n s D' n' S3 ->
  Forall2 (fun Tr T0 => teq (apT S3 Tr) T0) (map (apT s) Vs) Us.
Proof.
  intros Sx S3 s L LR Dd n D' n' Vs. induction Vs as [|V Vs IH]; intros Us Hm Hf Hr Sem; simpl in Hm |- *.
  - subst Us. constructor.
  - subst Us. constructor.
    + apply teq_sym. exact (SemW_factor evA evA L LR Dd Sx n s D' n' S3 V Sem
        (fun y Hy => Hf y (proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hy)))
        (fun y Hy => Hr y (proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hy)))).
    + apply (IH _ eq_refl); [ | | exact Sem ]; [ intros y Hy; apply Hf; simpl; fsetdec | intros y Hy; apply Hr; simpl; fsetdec ].
Qed.

Lemma F2_fresh : forall S3 n U L Tsr Ts0,
  Forall2 (fun Tr T0 => teq (apT S3 Tr) T0) Tsr Ts0 -> LOld n L -> ftv_typ (spine Tsr) [<=] L ->
  Forall2 (fun Tr T0 => teq (apT (supd S3 (ea n) U) Tr) T0) Tsr Ts0.
Proof.
  intros S3 n U L Tsr Ts0 H Ho. induction H as [|a b l l' Hab Hl IH]; intros Hf; constructor.
  - rewrite (apT_fresh S3 n U L a Ho (fun y Hy => Hf y (proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hy)))). exact Hab.
  - apply IH. intros y Hy. apply Hf. simpl. fsetdec.
Qed.

Lemma Q_match : forall Dd Gd w Ts0 e ars T, length Ts0 = nparams w ->
  PQ (typ_Grp w (spine Ts0)) -> PQ T -> arms_wf_b w ars = true ->
  QStmt Dd Gd e (typ_Grp w (spine Ts0)) -> ArmsStmt Dd Gd w Ts0 T ars ->
  QStmt Dd Gd (e_match w e ars) T.
Proof.
  intros Dd Gd w Ts0 e ars T Hlen HPQ HPQT Hwb IH IHa L LR D n Sg G HQ.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH L LR D n Sg G HQ))
    as (s1 & D1 & n1 & S1 & T1 & e' & St1 & Sem1 & HN1 & Hnv1 & FT1 & Heq1 & Hg1 & Hl1).
  pose proof (Acc_run Dd L LR Sg n s1 D1 n1 S1 T1 Sem1 HN1) as Acc1.
  pose proof (QS_next Dd Gd L LR D n Sg G s1 D1 n1 S1 T1 HQ Sem1 HN1 FT1) as HQ1.
  pose proof (lnT_self s1 L LR T1) as (HsT & HsT').
  set (Lm := lnT s1 L LR T1) in *. set (LRm := lnR s1 L LR T1) in *.
  pose proof (PQ_spine w Ts0 HPQ) as HUs.
  assert (Hspn : spn w 0 (spine (fresh_tys n1 (length Ts0)))).
  { exact (spn_len w Ts0 _ 0 (eq_sym (fresh_tys_length (length Ts0) n1)) (proj2 (proj2 HPQ))). }
  set (V0 := typ_Grp w (spine (fresh_tys n1 (length Ts0)))).
  destruct FT1 as (pT & aT & psT & eT & lT).
  assert (HV0e : apT (supds S1 n1 Ts0) V0 = typ_Grp w (spine Ts0)).
  { unfold V0. change (apT (supds S1 n1 Ts0) (typ_Grp w (spine (fresh_tys n1 (length Ts0)))))
      with (typ_Grp w (apT (supds S1 n1 Ts0) (spine (fresh_tys n1 (length Ts0))))).
    rewrite apT_spine, supds_fresh_tys. reflexivity. }
  destruct (QS_unify_fresh_list Dd Gd Lm LRm D1 n1 S1 (apC s1 G) Ts0 T1 V0 HQ1 HUs pT
              (conj (pf_spine_fresh _ _) Hspn) HsT HsT'
              (ftv_spine_fresh Ts0 n1 Lm)
              (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) (frv_spine_fresh _ _ y Hy)))
              psT (ps_spine_fresh _ _ _)
              (eq_ind_r (fun Z => teq _ Z) Heq1 HV0e) Hnv1
              (nv_spine _ (Forall_fresh_tys nv_no_presence_unifier (fun _ => I) _ _)))
    as (s2 & D2 & n2 & S3 & Stu & Sem & Semx & HN2).
  pose proof (QS_fresh_list Dd Gd LRm D1 (apC s1 G) Ts0 n1 Lm S1 HQ1 HUs) as QSx.
  assert (FSp : FrQ D2 Dd S3 n2 (apT s2 (spine (fresh_tys n1 (length Ts0))))).
  { exact (FrQ_ap _ _ Dd _ _ s2 D2 n2 S3 _ Semx (ftv_spine_fresh Ts0 n1 Lm)
             (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) (frv_spine_fresh _ _ y Hy)))
             (pf_spine_fresh _ _) (ps_spine_fresh _ _ _) (EvT_spine _ (EvT_fresh_tys _ _))). }
  assert (FV : FrQ D2 Dd S3 n2 (apT s2 V0)).
  { exact (FrQ_ap _ _ Dd _ _ s2 D2 n2 S3 V0 Semx (ftv_spine_fresh Ts0 n1 Lm)
             (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) (frv_spine_fresh _ _ y Hy)))
             (conj (pf_spine_fresh _ _) Hspn) (ps_spine_fresh _ _ _) (EvT_spine _ (EvT_fresh_tys _ _))). }
  pose proof (QS_next Dd Gd _ _ D1 _ _ (apC s1 G) s2 D2 n2 S3 (apT s2 V0) QSx Semx HN2 FV) as QS2.
  set (LA := lnT s2 (Lx n1 Ts0 Lm) LRm (apT s2 V0)) in *.
  set (LRA := lnR s2 (Lx n1 Ts0 Lm) LRm (apT s2 V0)) in *.
  pose proof (Acc_step Dd L LR Sg n s1 D1 n1 S1 Lm LRm s2 D2 n2 S3 typ_Unit Acc1 Sem HN2) as Acc2.
  pose proof (Acc_mono _ _ _ _ _ _ _ _ _ _ _ _ _ Acc2
                (lnT_unit_mono s2 Lm (Lx n1 Ts0 Lm) LRm (apT s2 V0) (Lx_sub Ts0 n1 Lm))
                (lnR_unit_mono s2 Lm (Lx n1 Ts0 Lm) LRm (apT s2 V0) (Lx_sub Ts0 n1 Lm))) as Acc2'.
  pose proof QS2 as (Hd2 & Hrow2 & Hlo2 & _).
  pose proof (QS_fresh Dd Gd LA LRA D2 D2 n2 S3 (apC s2 (apC s1 G)) k_Any T QS2
                (DOk_mono D2 n2 (Datatypes.S n2) Hd2 (Nat.le_succ_diag_r n2)) Hrow2
                (DOk_ea D2 n2 n2 Hd2 (le_n n2)) (fun _ _ => eq_refl) (fun _ => eq_refl) (sat_any _ _) HPQT) as QS3.
  pose proof QS3 as (_ & _ & _ & _ & _ & _ & HLv3 & _).
  set (Sx' := supd S3 (ea n2) T) in *.
  assert (HspA : ftv_typ (apT s2 (spine (fresh_tys n1 (length Ts0)))) [<=] LA)
    by exact (ftv_lnT s2 (Lx n1 Ts0 Lm) LRm (apT s2 V0)).
  assert (HspR : frv_typ (apT s2 (spine (fresh_tys n1 (length Ts0)))) [<=] LRA)
    by exact (frv_lnR s2 (Lx n1 Ts0 Lm) LRm (apT s2 V0)).
  assert (HspAm : ftv_typ (spine (map (apT s2) (fresh_tys n1 (length Ts0)))) [<=] LA)
    by (rewrite <- apT_spine; exact HspA).
  assert (HspRm : frv_typ (spine (map (apT s2) (fresh_tys n1 (length Ts0)))) [<=] LRA)
    by (rewrite <- apT_spine; exact HspR).
  destruct FSp as (fp & fa & fs & fe & fl).
  assert (HC3 : ArmsCtx Dd w Ts0 T D2 (Datatypes.S n2) Sx' (map (apT s2) (fresh_tys n1 (length Ts0)))
                  (typ_Var (ea n2)) (LA `union` {{ ea n2 }}) LRA).
  { unfold ArmsCtx. rewrite <- apT_spine.
    refine (conj (FrQ_ext D2 Dd S3 n2 T LA LRA _ Hlo2 fp fa fs fe HspA HspR HLv3) (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
    - exact (FrQ_var_fresh D2 Dd Sx' n2 LA LRA HLv3).
    - exact (spn_ap (sT s2) (sR s2) _ w 0 Hspn).
    - intros y Hy. apply AtomSetFacts.union_iff. left. first [ exact (HspA y Hy) | exact (HspAm y Hy) ].
    - first [ exact HspR | exact HspRm ].
    - exact (ftv_var_fresh n2 LA).
    - intros y Hy. simpl in Hy. exfalso. revert Hy. fsetdec.
    - apply (F2_fresh S3 n2 T LA _ Ts0); [ | exact Hlo2 | first [ exact HspA | exact HspAm ] ].
      apply (F2_factor (supds S1 n1 Ts0) S3 s2 (Lx n1 Ts0 Lm) LRm Dd _ D2 n2 _ Ts0 (supds_fresh_tys Ts0 n1 S1)
               (ftv_spine_fresh Ts0 n1 Lm) (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) (frv_spine_fresh _ _ y Hy)))
               Semx).
    - unfold Sx'. rewrite apT_Var, supd_same. apply teq_refl.
    - exact (nv_apT s2 _ HN2 (nv_spine _ (Forall_fresh_tys nv_no_presence_unifier (fun _ => I) _ _))).
    - exact I. }
  assert (Hx : fresh_var G (e_match w e ars) `notin` dom (apC s2 (apC s1 G)))
    by (rewrite !dom_apC; exact (fresh_var_notin_dom G (e_match w e ars))).
  assert (Hxf : fresh_var G (e_match w e ars) `notin` fv_arms ars).
  { pose proof (fresh_var_notin_fv G (e_match w e ars)) as H. simpl in H. fsetdec. }
  destruct (IHa _ _ D2 (Datatypes.S n2) Sx' _ _ _ _ QS3 HC3 Hx Hxf)
    as (s3 & D3 & n3 & S4 & T3 & ars' & St3 & Sem3 & HN3 & Hnv3 & FT3 & Heq3).
  pose proof (SemW_unfresh evA evA LA LRA Dd S3 n2 T s3 D3 n3 S4 Hlo2 Sem3) as Sem3'.
  pose proof (Acc_step Dd L LR Sg n (scomp s2 s1) D2 n2 S3 LA LRA s3 D3 n3 S4 T3 Acc2' Sem3' HN3) as (Hsem3 & _).
  refine (DoneQ_mk L LR Dd G (e_match w e ars) D n Sg T (scomp s3 (scomp s2 s1)) D3 n3 S4 T3
            (e_match w (coerce nil e') ars') _ Hsem3 (NvS_scomp _ _ HN3 (NvS_scomp _ _ HN2 HN1)) Hnv3 FT3 Heq3
            eq_refl eq_refl).
  pose proof (Stable_below _ (Stable_and _ _ St1 (Stable_and _ _ Stu St3))) as HSt. stable_run HSt.
  destruct Hf as (E1 & E2 & E3). cbn [infer]. rewrite Hwb, E1. cbn zeta.
  rewrite <- Hlen. unfold V0 in E2. rewrite E2, E3. reflexivity.
Qed.
