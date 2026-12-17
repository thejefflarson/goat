(* Completeness of algorithm W, stage 7.9d: the operators, on the machinery of
   Completeness/Fragment/CasesSequence.v.  Arithmetic needs the operand type not to be a record
   when the operator's sort is Numeric or Quot (a rule premise, as the fragment
   leaves record arithmetic out).  Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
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
Require Import Goat.Calculus.IsoRecursive.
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
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.Cases.
Require Import Goat.Completeness.Fragment.CasesFunctionCall.
Require Import Goat.Completeness.Fragment.CasesSequence.
Require Import Goat.Completeness.Fragment.CasesConditional.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma ftv_apT_lnT : forall s L LR L2 LR2 V U, L [<=] L2 -> LR [<=] LR2 ->
  ftv_typ V [<=] L -> frv_typ V [<=] LR ->
  ftv_typ (apT s V) [<=] lnT s L2 LR2 U /\ frv_typ (apT s V) [<=] lnR s L2 LR2 U.
Proof.
  intros s L LR L2 LR2 V U H1 H2 Hv Hr.
  destruct (ftv_apT_limg s L LR V Hv Hr) as [A B]. split; intros y Hy.
  - apply limgT_lnT. exact (limgT_mono s L L2 LR LR2 H1 H2 y (A y Hy)).
  - apply limgR_lnR. exact (limgR_mono s L L2 LR LR2 H1 H2 y (B y Hy)).
Qed.

Lemma Q_arith : forall Dd Gd e1 o e2 A,
  kind o <> k_cmp -> sat Dd (generic_sort o) A -> PQ A ->
  QStmt Dd Gd e1 A -> QStmt Dd Gd e2 A -> QStmt Dd Gd (e_bin e1 o e2) A.
Proof.
  intros Dd Gd e1 o e2 A Hk Hs HPQ IH1 IH2 L LR D n Sg G HQ.
  destruct (Q_run0 Dd Gd e1 A L LR D n Sg G IH1 HQ)
    as (s1 & D1 & n1 & Sa & Ta & e1' & St1 & Sem1 & Fa & Heq1 & Hg1 & Hl1 & HN1 & Hnv1 & Acc1 & QS1 & Hs1 & Hs1').
  destruct (Q_run Dd Gd e2 A L LR Sg n _ _ _ D1 n1 Sa _ IH2 QS1 Acc1)
    as (s2 & D2 & n2 & Sb & Tb & e2' & St2 & Sem2 & Fb & Heq2 & Hg2 & Hl2 & HN2 & Hnv2 & Acc2 & QS2 & Hs2 & Hs2').
  destruct Fa as (pTa & aTa & sTa & eTa & lTa).
  pose proof (FrQ_ap _ _ Dd Sa n1 s2 D2 n2 Sb Ta Sem2 Hs1 Hs1' pTa sTa eTa) as FX1.
  pose proof (ftv_apT_lnT s2 _ _ _ _ Ta Tb (fun y Hy => Hy) (fun y Hy => Hy) Hs1 Hs1') as (HX1 & HX1').
  pose proof QS2 as (Hd2 & Hrow2 & Hlo2 & _).
  assert (Heq : teq (apT Sb (apT s2 Ta)) (apT (supd Sb (ea n2) A) (typ_Var (ea n2)))).
  { rewrite apT_Var, supd_same.
    eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA _ _ Dd Sa n1 s2 D2 n2 Sb Ta Sem2 Hs1 Hs1') | ].
    exact Heq1. }
  destruct (Q_unify_fresh_step Dd Gd L LR Sg n _ _ _ D2 (upd D2 (ea n2) (generic_sort o)) n2 Sb _
              (generic_sort o) A (apT s2 Ta) (typ_Var (ea n2)) QS2 Acc2
              (DOk_upd D2 n2 _ Hd2) (DrowW_upd _ _ _ Hrow2) (upd_same _ _ _)
              (fun a Ha => upd_other D2 (ea n2) (generic_sort o) a (fun E => Hlo2 a Ha n2 (le_n n2) E))
              (fun _ => eq_refl) Hs HPQ (proj1 FX1) I HX1 HX1' (ftv_var_fresh n2 _)
              (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) Hy))
              (proj1 (proj2 (proj2 FX1))) I Heq (nv_apT s2 Ta HN2 Hnv1) I)
    as (s3 & D3 & n3 & S3 & Stu3 & Sem3 & Fbeta & Fc & HN3 & Acc3 & QS3).
  destruct Fb as (pTb & aTb & sTb & eTb & lTb).
  pose proof (FrQ_ap _ _ Dd Sb n2 s3 D3 n3 S3 Tb Sem3 Hs2 Hs2' pTb sTb eTb) as FX2.
  pose proof (ftv_apT_lnT s3 _ _ (_ `union` {{ ea n2 }}) _ Tb (apT s3 (typ_Var (ea n2)))
                (fun y Hy => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hy)) (fun y Hy => Hy) Hs2 Hs2')
    as (HX2 & HX2').
  assert (Heq' : teq (apT S3 (apT s3 Tb)) (apT S3 (apT s3 (typ_Var (ea n2))))).
  { eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA _ _ Dd Sb n2 s3 D3 n3 S3 Tb Sem3 Hs2 Hs2') | ].
    eapply teq_trans; [ exact Heq2 | exact Fc ]. }
  destruct (Q_unify_step Dd Gd L LR Sg n _ _ _ D3 n3 S3 _ (apT s3 Tb) (apT s3 (typ_Var (ea n2))) QS3 Acc3
              (proj1 FX2) (proj1 Fbeta) HX2 HX2'
              (ftv_lnT s3 _ _ (apT s3 (typ_Var (ea n2)))) (frv_lnR s3 _ _ (apT s3 (typ_Var (ea n2))))
              (proj1 (proj2 (proj2 FX2))) (proj1 (proj2 (proj2 Fbeta))) Heq'
              (nv_apT s3 Tb HN3 Hnv2) (nv_apT s3 (typ_Var (ea n2)) HN3 I))
    as (s4 & D4 & n4 & S4 & Stu4 & Sem4 & HN4 & Acc4 & QS4).
  destruct Acc4 as (Hsem4 & _).
  destruct Fbeta as (pB & aB & sB & eB & lB).
  pose proof (FrQ_ap _ _ Dd S3 n3 s4 D4 n4 S4 (apT s3 (typ_Var (ea n2))) Sem4
                (ftv_lnT s3 _ _ (apT s3 (typ_Var (ea n2)))) (frv_lnR s3 _ _ (apT s3 (typ_Var (ea n2)))) pB sB eB)
    as FR.
  refine (DoneQ_mk L LR Dd G (e_bin e1 o e2) D n Sg A (scomp s4 (scomp s3 (scomp s2 s1))) D4 n4 S4
            (apT s4 (apT s3 (typ_Var (ea n2)))) (e_bin e1' o e2')
            _ Hsem4 (NvS_scomp _ _ HN4 (NvS_scomp _ _ HN3 (NvS_scomp _ _ HN2 HN1)))
            (nv_apT s4 _ HN4 (nv_apT s3 (typ_Var (ea n2)) HN3 I)) FR _ _ _).
  - pose proof (Stable_below _ (Stable_and _ _ St1 (Stable_and _ _ St2 (Stable_and _ _ Stu3 Stu4)))) as HSt.
    stable_run HSt. destruct Hf as (E1 & E2 & E3 & E4). cbn [infer]. rewrite E1, E2.
    rewrite (is_cmp_op_false o Hk). cbv beta iota zeta.
    rewrite E3, E4. rewrite (bin_res_arith o _ Hk). reflexivity.
  - eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA _ _ Dd S3 n3 s4 D4 n4 S4 (apT s3 (typ_Var (ea n2))) Sem4
                          (ftv_lnT s3 _ _ (apT s3 (typ_Var (ea n2)))) (frv_lnR s3 _ _ (apT s3 (typ_Var (ea n2))))) | ].
    apply teq_sym. exact Fc.
  - cbn [is_gen_value]; try reflexivity; try assumption.
  - cbn [let_open]; reflexivity.
Qed.

Lemma Q_cmp : forall Dd Gd e1 o e2 A,
  kind o = k_cmp -> sat Dd k_Eq A -> PQ A -> QStmt Dd Gd e1 A -> QStmt Dd Gd e2 A ->
  QStmt Dd Gd (e_bin e1 o e2) typ_Bool.
Proof.
  intros Dd Gd e1 o e2 A Hk Hs HPQ IH1 IH2 L LR D n Sg G HQ.
  destruct (Q_run0 Dd Gd e1 A L LR D n Sg G IH1 HQ)
    as (s1 & D1 & n1 & Sa & Ta & e1' & St1 & Sem1 & Fa & Heq1 & Hg1 & Hl1 & HN1 & Hnv1 & Acc1 & QS1 & Hs1 & Hs1').
  destruct (Q_run Dd Gd e2 A L LR Sg n _ _ _ D1 n1 Sa _ IH2 QS1 Acc1)
    as (s2 & D2 & n2 & Sb & Tb & e2' & St2 & Sem2 & Fb & Heq2 & Hg2 & Hl2 & HN2 & Hnv2 & Acc2 & QS2 & Hs2 & Hs2').
  destruct Fa as (pTa & aTa & sTa & eTa & lTa).
  pose proof (FrQ_ap _ _ Dd Sa n1 s2 D2 n2 Sb Ta Sem2 Hs1 Hs1' pTa sTa eTa) as FX1.
  pose proof (ftv_apT_lnT s2 _ _ _ _ Ta Tb (fun y Hy => Hy) (fun y Hy => Hy) Hs1 Hs1') as (HX1 & HX1').
  assert (Heq : teq (apT Sb (apT s2 Ta)) (apT Sb Tb)).
  { eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA _ _ Dd Sa n1 s2 D2 n2 Sb Ta Sem2 Hs1 Hs1') | ].
    eapply teq_trans; [ exact Heq1 | apply teq_sym; exact Heq2 ]. }
  destruct (Q_unify_step Dd Gd L LR Sg n _ _ _ D2 n2 Sb _ (apT s2 Ta) Tb QS2 Acc2 (proj1 FX1) (proj1 Fb)
              HX1 HX1' Hs2 Hs2' (proj1 (proj2 (proj2 FX1))) (proj1 (proj2 (proj2 Fb))) Heq
              (nv_apT s2 Ta HN2 Hnv1) Hnv2)
    as (s3 & D3 & n3 & S3 & Stu3 & Sem3 & HN3 & Acc3 & QS3).
  pose proof QS3 as (Hd3 & Hrow3 & Hlo3 & _).
  destruct Fb as (pTb & aTb & sTb & eTb & lTb).
  pose proof (FrQ_ap _ _ Dd Sb n2 s3 D3 n3 S3 Tb Sem3 Hs2 Hs2' pTb sTb eTb) as FX2.
  pose proof (ftv_apT_lnT s3 _ _ _ _ Tb typ_Unit (fun y Hy => Hy) (fun y Hy => Hy) Hs2 Hs2') as (HX2 & HX2').
  assert (Heq' : teq (apT S3 (apT s3 Tb)) (apT (supd S3 (ea n3) A) (typ_Var (ea n3)))).
  { rewrite apT_Var, supd_same.
    eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA _ _ Dd Sb n2 s3 D3 n3 S3 Tb Sem3 Hs2 Hs2') | ].
    exact Heq2. }
  destruct (Q_unify_fresh_step Dd Gd L LR Sg n _ _ _ D3 (upd D3 (ea n3) k_Eq) n3 S3 _ k_Eq A
              (apT s3 Tb) (typ_Var (ea n3)) QS3 Acc3
              (DOk_upd D3 n3 _ Hd3) (DrowW_upd _ _ _ Hrow3) (upd_same _ _ _)
              (fun a Ha => upd_other D3 (ea n3) k_Eq a (fun E => Hlo3 a Ha n3 (le_n n3) E))
              (fun _ => eq_refl) Hs HPQ (proj1 FX2) I HX2 HX2'
              (ftv_var_fresh n3 _) (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) Hy))
              (proj1 (proj2 (proj2 FX2))) I Heq' (nv_apT s3 Tb HN3 Hnv2) I)
    as (s4 & D4 & n4 & S4 & Stu4 & Sem4 & _ & _ & HN4 & Acc4 & _).
  destruct Acc4 as (Hsem4 & _).
  refine (DoneQ_mk L LR Dd G (e_bin e1 o e2) D n Sg typ_Bool (scomp s4 (scomp s3 (scomp s2 s1))) D4 n4 S4
            typ_Bool (e_bin e1' o e2')
            _ Hsem4 (NvS_scomp _ _ HN4 (NvS_scomp _ _ HN3 (NvS_scomp _ _ HN2 HN1))) I
            (FrQ_empty _ _ _ _ typ_Bool I I
               (proj1 (sub_empty_ftv typ_Bool {} (or_intror (or_intror (or_introl eq_refl)))))
               (proj2 (sub_empty_ftv typ_Bool {} (or_intror (or_intror (or_introl eq_refl))))))
            (teq_refl _) _ _).
  - pose proof (Stable_below _ (Stable_and _ _ St1 (Stable_and _ _ St2 (Stable_and _ _ Stu3 Stu4)))) as HSt.
    stable_run HSt. destruct Hf as (E1 & E2 & E3 & E4). cbn [infer]. rewrite E1, E2.
    rewrite (is_cmp_op_true o Hk). cbv beta iota zeta. rewrite E3, E4. reflexivity.
  - cbn [is_gen_value]; try reflexivity; try assumption.
  - cbn [let_open]; reflexivity.
Qed.
