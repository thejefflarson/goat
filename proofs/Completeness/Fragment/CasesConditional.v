(* Completeness of algorithm W, stage 7.9d: conditional, [float(e)] and [let]
   of a non-value, on the machinery of Completeness/Fragment/CasesSequence.v.
   Axiom- and admit-free. *)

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
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma sub_empty_ftv : forall (c : typ) L, (c = typ_Int \/ c = typ_Float \/ c = typ_Bool \/ c = typ_Unit \/ c = typ_String) ->
  ftv_typ c [<=] L /\ frv_typ c [<=] L.
Proof.
  intros c L Hc. destruct Hc as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ]; simpl; split; intros y Hy; exfalso; revert Hy; fsetdec.
Qed.

Lemma Q_if : forall Dd Gd e1 e2 e3 T,
  QStmt Dd Gd e1 typ_Bool -> QStmt Dd Gd e2 T -> QStmt Dd Gd e3 T -> QStmt Dd Gd (e_ite e1 e2 e3) T.
Proof.
  intros Dd Gd e1 e2 e3 T IH1 IH2 IH3 L LR D n Sg G HQ.
  destruct (Q_run0 Dd Gd e1 typ_Bool L LR D n Sg G IH1 HQ)
    as (s1 & D1 & n1 & Sa & Tc & c' & St1 & Sem1 & Fc & Heq1 & Hg1 & Hl1 & HN1 & Hnv1 & Acc1 & QS1 & Hs1 & Hs1').
  destruct (Q_unify_step Dd Gd L LR Sg n s1 _ _ D1 n1 Sa _ Tc typ_Bool QS1 Acc1 (proj1 Fc) I Hs1 Hs1'
              (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) Hy))
              (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) Hy))
              (proj1 (proj2 (proj2 Fc))) I Heq1 Hnv1 I)
    as (s2 & D1' & n2 & Sb & Stu1 & Sem2 & HN2 & Acc2 & QS2).
  destruct (Q_run Dd Gd e2 T L LR Sg n _ _ _ D1' n2 Sb _ IH2 QS2 Acc2)
    as (s3 & D3 & n3 & Sc & Ta & a' & St3 & Sem3 & Fa & Heqa & Hga & Hla & HN3 & Hnva & Acc3 & QS3 & Hsa & Hsa').
  destruct (Q_run Dd Gd e3 T L LR Sg n _ _ _ D3 n3 Sc _ IH3 QS3 Acc3)
    as (s4 & D4 & n4 & Sd & Tb & b' & St4 & Sem4 & Fb & Heqb & Hgb & Hlb & HN4 & Hnvb & Acc4 & QS4 & Hsb & Hsb').
  destruct Fa as (pTa & aTa & sTa & eTa & lTa).
  pose proof (FrQ_ap _ _ Dd Sc n3 s4 D4 n4 Sd Ta Sem4 Hsa Hsa' pTa sTa eTa) as FX1.
  pose proof (ftv_apT_limg s4 _ _ Ta Hsa Hsa') as (HX1 & HX1').
  assert (Heq : teq (apT Sd (apT s4 Ta)) (apT Sd Tb)).
  { eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA _ _ Dd Sc n3 s4 D4 n4 Sd Ta Sem4 Hsa Hsa') | ].
    eapply teq_trans; [ exact Heqa | apply teq_sym; exact Heqb ]. }
  destruct (Q_unify_step Dd Gd L LR Sg n _ _ _ D4 n4 Sd _ (apT s4 Ta) Tb QS4 Acc4 (proj1 FX1) (proj1 Fb)
              (fun y Hy => limgT_lnT s4 _ _ Tb y (HX1 y Hy))
              (fun y Hy => limgR_lnR s4 _ _ Tb y (HX1' y Hy)) Hsb Hsb'
              (proj1 (proj2 (proj2 FX1))) (proj1 (proj2 (proj2 Fb))) Heq (nv_apT s4 Ta HN4 Hnva) Hnvb)
    as (s5 & D5 & n5 & Se & Stu2 & Sem5 & HN5 & Acc5 & QS5).
  destruct Acc5 as (Hsem5 & _).
  pose proof (FrQ_ap _ _ Dd Sd n4 s5 D5 n5 Se Tb Sem5 Hsb Hsb' (proj1 Fb) (proj1 (proj2 (proj2 Fb)))
                (proj1 (proj2 (proj2 (proj2 Fb))))) as FR.
  refine (DoneQ_mk L LR Dd G (e_ite e1 e2 e3) D n Sg T (scomp s5 (scomp s4 (scomp s3 (scomp s2 s1)))) D5 n5 Se
            (apT s5 Tb) (e_ite c' a' b') _ Hsem5
            (NvS_scomp _ _ HN5 (NvS_scomp _ _ HN4 (NvS_scomp _ _ HN3 (NvS_scomp _ _ HN2 HN1))))
            (nv_apT s5 Tb HN5 Hnvb) FR _ eq_refl eq_refl).
  - pose proof (Stable_below _ (Stable_and _ _ St1 (Stable_and _ _ Stu1 (Stable_and _ _ St3
      (Stable_and _ _ St4 Stu2))))) as HSt. stable_run HSt.
    destruct Hf as (E1 & E2 & E3 & E4 & E5). cbn [infer]. rewrite E1, E2, E3, E4, E5. reflexivity.
  - eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA _ _ Dd Sd n4 s5 D5 n5 Se Tb Sem5 Hsb Hsb') | ].
    exact Heqb.
Qed.

Lemma Q_tofloat : forall Dd Gd e A, sat Dd k_Literal A -> PQ A -> QStmt Dd Gd e A ->
  QStmt Dd Gd (e_tofloat e) typ_Float.
Proof.
  intros Dd Gd e A Hs HPQ IH L LR D n Sg G HQ.
  destruct (Q_run0 Dd Gd e A L LR D n Sg G IH HQ)
    as (s1 & D1 & n1 & Sa & Ta & e' & St1 & Sem1 & Fa & Heq1 & Hg1 & Hl1 & HN1 & Hnv1 & Acc1 & QS1 & Hs1 & Hs1').
  pose proof QS1 as (Hd1 & Hrow1 & Hlo1 & _).
  assert (Hq : teq (apT Sa Ta) (apT (supd Sa (ea n1) A) (typ_Var (ea n1)))).
  { rewrite apT_Var, supd_same. exact Heq1. }
  destruct (Q_unify_fresh_step Dd Gd L LR Sg n s1 _ _ D1 (upd D1 (ea n1) k_Literal) n1 Sa _
              k_Literal A
              Ta (typ_Var (ea n1)) QS1 Acc1 (DOk_upd D1 n1 k_Literal Hd1) (DrowW_upd _ _ _ Hrow1) (upd_same _ _ _)
              (fun a Ha => upd_other D1 (ea n1) k_Literal a (fun E => Hlo1 a Ha n1 (le_n n1) E))
              (fun _ => eq_refl) Hs HPQ
              (proj1 Fa) I Hs1 Hs1' (ftv_var_fresh n1 _)
              (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) Hy))
              (proj1 (proj2 (proj2 Fa))) I Hq Hnv1 I)
    as (s2 & D2 & n2 & S2 & Stu & Sem2 & _ & _ & HN2 & Acc2 & _).
  destruct Acc2 as (Hsem2 & _).
  refine (DoneQ_mk L LR Dd G (e_tofloat e) D n Sg typ_Float (scomp s2 s1) D2 n2 S2 typ_Float (e_tofloat e')
            _ Hsem2 (NvS_scomp _ _ HN2 HN1) I
            (FrQ_empty _ _ _ _ typ_Float I I (proj1 (sub_empty_ftv typ_Float {} (or_intror (or_introl eq_refl))))
                (proj2 (sub_empty_ftv typ_Float {} (or_intror (or_introl eq_refl)))))
            (teq_refl _) _ _).
  - pose proof (Stable_below _ (Stable_and _ _ St1 Stu)) as HSt. stable_run HSt.
    destruct Hf as (E1 & E2). cbn [infer]. rewrite E1, E2. reflexivity.
  - cbn [is_gen_value]; try reflexivity; try assumption.
  - cbn [let_open]; reflexivity.
Qed.

Lemma Q_letmono : forall Dd Gd e1 e2 T1 T2,
  is_gen_value e1 = false -> QStmt Dd Gd e1 T1 ->
  (forall x, x `notin` dom Gd `union` fv_exp e2 ->
     QStmt Dd ((x ~ sch_mono T1) ++ Gd) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  QStmt Dd Gd (e_let e1 e2) T2.
Proof.
  intros Dd Gd e1 e2 T1 T2 Hv IH1 IH2 L LR D n Sg G HQ.
  destruct (Q_run0 Dd Gd e1 T1 L LR D n Sg G IH1 HQ)
    as (s1 & D1 & n1 & Sa & Ta & e1' & St1 & Sem1 & Fa & Heq1 & Hg1 & Hl1 & HN1 & Hnv1 & Acc1 & QS1 & Hs1 & Hs1').
  pose proof QS1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HC1 & _).
  set (x := fresh_var (apC s1 G) e2).
  assert (Hx : x `notin` dom Gd `union` fv_exp e2).
  { rewrite (CIP_dom _ _ _ _ _ HC1). pose proof (dom_apC s1 G).
    pose proof (fresh_var_notin_dom (apC s1 G) e2). pose proof (fresh_var_notin_fv (apC s1 G) e2). fsetdec. }
  destruct Fa as (pTa & aTa & sTa & eTa & lTa).
  pose proof (QS_bind Dd Gd _ _ D1 n1 Sa (apC s1 G) x Ta T1 QS1 pTa aTa eTa Hs1 Hs1' sTa Hnv1 Heq1) as QS2.
  destruct (Q_run Dd ((x ~ sch_mono T1) ++ Gd) (open_exp_wrt_exp e2 (e_fvar_f x)) T2 L LR Sg n _ _ _ D1 n1 Sa _
              (IH2 x Hx) QS2 Acc1)
    as (s2 & D2 & n2 & Sb & T & e2' & St2 & Sem2 & Fb & Heq2 & Hg2 & Hl2 & HN2 & Hnv2 & Acc2 & _).
  destruct Acc2 as (Hsem2 & _).
  refine (DoneQ_mk L LR Dd G (e_let e1 e2) D n Sg T2 (scomp s2 s1) D2 n2 Sb T (e_let e1' (cl 0 x e2'))
            _ Hsem2 (NvS_scomp _ _ HN2 HN1) Hnv2 Fb Heq2 _ _).
  - pose proof (Stable_below _ (Stable_and _ _ St1 St2)) as HSt. stable_run HSt.
    destruct Hf as (E1 & E2). cbn [infer]. rewrite E1, Hg1, Hv. cbn [andb]. cbv beta iota zeta. change (fresh_var (apC s1 G) e2) with x. rewrite E2.
    reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
