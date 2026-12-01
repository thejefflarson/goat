(* Completeness of algorithm W, stage 7.9d: conditional, [float(e)] and [let]
   of a non-value, on the machinery of GoatCompleteQCases3.v.
   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferW.
Require Import Goat.GoatHeld.
Require Import Goat.GoatHeldSound.
Require Import Goat.GoatInferSound.
Require Import Goat.GoatHeldInst.
Require Import Goat.GoatElab.
Require Import Goat.GoatClose.
Require Import Goat.GoatMu.
Require Import Goat.GoatMeta.
Require Import Goat.GoatCoerce.
Require Import Goat.GoatCompleteHeld.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteCore.
Require Import Goat.GoatCompleteLive.
Require Import Goat.GoatCompleteLiveRf.
Require Import Goat.GoatCompleteBound.
Require Import Goat.GoatCompleteCtxW.
Require Import Goat.GoatCompleteSchQ.
Require Import Goat.GoatCompleteCtxP.
Require Import Goat.GoatCompleteDoneQ.
Require Import Goat.GoatCompleteRecs.
Require Import Goat.GoatCompleteQKit.
Require Import Goat.GoatCompleteQCases.
Require Import Goat.GoatCompleteQCases2.
Require Import Goat.GoatCompleteQCases3.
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
    as (s1 & D1 & n1 & Sa & Tc & c' & H1 & St1 & Sem1 & Fc & Heq1 & Hg1 & Hl1 & Acc1 & QS1 & Hs1 & Hs1').
  destruct (Q_unify_step Dd Gd L LR Sg n s1 _ _ D1 n1 Sa H1 _ Tc typ_Bool QS1 Acc1 (proj1 Fc) I Hs1 Hs1'
              (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) Hy))
              (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) Hy))
              (proj1 (proj2 (proj2 Fc))) I Heq1)
    as (s2 & D1' & n2 & Sb & Stu1 & Sem2 & Acc2 & QS2).
  destruct (Q_run Dd Gd e2 T L LR Sg n _ _ _ D1' n2 Sb _ _ IH2 QS2 Acc2)
    as (s3 & D3 & n3 & Sc & Ta & a' & Ha & St3 & Sem3 & Fa & Heqa & Hga & Hla & Acc3 & QS3 & Hsa & Hsa').
  destruct (Q_run Dd Gd e3 T L LR Sg n _ _ _ D3 n3 Sc _ _ IH3 QS3 Acc3)
    as (s4 & D4 & n4 & Sd & Tb & b' & Hb & St4 & Sem4 & Fb & Heqb & Hgb & Hlb & Acc4 & QS4 & Hsb & Hsb').
  destruct Fa as (pTa & aTa & sTa & eTa & lTa).
  pose proof (FrQ_ap _ _ Dd Sc n3 s4 D4 n4 Sd Ta Sem4 Hsa Hsa' pTa sTa eTa) as FX1.
  pose proof (ftv_apT_limg s4 _ _ Ta Hsa Hsa') as (HX1 & HX1').
  assert (Heq : teq (apT Sd (apT s4 Ta)) (apT Sd Tb)).
  { eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA _ _ Dd Sc n3 s4 D4 n4 Sd Ta Sem4 Hsa Hsa') | ].
    eapply teq_trans; [ exact Heqa | apply teq_sym; exact Heqb ]. }
  destruct (Q_unify_step Dd Gd L LR Sg n _ _ _ D4 n4 Sd _ _ (apT s4 Ta) Tb QS4 Acc4 (proj1 FX1) (proj1 Fb)
              (fun y Hy => limgT_lnT s4 _ _ (pack Tb Hb) y (HX1 y Hy))
              (fun y Hy => limgR_lnR s4 _ _ (pack Tb Hb) y (HX1' y Hy)) Hsb Hsb'
              (proj1 (proj2 (proj2 FX1))) (proj1 (proj2 (proj2 Fb))) Heq)
    as (s5 & D5 & n5 & Se & Stu2 & Sem5 & Acc5 & QS5).
  destruct Acc5 as (Hsem5 & _ & _ & Hok5 & _ & Fr5).
  assert (HH : apH s5 (apH s4 (apH s3 (apH s2 H1 ++ nil) ++ Ha) ++ Hb) ++ nil =
               apH s5 (apH s4 (apH s3 (apH s2 H1))) ++ apH s5 (apH s4 Ha) ++ apH s5 Hb)
    by (repeat (rewrite apH_app || rewrite app_nil_r || rewrite <- app_assoc); reflexivity).
  rewrite HH in Hok5, Fr5.
  pose proof (FrQ_ap _ _ Dd Sd n4 s5 D5 n5 Se Tb Sem5 Hsb Hsb' (proj1 Fb) (proj1 (proj2 (proj2 Fb)))
                (proj1 (proj2 (proj2 (proj2 Fb))))) as FR.
  refine (DoneQ_mk L LR Dd G (e_ite e1 e2 e3) D n Sg T (scomp s5 (scomp s4 (scomp s3 (scomp s2 s1)))) D5 n5 Se
            (apT s5 Tb) (e_ite c' a' b') _ _ Hsem5 (FrQ_pack _ _ _ _ _ _ FR Fr5) Hok5 _ eq_refl eq_refl).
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
    as (s1 & D1 & n1 & Sa & Ta & e' & H1 & St1 & Sem1 & Fa & Heq1 & Hg1 & Hl1 & Acc1 & QS1 & Hs1 & Hs1').
  pose proof QS1 as (Hd1 & Hrow1 & Hlo1 & _).
  assert (Hq : teq (apT Sa Ta) (apT (supd Sa (ea n1) A) (typ_Var (ea n1)))).
  { rewrite apT_Var, supd_same. exact Heq1. }
  destruct (Q_unify_fresh_step Dd Gd L LR Sg n s1 _ _ D1 (upd D1 (ea n1) k_Literal) n1 Sa H1 _ k_Literal A
              Ta (typ_Var (ea n1)) QS1 Acc1 (DOk_upd D1 n1 k_Literal Hd1) (Drow_upd _ _ _ Hrow1) (upd_same _ _ _)
              (fun a Ha => upd_other D1 (ea n1) k_Literal a (fun E => Hlo1 a Ha n1 (le_n n1) E))
              (fun _ => eq_refl) Hs HPQ (ltac:(intros [H|H]; discriminate H))
              (proj1 Fa) I Hs1 Hs1' (ftv_var_fresh n1 _)
              (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) Hy))
              (proj1 (proj2 (proj2 Fa))) I Hq)
    as (s2 & D2 & n2 & S2 & Stu & Sem2 & _ & _ & Acc2 & _).
  destruct Acc2 as (Hsem2 & _ & _ & Hok2 & _ & Fr2).
  rewrite app_nil_r in Hok2, Fr2.
  refine (DoneQ_mk L LR Dd G (e_tofloat e) D n Sg typ_Float (scomp s2 s1) D2 n2 S2 typ_Float (e_tofloat e')
            (apH s2 H1) _ Hsem2
            (FrQ_pack _ _ _ _ _ _ (FrQ_empty _ _ _ _ typ_Float I I (proj1 (sub_empty_ftv typ_Float {} (or_intror (or_introl eq_refl))))
                (proj2 (sub_empty_ftv typ_Float {} (or_intror (or_introl eq_refl))))) Fr2)
            Hok2 (teq_refl _) _ _).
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
    as (s1 & D1 & n1 & Sa & Ta & e1' & H1 & St1 & Sem1 & Fa & Heq1 & Hg1 & Hl1 & Acc1 & QS1 & Hs1 & Hs1').
  pose proof QS1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HC1 & _).
  set (x := fresh_var (apC s1 G) e2).
  assert (Hx : x `notin` dom Gd `union` fv_exp e2).
  { rewrite (CIP_dom _ _ _ _ _ HC1). pose proof (dom_apC s1 G).
    pose proof (fresh_var_notin_dom (apC s1 G) e2). pose proof (fresh_var_notin_fv (apC s1 G) e2). fsetdec. }
  destruct Fa as (pTa & aTa & sTa & eTa & lTa).
  pose proof (QS_bind Dd Gd _ _ D1 n1 Sa (apC s1 G) x Ta T1 QS1 pTa aTa eTa Hs1 Hs1' sTa Heq1) as QS2.
  destruct (Q_run Dd ((x ~ sch_mono T1) ++ Gd) (open_exp_wrt_exp e2 (e_fvar_f x)) T2 L LR Sg n _ _ _ D1 n1 Sa _ _
              (IH2 x Hx) QS2 Acc1)
    as (s2 & D2 & n2 & Sb & T & e2' & H2 & St2 & Sem2 & Fb & Heq2 & Hg2 & Hl2 & Acc2 & _).
  destruct Acc2 as (Hsem2 & _ & _ & Hok2 & _ & Fr2).
  refine (DoneQ_mk L LR Dd G (e_let e1 e2) D n Sg T2 (scomp s2 s1) D2 n2 Sb T (e_let e1' (cl 0 x e2'))
            (apH s2 H1 ++ H2) _ Hsem2 (FrQ_pack _ _ _ _ _ _ Fb Fr2) Hok2 Heq2 _ _).
  - pose proof (Stable_below _ (Stable_and _ _ St1 St2)) as HSt. stable_run HSt.
    destruct Hf as (E1 & E2). cbn [infer]. rewrite E1, Hg1, Hv. cbn [andb]. cbv beta iota zeta. change (fresh_var (apC s1 G) e2) with x. rewrite E2.
    reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
