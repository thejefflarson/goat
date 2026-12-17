(* Completeness of algorithm W, stage 7.9d: the function and call cases
   (Completeness/Fragment/Cases.v has the machinery).  Axiom- and admit-free. *)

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
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.Cases.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma Q_abs : forall Dd Gd e T1 T2, PQ T1 ->
  (forall x, x `notin` dom Gd `union` fv_exp e ->
     QStmt Dd ((x ~ sch_mono T1) ++ Gd) (open_exp_wrt_exp e (e_fvar_f x)) T2) ->
  QStmt Dd Gd (e_abs e) (typ_Arrow T1 T2).
Proof.
  intros Dd Gd e T1 T2 HPQ IH L LR D n Sg G HQ.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & HG & HGL & HPS & HC & HNG).
  set (x := fresh_var G e).
  assert (Hx : x `notin` dom Gd `union` fv_exp e).
  { rewrite (CIP_dom _ _ _ _ _ HC). pose proof (fresh_var_notin_dom G e). pose proof (fresh_var_notin_fv G e). fsetdec. }
  set (Sg' := supd Sg (ea n) T1). set (L' := L `union` {{ ea n }}).
  pose proof (QS_fresh Dd Gd L LR D D n Sg G k_Any T1 HQ (DOk_mono D n (S n) Hd (Nat.le_succ_diag_r n)) Hrow
                (DOk_ea D n n Hd (le_n n)) (fun _ _ => eq_refl) (fun _ => eq_refl) (sat_any _ _) HPQ) as HQ1.
  assert (HQ2 : QS Dd ((x ~ sch_mono T1) ++ Gd) L' LR D (S n) Sg' ((x ~ sch_mono (typ_Var (ea n))) ++ G)).
  { refine (QS_bind Dd Gd L' LR D (S n) Sg' G x (typ_Var (ea n)) T1 HQ1 I _ (EvT_var_ea n) (ftv_var_fresh n L) _ I I _).
    - split; intros y Hy; simpl in Hy.
      + apply AtomSetFacts.singleton_iff in Hy. subst y. apply old_ea. lia.
      + exfalso. revert Hy. fsetdec.
    - intros y Hy. simpl in Hy. exfalso. revert Hy. fsetdec.
    - unfold Sg'. rewrite apT_Var, supd_same. apply teq_refl. }
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH x Hx L' LR D (S n) Sg' _ HQ2))
    as (s & D' & n' & S2 & T & e' & Hst & Hsem & HNs & Hnv & FT & Ht & Hg & Hl).
  assert (Hag : forall a, a `in` L -> sT Sg' a = sT Sg a).
  { intros a Ha. apply supd_other. intro E0. exact (Hlo a Ha n (le_n n) E0). }
  pose proof (SemW_weaken evA evA L LR Dd Sg Sg' n (S n) s D' n' S2 (Nat.le_succ_diag_r n)
                (SemW_mono evA evA L L' LR LR Dd Sg' (S n) s D' n' S2
                   (fun y Hy => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hy)) (fun y Hy => Hy) Hsem)
                Hag (fun q _ => eq_refl)) as Hsem0.
  pose proof (FrQ_ap L' LR Dd Sg' (S n) s D' n' S2 (typ_Var (ea n)) Hsem (ftv_var_fresh n L)
                (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) Hy)) I I (EvT_var_ea n)) as Fa.
  refine (DoneQ_mk L LR Dd G (e_abs e) D n Sg (typ_Arrow T1 T2) s D' n' S2
            (typ_Arrow (apT s (typ_Var (ea n))) T) (e_abs (cl 0 x e')) _ Hsem0 HNs
            (conj (nv_apT s (typ_Var (ea n)) HNs I) Hnv) (FrQ_arrow _ _ _ _ _ _ Fa FT) _ eq_refl eq_refl).
  - pose proof (Stable_below _ Hst) as HSt. stable_run HSt.
    cbn [infer]. change (fresh_var G e) with x. rewrite Hf. reflexivity.
  - rewrite apT_Arrow. apply teq_arrow; [ | exact Ht ].
    pose proof (SemW_F _ _ _ _ _ _ _ _ _ _ _ Hsem (ea n) (in_fresh n L)) as F.
    unfold Sg' in F. rewrite supd_same in F. apply teq_sym. exact F.
Qed.

Lemma Q_app : forall Dd Gd e1 e2 T1 T2, PQ T2 ->
  QStmt Dd Gd e1 (typ_Arrow T1 T2) -> QStmt Dd Gd e2 T1 -> QStmt Dd Gd (e_app e1 e2) T2.
Proof.
  intros Dd Gd e1 e2 T1 T2 HPQ IH1 IH2 L LR D n Sg G HQ.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH1 L LR D n Sg G HQ))
    as (s1 & D1a & n1 & Sa & Ta & e1' & St1 & Sem1 & HN1 & Hnv1 & FTa & Heq1 & Hg1 & Hl1).
  pose proof (Acc_run Dd L LR Sg n s1 D1a n1 Sa Ta Sem1 HN1) as Acc1.
  pose proof (QS_next Dd Gd L LR D n Sg G s1 D1a n1 Sa Ta HQ Sem1 HN1 FTa) as HQ1.
  pose proof (lnT_self s1 L LR Ta) as (HsTa & HsTa').
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH2 _ _ D1a n1 Sa (apC s1 G) HQ1))
    as (s2 & D2 & n2 & Sb & Tb & e2' & St2 & Sem2 & HN2 & Hnv2 & FTb & Heq2 & Hg2 & Hl2).
  pose proof (Acc_step Dd L LR Sg n s1 D1a n1 Sa _ _ s2 D2 n2 Sb Tb Acc1 Sem2 HN2) as Acc2.
  pose proof (QS_next Dd Gd _ _ D1a n1 Sa (apC s1 G) s2 D2 n2 Sb Tb HQ1 Sem2 HN2 FTb) as HQ2.
  pose proof (lnT_self s2 (lnT s1 L LR Ta) (lnR s1 L LR Ta) Tb) as (HsTb & HsTb').
  destruct FTa as (pTa & aTa & sTa & eTa & lTa).
  pose proof (FrQ_ap _ _ Dd Sa n1 s2 D2 n2 Sb Ta Sem2 HsTa HsTa' pTa sTa eTa) as FX1.
  pose proof (ftv_apT_limg s2 _ _ Ta HsTa HsTa') as (HX1 & HX1').
  destruct FTb as (pTb & aTb & sTb & eTb & lTb).
  pose proof HQ2 as (Hd2 & Hrow2 & Hlo2 & _).
  set (Lm := lnT s1 L LR Ta) in *. set (LRm := lnR s1 L LR Ta) in *.
  set (Ln := lnT s2 Lm LRm Tb) in *. set (LRn := lnR s2 Lm LRm Tb) in *.
  assert (Hx2 : ftv_typ (typ_Arrow Tb (typ_Var (ea n2))) [<=] Ln `union` {{ ea n2 }}).
  { intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy];
      apply AtomSetFacts.union_iff; [ left; exact (HsTb y Hy) | right; exact Hy ]. }
  assert (Hr2 : frv_typ (typ_Arrow Tb (typ_Var (ea n2))) [<=] LRn).
  { intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy];
      [ exact (HsTb' y Hy) | exfalso; revert Hy; fsetdec ]. }
  assert (Heq : teq (apT Sb (apT s2 Ta)) (apT (supd Sb (ea n2) T2) (typ_Arrow Tb (typ_Var (ea n2))))).
  { rewrite apT_Arrow, (apT_fresh Sb n2 T2 Ln Tb Hlo2 HsTb), apT_Var, supd_same.
    eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA Lm LRm Dd Sa n1 s2 D2 n2 Sb Ta Sem2 HsTa HsTa') | ].
    eapply teq_trans; [ exact Heq1 | ]. apply teq_arrow; [ apply teq_sym; exact Heq2 | apply teq_refl ]. }
  destruct (QS_unify_fresh Dd Gd Ln LRn D2 D2 n2 Sb _ k_Any T2 (apT s2 Ta) (typ_Arrow Tb (typ_Var (ea n2)))
              HQ2 (DOk_mono D2 n2 (S n2) Hd2 (Nat.le_succ_diag_r n2)) Hrow2 (DOk_ea D2 n2 n2 Hd2 (le_n n2))
              (fun _ _ => eq_refl) (fun _ => eq_refl) (sat_any _ _) HPQ
              (proj1 FX1) (conj pTb I)
              (fun y Hy => limgT_lnT s2 _ _ Tb y (HX1 y Hy))
              (fun y Hy => limgR_lnR s2 _ _ Tb y (HX1' y Hy))
              Hx2 Hr2 (proj1 (proj2 (proj2 FX1)))
              (conj (ps_fresh Sb n2 T2 Ln Tb Hlo2 pTb HsTb sTb) I) Heq
              (nv_apT s2 Ta HN2 Hnv1) (conj Hnv2 I))
    as (s3 & D3 & n3 & S3 & Stu & Sem3 & Fbeta & Hbeta & _ & HN3).
  pose proof (Acc_step Dd L LR Sg n (scomp s2 s1) D2 n2 Sb Ln LRn s3 D3 n3 S3 (typ_Var (ea n2))
                Acc2 Sem3 HN3) as (Hsem3 & _).
  refine (DoneQ_mk L LR Dd G (e_app e1 e2) D n Sg T2 (scomp s3 (scomp s2 s1)) D3 n3 S3
            (apT s3 (typ_Var (ea n2))) (e_app e1' e2') _ Hsem3
            (NvS_scomp _ _ HN3 (NvS_scomp _ _ HN2 HN1)) (nv_apT s3 (typ_Var (ea n2)) HN3 I) Fbeta _ eq_refl eq_refl).
  - pose proof (Stable_below _ (Stable_and _ _ St1 (Stable_and _ _ St2 Stu))) as HSt. stable_run HSt.
    destruct Hf as (E1 & E2 & E3). cbn [infer]. rewrite E1, E2, E3. reflexivity.
  - apply teq_sym. exact Hbeta.
Qed.
