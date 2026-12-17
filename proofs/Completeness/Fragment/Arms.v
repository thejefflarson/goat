(* Completeness of algorithm W, stage 7.9e: the arms of a match over the
   fragment (docs/archive/phase7-proof-plan.md).

   [infer_arms] runs each arm against a result type [res], bringing the arm's
   type to it by a unifier call; each step's substitution applies to the
   parameters the group is read at ([Tsr]) and to [res].  [ArmsCtx] is what
   the induction over the arms carries about those two: in the fragment,
   live, and convertible to the derivation's parameters [Ts0] and result type
   [T].  [ArmsStmt] is the statement of an arm list: from a state [QS] and an
   [ArmsCtx], the run is a [DoneA].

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
Import ListNotations.

Definition DoneA (L LR : atoms) (D1 : denv) (G : ctx) (w : gdecl) (Tsr : list typ) (x : var) (res : typ)
  (ars : arms) (D : denv) (n : nat) (Sg : sub) (T : typ) : Prop :=
  exists s D' n' S2 T3 ars',
    Stable (fun f => infer_arms f D G w Tsr x res ars n = Some (s, D', T3, n', ars', nil)) /\
    SemW evA evA L LR D1 Sg n s D' n' S2 /\ NvS s /\ nv_no_presence_unifier T3 /\ FrQ D' D1 S2 n' T3 /\
    teq (apT S2 T3) T.

Definition ArmsCtx (Dd : denv) (w : gdecl) (Ts0 : list typ) (T : typ) (Dc : denv) (n : nat) (Sg : sub)
  (Tsr : list typ) (res : typ) (L LR : atoms) : Prop :=
  FrQ Dc Dd Sg n (spine Tsr) /\ FrQ Dc Dd Sg n res /\ spn w 0 (spine Tsr) /\
  ftv_typ (spine Tsr) [<=] L /\ frv_typ (spine Tsr) [<=] LR /\ ftv_typ res [<=] L /\ frv_typ res [<=] LR /\
  Forall2 (fun Tr T0 => teq (apT Sg Tr) T0) Tsr Ts0 /\ teq (apT Sg res) T /\ nv_no_presence_unifier (spine Tsr) /\ nv_no_presence_unifier res.

Definition ArmsStmt (Dd : denv) (Gd : ctx) (w : gdecl) (Ts0 : list typ) (T : typ) (ars : arms) : Prop :=
  forall L LR D n Sg G Tsr x res,
    QS Dd Gd L LR D n Sg G -> ArmsCtx Dd w Ts0 T D n Sg Tsr res L LR ->
    x `notin` dom G -> x `notin` fv_arms ars ->
    DoneA L LR Dd G w Tsr x res ars D n Sg T.

Lemma F2_step : forall Sg S2 s L LR Dd n D' n' Tsr Ts0,
  SemW evA evA L LR Dd Sg n s D' n' S2 ->
  Forall2 (fun Tr T0 => teq (apT Sg Tr) T0) Tsr Ts0 -> ftv_typ (spine Tsr) [<=] L -> frv_typ (spine Tsr) [<=] LR ->
  Forall2 (fun Tr T0 => teq (apT S2 Tr) T0) (map (apT s) Tsr) Ts0.
Proof.
  intros Sg S2 s L LR Dd n D' n' Tsr Ts0 Sem HF. induction HF as [|a b l l' Hab Hl IH]; intros Hf Hr; simpl; constructor.
  - eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA L LR Dd Sg n s D' n' S2 a Sem (fun y Hy => Hf y (proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hy))) (fun y Hy => Hr y (proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hy)))) | exact Hab ].
  - apply IH; [ intros y Hy; apply Hf; simpl; fsetdec | intros y Hy; apply Hr; simpl; fsetdec ].
Qed.

Lemma F2_map : forall Sg Tsr Ts0, Forall2 (fun Tr T0 => teq (apT Sg Tr) T0) Tsr Ts0 ->
  Forall2 teq (map (apT Sg) Tsr) Ts0.
Proof. intros Sg Tsr Ts0 H. induction H; simpl; constructor; assumption. Qed.

Lemma ps_spine_inv : forall Sg Ts, ps Sg (spine Ts) -> Forall (fun T => ps Sg T) Ts.
Proof.
  intros Sg. induction Ts as [|T Ts IH]; intros H; constructor; [ exact (proj1 H) | exact (IH (proj2 H)) ].
Qed.

Lemma pf_spine_inv : forall Ts, pf (spine Ts) -> Forall pf Ts.
Proof.
  induction Ts as [|T Ts IH]; intros H; constructor; [ exact (proj1 H) | exact (IH (proj2 H)) ].
Qed.

Lemma nv_spine_inv : forall Ts, nv_no_presence_unifier (spine Ts) -> Forall nv_no_presence_unifier Ts.
Proof.
  induction Ts as [|T Ts IH]; intros H; constructor; [ exact (proj1 H) | exact (IH (proj2 H)) ].
Qed.

Lemma ArmsCtx_step : forall Dd w Ts0 T D n Sg Tsr res L LR s D' n' S2 L1 LR1,
  ArmsCtx Dd w Ts0 T D n Sg Tsr res L LR -> SemW evA evA L LR Dd Sg n s D' n' S2 -> NvS s ->
  limgT s L LR [<=] L1 -> limgR s L LR [<=] LR1 ->
  ArmsCtx Dd w Ts0 T D' n' S2 (map (apT s) Tsr) (apT s res) L1 LR1.
Proof.
  intros Dd w Ts0 T D n Sg Tsr res L LR s D' n' S2 L1 LR1 (Fs & Fr & Hspn & Ls & Lrs & Lr & Lrr & HF2 & Ht & Hnt & Hnr)
    Sem HN H1 H2.
  destruct Fs as (p & a & q & v & l). destruct Fr as (p' & a' & q' & v' & l').
  unfold ArmsCtx. rewrite <- (apT_spine s Tsr).
  destruct (ftv_apT_limg s L LR (spine Tsr) Ls Lrs) as [X1 X2].
  destruct (ftv_apT_limg s L LR res Lr Lrr) as [Y1 Y2].
  refine (conj (FrQ_ap L LR Dd Sg n s D' n' S2 _ Sem Ls Lrs p q v)
           (conj (FrQ_ap L LR Dd Sg n s D' n' S2 res Sem Lr Lrr p' q' v')
           (conj _ (conj (fun y Hy => H1 y (X1 y Hy)) (conj (fun y Hy => H2 y (X2 y Hy))
           (conj (fun y Hy => H1 y (Y1 y Hy)) (conj (fun y Hy => H2 y (Y2 y Hy)) (conj _ (conj _ (conj _ _)))))))))).
  - exact (spn_ap (sT s) (sR s) _ w 0 Hspn).
  - exact (F2_step Sg S2 s L LR Dd n D' n' Tsr Ts0 Sem HF2 Ls Lrs).
  - eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA L LR Dd Sg n s D' n' S2 res Sem Lr Lrr) | exact Ht ].
  - exact (nv_apT s _ HN Hnt).
  - exact (nv_apT s _ HN Hnr).
Qed.

Lemma ArmsCtx_bind : forall Dd Gd w Ts0 T L LR D n Sg G Tsr res tg x,
  QS Dd Gd L LR D n Sg G -> ArmsCtx Dd w Ts0 T D n Sg Tsr res L LR ->
  QS Dd ((x ~ sch_mono (tag_payload w Ts0 tg)) ++ Gd) L LR D n Sg ((x ~ sch_mono (tag_payload w Tsr tg)) ++ G).
Proof.
  intros Dd Gd w Ts0 T L LR D n Sg G Tsr res tg x HQ (Fs & Fr & Hspn & Ls & Lrs & Lr & Lrr & HF2 & Ht & Hnt & Hnr).
  destruct Fs as (p & (a & b) & q & (e1 & e2) & l).
  pose proof (PQ_spine_ev Tsr (conj e1 e2) p) as HPQ.
  assert (HFp : Forall pf Tsr) by exact (pf_spine_inv Tsr p).
  assert (HFe : Forall EvT Tsr) by exact (Forall_impl _ (fun T0 H => proj1 H) HPQ).
  refine (QS_bind Dd Gd L LR D n Sg G x _ _ HQ (pf_tag_payload w Tsr tg HFp Hspn) _
            (EvT_tag_payload w Tsr tg HFe) _ _ (ps_tag_payload Sg w Tsr tg (ps_spine_inv Sg Tsr q))
            (nv_tag_payload w Tsr tg (nv_spine_inv Tsr Hnt)) _).
  - split; [ intros y Hy; exact (a y (ftv_tag_payload w Tsr tg y Hy)) | intros y Hy; exact (b y (frv_tag_payload w Tsr tg y Hy)) ].
  - intros y Hy. exact (Ls y (ftv_tag_payload w Tsr tg y Hy)).
  - intros y Hy. exact (Lrs y (frv_tag_payload w Tsr tg y Hy)).
  - rewrite apT_tag_payload. exact (teq_tag_payload w _ _ tg (F2_map Sg Tsr Ts0 HF2)).
Qed.

Lemma Q_arms_nil : forall Dd Gd w Ts0 T, ArmsStmt Dd Gd w Ts0 T arms_nil.
Proof.
  intros Dd Gd w Ts0 T L LR D n Sg G Tsr x res HQ HC _ _.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & _ & _ & HLv & _).
  destruct HC as (Fs & Fr & _ & _ & _ & _ & _ & _ & Ht & _ & Hnr).
  exists sid, D, n, Sg, res, arms_nil.
  refine (conj _ (conj _ (conj NvS_sid (conj Hnr (conj Fr Ht))))).
  - exists 1. intros f Hf. destruct f as [|f]; [ lia | reflexivity ].
  - exact (SemW_id evA evA L LR Dd Sg D n Hd Hrow Hlo Hlro HLv).
Qed.

(* The unifier call that brings an arm's type to the result type, and the
   facts the rest of the arms start from. *)
Lemma Q_arm_unify : forall Dd Gd w Ts0 T L LR Sg n s1 Lm LRm D1 n1 S1 G T1 Tsr res,
  QS Dd Gd Lm LRm D1 n1 S1 (apC s1 G) -> Acc Dd L LR Sg n s1 D1 n1 S1 Lm LRm ->
  FrQ D1 Dd S1 n1 T1 -> nv_no_presence_unifier T1 -> ftv_typ T1 [<=] Lm -> frv_typ T1 [<=] LRm -> teq (apT S1 T1) T ->
  ArmsCtx Dd w Ts0 T D1 n1 S1 (map (apT s1) Tsr) (apT s1 res) Lm LRm ->
  exists s2 D2 n2 S3,
    Stable (fun f => unify_coD f D1 T1 (apT s1 res) n1 = Some (s2, D2, nil, n2)) /\
    SemW evA evA Lm LRm Dd S1 n1 s2 D2 n2 S3 /\ NvS s2 /\
    Acc Dd L LR Sg n (scomp s2 s1) D2 n2 S3 (lnT s2 Lm LRm typ_Unit) (lnR s2 Lm LRm typ_Unit) /\
    QS Dd Gd (lnT s2 Lm LRm typ_Unit) (lnR s2 Lm LRm typ_Unit) D2 n2 S3 (apC s2 (apC s1 G)) /\
    ArmsCtx Dd w Ts0 T D2 n2 S3 (map (apT s2) (map (apT s1) Tsr)) (apT s2 (apT s1 res))
      (lnT s2 Lm LRm typ_Unit) (lnR s2 Lm LRm typ_Unit) /\
    FrQ D2 Dd S3 n2 (apT s2 (apT s1 res)) /\ nv_no_presence_unifier (apT s2 (apT s1 res)).
Proof.
  intros Dd Gd w Ts0 T L LR Sg n s1 Lm LRm D1 n1 S1 G T1 Tsr res HQ1 Acc1 FT1 Hnv1 HsT HsT' Heq1 HC1.
  destruct FT1 as (pT & aT & sT & eT & lT).
  pose proof HC1 as (Fs & Fr & Hspn & Ls & Lrs & Lr & Lrr & HF2 & Ht & Hnt & Hnr).
  destruct (Q_unify_step Dd Gd L LR Sg n s1 Lm LRm D1 n1 S1 (apC s1 G) T1 (apT s1 res) HQ1 Acc1 pT (proj1 Fr) HsT HsT'
              Lr Lrr sT (proj1 (proj2 (proj2 Fr)))
              (teq_trans _ _ _ Heq1 (teq_sym _ _ Ht)) Hnv1 Hnr)
    as (s2 & D2 & n2 & S3 & Stu & Sem2 & HN2 & Acc2 & QS2).
  exists s2, D2, n2, S3.
  refine (conj Stu (conj Sem2 (conj HN2 (conj Acc2 (conj QS2 (conj _ (conj _ _))))))).
  - exact (ArmsCtx_step Dd w Ts0 T D1 n1 S1 _ _ Lm LRm s2 D2 n2 S3 (lnT s2 Lm LRm typ_Unit) (lnR s2 Lm LRm typ_Unit)
             HC1 Sem2 HN2 (limgT_lnT s2 Lm LRm typ_Unit) (limgR_lnR s2 Lm LRm typ_Unit)).
  - destruct Fr as (p' & a' & q' & v' & l').
    exact (FrQ_ap Lm LRm Dd S1 n1 s2 D2 n2 S3 (apT s1 res) Sem2 Lr Lrr p' q' v').
  - exact (nv_apT s2 _ HN2 Hnr).
Qed.

Lemma Q_arms_else : forall Dd Gd w Ts0 T e, QStmt Dd Gd e T -> ArmsStmt Dd Gd w Ts0 T (arms_else e).
Proof.
  intros Dd Gd w Ts0 T e IH L LR D n Sg G Tsr x res HQ HC Hx Hxf.
  destruct (Q_run0 Dd Gd e T L LR D n Sg G IH HQ)
    as (s1 & D1 & n1 & S1 & T1 & e' & St1 & Sem1 & FT1 & Heq1 & Hg1 & Hl1 & HN1 & Hnv1 & Acc1 & HQ1 & HsT & HsT').
  pose proof (ArmsCtx_step Dd w Ts0 T D n Sg Tsr res L LR s1 D1 n1 S1 _ _ HC Sem1 HN1
                (limgT_lnT s1 L LR T1) (limgR_lnR s1 L LR T1)) as HC1.
  destruct (Q_arm_unify Dd Gd w Ts0 T L LR Sg n s1 _ _ D1 n1 S1 G T1 Tsr res HQ1 Acc1 FT1 Hnv1 HsT HsT' Heq1 HC1)
    as (s2 & D2 & n2 & S3 & Stu & Sem2 & HN2 & Acc2 & QS2 & HC2 & FR2 & Hnr2).
  destruct Acc2 as (Hsem & _).
  destruct HC2 as (_ & _ & _ & _ & _ & _ & _ & _ & Ht2 & _).
  exists (scomp s2 s1), D2, n2, S3, (apT s2 (apT s1 res)), (arms_else (coerce nil e')).
  refine (conj _ (conj Hsem (conj (NvS_scomp _ _ HN2 HN1) (conj Hnr2 (conj FR2 Ht2))))).
  pose proof (Stable_below _ (Stable_and _ _ St1 Stu)) as HSt. stable_run HSt.
  destruct Hf as (E1 & E2). cbn [infer_arms]. rewrite E1, E2. reflexivity.
Qed.

Lemma Q_arms_cons : forall Dd Gd w Ts0 T tg e rest,
  (forall x, x `notin` dom Gd `union` fv_exp e ->
     QStmt Dd ((x ~ sch_mono (tag_payload w Ts0 tg)) ++ Gd) (open_exp_wrt_exp e (e_fvar_f x)) T) ->
  ArmsStmt Dd Gd w Ts0 T rest -> ArmsStmt Dd Gd w Ts0 T (arms_cons tg e rest).
Proof.
  intros Dd Gd w Ts0 T tg e rest IH IHr L LR D n Sg G Tsr x res HQ HC Hx Hxf.
  assert (Hxe : x `notin` dom Gd `union` fv_exp e).
  { pose proof HQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HCIP & _).
    rewrite (CIP_dom _ _ _ _ _ HCIP). simpl in Hxf. fsetdec. }
  pose proof (ArmsCtx_bind Dd Gd w Ts0 T L LR D n Sg G Tsr res tg x HQ HC) as HQb.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH x Hxe L LR D n Sg _ HQb))
    as (s1 & D1 & n1 & S1 & T1 & e' & St1 & Sem1 & HN1 & Hnv1 & FT1 & Heq1 & Hg1 & Hl1).
  pose proof (Acc_run Dd L LR Sg n s1 D1 n1 S1 T1 Sem1 HN1) as Acc1.
  pose proof (QS_next Dd Gd L LR D n Sg G s1 D1 n1 S1 T1 HQ Sem1 HN1 FT1) as HQ1.
  pose proof (lnT_self s1 L LR T1) as (HsT & HsT').
  pose proof (ArmsCtx_step Dd w Ts0 T D n Sg Tsr res L LR s1 D1 n1 S1 _ _ HC Sem1 HN1
                (limgT_lnT s1 L LR T1) (limgR_lnR s1 L LR T1)) as HC1.
  destruct (Q_arm_unify Dd Gd w Ts0 T L LR Sg n s1 _ _ D1 n1 S1 G T1 Tsr res HQ1 Acc1 FT1 Hnv1 HsT HsT' Heq1 HC1)
    as (s2 & D2 & n2 & S3 & Stu & Sem2 & HN2 & Acc2 & QS2 & HC2 & FR2 & Hnr2).
  rewrite map_apT_comp in HC2. rewrite apC_comp in QS2.
  assert (Hx' : x `notin` dom (apC (scomp s2 s1) G)) by (rewrite dom_apC; exact Hx).
  assert (Hxf' : x `notin` fv_arms rest) by (simpl in Hxf; fsetdec).
  destruct (IHr _ _ D2 n2 S3 _ _ x _ QS2 HC2 Hx' Hxf')
    as (s3 & D3 & n3 & S4 & T3 & rest' & St3 & Sem3 & HN3 & Hnv3 & FT3 & Heq3).
  pose proof (Acc_step Dd L LR Sg n (scomp s2 s1) D2 n2 S3 _ _ s3 D3 n3 S4 T3 Acc2 Sem3 HN3) as (Hsem3 & _).
  exists (scomp s3 (scomp s2 s1)), D3, n3, S4, T3, (arms_cons tg (cl 0 x (coerce nil e')) rest').
  refine (conj _ (conj Hsem3 (conj (NvS_scomp _ _ HN3 (NvS_scomp _ _ HN2 HN1)) (conj Hnv3 (conj FT3 Heq3))))).
  pose proof (Stable_below _ (Stable_and _ _ St1 (Stable_and _ _ Stu St3))) as HSt. stable_run HSt.
  destruct Hf as (E1 & E2 & E3). cbn [infer_arms]. rewrite E1, E2, E3. reflexivity.
Qed.
