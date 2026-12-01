(* Completeness of algorithm W, stage 7.9e: the arms of a match over the
   fragment (docs/design/phase7-proof-plan.md).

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
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatMu.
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
Require Import Goat.GoatCompleteQRec.
Require Import Goat.GoatTags.
Require Import Goat.GoatCompleteQTagLib.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Require Import Goat.GoatCompleteQCon.
Import ListNotations.

Definition DoneA (L LR : atoms) (D1 : denv) (G : ctx) (w : gdecl) (Tsr : list typ) (x : var) (res : typ)
  (ars : arms) (D : denv) (n : nat) (Sg : sub) (T : typ) : Prop :=
  exists s D' n' S2 T3 ars' H,
    Stable (fun f => infer_arms true f D G w Tsr x res ars n = Some (s, D', T3, n', ars', H)) /\
    SemW evA evA L LR D1 Sg n s D' n' S2 /\ FrQ D' D1 S2 n' (pack T3 H) /\ HOkC S2 n' H /\
    teq (apT S2 T3) T.

Definition ArmsCtx (Dd : denv) (w : gdecl) (Ts0 : list typ) (T : typ) (Dc : denv) (n : nat) (Sg : sub)
  (Tsr : list typ) (res : typ) (L LR : atoms) : Prop :=
  FrQ Dc Dd Sg n (spine Tsr) /\ FrQ Dc Dd Sg n res /\ spn w 0 (spine Tsr) /\
  ftv_typ (spine Tsr) [<=] L /\ frv_typ (spine Tsr) [<=] LR /\ ftv_typ res [<=] L /\ frv_typ res [<=] LR /\
  Forall2 (fun Tr T0 => teq (apT Sg Tr) T0) Tsr Ts0 /\ teq (apT Sg res) T.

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

Lemma ArmsCtx_step : forall Dd w Ts0 T D n Sg Tsr res L LR s D' n' S2 L1 LR1,
  ArmsCtx Dd w Ts0 T D n Sg Tsr res L LR -> SemW evA evA L LR Dd Sg n s D' n' S2 ->
  limgT s L LR [<=] L1 -> limgR s L LR [<=] LR1 ->
  ArmsCtx Dd w Ts0 T D' n' S2 (map (apT s) Tsr) (apT s res) L1 LR1.
Proof.
  intros Dd w Ts0 T D n Sg Tsr res L LR s D' n' S2 L1 LR1 (Fs & Fr & Hspn & Ls & Lrs & Lr & Lrr & HF2 & Ht) Sem H1 H2.
  destruct Fs as (p & a & q & v & l). destruct Fr as (p' & a' & q' & v' & l').
  unfold ArmsCtx. rewrite <- (apT_spine s Tsr).
  destruct (ftv_apT_limg s L LR (spine Tsr) Ls Lrs) as [X1 X2].
  destruct (ftv_apT_limg s L LR res Lr Lrr) as [Y1 Y2].
  refine (conj (FrQ_ap L LR Dd Sg n s D' n' S2 _ Sem Ls Lrs p q v)
           (conj (FrQ_ap L LR Dd Sg n s D' n' S2 res Sem Lr Lrr p' q' v')
           (conj _ (conj (fun y Hy => H1 y (X1 y Hy)) (conj (fun y Hy => H2 y (X2 y Hy))
           (conj (fun y Hy => H1 y (Y1 y Hy)) (conj (fun y Hy => H2 y (Y2 y Hy)) (conj _ _)))))))).
  - exact (spn_ap (sT s) (sR s) _ w 0 Hspn).
  - exact (F2_step Sg S2 s L LR Dd n D' n' Tsr Ts0 Sem HF2 Ls Lrs).
  - eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA L LR Dd Sg n s D' n' S2 res Sem Lr Lrr) | exact Ht ].
Qed.

Lemma ArmsCtx_bind : forall Dd Gd w Ts0 T L LR D n Sg G Tsr res tg x,
  QS Dd Gd L LR D n Sg G -> ArmsCtx Dd w Ts0 T D n Sg Tsr res L LR ->
  QS Dd ((x ~ sch_mono (tag_payload w Ts0 tg)) ++ Gd) L LR D n Sg ((x ~ sch_mono (tag_payload w Tsr tg)) ++ G).
Proof.
  intros Dd Gd w Ts0 T L LR D n Sg G Tsr res tg x HQ (Fs & Fr & Hspn & Ls & Lrs & Lr & Lrr & HF2 & Ht).
  destruct Fs as (p & (a & b) & q & (e1 & e2) & l).
  pose proof (PQ_spine_ev Tsr (conj e1 e2) p) as HPQ.
  assert (HFp : Forall pf Tsr) by exact (pf_spine_inv Tsr p).
  assert (HFe : Forall EvT Tsr) by exact (Forall_impl _ (fun T0 H => proj1 H) HPQ).
  refine (QS_bind Dd Gd L LR D n Sg G x _ _ HQ (pf_tag_payload w Tsr tg HFp Hspn) _
            (EvT_tag_payload w Tsr tg HFe) _ _ (ps_tag_payload Sg w Tsr tg (ps_spine_inv Sg Tsr q)) _).
  - split; [ intros y Hy; exact (a y (ftv_tag_payload w Tsr tg y Hy)) | intros y Hy; exact (b y (frv_tag_payload w Tsr tg y Hy)) ].
  - intros y Hy. exact (Ls y (ftv_tag_payload w Tsr tg y Hy)).
  - intros y Hy. exact (Lrs y (frv_tag_payload w Tsr tg y Hy)).
  - rewrite apT_tag_payload. exact (teq_tag_payload w _ _ tg (F2_map Sg Tsr Ts0 HF2)).
Qed.

Lemma Q_arms_nil : forall Dd Gd w Ts0 T, ArmsStmt Dd Gd w Ts0 T arms_nil.
Proof.
  intros Dd Gd w Ts0 T L LR D n Sg G Tsr x res HQ HC _ _.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & _ & _ & HLv & _).
  destruct HC as (Fs & Fr & _ & _ & _ & _ & _ & _ & Ht).
  exists sid, D, n, Sg, res, arms_nil, nil.
  refine (conj _ (conj _ (conj _ (conj (Forall_nil _) Ht)))).
  - exists 1. intros f Hf. destruct f as [|f]; [ lia | reflexivity ].
  - exact (SemW_id evA evA L LR Dd Sg D n Hd Hrow Hlo Hlro HLv).
  - exact (FrQ_pack _ _ _ _ _ _ Fr (FrQ_heqs_nil _ _ _ _)).
Qed.

(* The unifier call that brings an arm's type to the result type, and the
   facts the rest of the arms start from. *)
Lemma Q_arm_unify : forall Dd Gd w Ts0 T L LR Sg n s1 Lm LRm D1 n1 S1 H1 G T1 Tsr res,
  QS Dd Gd Lm LRm D1 n1 S1 (apC s1 G) -> Acc Dd L LR Sg n s1 D1 n1 S1 H1 Lm LRm ->
  FrQ D1 Dd S1 n1 T1 -> ftv_typ T1 [<=] Lm -> frv_typ T1 [<=] LRm -> teq (apT S1 T1) T ->
  ArmsCtx Dd w Ts0 T D1 n1 S1 (map (apT s1) Tsr) (apT s1 res) Lm LRm ->
  exists s2 D2 n2 S3,
    Stable (fun f => unify_coD f D1 T1 (apT s1 res) n1 = Some (s2, D2, nil, n2)) /\
    SemW evA evA Lm LRm Dd S1 n1 s2 D2 n2 S3 /\
    Acc Dd L LR Sg n (scomp s2 s1) D2 n2 S3 (apH s2 H1 ++ nil) (lnT s2 Lm LRm typ_Unit) (lnR s2 Lm LRm typ_Unit) /\
    QS Dd Gd (lnT s2 Lm LRm typ_Unit) (lnR s2 Lm LRm typ_Unit) D2 n2 S3 (apC s2 (apC s1 G)) /\
    ArmsCtx Dd w Ts0 T D2 n2 S3 (map (apT s2) (map (apT s1) Tsr)) (apT s2 (apT s1 res))
      (lnT s2 Lm LRm typ_Unit) (lnR s2 Lm LRm typ_Unit) /\
    FrQ D2 Dd S3 n2 (apT s2 (apT s1 res)).
Proof.
  intros Dd Gd w Ts0 T L LR Sg n s1 Lm LRm D1 n1 S1 H1 G T1 Tsr res HQ1 Acc1 FT1 HsT HsT' Heq1 HC1.
  destruct FT1 as (pT & aT & sT & eT & lT).
  pose proof HC1 as (Fs & Fr & Hspn & Ls & Lrs & Lr & Lrr & HF2 & Ht).
  destruct (Q_unify_step Dd Gd L LR Sg n s1 Lm LRm D1 n1 S1 H1 (apC s1 G) T1 (apT s1 res) HQ1 Acc1 pT (proj1 Fr) HsT HsT'
              Lr Lrr sT (proj1 (proj2 (proj2 Fr)))
              (teq_trans _ _ _ Heq1 (teq_sym _ _ Ht)))
    as (s2 & D2 & n2 & S3 & Stu & Sem2 & Acc2 & QS2).
  exists s2, D2, n2, S3.
  refine (conj Stu (conj Sem2 (conj Acc2 (conj QS2 (conj _ _))))).
  - exact (ArmsCtx_step Dd w Ts0 T D1 n1 S1 _ _ Lm LRm s2 D2 n2 S3 (lnT s2 Lm LRm typ_Unit) (lnR s2 Lm LRm typ_Unit)
             HC1 Sem2 (limgT_lnT s2 Lm LRm typ_Unit) (limgR_lnR s2 Lm LRm typ_Unit)).
  - destruct Fr as (p' & a' & q' & v' & l').
    exact (FrQ_ap Lm LRm Dd S1 n1 s2 D2 n2 S3 (apT s1 res) Sem2 Lr Lrr p' q' v').
Qed.

Lemma Q_arms_else : forall Dd Gd w Ts0 T e, QStmt Dd Gd e T -> ArmsStmt Dd Gd w Ts0 T (arms_else e).
Proof.
  intros Dd Gd w Ts0 T e IH L LR D n Sg G Tsr x res HQ HC Hx Hxf.
  destruct (Q_run0 Dd Gd e T L LR D n Sg G IH HQ)
    as (s1 & D1 & n1 & S1 & T1 & e' & H1 & St1 & Sem1 & FT1 & Heq1 & Hg1 & Hl1 & Acc1 & HQ1 & HsT & HsT').
  pose proof (ArmsCtx_step Dd w Ts0 T D n Sg Tsr res L LR s1 D1 n1 S1 _ _ HC Sem1
                (limgT_lnT s1 L LR (pack T1 H1)) (limgR_lnR s1 L LR (pack T1 H1))) as HC1.
  destruct (Q_arm_unify Dd Gd w Ts0 T L LR Sg n s1 _ _ D1 n1 S1 H1 G T1 Tsr res HQ1 Acc1 FT1 HsT HsT' Heq1 HC1)
    as (s2 & D2 & n2 & S3 & Stu & Sem2 & Acc2 & QS2 & HC2 & FR2).
  destruct Acc2 as (Hsem & _ & _ & Hok & _ & Fr3).
  rewrite app_nil_r in Hok, Fr3.
  destruct HC2 as (_ & _ & _ & _ & _ & _ & _ & _ & Ht2).
  exists (scomp s2 s1), D2, n2, S3, (apT s2 (apT s1 res)), (arms_else (coerce nil e')), (apH s2 H1).
  refine (conj _ (conj Hsem (conj (FrQ_pack _ _ _ _ _ _ FR2 Fr3) (conj Hok Ht2)))).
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
    as (s1 & D1 & n1 & S1 & T1 & e' & H1 & St1 & Sem1 & Fr1 & Ok1 & Heq1 & Hg1 & Hl1).
  destruct (FrQ_pack_inv _ _ _ _ _ _ Fr1) as [FT1 FH1].
  pose proof (Acc_run Dd L LR Sg n s1 D1 n1 S1 T1 H1 Sem1 Ok1 Fr1) as Acc1.
  pose proof (QS_next Dd Gd L LR D n Sg G s1 D1 n1 S1 (pack T1 H1) HQ Sem1 Fr1) as HQ1.
  pose proof (lnT_pack_l s1 L LR T1 H1) as (HsT & HsT').
  pose proof (ArmsCtx_step Dd w Ts0 T D n Sg Tsr res L LR s1 D1 n1 S1 _ _ HC Sem1
                (limgT_lnT s1 L LR (pack T1 H1)) (limgR_lnR s1 L LR (pack T1 H1))) as HC1.
  destruct (Q_arm_unify Dd Gd w Ts0 T L LR Sg n s1 _ _ D1 n1 S1 H1 G T1 Tsr res HQ1 Acc1 FT1 HsT HsT' Heq1 HC1)
    as (s2 & D2 & n2 & S3 & Stu & Sem2 & Acc2 & QS2 & HC2 & FR2).
  rewrite map_apT_comp in HC2. rewrite apC_comp in QS2.
  assert (Hx' : x `notin` dom (apC (scomp s2 s1) G)) by (rewrite dom_apC; exact Hx).
  assert (Hxf' : x `notin` fv_arms rest) by (simpl in Hxf; fsetdec).
  destruct (IHr _ _ D2 n2 S3 _ _ x _ QS2 HC2 Hx' Hxf')
    as (s3 & D3 & n3 & S4 & T3 & rest' & H3 & St3 & Sem3 & Fr3 & Ok3 & Heq3).
  destruct (FrQ_pack_inv _ _ _ _ _ _ Fr3) as [FT3 FH3].
  destruct (EqLive_pack s3 (lnT s2 (lnT s1 L LR (pack T1 H1)) (lnR s1 L LR (pack T1 H1)) typ_Unit)
              (lnR s2 (lnT s1 L LR (pack T1 H1)) (lnR s1 L LR (pack T1 H1)) typ_Unit) T3 H3) as (HE1 & HE2).
  pose proof (Acc_step Dd L LR Sg n (scomp s2 s1) D2 n2 S3 (apH s2 H1 ++ nil) _ _ s3 D3 n3 S4 (pack T3 H3) H3
                Acc2 Sem3 Ok3 FH3 HE1 HE2) as (Hsem3 & _ & _ & Hok4 & _ & Fr4).
  assert (HH : apH s3 (apH s2 H1 ++ nil) ++ H3 = apH s3 (apH s2 H1) ++ H3) by (rewrite app_nil_r; reflexivity).
  rewrite HH in Hok4, Fr4.
  exists (scomp s3 (scomp s2 s1)), D3, n3, S4, T3, (arms_cons tg (cl 0 x (coerce nil e')) rest'),
    (apH s3 (apH s2 H1) ++ H3).
  refine (conj _ (conj Hsem3 (conj (FrQ_pack _ _ _ _ _ _ FT3 Fr4) (conj Hok4 Heq3)))).
  pose proof (Stable_below _ (Stable_and _ _ St1 (Stable_and _ _ Stu St3))) as HSt. stable_run HSt.
  destruct Hf as (E1 & E2 & E3). cbn [infer_arms]. rewrite E1, E2, E3. reflexivity.
Qed.
