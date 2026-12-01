(* Completeness of algorithm W, stage 7.9d: the cases that run premises in
   sequence and unify (GoatCompleteQCases.v has the machinery).  [Q_run] and
   [Q_unify_step] bundle what each case repeats: a premise's run or a
   unifier's call, with the accumulated step and equations, and the state the
   next one starts from.  Axiom- and admit-free. *)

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
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma Acc_mono : forall Dd L0 LR0 Sg0 n0 sa D n Sx H Lc LRc Lc2 LRc2,
  Acc Dd L0 LR0 Sg0 n0 sa D n Sx H Lc LRc -> Lc [<=] Lc2 -> LRc [<=] LRc2 ->
  Acc Dd L0 LR0 Sg0 n0 sa D n Sx H Lc2 LRc2.
Proof.
  intros Dd L0 LR0 Sg0 n0 sa D n Sx H Lc LRc Lc2 LRc2 (A & B & C & Dk & E & F) H1 H2.
  exact (conj A (conj (fun y Hy => H1 y (B y Hy)) (conj (fun y Hy => H2 y (C y Hy))
           (conj Dk (conj (EqLive_mono _ _ _ _ _ H1 H2 E) F))))).
Qed.

(* A premise's first run. *)
Lemma Q_run0 : forall Dd Gd e T1 L LR D n Sg G,
  QStmt Dd Gd e T1 -> QS Dd Gd L LR D n Sg G ->
  exists s D' n' S2 T e' H,
    Stable (fun f => infer true f D G e n = Some (s, D', T, n', e', H)) /\
    SemW evA evA L LR Dd Sg n s D' n' S2 /\ FrQ D' Dd S2 n' T /\ teq (apT S2 T) T1 /\
    is_gen_value e' = is_gen_value e /\ let_open e' = let_open e /\
    Acc Dd L LR Sg n s D' n' S2 H (lnT s L LR (pack T H)) (lnR s L LR (pack T H)) /\
    QS Dd Gd (lnT s L LR (pack T H)) (lnR s L LR (pack T H)) D' n' S2 (apC s G) /\
    ftv_typ T [<=] lnT s L LR (pack T H) /\ frv_typ T [<=] lnR s L LR (pack T H).
Proof.
  intros Dd Gd e T1 L LR D n Sg G IH HQ.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH L LR D n Sg G HQ))
    as (s & D' & n' & S2 & T & e' & H & Hst & Hsem & Hfr & Hok & Ht & Hg & Hl).
  destruct (FrQ_pack_inv _ _ _ _ _ _ Hfr) as [FT FH].
  exists s, D', n', S2, T, e', H.
  exact (conj Hst (conj Hsem (conj FT (conj Ht (conj Hg (conj Hl
    (conj (Acc_run Dd L LR Sg n s D' n' S2 T H Hsem Hok Hfr)
    (conj (QS_next Dd Gd L LR D n Sg G s D' n' S2 (pack T H) HQ Hsem Hfr)
          (lnT_pack_l s L LR T H))))))))).
Qed.

(* A later premise's run, with the accumulated step before it. *)
Lemma Q_run : forall Dd Gd e T1 L0 LR0 Sg0 n0 sa Lc LRc D n Sx Hh G,
  QStmt Dd Gd e T1 -> QS Dd Gd Lc LRc D n Sx G -> Acc Dd L0 LR0 Sg0 n0 sa D n Sx Hh Lc LRc ->
  exists s D' n' S2 T e' H,
    Stable (fun f => infer true f D G e n = Some (s, D', T, n', e', H)) /\
    SemW evA evA Lc LRc Dd Sx n s D' n' S2 /\ FrQ D' Dd S2 n' T /\ teq (apT S2 T) T1 /\
    is_gen_value e' = is_gen_value e /\ let_open e' = let_open e /\
    Acc Dd L0 LR0 Sg0 n0 (scomp s sa) D' n' S2 (apH s Hh ++ H)
      (lnT s Lc LRc (pack T H)) (lnR s Lc LRc (pack T H)) /\
    QS Dd Gd (lnT s Lc LRc (pack T H)) (lnR s Lc LRc (pack T H)) D' n' S2 (apC s G) /\
    ftv_typ T [<=] lnT s Lc LRc (pack T H) /\ frv_typ T [<=] lnR s Lc LRc (pack T H).
Proof.
  intros Dd Gd e T1 L0 LR0 Sg0 n0 sa Lc LRc D n Sx Hh G IH HQ Hacc.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH Lc LRc D n Sx G HQ))
    as (s & D' & n' & S2 & T & e' & H & Hst & Hsem & Hfr & Hok & Ht & Hg & Hl).
  destruct (FrQ_pack_inv _ _ _ _ _ _ Hfr) as [FT FH].
  destruct (EqLive_pack s Lc LRc T H) as (E1 & E2).
  exists s, D', n', S2, T, e', H.
  exact (conj Hst (conj Hsem (conj FT (conj Ht (conj Hg (conj Hl
    (conj (Acc_step Dd L0 LR0 Sg0 n0 sa D n Sx Hh Lc LRc s D' n' S2 (pack T H) H Hacc Hsem Hok FH E1 E2)
    (conj (QS_next Dd Gd Lc LRc D n Sx G s D' n' S2 (pack T H) HQ Hsem Hfr)
          (lnT_pack_l s Lc LRc T H))))))))).
Qed.

(* A unifier call between two types over the state's live sets. *)
Lemma Q_unify_step : forall Dd Gd L0 LR0 Sg0 n0 sa Lc LRc D n Sx Hh G X1 X2,
  QS Dd Gd Lc LRc D n Sx G -> Acc Dd L0 LR0 Sg0 n0 sa D n Sx Hh Lc LRc ->
  pf X1 -> pf X2 -> ftv_typ X1 [<=] Lc -> frv_typ X1 [<=] LRc -> ftv_typ X2 [<=] Lc -> frv_typ X2 [<=] LRc ->
  ps Sx X1 -> ps Sx X2 -> teq (apT Sx X1) (apT Sx X2) ->
  exists s D' n' S3,
    Stable (fun f => unify_coD f D X1 X2 n = Some (s, D', nil, n')) /\
    SemW evA evA Lc LRc Dd Sx n s D' n' S3 /\
    Acc Dd L0 LR0 Sg0 n0 (scomp s sa) D' n' S3 (apH s Hh ++ nil)
      (lnT s Lc LRc typ_Unit) (lnR s Lc LRc typ_Unit) /\
    QS Dd Gd (lnT s Lc LRc typ_Unit) (lnR s Lc LRc typ_Unit) D' n' S3 (apC s G).
Proof.
  intros Dd Gd L0 LR0 Sg0 n0 sa Lc LRc D n Sx Hh G X1 X2 HQ Hacc P1 P2 A1 B1 A2 B2 S1 S2 Heq.
  destruct (QS_unify Dd Gd Lc LRc D n Sx G X1 X2 HQ P1 P2 A1 B1 A2 B2 S1 S2 Heq) as (s & D' & n' & S3 & St & Sem).
  exists s, D', n', S3.
  refine (conj St (conj Sem (conj _ _))).
  - exact (Acc_step Dd L0 LR0 Sg0 n0 sa D n Sx Hh Lc LRc s D' n' S3 typ_Unit nil Hacc Sem (Forall_nil _)
             (FrQ_heqs_nil _ _ _ _) (proj1 (sub_nil_heqs _)) (proj2 (sub_nil_heqs _))).
  - exact (QS_next Dd Gd Lc LRc D n Sx G s D' n' S3 typ_Unit HQ Sem (FrQ_unit _ _ _ _)).
Qed.

(* A unifier call against a template over a fresh atom of the derivation's
   type [U]; the next premise starts with the atom's image live. *)
Lemma Q_unify_fresh_step : forall Dd Gd L0 LR0 Sg0 n0 sa Lc LRc D D' n Sx Hh G k U X1 X2,
  QS Dd Gd Lc LRc D n Sx G -> Acc Dd L0 LR0 Sg0 n0 sa D n Sx Hh Lc LRc ->
  DOk D' (S n) -> Drow D' -> D' (ea n) = k ->
  (forall a, a `in` Lc -> D' a = D a) -> (forall q, drk D' q = drk D q) ->
  sat Dd k U -> PQ U -> (NQ k -> forall R, U <> typ_Record R) ->
  pf X1 -> pf X2 -> ftv_typ X1 [<=] Lc -> frv_typ X1 [<=] LRc ->
  ftv_typ X2 [<=] Lc `union` {{ ea n }} -> frv_typ X2 [<=] LRc ->
  ps Sx X1 -> ps (supd Sx (ea n) U) X2 -> teq (apT Sx X1) (apT (supd Sx (ea n) U) X2) ->
  exists s D3 n3 S3,
    Stable (fun f => unify_coD f D' X1 X2 (S n) = Some (s, D3, nil, n3)) /\
    SemW evA evA Lc LRc Dd Sx n s D3 n3 S3 /\ FrQ D3 Dd S3 n3 (apT s (typ_Var (ea n))) /\
    teq U (apT S3 (apT s (typ_Var (ea n)))) /\
    Acc Dd L0 LR0 Sg0 n0 (scomp s sa) D3 n3 S3 (apH s Hh ++ nil)
      (lnT s (Lc `union` {{ ea n }}) LRc (apT s (typ_Var (ea n))))
      (lnR s (Lc `union` {{ ea n }}) LRc (apT s (typ_Var (ea n)))) /\
    QS Dd Gd (lnT s (Lc `union` {{ ea n }}) LRc (apT s (typ_Var (ea n))))
      (lnR s (Lc `union` {{ ea n }}) LRc (apT s (typ_Var (ea n)))) D3 n3 S3 (apC s G).
Proof.
  intros Dd Gd L0 LR0 Sg0 n0 sa Lc LRc D D' n Sx Hh G k U X1 X2 HQ Hacc Hd' Hrow' Hk Hag Hdr Hsat HPQ HNQ
    P1 P2 A1 B1 A2 B2 S1 S2 Heq.
  destruct (QS_unify_fresh Dd Gd Lc LRc D D' n Sx G k U X1 X2 HQ Hd' Hrow' Hk Hag Hdr Hsat HPQ HNQ
              P1 P2 A1 B1 A2 B2 S1 S2 Heq) as (s & D3 & n3 & S3 & St & Sem & Fb & Ht & Semf).
  pose proof (QS_fresh Dd Gd Lc LRc D D' n Sx G k U HQ Hd' Hrow' Hk Hag Hdr Hsat HPQ HNQ) as QSf.
  pose proof (Acc_step Dd L0 LR0 Sg0 n0 sa D n Sx Hh Lc LRc s D3 n3 S3 typ_Unit nil Hacc Sem (Forall_nil _)
                (FrQ_heqs_nil _ _ _ _) (proj1 (sub_nil_heqs _)) (proj2 (sub_nil_heqs _))) as Hacc2.
  exists s, D3, n3, S3.
  refine (conj St (conj Sem (conj Fb (conj Ht (conj _ _))))).
  - refine (Acc_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hacc2 _ _).
    + intros y Hy. unfold lnT in *. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
      * apply AtomSetFacts.union_iff. left.
        exact (limgT_mono s Lc (Lc `union` {{ ea n }}) LRc LRc
                 (fun z Hz => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hz)) (fun z Hz => Hz) y Hy).
      * exfalso. simpl in Hy. revert Hy. fsetdec.
    + intros y Hy. unfold lnR in *. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
      * apply AtomSetFacts.union_iff. left.
        exact (limgR_mono s Lc (Lc `union` {{ ea n }}) LRc LRc
                 (fun z Hz => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hz)) (fun z Hz => Hz) y Hy).
      * exfalso. simpl in Hy. revert Hy. fsetdec.
  - exact (QS_next Dd Gd (Lc `union` {{ ea n }}) LRc D' (S n) (supd Sx (ea n) U) G s D3 n3 S3
             (apT s (typ_Var (ea n))) QSf Semf Fb).
Qed.
