(* Completeness of algorithm W, stage 7.9d: the cases that run premises in
   sequence and unify (Completeness/Fragment/Cases.v has the machinery).  [Q_run] and
   [Q_unify_step] bundle what each case repeats: a premise's run or a
   unifier's call, with the accumulated step and equations, and the state the
   next one starts from.  Axiom- and admit-free. *)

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
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma Acc_mono : forall Dd L0 LR0 Sg0 n0 sa D n Sx Lc LRc Lc2 LRc2,
  Acc Dd L0 LR0 Sg0 n0 sa D n Sx Lc LRc -> Lc [<=] Lc2 -> LRc [<=] LRc2 ->
  Acc Dd L0 LR0 Sg0 n0 sa D n Sx Lc2 LRc2.
Proof.
  intros Dd L0 LR0 Sg0 n0 sa D n Sx Lc LRc Lc2 LRc2 (A & B & C & Dk) H1 H2.
  exact (conj A (conj (fun y Hy => H1 y (B y Hy)) (conj (fun y Hy => H2 y (C y Hy)) Dk))).
Qed.

(* A premise's first run. *)
Lemma Q_run0 : forall Dd Gd e T1 L LR D n Sg G,
  QStmt Dd Gd e T1 -> QS Dd Gd L LR D n Sg G ->
  exists s D' n' S2 T e',
    Stable (fun f => infer f D G e n = Some (s, D', T, n', e', nil)) /\
    SemW evA evA L LR Dd Sg n s D' n' S2 /\ FrQ D' Dd S2 n' T /\ teq (apT S2 T) T1 /\
    is_gen_value e' = is_gen_value e /\ let_open e' = let_open e /\ NvS s /\ nv_no_presence_unifier T /\
    Acc Dd L LR Sg n s D' n' S2 (lnT s L LR T) (lnR s L LR T) /\
    QS Dd Gd (lnT s L LR T) (lnR s L LR T) D' n' S2 (apC s G) /\
    ftv_typ T [<=] lnT s L LR T /\ frv_typ T [<=] lnR s L LR T.
Proof.
  intros Dd Gd e T1 L LR D n Sg G IH HQ.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH L LR D n Sg G HQ))
    as (s & D' & n' & S2 & T & e' & Hst & Hsem & HN & Hnv & Hfr & Ht & Hg & Hl).
  exists s, D', n', S2, T, e'.
  exact (conj Hst (conj Hsem (conj Hfr (conj Ht (conj Hg (conj Hl (conj HN (conj Hnv
    (conj (Acc_run Dd L LR Sg n s D' n' S2 T Hsem HN)
    (conj (QS_next Dd Gd L LR D n Sg G s D' n' S2 T HQ Hsem HN Hfr)
          (lnT_self s L LR T))))))))))).
Qed.

(* A later premise's run, with the accumulated step before it. *)
Lemma Q_run : forall Dd Gd e T1 L0 LR0 Sg0 n0 sa Lc LRc D n Sx G,
  QStmt Dd Gd e T1 -> QS Dd Gd Lc LRc D n Sx G -> Acc Dd L0 LR0 Sg0 n0 sa D n Sx Lc LRc ->
  exists s D' n' S2 T e',
    Stable (fun f => infer f D G e n = Some (s, D', T, n', e', nil)) /\
    SemW evA evA Lc LRc Dd Sx n s D' n' S2 /\ FrQ D' Dd S2 n' T /\ teq (apT S2 T) T1 /\
    is_gen_value e' = is_gen_value e /\ let_open e' = let_open e /\ NvS s /\ nv_no_presence_unifier T /\
    Acc Dd L0 LR0 Sg0 n0 (scomp s sa) D' n' S2 (lnT s Lc LRc T) (lnR s Lc LRc T) /\
    QS Dd Gd (lnT s Lc LRc T) (lnR s Lc LRc T) D' n' S2 (apC s G) /\
    ftv_typ T [<=] lnT s Lc LRc T /\ frv_typ T [<=] lnR s Lc LRc T.
Proof.
  intros Dd Gd e T1 L0 LR0 Sg0 n0 sa Lc LRc D n Sx G IH HQ Hacc.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH Lc LRc D n Sx G HQ))
    as (s & D' & n' & S2 & T & e' & Hst & Hsem & HN & Hnv & Hfr & Ht & Hg & Hl).
  exists s, D', n', S2, T, e'.
  exact (conj Hst (conj Hsem (conj Hfr (conj Ht (conj Hg (conj Hl (conj HN (conj Hnv
    (conj (Acc_step Dd L0 LR0 Sg0 n0 sa D n Sx Lc LRc s D' n' S2 T Hacc Hsem HN)
    (conj (QS_next Dd Gd Lc LRc D n Sx G s D' n' S2 T HQ Hsem HN Hfr)
          (lnT_self s Lc LRc T))))))))))).
Qed.

(* A unifier call between two types over the state's live sets. *)
Lemma Q_unify_step : forall Dd Gd L0 LR0 Sg0 n0 sa Lc LRc D n Sx G X1 X2,
  QS Dd Gd Lc LRc D n Sx G -> Acc Dd L0 LR0 Sg0 n0 sa D n Sx Lc LRc ->
  pf X1 -> pf X2 -> ftv_typ X1 [<=] Lc -> frv_typ X1 [<=] LRc -> ftv_typ X2 [<=] Lc -> frv_typ X2 [<=] LRc ->
  ps Sx X1 -> ps Sx X2 -> teq (apT Sx X1) (apT Sx X2) -> nv_no_presence_unifier X1 -> nv_no_presence_unifier X2 ->
  exists s D' n' S3,
    Stable (fun f => unify_coD f D X1 X2 n = Some (s, D', nil, n')) /\
    SemW evA evA Lc LRc Dd Sx n s D' n' S3 /\ NvS s /\
    Acc Dd L0 LR0 Sg0 n0 (scomp s sa) D' n' S3 (lnT s Lc LRc typ_Unit) (lnR s Lc LRc typ_Unit) /\
    QS Dd Gd (lnT s Lc LRc typ_Unit) (lnR s Lc LRc typ_Unit) D' n' S3 (apC s G).
Proof.
  intros Dd Gd L0 LR0 Sg0 n0 sa Lc LRc D n Sx G X1 X2 HQ Hacc P1 P2 A1 B1 A2 B2 S1 S2 Heq N1 N2.
  destruct (QS_unify Dd Gd Lc LRc D n Sx G X1 X2 HQ P1 P2 A1 B1 A2 B2 S1 S2 Heq N1 N2)
    as (s & D' & n' & S3 & St & Sem & HN).
  exists s, D', n', S3.
  refine (conj St (conj Sem (conj HN (conj _ _)))).
  - exact (Acc_step Dd L0 LR0 Sg0 n0 sa D n Sx Lc LRc s D' n' S3 typ_Unit Hacc Sem HN).
  - exact (QS_next Dd Gd Lc LRc D n Sx G s D' n' S3 typ_Unit HQ Sem HN (FrQ_unit _ _ _ _)).
Qed.

(* A unifier call against a template over a fresh atom of the derivation's
   type [U]; the next premise starts with the atom's image live. *)
Lemma Q_unify_fresh_step : forall Dd Gd L0 LR0 Sg0 n0 sa Lc LRc D D' n Sx G k U X1 X2,
  QS Dd Gd Lc LRc D n Sx G -> Acc Dd L0 LR0 Sg0 n0 sa D n Sx Lc LRc ->
  DOk D' (S n) -> DrowW D' -> D' (ea n) = k ->
  (forall a, a `in` Lc -> D' a = D a) -> (forall q, drk D' q = drk D q) ->
  sat Dd k U -> PQ U -> 
  pf X1 -> pf X2 -> ftv_typ X1 [<=] Lc -> frv_typ X1 [<=] LRc ->
  ftv_typ X2 [<=] Lc `union` {{ ea n }} -> frv_typ X2 [<=] LRc ->
  ps Sx X1 -> ps (supd Sx (ea n) U) X2 -> teq (apT Sx X1) (apT (supd Sx (ea n) U) X2) ->
  nv_no_presence_unifier X1 -> nv_no_presence_unifier X2 ->
  exists s D3 n3 S3,
    Stable (fun f => unify_coD f D' X1 X2 (S n) = Some (s, D3, nil, n3)) /\
    SemW evA evA Lc LRc Dd Sx n s D3 n3 S3 /\ FrQ D3 Dd S3 n3 (apT s (typ_Var (ea n))) /\
    teq U (apT S3 (apT s (typ_Var (ea n)))) /\ NvS s /\
    Acc Dd L0 LR0 Sg0 n0 (scomp s sa) D3 n3 S3
      (lnT s (Lc `union` {{ ea n }}) LRc (apT s (typ_Var (ea n))))
      (lnR s (Lc `union` {{ ea n }}) LRc (apT s (typ_Var (ea n)))) /\
    QS Dd Gd (lnT s (Lc `union` {{ ea n }}) LRc (apT s (typ_Var (ea n))))
      (lnR s (Lc `union` {{ ea n }}) LRc (apT s (typ_Var (ea n)))) D3 n3 S3 (apC s G).
Proof.
  intros Dd Gd L0 LR0 Sg0 n0 sa Lc LRc D D' n Sx G k U X1 X2 HQ Hacc Hd' Hrow' Hk Hag Hdr Hsat HPQ
    P1 P2 A1 B1 A2 B2 S1 S2 Heq N1 N2.
  destruct (QS_unify_fresh Dd Gd Lc LRc D D' n Sx G k U X1 X2 HQ Hd' Hrow' Hk Hag Hdr Hsat HPQ
              P1 P2 A1 B1 A2 B2 S1 S2 Heq N1 N2) as (s & D3 & n3 & S3 & St & Sem & Fb & Ht & Semf & HN).
  pose proof (QS_fresh Dd Gd Lc LRc D D' n Sx G k U HQ Hd' Hrow' Hk Hag Hdr Hsat HPQ) as QSf.
  pose proof (Acc_step Dd L0 LR0 Sg0 n0 sa D n Sx Lc LRc s D3 n3 S3 (apT s (typ_Var (ea n))) Hacc Sem HN) as Hacc2.
  exists s, D3, n3, S3.
  refine (conj St (conj Sem (conj Fb (conj Ht (conj HN (conj _ _)))))).
  - refine (Acc_mono _ _ _ _ _ _ _ _ _ _ _ _ _ Hacc2 _ _).
    + intros y Hy. unfold lnT in *. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
      * apply AtomSetFacts.union_iff. left.
        exact (limgT_mono s Lc (Lc `union` {{ ea n }}) LRc LRc
                 (fun z Hz => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hz)) (fun z Hz => Hz) y Hy).
      * apply AtomSetFacts.union_iff. right. exact Hy.
    + intros y Hy. unfold lnR in *. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
      * apply AtomSetFacts.union_iff. left.
        exact (limgR_mono s Lc (Lc `union` {{ ea n }}) LRc LRc
                 (fun z Hz => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hz)) (fun z Hz => Hz) y Hy).
      * apply AtomSetFacts.union_iff. right. exact Hy.
  - exact (QS_next Dd Gd (Lc `union` {{ ea n }}) LRc D' (S n) (supd Sx (ea n) U) G s D3 n3 S3
             (apT s (typ_Var (ea n))) QSf Semf HN Fb).
Qed.
