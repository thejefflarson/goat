(* Completeness of algorithm W, stage 7.9e: the record literal over the
   fragment (docs/archive/phase7-proof-plan.md).

   A literal without methods is [e_rec fs], and the algorithm runs its fields
   in order with [infer_fields], threading the substitution and the held
   equations the way the cases of Completeness/Fragment/Cases*.v do.  [QFields] is the
   statement of a field list: from any state [QS] the run is a [DoneF], whose
   row is [req]-equal to the derivation's once the final substitution applies.
   [Q_rec] is the literal.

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
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.Cases.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma FrQ_rext : forall D' Dd S n l T R,
  FrQ D' Dd S n T -> FrQ D' Dd S n (typ_Record R) -> FrQ D' Dd S n (typ_Record (row_Ext l T R)).
Proof.
  intros D' Dd S n l T R (p1 & (a1 & b1) & s1 & (e1 & f1) & l1) (p2 & (a2 & b2) & s2 & (e2 & f2) & l2).
  refine (conj (conj p1 p2) (conj (conj _ _) (conj (conj s1 s2) (conj (conj _ _) _)))).
  - intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (a1 y Hy) | exact (a2 y Hy) ].
  - intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (b1 y Hy) | exact (b2 y Hy) ].
  - intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (e1 y Hy) | exact (e2 y Hy) ].
  - intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (f1 y Hy) | exact (f2 y Hy) ].
  - exact (LiveG_union _ _ _ _ _ _ _ _ _ l1 l2).
Qed.

Definition DoneF (L LR : atoms) (D1 : denv) (G : ctx) (fs : fields) (D : denv) (n : nat)
  (Sg : sub) (R1 : row) : Prop :=
  exists s D' n' S2 R fs',
    Stable (fun f => infer_fields f D G fs n = Some (s, D', R, n', fs', nil)) /\
    SemW evA evA L LR D1 Sg n s D' n' S2 /\ NvS s /\ nv_no_presence_unifier (typ_Record R) /\
    FrQ D' D1 S2 n' (typ_Record R) /\
    req (apR S2 R) R1 /\ is_gen_fields fs' = is_gen_fields fs.

Definition QFields (Dd : denv) (Gd : ctx) (fs : fields) (R1 : row) : Prop :=
  forall L LR D n Sg G, QS Dd Gd L LR D n Sg G -> DoneF L LR Dd G fs D n Sg R1.

Lemma Q_fields_nil : forall Dd Gd, QFields Dd Gd fs_nil row_Empty.
Proof.
  intros Dd Gd L LR D n Sg G HQ.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & _ & _ & HLv & _).
  exists sid, D, n, Sg, row_Empty, fs_nil.
  refine (conj _ (conj _ (conj NvS_sid (conj I (conj _ (conj _ eq_refl)))))).
  - exists 1. intros f Hf. destruct f as [|f]; [ lia | reflexivity ].
  - exact (SemW_id evA evA L LR Dd Sg D n Hd Hrow Hlo Hlro HLv).
  - exact (FrQ_empty _ _ _ _ (typ_Record row_Empty) I I (fun y Hy => Hy) (fun y Hy => Hy)).
  - apply req_empty.
Qed.

Lemma Q_fields_cons : forall Dd Gd l e T fs R,
  QStmt Dd Gd e T -> QFields Dd Gd fs R -> QFields Dd Gd (fs_cons l e fs) (row_Ext l T R).
Proof.
  intros Dd Gd l e T fs R IH1 IH2 L LR D n Sg G HQ.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH1 L LR D n Sg G HQ))
    as (s1 & D1a & n1 & Sa & Ta & e' & St1 & Sem1 & HN1 & Hnv1 & FTa & Heq1 & Hg1 & Hl1).
  pose proof (Acc_run Dd L LR Sg n s1 D1a n1 Sa Ta Sem1 HN1) as Acc1.
  pose proof (QS_next Dd Gd L LR D n Sg G s1 D1a n1 Sa Ta HQ Sem1 HN1 FTa) as HQ1.
  pose proof (lnT_self s1 L LR Ta) as (HsTa & HsTa').
  destruct (IH2 _ _ D1a n1 Sa (apC s1 G) HQ1)
    as (s2 & D2 & n2 & Sb & Rb & fs' & St2 & Sem2 & HN2 & Hnv2 & FTb & Heq2 & Hg2).
  pose proof (Acc_step Dd L LR Sg n s1 D1a n1 Sa _ _ s2 D2 n2 Sb (typ_Record Rb) Acc1 Sem2 HN2)
    as (Hsem2 & _).
  destruct FTa as (pTa & aTa & sTa & eTa & lTa).
  pose proof (FrQ_ap _ _ Dd Sa n1 s2 D2 n2 Sb Ta Sem2 HsTa HsTa' pTa sTa eTa) as FX1.
  exists (scomp s2 s1), D2, n2, Sb, (row_Ext l (apT s2 Ta) Rb), (fs_cons l e' fs').
  refine (conj _ (conj Hsem2 (conj (NvS_scomp _ _ HN2 HN1) (conj _ (conj _ (conj _ _)))))).
  - pose proof (Stable_below _ (Stable_and _ _ St1 St2)) as HSt. stable_run HSt.
    destruct Hf as (E1 & E2). cbn [infer_fields]. rewrite E1, E2. reflexivity.
  - exact (conj (nv_apT s2 Ta HN2 Hnv1) Hnv2).
  - exact (FrQ_rext _ _ _ _ l _ _ FX1 FTb).
  - change (req (row_Ext l (apT Sb (apT s2 Ta)) (apR Sb Rb)) (row_Ext l T R)).
    apply req_head; [ | exact Heq2 ].
    eapply teq_trans; [ apply teq_sym; exact (SemW_factor evA evA _ _ Dd Sa n1 s2 D2 n2 Sb Ta Sem2 HsTa HsTa') | exact Heq1 ].
  - cbn [is_gen_fields]. rewrite Hg1, Hg2. reflexivity.
Qed.

Lemma nodup_b_complete : forall l, NoDup l -> nodup_b l = true.
Proof.
  intros l H. induction H as [|a l Hn _ IH]; [ reflexivity | ]. cbn [nodup_b]. rewrite IH, Bool.andb_true_r.
  apply Bool.negb_true_iff. destruct (existsb (Nat.eqb a) l) eqn:E; [ | reflexivity ].
  apply existsb_exists in E. destruct E as [y [Hy Hb]]. apply Nat.eqb_eq in Hb. subst. contradiction.
Qed.

Lemma Q_rec : forall Dd Gd fs R, no_meth fs = true -> NoDup (fs_labels fs) -> QFields Dd Gd fs R ->
  QStmt Dd Gd (e_rec fs) (typ_Record R).
Proof.
  intros Dd Gd fs R Hno Hd IH L LR D n Sg G HQ.
  destruct (IH L LR D n Sg G HQ) as (s & D' & n' & S2 & R' & fs' & St & Sem & HN & Hnv & Fr & Hr & Hg).
  refine (DoneQ_mk L LR Dd G (e_rec fs) D n Sg (typ_Record R) s D' n' S2 (typ_Record R') (e_rec fs') _ Sem HN Hnv Fr
            (teq_rec _ _ Hr) Hg eq_refl).
  pose proof (Stable_below _ St) as HSt. stable_run HSt.
  cbn [infer]. rewrite (nodup_b_complete _ Hd), Hno, Hf. reflexivity.
Qed.
