(* Completeness of algorithm W, stage 7.9c (first part): the record-free core
   as a premise of the induction over the fragment, and the projection
   (docs/archive/phase7-proof-plan.md).

   [DoneQ] (Completeness/Conversion/Done.v) is the conclusion of the induction over the
   fragment, with the held equations packed into the result type.  A subterm of
   a record program may be a record-free core term, whose run [DoneW]
   (Completeness/Conversion/ContextW.v) already describes: [DoneQ_of_DoneW] reads it as a
   [DoneQ] that holds no equation.

   A construct that unifies its premise's type with a template over fresh atoms
   has one shape.  [DoneQ_proj] is the projection: the premise's type is
   convertible to a record with the label present, and the run unifies it with
   [{l : a | r}] over a fresh type atom [a] and row variable [r].  The
   extension sends [a] and [r] to the field and the rest of that record; the
   unifier's step ([unify_stepG], Completeness/Conversion/Live.v) composes with the
   premise's by [SemW_comp], and the premise's equations move along it by
   [HOkC_stepW].  [unify_stepG] is the already-proved completeness of the
   unifier at the fragment, so no new unifier argument is needed.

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
Require Import Goat.Inference.Elaboration.Elab.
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
Require Import Goat.Completeness.Conversion.ContextRecords.
Require Import Goat.Completeness.Conversion.Done.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- a type with no equation packed beside it ---- *)

Lemma FrQ_pack_nil : forall D' Dd S n T, FrQ D' Dd S n T -> FrQ D' Dd S n (pack T nil).
Proof.
  intros D' Dd S n T (p & (a & b) & s & (e & f) & l).
  refine (conj (conj p I) (conj (conj _ _) (conj (conj s I) (conj (conj _ _) _)))).
  - intros y Hy. apply a. simpl in Hy. fsetdec.
  - intros y Hy. apply b. simpl in Hy. fsetdec.
  - intros y Hy. apply e. simpl in Hy. fsetdec.
  - intros y Hy. apply f. simpl in Hy. fsetdec.
  - eapply LiveG_mono; [ | | exact l ]; intros y Hy; simpl in Hy; fsetdec.
Qed.

Lemma FrQ_pack_nil_inv : forall D' Dd S n T, FrQ D' Dd S n (pack T nil) -> FrQ D' Dd S n T.
Proof.
  intros D' Dd S n T ((p & _) & (a & b) & (s & _) & (e & f) & l).
  refine (conj p (conj (conj _ _) (conj s (conj (conj _ _) _)))).
  - intros y Hy. apply a. simpl. fsetdec.
  - intros y Hy. apply b. simpl. fsetdec.
  - intros y Hy. apply e. simpl. fsetdec.
  - intros y Hy. apply f. simpl. fsetdec.
  - eapply LiveG_mono; [ | | exact l ]; intros y Hy; simpl; fsetdec.
Qed.

(* ---- the equations' types under a substitution ---- *)

Lemma heqs_apH : forall s H, heqs_ty (apH s H) = apT s (heqs_ty H).
Proof.
  intros s. induction H as [|h H IH]; [ reflexivity | ].
  simpl. rewrite IH. reflexivity.
Qed.

Lemma pack_ap : forall s T H, pack (apT s T) (apH s H) = apT s (pack T H).
Proof. intros s T H. unfold pack. rewrite heqs_apH. reflexivity. Qed.

(* ---- a fresh type atom and a fresh row variable join the live sets ---- *)

Lemma LiveG_fresh_rowv : forall E F L LR D Dd Sg n R,
  LOld n LR -> LiveG E F L LR D Dd Sg ->
  rkok Dd (drk D (ea n)) R -> (forall b, b `in` ftv_row R -> E b) -> (forall r, r `in` frv_row R -> F r) ->
  LiveG E F L (LR `union` {{ ea n }}) D Dd (rsupd Sg (ea n) R).
Proof.
  intros E F L LR D Dd Sg n R Ho HL Hk HE HF.
  assert (Hne : forall q, q `in` LR -> q <> ea n) by (intros q Hq E0; exact (Ho q Hq n (le_n n) E0)).
  pose proof (LiveG_agree E F L LR D Dd Sg (rsupd Sg (ea n) R) HL (fun a _ => eq_refl)
                (fun q Hq => rsupd_other Sg (ea n) R q (Hne q Hq))) as H1.
  destruct H1 as (S1 & Q1 & (T1 & B1)).
  refine (conj S1 (conj _ (conj T1 _))).
  - intros q Hq. apply AtomSetFacts.union_iff in Hq. destruct Hq as [Hq|Hq]; [ exact (Q1 q Hq) | ].
    apply AtomSetFacts.singleton_iff in Hq. subst q. cbn [rsupd sR].
    destruct (Atom.eq_dec (ea n) (ea n)) as [_|C]; [ exact Hk | contradiction ].
  - intros q Hq. apply AtomSetFacts.union_iff in Hq. destruct Hq as [Hq|Hq]; [ exact (B1 q Hq) | ].
    apply AtomSetFacts.singleton_iff in Hq. subst q. cbn [rsupd sR].
    destruct (Atom.eq_dec (ea n) (ea n)) as [_|C]; [ exact (conj HE HF) | contradiction ].
Qed.

(* ---- projection ---- *)

Lemma DoneQ_proj : forall L LR D1 G e1 l D n Sg A R,
  LEv L -> LEv LR -> pf A -> prf R -> EvT A -> EvR R ->
  DoneQ L LR D1 G e1 D n Sg (typ_Record (row_Ext l A R)) ->
  DoneQ L LR D1 G (e_proj e1 l) D n Sg A.
Proof.
  intros L LR D1 G e1 l D n Sg A R HLE HRE HpA HpR HEA HER Hq.
  destruct Hq as (s1 & D1' & n1 & S1 & T & e1' & Hst & Hsem & HN1 & Hnv & Hfr & Ht & Hg & Hl).
  set (H1 := @nil heq) in *.
  destruct (FrQ_pack_nil _ _ _ _ _ Hfr) as (Hpf & Hat & Hps & Hev & Hlv).
  assert (Hok : HOkC S1 n1 H1) by exact (Forall_nil _).
  set (U := pack T H1) in *.
  set (Lm := lnT s1 L LR U). set (LRm := lnR s1 L LR U).
  destruct (next_factsP (fun _ => True) D1 nil Sg n L LR s1 D1' n1 S1 U nil HLE HRE Hsem Hpf Hat Hev Hlv
              (GOkP_nil n) (GLiveP_nil L LR) (GPsP_nil Sg) (CIP_nil _ D1 Sg))
    as (HLo & HLro & HLEm & HREm & HLvm & _).
  pose proof (SemW_DOk _ _ _ _ _ _ _ _ _ _ _ Hsem) as Hd.
  pose proof (proj1 (proj2 Hsem)) as Hrow.
  set (S2' := rsupd (supd S1 (ea n1) A) (ea (S n1)) R).
  set (L2 := Lm `union` {{ ea n1 }}). set (LR2 := LRm `union` {{ ea (S n1) }}).
  assert (HLvA : LiveG evA evA L2 LRm D1' D1 (supd S1 (ea n1) A)).
  { refine (LiveG_fresh evA evA Lm LRm D1' D1' D1 S1 n1 k_Any A HLo HLvm (sat_any _ _) _ _
              (DOk_ea D1' n1 n1 Hd (le_n n1)) (fun _ _ => eq_refl) (fun _ => eq_refl)).
    - exact (proj1 HEA).
    - exact (proj2 HEA). }
  assert (HLro2 : LOld (S n1) LRm) by exact (LOld_mono n1 (S n1) LRm (Nat.le_succ_diag_r n1) HLro).
  assert (HLv2 : LiveG evA evA L2 LR2 D1' D1 S2').
  { refine (LiveG_fresh_rowv evA evA L2 LRm D1' D1 _ (S n1) R HLro2 HLvA _ (proj1 HER) (proj2 HER)).
    assert (Hdk : drk D1' (ea (S n1)) = rk_any).
    { apply (proj2 Hd). intros m Hm E0. apply ea_inj in E0. lia. }
    rewrite Hdk. split; [ exact (rsat_any _ _) | intros l' Hl'; discriminate Hl' ]. }
  assert (HoL2 : LOld (n1 + 2) L2).
  { intros a Ha. apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
    - exact (old_le n1 (n1 + 2) a ltac:(lia) (HLo a Ha)).
    - apply AtomSetFacts.singleton_iff in Ha. subst a. apply old_ea. lia. }
  assert (HoLR2 : LOld (n1 + 2) LR2).
  { intros a Ha. apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
    - exact (old_le n1 (n1 + 2) a ltac:(lia) (HLro a Ha)).
    - apply AtomSetFacts.singleton_iff in Ha. subst a. apply old_ea. lia. }
  assert (Ag : forall y, y `in` Lm -> sT S2' y = sT S1 y).
  { intros y Hy. exact (supd_other S1 (ea n1) A y (HLo y Hy n1 (le_n n1))). }
  assert (AgR : forall q, q `in` LRm -> sR S2' q = sR S1 q).
  { intros q Hq'. apply (rsupd_other (supd S1 (ea n1) A) (ea (S n1)) R q).
    intro E0. exact (HLro q Hq' (S n1) (Nat.le_succ_diag_r n1) E0). }
  assert (HsubT : ftv_typ T [<=] Lm /\ frv_typ T [<=] LRm).
  { split; intros y Hy.
    - apply (ftv_lnT s1 L LR U). unfold U. rewrite ftv_pack. fsetdec.
    - apply (frv_lnR s1 L LR U). unfold U. rewrite frv_pack. fsetdec. }
  assert (HsubH : ftv_typ (heqs_ty H1) [<=] Lm /\ frv_typ (heqs_ty H1) [<=] LRm).
  { split; intros y Hy.
    - apply (ftv_lnT s1 L LR U). unfold U. rewrite ftv_pack. fsetdec.
    - apply (frv_lnR s1 L LR U). unfold U. rewrite frv_pack. fsetdec. }
  assert (ApA : forall V, ftv_typ V [<=] Lm -> frv_typ V [<=] LRm -> apT S2' V = apT S1 V).
  { intros V Hv1 Hv2. unfold apT. apply ap_typ_ext;
      [ intros a Ha; exact (Ag a (Hv1 a Ha)) | intros q Hq'; exact (AgR q (Hv2 q Hq')) ]. }
  set (T2 := typ_Record (row_Ext l (typ_Var (ea n1)) (row_Var (ea (S n1))))).
  assert (E1 : sT S2' (ea n1) = A) by exact (supd_same S1 (ea n1) A).
  assert (E2 : sR S2' (ea (S n1)) = R).
  { cbn [S2' rsupd sR]. destruct (Atom.eq_dec (ea (S n1)) (ea (S n1))) as [_|C]; [ reflexivity | contradiction ]. }
  assert (HT2 : apT S2' T2 = typ_Record (row_Ext l A R)).
  { change (apT S2' T2) with (typ_Record (row_Ext l (apT S2' (typ_Var (ea n1))) (apR S2' (row_Var (ea (S n1)))))).
    rewrite apT_Var, apR_Var, E1, E2. reflexivity. }
  assert (HpT : pf T) by exact (proj1 Hpf).
  assert (HpH : pf (heqs_ty H1)) by exact (proj2 Hpf).
  assert (HsT1 : ftv_typ T [<=] L2) by (intros y Hy; apply AtomSetFacts.union_iff; left; exact (proj1 HsubT y Hy)).
  assert (HsT2 : frv_typ T [<=] LR2) by (intros y Hy; apply AtomSetFacts.union_iff; left; exact (proj2 HsubT y Hy)).
  assert (HsU1 : ftv_typ T2 [<=] L2).
  { intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff. right. fsetdec. }
  assert (HsU2 : frv_typ T2 [<=] LR2).
  { intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff. right. fsetdec. }
  assert (HpsT : ps S2' T).
  { refine (proj1 (ps_agree S1 S2') T HpT _ (proj1 Hps)).
    intros x Hx. exact (eq_sym (Ag x (proj1 HsubT x Hx))). }
  assert (HteqU : teq (apT S2' T) (apT S2' T2)).
  { rewrite HT2, (ApA T (proj1 HsubT) (proj2 HsubT)). exact Ht. }
  destruct (unify_stepG evA evA D1 D1' S2' L2 LR2 T T2 (n1 + 2)
              (DOk_mono D1' n1 (n1 + 2) Hd ltac:(lia)) Hrow HoL2 HoLR2 (LEv_fresh n1 Lm HLEm)
              (LEv_fresh (S n1) LRm HREm) HLv2 HpT (conj I I) HsT1 HsT2 HsU1 HsU2 HpsT (conj I I) HteqU)
    as (s2 & D2 & n2 & S3 & Stu & Sem & Stt & _).
  assert (HN2 : NvS s2).
  { destruct Stt as [f0 Hf0]. exact (unify_tD_nv f0 _ T T2 _ _ _ _ Hnv (conj I I : nv_no_presence_unifier T2) (Hf0 f0 (le_n f0))). }
  pose proof (SemW_of_G _ _ _ _ _ _ _ _ _ _ _ Sem) as Sw.
  assert (SwM : SemW evA evA Lm LRm D1 S1 n1 s2 D2 n2 S3).
  { refine (SemW_weaken evA evA Lm LRm D1 S1 S2' n1 (n1 + 2) s2 D2 n2 S3 ltac:(lia) _ Ag AgR).
    refine (SemW_mono evA evA Lm L2 LRm LR2 D1 S2' (n1 + 2) s2 D2 n2 S3 _ _ Sw);
      intros y Hy; apply AtomSetFacts.union_iff; left; exact Hy. }
  assert (Hcomp : SemW evA evA L LR D1 Sg n (scomp s2 s1) D2 n2 S3).
  { exact (SemW_comp evA evA L LR Lm LRm D1 Sg n s1 D1' n1 S1 s2 D2 n2 S3 Hsem
             (limgT_lnT s1 L LR U) (limgR_lnR s1 L LR U) SwM). }
  set (V := pack (typ_Var (ea n1)) H1).
  assert (HsV : ftv_typ V [<=] L2 /\ frv_typ V [<=] LR2).
  { split; intros y Hy.
    - simpl in Hy. apply AtomSetFacts.union_iff in Hy. apply AtomSetFacts.union_iff.
      destruct Hy as [Hy|Hy]; [ right; fsetdec | left; exact (proj1 HsubH y Hy) ].
    - simpl in Hy. apply AtomSetFacts.union_iff. left. apply (proj2 HsubH). fsetdec. }
  assert (HpV : pf V) by exact (conj I HpH).
  assert (HsV2 : ps S2' V).
  { split; [ exact I | ]. refine (proj1 (ps_agree S1 S2') _ HpH _ (proj2 Hps)).
    intros x Hx. exact (eq_sym (Ag x (proj1 HsubH x Hx))). }
  pose proof (SemG_ap_T S2' S3 s2 (n1 + 2) n2 L2 LR2 V (SemW_SIg _ _ _ _ _ _ _ _ _ _ _ Sw)
               (proj1 HsV) (proj2 HsV) HpV HsV2 (SemW_F _ _ _ _ _ _ _ _ _ _ _ Sw)) as (Fp & Fa & Fs).
  assert (EvV : EvT V).
  { split; intros y Hy; simpl in Hy.
    - apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
      + apply AtomSetFacts.singleton_iff in Hy. subst y. exact (ev_ea n1).
      + apply (proj1 Hev). unfold U. rewrite ftv_pack. fsetdec.
    - apply (proj2 Hev). unfold U. rewrite frv_pack. fsetdec. }
  exists (scomp s2 s1), D2, n2, S3, (apT s2 (typ_Var (ea n1))), (e_proj e1' l).
  refine (conj _ (conj Hcomp (conj (NvS_scomp _ _ HN2 HN1) (conj (nv_apT s2 (typ_Var (ea n1)) HN2 I) (conj _ (conj _ (conj eq_refl eq_refl))))))).
  - pose proof (Stable_below _ (Stable_and _ _ Hst Stu)) as HSt. stable_run HSt.
    destruct Hf as (X1 & X2). cbn [infer]. unfold T2 in X2. rewrite X1, X2. reflexivity.
  - apply FrQ_pack_nil_inv.
    exact (conj Fp (conj Fa (conj Fs (conj (EvT_ap s2 V (SemW_OkS _ _ _ _ _ _ _ _ _ _ _ Sw) EvV)
              (SemW_live_ap evA evA L2 LR2 D1 S2' (n1 + 2) s2 D2 n2 S3 V Sw (proj1 HsV) (proj2 HsV)))))).
  - rewrite apT_Var. pose proof (SemW_F _ _ _ _ _ _ _ _ _ _ _ Sw (ea n1) (in_fresh n1 Lm)) as F.
    rewrite E1 in F. apply teq_sym. exact F.
Qed.

Lemma DoneQ_restrict : forall L LR D1 G e1 l D n Sg A R,
  LEv L -> LEv LR -> pf A -> prf R -> EvT A -> EvR R -> rlacksD D1 l R = true ->
  DoneQ L LR D1 G e1 D n Sg (typ_Record (row_Ext l A R)) ->
  DoneQ L LR D1 G (e_restrict e1 l) D n Sg (typ_Record R).
Proof.
  intros L LR D1 G e1 l D n Sg A R HLE HRE HpA HpR HEA HER Hlk Hq.
  destruct Hq as (s1 & D1' & n1 & S1 & T & e1' & Hst & Hsem & HN1 & Hnv & Hfr & Ht & Hg & Hl).
  set (H1 := @nil heq) in *.
  destruct (FrQ_pack_nil _ _ _ _ _ Hfr) as (Hpf & Hat & Hps & Hev & Hlv).
  assert (Hok : HOkC S1 n1 H1) by exact (Forall_nil _).
  set (U := pack T H1) in *.
  set (Lm := lnT s1 L LR U). set (LRm := lnR s1 L LR U).
  destruct (next_factsP (fun _ => True) D1 nil Sg n L LR s1 D1' n1 S1 U nil HLE HRE Hsem Hpf Hat Hev Hlv
              (GOkP_nil n) (GLiveP_nil L LR) (GPsP_nil Sg) (CIP_nil _ D1 Sg))
    as (HLo & HLro & HLEm & HREm & HLvm & _).
  pose proof (SemW_DOk _ _ _ _ _ _ _ _ _ _ _ Hsem) as Hd.
  pose proof (proj1 (proj2 Hsem)) as Hrow.
  set (K := RK k_Any (Nat.eqb l)).
  set (D1r := rupd D1' (ea (S n1)) K).
  assert (Hdr : DOk D1r (n1 + 2)).
  { split.
    - intros a Ha. exact (proj1 Hd a (fun m Hm => Ha m ltac:(lia))).
    - intros a Ha. unfold D1r. rewrite rupd_other.
      + apply (proj2 Hd). intros m Hm. apply Ha. lia.
      + intro E0. exact (Ha (S n1) ltac:(lia) E0). }
  assert (Hrowr : DrowW D1r) by exact (DrowW_rupd D1' (ea (S n1)) K Hrow (or_introl eq_refl)).
  set (S2' := rsupd (supd S1 (ea n1) A) (ea (S n1)) R).
  set (L2 := Lm `union` {{ ea n1 }}). set (LR2 := LRm `union` {{ ea (S n1) }}).
  assert (HLvA0 : LiveG evA evA L2 LRm D1' D1 (supd S1 (ea n1) A)).
  { refine (LiveG_fresh evA evA Lm LRm D1' D1' D1 S1 n1 k_Any A HLo HLvm (sat_any _ _) _ _
              (DOk_ea D1' n1 n1 Hd (le_n n1)) (fun _ _ => eq_refl) (fun _ => eq_refl)).
    - exact (proj1 HEA).
    - exact (proj2 HEA). }
  assert (HLvA : LiveG evA evA L2 LRm D1r D1 (supd S1 (ea n1) A)).
  { refine (LiveG_env evA evA L2 LRm D1' D1r D1 _ HLvA0 (fun a _ => eq_refl) _).
    intros q Hq'. unfold D1r. apply rupd_other. intro E0.
    exact (HLro q Hq' (S n1) (Nat.le_succ_diag_r n1) E0). }
  assert (HLro2 : LOld (S n1) LRm) by exact (LOld_mono n1 (S n1) LRm (Nat.le_succ_diag_r n1) HLro).
  assert (HLv2 : LiveG evA evA L2 LR2 D1r D1 S2').
  { refine (LiveG_fresh_rowv evA evA L2 LRm D1r D1 _ (S n1) R HLro2 HLvA _ (proj1 HER) (proj2 HER)).
    assert (Hdk : drk D1r (ea (S n1)) = K).
    { unfold D1r. cbn [rupd drk]. destruct (Atom.eq_dec (ea (S n1)) (ea (S n1))) as [_|C]; [ reflexivity | contradiction ]. }
    rewrite Hdk. split; [ exact (rsat_any _ _) | ].
    intros l' Hl'. cbn [rk_lacks K] in Hl'. apply Nat.eqb_eq in Hl'. subst l'. exact Hlk. }
  assert (HoL2 : LOld (n1 + 2) L2).
  { intros a Ha. apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
    - exact (old_le n1 (n1 + 2) a ltac:(lia) (HLo a Ha)).
    - apply AtomSetFacts.singleton_iff in Ha. subst a. apply old_ea. lia. }
  assert (HoLR2 : LOld (n1 + 2) LR2).
  { intros a Ha. apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
    - exact (old_le n1 (n1 + 2) a ltac:(lia) (HLro a Ha)).
    - apply AtomSetFacts.singleton_iff in Ha. subst a. apply old_ea. lia. }
  assert (Ag : forall y, y `in` Lm -> sT S2' y = sT S1 y).
  { intros y Hy. exact (supd_other S1 (ea n1) A y (HLo y Hy n1 (le_n n1))). }
  assert (AgR : forall q, q `in` LRm -> sR S2' q = sR S1 q).
  { intros q Hq'. apply (rsupd_other (supd S1 (ea n1) A) (ea (S n1)) R q).
    intro E0. exact (HLro q Hq' (S n1) (Nat.le_succ_diag_r n1) E0). }
  assert (HsubT : ftv_typ T [<=] Lm /\ frv_typ T [<=] LRm).
  { split; intros y Hy.
    - apply (ftv_lnT s1 L LR U). unfold U. rewrite ftv_pack. fsetdec.
    - apply (frv_lnR s1 L LR U). unfold U. rewrite frv_pack. fsetdec. }
  assert (HsubH : ftv_typ (heqs_ty H1) [<=] Lm /\ frv_typ (heqs_ty H1) [<=] LRm).
  { split; intros y Hy.
    - apply (ftv_lnT s1 L LR U). unfold U. rewrite ftv_pack. fsetdec.
    - apply (frv_lnR s1 L LR U). unfold U. rewrite frv_pack. fsetdec. }
  assert (ApA : forall V, ftv_typ V [<=] Lm -> frv_typ V [<=] LRm -> apT S2' V = apT S1 V).
  { intros V Hv1 Hv2. unfold apT. apply ap_typ_ext;
      [ intros a Ha; exact (Ag a (Hv1 a Ha)) | intros q Hq'; exact (AgR q (Hv2 q Hq')) ]. }
  set (T2 := typ_Record (row_Ext l (typ_Var (ea n1)) (row_Var (ea (S n1))))).
  assert (E1 : sT S2' (ea n1) = A) by exact (supd_same S1 (ea n1) A).
  assert (E2 : sR S2' (ea (S n1)) = R).
  { cbn [S2' rsupd sR]. destruct (Atom.eq_dec (ea (S n1)) (ea (S n1))) as [_|C]; [ reflexivity | contradiction ]. }
  assert (HT2 : apT S2' T2 = typ_Record (row_Ext l A R)).
  { change (apT S2' T2) with (typ_Record (row_Ext l (apT S2' (typ_Var (ea n1))) (apR S2' (row_Var (ea (S n1)))))).
    rewrite apT_Var, apR_Var, E1, E2. reflexivity. }
  assert (HpT : pf T) by exact (proj1 Hpf).
  assert (HpH : pf (heqs_ty H1)) by exact (proj2 Hpf).
  assert (HsT1 : ftv_typ T [<=] L2) by (intros y Hy; apply AtomSetFacts.union_iff; left; exact (proj1 HsubT y Hy)).
  assert (HsT2 : frv_typ T [<=] LR2) by (intros y Hy; apply AtomSetFacts.union_iff; left; exact (proj2 HsubT y Hy)).
  assert (HsU1 : ftv_typ T2 [<=] L2).
  { intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff. right. fsetdec. }
  assert (HsU2 : frv_typ T2 [<=] LR2).
  { intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff. right. fsetdec. }
  assert (HpsT : ps S2' T).
  { refine (proj1 (ps_agree S1 S2') T HpT _ (proj1 Hps)).
    intros x Hx. exact (eq_sym (Ag x (proj1 HsubT x Hx))). }
  assert (HteqU : teq (apT S2' T) (apT S2' T2)).
  { rewrite HT2, (ApA T (proj1 HsubT) (proj2 HsubT)). exact Ht. }
  destruct (unify_stepG evA evA D1 D1r S2' L2 LR2 T T2 (n1 + 2)
              Hdr Hrowr HoL2 HoLR2 (LEv_fresh n1 Lm HLEm)
              (LEv_fresh (S n1) LRm HREm) HLv2 HpT (conj I I) HsT1 HsT2 HsU1 HsU2 HpsT (conj I I) HteqU)
    as (s2 & D2 & n2 & S3 & Stu & Sem & Stt & _).
  assert (HN2 : NvS s2).
  { destruct Stt as [f0 Hf0]. exact (unify_tD_nv f0 _ T T2 _ _ _ _ Hnv (conj I I : nv_no_presence_unifier T2) (Hf0 f0 (le_n f0))). }
  pose proof (SemW_of_G _ _ _ _ _ _ _ _ _ _ _ Sem) as Sw.
  assert (SwM : SemW evA evA Lm LRm D1 S1 n1 s2 D2 n2 S3).
  { refine (SemW_weaken evA evA Lm LRm D1 S1 S2' n1 (n1 + 2) s2 D2 n2 S3 ltac:(lia) _ Ag AgR).
    refine (SemW_mono evA evA Lm L2 LRm LR2 D1 S2' (n1 + 2) s2 D2 n2 S3 _ _ Sw);
      intros y Hy; apply AtomSetFacts.union_iff; left; exact Hy. }
  assert (Hcomp : SemW evA evA L LR D1 Sg n (scomp s2 s1) D2 n2 S3).
  { exact (SemW_comp evA evA L LR Lm LRm D1 Sg n s1 D1' n1 S1 s2 D2 n2 S3 Hsem
             (limgT_lnT s1 L LR U) (limgR_lnR s1 L LR U) SwM). }
  set (V0 := typ_Record (row_Var (ea (S n1)))).
  set (V := pack V0 H1).
  assert (HsV : ftv_typ V [<=] L2 /\ frv_typ V [<=] LR2).
  { split; intros y Hy.
    - simpl in Hy. apply AtomSetFacts.union_iff. left. apply (proj1 HsubH). fsetdec.
    - simpl in Hy. apply AtomSetFacts.union_iff in Hy. apply AtomSetFacts.union_iff.
      destruct Hy as [Hy|Hy]; [ right; fsetdec | left; exact (proj2 HsubH y Hy) ]. }
  assert (HpV : pf V) by exact (conj I HpH).
  assert (HsV2 : ps S2' V).
  { split; [ exact I | ]. refine (proj1 (ps_agree S1 S2') _ HpH _ (proj2 Hps)).
    intros x Hx. exact (eq_sym (Ag x (proj1 HsubH x Hx))). }
  pose proof (SemG_ap_T S2' S3 s2 (n1 + 2) n2 L2 LR2 V (SemW_SIg _ _ _ _ _ _ _ _ _ _ _ Sw)
               (proj1 HsV) (proj2 HsV) HpV HsV2 (SemW_F _ _ _ _ _ _ _ _ _ _ _ Sw)) as (Fp & Fa & Fs).
  assert (EvV : EvT V).
  { split; intros y Hy; simpl in Hy.
    - apply (proj1 Hev). unfold U. rewrite ftv_pack. fsetdec.
    - apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy].
      + apply AtomSetFacts.singleton_iff in Hy. subst y. exact (ev_ea (S n1)).
      + apply (proj2 Hev). unfold U. rewrite frv_pack. fsetdec. }
  exists (scomp s2 s1), D2, n2, S3, (apT s2 V0), (e_restrict e1' l).
  refine (conj _ (conj Hcomp (conj (NvS_scomp _ _ HN2 HN1) (conj (nv_apT s2 V0 HN2 I) (conj _ (conj _ (conj eq_refl eq_refl))))))).
  - pose proof (Stable_below _ (Stable_and _ _ Hst Stu)) as HSt. stable_run HSt.
    destruct Hf as (X1 & X2). cbn [infer]. unfold T2, D1r, K in X2. rewrite X1, X2. reflexivity.
  - apply FrQ_pack_nil_inv.
    exact (conj Fp (conj Fa (conj Fs (conj (EvT_ap s2 V (SemW_OkS _ _ _ _ _ _ _ _ _ _ _ Sw) EvV)
              (SemW_live_ap evA evA L2 LR2 D1 S2' (n1 + 2) s2 D2 n2 S3 V Sw (proj1 HsV) (proj2 HsV)))))).
  - pose proof (SemW_factor evA evA L2 LR2 D1 S2' (n1 + 2) s2 D2 n2 S3 V0 Sw
                  ltac:(intros y Hy; simpl in Hy; exfalso; revert Hy; fsetdec)
                  ltac:(intros y Hy; simpl in Hy; apply AtomSetFacts.union_iff; right; exact Hy)) as F.
    assert (EV0 : apT S2' V0 = typ_Record R).
    { change (apT S2' V0) with (typ_Record (apR S2' (row_Var (ea (S n1))))). rewrite apR_Var, E2. reflexivity. }
    rewrite EV0 in F. apply teq_sym. exact F.
Qed.
