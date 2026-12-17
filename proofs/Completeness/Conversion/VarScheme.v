(* Completeness of algorithm W, stage 7.8g: a variable at a scheme on [SemC]
   (docs/archive/phase7-proof-plan.md).

   [var_sch_doneT]: the run of a variable bound to a scheme the algorithm
   generalized ([SchIT_inst] and [fsub]) ends in a step [SemC]
   (Completeness/Conversion/ContextW.v) to the derivation's side.  [SemC_ext] extends a step by
   the sorts of the atoms the run adds.  Completeness/Conversion/VarFragment.v reads it.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.Sorts.
Require Import Goat.Inference.Generalize.
Require Import Goat.Inference.UnifySound.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Held.Held.
Require Import Goat.Inference.Held.Instance.
Require Import Goat.Inference.Sound.
Require Import Goat.Inference.Held.Discharge.
Require Import Goat.Inference.HeldSound.
Require Import Goat.Inference.Elaboration.Coerce.
Require Import Goat.Inference.Elaboration.Close.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordFree.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Unifier.Sorts.
Require Import Goat.Completeness.Core.InstanceOrder.
Require Import Goat.Completeness.Core.Generalization.
Require Import Goat.Completeness.Core.GenMono.
Require Import Goat.Completeness.Core.GenMonoLet.
Require Import Goat.Completeness.Core.NormalForm.
Require Import Goat.Completeness.Unifier.RowKinds.
Require Import Goat.Completeness.Conversion.Representatives.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Conversion.Live.
Require Import Goat.Completeness.Conversion.LiveRecordFree.
Require Import Goat.Completeness.Conversion.Bounds.
Require Import Goat.Completeness.Conversion.Schemes.
Require Import Goat.Completeness.Conversion.GenMono.
Require Import Goat.Completeness.Conversion.Context.
Require Import Goat.Completeness.Conversion.ContextW.
Require Import Goat.Completeness.Core.Constructs.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* A step that leaves the substitution alone on the live atoms, to an
   environment that agrees with the old one there. *)
Lemma SemC_ext : forall L (DT : denv) Sg n n1 (D D1 : denv) S2, DrowW D1 -> DOk D1 n1 -> n <= n1 -> LOld n L ->
  (forall a, a `in` L -> D1 a = D a) -> (forall a, a `in` L -> sT S2 a = sT Sg a) ->
  Live PEv L D DT Sg -> SemC L DT Sg n sid D1 n1 S2.
Proof.
  intros L DT Sg n n1 D D1 S2 Hr Hd Hl Ho Hag Hsg HL.
  assert (HL2 : Live PEv L D1 DT S2).
  { intros a Ha. rewrite (Hag a Ha), (Hsg a Ha). exact (HL a Ha). }
  pose proof (LvE_of_Live _ _ _ _ HL2) as HG.
  assert (HT : limgT sid L {} [<=] L) by (intros y Hy; apply (limg_sid L); apply limgT_nil; exact Hy).
  assert (HR : limgR sid L {} [<=] {}).
  { apply limgR_rf. intros x _. cbn [sT sid idt]. exact I. }
  refine (conj (conj Hd (conj Hr (conj (LiveG_mono _ _ _ _ _ _ _ _ _ HT HR HG) (conj _ (conj _ (conj _ OkS_id))))))
            (conj _ _)).
  - refine (conj Hl (conj _ _)).
    + intros x Hx. cbn [sT sid idt]. exact (conj I (conj (atT_V DT n1 x (old_le n n1 x Hl (Ho x Hx))) I)).
    + intros q Hq. exfalso. exact (nil_in q Hq).
  - intros x Hx. cbn [sid sT idt]. change (teq (sT Sg x) (sT S2 x)). rewrite (Hsg x Hx). apply teq_refl.
  - intros q Hq. exfalso. exact (nil_in q Hq).
  - intros x _. cbn [sT sid idt]. exact I.
  - eapply Live_mono; [ exact (limg_sid L) | exact HL2 ].
Qed.

(* ---- a variable bound to a scheme ---- *)

(* A variable the algorithm's context binds to a scheme, which the derivation's
   scheme is compared with: the algorithm instantiates at fresh atoms, and the
   extension sends those to the derivation's instance. *)
Lemma var_sch_doneT : forall L Dd D G n Sg x sd sc T,
  DOk D n -> DrowW D -> LOld n L -> LEv L -> Live PEv L D Dd Sg -> GOk n G -> GLive L G ->
  lookup x G = Some sc -> SchIT PEv Dd Sg sd sc -> instP Dd T sd ->
  DoneW L Dd G (e_fvar_f x) D n Sg T.
Proof.
  intros L Dd D G n Sg x sd sc T Hd Hrow HLo HLE HLv HG HGL Hlk Hsch Hi.
  pose proof (GOk_lookup n G x sc HG Hlk) as Hso.
  pose proof Hso as (Hw & Hrq & Hrf & Hold).
  pose proof (GLive_lookup L G x sc HGL Hlk) as Hfl.
  destruct (SchIT_inst PEv Dd Sg sd sc T Hsch Hi) as (T' & Hi2 & HteqT).
  destruct Hi2 as (st & sr & t1 & t2 & t3 & t4 & t5 & t6 & t7 & t8).
  cbn [apS s_tq s_rq s_sk s_rk s_body] in t1, t2, t3, t4, t5, t7, t8.
  set (lq := AtomSetImpl.elements (s_tq sc)) in *.
  set (S2 := fsub Sg n lq st).
  set (T0 := apT (inst_sub sc n) (s_body sc)).
  set (D1 := inst_den D sc n).
  set (n1 := n + length lq + length (AtomSetImpl.elements (s_rq sc))).
  assert (Hinst : instantiate D sc n = (T0, D1, n1)) by reflexivity.
  destruct (instantiate_sound D sc n T0 D1 n1 Hinst Hw Hd) as (_ & HE0 & Hd1 & _).
  assert (Hlr : AtomSetImpl.elements (s_rq sc) = nil)
    by (apply elements_none; intros q Hq; apply Hrq in Hq; revert Hq; fsetdec).
  assert (Hn1 : n1 = n + length lq) by (unfold n1; rewrite Hlr; simpl; lia).
  assert (Hrow1 : DrowW D1) by (intros r; unfold D1, inst_den; cbn [drk]; rewrite Hlr; simpl; exact (Hrow r)).
  assert (HoldD : forall b, old n b -> forall a, In a lq -> b <> ea (n + idx a lq)).
  { intros b Hb a Ha E. exact (Hb (n + idx a lq) (Nat.le_add_r n (idx a lq)) E). }
  assert (F2 : forall b, old n b -> sT S2 b = sT Sg b)
    by (intros b Hb; exact (fsub_out Sg n lq st b (HoldD b Hb))).
  assert (HD1o : forall b, old n b -> D1 b = D b)
    by (intros b Hb; exact (inst_den_out_constructs D sc n b (HoldD b Hb))).
  assert (Hbody : forall y, y `in` ftv_typ T0 ->
            (exists a, In a lq /\ y = ea (n + idx a lq)) \/ y `in` ftv_sch sc).
  { intros y Hy. unfold T0 in Hy. destruct (ftv_ap_rf (inst_sub sc n) _ y Hrf Hy) as (b & Hb & Hyb).
    destruct (in_dec_set b (s_tq sc)) as [Hq|Hq].
    - left. exists b. split; [ apply In_elements; exact Hq | ].
      cbn [inst_sub sT] in Hyb. destruct (in_dec Atom.eq_dec b (AtomSetImpl.elements (s_tq sc))) as [Hin|Hin].
      + simpl in Hyb. apply AtomSetFacts.singleton_iff in Hyb. exact (eq_sym Hyb).
      + exfalso. apply Hin. apply In_elements. exact Hq.
    - right. cbn [inst_sub sT] in Hyb. destruct (in_dec Atom.eq_dec b (AtomSetImpl.elements (s_tq sc))) as [Hin|Hin].
      + exfalso. apply Hq. apply In_elements. exact Hin.
      + simpl in Hyb. apply AtomSetFacts.singleton_iff in Hyb. subst y.
        unfold ftv_sch. apply AtomSetFacts.diff_iff. split; assumption. }
  assert (P4 : apT S2 T0 = T').
  { unfold T0. rewrite apT_comp. rewrite t3.
    change (ap_typ st sr (apT (sfix (s_tq sc) Sg) (s_body sc)))
      with (apT (Sub st sr) (apT (sfix (s_tq sc) Sg) (s_body sc))).
    rewrite apT_comp. apply apT_agree; [ exact Hrf | ].
    intros b Hb.
    change (sT (scomp S2 (inst_sub sc n)) b) with (apT S2 (sT (inst_sub sc n) b)).
    change (sT (scomp (Sub st sr) (sfix (s_tq sc) Sg)) b) with (apT (Sub st sr) (sT (sfix (s_tq sc) Sg) b)).
    destruct (in_dec_set b (s_tq sc)) as [Hq|Hq].
    - rewrite sfix_in by exact Hq.
      assert (Hin : In b lq) by (apply In_elements; exact Hq).
      assert (Hr : sT (inst_sub sc n) b = typ_Var (ea (n + idx b lq))).
      { cbn [inst_sub sT]. destruct (in_dec Atom.eq_dec b (AtomSetImpl.elements (s_tq sc))) as [H|H];
          [ reflexivity | contradiction ]. }
      rewrite Hr. change (sT S2 (ea (n + idx b lq)) = st b). exact (fsub_at Sg n lq st b Hin).
    - rewrite sfix_out by exact Hq.
      assert (Hbf : b `in` ftv_sch sc) by (unfold ftv_sch; apply AtomSetFacts.diff_iff; split; assumption).
      assert (Hr : sT (inst_sub sc n) b = typ_Var b).
      { cbn [inst_sub sT]. destruct (in_dec Atom.eq_dec b (AtomSetImpl.elements (s_tq sc))) as [H|H];
          [ exfalso; apply Hq; apply In_elements; exact H | reflexivity ]. }
      rewrite Hr. change (sT S2 b = apT (Sub st sr) (sT Sg b)).
      rewrite (F2 b (Hold b Hbf)).
      pose proof (HLv b (Hfl b Hbf)) as [_ [HEb HRb]].
      assert (Hag : apT (Sub st sr) (sT Sg b) = apT sid (sT Sg b)).
      { apply apT_agree; [ exact HRb | ]. intros c Hc. cbn [sT sid idt]. apply t1. intro Hcq.
        exact (ev_od c (proj1 HEb c Hc) ((proj1 Hw) c Hcq)). }
      rewrite Hag. rewrite apT_sid. reflexivity. }
  assert (HrfT0 : rf T0).
  { unfold T0. apply rf_ap; [ exact Hrf | ]. intros b _. cbn [inst_sub sT].
    destruct (in_dec Atom.eq_dec b (AtomSetImpl.elements (s_tq sc))); exact I. }
  assert (HTo : TOk n1 T0).
  { split; [ exact HrfT0 | ]. intros y Hy. destruct (Hbody y Hy) as [(a & Ha & ->)|Hf].
    - intros m Hm E. apply ea_inj in E. pose proof (idx_lt a lq Ha). lia.
    - exact (old_le n n1 y ltac:(lia) (Hold y Hf)). }
  exists sid, D1, n1, S2, T0, (e_fvar_f x).
  refine (conj _ (conj _ (conj HTo (conj HE0 (conj _ (conj _ (conj eq_refl eq_refl))))))).
  - exists 1. intros f Hf. destruct f as [|f]; [ lia | ].
    cbn [infer]. rewrite Hlk. rewrite Hinst. rewrite (rh_rf _ _ _ HrfT0). reflexivity.
  - refine (SemC_ext L Dd Sg n n1 D D1 S2 Hrow1 Hd1 ltac:(lia) HLo _ _ HLv).
    + intros a Ha. exact (HD1o a (HLo a Ha)).
    + intros a Ha. exact (F2 a (HLo a Ha)).
  - intros y Hy. destruct (Hbody y Hy) as [(a & Ha & ->)|Hf].
    + assert (Haq : a `in` s_tq sc) by (apply In_elements; exact Ha).
      change (sat Dd (D1 (ea (n + idx a lq))) (sT S2 (ea (n + idx a lq))) /\ PEv (sT S2 (ea (n + idx a lq)))).
      assert (E1 : D1 (ea (n + idx a lq)) = s_sk sc a) by exact (inst_den_at_constructs D sc n a Ha).
      assert (E2 : sT S2 (ea (n + idx a lq)) = st a) by exact (fsub_at Sg n lq st a Ha).
      rewrite E1, E2.
      exact (conj (t4 a Haq) (t7 a Haq)).
    + pose proof (Hfl y Hf) as HyL.
      change (sat Dd (D1 y) (sT S2 y) /\ PEv (sT S2 y)).
      rewrite (HD1o y (HLo y HyL)). rewrite (F2 y (HLo y HyL)). exact (HLv y HyL).
  - rewrite P4. apply teq_sym. exact HteqT.
Qed.
