(* Completeness of algorithm W, stage 7.10a: unifying a recursive group's members
   (docs/archive/phase7-proof-plan.md).

   W infers a group's members with their names bound to fresh variables, then
   [unify_grp] meets each member's type with its variable, one member at a
   time, and applies each step to the members that follow.  On types of the
   fragment the plain unifier [unify_t] that [unify_mem] tries first succeeds
   whenever the two types' images agree ([unify_stepQt]), so the fallback that
   puts coercions under a member's lambda is never taken and the members come
   back as they went in.

   [unify_grp_cpl] is the induction down the members.  Its state is [QS]
   (Completeness/Fragment/Kit.v) with the context along for the ride; each step is a
   [SemW] and the next member's rows are the images of the rest under it.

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
Require Import Goat.Inference.UnifySound.
Require Import Goat.Inference.Sorts.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Held.Held.
Require Import Goat.Inference.Held.Discharge.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Inference.Elaboration.Coerce.
Require Import Goat.Completeness.Conversion.Discharge.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordFree.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Unifier.Rows.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Core.Constructs.
Require Import Goat.Completeness.Conversion.Live.
Require Import Goat.Completeness.Conversion.LiveRecordFree.
Require Import Goat.Completeness.Conversion.Bounds.
Require Import Goat.Completeness.Conversion.ContextW.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Conversion.ContextRecords.
Require Import Goat.Completeness.Conversion.Done.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.Cases.
Require Import Goat.Completeness.Groups.Shape.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* The plain unifier, on two types of the fragment over live atoms whose images agree. *)
Lemma unify_stepQt : forall DT D Sg L LR T1 T2 n,
  DOk D n -> DrowW D -> LOld n L -> LOld n LR -> LEv L -> LEv LR -> LiveG evA evA L LR D DT Sg ->
  pf T1 -> pf T2 -> ftv_typ T1 [<=] L -> frv_typ T1 [<=] LR -> ftv_typ T2 [<=] L -> frv_typ T2 [<=] LR ->
  ps Sg T1 -> ps Sg T2 -> teq (apT Sg T1) (apT Sg T2) -> nv_no_presence_unifier T1 -> nv_no_presence_unifier T2 ->
  exists s D' n' S3,
    Stable (fun f => unify_t f D T1 T2 n = Some (s, D', n')) /\
    SemW evA evA L LR DT Sg n s D' n' S3 /\ NvS s.
Proof.
  intros DT D Sg L LR T1 T2 n Hd Hrow Ho Hro HLE HRE HL P1 P2 S1 Q1 S2 Q2 PS1 PS2 Heq N1 N2.
  destruct (unify_stepG evA evA DT D Sg L LR T1 T2 n Hd Hrow Ho Hro HLE HRE HL P1 P2 S1 Q1 S2 Q2 PS1 PS2 Heq)
    as (s & D' & n' & S3 & _ & Sem & [f0 Hf0] & _).
  set (S := restrG L LR Sg).
  pose proof (KR_restrG evA evA L LR D DT Sg HL) as HK.
  assert (Hagt : forall T, ftv_typ T [<=] L -> forall a, a `in` ftv_typ T -> sT S a = sT Sg a)
    by (intros T Hs a Ha; exact (restrG_in L LR Sg a (Hs a Ha))).
  assert (Hagr : forall T, frv_typ T [<=] LR -> forall q, q `in` frv_typ T -> sR S q = sR Sg q)
    by (intros T Hs q Hq; exact (restrG_rin L LR Sg q (Hs q Hq))).
  assert (Hap : forall T, ftv_typ T [<=] L -> frv_typ T [<=] LR -> apT S T = apT Sg T)
    by (intros T Hs Hq; unfold apT; apply ap_typ_ext; [ exact (Hagt T Hs) | exact (Hagr T Hq) ]).
  assert (Hps : forall T, pf T -> ftv_typ T [<=] L -> ps Sg T -> ps S T)
    by (intros T HT Hs PS; exact (proj1 (ps_agree Sg S) T HT (fun a Ha => eq_sym (Hagt T Hs a Ha)) PS)).
  rewrite <- (Hap T1 S1 Q1), <- (Hap T2 S2 Q2) in Heq.
  destruct (unify_tD_complete_full DT D S T1 T2 n Hd Hrow HK P1 P2
              (atT_sub n L LR T1 Ho Hro S1 Q1) (atT_sub n L LR T2 Ho Hro S2 Q2)
              (Hps T1 P1 S1 PS1) (Hps T2 P2 S2 PS2) Heq)
    as (s' & D'' & n'' & S3' & [f1 Hf1] & _).
  assert (Hr : (s', D'', n'') = (s, D', n')).
  { set (f := Nat.max f0 f1).
    pose proof (Hf0 f (Nat.le_max_l _ _)) as E0. pose proof (proj1 (Hf1 f (Nat.le_max_r _ _))) as E1.
    rewrite E0 in E1. injection E1 as <- <- <-. reflexivity. }
  injection Hr as <- <- <-.
  exists s', D'', n'', S3. refine (conj _ (conj (SemW_of_G _ _ _ _ _ _ _ _ _ _ _ Sem) _)).
  - exists f1. intros f Hf. exact (proj2 (Hf1 f Hf)).
  - exact (unify_tD_nv f0 _ _ _ _ _ _ _ N1 N2 (Hf0 f0 (le_n f0))).
Qed.

Lemma QS_unify_t : forall Dd Gd L LR D n Sx G X1 X2,
  QS Dd Gd L LR D n Sx G -> pf X1 -> pf X2 -> ftv_typ X1 [<=] L -> frv_typ X1 [<=] LR ->
  ftv_typ X2 [<=] L -> frv_typ X2 [<=] LR -> ps Sx X1 -> ps Sx X2 -> teq (apT Sx X1) (apT Sx X2) ->
  nv_no_presence_unifier X1 -> nv_no_presence_unifier X2 ->
  exists s D' n' S3, Stable (fun f => unify_t f D X1 X2 n = Some (s, D', n')) /\
    SemW evA evA L LR Dd Sx n s D' n' S3 /\ NvS s.
Proof.
  intros Dd Gd L LR D n Sx G X1 X2 (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & _) P1 P2 A1 B1 A2 B2 S1 S2 Heq N1 N2.
  exact (unify_stepQt Dd D Sx L LR X1 X2 n Hd Hrow Hlo Hlro HLE HRE HLv P1 P2 A1 B1 A2 B2 S1 S2 Heq N1 N2).
Qed.

Lemma teq_rec_inv : forall R R', teq (typ_Record R) (typ_Record R') -> req R R'.
Proof.
  intros R R' H. destruct (teq_Record_inv _ _ H) as (R'' & E & Hr). injection E as <-. exact Hr.
Qed.

(* The members of a group meet their slots: each step is the plain unifier's, and the members are
   unchanged. *)
Lemma unify_grp_cpl : forall fs, no_meth fs = true -> forall Dd Gd G L LR D n Sg Rx Ry,
  QS Dd Gd L LR D n Sg G -> rll (flabs fs) Rx -> rll (flabs fs) Ry ->
  pf (typ_Record Rx) -> pf (typ_Record Ry) ->
  ftv_row Rx [<=] L -> frv_row Rx [<=] LR -> ftv_row Ry [<=] L -> frv_row Ry [<=] LR ->
  ps Sg (typ_Record Rx) -> ps Sg (typ_Record Ry) ->
  req (apR Sg Rx) (apR Sg Ry) -> nv_no_presence_unifier (typ_Record Rx) -> nv_no_presence_unifier (typ_Record Ry) ->
  exists s D' n' S3, Stable (fun f => unify_grp f D fs Rx Ry n = Some (s, D', n', fs)) /\
    SemW evA evA L LR Dd Sg n s D' n' S3 /\ NvS s.
Proof.
  induction fs as [|l e rest IH|l e rest IH]; intros Hnm Dd Gd G L LR D n Sg Rx Ry HQ Hx Hy Px Py Fx Rx' Fy Ry' Sx Sy Hreq Nx Ny;
    [ | | discriminate Hnm ].
  - simpl in Hx, Hy. inversion Hx; subst. inversion Hy; subst.
    destruct HQ as (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & _).
    exists sid, D, n, Sg. refine (conj _ (conj _ NvS_sid)).
    + exists 1. intros f Hf. destruct f as [|f]; [ lia | reflexivity ].
    + exact (SemW_id evA evA L LR Dd Sg D n Hd Hrow Hlo Hlro HLv).
  - simpl in Hnm. simpl in Hx, Hy. inversion Hx; subst. inversion Hy; subst.
    simpl in Px, Py, Sx, Sy, Nx, Ny. destruct Px as [PT PR]. destruct Py as [PT0 PR0].
    destruct Sx as [ST SR]. destruct Sy as [ST0 SR0]. destruct Nx as [NT NR]. destruct Ny as [NT0 NR0].
    pose proof HQ as (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & _).
    assert (FT : ftv_typ T [<=] L) by (intros y Hz; apply Fx; simpl; apply AtomSetFacts.union_iff; left; exact Hz).
    assert (FTr : frv_typ T [<=] LR) by (intros y Hz; apply Rx'; simpl; apply AtomSetFacts.union_iff; left; exact Hz).
    assert (FT0 : ftv_typ T0 [<=] L) by (intros y Hz; apply Fy; simpl; apply AtomSetFacts.union_iff; left; exact Hz).
    assert (FT0r : frv_typ T0 [<=] LR) by (intros y Hz; apply Ry'; simpl; apply AtomSetFacts.union_iff; left; exact Hz).
    assert (FR : ftv_row R [<=] L) by (intros y Hz; apply Fx; simpl; apply AtomSetFacts.union_iff; right; exact Hz).
    assert (FRr : frv_row R [<=] LR) by (intros y Hz; apply Rx'; simpl; apply AtomSetFacts.union_iff; right; exact Hz).
    assert (FR0 : ftv_row R0 [<=] L) by (intros y Hz; apply Fy; simpl; apply AtomSetFacts.union_iff; right; exact Hz).
    assert (FR0r : frv_row R0 [<=] LR) by (intros y Hz; apply Ry'; simpl; apply AtomSetFacts.union_iff; right; exact Hz).
    rewrite !apR_Ext in Hreq.
    destruct (req_cancel l _ _ _ _ (cext_ap Sg R (rll_cext _ _ H2)) (cext_ap Sg R0 (rll_cext _ _ H3)) Hreq) as [Ht Hr'].
    destruct (QS_unify_t Dd Gd L LR D n Sg G T T0 HQ PT PT0 FT FTr FT0 FT0r ST ST0 Ht NT NT0)
      as (s1 & D1 & n1 & S3 & St1 & Sem1 & HN1).
    pose proof (QS_next Dd Gd L LR D n Sg G s1 D1 n1 S3 typ_Unit HQ Sem1 HN1 (FrQ_unit D1 Dd S3 n1)) as HQ1.
    set (L1 := lnT s1 L LR typ_Unit) in *. set (LR1 := lnR s1 L LR typ_Unit) in *.
    pose proof (FrQ_ap L LR Dd Sg n s1 D1 n1 S3 (typ_Record R) Sem1 (FR : ftv_typ (typ_Record R) [<=] L) (FRr : frv_typ (typ_Record R) [<=] LR) PR SR (EvT_sub L LR (typ_Record R) HLE HRE FR FRr)) as FX.
    pose proof (FrQ_ap L LR Dd Sg n s1 D1 n1 S3 (typ_Record R0) Sem1 (FR0 : ftv_typ (typ_Record R0) [<=] L) (FR0r : frv_typ (typ_Record R0) [<=] LR) PR0 SR0 (EvT_sub L LR (typ_Record R0) HLE HRE FR0 FR0r)) as FY.
    pose proof (ftv_apT_limg s1 L LR (typ_Record R) FR FRr) as (LX & LXr).
    pose proof (ftv_apT_limg s1 L LR (typ_Record R0) FR0 FR0r) as (LY & LYr).
    pose proof (SemW_factor evA evA L LR Dd Sg n s1 D1 n1 S3 (typ_Record R) Sem1 FR FRr) as FaX.
    pose proof (SemW_factor evA evA L LR Dd Sg n s1 D1 n1 S3 (typ_Record R0) Sem1 FR0 FR0r) as FaY.
    pose proof (teq_rec_inv _ _ (FaX : teq (typ_Record (apR Sg R)) (typ_Record (apR S3 (apR s1 R))))) as QX.
    pose proof (teq_rec_inv _ _ (FaY : teq (typ_Record (apR Sg R0)) (typ_Record (apR S3 (apR s1 R0))))) as QY.
    assert (Hreq' : req (apR S3 (apR s1 R)) (apR S3 (apR s1 R0))).
    { eapply req_trans; [ apply req_sym; exact QX | ]. eapply req_trans; [ exact Hr' | exact QY ]. }
    destruct (IH Hnm Dd Gd (apC s1 G) L1 LR1 D1 n1 S3 (apR s1 R) (apR s1 R0) HQ1 (rll_ap s1 _ _ H2) (rll_ap s1 _ _ H3)
                (proj1 FX) (proj1 FY)
                (fun y Hy => limgT_lnT s1 L LR typ_Unit y (LX y Hy)) (fun y Hy => limgR_lnR s1 L LR typ_Unit y (LXr y Hy))
                (fun y Hy => limgT_lnT s1 L LR typ_Unit y (LY y Hy)) (fun y Hy => limgR_lnR s1 L LR typ_Unit y (LYr y Hy))
                (proj1 (proj2 (proj2 FX))) (proj1 (proj2 (proj2 FY))) Hreq'
                (nv_apT s1 (typ_Record R) HN1 NR) (nv_apT s1 (typ_Record R0) HN1 NR0))
      as (s2 & D2 & n2 & S4 & St2 & Sem2 & HN2).
    exists (scomp s2 s1), D2, n2, S4. refine (conj _ (conj _ (NvS_scomp _ _ HN2 HN1))).
    + pose proof (Stable_below _ (Stable_and _ _ St1 St2)) as HSt. stable_run HSt.
      destruct Hf as (E1 & E2). cbn [unify_grp]. rewrite Nat.eqb_refl. cbn [andb]. unfold unify_mem. rewrite E1, E2. reflexivity.
    + exact (SemW_comp evA evA L LR L1 LR1 Dd Sg n s1 D1 n1 S3 s2 D2 n2 S4 Sem1 (limgT_lnT s1 L LR typ_Unit)
               (limgR_lnR s1 L LR typ_Unit) Sem2).
Qed.
