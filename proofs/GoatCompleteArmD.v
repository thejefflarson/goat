(* Completeness of algorithm W, stage 7.8r: the rewrite of the second row for a present
   front, at the invariant [reqD] (docs/design/phase7-proof-plan.md).

   [pkg_rewriteU] (GoatCompleteArmA.v) with [reqD DT] for [req] in the premise and
   [teqD]/[reqD] in the conclusion.  The package it returns is [PkgA] (plain): a present
   front needs no conversion through the kind environment, because [nfR] only drops absent
   entries.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatSatTeq.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteOcc.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatCompleteSide.
Require Import Goat.GoatCompleteRewriteA.
Require Import Goat.GoatSound.
Require Import Goat.GoatCompleteUnify.
Require Import Goat.GoatCompleteRewrite.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

Require Import Goat.GoatCompleteBindA.
Require Import Goat.GoatCompleteRewriteD.

Section Sorted.

Variable DT : denv.

Lemma pkg_rewriteUD : forall (D : denv) Sg R1 R2 l P T R1' n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Unit ->
  reqD DT (apR Sg R1) (apR Sg R2) -> prf R2 -> atR n R2 -> psAr Sg R2 ->
  exists P' T' R2' s0 D0 n1 S2,
    rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgA DT Sg n s0 D0 n1 S2 /\
    apT S2 P' = typ_Unit /\ pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\
    teqD DT (apT S2 T') (apT Sg T) /\ reqD DT (apR S2 R2') (apR Sg R1').
Proof.
  intros D Sg R1 R2 l P T R1' n Hd Ht Hk Hh HP Hreq HR AR PR.
  assert (HPt : teq (apT Sg P) typ_Unit) by (rewrite HP; apply teq_refl).
  destruct (rewrite_row_completeD DT Sg R1 R2 l P T R1' D n Hh HPt Hreq Hd Hk (proj1 AR) (proj2 AR))
    as (P' & T' & R2' & s0 & D0 & n1 & S2 & E & Hk0 & Hn & Hd0 & Hf1 & Hf2 & HPU & HTT & HRR & Hcv0).
  destruct (rw_shapeA DT l (side_av R1) R2 D n P' T' R2' s0 D0 n1 (proj1 Ht) E) as (_ & Hrow0 & Hnum & Hsh0).
  assert (Hsh : s0 = sid \/ exists r, r `in` frv_row R2 /\ P' = typ_Var (ea n) /\ T' = typ_Var (ea (S n)) /\
     n1 = n + 3 /\
     s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2))))).
  { destruct Hsh0 as [-> | [(r & _ & HPb & _) | H]]; [ left; reflexivity | | right; exact H ].
    exfalso. subst P'. unfold apT in HPU. cbn [ap_typ] in HPU. discriminate HPU. }
  assert (Hsx : forall x, sT s0 x = typ_Var x).
  { intros x. destruct Hsh as [-> | (r & _ & _ & _ & _ & ->)]; reflexivity. }
  assert (Ht0 : DsrtA D0 S2).
  { refine (conj Hrow0 _). intros y Hy. pose proof (nq_oldA D n y Hd (Hnum y Hy)) as Hold.
    pose proof (Hf1 y Hold) as F. rewrite (Hsx y) in F.
    exact (teq_not_recordA _ _ F (proj2 Ht y (Hnum y Hy))). }
  assert (Hpk : PkgA DT Sg n s0 D0 n1 S2).
  { refine (conj Hn (conj Hd0 (conj (DsrtA_DrowW _ _ Ht0) (conj Hk0 (conj _ (conj _ Hcv0)))))).
    - intros x Hx. rewrite (Hsx x). refine (conj I (conj _ (conj I _))).
      + split; simpl; intros y Hy; [ | fsetdec ]. apply AtomSetFacts.singleton_iff in Hy. subst.
        exact (old_le n n1 _ Hn Hx).
      + rewrite <- (Hsx x). exact (Hf1 x Hx).
    - intros q Hq. destruct Hsh as [-> | (r & Hr & HP' & HT' & Hn1 & ->)].
      + cbn [sR sid idr]. refine (conj I (conj _ (conj I _))).
        * split; simpl; intros y Hy; [ fsetdec | ]. apply AtomSetFacts.singleton_iff in Hy. subst.
          exact (old_le n n1 _ Hn Hq).
        * exact (Hf2 q Hq).
      + cbn [sR sbR]. destruct (Atom.eq_dec q r) as [->|Hne].
        * subst P'. refine (conj _ (conj _ (conj _ _))).
          -- exact (conj I (conj I I)).
          -- rewrite Hn1. apply atR_maybe_mk; [ exact (atT_var DT (n + 3) n ltac:(lia)) | exact (atT_var DT (n + 3) (S n) ltac:(lia))
                                           | exact (atR_var DT (n + 3) (n + 2) ltac:(lia)) ].
          -- exact (conj (or_introl HPU) (conj I I)).
          -- pose proof (Hf2 r Hq) as Hf. cbn [sR sbR] in Hf. rewrite dec_same in Hf. exact Hf.
        * refine (conj I (conj _ (conj I _))).
          -- split; simpl; intros y Hy; [ fsetdec | ]. apply AtomSetFacts.singleton_iff in Hy. destruct Hy.
             exact (old_le n n1 _ Hn Hq).
          -- pose proof (Hf2 q Hq) as Hf. cbn [sR sbR] in Hf. rewrite (dec_diff _ _ _ _ _ Hne) in Hf. exact Hf. }
  destruct (rw_factsA DT l (side_av R1) Sg S2 s0 D0 n n1 Hpk R2 D P' T' R2' (proj1 Ht) E HR AR PR)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  exists P', T', R2', s0, D0, n1, S2. exact (conj E (conj Hpk (conj HPU (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 (conj HTT HRR)))))))))))).
Qed.

End Sorted.
