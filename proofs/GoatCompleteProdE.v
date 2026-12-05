(* Completeness of algorithm W, stage 7.8u (partial): producers of the package [PkgE]
   (docs/design/phase7-proof-plan.md).

   [PkgE] (GoatCompletePkgE.v) is [PkgD] plus the facts a later step reads: the step's
   own substitution respects the kinds ([kres]/[rkres]), and the images of the old atoms
   meet the D-lacks invariant [ldT]/[ldR].  This file produces it for the steps whose
   substitution is a decision of presence variables ([bool_sub]): the normalizing route of
   a row variable ([pkg_bind_rowE2E]) is one such step, and so is the first half of the
   normalizing route of a type variable ([PkgE_bs]).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatSatTeq.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteOcc.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteBindE.
Require Import Goat.GoatCompleteBindN.
Require Import Stdlib.Lists.List.
Import ListNotations.

Section Producers.

Variable DT : denv.

(* Deciding presence variables [Bool], when the old substitution already sends them
   there: the step keeps every sort, and the images of the old atoms are variables or
   [Bool], which meet the invariant for nothing. *)
Lemma PkgE_bs : forall (D : denv) Sg n ps,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> (forall p, In p ps -> sT Sg p = typ_Bool) ->
  PkgE DT D Sg n (bool_sub ps) D n Sg.
Proof.
  intros D Sg n ps Hd Hs Hk Hps.
  refine (conj (PkgD_bs DT D Sg n ps Hd Hs Hk Hps) (conj _ (conj _ (conj _ _)))).
  - intros a. destruct (in_dec Atom.eq_dec a ps) as [Hi|Hi].
    + change (sat D (D a) (sT (bool_sub ps) a)). rewrite (bool_sub_in ps a Hi).
      pose proof (proj1 Hk a) as H. rewrite (Hps a Hi) in H. exact H.
    + change (sat D (D a) (sT (bool_sub ps) a)). rewrite (bool_sub_out ps a Hi). exact (kres_id D a).
  - intros q. rewrite (bool_sub_R ps q). exact (rkok_self D q).
  - intros x _. destruct (bool_sub_T_cases ps x) as [E|E]; rewrite E; exact I.
  - intros q _. rewrite (bool_sub_R ps q). exact I.
Qed.

(* A row variable bound to a row it is the tail of, behind entries for labels its kind
   lacks that the old substitution makes absent ([pkg_bind_rowE2]), at [PkgE]. *)
Lemma pkg_bind_rowE2E : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> prf R -> psAr Sg R -> spine_lacks D r R ->
  reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgE DT D Sg n s D' n' S2.
Proof.
  intros D Sg r R n Hd Hs Hk HR PR Hsp Hreq.
  set (ps := abs_vars (drk D r) R).
  assert (HLK : LK DT (drk D r) (apR Sg R)).
  { apply LK_rkok. exact (rkok_reqD DT _ _ _ Hreq (proj2 Hk r)). }
  assert (Hps : forall p, In p ps -> sT Sg p = typ_Bool) by exact (abs_vars_bool DT _ Sg R HLK).
  assert (Hchk : forallb (fun p => sat_b D (D p) typ_Bool) ps = true).
  { apply forallb_forall. intros p Hp. apply sat_b_iff.
    pose proof (proj1 Hk p) as H. rewrite (Hps p Hp) in H. exact H. }
  pose proof (spine_nf D Sg r ps R HR PR Hsp (spine_allabs DT Sg D r R Hsp Hreq) (incl_refl _)) as Hnf.
  exists (bool_sub ps), D, n, Sg. split.
  - unfold bind_rowD. rewrite (bind_row_tail_none D r R n (spine_tail D r R Hsp)).
    unfold bind_row_nf. fold ps. rewrite Hchk, Hnf.
    destruct (Atom.eq_dec r r) as [_|Hn]; [ reflexivity | exfalso; apply Hn; reflexivity ].
  - exact (PkgE_bs D Sg n ps Hd Hs Hk Hps).
Qed.

End Producers.
