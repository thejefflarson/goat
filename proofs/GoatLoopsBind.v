(* The bind leaves with their cut premise read off the program's loops
   (docs/design/phase7-proof-plan.md, 7.8bf as amended by 7.8bl, slice S4):
   [cut_sim] and [rcut_sim] (GoatLoopsSim.v) in place of [CycleCutAt]. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteProdE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsCut.
Require Import Goat.GoatLoopsSim.
Require Import Stdlib.Lists.List.

Section Leaves.

Variable E : geqs.
Variable ht : atom -> gty.
Variable hr : atom -> grow.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hcut : forall P, loop_pres E P -> gevT Sd Sr P = typ_Bool.
Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Lemma pkg_bind_propE2_loops : forall (D : denv) Sg a T n G,
  gsimT (ax_live E) G (ht a) -> hsim E ht hr D DT Sd Sr Sg G T -> gok a T ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> ldT D Sg T -> ra T -> EvT (typ_Var a) -> EvT T ->
  occ_ex a T = false -> a `in` ftv_typ T -> teqD DT (sT Sg a) (apT Sg T) ->
  exists s D' n' S2, bind_propD D a T n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2.
Proof.
  intros D Sg a T n G H1 HT GT Hd Hs Hk Ha HTf AT PsT FT LT HRA Hea HeT Hex Hin Heq.
  destruct (pkg_bind_propE2 DT D Sg a T n Hd Hs Hk Ha HTf AT PsT FT LT HRA Hea HeT Hex
              (cut_sim E ht hr D DT Sd Sr Sg Hub a T G Hcut H1 HT GT) Hin Heq)
    as (s & D' & n' & S2 & _ & Eb & Pk & _).
  exists s, D', n', S2. exact (conj Eb Pk).
Qed.

Lemma pkg_bind_rowE3_loops : forall (D : denv) Sg r R n GR,
  hsimR E ht hr D DT Sd Sr Sg GR (row_Var r) -> hsimR E ht hr D DT Sd Sr Sg GR R -> rgokR r R ->
  (forall l, rk_lacks (drk D r) l = true -> rlacksD D l R = true) ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R ->
  rocc_ex_row r R = false -> r `in` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2.
Proof.
  intros D Sg r R n GR Hv HR GR' Hlk Hd Hs Hk Hr HRf AR PsR FR LR Hev HeR Hex Hin Hreq.
  destruct (pkg_bind_rowE3 DT D Sg r R n Hd Hs Hk Hr HRf AR PsR FR LR Hev HeR Hex
              (rcut_sim E ht hr D DT Sd Sr Sg Hub r R GR Hcut Hv HR GR' Hlk) Hin Hreq)
    as (s & D' & n' & S2 & _ & Eb & Pk & _).
  exists s, D', n', S2. exact (conj Eb Pk).
Qed.

Lemma pkg_bind_rowE2E_loops : forall (D : denv) Sg r R n GR,
  hsimR E ht hr D DT Sd Sr Sg GR (row_Var r) -> hsimR E ht hr D DT Sd Sr Sg GR R -> rgokR r R ->
  (forall l, rk_lacks (drk D r) l = true -> rlacksD D l R = true) ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> prf R -> psAr Sg R -> spine_lacks D r R ->
  reqD DT (sR Sg r) (apR Sg R) ->
  exists s, bind_rowD D r R n = Some (s, D, n) /\ PkgF DT D Sg n s D n Sg.
Proof.
  intros D Sg r R n GR Hv HR GR' Hlk Hd Hs Hk HRf PsR Hsp Hreq.
  exact (pkg_bind_rowE2E DT D Sg r R n Hd Hs Hk HRf PsR Hsp
           (rcut_sim E ht hr D DT Sd Sr Sg Hub r R GR Hcut Hv HR GR' Hlk) Hreq).
Qed.

End Leaves.
