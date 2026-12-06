(* The bind leaves with their cut premise read off the program's loops
   (docs/design/phase7-proof-plan.md, 7.8bf, slice S4): [cut_of_loops] and
   [rcut_of_loops] (GoatLoopsCut.v) in place of [CycleCutAt]. *)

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

Lemma pkg_bind_propE2_loops : forall (D : denv) Sg a T n,
  gsimT (ax_live E) (ht a) (hT ht hr T) -> pok E ht hr T -> ndT T -> eok E ht hr DT Sd Sr Sg T -> gok a T ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> ldT D Sg T -> ra T -> EvT (typ_Var a) -> EvT T ->
  occ_ex a T = false -> a `in` ftv_typ T -> teqD DT (sT Sg a) (apT Sg T) ->
  exists s D' n' S2, bind_propD D a T n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2.
Proof.
  intros D Sg a T n H1 PT NT ET GT Hd Hs Hk Ha HT AT PsT FT LT HRA Hea HeT Hex Hin Heq.
  destruct (pkg_bind_propE2 DT D Sg a T n Hd Hs Hk Ha HT AT PsT FT LT HRA Hea HeT Hex
              (cut_of_loops E ht hr Hub DT Sd Sr Sg a T Hcut H1 PT NT ET GT) Hin Heq)
    as (s & D' & n' & S2 & _ & Eb & Pk & _).
  exists s, D', n', S2. exact (conj Eb Pk).
Qed.

Lemma pkg_bind_rowE3_loops : forall (D : denv) Sg r R n,
  gsimR (ax_live E) (hr r) (hR ht hr R) -> rpok E ht hr R -> ndR R -> reok E ht hr DT Sd Sr Sg R ->
  rgokR r R -> tlR r R R ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R ->
  rocc_ex_row r R = false -> r `in` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2.
Proof.
  intros D Sg r R n H1 PR NR ER GR TR Hd Hs Hk Hr HR AR PsR FR LR Hev HeR Hex Hin Hreq.
  destruct (pkg_bind_rowE3 DT D Sg r R n Hd Hs Hk Hr HR AR PsR FR LR Hev HeR Hex
              (rcut_of_loops E ht hr Hub DT Sd Sr Sg r R Hcut H1 PR NR ER GR TR) Hin Hreq)
    as (s & D' & n' & S2 & _ & Eb & Pk & _).
  exists s, D', n', S2. exact (conj Eb Pk).
Qed.

Lemma pkg_bind_rowE2E_loops : forall (D : denv) Sg r R n,
  gsimR (ax_live E) (hr r) (hR ht hr R) -> rpok E ht hr R -> ndR R -> reok E ht hr DT Sd Sr Sg R ->
  rgokR r R -> tlR r R R ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> prf R -> psAr Sg R -> spine_lacks D r R ->
  reqD DT (sR Sg r) (apR Sg R) ->
  exists s, bind_rowD D r R n = Some (s, D, n) /\ PkgF DT D Sg n s D n Sg.
Proof.
  intros D Sg r R n H1 PR NR ER GR TR Hd Hs Hk HR PsR Hsp Hreq.
  exact (pkg_bind_rowE2E DT D Sg r R n Hd Hs Hk HR PsR Hsp
           (rcut_of_loops E ht hr Hub DT Sd Sr Sg r R Hcut H1 PR NR ER GR TR) Hreq).
Qed.

End Leaves.
