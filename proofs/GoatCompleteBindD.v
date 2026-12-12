(* Completeness of algorithm W, stage 7.8s (partial): the binding steps of the unifier
   as it calls them, [bind_propD]/[bind_rowD] (docs/design/phase7-proof-plan.md).

   The unifier binds through [bind_propD]/[bind_rowD], which try [bind_prop]/[bind_row]
   first and the normalizing route ([bind_prop_nf]/[bind_row_nf]) when the first fails.
   [pkg_bind_propD]/[pkg_bind_rowD] are the first route: [pkg_bind_propA]/[pkg_bind_rowA]
   (GoatCompleteBindA.v) read through [bind_propD_of]/[bind_rowD_of], with the package
   also as [PkgD].  They keep every hypothesis of the plain leaves, [OccT]/[OccR] and the
   plain [teq]/[req] of the bound variable included; the second route is what retires
   them and it is not done here (see the plan).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteBindA.
Require Import Goat.GoatCompletePkgD.

Section Sorted.

Variable DT : denv.

Lemma pkg_bind_propD : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  OccT Sg T -> af DT Sg T -> na T = true -> (forall v, T <> typ_Var v) ->
  teq (sT Sg a) (apT Sg T) ->
  exists s D' n' S2, bind_propD D a T n = Some (s, D', n') /\ PkgB DT Sg n s D' n' S2 /\
    PkgD DT Sg n s D' n' S2.
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT OT FT Hna Hv Heq.
  destruct (pkg_bind_propA DT D Sg a T n Hd Hs Hk Ha HT AT PT OT FT Hna Hv Heq)
    as (s & D' & n' & S2 & E & Hp).
  exists s, D', n', S2. exact (conj (bind_propD_of _ _ _ _ _ E) (conj Hp (PkgA_PkgD DT _ _ _ _ _ _ (PkgB_PkgA _ _ _ _ _ _ _ Hp)))).
Qed.

Lemma pkg_bind_rowD : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  OccR Sg R -> afr DT Sg R -> abs_vars (drk D r) R = nil ->
  (forall q, R = row_Var q -> q <> r) -> req (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgB DT Sg n s D' n' S2 /\
    PkgD DT Sg n s D' n' S2.
Proof.
  intros D Sg r R n Hd Hs Hk Hr HR AR PR OR FR Hav Hvar Hreq.
  destruct (pkg_bind_rowA DT D Sg r R n Hd Hs Hk Hr HR AR PR OR FR Hav Hvar Hreq)
    as (s & D' & n' & S2 & E & Hp).
  exists s, D', n', S2. exact (conj (bind_rowD_of _ _ _ _ _ E) (conj Hp (PkgA_PkgD DT _ _ _ _ _ _ (PkgB_PkgA _ _ _ _ _ _ _ Hp)))).
Qed.

End Sorted.
