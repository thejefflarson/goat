(* Completeness of algorithm W, stage 7.8ag: the one named hypothesis of statement A for
   cycles through optional entries (docs/design/phase7-proof-plan.md, stage 7.8ae).

   [CycleCutAll DT Sg] says: whenever [Sg] makes a type variable equal to a type it occurs
   in (up to [teqD DT]), every presence variable on a path from the variable to an
   occurrence is [Bool] under [Sg] ([occ_pres]); the same for a row variable that occurs in
   a row ([rocc_pres_row]).  That is the owner's "both absent" ruling (2026-12-05): a
   program whose held equations form a cycle through optional entries has every entry on
   the cycle absent.  It covers cycles that share an entry across lets, because it is
   stated at every binding the run makes, and the cut of a shared entry is a cut of every
   cycle through it.

   A derivation of [typing] that cuts only some entries of a cycle is a valid typing that
   is not an instance of W's result, so completeness of W needs this hypothesis.  It is a
   hypothesis of statement A about the substitution the derivation yields, not an axiom;
   it holds vacuously for a program with no such cycle.

   The wrappers read the premise of the binding leaves off it.

   Axiom- and admit-free. *)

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
Require Import Stdlib.Lists.List.

Definition CycleCutAll (DT : denv) (Sg : sub) : Prop :=
  (forall a T, a `in` ftv_typ T -> teqD DT (sT Sg a) (apT Sg T) ->
     forall p, In p (occ_pres a T) -> sT Sg p = typ_Bool) /\
  (forall r R, r `in` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
     forall p, In p (rocc_pres_row r R) -> sT Sg p = typ_Bool).

(* The cut hypothesis restricted to the pairs a unifier call can meet: the atoms and types
   below the supply [n] that satisfy the reachability predicate [RC] (the types the run
   holds, which are images of the program's original types).  [CycleCutAll] gives it for any
   [RC]. *)
Record reach : Type := Reach { rcT : nat -> typ -> Prop; rcR : nat -> row -> Prop }.

Definition CycleCutAt (DT : denv) (RC : reach) (n : nat) (Sg : sub) : Prop :=
  (forall a T, old n a -> pf T -> atT n T -> rcT RC n T -> a `in` ftv_typ T ->
     teqD DT (sT Sg a) (apT Sg T) -> forall p, In p (occ_pres a T) -> sT Sg p = typ_Bool) /\
  (forall r R, old n r -> prf R -> atR n R -> rcR RC n R -> r `in` frv_row R ->
     reqD DT (sR Sg r) (apR Sg R) -> forall p, In p (rocc_pres_row r R) -> sT Sg p = typ_Bool).

Lemma CycleCutAt_of_All : forall DT RC n Sg, CycleCutAll DT Sg -> CycleCutAt DT RC n Sg.
Proof.
  intros DT RC n Sg [H1 H2]. split.
  - intros a T _ _ _ _ Hin Heq p Hp. exact (H1 a T Hin Heq p Hp).
  - intros r R _ _ _ _ Hin Heq p Hp. exact (H2 r R Hin Heq p Hp).
Qed.

Section Wrappers.

Variable DT : denv.
Variable RC : reach.

Lemma pkg_bind_propE2_cut : forall (D : denv) Sg a T n,
  CycleCutAt DT RC n Sg ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> rcT RC n T -> psA Sg T ->
  af DT Sg T -> ldT D Sg T -> ra T -> EvT (typ_Var a) -> EvT T ->
  occ_ex a T = false -> a `in` ftv_typ T -> teqD DT (sT Sg a) (apT Sg T) ->
  exists s D' n' S2, bind_propD D a T n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2.
Proof.
  intros D Sg a T n Hc Hd Hs Hk Ha HT AT RT PT FT LT HRA Hea HeT Hex Hin Heq.
  destruct (pkg_bind_propE2 DT D Sg a T n Hd Hs Hk Ha HT AT PT FT LT HRA Hea HeT Hex
              (proj1 Hc a T Ha HT AT RT Hin Heq) Hin Heq) as (s & D' & n' & S2 & _ & E & Pk & _).
  exists s, D', n', S2. exact (conj E Pk).
Qed.

Lemma pkg_bind_rowE3_cut : forall (D : denv) Sg r R n,
  CycleCutAt DT RC n Sg ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> rcR RC n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R ->
  rocc_ex_row r R = false -> r `in` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2.
Proof.
  intros D Sg r R n Hc Hd Hs Hk Hr HR AR RR PR FR LR Hev HeR Hex Hin Hreq.
  destruct (pkg_bind_rowE3 DT D Sg r R n Hd Hs Hk Hr HR AR PR FR LR Hev HeR Hex
              (proj2 Hc r R Hr HR AR RR Hin Hreq) Hin Hreq) as (s & D' & n' & S2 & _ & E & Pk & _).
  exists s, D', n', S2. exact (conj E Pk).
Qed.

Lemma pkg_bind_rowE2E_cut : forall (D : denv) Sg r R n,
  CycleCutAt DT RC n Sg ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> rcR RC n R -> psAr Sg R -> spine_lacks D r R ->
  reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2.
Proof.
  intros D Sg r R n Hc Hd Hs Hk Hr HR AR RR PR Hsp Hreq.
  destruct (pkg_bind_rowE2E DT D Sg r R n Hd Hs Hk HR PR Hsp
              (proj2 Hc r R Hr HR AR RR (row_tail_in R r (spine_tail D r R Hsp)) Hreq) Hreq) as (s & E & Pk).
  exists s, D, n, Sg. exact (conj E Pk).
Qed.

End Wrappers.
