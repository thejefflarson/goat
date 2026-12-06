(* Completeness of algorithm W, stage 7.8bd: the bind step carries the cut hypothesis
   (docs/design/phase7-proof-plan.md, stages 7.8bb to 7.8bd).

   [PkgC_bind_propE]: [bind_prop] returns the package [PkgC] for a type variable bound to a
   type, given that the reachability predicate is closed under the step.  The closure is the
   ratified explicit hypothesis: a type (row) reachable at the extension is the image under
   the step of one reachable, before the renaming, after the binding.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatSound.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteBindE.
Require Import Goat.GoatCompleteCut.
Require Import Goat.GoatCompleteBindStep.
Require Import Goat.GoatCompletePkgC.

Section BindC.

Variable DT : denv.
Variable RC : reach.

Lemma PkgC_bind_propE : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> na T = true -> ldT D Sg T -> EvT (typ_Var a) -> EvT T ->
  (forall v, T <> typ_Var v) -> a `notin` ftv_typ T ->
  teqD DT (sT Sg a) (apT Sg T) ->
  (forall n' rho, RenN n n' rho -> RenShape rho -> sT rho a = typ_Var a ->
     (forall T'', rcT RC n' T'' ->
        exists T0, T'' = apT (scomp (sbT a (apT rho T)) rho) T0 /\
          rcT RC n (apT (sbT a T) T0) /\ pf T0 /\ atT n T0) /\
     (forall R'', rcR RC n' R'' ->
        exists R0, R'' = apR (scomp (sbT a (apT rho T)) rho) R0 /\
          rcR RC n (apR (sbT a T) R0) /\ prf R0 /\ atR n R0)) ->
  exists s D' n' S2, bind_prop D a T n = Some (s, D', n') /\ PkgC DT RC D Sg n s D' n' S2.
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT FT Hna LT Hea HeT Hv Hocc Heq Hcl.
  destruct (pkg_bind_propE DT D Sg a T n Hd Hs Hk Ha HT AT PT FT Hna LT Hea HeT Hv Hocc Heq)
    as (s & D' & n' & S2 & rho & E & Pk & Rr & Rs & Ra & Es).
  exists s, D', n', S2. refine (conj E (conj Pk _)). intros Hc.
  destruct (proj1 (proj1 Pk)) as (_ & _ & _ & _ & Hx & Hq & _).
  assert (HX : forall x, old n x -> teqD DT (sT Sg x) (apT S2 (sT s x)))
    by (intros x Hox; exact (proj2 (proj2 (proj2 (Hx x Hox))))).
  assert (HQ : forall q, old n q -> reqD DT (sR Sg q) (apR S2 (sR s q)))
    by (intros q Hoq; exact (proj2 (proj2 (proj2 (Hq q Hoq))))).
  destruct (Hcl n' rho Rr Rs Ra) as (HclT & HclR).
  pose proof (bind_shape_T DT RC n n' rho a T Rr Ra Ha HT AT Hocc) as BS.
  rewrite Es in HX, HQ.
  split.
  - intros a'' T'' _ _ _ Hrc Hin Heq2 p Hp.
    exact (cut_step_T DT RC n n' Sg S2 rho _ _ Rr Rs BS HX HQ Hc HclT a'' T'' Hrc Heq2 p Hp).
  - intros r'' R'' _ _ _ Hrc Hin Heq2 p Hp.
    exact (cut_step_R DT RC n n' Sg S2 rho _ _ Rr Rs BS HX HQ Hc HclR r'' R'' Hrc Heq2 p Hp).
Qed.

End BindC.
