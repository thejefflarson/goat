(* Completeness of algorithm W, stage 7.8af (first slice of the induction): the invariants
   a unifier step carries to the next call (docs/design/phase7-proof-plan.md).

   [PkgE] (GoatCompletePkgE.v) says a step's images of the old atoms meet the D-lacks
   invariant.  The induction's next call is on the images of the types, so it needs the
   invariant for those: [pkg_ldE_T]/[pkg_ldE_R] read [ldT]/[ldR] of [apT s T] from [ldT] of
   [T] and the step's [PkgE].  [PkgE_comp3] composes three steps, the shape of the arrow
   case, the present front and the field step of the row case.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.

Section Steps.

Variable DT : denv.

Lemma pkg_ldE_T : forall (D : denv) Sg n s D' n' S2 T,
  PkgE DT D Sg n s D' n' S2 -> pf T -> atT n T -> ldT D Sg T -> ldT D' S2 (apT s T).
Proof.
  intros D Sg n s D' n' S2 T Pk HT [A1 A2] LT.
  destruct Pk as (Pd & _ & Hrk & Lx & Lq).
  destruct Pd as (_ & _ & _ & _ & Hx & Hq & _).
  refine (proj1 (ldT_ap DT D D' Sg S2 s Hrk) T HT LT _ _).
  - intros x Hxin. destruct (Hx x (A1 x Hxin)) as (_ & _ & _ & F). exact (conj F (Lx x (A1 x Hxin))).
  - intros q Hqin. exact (Lq q (A2 q Hqin)).
Qed.

Lemma pkg_ldE_R : forall (D : denv) Sg n s D' n' S2 R,
  PkgE DT D Sg n s D' n' S2 -> prf R -> atR n R -> ldR D Sg R -> ldR D' S2 (apR s R).
Proof.
  intros D Sg n s D' n' S2 R Pk HR [A1 A2] LR.
  destruct Pk as (Pd & _ & Hrk & Lx & Lq).
  destruct Pd as (_ & _ & _ & _ & Hx & Hq & _).
  refine (proj2 (ldT_ap DT D D' Sg S2 s Hrk) R HR LR _ _).
  - intros x Hxin. destruct (Hx x (A1 x Hxin)) as (_ & _ & _ & F). exact (conj F (Lx x (A1 x Hxin))).
  - intros q Hqin. exact (Lq q (A2 q Hqin)).
Qed.

Lemma PkgE_comp3 : forall D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3 s3 D3 n3 S4,
  PkgE DT D0 Sg n s1 D1 n1 S2 -> PkgE DT D1 S2 n1 s2 D2 n2 S3 -> PkgE DT D2 S3 n2 s3 D3 n3 S4 ->
  PkgE DT D0 Sg n (scomp s3 (scomp s2 s1)) D3 n3 S4.
Proof.
  intros D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3 s3 D3 n3 S4 P1 P2 P3.
  exact (PkgE_comp DT D0 Sg n (scomp s2 s1) D2 n2 S3 s3 D3 n3 S4
           (PkgE_comp DT D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3 P1 P2) P3).
Qed.

End Steps.
