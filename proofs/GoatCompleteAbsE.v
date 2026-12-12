(* Completeness of algorithm W, stage 7.8an (eighth slice of the induction): the absent
   front's composite step (docs/design/phase7-proof-plan.md, stage 7.8ad).

   When the front of the first row is absent and the second row's variable [r] does not
   lack the label [l], [rewrite_row] binds [r := l^p: a; r'] with [p], [a], [r'] fresh
   ([ea n], [ea (S n)], [ea (n+2)]).  The rewrite alone does not meet the D-lacks
   invariant (the fresh tail [r'] has the kind of [r], which does not lack [l]), so the
   arm's package is that of the composite: the rewrite followed by the steps that unify the
   presences, the fields and the rests.

   [ld_absent_tail] is the fact that makes the composite meet it: the front's rest lacks
   [l] at [D] (the front is absent under [Sg] and [ldR] says so), the lack survives the
   steps, and the unified rests are [reqD], so the image of [r'] lacks [l].
   [ldaf_absent_composite] reads the invariant and the field condition of the images of the
   old atoms under the composite off the later steps' [PkgF] and two facts: the rest lacks
   [l] when the presence is read absent, and the field is [Eq] when it is.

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
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteBindN.
Require Import Stdlib.micromega.Lia.

(* The front's rest lacks the label, the steps keep it, and the rests are one row. *)
Lemma ld_absent_tail : forall (D D' : denv) s l R1 R2,
  rkres D D' (sR s) -> rlacksD D l R1 = true -> reqD D' (apR s R1) (apR s R2) ->
  rlacksD D' l (apR s R2) = true.
Proof.
  intros D D' s l R1 R2 Hr Hl Hq.
  rewrite <- (reqD_rlacksD D' (apR s R1) (apR s R2) l Hq).
  exact (rlacksD_ap D D' (sT s) (sR s) l R1 Hr Hl).
Qed.

Section Composite.

Variable DT : denv.

Lemma ldaf_absent_composite : forall D0 S2 n n3 s' D3 S4 r l,
  PkgF DT D0 S2 (n + 3) s' D3 n3 S4 ->
  (is_abs (apT S4 (sT s' (ea n))) = true -> rlacksD D3 l (sR s' (ea (n + 2))) = true) ->
  (is_abs (apT S4 (sT s' (ea n))) = true -> sat DT k_Eq (apT S4 (sT s' (ea (S n))))) ->
  ((forall x, old n x -> ldT D3 S4 (sT (scomp s' (sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n)))
                                                          (row_Var (ea (n + 2)))))) x)) /\
   (forall q, old n q -> ldR D3 S4 (sR (scomp s' (sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n)))
                                                          (row_Var (ea (n + 2)))))) q))) /\
  ((forall x, old n x -> af DT S4 (sT (scomp s' (sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n)))
                                                          (row_Var (ea (n + 2)))))) x)) /\
   (forall q, old n q -> afr DT S4 (sR (scomp s' (sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n)))
                                                          (row_Var (ea (n + 2)))))) q))).
Proof.
  intros D0 S2 n n3 s' D3 S4 r l Pk Hl Hf.
  destruct Pk as ((_ & _ & _ & Lx & Lq) & Ax & Aq & _).
  assert (Hold : forall x, old n x -> old (n + 3) x) by (intros x Hx; exact (old_le n (n + 3) x ltac:(lia) Hx)).
  assert (On : old (n + 3) (ea n)) by exact (old_ea (n + 3) n ltac:(lia)).
  assert (On1 : old (n + 3) (ea (S n))) by exact (old_ea (n + 3) (S n) ltac:(lia)).
  assert (On2 : old (n + 3) (ea (n + 2))) by exact (old_ea (n + 3) (n + 2) ltac:(lia)).
  refine (conj (conj _ _) (conj _ _)).
  - intros x Hx. exact (Lx x (Hold x Hx)).
  - intros q Hq. change (ldR D3 S4 (apR s' (sR (sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n)))
                                                    (row_Var (ea (n + 2))))) q))).
    cbn [sR sbR]. destruct (Atom.eq_dec q r) as [_|_].
    + change (ldR D3 S4 (row_Maybe l (sT s' (ea n)) (sT s' (ea (S n))) (sR s' (ea (n + 2))))).
      cbn [ldR]. exact (conj Hl (conj (Lx _ On1) (Lq _ On2))).
    + exact (Lq q (Hold q Hq)).
  - intros x Hx. exact (Ax x (Hold x Hx)).
  - intros q Hq. change (afr DT S4 (apR s' (sR (sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n)))
                                                    (row_Var (ea (n + 2))))) q))).
    cbn [sR sbR]. destruct (Atom.eq_dec q r) as [_|_].
    + change (afr DT S4 (row_Maybe l (sT s' (ea n)) (sT s' (ea (S n))) (sR s' (ea (n + 2))))).
      cbn [afr]. exact (conj Hf (conj (Ax _ On1) (Aq _ On2))).
    + exact (Aq q (Hold q Hq)).
Qed.

End Composite.
