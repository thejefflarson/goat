(* The variable leaves of the unifier as [Ptw] steps (docs/design/phase7-proof-plan.md,
   7.8bl, slice S4): a variable bound to another variable keeps the map, since the pair's
   generator term already makes the two atoms' generator terms equal; a variable bound to
   [Float] asks nothing ([hsim] of a scalar sort is [True]).  The presence atoms are none
   of these: [Pos] keeps them out of type positions. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteLeafE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.

Section Leaf.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Lemma XT_sym : forall D Sg n s D' S2 T1 T2,
  XT E DT Sd Sr D Sg n s D' S2 T1 T2 -> XT E DT Sd Sr D Sg n s D' S2 T2 T1.
Proof. intros D Sg n s D' S2 T1 T2 H ht hr PA G H1 H2 O1 O2. exact (H ht hr PA G H2 H1 O2 O1). Qed.

(* A step that binds one type atom outside [PA] to [T] and fixes every other atom. *)
Lemma Ptw_bind1 : forall D PA ht hr n Sg a T S2,
  ~ PA a -> hsim E ht hr D DT Sd Sr S2 (ht a) T -> Pos PA T ->
  (forall p, PA p -> teqD DT (sT S2 p) (sT Sg p)) ->
  Ptw E DT Sd Sr D PA PA ht ht hr hr n Sg (sbT a T) D S2.
Proof.
  intros D PA ht hr n Sg a T S2 Ha HT OT Hp. refine (conj _ (conj _ _)).
  - intros x _ Hn. cbn [sT sbT]. destruct (Atom.eq_dec x a) as [->|_]; [ exact (conj HT OT) | ].
    exact (conj (sT_refl _ _) Hn).
  - intros q _. cbn [sR sbT idr hsimR]. split; [ | exact I ].
    intros m _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
  - intros p _ Hpa. unfold PresImg. cbn [sT sbT]. destruct (Atom.eq_dec p a) as [->|_]; [ contradiction | ].
    split; [ | exact Hpa ]. right. right. exists p. exact (conj eq_refl (conj (sT_refl _ _) (Hp p Hpa))).
Qed.

Lemma pkg_sbT_var : forall (D : denv) Sg n a a',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a' -> finer_b (D a') (D a) = true ->
  teqD DT (sT Sg a) (sT Sg a') ->
  PkgF DT D Sg n (sbT a (typ_Var a')) D n Sg /\
  XT E DT Sd Sr D Sg n (sbT a (typ_Var a')) D Sg (typ_Var a) (typ_Var a').
Proof.
  intros D Sg n a a' Hd Hs Hk Ha' Hf Heq. split.
  - refine (PkgF_of_PkgE DT _ _ _ _ _ _ _ (PkgE_sbT_var DT D Sg n a a' Hd Hs Hk Ha' Hf Heq) _ _ Hs).
    + intros x _. change (af DT Sg (sT (sbT a (typ_Var a')) x)). cbn [sT sbT].
      destruct (Atom.eq_dec x a); exact I.
    + intros q _. exact I.
  - intros ht hr PA G H1 H2 O1 O2. exists ht, hr, PA. cbn [hsim Pos tok] in H1, H2, O1, O2.
    refine (Ptw_bind1 D PA ht hr n Sg a (typ_Var a') Sg O1 _ O2 (fun p _ => teqD_refl _ _)).
    cbn [hsim]. exact (sT_trans _ _ _ _ (sT_sym _ _ _ H1) H2).
Qed.

Lemma pkg_float : forall (D : denv) Sg n a,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> teqD DT (sT Sg a) typ_Float ->
  PkgF DT D Sg n (sbT a typ_Float) D n Sg /\
  (forall PA ht hr, ~ PA a -> Ptw E DT Sd Sr D PA PA ht ht hr hr n Sg (sbT a typ_Float) D Sg).
Proof.
  intros D Sg n a Hd Hs Hk Ha Heq. split.
  - refine (PkgF_of_PkgE DT _ _ _ _ _ _ _ (PkgE_float DT D Sg n a Hd Hs Hk Ha Heq) _ _ Hs).
    + intros x _. change (af DT Sg (sT (sbT a typ_Float) x)). cbn [sT sbT].
      destruct (Atom.eq_dec x a); exact I.
    + intros q _. exact I.
  - intros PA ht hr Hn. exact (Ptw_bind1 D PA ht hr n Sg a typ_Float Sg Hn I I (fun p _ => teqD_refl _ _)).
Qed.

Lemma pkg_meet : forall (D : denv) Sg n a a',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> old n a' ->
  finer_b (D a') (D a) = false -> finer_b (D a) (D a') = false ->
  teqD DT (sT Sg a) (sT Sg a') ->
  PkgF DT D Sg n (meet_float a a') D n Sg /\
  XT E DT Sd Sr D Sg n (meet_float a a') D Sg (typ_Var a) (typ_Var a').
Proof.
  intros D Sg n a a' Hd Hs Hk Ha Ha' F1 F2 Heq.
  assert (Hf : teqD DT (sT Sg a) typ_Float /\ teqD DT (sT Sg a') typ_Float).
  { destruct (finer_b_cmp _ _ F1 F2) as [[E1 E2]|[E1 E2]];
      pose proof (proj1 Hk a) as Sa; pose proof (proj1 Hk a') as Sa'; rewrite E2 in Sa; rewrite E1 in Sa'.
    - pose proof (lit_quot_floatD DT _ _ Sa' Sa (teqD_sym _ _ _ Heq)) as Hb.
      exact (conj (teqD_trans _ _ _ _ Heq Hb) Hb).
    - pose proof (lit_quot_floatD DT _ _ Sa Sa' Heq) as Ha0.
      exact (conj Ha0 (teqD_trans _ _ _ _ (teqD_sym _ _ _ Heq) Ha0)). }
  destruct Hf as [Ha0 Hb].
  destruct (pkg_float D Sg n a Hd Hs Hk Ha Ha0) as [P1 X1].
  destruct (pkg_float D Sg n a' Hd Hs Hk Ha' Hb) as [P2 X2].
  unfold meet_float. split; [ exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ P1 P2) | ].
  intros ht hr PA G _ _ O1 O2. exists ht, hr, PA.
  exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (X1 PA ht hr O1) P1 (X2 PA ht hr O2) P2).
Qed.

End Leaf.
