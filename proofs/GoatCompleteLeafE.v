(* Completeness of algorithm W, stage 7.8ah (second slice of the induction): the variable
   leaves of the unifier at [PkgE] (docs/design/phase7-proof-plan.md).

   [unify_tD] binds one variable to another by a variable substitution ([sbT]), or both
   to [Float] when one is [Literal] and the other [Quot] ([meet_float]).  Each is a step
   whose images of the old atoms are variables or [Float], so the D-lacks invariant is
   trivial and the kind facts are the sort order.  [PkgE_sbT_var], [PkgE_float] and
   [PkgE_meet] are those steps at [PkgE] and [teqD DT]; equal variables and equal scalars
   are [PkgE_id].

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatSatTeq.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.

Section Leaves.

Variable DT : denv.

(* A [Literal] type and a [Quot] type that are one type, up to [teqD], are [Float]. *)
Lemma lit_quot_floatD : forall Ta Tb, sat DT k_Literal Ta -> sat DT k_Quot Tb ->
  teqD DT Ta Tb -> teqD DT Ta typ_Float.
Proof.
  intros Ta Tb Hl Hq H.
  destruct Ta as [ | | | | | A B | R | x | i | B | w A ]; simpl in Hl; try contradiction;
    try (destruct Hl as [E|E]; discriminate E); try discriminate Hl.
  - exfalso. exact (sat_teqD DT k_Quot Tb typ_Int (teqD_sym _ _ _ H) Hq).
  - apply teqD_refl.
  - exfalso. pose proof (sat_teqD DT k_Quot Tb (typ_Var x) (teqD_sym _ _ _ H) Hq) as H2.
    simpl in H2. destruct (DT x); try (inversion Hl; try congruence; fail); inversion H2; try congruence.
Qed.

(* One variable bound to another that is at least as fine. *)
Lemma PkgE_sbT_var : forall (D : denv) Sg n a a',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a' -> finer_b (D a') (D a) = true ->
  teqD DT (sT Sg a) (sT Sg a') ->
  PkgE DT D Sg n (sbT a (typ_Var a')) D n Sg.
Proof.
  intros D Sg n a a' Hd Hs Hk Ha' Hf Heq.
  assert (HPk : PkgD DT Sg n (sbT a (typ_Var a')) D n Sg).
  { refine (conj (le_n n) (conj Hd (conj (DsrtA_DrowW _ _ Hs) (conj Hk (conj _ (conj _ (Cov_refl Sg))))))).
    - intros x Hx. change (pf (apT (sbT a (typ_Var a')) (typ_Var x)) /\ atT n (apT (sbT a (typ_Var a')) (typ_Var x)) /\
        psA Sg (apT (sbT a (typ_Var a')) (typ_Var x)) /\
        teqD DT (sT Sg x) (apT Sg (apT (sbT a (typ_Var a')) (typ_Var x)))).
      change (apT (sbT a (typ_Var a')) (typ_Var x)) with (sT (sbT a (typ_Var a')) x). cbn [sT sbT].
      destruct (Atom.eq_dec x a) as [->|Hne].
      + exact (conj I (conj (atT_V DT n a' Ha') (conj I Heq))).
      + exact (conj I (conj (atT_V DT n x Hx) (conj I (teqD_refl _ _)))).
    - intros q Hq. change (prf (apR (sbT a (typ_Var a')) (row_Var q)) /\ atR n (apR (sbT a (typ_Var a')) (row_Var q)) /\
        psAr Sg (apR (sbT a (typ_Var a')) (row_Var q)) /\
        reqD DT (sR Sg q) (apR Sg (apR (sbT a (typ_Var a')) (row_Var q)))).
      change (apR (sbT a (typ_Var a')) (row_Var q)) with (sR (sbT a (typ_Var a')) q). cbn [sR sbT idr].
      exact (conj I (conj (atR_V DT n q Hq) (conj I (reqD_refl _ _)))). }
  refine (conj HPk (conj _ (conj _ (conj _ _)))).
  - intros b. change (sat D (D b) (apT (sbT a (typ_Var a')) (typ_Var b))).
    change (apT (sbT a (typ_Var a')) (typ_Var b)) with (sT (sbT a (typ_Var a')) b). cbn [sT sbT].
    destruct (Atom.eq_dec b a) as [->|_]; [ exact (proj1 (finer_b_iff _ _) Hf) | exact (kres_id D b) ].
  - intros q. change (rkok D (drk D q) (apR (sbT a (typ_Var a')) (row_Var q))).
    change (apR (sbT a (typ_Var a')) (row_Var q)) with (sR (sbT a (typ_Var a')) q). cbn [sR sbT idr].
    exact (rkok_self D q).
  - intros x _. change (ldT D Sg (apT (sbT a (typ_Var a')) (typ_Var x))).
    change (apT (sbT a (typ_Var a')) (typ_Var x)) with (sT (sbT a (typ_Var a')) x). cbn [sT sbT].
    destruct (Atom.eq_dec x a); exact I.
  - intros q _. change (ldR D Sg (apR (sbT a (typ_Var a')) (row_Var q))).
    change (apR (sbT a (typ_Var a')) (row_Var q)) with (sR (sbT a (typ_Var a')) q). cbn [sR sbT idr]. exact I.
Qed.

(* A variable the old substitution sends to [Float] bound to [Float]. *)
Lemma PkgE_float : forall (D : denv) Sg n a,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> teqD DT (sT Sg a) typ_Float ->
  PkgE DT D Sg n (sbT a typ_Float) D n Sg.
Proof.
  intros D Sg n a Hd Hs Hk Ha Heq.
  assert (HPk : PkgD DT Sg n (sbT a typ_Float) D n Sg).
  { refine (conj (le_n n) (conj Hd (conj (DsrtA_DrowW _ _ Hs) (conj Hk (conj _ (conj _ (Cov_refl Sg))))))).
    - intros x Hx. change (pf (apT (sbT a typ_Float) (typ_Var x)) /\ atT n (apT (sbT a typ_Float) (typ_Var x)) /\
        psA Sg (apT (sbT a typ_Float) (typ_Var x)) /\
        teqD DT (sT Sg x) (apT Sg (apT (sbT a typ_Float) (typ_Var x)))).
      change (apT (sbT a typ_Float) (typ_Var x)) with (sT (sbT a typ_Float) x). cbn [sT sbT].
      destruct (Atom.eq_dec x a) as [->|Hne].
      + refine (conj I (conj _ (conj I Heq))). split; intros y Hy; simpl in Hy; fsetdec.
      + exact (conj I (conj (atT_V DT n x Hx) (conj I (teqD_refl _ _)))).
    - intros q Hq. change (prf (apR (sbT a typ_Float) (row_Var q)) /\ atR n (apR (sbT a typ_Float) (row_Var q)) /\
        psAr Sg (apR (sbT a typ_Float) (row_Var q)) /\
        reqD DT (sR Sg q) (apR Sg (apR (sbT a typ_Float) (row_Var q)))).
      change (apR (sbT a typ_Float) (row_Var q)) with (sR (sbT a typ_Float) q). cbn [sR sbT idr].
      exact (conj I (conj (atR_V DT n q Hq) (conj I (reqD_refl _ _)))). }
  refine (conj HPk (conj _ (conj _ (conj _ _)))).
  - intros b. change (sat D (D b) (apT (sbT a typ_Float) (typ_Var b))).
    change (apT (sbT a typ_Float) (typ_Var b)) with (sT (sbT a typ_Float) b). cbn [sT sbT].
    destruct (Atom.eq_dec b a) as [_|_]; [ exact I | exact (kres_id D b) ].
  - intros q. change (rkok D (drk D q) (apR (sbT a typ_Float) (row_Var q))).
    change (apR (sbT a typ_Float) (row_Var q)) with (sR (sbT a typ_Float) q). cbn [sR sbT idr].
    exact (rkok_self D q).
  - intros x _. change (ldT D Sg (apT (sbT a typ_Float) (typ_Var x))).
    change (apT (sbT a typ_Float) (typ_Var x)) with (sT (sbT a typ_Float) x). cbn [sT sbT].
    destruct (Atom.eq_dec x a); exact I.
  - intros q _. change (ldR D Sg (apR (sbT a typ_Float) (row_Var q))).
    change (apR (sbT a typ_Float) (row_Var q)) with (sR (sbT a typ_Float) q). cbn [sR sbT idr]. exact I.
Qed.

(* Neither of two variables is the finer: one is [Literal] and the other [Quot], and the
   substitution sends both to [Float], which [meet_float] binds. *)
Lemma PkgE_meet : forall (D : denv) Sg n a a',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> old n a' ->
  finer_b (D a') (D a) = false -> finer_b (D a) (D a') = false ->
  teqD DT (sT Sg a) (sT Sg a') ->
  PkgE DT D Sg n (meet_float a a') D n Sg.
Proof.
  intros D Sg n a a' Hd Hs Hk Ha Ha' F1 F2 Heq.
  assert (Hf : teqD DT (sT Sg a) typ_Float /\ teqD DT (sT Sg a') typ_Float).
  { pose proof (proj1 Hk a) as Sa. pose proof (proj1 Hk a') as Sa'.
    destruct (finer_b_cmp _ _ F1 F2) as [[E1 E2]|[E1 E2]]; rewrite E2 in Sa; rewrite E1 in Sa'.
    - assert (Hb : teqD DT (sT Sg a') typ_Float) by exact (lit_quot_floatD _ _ Sa' Sa (teqD_sym _ _ _ Heq)).
      exact (conj (teqD_trans _ _ _ _ Heq Hb) Hb).
    - assert (Hb : teqD DT (sT Sg a) typ_Float) by exact (lit_quot_floatD _ _ Sa Sa' Heq).
      exact (conj Hb (teqD_trans _ _ _ _ (teqD_sym _ _ _ Heq) Hb)). }
  unfold meet_float.
  exact (PkgE_comp DT D Sg n (sbT a typ_Float) D n Sg (sbT a' typ_Float) D n Sg
           (PkgE_float D Sg n a Hd Hs Hk Ha (proj1 Hf)) (PkgE_float D Sg n a' Hd Hs Hk Ha' (proj2 Hf))).
Qed.

End Leaves.
