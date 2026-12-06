(* Completeness of algorithm W, stage 7.8as: the package that carries the cut hypothesis
   (docs/design/phase7-proof-plan.md, the ruling after 7.8aq and stage 7.8ar).

   [PkgC] is [PkgF] plus: if the old substitution cuts every cycle ([CycleCutAll]), so does
   the extension the step returns.  The hypothesis a call needs at its substitution is then
   passed to the next call by [PkgC_comp], and the obligation each producer owes is one
   lemma of the form "the extension [S2] cuts every cycle": for the steps whose extension
   is the old substitution itself ([PkgC_same]: the identity, [bool_sub], the variable
   leaves) it is immediate; for the steps that make atoms fresh it is the re-reading of the
   producer with the derivation's substitution (plan 7.8ar).

   Axiom- and admit-free. *)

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
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteLeafE.
Require Import Goat.GoatCompleteCut.

Section Cut.

Variable DT : denv.

Variable RC : reach.

Definition PkgC (D : denv) (Sg : sub) (n : nat) (s : sub) (D' : denv) (n' : nat) (S2 : sub) : Prop :=
  PkgF DT D Sg n s D' n' S2 /\ (CycleCutAt DT RC n Sg -> CycleCutAt DT RC n' S2).

Lemma PkgC_PkgF : forall D Sg n s D' n' S2, PkgC D Sg n s D' n' S2 -> PkgF DT D Sg n s D' n' S2.
Proof. intros D Sg n s D' n' S2 H. exact (proj1 H). Qed.

Lemma PkgC_comp : forall D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3,
  PkgC D0 Sg n s1 D1 n1 S2 -> PkgC D1 S2 n1 s2 D2 n2 S3 ->
  PkgC D0 Sg n (scomp s2 s1) D2 n2 S3.
Proof.
  intros D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3 [P1 C1] [P2 C2].
  exact (conj (PkgF_comp DT D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3 P1 P2) (fun H => C2 (C1 H))).
Qed.

(* A step whose extension is the old substitution. *)
Lemma PkgC_same : forall D Sg n s D', PkgF DT D Sg n s D' n Sg -> PkgC D Sg n s D' n Sg.
Proof. intros D Sg n s D' P. exact (conj P (fun H => H)). Qed.

Lemma PkgC_id : forall Sg D n, DOk D n -> DsrtA D Sg -> KR D DT Sg -> PkgC D Sg n sid D n Sg.
Proof. intros Sg D n Hd Hs Hk. exact (PkgC_same _ _ _ _ _ (PkgF_id DT Sg D n Hd Hs Hk)). Qed.

Lemma PkgC_bs : forall (D : denv) Sg n ps,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> (forall p, In p ps -> sT Sg p = typ_Bool) ->
  PkgC D Sg n (bool_sub ps) D n Sg.
Proof. intros D Sg n ps Hd Hs Hk Hps. exact (PkgC_same _ _ _ _ _ (PkgF_bs DT D Sg n ps Hd Hs Hk Hps)). Qed.

(* The variable leaves: the extension is [Sg]; the step is [PkgE] and its images are
   variables, [Float] or [Bool], so the field condition is trivial. *)
Lemma PkgC_of_triv : forall D Sg n s D',
  PkgE DT D Sg n s D' n Sg -> DsrtA D' Sg ->
  (forall x, old n x -> af DT Sg (sT s x)) -> (forall q, old n q -> afr DT Sg (sR s q)) ->
  PkgC D Sg n s D' n Sg.
Proof. intros D Sg n s D' P Hs Ax Aq. exact (PkgC_same _ _ _ _ _ (conj P (conj Ax (conj Aq Hs)))). Qed.

Lemma PkgC_sbT_var : forall (D : denv) Sg n a a',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a' -> finer_b (D a') (D a) = true ->
  teqD DT (sT Sg a) (sT Sg a') -> PkgC D Sg n (sbT a (typ_Var a')) D n Sg.
Proof.
  intros D Sg n a a' Hd Hs Hk Ha' Hf Heq.
  refine (PkgC_of_triv _ _ _ _ _ (PkgE_sbT_var DT D Sg n a a' Hd Hs Hk Ha' Hf Heq) Hs _ _).
  - intros x _. change (af DT Sg (apT (sbT a (typ_Var a')) (typ_Var x))).
    change (apT (sbT a (typ_Var a')) (typ_Var x)) with (sT (sbT a (typ_Var a')) x). cbn [sT sbT].
    destruct (Atom.eq_dec x a); exact I.
  - intros q _. change (afr DT Sg (apR (sbT a (typ_Var a')) (row_Var q))).
    change (apR (sbT a (typ_Var a')) (row_Var q)) with (sR (sbT a (typ_Var a')) q). cbn [sR sbT idr]. exact I.
Qed.

Lemma PkgC_float : forall (D : denv) Sg n a,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> teqD DT (sT Sg a) typ_Float ->
  PkgC D Sg n (sbT a typ_Float) D n Sg.
Proof.
  intros D Sg n a Hd Hs Hk Ha Heq.
  refine (PkgC_of_triv _ _ _ _ _ (PkgE_float DT D Sg n a Hd Hs Hk Ha Heq) Hs _ _).
  - intros x _. change (af DT Sg (apT (sbT a typ_Float) (typ_Var x))).
    change (apT (sbT a typ_Float) (typ_Var x)) with (sT (sbT a typ_Float) x). cbn [sT sbT].
    destruct (Atom.eq_dec x a); exact I.
  - intros q _. change (afr DT Sg (apR (sbT a typ_Float) (row_Var q))).
    change (apR (sbT a typ_Float) (row_Var q)) with (sR (sbT a typ_Float) q). cbn [sR sbT idr]. exact I.
Qed.

Lemma PkgC_meet : forall (D : denv) Sg n a a',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> old n a' ->
  finer_b (D a') (D a) = false -> finer_b (D a) (D a') = false ->
  teqD DT (sT Sg a) (sT Sg a') -> PkgC D Sg n (meet_float a a') D n Sg.
Proof.
  intros D Sg n a a' Hd Hs Hk Ha Ha' F1 F2 Heq. unfold meet_float.
  destruct (finer_b_cmp _ _ F1 F2) as [[E1 E2]|[E1 E2]];
  pose proof (proj1 Hk a) as Sa; pose proof (proj1 Hk a') as Sa'; rewrite E2 in Sa; rewrite E1 in Sa';
  [ assert (Hb : teqD DT (sT Sg a') typ_Float) by exact (lit_quot_floatD DT _ _ Sa' Sa (teqD_sym _ _ _ Heq));
    assert (Ha0 : teqD DT (sT Sg a) typ_Float) by exact (teqD_trans _ _ _ _ Heq Hb)
  | assert (Ha0 : teqD DT (sT Sg a) typ_Float) by exact (lit_quot_floatD DT _ _ Sa Sa' Heq);
    assert (Hb : teqD DT (sT Sg a') typ_Float) by exact (teqD_trans _ _ _ _ (teqD_sym _ _ _ Heq) Ha0) ];
  exact (PkgC_comp _ _ _ _ _ _ _ _ _ _ _ (PkgC_float D Sg n a Hd Hs Hk Ha Ha0) (PkgC_float D Sg n a' Hd Hs Hk Ha' Hb)).
Qed.

End Cut.
