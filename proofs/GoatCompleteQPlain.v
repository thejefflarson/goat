(* Completeness of algorithm W, stage 7.9i: the monomorphic core embeds in
   [ptyping] (docs/design/phase7-proof-plan.md).

   A derivation of [rtyping] (GoatCompleteConv.v), the monomorphic core over
   record-free types, is a derivation of [ptyping] (GoatCompletePoly.v) in the
   context of monotypes: a variable is read at the scheme [sch_mono T], whose
   instance is [T] itself, and every other rule is a rule of [ptyping] with the
   same premises.  [infer_complete_core_plain], the headline over the
   monomorphic core, is therefore a corollary of [infer_complete_core_poly], and
   so of [infer_complete_Q_closed].

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatSubst.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferW.
Require Import Goat.GoatElab.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteMono.
Require Import Goat.GoatCompleteConv.
Require Import Goat.GoatCompletePlain.
Require Import Goat.GoatCompletePoly.
Require Import Goat.GoatCompleteQPoly.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma pinst_mono : forall D T, pinst D T (sch_mono T).
Proof.
  intros D T. exists typ_Var.
  refine (conj (fun a _ => eq_refl) (conj _ _)).
  - symmetry. apply rs_var.
  - intros a Ha. exfalso. unfold sch_mono in Ha. simpl in Ha. revert Ha. fsetdec.
Qed.

Theorem rtyping_ptyping : forall Gm e T, rtyping Gm e T -> ptyping d_any (mctx Gm) e T.
Proof.
  intros Gm e T H. induction H.
  - eapply P_Var; [ assumption | apply binds_mctx; eassumption | assumption | apply rq_mono | apply pinst_mono | assumption ].
  - apply P_Num; assumption.
  - apply P_Dec; assumption.
  - apply P_True; assumption.
  - apply P_False; assumption.
  - apply P_Unit; assumption.
  - apply P_Str; assumption.
  - apply P_Abs; assumption.
  - apply P_App with (T1 := T1); assumption.
  - apply P_If; assumption.
  - apply P_ToFloat with (A := A); assumption.
  - apply P_Arith with (A := A); assumption.
  - apply P_Cmp with (A := A); assumption.
  - apply P_LetMono with (T1 := T1); assumption.
Qed.

(* A monomorphic derivation of a core program, at any type, gives a run of the
   closed entry point, from some fuel on, whose result is a principal type of
   the derivation's type with each record, recursive type and tag group
   replaced by [Float]: that type is an instance of the result, under a
   substitution that respects the sorts [D] gives the result's atoms.  On a
   record-free type [psi] is the identity, so the derivation's own type is the
   instance. *)
Theorem infer_complete_core_plain : forall e T, mtyping nil e T ->
  exists D T' e' S,
    Stable (fun f => infer_closed_elab f e = Some (D, T', e')) /\ erase e' = e /\
    kres D d_any (sT S) /\ rkres D d_any (sR S) /\ teqD d_any (apT S T') (psi T) /\ rf T'.
Proof.
  intros e T H.
  exact (infer_complete_core_poly e (psi T) (rtyping_ptyping _ _ _ (mtyping_rtyping nil e T H))).
Qed.

(* The identity function at [Int -> Int]: the run's type is more general. *)
Example core_identity : exists D T' e' S,
  Stable (fun f => infer_closed_elab f (e_abs (e_fvar_b 0)) = Some (D, T', e')) /\
  erase e' = e_abs (e_fvar_b 0) /\ kres D d_any (sT S) /\ rkres D d_any (sR S) /\
  teqD d_any (apT S T') (typ_Arrow typ_Int typ_Int) /\ rf T'.
Proof.
  apply infer_complete_core_poly. apply rtyping_ptyping with (Gm := nil).
  apply R_Abs; [ exact I | exact I | ]. intros x Hx. simpl.
  apply R_Var; [ solve_uniq | left; reflexivity | exact I ].
Qed.

(* A comparison unifies its operands and only then requires the joined type to
   be [Eq]. *)
Example core_comparison : exists D T' e' S,
  Stable (fun f => infer_closed_elab f (e_abs (e_bin (e_fvar_b 0) bop_eq (e_fvar_b 0))) = Some (D, T', e')) /\
  erase e' = e_abs (e_bin (e_fvar_b 0) bop_eq (e_fvar_b 0)) /\
  kres D d_any (sT S) /\ rkres D d_any (sR S) /\
  teqD d_any (apT S T') (typ_Arrow typ_Int typ_Bool) /\ rf T'.
Proof.
  apply infer_complete_core_poly. apply rtyping_ptyping with (Gm := nil).
  apply R_Abs; [ exact I | exact I | ]. intros x Hx. simpl.
  apply R_Cmp with (A := typ_Int); [ reflexivity | simpl; auto | exact I | | ];
    (apply R_Var; [ solve_uniq | left; reflexivity | exact I ]).
Qed.
