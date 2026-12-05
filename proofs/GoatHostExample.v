(* Foreign host calls, worked (phase 6b).  A `foreign` declaration is a context
   entry at a curried arrow over the boundary types, and a program that calls
   it is typed there.  Evaluating the name steps to whatever the host hands
   back at its type (a literal, or a constant function for a function
   result), or traps; progress, preservation and soundness hold whatever it
   does (`progress_host`, `preservation_host`, `soundness_host`). *)

From Stdlib Require Import List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatDefs.
Require Import Goat.GoatSubst.
Require Import Goat.GoatMeta.
Require Import Goat.GoatSound.

(* `forward = foreign "turtle" "forward" (Number) -> Unit` *)
Definition forward_ctx (x : atom) : ctx :=
  [(x, sch_mono (typ_Arrow typ_Float typ_Unit))].

Lemma forward_host_ctx : forall x, host_ctx (forward_ctx x).
Proof.
  intros x y s Hb. destruct Hb as [E | []]. inversion E; subst.
  eexists; split; [ reflexivity | apply ht_last; exact I ].
Qed.

(* `forward(10)` has type `Unit`. *)
Example forward_call_typed : forall x,
  typing d_any (forward_ctx x) (e_app (e_fvar_f x) (e_dec 10)) typ_Unit.
Proof.
  intros x. eapply T_App.
  - apply T_Var with (s := sch_mono (typ_Arrow typ_Float typ_Unit));
      [ solve_uniq | left; reflexivity | apply inst_mono_self ].
  - apply T_Dec. solve_uniq.
Qed.

(* Evaluating the name gives the host's function: here the one that returns
   `()`.  The call then runs it, so `forward(10)` reaches `()`. *)
Example forward_call_runs : forall x,
  @hmultistep (forward_ctx x) (e_app (e_fvar_f x) (e_dec 10)) e_unit.
Proof.
  intros x.
  eapply ms_step.
  - apply st_app1. eapply st_host; [ left; reflexivity | apply ht_last; exact I | ].
    apply hr_fun, hr_unit.
  - eapply ms_step; [ apply st_beta; constructor | ].
    apply ms_refl.
Qed.

(* The host may instead trap, at any use of the name. *)
Example forward_call_may_trap : forall x,
  @htraps (forward_ctx x) (e_app (e_fvar_f x) (e_dec 10)) trap_host.
Proof.
  intros x. apply tr_app1. eapply tr_host; [ left; reflexivity | apply ht_last; exact I ].
Qed.

(* A name at a two-parameter type `(Int, Bool) -> Int` curries; the host
   returns a function that returns a function that returns an `Int`. *)
Example two_params_host_type : host_ty (typ_Arrow typ_Int (typ_Arrow typ_Bool typ_Int)).
Proof. apply ht_more; [ exact I | apply ht_last; exact I ]. Qed.

(* A function over a record is not a foreign type: only the boundary types
   cross. *)
Example record_params_are_not_host_types : forall R,
  ~ host_ty (typ_Arrow (typ_Record R) typ_Unit).
Proof. intros R H. inversion H; subst; contradiction. Qed.

(* A program that calls a foreign function is never stuck, whatever the host
   returns. *)
Example forward_call_never_stuck : forall x e',
  @hmultistep (forward_ctx x) (e_app (e_fvar_f x) (e_dec 10)) e' ->
  value e' \/ (exists e'', @hstep (forward_ctx x) e' e'')
           \/ (exists k, @htraps (forward_ctx x) e' k).
Proof.
  intros x e' Hms.
  eapply soundness_host; [ apply forward_host_ctx | apply forward_call_typed | exact Hms ].
Qed.
