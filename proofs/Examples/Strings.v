(* String building, worked.  `join_text = foreign "text" "join_text" (String,
   String) -> String` and `byte_slice = foreign "text" "byte_slice" (String,
   Int, Int) -> String` are context entries at curried arrows over the boundary
   types, the same shape as any other `foreign` declaration (HostCalls.v), so
   no rule is new: a call is typed by `T_App` over `T_Var`, and evaluating the
   name steps by `st_host` to whatever the host hands back, or traps by
   `tr_host`.  The compiler implements both itself; the calculus does not
   need to know, because every outcome a slice can have (a new string, or a
   trap for a bad range) is an outcome the host rule already allows.

   `+` has no case for strings: `String` satisfies no number sort, so `a + b`
   on texts is rejected, and the checker's hint points at `join_text`. *)

From Stdlib Require Import List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.Sound.
Require Import Goat.Syntax.Denotation.Denotation.

Definition join_text_ty : typ := typ_Arrow typ_String (typ_Arrow typ_String typ_String).

Definition byte_slice_ty : typ :=
  typ_Arrow typ_String (typ_Arrow typ_Int (typ_Arrow typ_Int typ_String)).

Definition text_ctx (j b : atom) : ctx :=
  [(j, sch_mono join_text_ty); (b, sch_mono byte_slice_ty)].

Lemma join_text_host : host_ty join_text_ty.
Proof. apply ht_more; [ exact I | apply ht_last; exact I ]. Qed.

Lemma byte_slice_host : host_ty byte_slice_ty.
Proof.
  apply ht_more; [ exact I | ].
  apply ht_more; [ exact I | ].
  apply ht_last; exact I.
Qed.

Lemma text_host_ctx : forall j b, host_ctx (text_ctx j b).
Proof.
  intros j b y s Hb. cbn in Hb.
  destruct Hb as [E | [E | []]]; inversion E; subst;
    (left; eexists; split; [ reflexivity | ]).
  - exact join_text_host.
  - exact byte_slice_host.
Qed.

(* `join_text("a", "b")` has type `String`. *)
Example join_text_typed : forall j b p q,
  uniq (text_ctx j b) ->
  typing d_any (text_ctx j b)
    (e_app (e_app (e_fvar_f j) (e_str p)) (e_str q)) typ_String.
Proof.
  intros j b p q Hu.
  eapply T_App.
  - eapply T_App.
    + apply T_Var with (s := sch_mono join_text_ty);
        [ exact Hu | cbn; auto | apply inst_mono_self ].
    + apply T_Str. exact Hu.
  - apply T_Str. exact Hu.
Qed.

(* `byte_slice("hello", 1, 3)` has type `String`: the positions are `Int`s. *)
Example byte_slice_typed : forall j b p,
  uniq (text_ctx j b) ->
  typing d_any (text_ctx j b)
    (e_app (e_app (e_app (e_fvar_f b) (e_str p)) (e_num 1)) (e_num 3)) typ_String.
Proof.
  intros j b p Hu.
  eapply T_App.
  - eapply T_App.
    + eapply T_App.
      * apply T_Var with (s := sch_mono byte_slice_ty);
          [ exact Hu | cbn; auto | apply inst_mono_self ].
      * apply T_Str. exact Hu.
    + apply T_Num; [ exact Hu | exact I ].
  - apply T_Num; [ exact Hu | exact I ].
Qed.

(* A call to either is never stuck, whatever the host answers: a string or a
   trap (a range outside the text, or one that cuts a character). *)
Example join_text_never_stuck : forall j b p q e',
  uniq (text_ctx j b) ->
  @hmultistep (text_ctx j b)
    (e_app (e_app (e_fvar_f j) (e_str p)) (e_str q)) e' ->
  value e' \/ (exists e'', @hstep (text_ctx j b) e' e'')
           \/ (exists k, @htraps (text_ctx j b) e' k).
Proof.
  intros j b p q e' Hu Hms.
  eapply soundness_host; [ apply text_host_ctx | apply join_text_typed; exact Hu | exact Hms ].
Qed.

Example byte_slice_never_stuck : forall j b p e',
  uniq (text_ctx j b) ->
  @hmultistep (text_ctx j b)
    (e_app (e_app (e_app (e_fvar_f b) (e_str p)) (e_num 1)) (e_num 3)) e' ->
  value e' \/ (exists e'', @hstep (text_ctx j b) e' e'')
           \/ (exists k, @htraps (text_ctx j b) e' k).
Proof.
  intros j b p e' Hu Hms.
  eapply soundness_host; [ apply text_host_ctx | apply byte_slice_typed; exact Hu | exact Hms ].
Qed.

(* The host may trap at either name: a slice outside the text stops the
   program rather than getting stuck. *)
Example byte_slice_may_trap : forall j b p,
  @htraps (text_ctx j b)
    (e_app (e_app (e_app (e_fvar_f b) (e_str p)) (e_num 1)) (e_num 3)) trap_host.
Proof.
  intros j b p. apply tr_app1. apply tr_app1. apply tr_app1.
  eapply tr_host; [ right; left; reflexivity | exact byte_slice_host ].
Qed.

(* A string is no number, so `+` does not join texts: the sort `Numeric` that
   `+` demands is not satisfied at `String`. *)
Lemma a_string_is_no_number : forall D, ~ sat D k_Numeric typ_String.
Proof. intros D H. simpl in H. discriminate H || (destruct H; discriminate). Qed.
