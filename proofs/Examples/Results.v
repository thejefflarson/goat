(* The prelude's [tag Result = Ok(_) | Err(_)] and the functions that make and
   take apart one (ADR 0050), as the calculus types them.  The two tags have a
   parameter each, so an [Err]'s reason is its own type; [unwrap] needs that type
   to be [String].  The rule that a result may not be dropped is the checker's
   refusal of more programs and has no counterpart here. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Examples.TagGroups.
Require Import Goat.Examples.HostCalls.
Require Import Goat.Examples.Options.
Require Import Stdlib.Lists.List.
Import ListNotations.
From Stdlib Require Import Lia.

Definition result_g : gdecl := ([82; 101; 115; 117; 108; 116], [ [6]; [7] ]).

Definition result_ty (A E : typ) : typ := typ_Grp result_g (spine [A; E]).

Definition ok (e : exp) : exp := e_con result_g 0 (e_rec (fs_cons 0 e fs_nil)).
Definition err (e : exp) : exp := e_con result_g 1 (e_rec (fs_cons 0 e fs_nil)).

Lemma ok_types : forall D G e A E,
  uniq G -> typing D G e A -> typing D G (ok e) (result_ty A E).
Proof.
  intros D G e A E HG He. apply T_Con; [ simpl; lia | ].
  cbn. apply T_Record; [ | reflexivity | solve_nodup ].
  eapply FT_cons; [ exact He | apply FT_nil; assumption ].
Qed.

Lemma err_types : forall D G e A E,
  uniq G -> typing D G e E -> typing D G (err e) (result_ty A E).
Proof.
  intros D G e A E HG He. apply T_Con; [ simpl; lia | ].
  cbn. apply T_Record; [ | reflexivity | solve_nodup ].
  eapply FT_cons; [ exact He | apply FT_nil; assumption ].
Qed.

Ltac result_arms :=
  intros tg body Harm x Hx; destruct tg as [|[|tg]]; cbn in Harm;
    [ inversion Harm; subst; clear Harm
    | inversion Harm; subst; clear Harm
    | discriminate Harm ];
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec open_fields_wrt_exp_rec
         Nat.eqb tag_payload result_g gtags snd payload_ty slots_row
         slot_ty nth_error nth Nat.sub].

(* ok_or = program(option, why) do
     match option do Some(value) then Ok(value) None then Err(why) done done *)
Definition ok_or : exp :=
  e_abs (e_abs (e_match option_g (e_fvar_b 1)
    (arms_cons 0 (err (e_fvar_b 1))
      (arms_cons 1 (ok (e_proj (e_fvar_b 0) 0)) arms_nil)))).

Example ok_or_types : forall A E, lct 0 A -> lct 0 E ->
  typing d_any nil ok_or
    (typ_Arrow (option_ty A) (typ_Arrow E (result_ty A E))).
Proof.
  intros A E HA HE. unfold ok_or. apply T_Abs with (L := {}). intros o Ho.
  cbn. apply T_Abs with (L := {{o}}). intros w Hw.
  cbn [open_exp_wrt_exp open_exp_wrt_exp_rec open_arms_wrt_exp_rec
       open_fields_wrt_exp_rec ok err Nat.eqb].
  eapply T_Match with (L := {{o}} `union` {{w}}) (Ts := [A]).
  - var_at (option_ty A).
  - apply two_tags_wf. reflexivity.
  - two_arms.
    + apply err_types; [ solve_uniq | var_at E ].
    + apply ok_types; [ solve_uniq | ].
      payload_field (row_Ext 0 A row_Empty).
  - intros e0 Hd. discriminate.
Qed.

(* unwrap = program(result) do
     match result do Ok(value) then value Err(why) then trap(why) done done *)
Definition unwrap : exp :=
  e_abs (e_match result_g (e_fvar_b 0)
    (arms_cons 0 (e_proj (e_fvar_b 0) 0)
      (arms_cons 1 (diverge_with (e_proj (e_fvar_b 0) 0)) arms_nil))).

Example unwrap_types : forall A, lct 0 A ->
  typing d_any nil unwrap (typ_Arrow (result_ty A typ_String) A).
Proof.
  intros A HA. unfold unwrap. apply T_Abs with (L := {}). intros r Hr.
  cbn [open_exp_wrt_exp open_exp_wrt_exp_rec open_arms_wrt_exp_rec Nat.eqb].
  eapply T_Match with (L := {{r}}) (Ts := [A; typ_String]).
  - var_at (result_ty A typ_String).
  - apply two_tags_wf. reflexivity.
  - result_arms.
    + payload_field (row_Ext 0 A row_Empty).
    + apply typing_diverge_with; [ solve_uniq | ].
      payload_field (row_Ext 0 typ_String row_Empty).
  - intros e0 Hd. discriminate.
Qed.

(* to_option = program(result) do
     match result do Ok(value) then Some(value) Err(why) then None done done *)
Definition to_option : exp :=
  e_abs (e_match result_g (e_fvar_b 0)
    (arms_cons 0 (some (e_proj (e_fvar_b 0) 0))
      (arms_cons 1 none arms_nil))).

Example to_option_types : forall A E, lct 0 A -> lct 0 E ->
  typing d_any nil to_option (typ_Arrow (result_ty A E) (option_ty A)).
Proof.
  intros A E HA HE. unfold to_option. apply T_Abs with (L := {}). intros r Hr.
  cbn [open_exp_wrt_exp open_exp_wrt_exp_rec open_arms_wrt_exp_rec
       open_fields_wrt_exp_rec some none Nat.eqb].
  eapply T_Match with (L := {{r}}) (Ts := [A; E]).
  - var_at (result_ty A E).
  - apply two_tags_wf. reflexivity.
  - result_arms.
    + apply some_types; [ solve_uniq | ].
      payload_field (row_Ext 0 A row_Empty).
    + apply none_types. solve_uniq.
  - intros e0 Hd. discriminate.
Qed.

(* A result is not the answer inside it: [Ok(3) + 1] has no type. *)
Example result_is_not_a_number : forall T,
  ~ typing d_any nil (e_bin (ok (e_num 3)) bop_add (e_num 1)) T.
Proof.
  intros T H. destruct (bin_inv _ _ _ _ _ _ H) as [A [B [R [Ho [Hn [Hs _]]]]]].
  destruct (con_inv _ _ _ _ _ _ Ho) as [Ts [_ [_ Ha]]].
  apply teqD_Grp_inv in Ha. destruct Ha as [Z [E _]]. subst A.
  inversion Hs; subst; try discriminate.
  apply num_inv in Hn. exact Hn.
Qed.
