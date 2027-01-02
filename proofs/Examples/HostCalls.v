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
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Syntax.Denotation.Denotation.

(* `forward = foreign "turtle" "forward" (Number) -> Unit` *)
Definition forward_ctx (x : atom) : ctx :=
  [(x, sch_mono (typ_Arrow typ_Float typ_Unit))].

Lemma forward_host_ctx : forall x, host_ctx (forward_ctx x).
Proof.
  intros x y s Hb. destruct Hb as [E | []]. inversion E; subst.
  left. eexists; split; [ reflexivity | apply ht_last; exact I ].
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

(* A foreign type, worked.  `image = foreign type "canvas" "image"` names a type
   the host owns; the calculus models it as a tag group of one tag with no
   slots, which no program names.  `load_image = foreign "canvas" "load_image"
   (String) -> image` is a context entry at an arrow into it, and the host's
   answer is that one tag. *)
Definition image_group_host_calls : gdecl := ([1; 2; 3], [nil]).

Definition image_ty : typ := typ_Grp image_group_host_calls typ_Unit.

Definition load_ctx (x : atom) : ctx :=
  [(x, sch_mono (typ_Arrow typ_String image_ty))].

Lemma image_is_foreign : foreign_group image_group_host_calls.
Proof. reflexivity. Qed.

Lemma load_host_ctx : forall x, host_ctx (load_ctx x).
Proof.
  intros x y s Hb. destruct Hb as [E | []]. inversion E; subst.
  left. eexists; split; [ reflexivity | apply ht_last; [ exact I | exact image_is_foreign ] ].
Qed.

Example load_call_typed : forall x q,
  typing d_any (load_ctx x) (e_app (e_fvar_f x) (e_str q)) image_ty.
Proof.
  intros x q. eapply T_App.
  - apply T_Var with (s := sch_mono (typ_Arrow typ_String image_ty));
      [ solve_uniq | left; reflexivity | apply inst_mono_self ].
  - apply T_Str. solve_uniq.
Qed.

Example load_call_runs : forall x q,
  @hmultistep (load_ctx x) (e_app (e_fvar_f x) (e_str q)) (e_con image_group_host_calls 0 e_unit).
Proof.
  intros x q.
  eapply ms_step.
  - apply st_app1. eapply st_host;
      [ left; reflexivity | apply ht_last; [ exact I | exact image_is_foreign ] | ].
    apply hr_fun. exact (hr_foreign _ image_is_foreign).
  - eapply ms_step; [ apply st_beta; constructor | ].
    apply ms_refl.
Qed.

(* A handle is no number: nothing makes `image` the same type as `Int`. *)
Example a_handle_is_not_an_int : image_ty <> typ_Int.
Proof. discriminate. Qed.

(* Two foreign types are two groups, so a handle of one is no handle of the
   other. *)
Example two_foreign_types_differ :
  typ_Grp image_group_host_calls typ_Unit <> typ_Grp ([4; 5], [nil]) typ_Unit.
Proof. intros H. inversion H. Qed.

(* Handles are comparable.  A foreign group's one tag has no slots, so the
   spine adds nothing to [Eq] and the group satisfies it at no parameters;
   `==` and `!=` between two handles of one foreign type are therefore typed at
   Bool, and the host's answer to each call is the same tag, which compares
   equal.  Nothing else about a handle is available: it satisfies no number
   sort ([sat] below) and a handle of another type is a different group. *)
Lemma foreign_group_eq : forall D w,
  foreign_group w -> sat D k_Eq (typ_Grp w typ_Unit).
Proof. intros D w _. exact I. Qed.

Lemma foreign_group_no_number : forall D w,
  ~ sat D k_Numeric (typ_Grp w typ_Unit).
Proof. intros D w H. exact H. Qed.

Lemma foreign_group_no_order : forall D w,
  ~ sat D k_Literal (typ_Grp w typ_Unit).
Proof. intros D w H. exact H. Qed.

Example two_handles_compare : forall x q r o,
  kind o = k_cmp ->
  typing d_any (load_ctx x)
    (e_bin (e_app (e_fvar_f x) (e_str q)) o (e_app (e_fvar_f x) (e_str r)))
    typ_Bool.
Proof.
  intros x q r o Hk.
  eapply T_Bin; [ apply load_call_typed | apply load_call_typed | ].
  apply sig_cmp; [ exact Hk | apply foreign_group_eq; exact image_is_foreign ].
Qed.

Example two_handles_compare_never_stuck : forall x q r o e',
  kind o = k_cmp ->
  @hmultistep (load_ctx x)
    (e_bin (e_app (e_fvar_f x) (e_str q)) o (e_app (e_fvar_f x) (e_str r))) e' ->
  value e' \/ (exists e'', @hstep (load_ctx x) e' e'')
           \/ (exists k, @htraps (load_ctx x) e' k).
Proof.
  intros x q r o e' Hk Hms.
  eapply soundness_host; [ apply load_host_ctx | | exact Hms ].
  apply two_handles_compare; exact Hk.
Qed.

Example load_call_never_stuck : forall x q e',
  @hmultistep (load_ctx x) (e_app (e_fvar_f x) (e_str q)) e' ->
  value e' \/ (exists e'', @hstep (load_ctx x) e' e'')
           \/ (exists k, @htraps (load_ctx x) e' k).
Proof.
  intros x q e' Hms.
  eapply soundness_host; [ apply load_host_ctx | apply load_call_typed | exact Hms ].
Qed.

(* The write builtins are host names.  The checker types `write_text` at
   `(String) -> Unit`, `write_number` at `(Float) -> Unit`, `write_whole` at
   `(Int) -> Unit` and `end_line` at `(Unit) -> Unit`; each is a boundary
   arrow, so a context entry of that type is a `foreign` declaration and the
   host's answer is `()` or a trap. *)
Definition builtin_ctx (a b c d : atom) : ctx :=
  [(a, sch_mono (typ_Arrow typ_String typ_Unit));
   (b, sch_mono (typ_Arrow typ_Float typ_Unit));
   (c, sch_mono (typ_Arrow typ_Int typ_Unit));
   (d, sch_mono (typ_Arrow typ_Unit typ_Unit))].

Lemma builtin_host_ctx : forall a b c d, host_ctx (builtin_ctx a b c d).
Proof.
  intros a b c d y s Hb. cbn in Hb.
  destruct Hb as [E | [E | [E | [E | []]]]]; inversion E; subst;
    (left; eexists; split; [ reflexivity | apply ht_last; exact I ]).
Qed.

Example write_then_end_line_typed : forall a b c d q,
  uniq (builtin_ctx a b c d) ->
  typing d_any (builtin_ctx a b c d)
    (e_app (e_fvar_f d) (e_app (e_fvar_f a) (e_str q))) typ_Unit.
Proof.
  intros a b c d q Hu.
  eapply T_App.
  - apply T_Var with (s := sch_mono (typ_Arrow typ_Unit typ_Unit));
      [ exact Hu | cbn; auto 10 | apply inst_mono_self ].
  - eapply T_App.
    + apply T_Var with (s := sch_mono (typ_Arrow typ_String typ_Unit));
        [ exact Hu | cbn; auto 10 | apply inst_mono_self ].
    + apply T_Str. exact Hu.
Qed.

(* `trap` is a term of every type that never returns ([diverge]): the checker's
   `trap` and the `Trap` that lowering writes into a failable destructure are
   typed at whatever type the context wants. *)
Example trap_in_a_branch : forall G,
  uniq G -> typing d_any G (e_ite e_true diverge (e_num 1)) typ_Int.
Proof.
  intros G HG. apply T_If.
  - apply T_True. exact HG.
  - apply typing_diverge. exact HG.
  - apply T_Num; [ exact HG | exact I ].
Qed.

(* A [trap] whose message the program computes: the same loop as a function of
   [String], applied to the message, so the message is typed (ADR 0023). *)
Definition diverge_with (message : exp) : exp :=
  e_app
    (e_letrec (fs_cons 0 (e_abs (e_app (e_proj (e_fvar_b 1) 0) (e_fvar_b 0))) fs_nil)
              (e_proj (e_fvar_b 0) 0))
    message.

Lemma typing_diverge_with : forall D G message T,
  uniq G -> typing D G message typ_String -> typing D G (diverge_with message) T.
Proof.
  intros D G message T HG Hm. unfold diverge_with.
  eapply T_App; [ | exact Hm ].
  set (R := row_Ext 0 (typ_Arrow typ_String T) row_Empty).
  apply T_Letrec with (L := dom G) (R := R) (k := fun _ => k_Any) (rk := rk_triv).
  - repeat constructor. intros H. simpl in H. contradiction.
  - intros p Hp.
    unfold open_fields_wrt_exp. cbn [open_fields_wrt_exp_rec open_exp_wrt_exp_rec].
    eapply FT_cons; [ | apply FT_nil; solve_uniq ].
    apply T_Abs with (L := dom G `union` {{p}}). intros x Hx.
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
    eapply T_App.
    + eapply T_Proj.
      apply T_Var with (s := sch_mono (typ_Record R));
        [ solve_uniq | apply binds_cons_3; apply binds_cons_2; reflexivity
        | apply inst_mono_self ].
    + apply T_Var with (s := sch_mono typ_String);
        [ solve_uniq | apply binds_cons_2; reflexivity | apply inst_mono_self ].
  - intros p Hp.
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
    eapply T_Proj.
    apply T_Var with (s := gen G (typ_Record R) (fun _ => k_Any) rk_triv);
      [ solve_uniq | apply binds_cons_2; reflexivity | ].
    exists idt, idr. split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
    + intros a Ha. reflexivity.
    + intros r Hr. reflexivity.
    + symmetry. apply ap_typ_pointwise_id; reflexivity.
    + intros a Ha. apply sat_any.
    + intros r Hr. split; [ apply finer_any | intros l Hl; discriminate Hl ].
    + apply lc_sub_id.
Qed.

Example computed_trap_in_a_branch : forall G q,
  uniq G ->
  typing d_any G (e_ite e_true (diverge_with (e_str q)) (e_num 1)) typ_Int.
Proof.
  intros G q HG. apply T_If.
  - apply T_True. exact HG.
  - apply typing_diverge_with; [ exact HG | apply T_Str; exact HG ].
  - apply T_Num; [ exact HG | exact I ].
Qed.

(* The built-in channels (ADR 0048).  [channel] is a polymorphic host name:
   its scheme quantifies the message type [a] and the handle's own type [h],
   because each function of the handle takes the handle first and ignores it.
   The host's answer is a closed value typed at every instance of the scheme,
   in every context.  Here is one, whose [send] drops its arguments and whose
   [receive] and [try_receive] never return. *)
Definition option_group_host_calls : gdecl := ([7; 8], [nil; [6]]).

Definition channel_scheme (a h : atom) : scheme :=
  poly_scheme a h
    (typ_Arrow typ_Unit (channel_handle 0 1 2 option_group_host_calls a h)).

Definition channel_ctx (x a h : atom) : ctx := [(x, channel_scheme a h)].

Lemma channel_scheme_is_host_poly : forall a h,
  a <> h -> host_poly (channel_scheme a h).
Proof.
  intros a h Hne. apply hp_channel; [ exact Hne | | reflexivity ].
  repeat constructor; simpl; intuition discriminate.
Qed.

Lemma channel_host_ctx : forall x a h, a <> h -> host_ctx (channel_ctx x a h).
Proof.
  intros x a h Hne y s Hb. destruct Hb as [E | []]. inversion E; subst.
  right. apply channel_scheme_is_host_poly. exact Hne.
Qed.

Definition channel_value : exp :=
  e_abs (e_rec (fs_cons 0 (e_abs (e_abs e_unit))
               (fs_cons 1 (e_abs diverge)
               (fs_cons 2 (e_abs diverge) fs_nil)))).

Lemma channel_value_typed : forall D G T a h,
  uniq G -> inst D T (channel_scheme a h) -> typing D G channel_value T.
Proof.
  intros D G T a h Hu [st [sr [_ [_ [-> _]]]]].
  unfold channel_scheme, poly_scheme, channel_handle, send_ty, receive_ty,
    try_receive_ty. simpl.
  apply T_Abs with (L := dom G). intros x Hx.
  unfold open_exp_wrt_exp. simpl.
  assert (Hux : uniq ((x ~ sch_mono typ_Unit) ++ G)) by solve_uniq.
  apply T_Record; [ | reflexivity | repeat constructor; simpl; intuition discriminate ].
  eapply FT_cons.
  - apply T_Abs with (L := dom G `union` {{x}}). intros y Hy.
    unfold open_exp_wrt_exp. simpl.
    apply T_Abs with (L := dom G `union` {{x}} `union` {{y}}). intros z Hz.
    unfold open_exp_wrt_exp. simpl. apply T_Unit. solve_uniq.
  - eapply FT_cons.
    + apply T_Abs with (L := dom G `union` {{x}}). intros y Hy.
      apply typing_diverge. solve_uniq.
    + eapply FT_cons.
      * apply T_Abs with (L := dom G `union` {{x}}). intros y Hy.
        apply typing_diverge. solve_uniq.
      * apply FT_nil. exact Hux.
Qed.

(* [channel] steps to that value. *)
Example channel_call_runs : forall x a h, a <> h ->
  @hstep (channel_ctx x a h) (e_fvar_f x) channel_value.
Proof.
  intros x a h Hne.
  eapply st_host_poly with (s := channel_scheme a h).
  - left. reflexivity.
  - apply channel_scheme_is_host_poly. exact Hne.
  - apply v_abs.
  - simpl. repeat split.
  - intros D G' T Hu Hi. eapply channel_value_typed; eassumption.
Qed.

(* The host may instead trap, at any use of the name. *)
Example channel_call_may_trap : forall x a h, a <> h ->
  @htraps (channel_ctx x a h) (e_fvar_f x) trap_host.
Proof.
  intros x a h Hne. eapply tr_host_poly; [ left; reflexivity | ].
  apply channel_scheme_is_host_poly. exact Hne.
Qed.
