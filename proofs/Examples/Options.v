(* The prelude's [tag Option = None | Some(_)] and the functions that answer and
   take one (ADR 0050), as the calculus types them: each at every element type,
   with [Some] carrying the one-slot payload record.  A multi-argument function
   is written curried. *)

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
Require Import Stdlib.Lists.List.
Import ListNotations.
From Stdlib Require Import Lia.

Definition option_g : gdecl := ([79; 112; 116; 105; 111; 110], [ []; [6] ]).

Definition option_ty (A : typ) : typ := typ_Grp option_g (spine [A]).
Definition linked_ty (A : typ) : typ := typ_Grp list_g (spine [A]).

Definition none : exp := e_con option_g 0 e_unit.
Definition some (e : exp) : exp := e_con option_g 1 (e_rec (fs_cons 0 e fs_nil)).

Lemma none_types : forall D G A, uniq G -> typing D G none (option_ty A).
Proof. intros. apply T_Con; [ simpl; lia | cbn; apply T_Unit; assumption ]. Qed.

Lemma some_types : forall D G e A,
  uniq G -> typing D G e A -> typing D G (some e) (option_ty A).
Proof.
  intros D G e A HG He. apply T_Con; [ simpl; lia | ].
  cbn. apply T_Record; [ | reflexivity | solve_nodup ].
  eapply FT_cons; [ exact He | apply FT_nil; assumption ].
Qed.

Lemma two_tags_wf : forall w a b,
  length (gtags w) = 2 -> arms_wf w (arms_cons 0 a (arms_cons 1 b arms_nil)).
Proof.
  intros w a b Hw. unfold arms_wf. cbn. repeat split.
  - constructor; [ intros [H|[]]; discriminate | constructor; [ intros [] | constructor ] ].
  - intros tg [H|[H|[]]]; subst; lia.
  - right. intros tg Hlt. destruct tg as [|[|tg]]; [ left | right; left | ]; auto; lia.
Qed.

Ltac var_at T :=
  apply T_Var with (s := sch_mono T);
    [ solve_uniq
    | repeat first [ apply binds_cons_2; reflexivity | apply binds_cons_3 ]
    | apply inst_mono_self ].

Ltac two_arms :=
  intros tg body Harm x Hx; destruct tg as [|[|tg]]; cbn in Harm;
    [ inversion Harm; subst; clear Harm
    | inversion Harm; subst; clear Harm
    | discriminate Harm ];
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec open_fields_wrt_exp_rec
         Nat.eqb tag_payload option_g list_g gtags snd payload_ty slots_row
         slot_ty nth_error nth].

(* The field [i] of the payload an arm binds. *)
Ltac payload_field R :=
  eapply T_Proj; var_at (typ_Record R).

(* unwrap_or = program(option, fallback) do
     match option do Some(value) then value None then fallback done done *)
Definition unwrap_or : exp :=
  e_abs (e_abs (e_match option_g (e_fvar_b 1)
    (arms_cons 0 (e_fvar_b 1)
      (arms_cons 1 (e_proj (e_fvar_b 0) 0) arms_nil)))).

Example unwrap_or_types : forall A, lct 0 A ->
  typing d_any nil unwrap_or (typ_Arrow (option_ty A) (typ_Arrow A A)).
Proof.
  intros A HA. unfold unwrap_or. apply T_Abs with (L := {}). intros o Ho.
  cbn. apply T_Abs with (L := {{o}}). intros f Hf.
  cbn [open_exp_wrt_exp open_exp_wrt_exp_rec open_arms_wrt_exp_rec Nat.eqb].
  eapply T_Match with (L := {{o}} `union` {{f}}) (Ts := [A]).
  - var_at (option_ty A).
  - apply two_tags_wf. reflexivity.
  - two_arms.
    + var_at A.
    + payload_field (row_Ext 0 A row_Empty).
  - intros e0 Hd. discriminate.
Qed.

(* expect = program(option, why) do
     match option do Some(value) then value None then trap(why) done done *)
Definition expect : exp :=
  e_abs (e_abs (e_match option_g (e_fvar_b 1)
    (arms_cons 0 (diverge_with (e_fvar_b 1))
      (arms_cons 1 (e_proj (e_fvar_b 0) 0) arms_nil)))).

Example expect_types : forall A, lct 0 A ->
  typing d_any nil expect (typ_Arrow (option_ty A) (typ_Arrow typ_String A)).
Proof.
  intros A HA. unfold expect. apply T_Abs with (L := {}). intros o Ho.
  cbn. apply T_Abs with (L := {{o}}). intros w Hw.
  cbn [open_exp_wrt_exp open_exp_wrt_exp_rec open_arms_wrt_exp_rec Nat.eqb].
  eapply T_Match with (L := {{o}} `union` {{w}}) (Ts := [A]).
  - var_at (option_ty A).
  - apply two_tags_wf. reflexivity.
  - two_arms.
    + apply typing_diverge_with; [ solve_uniq | var_at typ_String ].
    + payload_field (row_Ext 0 A row_Empty).
  - intros e0 Hd. discriminate.
Qed.

(* and_then = program(option, next) do
     match option do Some(value) then next(value) None then None done done *)
Definition and_then : exp :=
  e_abs (e_abs (e_match option_g (e_fvar_b 1)
    (arms_cons 0 none
      (arms_cons 1 (e_app (e_fvar_b 1) (e_proj (e_fvar_b 0) 0)) arms_nil)))).

Example and_then_types : forall A B, lct 0 A -> lct 0 B ->
  typing d_any nil and_then
    (typ_Arrow (option_ty A)
       (typ_Arrow (typ_Arrow A (option_ty B)) (option_ty B))).
Proof.
  intros A B HA HB. unfold and_then. apply T_Abs with (L := {}). intros o Ho.
  cbn. apply T_Abs with (L := {{o}}). intros n Hn.
  cbn [open_exp_wrt_exp open_exp_wrt_exp_rec open_arms_wrt_exp_rec Nat.eqb].
  eapply T_Match with (L := {{o}} `union` {{n}}) (Ts := [A]).
  - var_at (option_ty A).
  - apply two_tags_wf. reflexivity.
  - two_arms.
    + apply none_types. solve_uniq.
    + eapply T_App.
      * var_at (typ_Arrow A (option_ty B)).
      * payload_field (row_Ext 0 A row_Empty).
  - intros e0 Hd. discriminate.
Qed.

(* item_from = program(xs, n) do
     match xs do
       [head, ...tail] then if n == 0 then Some(head) else item_from(tail, n - 1) done
       [] then None
     done
   done
   which [item] calls once it has counted a negative position from the end. *)
Definition item_from_member : exp :=
  e_abs (e_abs (e_match list_g (e_fvar_b 1)
    (arms_cons 0 none
      (arms_cons 1
        (e_ite (e_bin (e_fvar_b 1) bop_eq (e_num 0))
               (some (e_proj (e_fvar_b 0) 0))
               (e_app (e_app (e_proj (e_fvar_b 3) 0) (e_proj (e_fvar_b 0) 1))
                      (e_bin (e_fvar_b 1) bop_sub (e_num 1))))
        arms_nil)))).

Definition item_from : exp :=
  e_letrec (fs_cons 0 item_from_member fs_nil) (e_proj (e_fvar_b 0) 0).

Definition item_from_ty (A : typ) : typ :=
  typ_Arrow (linked_ty A) (typ_Arrow typ_Int (option_ty A)).

Example item_from_types : forall A, lct 0 A ->
  typing d_any nil item_from (item_from_ty A).
Proof.
  intros A HA. unfold item_from.
  set (R := row_Ext 0 (item_from_ty A) row_Empty).
  apply T_Letrec with (L := {}) (R := R) (k := fun _ => k_Any) (rk := rk_triv).
  - repeat constructor. intros H. simpl in H. contradiction.
  - intros p Hp.
    unfold open_fields_wrt_exp, item_from_member.
    cbn [open_fields_wrt_exp_rec open_exp_wrt_exp_rec].
    eapply FT_cons; [ | apply FT_nil; solve_uniq ].
    apply T_Abs with (L := {{p}}). intros xs Hxs.
    cbn. apply T_Abs with (L := {{p}} `union` {{xs}}). intros n Hn.
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec open_arms_wrt_exp_rec
         open_fields_wrt_exp_rec some none Nat.eqb].
    eapply T_Match with (L := {{p}} `union` {{xs}} `union` {{n}}) (Ts := [A]).
    + var_at (linked_ty A).
    + apply two_tags_wf. reflexivity.
    + two_arms.
      * apply none_types. solve_uniq.
      * apply T_If.
        -- eapply T_Bin; [ var_at typ_Int | | apply sig_cmp; [ reflexivity | constructor ] ].
           apply T_Num; [ solve_uniq | exact I ].
        -- apply some_types; [ solve_uniq | ].
           payload_field (row_Ext 0 A (row_Ext 1 (linked_ty A) row_Empty)).
        -- eapply T_App.
           ++ eapply T_App.
              ** eapply T_Proj. var_at (typ_Record R).
              ** eapply T_Proj. eapply T_Conv;
                   [ var_at (typ_Record (row_Ext 0 A (row_Ext 1 (linked_ty A) row_Empty)))
                   | apply teq_rec; apply req_swap; discriminate ].
           ++ eapply T_Bin; [ var_at typ_Int | | apply sig_ring; [ reflexivity | exact I ] ].
              apply T_Num; [ solve_uniq | exact I ].
    + intros e0 Hd. discriminate.
  - intros p Hp.
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
    eapply T_Proj.
    apply T_Var with (s := gen nil (typ_Record R) (fun _ => k_Any) rk_triv);
      [ solve_uniq | apply binds_cons_2; reflexivity | ].
    exists idt, idr. split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
    + intros a Ha. reflexivity.
    + intros r Hr. reflexivity.
    + symmetry. apply ap_typ_pointwise_id; reflexivity.
    + intros a Ha. apply sat_any.
    + intros r Hr. split; [ apply finer_any | intros l Hl; discriminate Hl ].
    + apply lc_sub_id.
Qed.

(* A lookup's answer is not the thing inside it: [Some(3) + 1] has no type. *)
Example option_is_not_a_number : forall T,
  ~ typing d_any nil (e_bin (some (e_num 3)) bop_add (e_num 1)) T.
Proof.
  intros T H. destruct (bin_inv _ _ _ _ _ _ H) as [A [B [R [Ho [Hn [Hs _]]]]]].
  destruct (con_inv _ _ _ _ _ _ Ho) as [Ts [_ [_ Ha]]].
  apply teqD_Grp_inv in Ha. destruct Ha as [Z [E _]]. subst A.
  inversion Hs; subst; try discriminate.
  apply num_inv in Hn. exact Hn.
Qed.
