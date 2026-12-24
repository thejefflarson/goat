(* Function groups in a block, worked (ADR 0003). Functions of one level are
   one group: above the block's values, or after the last value written above
   them. *)

From Stdlib Require Import String List Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Soundness.Meta.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Examples.ParseHypotheses.
Require Import Goat.Examples.Block.
Open Scope string_scope.
Open Scope list_scope.

(* `f = program(y) do g(a) done`: a function whose body calls [g] on [a]. *)
Definition call_body (g a : string) : list tree :=
  [ident g; Node R_call [sym "("; Node R_arguments [Node R_expr [ident a]]; sym ")"]].

Definition fn_call_decl (f y g a : string) : tree :=
  Node R_declaration
    [ident f; sym "=";
     value_of (Node R_function
                 [Leaf (TSym "program"); sym "("; Node R_params [ident y]; sym ")"; sym "do";
                  Node R_expr (call_body g a); sym "done"])].

Definition fn_call_term (var_of : string -> termvar) (y g a : string) : exp :=
  curry [var_of y] (e_app (e_fvar_f (var_of g)) (e_fvar_f (var_of a))).

Lemma name_expr_den : forall var_of x,
  Den var_of [] (Node R_expr [ident x]) (e_fvar_f (var_of x)).
Proof.
  intros var_of x. apply D_expr_g. intros fin. apply DK_chain. apply DM_chain.
  eapply DC_head; [ apply D_name; reflexivity | apply DP_nil ].
Qed.

Lemma fn_call_decl_den : forall var_of f y g a,
  Den_decl var_of [] (fn_call_decl f y g a) f (fn_call_term var_of y g a).
Proof.
  intros var_of f y g a. apply DD_plain. apply D_value. apply DM_chain.
  eapply DC_head; [ | apply DP_nil ].
  apply (D_function var_of [] (TSym "program") [ident y] [y] (call_body g a)
           (e_app (e_fvar_f (var_of g)) (e_fvar_f (var_of a))));
    [ apply DPa_one | ].
  apply D_expr_g. intros fin. apply DK_chain. apply DM_chain.
  eapply DC_head; [ apply D_name; reflexivity | ].
  eapply DP_call with (es := [e_fvar_f (var_of a)]); [ | apply DP_nil ].
  apply DA_last. apply name_expr_den.
Qed.

Lemma fn_call_mentions_callee : forall var_of y g a,
  var_of g <> var_of y -> mentions (var_of g) (fn_call_term var_of y g a) = true.
Proof.
  intros var_of y g a Hne. unfold mentions, fn_call_term. apply AtomSetImpl.mem_1.
  unfold curry. simpl. unfold close_exp. simpl.
  destruct (var_of g == var_of y) as [E | _]; [ exfalso; exact (Hne E) | ].
  destruct (var_of a == var_of y); simpl; fsetdec.
Qed.

Lemma fn_call_mentions_arg : forall var_of y g a,
  var_of a <> var_of y -> mentions (var_of a) (fn_call_term var_of y g a) = true.
Proof.
  intros var_of y g a Hne. unfold mentions, fn_call_term. apply AtomSetImpl.mem_1.
  unfold curry. simpl. unfold close_exp. simpl.
  destruct (var_of a == var_of y) as [E | _]; [ exfalso; exact (Hne E) | ].
  destruct (var_of g == var_of y); simpl; fsetdec.
Qed.

Lemma ident_block_den : forall var_of x fin,
  Den_blk var_of [] fin [ident x] [] (e_fvar_f (var_of x)).
Proof.
  intros var_of x fin. apply DK_chain. apply DM_chain.
  eapply DC_head; [ apply D_name; reflexivity | apply DP_nil ].
Qed.

(* `f = program(y) do g(y) done  g = program(z) do f(z) done  f`: the two are
   one group, above any value. *)
Example mutual_pair_is_one_group : forall var_of,
  var_of "f" <> var_of "g" ->
  Den_block var_of []
    [fn_call_decl "f" "y" "g" "y"; fn_call_decl "g" "z" "f" "z"; ident "f"]
    (wrap_group [var_of "f"; var_of "g"]
       [fn_call_term var_of "y" "g" "y"; fn_call_term var_of "z" "f" "z"]
       (e_fvar_f (var_of "f"))).
Proof.
  intros var_of Hfg.
  eapply (DB_in_order var_of [] _
            [L_fn (var_of "f") (fn_call_term var_of "y" "g" "y");
             L_fn (var_of "g") (fn_call_term var_of "z" "f" "z")]
            (e_fvar_f (var_of "f"))).
  - eapply DK_decl; [ apply fn_call_decl_den | ].
    eapply DK_decl; [ apply fn_call_decl_den | apply ident_block_den ].
  - split; [ | repeat split; intros _ y [] ].
    repeat constructor; [ intros [E | []]; exact (Hfg (eq_sym E)) | intros [] ].
  - reflexivity.
Qed.

(* The same two functions below a value one of them uses: the group opens after
   it, so both see it. *)
Example mutual_pair_after_a_value : forall var_of,
  var_of "x" <> var_of "f" -> var_of "x" <> var_of "g" -> var_of "f" <> var_of "g" ->
  Den_block var_of []
    [bind_tree "x" (num_tree 1);
     fn_call_decl "f" "y" "g" "x"; fn_call_decl "g" "z" "f" "z"; ident "f"]
    (e_let (e_num (z_of_nat 1))
       (close_exp (var_of "x")
          (wrap_group [var_of "f"; var_of "g"]
             [fn_call_term var_of "y" "g" "x"; fn_call_term var_of "z" "f" "z"]
             (e_fvar_f (var_of "f"))))).
Proof.
  intros var_of Hxf Hxg Hfg.
  eapply (DB_in_order var_of [] _
            [L_val (var_of "x") (e_num (z_of_nat 1));
             L_fn (var_of "f") (fn_call_term var_of "y" "g" "x");
             L_fn (var_of "g") (fn_call_term var_of "z" "f" "z")]
            (e_fvar_f (var_of "f"))).
  - eapply DK_decl; [ apply DD_plain; apply num_den | ].
    eapply DK_decl; [ apply fn_call_decl_den | ].
    eapply DK_decl; [ apply fn_call_decl_den | apply ident_block_den ].
  - split.
    + repeat constructor; simpl; intuition congruence.
    + repeat split; intros H y Hy; simpl in Hy |- *; try contradiction;
        discriminate H.
  - reflexivity.
Qed.
