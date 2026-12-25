(* The block, worked (phase 8, stage 6): a program that is empty or ends in a
   binding, `a; b`, a function or call with no parameters, and a function
   written after a value it uses. Each tree denotes a locally closed term. *)

From Stdlib Require Import String List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Soundness.Meta.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Shape.
Require Import Goat.Syntax.Parse.
Require Import Goat.Examples.ParseHypotheses.
Require Import Goat.Examples.Loops.
Open Scope string_scope.
Open Scope list_scope.

Definition value_of (c : tree) : tree := Node R_value [c].

Definition num_tree (n : nat) : tree := Node R_number [Leaf (TNum n)].

Definition bind_tree (x : string) (v : tree) : tree :=
  Node R_declaration [ident x; sym "="; value_of v].

Lemma den_lc_of : forall `{TT : TagTable} var_of tbl t e,
  Den var_of tbl t e -> lc e.
Proof. intros TT var_of tbl t e H. exact (proj1 (den_lc var_of tbl) _ _ H). Qed.

Lemma num_den : forall `{TT : TagTable} var_of tbl n,
  Den var_of tbl (value_of (num_tree n)) (e_num (z_of_nat n)).
Proof.
  intros TT var_of tbl n. apply D_value. apply DM_chain.
  eapply DC_head; [ apply D_num | apply DP_nil ].
Qed.

(* A program with no expression is the unit value. *)
Example empty_program_is_unit : forall var_of,
  Den_goat var_of [] (fun _ => false) (Node R_goat []) e_unit.
Proof.
  intros var_of. exists [], [].
  exists e_unit. split; [ reflexivity | split; [ apply Forall_nil | split; [ apply DBo_none | reflexivity ] ] ].
Qed.

(* `x = 1` ends in a binding: the value is bound, and the block is that value. *)
Example trailing_binding : forall var_of,
  exists e,
    Den var_of [] (Node R_expr [bind_tree "x" (num_tree 1)]) e /\ lc e.
Proof.
  intros var_of. eexists.
  assert (H : Den_block var_of [] [bind_tree "x" (num_tree 1)]
                (assemble [L_val (var_of "x") (e_num (z_of_nat 1))] (e_fvar_f (var_of "x")))).
  { apply DB_top. eapply DK_decl; [ apply DD_plain; apply num_den | apply DK_end ]. }
  split; [ exact (D_expr _ _ _ _ H) | eapply den_lc_of; exact (D_expr _ _ _ _ H) ].
Qed.

(* `a; b` runs `a`, drops its value, and continues with `b`. *)
Example statement_then_value : forall var_of,
  exists e,
    Den var_of [] (Node R_expr [ident "a"; Node R_sequel [sym ";"]; ident "b"]) e /\ lc e.
Proof.
  intros var_of.
  assert (Ha : Den_math var_of [] [ident "a"] (e_fvar_f (var_of "a"))).
  { apply DM_chain. eapply DC_head; [ apply D_name; reflexivity | apply DP_nil ]. }
  assert (Hb : Den_math var_of [] [ident "b"] (e_fvar_f (var_of "b"))).
  { apply DM_chain. eapply DC_head; [ apply D_name; reflexivity | apply DP_nil ]. }
  assert (H : Den var_of [] (Node R_expr [ident "a"; Node R_sequel [sym ";"]; ident "b"])
                (e_let (e_fvar_f (var_of "a")) (e_fvar_f (var_of "b")))).
  { apply D_expr.
    apply (DB_top var_of [] _ [L_run (e_fvar_f (var_of "a"))] (e_fvar_f (var_of "b"))).
    apply (DK_seq var_of [] e_unit [ident "a"] _ [ident "b"]);
      [ exact Ha | apply DK_chain; exact Hb ]. }
  eexists. split; [ exact H | eapply den_lc_of; exact H ].
Qed.

(* `program() do done` takes one hidden parameter, pinned to the unit value, and
   returns the unit value. *)
Example function_without_parameters : forall var_of,
  exists e,
    Den var_of [] (Node R_function [Leaf (TSym "program"); sym "("; sym ")"; sym "do"; sym "done"]) e
    /\ lc e.
Proof.
  intros var_of.
  destruct (atom_fresh (fv_exp e_unit)) as [s Hs].
  exists (unit_arg s e_unit). split.
  - exact (D_function_unit var_of [] (TSym "program") [] e_unit s (DBo_none var_of []) Hs).
  - apply lc_unit_arg. exact I.
Qed.

(* `f()` applies `f` to the unit value. *)
Example call_without_arguments : forall var_of,
  Den_chain var_of [] [ident "f"; Node R_call [sym "("; sym ")"]]
    (e_app (e_fvar_f (var_of "f")) e_unit).
Proof.
  intros var_of.
  eapply DC_head; [ apply D_name; reflexivity | apply DP_call_unit; apply DP_nil ].
Qed.

(* `x = 1  g = program(y) do x done  g(2)`: [g] is written below the value [x],
   so its group opens after [x]. *)
Example function_after_a_value : forall var_of,
  var_of "x" <> var_of "y" ->
  exists e,
    Den var_of []
      (Node R_expr
         [bind_tree "x" (num_tree 1);
          Node R_declaration
            [ident "g"; sym "=";
             value_of (Node R_function
                         [Leaf (TSym "program"); sym "("; Node R_params [ident "y"]; sym ")";
                          sym "do"; Node R_expr [ident "x"]; sym "done"])];
          ident "g"; Node R_call [sym "("; Node R_arguments [number_expr 2]; sym ")"]]) e
    /\ lc e.
Proof.
  intros var_of Hne.
  assert (Hx : Den var_of [] (Node R_expr [ident "x"]) (e_fvar_f (var_of "x"))).
  { apply D_expr_g. intros fin. apply DK_chain. apply DM_chain.
    eapply DC_head; [ apply D_name; reflexivity | apply DP_nil ]. }
  assert (Hg : Den_decl var_of []
                 (Node R_declaration
                    [ident "g"; sym "=";
                     value_of (Node R_function
                                 [Leaf (TSym "program"); sym "("; Node R_params [ident "y"]; sym ")";
                                  sym "do"; Node R_expr [ident "x"]; sym "done"])])
                 "g" (curry [var_of "y"] (e_fvar_f (var_of "x")))).
  { apply DD_plain. apply D_value. apply DM_chain.
    eapply DC_head; [ | apply DP_nil ].
    apply (D_function var_of [] (TSym "program") [ident "y"] ["y"] [ident "x"]
             (e_fvar_f (var_of "x")));
      [ apply DPa_one | exact Hx ]. }
  assert (Hcall : forall fin,
            Den_blk var_of [] fin
              [ident "g"; Node R_call [sym "("; Node R_arguments [number_expr 2]; sym ")"]]
              [] (e_app (e_fvar_f (var_of "g")) (e_num (z_of_nat 2)))).
  { intros fin. apply DK_chain. apply DM_chain.
    eapply DC_head; [ apply D_name; reflexivity | ].
    eapply DP_call with (es := [e_num (z_of_nat 2)]); [ | apply DP_nil ].
    apply DA_last. apply number_expr_den. }
  eexists.
  match goal with |- Den _ _ (Node R_expr ?cs) _ /\ _ =>
    assert (H : Den_block var_of [] cs
                  (assemble [L_val (var_of "x") (e_num (z_of_nat 1));
                             L_fn (var_of "g") (curry [var_of "y"] (e_fvar_f (var_of "x")))]
                     (e_app (e_fvar_f (var_of "g")) (e_num (z_of_nat 2)))))
  end.
  { apply DB_top.
    eapply DK_decl; [ apply DD_plain; apply num_den | ].
    eapply DK_decl; [ exact Hg | apply Hcall ]. }
  split; [ exact (D_expr _ _ _ _ H) | eapply den_lc_of; exact (D_expr _ _ _ _ H) ].
Qed.
