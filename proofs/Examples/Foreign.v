(* Foreign declarations and the structured type syntax, worked (phase 8, close-out).
   A `foreign` declaration denotes a context entry, the curried arrow of its
   signature, and binds its name to the host constant that entry types. The
   type syntax denotes calculus types. A signature outside the boundary types
   is one lowering reports. *)

From Stdlib Require Import String List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Shape.
Require Import Goat.Syntax.Parse.
Require Import Goat.Examples.ParseHypotheses.
Require Import Goat.Examples.TagMatch.
Open Scope string_scope.
Open Scope list_scope.

(* forward = foreign "turtle" "forward" (Number) -> Unit
   forward(10) *)
Definition forward_toks : list tok :=
  [TName "forward"; TSym "="; TName "foreign"; TStr ""; TStr ""; TSym "(";
   TName "Number"; TSym ")"; TSym "->"; TName "Unit";
   TName "forward"; TSym "("; TNum 10; TSym ")"].

Definition type_name_tree (n : string) : tree := Node R_type_name [Leaf (TName n)].

Definition forward_foreign : list tree :=
  [Node R_foreign_kw [Leaf (TName "foreign")];
   Node R_foreign_name [Node R_string [Leaf (TStr "")]];
   Node R_foreign_name [Node R_string [Leaf (TStr "")]];
   Node R_fn_type [sym "("; type_name_tree "Number"; sym ")"; sym "->"; type_name_tree "Unit"]].

Definition forward_call : list tree :=
  [Node R_name [Leaf (TName "forward")];
   Node R_call [sym "("; Node R_arguments [Node R_expr [Node R_number [Leaf (TNum 10)]]]; sym ")"]].

Definition forward_tree : tree :=
  Node R_goat
    [Node R_expr
       (Node R_declaration [ident "forward"; sym "="; Node R_foreign_decl forward_foreign]
          :: forward_call)].

Example forward_parses : peg (E_rule R_goat) forward_toks (Ok [forward_tree] []).
Proof. apply (run_sound 600). vm_compute. reflexivity. Qed.

(* The declaration is the context entry `(Number) -> Unit`, curried, and a type
   the host can implement. *)
Example forward_entry : forall tbl,
  Den_foreign tbl forward_foreign (typ_Arrow typ_Float typ_Unit).
Proof.
  intros tbl. unfold forward_foreign. apply DFo.
  - refine (DFn_params tbl _ typ_Float _ [] typ_Unit _ _).
    + apply DT_name. reflexivity.
    + apply DFt_end. apply DT_name. reflexivity.
  - apply ht_last; exact I.
Qed.

(* `(Int, Bool) -> Unit` is one arrow per parameter. *)
Example two_parameters_entry : forall tbl,
  Den_fn tbl [sym "("; type_name_tree "Int"; sym ","; type_name_tree "Bool"; sym ")"; sym "->";
              type_name_tree "Unit"]
         (typ_Arrow typ_Int (typ_Arrow typ_Bool typ_Unit)).
Proof.
  intros tbl.
  refine (DFn_params tbl _ typ_Int _ [typ_Bool] typ_Unit _ _).
  - apply DT_name. reflexivity.
  - apply DFt_more; [ apply DT_name; reflexivity | ].
    apply DFt_end. apply DT_name. reflexivity.
Qed.

(* `() -> Int` takes the unit value, as a function with no parameters does. *)
Example no_parameters_entry : forall tbl,
  Den_fn tbl [sym "("; sym ")"; sym "->"; type_name_tree "Int"] (typ_Arrow typ_Unit typ_Int).
Proof.
  intros tbl. apply DFn_nil. apply DT_name. reflexivity.
Qed.

(* The block binds the name to the host constant, which the context types. *)
Example forward_denotes : forall var_of,
  Den_goat var_of [] (fun _ => false) forward_tree
    (e_let (e_fvar_f (var_of (host_name "forward")))
           (close_exp (var_of "forward")
              (e_app (e_fvar_f (var_of "forward")) (e_num (z_of_nat 10))))).
Proof.
  intros var_of. exists [], [Node R_expr (Node R_declaration [ident "forward"; sym "="; Node R_foreign_decl forward_foreign] :: forward_call)].
  lazymatch goal with |- exists m, _ /\ _ /\ _ /\ ?E = _ => exists E end.
  split; [ reflexivity | split; [ apply Forall_nil | split;
    [ | symmetry; apply program_term_unmarked; cbn [has_try has_try_fields]; rewrite has_try_close; reflexivity ] ] ].
  apply DBo_some. apply D_expr.
  set (f := var_of "forward"). set (host := e_fvar_f (var_of (host_name "forward"))).
  set (body := e_app (e_fvar_f f) (e_num (z_of_nat 10))).
  assert (Hterm : assemble [L_host f host] body = e_let host (close_exp f body)).
  { apply assemble_in_order. split; [ repeat constructor; intros [] | ].
    split; [ intros y _; cbn; fsetdec | exact I ]. }
  rewrite <- Hterm. apply DB_top.
  eapply DK_decl.
  - eapply DD_foreign. apply forward_entry.
  - apply DK_chain. apply DM_chain. eapply DC_head.
    + apply D_name. reflexivity.
    + eapply DP_call.
      * apply DA_last. apply D_expr. apply DB_chain. apply DM_chain.
        eapply DC_head; [ apply D_num | apply DP_nil ].
      * apply DP_nil.
Qed.

(* T1 applies to it. *)
Lemma forward_core : Forall core_tree [forward_tree].
Proof.
  repeat first
    [ apply Forall_nil | apply Forall_cons | apply Core_leaf
    | (apply Core_node; [ reflexivity | ]) ].
Qed.

Lemma forward_complete : Forall Complete [forward_tree].
Proof.
  repeat first
    [ apply Forall_nil | apply Forall_cons | apply Cp_leaf | apply Cp_node ];
    simpl; try exact I.
Qed.

Lemma forward_known : Forall (goat_known []) [forward_tree].
Proof.
  apply Forall_cons; [ | apply Forall_nil ].
  unfold forward_tree; simpl; prove_known.
Qed.

Lemma forward_accepted : Forall Accepted [forward_tree].
Proof.
  repeat first
    [ apply Forall_nil | apply Forall_cons | apply Ac_leaf | apply Ac_node ];
    simpl; try exact I; try reflexivity.
Qed.

Example forward_denotes_lc : forall var_of,
  exists t e, [forward_tree] = [t] /\ Den_goat var_of [] (fun _ => false) t e /\ lc_exp e /\ lc e /\ has_try e = false.
Proof.
  intros var_of.
  exact (parse_denotes_accepted var_of [] (fun _ => false) forward_toks [forward_tree] []
           forward_parses forward_core forward_complete forward_known forward_accepted).
Qed.

(* A foreign declaration is one lowering reports when it takes a record. *)
Example a_record_parameter_is_reported :
  Reject (Node R_foreign_decl
            [Node R_foreign_kw [Leaf (TName "foreign")];
             Node R_foreign_name [Node R_string [Leaf (TStr "")]];
             Node R_foreign_name [Node R_string [Leaf (TStr "")]];
             Node R_fn_type [sym "("; Node R_record_type [sym "{"; sym "}"]; sym ")"; sym "->";
                             type_name_tree "Unit"]]).
Proof. apply Rj_foreign. reflexivity. Qed.

(* So is one whose module is a name, not a string. *)
Example a_module_name_is_reported :
  Reject (Node R_foreign_decl
            [Node R_foreign_kw [Leaf (TName "foreign")];
             Node R_foreign_name [Node R_name [Leaf (TName "turtle")]];
             Node R_foreign_name [Node R_string [Leaf (TStr "")]];
             Node R_fn_type [sym "("; type_name_tree "Number"; sym ")"; sym "->";
                             type_name_tree "Unit"]]).
Proof. apply Rj_foreign. reflexivity. Qed.

(* The structured type syntax denotes calculus types: a function, a record, and
   a list (the prelude's list group at its item type). *)
Example function_type_syntax : forall tbl,
  Den_ty tbl (Node R_fn_type [sym "("; type_name_tree "Number"; sym ")"; sym "->";
                              type_name_tree "Bool"])
         (typ_Arrow typ_Float typ_Bool).
Proof.
  intros tbl. apply DT_fn.
  refine (DFn_params tbl _ typ_Float _ [] typ_Bool _ _).
  - apply DT_name. reflexivity.
  - apply DFt_end. apply DT_name. reflexivity.
Qed.

Example record_type_syntax :
  Den_ty ["x"; "y"]
         (Node R_record_type
            [sym "{"; Node R_field_type [ident "x"; sym ":"; type_name_tree "Number"]; sym ",";
             Node R_field_type [ident "y"; sym ":"; type_name_tree "Bool"]; sym "}"])
         (typ_Record (row_Ext 0 typ_Float (row_Ext 1 typ_Bool row_Empty))).
Proof.
  apply DT_record. apply DRf_more; [ apply DT_name; reflexivity | ].
  apply DRf_one. apply DT_name. reflexivity.
Qed.

Example list_type_syntax :
  exists w,
    @Den_ty (mk_tags (decl_entries list_decl)) []
      (Node R_list_type [sym "["; type_name_tree "Number"; sym "]"])
      (typ_Grp w (spine [typ_Float])).
Proof.
  eexists. eapply DT_list; [ reflexivity | reflexivity | ].
  apply DT_name. reflexivity.
Qed.

(* A foreign type, worked: `image = foreign type "m" "n"` declares a type the
   host owns, and a signature after it names it.

     image = foreign type "m" "n";
     load = foreign "m" "n" (String) -> image;
     load *)
Definition image_toks : list tok :=
  [TName "image"; TSym "="; TName "foreign"; TName "type"; TStr ""; TStr ""; TSym ";";
   TName "load"; TSym "="; TName "foreign"; TStr ""; TStr ""; TSym "(";
   TName "String"; TSym ")"; TSym "->"; TName "image"; TSym ";";
   TName "load"].

Definition string_name_node : tree := Node R_foreign_name [Node R_string [Leaf (TStr "")]].

Definition image_decl : list tree :=
  [Node R_foreign_kw [Leaf (TName "foreign")]; Leaf (TName "type");
   string_name_node; string_name_node].

Definition load_foreign : list tree :=
  [Node R_foreign_kw [Leaf (TName "foreign")]; string_name_node; string_name_node;
   Node R_fn_type [sym "("; type_name_tree "String"; sym ")"; sym "->"; type_name_tree "image"]].

Definition image_tree : tree :=
  Node R_goat
    [Node R_expr
       [Node R_declaration [ident "image"; sym "="; Node R_foreign_decl image_decl; sym ";"];
        Node R_declaration [ident "load"; sym "="; Node R_foreign_decl load_foreign; sym ";"];
        ident "load"]].

Example image_parses : peg (E_rule R_goat) image_toks (Ok [image_tree] []).
Proof. apply (run_sound 600). vm_compute. reflexivity. Qed.

Lemma image_core : Forall core_tree [image_tree].
Proof.
  repeat first
    [ apply Forall_nil | apply Forall_cons | apply Core_leaf
    | (apply Core_node; [ reflexivity | ]) ].
Qed.

Lemma image_complete : Forall Complete [image_tree].
Proof.
  repeat first
    [ apply Forall_nil | apply Forall_cons | apply Cp_leaf | apply Cp_node ];
    simpl; try exact I.
Qed.

(* The program declares `image`, so the signature that names it is one the
   program's names resolve. *)
Lemma image_known : Forall (goat_known []) [image_tree].
Proof.
  apply Forall_cons; [ | apply Forall_nil ].
  unfold image_tree; simpl; prove_known.
  all: first [ (intros _; left; reflexivity) | (unfold type_name_tree; simpl; left; reflexivity) | exact I ].
Qed.

Lemma image_accepted : Forall Accepted [image_tree].
Proof.
  repeat first
    [ apply Forall_nil | apply Forall_cons | apply Ac_leaf | apply Ac_node ];
    simpl; try exact I; try reflexivity.
Qed.

Example image_denotes_lc : forall var_of,
  exists t e, [image_tree] = [t] /\ Den_goat var_of [] (fun _ => false) t e /\ lc_exp e /\ lc e /\ has_try e = false.
Proof.
  intros var_of.
  exact (parse_denotes_accepted var_of [] (fun _ => false) image_toks [image_tree] []
           image_parses image_core image_complete image_known image_accepted).
Qed.

(* A foreign type may not take a boundary type's name. *)
Example a_boundary_name_is_no_type_name :
  Reject (Node R_declaration [ident "Number"; sym "="; Node R_foreign_decl image_decl]).
Proof. apply Rj_type_name. reflexivity. Qed.

(* A foreign type's name used as a value is a diagnostic: `image = foreign type
   "m" "n"; image`. *)
Definition image_decl_semi : tree :=
  Node R_declaration [ident "image"; sym "="; Node R_foreign_decl image_decl; sym ";"].

Definition image_use_tree : tree :=
  Node R_goat [Node R_expr [image_decl_semi; ident "image"]].

Example a_type_used_as_a_value_is_rejected : Reject image_use_tree.
Proof.
  apply Rj_value_use. apply VU_node. apply UK_in. apply VU_node.
  apply UK_next. cbn. apply UK_name; [ reflexivity | left; reflexivity ].
Qed.

(* The name read inside a function whose parameter is `image` is the
   parameter, so only the use after it is the type. *)
Definition shadow_param_tree : tree :=
  Node R_goat
    [Node R_expr
       [image_decl_semi;
        Node R_declaration
          [ident "f"; sym "=";
           Node R_value [Node R_function [sym "program"; sym "("; Node R_params [ident "image"];
                                          sym ")"; sym "do"; Node R_expr [ident "image"];
                                          sym "done"]];
           sym ";"];
        Node R_number [Leaf (TNum 0)]]].

Ltac no_use :=
  intros H;
  repeat match goal with
  | H : ValueUse _ _ |- _ => inversion H; subst; clear H
  | H : UseKids _ _ _ |- _ => inversion H; subst; clear H
  end;
  cbn in *; try discriminate; try contradiction.

Example a_parameter_shadows_the_type : ~ ValueUse [] shadow_param_tree.
Proof. no_use. Qed.

(* A later binding of the same name shadows the type for what follows. *)
Definition rebound_tree : tree :=
  Node R_goat
    [Node R_expr
       [image_decl_semi;
        Node R_declaration [ident "image"; sym "="; Node R_value [Node R_number [Leaf (TNum 1)]]; sym ";"];
        ident "image"]].

Example a_rebinding_shadows_the_type : ~ ValueUse [] rebound_tree.
Proof. no_use. Qed.

(* A foreign type is identified by its host name, the module and the name
   together: two declarations of one host name are one type, and two names in
   one module are two.

     a = foreign type "m" "n"; b = foreign type "m" "n"; c = foreign type "m" "k"; a *)
Definition host_name_node (s : string) : tree :=
  Node R_foreign_name [Node R_string [Leaf (TStr s)]].

Definition type_decl_node (x m n : string) : tree :=
  Node R_declaration
    [ident x; sym "=";
     Node R_foreign_decl
       [Node R_foreign_kw [Leaf (TName "foreign")]; Leaf (TName "type");
        host_name_node m; host_name_node n];
     sym ";"].

Definition identity_tree : tree :=
  Node R_goat
    [Node R_expr
       [type_decl_node "a" "m" "n"; type_decl_node "b" "m" "n"; type_decl_node "c" "m" "k";
        ident "a"]].

Example host_names_of_declarations :
  type_decls identity_tree = [("a", "m.n"); ("b", "m.n"); ("c", "m.k")].
Proof. vm_compute. reflexivity. Qed.

Definition identity_table : TagTable :=
  mk_tables_c [] (type_declarations identity_tree) (canon_of (type_decls identity_tree)).

Example one_host_name_is_one_type :
  @Den_ty identity_table [] (type_name_tree "a") (typ_Grp (host_group "a") typ_Unit)
  /\ @Den_ty identity_table [] (type_name_tree "b") (typ_Grp (host_group "a") typ_Unit).
Proof.
  split.
  - assert (E : host_group "a" = host_group (@fcanon identity_table "a"))
      by (vm_compute; reflexivity).
    rewrite E. apply DT_foreign; [ reflexivity | vm_compute; tauto ].
  - assert (E : host_group "a" = host_group (@fcanon identity_table "b"))
      by (vm_compute; reflexivity).
    rewrite E. apply DT_foreign; [ reflexivity | vm_compute; tauto ].
Qed.

Example two_names_in_one_module_are_two_types :
  @Den_ty identity_table [] (type_name_tree "c") (typ_Grp (host_group "c") typ_Unit).
Proof.
  assert (E : host_group "c" = host_group (@fcanon identity_table "c"))
    by (vm_compute; reflexivity).
  rewrite E. apply DT_foreign; [ reflexivity | vm_compute; tauto ].
Qed.
