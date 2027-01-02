(* The gaps phase 8 closes, worked (phase 8, close-out): a record pattern as a
   parameter and a `match` of the booleans `true` and `false` with no `else`
   denote the term lowering builds, and so does a whole program that uses them;
   a `match` on literals that needs an `else` and a tag payload that names no
   type are shapes lowering reports, so T1's other branch holds. *)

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
Require Import Goat.Examples.TagMatch.
Require Import Goat.Examples.Loops.
Require Import Goat.Examples.Block.
Open Scope string_scope.
Open Scope list_scope.

Definition name_expr (x : string) : tree := Node R_expr [ident x].

Lemma name_expr_den_pattern_gaps : forall var_of tbl x,
  Den var_of tbl (name_expr x) (e_fvar_f (var_of x)).
Proof.
  intros var_of tbl x. unfold name_expr.
  apply D_expr. apply DB_chain. apply DM_chain.
  eapply DC_head; [ apply D_name; reflexivity | apply DP_nil ].
Qed.

(* `program({a, b}) do a done`: the parameter is a fresh variable [s] that the
   body unpacks, `a = s.a  b = s.b  a`, as `{a, b} = s` does. *)
Definition ab_pattern : tree :=
  Node R_record_pattern [sym "{"; ident "a"; sym ","; ident "b"; sym "}"].

Definition record_param : tree :=
  Node R_function
    [Leaf (TSym "program"); sym "("; Node R_params [ab_pattern]; sym ")"; sym "do";
     name_expr "a"; sym "done"].

Example record_parameter_is_unpacked : forall var_of s,
  s <> var_of "a" -> s <> var_of "b" ->
  Den var_of ["a"; "b"] record_param
    (curry [s]
       (e_let (e_proj (e_fvar_f s) 0)
          (close_exp (var_of "a")
             (e_let (e_proj (e_fvar_f s) 1)
                (close_exp (var_of "b") (e_fvar_f (var_of "a"))))))).
Proof.
  intros var_of s Ha Hb.
  assert (Hpat : Den_pat_start [ident "a"; sym ","; ident "b"; sym "}"] ["a"; "b"] None).
  { apply DPS_name. apply DPM_name. apply DPM_end. }
  refine (D_function_rp var_of ["a"; "b"] (TSym "program") [ab_pattern]
            [LP_rec s ["a"; "b"] None] [name_expr "a"] (e_fvar_f (var_of "a"))
            (DPm_rec_last s _ ["a"; "b"] None Hpat) eq_refl eq_refl
            (DBo_some var_of ["a"; "b"] [ident "a"] _ (name_expr_den_pattern_gaps var_of _ "a")) _).
  split.
  - apply NoDup_cons; [ simpl; intros [] | apply NoDup_nil ].
  - intros n [<- | []] Hin. simpl in Hin. unfold atoms_of in Hin. simpl in Hin. fsetdec.
Qed.

Definition true_tree : tree := Node R_boolean [Node R_true_lit [sym "true"]].
Definition false_tree : tree := Node R_boolean [Node R_false_lit [sym "false"]].

Definition lit_arm (c : tree) (n : nat) : tree :=
  Node R_arm [Node R_literal_pattern [c]; sym "then"; number_expr n].

Definition bool_match (arms : list tree) : tree :=
  Node R_match_expr ([sym "match"; name_expr "x"; sym "do"] ++ arms ++ [sym "done"]).

(* `match x do true then 1  false then 2 done`: `true` and `false` need no
   `else`; the last arm stands in for it, `if x == true then 1 else 2`. *)
Example both_booleans_need_no_else : forall var_of,
  Den var_of [] (bool_match [lit_arm true_tree 1; lit_arm false_tree 2])
    (e_ite (e_bin (e_fvar_f (var_of "x")) bop_eq e_true)
       (e_num (z_of_nat 1)) (e_num (z_of_nat 2))).
Proof.
  intros var_of.
  refine (D_match_bool_var var_of [] [ident "x"] (var_of "x") [lit_arm true_tree 1]
            false_tree [Node R_number [Leaf (TNum 2)]]
            [(e_true, e_num (z_of_nat 1))] (e_num (z_of_nat 2)) e_false
            (name_expr_den_pattern_gaps var_of [] "x") _ (D_false var_of []) eq_refl).
  eapply DLs_cons.
  - apply DLA; [ apply D_true | apply number_expr_den ].
  - apply DLs_else. apply number_expr_den.
Qed.

(* One boolean, or a number, leaves values uncovered: lowering reports that the
   `match` needs an `else`. *)
Example one_boolean_needs_an_else :
  Reject (bool_match [lit_arm true_tree 1]).
Proof. apply Rj_lit. reflexivity. Qed.

Example numbers_need_an_else :
  Reject (bool_match [lit_arm (Node R_number [Leaf (TNum 1)]) 2]).
Proof. apply Rj_lit. reflexivity. Qed.

(* A `match` with no arm, with or without an `else`, is reported. *)
Example no_arm_is_rejected : Reject (bool_match []).
Proof.
  apply Rj_arms. intros (c & Hin). simpl in Hin.
  repeat destruct Hin as [Hin | Hin]; [ discriminate Hin.. | contradiction ].
Qed.

Example else_alone_is_rejected :
  Reject (Node R_match_expr [sym "match"; name_expr "x"; sym "do";
                             sym "else"; number_expr 2; sym "done"]).
Proof.
  apply Rj_arms. intros (c & Hin). simpl in Hin.
  repeat destruct Hin as [Hin | Hin]; [ discriminate Hin.. | contradiction ].
Qed.

(* The same arms with an `else` are read. *)
Example an_else_closes_the_match :
  lit_open ([sym "match"; name_expr "x"; sym "do"; lit_arm true_tree 1;
             sym "else"; number_expr 2; sym "done"]) = false.
Proof. reflexivity. Qed.

Ltac decl_bad :=
  intros H;
  repeat (simpl in *;
          match goal with H0 : Forall _ (_ :: _) |- _ => inversion H0; subst; clear H0 end);
  simpl in *;
  repeat match goal with H0 : _ \/ _ |- _ => destruct H0 end;
  first [ discriminate | contradiction ].

Ltac find_reject' :=
  first
  [ find_reject
  | (apply Rj_decl; decl_bad)
  | (apply Rj_lit; reflexivity)
  | (apply reject_in; first [ (apply Exists_cons_hd; find_reject')
                            | (apply Exists_cons_tl; find_reject') ]) ].

(* `tag T = A(Foo)`: `Foo` is not a type a payload can name. *)
Definition payload_program : list tok :=
  [TSym "tag"; TName "T"; TSym "="; TName "A"; TSym "("; TName "Foo"; TSym ")"].

Definition payload_ts : list tree :=
  match run 600 (E_rule R_goat) payload_program with Some (Ok ts _) => ts | _ => [] end.

Example payload_parses : peg (E_rule R_goat) payload_program (Ok payload_ts []).
Proof. apply (run_sound 600). vm_compute. reflexivity. Qed.

Example payload_rejected : Forall Reject payload_ts.
Proof.
  unfold payload_ts. cbv.
  apply Forall_cons; [ | apply Forall_nil ].
  find_reject'.
Qed.

(* `f = program({a, b}) do a done`, and a `match` of booleans: T1 applies to the
   whole program, with nothing outside what the model reads. *)
Definition record_param_program : list tok :=
  [TName "f"; TSym "="; TSym "program"; TSym "("; TSym "{"; TName "a"; TSym ",";
   TName "b"; TSym "}"; TSym ")"; TSym "do"; TName "a"; TSym "done"].

Definition bool_program : list tok :=
  [TName "x"; TSym "="; TSym "true";
   TSym "match"; TName "x"; TSym "do";
   TSym "true"; TSym "then"; TNum 1; TSym "false"; TSym "then"; TNum 2; TSym "done"].

Definition record_param_ts : list tree :=
  match run 900 (E_rule R_goat) record_param_program with Some (Ok ts _) => ts | _ => [] end.
Definition bool_ts : list tree :=
  match run 900 (E_rule R_goat) bool_program with Some (Ok ts _) => ts | _ => [] end.

Example record_param_parses : peg (E_rule R_goat) record_param_program (Ok record_param_ts []).
Proof. apply (run_sound 900). reflexivity. Qed.
Example bool_parses : peg (E_rule R_goat) bool_program (Ok bool_ts []).
Proof. apply (run_sound 900). reflexivity. Qed.

Lemma record_param_core : Forall core_tree record_param_ts. Proof. core_all. Qed.
Lemma bool_core : Forall core_tree bool_ts. Proof. core_all. Qed.

Lemma record_param_complete : Forall Complete record_param_ts.
Proof. comp_all. all: comp_close'. Qed.
Lemma bool_complete : Forall Complete bool_ts.
Proof. comp_all. all: comp_close'. Qed.

Lemma record_param_accepted : Forall Accepted record_param_ts. Proof. acc_all. Qed.
Lemma bool_accepted : Forall Accepted bool_ts. Proof. acc_all. Qed.

Lemma record_param_known : Forall (goat_known []) record_param_ts. Proof. known_all. Qed.
Lemma bool_known : Forall (goat_known []) bool_ts. Proof. known_all. Qed.

Example record_param_denotes_lc : forall var_of,
  exists t e, record_param_ts = [t] /\ Den_goat var_of [] (fun _ => false) t e /\ lc_exp e /\ lc e /\ has_try e = false.
Proof.
  intros var_of.
  exact (parse_denotes_accepted var_of [] (fun _ => false) record_param_program record_param_ts []
           record_param_parses record_param_core record_param_complete record_param_known
           record_param_accepted).
Qed.

Example bool_denotes_lc : forall var_of,
  exists t e, bool_ts = [t] /\ Den_goat var_of [] (fun _ => false) t e /\ lc_exp e /\ lc e /\ has_try e = false.
Proof.
  intros var_of.
  exact (parse_denotes_accepted var_of [] (fun _ => false) bool_program bool_ts []
           bool_parses bool_core bool_complete bool_known bool_accepted).
Qed.
