(* A program with a [?] parses, is accepted and denotes, whichever kind each
   mark is; the same mark at the top level or in a loop's body is refused. *)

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
Require Import Goat.Examples.TagGroups.
Require Import Goat.Examples.Loops.
Open Scope string_scope.
Open Scope list_scope.

(* f = program(o) do o? done; f *)
Definition try_program : list tok :=
  [TName "f"; TSym "="; TSym "program"; TSym "("; TName "o"; TSym ")"; TSym "do";
   TName "o"; TSym "?"; TSym "done"; TName "f"].

(* x = o; x? *)
Definition bare_program : list tok := [TName "x"; TSym "="; TName "o"; TSym ";"; TName "x"; TSym "?"].

(* f = program(o) do repeat 3 times do o? done done; f *)
Definition loop_program : list tok :=
  [TName "f"; TSym "="; TSym "program"; TSym "("; TName "o"; TSym ")"; TSym "do";
   TSym "repeat"; TNum 3; TSym "times"; TSym "do"; TName "o"; TSym "?"; TSym "done"; TSym "done"; TName "f"].

Definition loop_ts : list tree :=
  match run 600 (E_rule R_goat) loop_program with Some (Ok ts _) => ts | _ => [] end.

Example loop_parses : peg (E_rule R_goat) loop_program (Ok loop_ts []).
Proof. apply (run_sound 600). reflexivity. Qed.

Definition try_ts : list tree :=
  match run 600 (E_rule R_goat) try_program with Some (Ok ts _) => ts | _ => [] end.

Definition bare_ts : list tree :=
  match run 600 (E_rule R_goat) bare_program with Some (Ok ts _) => ts | _ => [] end.

Example try_parses : peg (E_rule R_goat) try_program (Ok try_ts []).
Proof. apply (run_sound 600). reflexivity. Qed.

Example bare_parses : peg (E_rule R_goat) bare_program (Ok bare_ts []).
Proof. apply (run_sound 600). reflexivity. Qed.

Lemma try_core : Forall core_tree try_ts. Proof. core_all. Qed.
Lemma try_complete : Forall Complete try_ts.
Proof. comp_all. all: comp_close'. Qed.
Lemma try_accepted : Forall Accepted try_ts.
Proof. acc_all. Qed.
Lemma try_known : Forall (goat_known []) try_ts. Proof. known_all. Qed.

Example try_denotes_lc : forall var_of kinds,
  exists t e, try_ts = [t] /\ Den_goat var_of [] kinds t e /\ lc_exp e /\ lc e /\ has_try e = false.
Proof.
  intros var_of kinds.
  exact (parse_denotes_accepted var_of [] kinds try_program try_ts []
           try_parses try_core try_complete try_known try_accepted).
Qed.

Example bare_try_is_refused : exists t, bare_ts = [t] /\ Reject t.
Proof.
  eexists. split; [ vm_compute; reflexivity | apply Rj_top_try; reflexivity ].
Qed.

(* Walk down to the loop whose body holds the mark. *)
Ltac refused_loop :=
  first
  [ solve [ apply Rj_loop_try; reflexivity ]
  | match goal with |- Reject (Node ?r ?cs) => refused_in r cs cs end ]
with refused_in r all rest :=
  match rest with
  | ?c :: ?more =>
      first [ solve [ apply (Rj_child r all c); [ simpl; tauto | refused_loop ] ]
            | refused_in r all more ]
  end.

Example loop_try_is_refused : exists t, loop_ts = [t] /\ Reject t.
Proof.
  eexists. split; [ vm_compute; reflexivity | ].
  refused_loop.
Qed.
