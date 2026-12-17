(* The primary expressions and postfixes the printer writes, each parsed by the
   rule that should take it and by no earlier alternative of the ordered choice
   in [_primary] (a binding, a destructuring, a function, a record, a name). *)

From Stdlib Require Import String List.
Import ListNotations.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Peg.Tactics.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Printer.Printer.
Require Import Goat.Syntax.Printer.Chain.
Open Scope string_scope.
Open Scope list_scope.

(* What an expression's parse needs: it stops before anything that can follow. *)
Definition ExprParses (b : list tree) : Prop :=
  forall r, StopE r ->
    peg (E_rule R_expr) (flats b ++ r) (Ok [Node R_expr b] r).

Ltac plain_head :=
  simpl; repeat split; intro; match goal with H : _ = _ |- _ => discriminate H end.

Lemma prim_name : forall x, x <> "foreign" -> PrimOK [ident x].
Proof.
  intros x Hx r Hne.
  assert (Hnd : NotDecl (TName x :: r))
    by (destruct r as [| [? | ? | ? | | ?] ?]; simpl in *; exact I || exact Hne).
  flat_simp. refine (conj _ (conj _ _)).
  - exact Hx.
  - exact Hnd.
  - pok ltac:(eapply notdecl_fail; exact Hnd).
Qed.

Lemma prim_number : forall n, PrimOK [Node R_number [Leaf (TNum n)]].
Proof.
  intros n r Hne. flat_simp. refine (conj _ (conj _ _)).
  - exact I.
  - exact I.
  - pok nope.
Qed.

Lemma prim_decimal : forall d, PrimOK [Node R_number [Leaf (TDec d)]].
Proof.
  intros d r Hne. flat_simp. refine (conj _ (conj _ _)).
  - exact I.
  - exact I.
  - pok nope.
Qed.

Lemma prim_true : PrimOK [Node R_boolean [Node R_true_lit [sym "true"]]].
Proof.
  intros r Hne. flat_simp. refine (conj _ (conj _ _)).
  - plain_head.
  - exact I.
  - pok nope.
Qed.

Lemma prim_false : PrimOK [Node R_boolean [Node R_false_lit [sym "false"]]].
Proof.
  intros r Hne. flat_simp. refine (conj _ (conj _ _)).
  - plain_head.
  - exact I.
  - pok nope.
Qed.

Lemma prim_function : forall P b,
  ExprParses b -> PrimOK [function_tree P b].
Proof.
  intros P b Hb r Hne. unfold function_tree. flat_simp. rewrite <- ?app_assoc. refine (conj _ (conj _ _)).
  - plain_head.
  - exact I.
  - pok ltac:(eapply Hb; constructor).
Qed.

Lemma prim_paren : forall b, ExprParses b -> PrimOK (paren_kids b).
Proof.
  intros b Hb r Hne. unfold paren_kids. flat_simp. rewrite <- ?app_assoc. refine (conj _ (conj _ _)).
  - plain_head.
  - exact I.
  - pok ltac:(eapply Hb; constructor).
Qed.

Lemma post_access : forall l, PostOK (access_tree l).
Proof.
  intros l. split.
  - intros r. unfold access_tree. flat_simp. simpl. discriminate.
  - intros r. unfold access_tree. flat_simp. pok nope.
Qed.

Lemma post_call : forall b, ExprParses b -> PostOK (call_tree b).
Proof.
  intros b Hb. split.
  - intros r. unfold call_tree. flat_simp. simpl. discriminate.
  - intros r. unfold call_tree. flat_simp. rewrite <- ?app_assoc. pok ltac:(eapply Hb; constructor).
Qed.

Lemma prim_string : forall s, PrimOK [Node R_string [Leaf (TStr s)]].
Proof.
  intros s r Hne. flat_simp. refine (conj _ (conj _ _)).
  - exact I.
  - exact I.
  - pok nope.
Qed.

Lemma prim_conditional : forall c t e,
  ExprParses c -> ExprParses t -> ExprParses e -> PrimOK [cond_tree c t e].
Proof.
  intros c t e Hc Ht He r Hne. unfold cond_tree. flat_simp. rewrite <- ?app_assoc.
  cbn [app]. rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc.
  refine (conj _ (conj _ _)).
  - plain_head.
  - exact I.
  - pok ltac:(first
      [ (eapply Hc; constructor) | (eapply Ht; constructor) | (eapply He; constructor) ]).
Qed.

Lemma prim_function_empty : forall P, PrimOK [function_empty_tree P].
Proof.
  intros P r Hne. unfold function_empty_tree. flat_simp. refine (conj _ (conj _ _)).
  - plain_head.
  - exact I.
  - pok nope.
Qed.

Lemma post_call_unit : PostOK call_unit_tree.
Proof.
  split.
  - intros r. unfold call_unit_tree. flat_simp. simpl. discriminate.
  - intros r. unfold call_unit_tree. flat_simp. pok nope.
Qed.

Lemma prim_conditional_noelse : forall c t,
  ExprParses c -> ExprParses t -> PrimOK [cond_tree_noelse c t].
Proof.
  intros c t Hc Ht r Hne. unfold cond_tree_noelse. flat_simp. rewrite <- ?app_assoc.
  cbn [app]. rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc.
  refine (conj _ (conj _ _)).
  - plain_head.
  - exact I.
  - pok ltac:(first
      [ (eapply Hc; constructor) | (eapply Ht; constructor) ]).
Qed.
