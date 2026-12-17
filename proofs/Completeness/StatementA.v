(* Statement A and its named hypotheses (docs/archive/phase7-proof-plan.md, stages 7.8bf and
   7.8bp; docs/adr/0044, amendment 2026-12-11).

   [StatementA] is the completeness theorem stated over an annotated derivation ([ptyping_annotated],
   Completeness/Loops/Annotated.v): if the rules type a plain closed program, choosing [Sd]/[Sr] at its
   positions, every loop presence of the program's own equations is [Bool] under that choice
   ([CutLoops]), and the entries the choice makes absent agree with the entries the program's
   equations join them to ([JoinAgree]; both in Completeness/Loops/Free.v), then W accepts the program at a
   type of which the derivation's is an instance, if W's unifier is most general on the
   admissibility class ([UnifierMostGeneral], Completeness/UnifierSpec.v).  It is a [Definition], not yet
   a theorem.  The corollaries take the hypothesis in its two parts: the part the Verus theorem
   restates ([UnifierMostGeneralCertain]) and the part nothing proves, unifications of rows that
   hold an entry of uncertain presence or of tag groups ([UnifierMostGeneralUncertain]).  A
   proof of [StatementA] uses the hypothesis only at W's own [unify_tD] calls, so a program none
   of whose calls is in the second part's class would rest on the first part alone; that is not
   stated here, since it is a fact about W's run.  How many programs make a call outside the
   Verus class is counted on the checker in ADR 0044, amendment 2026-12-14, fourth part.

   [statementA_loopfree] is its corollary over plain [typing] for a program with no loop whose
   every annotation meets [JoinAgree]: [typing_ptyping] supplies the annotation and
   [cutloops_of_loopfree] the first hypothesis.  [joinagree_of_joinfree] gives the second for a
   program in which no two live held triples have fields its equality joins. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Loops.Equations.
Require Import Goat.Completeness.Loops.Free.
Require Import Goat.Completeness.Loops.Annotated.
Require Import Goat.Completeness.Loops.AnnotatedConv.
Require Import Goat.Completeness.UnifierSpec.

(* No [fold], no [unfold] and no method field (section 2.2): the program
   names no recursive type and makes no object. *)
Fixpoint plain (e : exp) : bool :=
  match e with
  | e_fvar_b _ | e_fvar_f _ | e_num _ | e_dec _ | e_true | e_false | e_unit | e_str _ => true
  | e_abs e1 | e_proj e1 _ | e_tofloat e1 | e_con _ _ e1 | e_restrict e1 _ => plain e1
  | e_app e1 e2 | e_let e1 e2 | e_bin e1 _ e2 | e_spread e1 _ e2 => plain e1 && plain e2
  | e_ite e1 e2 e3 => plain e1 && plain e2 && plain e3
  | e_letrec fs e2 => plain_fields fs && plain e2
  | e_rec fs => plain_fields fs
  | e_match _ e1 ars => plain e1 && plain_arms ars
  | e_fold _ | e_unfold _ => false
  end
with plain_fields (fs : fields) : bool :=
  match fs with
  | fs_nil => true
  | fs_cons _ e fs' => plain e && plain_fields fs'
  | fs_meth _ _ _ => false
  end
with plain_arms (ars : arms) : bool :=
  match ars with
  | arms_nil => true
  | arms_else e => plain e
  | arms_cons _ e ars' => plain e && plain_arms ars'
  end.

(* W accepts [e] from some fuel on, its elaboration erases to [e], and [T] is
   an instance of W's type under a substitution that respects the
   environment's sorts and row kinds. *)
Definition W_accepts (e : exp) (T : typ) : Prop :=
  exists D T' e' S, Stable (fun f => infer_closed_elab f e = Some (D, T', e')) /\ erase e' = e /\
    kres D d_any (sT S) /\ rkres D d_any (sR S) /\ teqD d_any (apT S T') T.

Definition StatementA : Prop :=
  UnifierMostGeneral ->
  forall e T Sd Sr, lc_exp e -> plain e = true ->
    ptyping_annotated d_any nil nil nil e T Sd Sr -> CutLoops e Sd Sr -> JoinAgree e Sd Sr ->
    W_accepts e T.

Corollary statementA_loopfree :
  StatementA -> UnifierMostGeneralCertain -> UnifierMostGeneralUncertain ->
  forall e T, lc_exp e -> plain e = true -> typing d_any nil e T -> LoopFree e ->
  (forall Sd Sr, ptyping_annotated d_any nil nil nil e T Sd Sr -> JoinAgree e Sd Sr) -> W_accepts e T.
Proof.
  intros HA HC HU e T Hlc Hpl Ht Hl Hh. destruct (typing_ptyping _ _ _ _ Ht) as (Sd & Sr & Hp).
  exact (HA (unifier_most_general_of_parts HC HU) e T Sd Sr Hlc Hpl Hp
           (cutloops_of_loopfree e Sd Sr Hl) (Hh Sd Sr Hp)).
Qed.

Corollary statementA_joinfree :
  StatementA -> UnifierMostGeneralCertain -> UnifierMostGeneralUncertain ->
  forall e T, lc_exp e -> plain e = true -> typing d_any nil e T -> LoopFree e -> JoinFree e ->
  W_accepts e T.
Proof.
  intros HA HC HU e T Hlc Hpl Ht Hl Hj.
  exact (statementA_loopfree HA HC HU e T Hlc Hpl Ht Hl
           (fun Sd Sr _ => joinagree_of_joinfree e Sd Sr Hj)).
Qed.
