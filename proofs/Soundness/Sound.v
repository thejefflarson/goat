(* ======================================================================
   START HERE: what this proof says, and how to read it
   ======================================================================

   WHAT WE ARE PROVING
   -------------------
   The theorem at the bottom of this file is called [soundness].  In plain
   words it says:

       If a goat program passes the type checker, then running it can never
       crash or get stuck.

   That is the entire point of a type system.  The checker looks at a program
   BEFORE it runs and says "this is fine".  Soundness is the promise that the
   checker is not lying: a program it accepts will never reach a state like
   "add a number to a function" or "call something that is not a function",
   where the machine would not know what to do next.  ("Stuck" means: not
   finished, yet no rule says how to continue.)

   A few words you will see everywhere:

   - A TERM (or program, or expression) is a piece of goat code, such as
     [e_app e1 e2], the call of [e1] on [e2].  The Ott/Coq name for the type
     of all terms is [exp].
   - A TYPE says what kind of thing a term produces: a number, a bool, a
     function from one type to another, a record.
   - A TYPING CONTEXT (written [G]) is a list recording the type of every
     variable currently in scope, like a table "x : number, f : number -> bool".
     Whether a term is well typed always depends on this table.
   - The statement [typing G e T] reads "in context [G], term [e] has type
     [T]".  We call a proof of that sentence a TYPING DERIVATION: a little tree
     of rules (T_Var, T_App, ...) showing why [e] has type [T].
   - A VALUE is a finished result that needs no more work: a number, [true],
     [false], a function, or a record whose fields are all values.
   - A STEP, written [step e e'], is one unit of running: [e] turns into [e']
     by one rule, for example calling a function on a value by plugging the
     value into the function body.  [multistep e e'] means zero or more steps.

   THE TWO-PART RECIPE
   -------------------
   Nobody proves soundness in one go.  The standard trick is two smaller
   promises that, together, give the big one.

   1. PROGRESS: a well-typed program that is not finished can always take
      another step.  It is never stuck RIGHT NOW.
         (proved in Soundness/Meta.v, theorem [progress])

   2. PRESERVATION: if a well-typed program takes a step, the result is still
      well typed, with the SAME type.  A step never breaks the types.
         (proved in this file, theorem [preservation])

   Why do the two together rule out getting stuck?  Picture running a program
   one step at a time.  Start with a well-typed program.  By progress it is
   finished or it can step.  If it steps, preservation says the new program is
   well typed too -- so progress applies AGAIN, and we can step again, and so
   on.  At every moment along the run the program is well typed, so at every
   moment it is either done or able to continue.  Therefore it can never be
   stuck.  Turning "and so on" into a proof is a short induction on the number
   of steps; that is [soundness], at the bottom of this file.

   MAP OF THIS FILE
   ----------------
   The two short theorems at the end ([preservation], [soundness]) are easy to
   read.  The long part in the MIDDLE is machinery that [preservation] needs.
   The reason: when a function is called, [(fun x => body) v], the step plugs
   [v] in for [x] in [body].  To show the result is still well typed we need a
   SUBSTITUTION LEMMA: "plugging a well-typed value into a well-typed body
   keeps it well typed".  That lemma is easy for plain functions, but goat
   (like ML and Haskell) has polymorphic [let], and that makes it hard.  So,
   top to bottom:

     1. small helper lemmas about which type variables a substitution touches
     2. the HARD LEMMA [typing_tsubst_gen_mut]: substituting for TYPE variables
        inside a typing derivation (the polymorphic-[let] story is told just
        above it, read that one slowly)
     3. weakening ([typing_weaken]) and the term-substitution lemmas
        ([typing_subst], [typing_subst_poly]) built from it
     4. [preservation], then [soundness]

   Read the explanation above [typing_tsubst_gen_mut] for the one genuinely
   tricky idea.  Everything else is bookkeeping around it.

   A NOTE ON READING COQ
   ---------------------
   A Coq proof is a conversation with the computer.  [Lemma name : statement.]
   announces a claim; [Proof.] ... [Qed.] is a recipe the computer checks step
   by step; if [Qed] is accepted, the claim is certainly true.  Each line in
   between is a TACTIC, an instruction like "assume this", "split the goal in
   two", or "use that other lemma".  At any moment the computer shows the
   GOAL (what is left to show) above a list of what we already know
   (the hypotheses).  The comments in this file tell you what each move does
   to that goal.  [Print Assumptions soundness.] reporting "Closed under the
   global context" means the proof rests on no unproved assumptions at all.
   ====================================================================== *)

(* The two canonical Hindley-Milner substitution lemmas (issue #151), and the
   term-substitution / preservation / soundness development that rests on them.

   The wall the earlier passes hit was the T-Let case: generalization does not
   commute with a capturing substitution, because the let-generalized variables
   can be captured by the substitution's range.  The fix (approach (a), a
   derivation-level freshness/Barendregt step) is carried out HERE rather than in
   the typing rule: at each T-Let the generalized variables are renamed to atoms
   fresh for the substitution and the target context ([mk_rename]), so that the
   capture-avoiding substituted scheme ([casch], Calculus/SubstHM) both preserves the
   instances ([casch_inst]) AND lines up with [gen] over the target context
   ([casch_gen_sch_equiv] below).  No typing rule changes; the set of accepted
   programs is unchanged.

   Everything is axiom- and admit-free:

   - Free-variable image of a substitution ([ftv_ap_typ]/[frv_ap_typ] and their
     converses): which atoms survive [ap_typ].
   - [casch_gen_sch_equiv]: capture-avoiding substitution of a generalization,
     with the renamed quantifiers fresh for the target context, is [gen] of the
     substituted body -- the bridge from [casch_inst] back to [gen].
   - [ctx_subst]/[tr_supp]/[tr_compat] and [typing_tsubst_gen_mut]: the general
     type/row substitution lemma.  The context relation allows EXTRA target
     bindings, so the identity instance is weakening.
   - L5 [typing_tsubst_fix] and L4 [typing_weaken] fall out as instances.
   - L6a [typing_subst], L6b [typing_subst_poly], then [preservation] and
     [soundness] (moved here from Calculus/Subst now that the two lemmas are proved). *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Calculus.RecordArithmetic.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.SpreadRestrict.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.Freshening.
Require Import Goat.Calculus.SubstHM.
Require Import Stdlib.Lists.List.
Import ListNotations.

Require Export Goat.Soundness.SchemeSubst.
Require Export Goat.Soundness.ContextSubst.
Require Export Goat.Soundness.TypeSubst.
Require Export Goat.Soundness.TermSubst.

(* ================================================================== *)
(* Soundness (docs/semantics.md section 7): a well-typed closed term     *)
(* never reaches a stuck state.                                           *)
(*                                                                        *)
(* WHAT THIS SAYS: take a program [e] that type checks in the empty       *)
(* context ([nil], a closed program: no free variables, nothing from      *)
(* outside).  Run it for any number of steps ([multistep e e']).  Then    *)
(* wherever it has got to, [e'] is either finished (a value) or can take  *)
(* another step.  It is never stuck.                                      *)
(*                                                                        *)
(* WHY: progress says one program is not stuck; preservation says each    *)
(* step keeps the type.  We chain them over the steps of the run.         *)
(* ================================================================== *)

Theorem soundness : forall e T e',
  typing d_any nil e T -> multistep e e' ->
  value e' \/ (exists e'', step e' e'') \/ (exists k, traps e' k).
Proof.
  (* Assume the program is well typed ([Hty]) and that it ran from [e] to [e']
     ([Hms]).  Goal: [e'] is a value, can step, or traps.  We prove it by
     induction on HOW the run went, which is a list of steps: either zero
     steps, or one step followed by a shorter run.  ([revert T Hty] just makes
     the typing assumption part of what the induction proves, so it can change
     as the program changes.) *)
  intros e T e' Hty Hms. revert T Hty.
  induction Hms as [ e | e1 e2 e3 Hstep Hms IH ]; intros T Hty.
  - (* Case: zero steps, so [e'] is [e] itself.  It is well typed, so
       [progress] says it is a value, can step, or traps.  Done. *)
    eapply progress; exact Hty.
  - (* Case: one step [e1 -> e2], then a shorter run [e2 ->* e3].  By
       [preservation], [e2] is well typed at the same [T] as [e1] was; so the
       induction hypothesis (the claim for the shorter run) applies to [e2].
       That gives exactly what we need about [e3]. *)
    apply IH with (T := T).
    apply (preservation d_any {} nil e1 e2 T); [ | exact Hty | exact Hstep ].
    intros a _. split; reflexivity.
Qed.

(* Soundness for a program that calls the host.  [G] holds the foreign names,
   each at its arrow type over the boundary types, and the program is typed
   there.  Whatever the host hands back (a value of the return type, or a
   trap), a reachable state is a value, can step, or traps. *)
Theorem soundness_host : forall G e T e',
  host_ctx G -> typing d_any G e T -> @hmultistep G e e' ->
  value e' \/ (exists e'', @hstep G e' e'') \/ (exists k, @htraps G e' k).
Proof.
  intros G e T e' HG Hty Hms. revert T Hty.
  induction Hms as [ e | e1 e2 e3 Hstep Hms IH ]; intros T Hty.
  - eapply progress_host; eassumption.
  - apply IH with (T := T).
    apply (preservation_host G d_any {} G e1 e2 T);
      [ intros a _; split; reflexivity | intros x s Hb; exact Hb | exact Hty | exact Hstep ].
Qed.

(* The same fact phrased with the name [stuck] (not a value, no step possible,
   and no error raised): a reachable state is never stuck. *)
Corollary soundness_not_stuck : forall e T e',
  typing d_any nil e T -> multistep e e' -> ~ stuck e'.
Proof.
  intros e T e' Hty Hms [Hnv [Hns Hnt]].
  destruct (soundness e T e' Hty Hms) as [Hv | [[e'' Hs] | [k Hk]]].
  - exact (Hnv Hv).
  - exact (Hns e'' Hs).
  - exact (Hnt k Hk).
Qed.
