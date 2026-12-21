(* Declarative type system and operational semantics for core goat
   (docs/semantics.md sections 4-6), hand-written over the Ott-generated syntax
   and locally-nameless infrastructure (Goat_ott.v).

   Why hand-written rather than Ott-generated: the typing judgment, schemes,
   generalization and instantiation all turn on the free-type/row-variable SETS
   of a type and a context (docs/semantics.md section 5).  The type and row
   variables are a free-variable set, not binders (ADR 0008), realized here as
   metalib [atom]s (issue #151): [ftv]/[frv] are computable [atoms] finite sets
   with decidable membership, scheme quantifier sets are [atoms], and [gen] is a
   set difference.  Ott cannot emit that set machinery nor the [gen] side
   condition, and the reduction's [open]-based redexes are likewise outside
   Ott's relation codegen.  Term variables stay locally nameless (metalib [var]);
   [open_exp_wrt_exp]/[subst_exp]/[fv_exp] and the cofinite-style binder rules
   are the generated/standard LN idiom.

   The core is single-binder and curried (B2's encoding, docs/semantics.md
   section 10 option (a)): [typ_Arrow] is unary and application is unary, so the
   n-ary surface function [program(x1,...,xk)] is the k-fold iteration of this
   core and the per-type "arity" is the count of nested arrows. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.Compare_dec.
Require Import Goat.Calculus.Num.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Rows.

Require Export Goat.Calculus.Types.
Require Export Goat.Calculus.Values.
Require Export Goat.Calculus.Operators.
Require Export Goat.Calculus.Unroll.
Require Export Goat.Calculus.Typing.
Require Export Goat.Calculus.Step.
Require Export Goat.Calculus.Multistep.
