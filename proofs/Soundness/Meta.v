(* Metatheory for core goat: the metatheory lemmas of docs/semantics.md
   section 7 (L1-L7), and the Progress, Preservation and Soundness theorems of
   that document, over the hand-written type system of Calculus/Defs.v and the row
   theory of Calculus/Rows.v.

   Local closure is the computable predicate [lc_at n] ("no dangling de Bruijn
   index >= n"), with [lc := lc_at 0].  This is used in place of the generated
   [lc_exp], whose universal (non-cofinite) binder clause is awkward to
   CONSTRUCT; [lc_at] is equivalent, decidable, and lets [typing_regular] read
   local closure straight off a typing derivation. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.   (* exp_fields_mutind *)
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Num.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Presence.
Require Import Goat.Calculus.RecordArithmetic.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Calculus.Conversion.
Require Import Stdlib.Lists.List.
From Stdlib Require Import Lia.


Require Export Goat.Soundness.LocallyNameless.
Require Export Goat.Soundness.CanonicalForms.
Require Export Goat.Soundness.Progress.
Require Export Goat.Soundness.ConvInversion.
