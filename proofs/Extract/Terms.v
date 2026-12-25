(* Extract the models that run on calculus terms to OCaml: [untry], the [?]
   rewrite, which [tries_driver.ml] compares with the checker's,
   [chain_form], a list destructuring taken apart cell by cell, which
   [chain_driver.ml] compares with what the checker lowers, and [lmatch], a
   [match] on list patterns, which [tree_driver.ml] compares; see
   [differential/README.md].  [make differential] runs this file in its own
   directory, which is where the output lands. *)

Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Denotation.Tries.
Require Import Goat.Syntax.Denotation.ListChain.
Require Import Stdlib.extraction.ExtrOcamlBasic.
Require Import Stdlib.extraction.ExtrOcamlNatInt.
Require Import Stdlib.extraction.ExtrOcamlZInt.
Require Import Stdlib.extraction.ExtrOcamlString.

Set Warnings "-extraction-default-directory -extraction-reserved-identifier".
Extraction Language OCaml.
Extraction "goat_terms.ml" untry chain_form lmatch list_of close_exp.
