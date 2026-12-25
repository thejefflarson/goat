(* Extract the model of the [?] rewrite to OCaml.  [tries_driver.ml] runs
   [untry] on programs as the checker reads them before its rewrite and compares
   the result with what the rewrite made of them; see [differential/README.md].
   [make differential] runs this file in its own directory, which is where the
   output lands. *)

Require Import Goat.Syntax.Denotation.Tries.
Require Import Stdlib.extraction.ExtrOcamlBasic.
Require Import Stdlib.extraction.ExtrOcamlNatInt.
Require Import Stdlib.extraction.ExtrOcamlZInt.

Set Warnings "-extraction-default-directory -extraction-reserved-identifier".
Extraction Language OCaml.
Extraction "goat_tries.ml" untry.
