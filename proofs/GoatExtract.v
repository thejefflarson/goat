(* Extract the proven inference algorithm to OCaml (ADR 0037, decision 6).
   The extracted [goat_infer.ml] is what the differential test runs against
   the Rust checker; see [differential/README.md].  [make differential] runs
   this file in its own directory, which is where the output lands.

   The warnings silenced here are about Metalib: its atom supply is proved in
   opaque lemmas whose bodies extraction must read, and the extractor reserves
   a double underscore that the generated syntax uses. *)

Require Import Goat.GoatInferW.
Require Import Goat.GoatInferHost.
Require Import Goat.GoatInfer.
Require Import Goat.GoatLoopsDec.
Require Import Stdlib.extraction.ExtrOcamlNatInt.
Require Import Stdlib.extraction.ExtrOcamlZInt.

Set Warnings "-extraction-opaque-accessed,-extraction-default-directory,-extraction-reserved-identifier".
Extraction Language OCaml.
(* [Nat.pow 2 20] extracted over [int] recurses about 2^19 deep while the
   module loads, more than an 8 MB stack holds. *)
Extract Constant GoatLoopsDec.fuel => "1048576".
Extraction "goat_infer.ml" infer_closed_env infer_closed_host oa loops_count loops_fuel_out.
