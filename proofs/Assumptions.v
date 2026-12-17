(* `make check-assumptions` fails unless the theorems below, except the last,
   print "Closed under the global context".  The last, `parse_text_denotes_xid`, is
   the lexer's T1 at the Unicode identifier tables, and rests on exactly two
   declared parameters, `xid_start_hi` and `xid_cont_hi`: whether a code point of
   128 or more may start, or continue, an identifier.  They are what
   `unicode_ident` says, which `make differential` checks by lexing the programs
   the repository holds with those tables and comparing every token with the Rust
   lexer's.  Every other theorem holds for any answer of the two predicates. *)

Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Parse.
Require Import Goat.Syntax.Roundtrip.Roundtrip.
Require Import Goat.Syntax.Roundtrip.Host.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Sound.
Require Import Goat.Inference.HeldSound.
Require Import Goat.Inference.HostSound.
Require Import Goat.Inference.Elaboration.Elab.
Require Import Goat.Inference.ElabResult.
Require Import Goat.Calculus.UnrollEqb.
Require Import Goat.Inference.Elaboration.Converse.
Require Import Goat.Inference.Knot.
Require Import Goat.Inference.KnotUnifier.
Require Import Goat.Inference.Elaboration.Coerce.
Require Import Goat.Inference.Guarded.
Require Import Goat.Syntax.Lexer.Spec.
Require Import Goat.Syntax.Lexer.Text.
Require Import Goat.Syntax.Lexer.Edit.
Require Import Goat.Syntax.Peg.Exec.
Require Import Goat.Completeness.Fragment.Collapse.
Require Import Goat.Completeness.Fragment.PolyCore.
Require Import Goat.Completeness.Fragment.MonoEmbed.
Require Import Goat.Completeness.Fragment.FromTyping.
Require Import Goat.Completeness.Fragment.AnyHeadline.
Require Import Goat.Completeness.Loops.Annotated.
Require Import Goat.Completeness.Loops.AnnotatedConv.
Require Import Goat.Completeness.StatementA.
Require Import Goat.Certificate.VTyping.
Require Import Goat.Calculus.TypingEq.
Require Import Goat.Soundness.TypingEqMeta.
Require Import Goat.Soundness.TypingEqSound.

Print Assumptions peg_deterministic.
Print Assumptions parse_denotes_lc.
Print Assumptions print_parse_roundtrip.
Print Assumptions print_parse_roundtrip_host.
Print Assumptions progress.
Print Assumptions preservation.
Print Assumptions soundness.
Print Assumptions progress_host.
Print Assumptions preservation_host.
Print Assumptions soundness_host.
Print Assumptions infer_closed_sound.
Print Assumptions infer_closed_host_sound.
Print Assumptions infer_closed_host_not_stuck.
Print Assumptions erase_step.
Print Assumptions erase_traps.
Print Assumptions coerce_typing.
Print Assumptions infer_elab_sound.
Print Assumptions unroll_eqb_sound.
Print Assumptions erase_converse.
Print Assumptions erase_converse_multistep.
Print Assumptions knot_unrolls.
Print Assumptions unify_k_sound.
Print Assumptions coerce_dec_sound.
Print Assumptions unify_co_sound.
Print Assumptions infer_guarded.
Print Assumptions cmp_total.
Print Assumptions cmp_unerase.
Print Assumptions lex_concat.
Print Assumptions step_longest.
Print Assumptions word_boundary.
Print Assumptions parse_text_denotes.
Print Assumptions edits_preserve_tokens.
Print Assumptions edits_preserve_parse.
Print Assumptions pf_sound.
Print Assumptions parse_fuel_denotes_lc.
Print Assumptions infer_complete_core_plain.
Print Assumptions infer_complete_core_poly.
Print Assumptions infer_complete_records_poly.
Print Assumptions infer_complete_typing_records.
Print Assumptions infer_complete_typing_records_any.
Print Assumptions ptyping_typing.
Print Assumptions typing_ptyping.
Print Assumptions statementA_loopfree.
Print Assumptions statementA_joinfree.
Print Assumptions vtyping_sound.
Print Assumptions typing_typing_eq.
Print Assumptions progress_q.
Print Assumptions preservation_q.
Print Assumptions soundness_q.
Print Assumptions no_fold_q.
Print Assumptions soundness_fold_free.
Print Assumptions parse_text_denotes_xid.
