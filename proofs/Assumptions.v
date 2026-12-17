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

Print Assumptions Goat.Syntax.Peg.Peg.peg_deterministic.
Print Assumptions Goat.Syntax.Parse.parse_denotes_lc.
Print Assumptions Goat.Syntax.Roundtrip.Roundtrip.print_parse_roundtrip.
Print Assumptions Goat.Syntax.Roundtrip.Host.print_parse_roundtrip_host.
Print Assumptions Goat.Soundness.Progress.progress.
Print Assumptions Goat.Soundness.TermSubst.preservation.
Print Assumptions Goat.Soundness.Sound.soundness.
Print Assumptions Goat.Soundness.Progress.progress_host.
Print Assumptions Goat.Soundness.TermSubst.preservation_host.
Print Assumptions Goat.Soundness.Sound.soundness_host.
Print Assumptions Goat.Inference.HeldSound.infer_closed_sound.
Print Assumptions Goat.Inference.HostSound.infer_closed_host_sound.
Print Assumptions Goat.Inference.HostSound.infer_closed_host_not_stuck.
Print Assumptions Goat.Inference.Elaboration.Elab.erase_step.
Print Assumptions Goat.Inference.Elaboration.Elab.erase_traps.
Print Assumptions Goat.Inference.Elaboration.Elab.coerce_typing.
Print Assumptions Goat.Inference.ElabResult.infer_elab_sound.
Print Assumptions Goat.Calculus.UnrollEqb.unroll_eqb_sound.
Print Assumptions Goat.Inference.Elaboration.Converse.erase_converse.
Print Assumptions Goat.Inference.Elaboration.Converse.erase_converse_multistep.
Print Assumptions Goat.Inference.Knot.knot_unrolls.
Print Assumptions Goat.Inference.KnotUnifier.unify_k_sound.
Print Assumptions Goat.Inference.Elaboration.Coerce.coerce_dec_sound.
Print Assumptions Goat.Inference.Elaboration.Coerce.unify_co_sound.
Print Assumptions Goat.Inference.Guarded.infer_guarded.
Print Assumptions Goat.Soundness.CanonicalForms.cmp_total.
Print Assumptions Goat.Inference.Elaboration.Converse.cmp_unerase.
Print Assumptions Goat.Syntax.Lexer.Spec.lex_concat.
Print Assumptions Goat.Syntax.Lexer.Spec.step_longest.
Print Assumptions Goat.Syntax.Lexer.Spec.word_boundary.
Print Assumptions Goat.Syntax.Lexer.Text.parse_text_denotes.
Print Assumptions Goat.Syntax.Lexer.Edit.edits_preserve_tokens.
Print Assumptions Goat.Syntax.Lexer.Edit.edits_preserve_parse.
Print Assumptions Goat.Syntax.Peg.Exec.pf_sound.
Print Assumptions Goat.Syntax.Peg.Exec.parse_fuel_denotes_lc.
Print Assumptions Goat.Completeness.Fragment.MonoEmbed.infer_complete_core_plain.
Print Assumptions Goat.Completeness.Fragment.PolyCore.infer_complete_core_poly.
Print Assumptions Goat.Completeness.Fragment.PolyCore.infer_complete_records_poly.
Print Assumptions Goat.Completeness.Fragment.AnyHeadline.infer_complete_typing_records.
Print Assumptions Goat.Completeness.Fragment.AnyHeadline.infer_complete_typing_records_any.
Print Assumptions Goat.Completeness.Loops.Annotated.ptyping_typing.
Print Assumptions Goat.Completeness.Loops.AnnotatedConv.typing_ptyping.
Print Assumptions Goat.Completeness.StatementA.statementA_loopfree.
Print Assumptions Goat.Completeness.StatementA.statementA_joinfree.
Print Assumptions Goat.Certificate.VTyping.vtyping_sound.
Print Assumptions Goat.Calculus.TypingEq.typing_typing_eq.
Print Assumptions Goat.Soundness.TypingEqMeta.progress_q.
Print Assumptions Goat.Soundness.TypingEqSound.preservation_q.
Print Assumptions Goat.Soundness.TypingEqSound.soundness_q.
Print Assumptions Goat.Soundness.TypingEqSound.no_fold_q.
Print Assumptions Goat.Soundness.TypingEqSound.soundness_fold_free.
Print Assumptions Goat.Syntax.Lexer.Text.parse_text_denotes_xid.
