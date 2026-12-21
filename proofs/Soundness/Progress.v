(* Progress. *)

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
Require Import Goat.Soundness.LocallyNameless.
Require Import Goat.Soundness.CanonicalForms.

(* ================================================================== *)
(* Progress (docs/semantics.md section 7).                              *)
(*                                                                        *)
(* NEW TO THIS PROOF?  The overview of the whole soundness argument is at *)
(* the top of Soundness/Sound.v.  Short version: soundness says a program that  *)
(* passes the type checker never gets stuck.  It splits into PROGRESS     *)
(* (this section: a well-typed program is finished, can step, or stops    *)
(* with a defined runtime error) and PRESERVATION (Soundness/Sound.v: a step    *)
(* keeps the program well typed).                                         *)
(*                                                                        *)
(* WHAT PROGRESS SAYS: if [e] has some type in the EMPTY context (a       *)
(* closed program: no variables left over from outside), then [e] is      *)
(* either a [value] (a finished result: number, bool, function, record    *)
(* of values), or there is some [e'] it can [step] to, or it [traps]: it  *)
(* raises a defined error, which today is integer division by zero.       *)
(* Never stuck.                                                           *)
(*                                                                        *)
(* HOW THE PROOF GOES: we prove it for every typing derivation, one       *)
(* typing rule at a time, assuming the claim for the sub-terms (the       *)
(* induction hypotheses [IH], [IH1], ...).  In each case ask:        *)
(* is the term already finished?  If not, which step can it take?         *)
(*  - Literals and functions are values already.                          *)
(*  - A variable cannot occur: the context is empty, nothing to look up.  *)
(*  - A call [e1 e2]: first make [e1] finish, then [e2], then the call    *)
(*    can run.  The key fact is "canonical forms": a finished value of    *)
(*    function type really is a function ([canon_arrow]); a finished      *)
(*    value of record type really is a record ([canon_record]).  Without  *)
(*    that, a call could be applied to, say, a number, and be stuck.      *)
(*  - [let], records, and field access work the same way.                 *)
(*  - An operator on two values computes ([bin_step]) or raises an error  *)
(*    ([bin_trap]); [bin_progress] shows one of the two always applies.   *)
(*  - If a sub-term traps, so does the whole term.                        *)
(* The statement carries [G = nil] so the induction can be run over       *)
(* derivations whose context is a variable; at the end we supply nil.     *)
(* ================================================================== *)

(* A context of host names only.  A foreign name is bound at a curried arrow
   over the boundary types (ADR 0024), with no quantifier; the other host names
   are the built-in polymorphic schemes of ADR 0048. *)
Definition host_entry (s : scheme) : Prop :=
  (exists T, s = sch_mono T /\ host_ty T) \/ host_poly s.

Definition host_ctx (G : ctx) : Prop :=
  forall x s, binds x s G -> host_entry s.

Lemma host_ctx_nil : host_ctx nil.
Proof. intros x s H. inversion H. Qed.

(* Whatever the host does, a host name may trap when it is used. *)
Lemma host_name_traps : forall G x s,
  host_ctx G -> binds x s G -> exists k, @htraps G (e_fvar_f x) k.
Proof.
  intros G x s HG Hb. exists trap_host.
  destruct (HG _ _ Hb) as [[T [-> Hh]] | Hp].
  - exact (tr_host x T Hb Hh).
  - exact (tr_host_poly x s Hb Hp).
Qed.

Lemma progress_mut :
  (forall D G e T, typing D G e T -> host_ctx G ->
     value e \/ (exists e', @hstep G e e') \/ (exists k, @htraps G e k)) /\
  (forall D G fs R, field_typing D G fs R -> host_ctx G ->
     rec_value fs \/ (exists fs', @hstep_fields G fs fs') \/ (exists k, @htraps_fields G fs k)).
Proof.
  (* Induction over typing derivations: one case per typing rule. *)
  apply typing_field_mutind.
  - (* Case: a variable.  The context lists host names only, so [x] is one:
       the host may trap when the name is used ([host_name_traps]), and that is
       all progress needs of it. *)
    intros D G x s T Hu Hb Hi HG.
    right; right. exact (host_name_traps G x s HG Hb).
  - (* T_Num: numbers are values (the left side of the "value or can step"
       claim). *)
    intros; left; auto.
  - (* T_Dec *) intros; left; auto.
  - (* T_True *) intros; left; auto.
  - (* T_False *) intros; left; auto.
  - (* Case: a function.  Functions are values: we do not run the body until
       the function is called. *)
    intros L D G e T1 T2 Hbody IH HG; subst. left; auto.
  - (* Case: a call [e1 e2].  A call is never a value.  Look at the function
       part [e1] first:
         - either it is finished, then we look at [e2];
         - or it can step, and then the whole call steps (st_app1);
         - or it traps, and then so does the call (tr_app1). *)
    intros D G e1 e2 T1 T2 Hty1 IH1 Hty2 IH2 HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk1]]].
    + (* [e1] is a finished value with a function type, so by canonical forms
         it is literally [fun x => e0]. *)
      destruct (canon_arrow _ _ _ _ _ Hv1 Hty1) as [e0 Hev]; subst.
      destruct (IH2 HG) as [Hv2 | [[e2' Hs2] | [k Hk2]]].
      * (* Argument is finished too: perform the call, plugging [e2] into the
           body (st_beta). *)
        left. exists (open_exp_wrt_exp e0 e2). apply st_beta; auto.
      * (* Argument can still step: step it (st_app2). *)
        left. exists (e_app (e_abs e0) e2'). apply st_app2; auto.
      * right. exists k. apply tr_app2; auto.
    + left. exists (e_app e1' e2). apply st_app1; auto.
    + right. exists k. apply tr_app1; auto.
  - (* Case: [let x = e1 in e2].  If [e1] is finished, plug it into [e2]
       (st_letv); otherwise step [e1] (st_let1) or propagate its trap. *)
    intros L D G e1 e2 T1 T2 kf rkf Tm Hgv Hlp Hty1 IH1 Hbody IH2 HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk]]].
    + left. exists (open_exp_wrt_exp e2 e1). apply st_letv; auto.
    + left. exists (e_let e1' e2). apply st_let1; auto.
    + right. exists k. apply tr_let1; auto.
  - (* T_LetMono: the same, the binding is just not generalized. *)
    intros L D G e1 e2 T1 T2 Hty1 IH1 Hbody IH2 HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk]]].
    + left. exists (open_exp_wrt_exp e2 e1). apply st_letv; auto.
    + left. exists (e_let e1' e2). apply st_let1; auto.
    + right. exists k. apply tr_let1; auto.
  - (* Case: a recursive group.  Never a value; it unrolls at once
       (st_letrec), because its members are functions. *)
    intros L D G fs e2 R T kf rkf Hfg Hfs IHfs Hbody IH2 HG; subst.
    right; left. eexists. apply st_letrec; exact Hfg.
  - (* Case: a record.  Finished if every field is; otherwise a field steps
       or traps.  The field list has its own companion claim (second half of
       the statement), which [IH] provides. *)
    intros D G fs R Hft IH Hnm Hd HG; subst.
    destruct (IH HG) as [Hrv | [[fs' Hs] | [k Hk]]].
    + left; auto.
    + right; left. exists (e_rec fs'). apply st_rec; auto.
    + right; right. exists k. apply tr_rec; auto.
  - (* Case: a record literal with methods runs as a plain one. *)
    intros D G fs R Rt Hft IH Hms Hd HG; subst.
    destruct (IH HG) as [Hrv | [[fs' Hs] | [k Hk]]].
    + left; auto.
    + right; left. exists (e_rec fs'). apply st_rec; auto.
    + right; right. exists k. apply tr_rec; auto.
  - (* Case: field access [e.l].  If [e] is not finished, step it.  If it is,
       canonical forms says it is a record, and its type says field [l]
       exists, so we can look the field up and take it (st_projrec). *)
    intros D G e l T R Hty IH HG; subst.
    right. destruct (IH HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (canon_record _ _ _ _ Hv Hty) as [fs [R0 [Hev [Hrv [Hft Hreq]]]]]; subst.
      apply req_surface in Hreq. destruct Hreq as [T0 [rest [Hpi Hteq]]].
      destruct (field_lookup_some _ _ _ _ _ _ _ Hft Hpi) as [e0 [Hlook Hty0]].
      left. exists e0. apply st_projrec; auto.
    + left. exists (e_proj e' l). apply st_proj; auto.
    + right. exists k. apply tr_proj; auto.
  - (* Case: a conversion (T_Conv): the same term viewed at an equal type.
       Whether it is finished or can step does not depend on the type, so
       the induction hypothesis already answers it. *)
    intros D G e T T' Hty IH Hteq HG; subst.
    exact (IH HG).
  - (* T_Unit *) intros; left; auto.
  - (* T_Str *) intros; left; auto.
  - (* Case: [if e1 then e2 else e3].  Never a value.  If [e1] is finished,
       canonical forms says it is [true] or [false], and the matching branch
       is taken; otherwise [e1] steps or traps. *)
    intros D G e1 e2 e3 T Ht1 IH1 Ht2 IH2 Ht3 IH3 HG; subst.
    right. destruct (IH1 HG) as [Hv | [[e1' Hs] | [k Hk]]].
    + destruct (canon_base _ _ _ _ Hv Ht1) as [_ [_ [_ C]]].
      destruct (C (teq_refl_ott_lemmas _)) as [-> | ->].
      * left. exists e2. apply st_ite_true.
      * left. exists e3. apply st_ite_false.
    + left. exists (e_ite e1' e2 e3). apply st_ite1; auto.
    + right. exists k. apply tr_ite1; auto.
  - (* Case: a coercion [float(e)].  If [e] is finished, canonical forms says
       it is a whole number, and the coercion steps to a Float (st_tofloat);
       otherwise [e] steps or traps. *)
    intros D G e A Ht IH Hsat HG; subst.
    right. destruct (IH HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (canon_numeric _ _ _ _ Hv Ht Hsat) as [[a ->] | [d ->]].
      * left. exists (e_dec 0). apply st_tofloat.
      * left. exists (e_dec d). apply st_tofloat_dec.
    + left. exists (e_tofloat e'). apply st_tofloat1; auto.
    + right. exists k. apply tr_tofloat; auto.
  - (* Case: an operator [e1 o e2].  Evaluate [e1], then [e2]; then the
       operator computes a value or raises its error ([bin_progress]). *)
    intros D G e1 o e2 A B R Ht1 IH1 Ht2 IH2 Hs HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk1]]].
    + destruct (IH2 HG) as [Hv2 | [[e2' Hs2] | [k Hk2]]].
      * destruct (@bin_progress G _ _ _ _ _ _ _ _ Hs Hv1 Hv2 Ht1 Ht2)
          as [[v Hb] | [[k Hb] | [e' Hb]]].
        -- left. exists v. apply st_bin; auto.
        -- right. exists k. apply tr_bin; auto.
        -- left. exists e'. exact Hb.
      * left. exists (e_bin e1 o e2'). apply st_bin2; auto.
      * right. exists k. apply tr_bin2; auto.
    + left. exists (e_bin e1' o e2). apply st_bin1; auto.
    + right. exists k. apply tr_bin1; auto.
  - (* Case: [{...e1, l: e2}].  Never a value.  Once [e1] is finished,
       canonical forms says it is a record, and the update steps whatever the
       type says (fs_set is total); otherwise a subterm steps or traps. *)
    intros D G e1 l e2 P T R Ht1 IH1 Ht2 IH2 HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk1]]].
    + destruct (canon_record _ _ _ _ Hv1 Ht1) as [fs [R0 [-> [Hrv _]]]].
      destruct (IH2 HG) as [Hv2 | [[e2' Hs2] | [k Hk2]]].
      * left. exists (e_rec (fs_plain (fs_set l e2 fs))). apply st_spread; auto.
      * left. exists (e_spread (e_rec fs) l e2'). apply st_spread2; auto.
      * right. exists k. apply tr_spread2; auto.
    + left. exists (e_spread e1' l e2). apply st_spread1; auto.
    + right. exists k. apply tr_spread1; auto.
  - (* Case: [{...e1, l: e2}] where the base's row lacks [l] by its kind; the
       same steps. *)
    intros D G e1 l e2 T R Ht1 IH1 Hl Ht2 IH2 HG; subst.
    right. destruct (IH1 HG) as [Hv1 | [[e1' Hs1] | [k Hk1]]].
    + destruct (canon_record _ _ _ _ Hv1 Ht1) as [fs [R0 [-> [Hrv _]]]].
      destruct (IH2 HG) as [Hv2 | [[e2' Hs2] | [k Hk2]]].
      * left. exists (e_rec (fs_plain (fs_set l e2 fs))). apply st_spread; auto.
      * left. exists (e_spread (e_rec fs) l e2'). apply st_spread2; auto.
      * right. exists k. apply tr_spread2; auto.
    + left. exists (e_spread e1' l e2). apply st_spread1; auto.
    + right. exists k. apply tr_spread1; auto.
  - (* Case: [restrict e l].  A finished [e] is a record, and the first [l]
       comes out (fs_drop is total). *)
    intros D G e l R0 T R Ht IH Hrm HG; subst.
    right. destruct (IH HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (canon_record _ _ _ _ Hv Ht) as [fs [Rf [-> [Hrv _]]]].
      left. exists (e_rec (fs_plain (fs_drop l fs))). apply st_restrict; auto.
    + left. exists (e_restrict e' l). apply st_restrict1; auto.
    + right. exists k. apply tr_restrict; auto.
  - (* Case: [fold e].  A fold of a finished value is finished; otherwise
       [e] steps or traps. *)
    intros D G e B Hlc Hg Ht IH HG; subst.
    destruct (IH HG) as [Hv | [[e' Hs] | [k Hk]]].
    + left. apply v_fold; auto.
    + right; left. exists (e_fold e'). apply st_fold1; auto.
    + right; right. exists k. apply tr_fold; auto.
  - (* Case: [unfold e].  If [e] is finished, canonical forms says it is a
       fold of a value, and the pair cancels (st_unfold_fold); otherwise [e]
       steps or traps. *)
    intros D G e B Hlc Hg Ht IH HG; subst.
    right. destruct (IH HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (canon_mu _ _ _ _ _ Hv Ht (teq_refl_ott_lemmas _)) as [v' [-> [Hv' _]]].
      left. exists v'. apply st_unfold_fold; auto.
    + left. exists (e_unfold e'). apply st_unfold1; auto.
    + right. exists k. apply tr_unfold; auto.
  - (* Case: [Tag(e)].  A construction around a finished payload is finished;
       otherwise the payload steps or traps. *)
    intros D G w tg e Ts Hlt Ht IH HG; subst.
    destruct (IH HG) as [Hv | [[e' Hs] | [k Hk]]].
    + left. apply v_con; auto.
    + right; left. exists (e_con w tg e'). apply st_con1; auto.
    + right; right. exists k. apply tr_con; auto.
  - (* Case: [match e ...].  Never a value.  If the scrutinee is finished,
       canonical forms says it is a construction of one of the group's tags.
       That tag has an arm, and the arm runs on the payload (st_match_arm);
       or it has none, and then the match must have an else, because a match
       without one names every tag (arms_wf), and the else runs
       (st_match_else).  Otherwise the scrutinee steps or traps. *)
    intros L D G w Ts e ars T Ht IHe Hwf Harm IHarm Hdef IHdef HG; subst.
    right. destruct (IHe HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (canon_grp_spine _ _ _ _ _ Hv Ht) as [tg [v' [-> [Hv' [Hlt _]]]]].
      left. destruct (arms_find tg ars) as [body|] eqn:Hf.
      * exists (open_exp_wrt_exp body v'). apply st_match_arm; auto.
      * destruct (arms_default ars) as [e0|] eqn:Hd.
        -- exists e0. apply st_match_else; auto.
        -- exfalso. destruct Hwf as [_ [_ [Hne | Hall]]].
           ++ apply Hne. exact Hd.
           ++ destruct (in_arms_find ars tg (Hall tg Hlt)) as [b Hb].
              rewrite Hf in Hb. discriminate.
    + left. exists (e_match w e' ars). apply st_match1; auto.
    + right. exists k. apply tr_match; auto.
  - (* FT_nil *) intros; left; auto.
  - (* FT_cons *) intros D G l e T fs R Hty IH1 Hft IH2 HG; subst.
    destruct (IH1 HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (IH2 HG) as [Hrv | [[fs' Hs'] | [k Hk']]].
      * left; auto.
      * right; left. exists (fs_cons l e fs'). apply stf_cons; auto.
      * right; right. exists k. apply trf_cons; auto.
    + right; left. exists (fs_cons l e' fs). apply stf_here; auto.
    + right; right. exists k. apply trf_here; auto.
  - (* FT_meth *) intros D G l e T fs R Hty IH1 Hft IH2 HG; subst.
    destruct (IH1 HG) as [Hv | [[e' Hs] | [k Hk]]].
    + destruct (IH2 HG) as [Hrv | [[fs' Hs'] | [k Hk']]].
      * left; auto.
      * right; left. exists (fs_meth l e fs'). apply stf_meth_cons; auto.
      * right; right. exists k. apply trf_meth_cons; auto.
    + right; left. exists (fs_meth l e' fs). apply stf_meth_here; auto.
    + right; right. exists k. apply trf_meth_here; auto.
Qed.

(* Progress, in its final form: a closed, well-typed program is a value, can
   take a step, or stops with a defined runtime error. *)
Theorem progress : forall D e T,
  typing D nil e T ->
  value e \/ (exists e', step e e') \/ (exists k, traps e k).
Proof. intros D e T H. exact (proj1 progress_mut D nil e T H host_ctx_nil). Qed.

(* Progress for a program that calls the host: its context [G] holds the
   foreign names and nothing else.  A foreign name may trap, so a call never
   leaves the program stuck, whatever the host does. *)
Theorem progress_host : forall D G e T,
  host_ctx G -> typing D G e T ->
  value e \/ (exists e', @hstep G e e') \/ (exists k, @htraps G e k).
Proof. intros D G e T HG H. exact (proj1 progress_mut D G e T H HG). Qed.
