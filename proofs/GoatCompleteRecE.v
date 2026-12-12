(* Completeness of algorithm W, stage 7.8al (sixth slice of the induction): the record case
   and the row-variable cases (docs/design/phase7-proof-plan.md).

   [unify_tD] on two records calls [unify_rD] on their normal forms at [D].  [rec_inv]
   gives that call its hypotheses: the normal forms are in the fragment over the same
   atoms, meet the sort, field and D-lacks conditions, and their images under the old
   substitution are [reqD] (the old [teqD] of the records, moved across [nfR D] by
   [nf_ap_teqD]).  The step the call returns is the records' step.

   [row_var_bind] is [unify_rD]'s variable arms: a row variable bound to a row goes to the
   first route when it does not occur in the row, to the cut route when every occurrence
   is behind a cut entry, and to the spine route when it is the tail behind entries for
   labels its kind lacks.  The last is the one premise the equation does not give: that a
   row the variable survives in is such a spine ([rocc_ex_row r R = true -> spine_lacks D r R],
   the well-kindedness of the spine in [D]); size shows the entries absent, and the kind
   is the run's invariant.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteBindE.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteProdE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsCut.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsBind.

Section Record.

Variable DT : denv.

Lemma rec_inv : forall (D : denv) Sg n R R',
  rkres D DT (sR Sg) ->
  prf R -> prf R' -> atR n R -> atR n R' -> psAr Sg R -> psAr Sg R' ->
  afr DT Sg R -> afr DT Sg R' -> ldR D Sg R -> ldR D Sg R' ->
  teqD DT (apT Sg (typ_Record R)) (apT Sg (typ_Record R')) ->
  prf (nfR D R) /\ prf (nfR D R') /\ atR n (nfR D R) /\ atR n (nfR D R') /\
  psAr Sg (nfR D R) /\ psAr Sg (nfR D R') /\ afr DT Sg (nfR D R) /\ afr DT Sg (nfR D R') /\
  ldR D Sg (nfR D R) /\ ldR D Sg (nfR D R') /\
  reqD DT (apR Sg (nfR D R)) (apR Sg (nfR D R')).
Proof.
  intros D Sg n R R' Hr HR HR' AR AR' PR PR' FR FR' LR LR' H.
  assert (Hld : forall X, prf X -> psAr Sg X -> ldR D Sg X -> ldR D Sg (nfR D X)).
  { intros X HX PX LX.
    pose proof (proj2 (ld_nf D Sg nil (fun p Hp => match Hp with end)) X HX PX LX) as L.
    change (bool_sub nil) with sid in L. rewrite apR_id in L. exact L. }
  assert (Hat : forall X, atR n X -> atR n (nfR D X)).
  { intros X [A1 A2]. split; [ intros x Hx; exact (A1 x (proj2 (nf_ftv_sub D) X x Hx))
                              | intros q Hq; exact (A2 q (proj2 (nf_frv_sub D) X q Hq)) ]. }
  change (apT Sg (typ_Record R)) with (typ_Record (apR Sg R)) in H.
  change (apT Sg (typ_Record R')) with (typ_Record (apR Sg R')) in H.
  destruct (teqD_Record_inv _ _ _ H) as (R2 & E & Hq). injection E as <-.
  refine (conj (proj2 (pf_nf D) R HR) (conj (proj2 (pf_nf D) R' HR') (conj (Hat R AR) (conj (Hat R' AR')
    (conj (proj2 (psA_nf D Sg) R HR PR) (conj (proj2 (psA_nf D Sg) R' HR' PR')
    (conj (proj2 (af_nf DT D Sg Hr) R HR PR FR) (conj (proj2 (af_nf DT D Sg Hr) R' HR' PR' FR')
    (conj (Hld R HR PR LR) (conj (Hld R' HR' PR' LR') _)))))))))).
  eapply reqD_trans; [ exact (proj2 (nf_ap_teqD DT D Sg Hr) R) | ].
  eapply reqD_trans; [ exact Hq | ].
  exact (reqD_sym _ _ _ (proj2 (nf_ap_teqD DT D Sg Hr) R')).
Qed.

End Record.

Section RowVar.

Variable E : geqs.
Variable ht : atom -> gty.
Variable hr : atom -> grow.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hcut : forall P, loop_pres E P -> gevT Sd Sr P = typ_Bool.
Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

(* A row variable bound to a row: the three routes, chosen by where the variable occurs.
   The cut routes read their premise off the program's loops through one generator row
   that simulates both sides (GoatLoopsBind.v). *)
Lemma row_var_bind : forall (D : denv) Sg r R n GR,
  hsimR E ht hr D DT Sd Sr Sg GR (row_Var r) -> hsimR E ht hr D DT Sd Sr Sg GR R -> rgokR r R ->
  (forall l, rk_lacks (drk D r) l = true -> rlacksD D l R = true) ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R ->
  (rocc_ex_row r R = true -> spine_lacks D r R) ->
  reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgF DT D Sg n s D' n' S2 /\
    XR E DT Sd Sr D Sg n s D' S2 (row_Var r) R.
Proof.
  intros D Sg r R n GR Hv HR GK Hlk Hd Hs Hk Hr HRf AR PR FR LR Hev HeR Hsp Hreq.
  destruct (AtomSetImpl.mem r (frv_row R)) eqn:Em; [ assert (Hin : r `in` frv_row R) by (apply AtomSetFacts.mem_iff; exact Em) | assert (Hnot : r `notin` frv_row R) by (intros Hc2; apply AtomSetFacts.mem_iff in Hc2; rewrite Em in Hc2; discriminate Hc2) ].
  - destruct (rocc_ex_row r R) eqn:Ex.
    + destruct (pkg_bind_rowE2E_loops E ht hr DT Sd Sr Hcut Hub D Sg r R n GR Hv HR GK Hlk Hd Hs Hk HRf PR LR
                  (Hsp eq_refl) Hreq) as (s & Eb & Pk & X).
      exists s, D, n, Sg. exact (conj Eb (conj Pk X)).
    + exact (pkg_bind_rowE3_loops E ht hr DT Sd Sr Hcut Hub D Sg r R n GR Hv HR GK Hlk Hd Hs Hk Hr HRf AR PR FR LR
               Hev HeR Ex Hin Hreq).
  - exact (pkg_bind_rowE_X E DT Sd Sr Hub D Sg r R n Hd Hs Hk Hr HRf AR PR FR LR Hev HeR Hnot Hreq).
Qed.

End RowVar.
