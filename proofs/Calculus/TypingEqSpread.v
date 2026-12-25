(* Spread and restrict for [typing_eq] (the counterpart of Calculus/SpreadRestrict.v): the
   inversions, and the two typing facts preservation needs.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Presence.
Require Import Goat.Calculus.RecordArithmetic.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.SpreadRestrict.
Require Import Goat.Calculus.ConvEq.
Require Import Goat.Calculus.TypingEq.
Require Import Goat.Calculus.TypingEqRecord.
Require Import Goat.Soundness.TypingEqMeta.
Require Import Stdlib.Lists.List.

Require Import Goat.Calculus.Conversion.
Require Import Stdlib.Lists.List.

Lemma spread_inv_q : forall D G e1 l e2 T,
  typing_eq D G (e_spread e1 l e2) T ->
  exists T0 R, typing_eq D G e2 T0 /\ geq_conv_eq D (typ_Record (row_Ext l T0 R)) T /\
    ((exists P, typing_eq D G e1 (typ_Record (row_Maybe l P T0 R))) \/
     (typing_eq D G e1 (typ_Record R) /\ rlacksD D l R = true)).
Proof.
  intros D G e1 l e2 T H. remember (e_spread e1 l e2) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [T0 [R [H1 [H2 H3]]]].
    exists T0, R. repeat split; try assumption. eauto using geq_trans.
  - (* TQ_Spread *) inversion He; subst. exists T, R.
    repeat split; [ eassumption | apply geq_refl | left; eexists; eassumption ].
  - (* TQ_SpreadL *) inversion He; subst. exists T, R.
    repeat split; [ eassumption | apply geq_refl | right; split; eassumption ].
Qed.

Lemma restrict_inv_q : forall D G e l T,
  typing_eq D G (e_restrict e l) T ->
  exists R0 T0 R, typing_eq D G e (typ_Record R0) /\ rm l R0 T0 R /\
    geq_conv_eq D (typ_Record R) T.
Proof.
  intros D G e l T H. remember (e_restrict e l) as e0 eqn:He.
  induction H; try discriminate He.
  - (* TQ_Conv_teq *) destruct (IHtyping_eq He) as [R0 [T0 [R [H1 [H2 H3]]]]].
    exists R0, T0, R. repeat split; try assumption. eauto using geq_trans.
  - (* TQ_Restrict *) inversion He; subst. do 3 eexists.
    repeat split; try eassumption; apply geq_refl.
Qed.
(* The row of a record literal is a plain spine. *)
Lemma field_typing_eq_plain : forall D G fs R,
  field_typing_eq D G fs R -> nmaybe R = 0.
Proof. intros D G fs R H. induction H; simpl; auto. Qed.

(* A field that is there is in the row. *)
Lemma lookup_pi_q : forall D G fs R l e,
  field_typing_eq D G fs R -> lookup_first l fs = Some e ->
  exists T rest, pi l R = T :: rest.
Proof.
  intros D G fs R l e H. induction H as [D0 G0 Hu | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH];
    intros Hl; simpl in *.
  - discriminate.
  - destruct (Nat.eqb l l1) eqn:E.
    + exists T1, (pi l R1). reflexivity.
    + exact (IH Hl).
  - destruct (Nat.eqb l l1) eqn:E.
    + exists T1, (pi l R1). reflexivity.
    + exact (IH Hl).
Qed.

Lemma field_typing_eq_replace : forall D G fs R l v T,
  field_typing_eq D G fs R -> (exists e, lookup_first l fs = Some e) ->
  typing_eq D G v T -> field_typing_eq D G (fs_replace l v fs) (row_replace l T R).
Proof.
  intros D G fs R l v T H. induction H as [D0 G0 Hu | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH];
    intros [e Hl] Hv; simpl in *.
  - discriminate.
  - destruct (Nat.eqb l l1) eqn:E; simpl.
    + apply FQ_cons_typing_eq; assumption.
    + apply FQ_cons_typing_eq; [ assumption | apply IH; [ exists e; exact Hl | exact Hv ] ].
  - destruct (Nat.eqb l l1) eqn:E; simpl.
    + apply FQ_cons_typing_eq; assumption.
    + apply FQ_meth; [ assumption | apply IH; [ exists e; exact Hl | exact Hv ] ].
Qed.

Lemma row_replace_req_q : forall D G fs R l T T0 rest,
  field_typing_eq D G fs R -> pi l R = T0 :: rest -> teq T0 T ->
  req (row_replace l T R) R.
Proof.
  intros D G fs R l T T0 rest H. revert T0 rest.
  induction H as [D0 G0 Hu | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH];
    intros T0' rest' Hpi Hq; simpl in *.
  - discriminate.
  - destruct (Nat.eqb l l1) eqn:E; simpl.
    + inversion Hpi; subst. apply req_head; [ apply teq_sym; assumption | apply req_refl ].
    + apply req_head; [ apply teq_refl | eapply IH; eassumption ].
  - destruct (Nat.eqb l l1) eqn:E; simpl.
    + inversion Hpi; subst. apply req_head; [ apply teq_sym; assumption | apply req_refl ].
    + apply req_head; [ apply teq_refl | eapply IH; eassumption ].
Qed.


Lemma nfR_row_replace_q : forall D G fs R l T,
  field_typing_eq D G fs R ->
  nfR D (row_replace l T R) = row_replace l (nfT D T) (nfR D R).
Proof.
  intros D G fs R l T H.
  induction H as [D0 G0 Hu | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH | D0 G0 l1 e1 T1 fs1 R1 Hty Hft IH].
  - reflexivity.
  - cbn [row_replace nfR]. destruct (Nat.eqb l l1) eqn:E; cbn [nfR];
      [ reflexivity | rewrite IH; reflexivity ].
  - cbn [row_replace nfR]. destruct (Nat.eqb l l1) eqn:E; cbn [nfR];
      [ reflexivity | rewrite IH; reflexivity ].
Qed.
(* Preservation of a spread of a record literal. *)
Lemma spread_step_typing_q : forall D G fs l v P T R,
  typing_eq D G (e_rec fs) (typ_Record (row_Maybe l P T R)) -> typing_eq D G v T ->
  typing_eq D G (e_rec (fs_plain (fs_set l v fs))) (typ_Record (row_Ext l T R)).
Proof.
  intros D G fs l v P T R Hty Hv.
  destruct (rec_inv_ok_q _ _ _ _ Hty) as [Rg [Hg [_ [Hd Hteq]]]].
  destruct (record_retype _ _ _ _ _ Hg Hteq) as (X & Rf & Hst & Hft & Hq0).
  inversion Hst as [ | | | l0 P0 Q T0 R1 R' _ _ Hst' ]; subst l0 P0 T0 R1 X.
  eapply TQ_Conv; [ | apply geq_settled, st_ext; exact Hst' ].
  apply (req_reqD D) in Hq0. rename Hq0 into Hreq.
  destruct (presence_invD D Rf l Q T R' (field_typing_eq_plain _ _ _ _ Hft) Hreq)
    as [-> | [-> [Hr Hpi]]].
  - (* an update *)
    assert (Hex : req (nfR D Rf) (row_Ext l (nfT D T) (nfR D R'))).
    { eapply req_trans; [ exact Hreq | ]. rewrite nfR_maybe. cbn [is_abs andb nfT]. cbv iota.
      apply req_pre. }
    destruct (req_surface _ _ _ _ Hex) as [T0 [rest [Hpin Hq]]].
    pose proof Hpin as Hpi. rewrite pi_nf in Hpi.
    destruct (map_cons_inv _ _ _ _ _ _ Hpi) as [T1 [rest1 [Hpi1 [E1 _]]]].
    destruct (field_lookup_some_q _ _ _ _ _ _ _ Hft Hpi1) as [e0 [Hl _]].
    unfold fs_set. rewrite Hl.
    eapply TQ_ConvD.
    + apply TQ_Record; [ | apply no_meth_plain | rewrite labels_plain, labels_replace; exact Hd ].
      apply field_typing_eq_fs_plain. apply field_typing_eq_replace; [ exact Hft | exists e0; exact Hl | exact Hv ].
    + apply teqD_Record. rewrite (nfR_row_replace_q _ _ _ _ _ _ Hft), nfR_ext.
      eapply req_trans; [ | exact Hex ].
      eapply row_replace_req_q; [ apply field_typing_eq_nf; exact Hft | exact Hpin | exact Hq ].
  - (* an extension *)
    assert (Hl : lookup_first l fs = None).
    { destruct (lookup_first l fs) as [e|] eqn:E; [ | reflexivity ].
      destruct (lookup_pi_q _ _ _ _ _ _ Hft E) as [T0 [rest Hp]].
      rewrite Hpi in Hp. discriminate. }
    unfold fs_set. rewrite Hl.
    eapply TQ_ConvD.
    + apply TQ_Record; [ | apply no_meth_plain | ].
      * apply field_typing_eq_fs_plain. apply FQ_cons_typing_eq; eassumption.
      * rewrite labels_plain. cbn [fs_labels]. constructor; [ apply lookup_first_none_labels; exact Hl | exact Hd ].
    + apply teqD_Record. rewrite !nfR_ext. apply req_head; [ apply teq_refl | exact Hr ].
Qed.

(* Preservation of a restrict of a record literal. *)
Lemma restrict_step_typing_q : forall D G fs l R0 T R,
  typing_eq D G (e_rec fs) (typ_Record R0) -> rm l R0 T R ->
  typing_eq D G (e_rec (fs_plain (fs_drop l fs))) (typ_Record R).
Proof.
  intros D G fs l R0 T R Hty Hrm.
  destruct (rec_inv_ok_q _ _ _ _ Hty) as [Rg [Hg [_ [Hd Hteq]]]].
  destruct (record_retype _ _ _ _ _ Hg Hteq) as (X & Rf & Hst & Hft & Hq0).
  destruct (rm_settled _ _ _ _ _ Hst Hrm) as (S & HrmS & HstS).
  eapply TQ_Conv; [ | apply geq_settled; exact HstS ].
  apply (req_reqD D) in Hq0. unfold reqD in Hq0.
  destruct (rm_req _ _ (req_sym _ _ Hq0) _ _ _ (rm_nf D _ _ _ _ HrmS)) as [T' [R' [Hrm' [_ Hq]]]].
  eapply TQ_ConvD.
  - apply TQ_Record; [ | apply no_meth_plain | rewrite labels_plain; apply nodup_labels_drop; exact Hd ].
    apply field_typing_eq_fs_plain. eapply field_typing_eq_drop; [ apply field_typing_eq_nf; exact Hft | exact Hrm' ].
  - apply teqD_Record. pose proof (req_reqD D _ _ (req_sym _ _ Hq)) as H2.
    unfold reqD in H2. rewrite nfR_idem in H2. exact H2.
Qed.

(* Preservation of a spread whose base row lacks the label by its kind: the
   base is a record literal, so it carries no field for the label either. *)
Lemma spread_step_typing_L_q : forall D G fs l v T R,
  typing_eq D G (e_rec fs) (typ_Record R) -> rlacksD D l R = true -> typing_eq D G v T ->
  typing_eq D G (e_rec (fs_plain (fs_set l v fs))) (typ_Record (row_Ext l T R)).
Proof.
  intros D G fs l v T R Hty Hl Hv.
  destruct (rec_inv_ok_q _ _ _ _ Hty) as [Rg [Hg [_ [Hd Hteq]]]].
  destruct (record_retype _ _ _ _ _ Hg Hteq) as (R' & Rf & Hst & Hft & Hq0).
  eapply TQ_Conv; [ | apply geq_settled, st_ext; exact Hst ].
  apply (rlacksD_settled _ _ _ _ Hst) in Hl.
  apply (req_reqD D) in Hq0. rename Hq0 into Hreq. unfold reqD in Hreq.
  assert (Hpi : pi l Rf = nil).
  { pose proof (req_pi _ _ Hreq l) as Hp.
    rewrite (rlacksD_pi D l (nfR D R')) in Hp by (rewrite nf_rlacksD; exact Hl).
    pose proof (Forall2_nil_r _ _ _ _ Hp) as H0. rewrite pi_nf in H0. exact (map_nil_inv _ _ _ _ H0). }
  assert (Hlk : lookup_first l fs = None).
  { destruct (lookup_first l fs) as [e|] eqn:E; [ | reflexivity ].
    destruct (lookup_pi_q _ _ _ _ _ _ Hft E) as [T0 [rest Hp]].
    rewrite Hpi in Hp. discriminate. }
  unfold fs_set. rewrite Hlk.
  eapply TQ_ConvD.
  - apply TQ_Record; [ | apply no_meth_plain | ].
    + apply field_typing_eq_fs_plain. apply FQ_cons_typing_eq; eassumption.
    + rewrite labels_plain. cbn [fs_labels]. constructor; [ apply lookup_first_none_labels; exact Hlk | exact Hd ].
  - apply teqD_Record. rewrite !nfR_ext. apply req_head; [ apply teq_refl | exact Hreq ].
Qed.

