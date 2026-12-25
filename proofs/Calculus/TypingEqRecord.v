(* The row a record literal is typed at, read through a conversion
   (docs/design/equi-recursive-conversion.md).

   A conversion may write a presence as any type that unrolls to [Unit] or
   [Bool], and relates entry types only up to [geq_conv_eq].  The row lemmas
   read [req] and the literal presences.  [fields_at] closes the gap: a record
   literal typed at a row equal to [R] is typed at a row [req] to [R] with its
   presences written out ([settled]).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.RowNormalForm.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Presence.
Require Import Goat.Calculus.RecordArithmetic.
Require Import Goat.Calculus.ConvEq.
Require Import Goat.Calculus.TypingEq.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* [settled R R']: [R'] is [R] with each presence replaced by its head, which
   is [Unit] or [Bool]. *)
Inductive settled : row -> row -> Prop :=
 | st_empty : settled row_Empty row_Empty
 | st_var : forall r, settled (row_Var r) (row_Var r)
 | st_ext : forall l T R R', settled R R' -> settled (row_Ext l T R) (row_Ext l T R')
 | st_maybe : forall l P Q T R R',
     hnf P Q -> Q = typ_Unit \/ Q = typ_Bool -> settled R R' ->
     settled (row_Maybe l P T R) (row_Maybe l Q T R').

Definition literal (R : row) : Prop :=
  forall l, Forall (fun e => fst e = typ_Unit \/ fst e = typ_Bool) (raw l R).

Lemma settled_det : forall R R1, settled R R1 -> forall R2, settled R R2 -> R1 = R2.
Proof.
  intros R R1 H. induction H; intros R2 H2; inversion H2; subst; try reflexivity.
  - f_equal. auto.
  - f_equal; [ eapply hnf_det; eassumption | auto ].
Qed.

Lemma settled_literal : forall R R', settled R R' -> literal R'.
Proof.
  intros R R' H. induction H; intros m; try (constructor; fail);
    cbn [raw]; destruct (Nat.eqb m l); try apply IHsettled; constructor; auto.
Qed.

Lemma settled_rrel : forall D R R', settled R R' -> rrel D (geq_conv_eq D) R R'.
Proof.
  intros D R R' H. induction H.
  - apply rrel_refl. apply geq_refl.
  - apply rrel_refl. apply geq_refl.
  - apply rrel_ext; [ apply geq_refl | apply geq_refl | exact IHsettled ].
  - destruct IHsettled as [Ht He]. apply rr_intro; [ exact Ht | ].
    intros m. cbn [raw rtail]. destruct (Nat.eqb m l); [ | apply He ].
    apply er_cons; [ apply geq_hnf; assumption | right; apply geq_refl | apply He ].
Qed.

Lemma settled_presence : forall P Q k, hnf P Q -> P = typ_Bool \/ k -> Q = typ_Bool \/ k.
Proof.
  intros P Q k H [E | Hk]; [ left | right; exact Hk ].
  subst P. exact (hnf_nmu_eq typ_Bool _ I H).
Qed.

Lemma rsat_settled : forall D k R R', settled R R' -> rsat D k R -> rsat D k R'.
Proof.
  intros D k R R' H. induction H; simpl; intros Hs; try assumption.
  - destruct Hs. split; auto.
  - destruct Hs. split; [ eapply settled_presence; eassumption | auto ].
Qed.

Lemma row_sig_settled : forall D o R R', settled R R' -> row_sig D o R -> row_sig D o R'.
Proof.
  intros D o R R' H. induction H; simpl; intros Hs; try assumption.
  - destruct Hs. split; auto.
  - destruct Hs. split; [ eapply settled_presence; eassumption | auto ].
Qed.

Lemma rlacksD_settled : forall D l R R', settled R R' -> rlacksD D l R = true -> rlacksD D l R' = true.
Proof.
  intros D l R R' H. induction H; cbn [rlacksD]; intros Hl; try assumption.
  - apply Bool.andb_true_iff in Hl as [-> Hl]. auto.
  - destruct (Nat.eqb l l0); [ | auto ].
    apply Bool.andb_true_iff in Hl as [Ha Hl]. destruct P; try discriminate Ha.
    rewrite (hnf_nmu_eq typ_Bool _ I H). cbn [is_abs andb]. auto.
Qed.

Lemma rm_settled : forall l R R' T R0, settled R R' -> rm l R T R0 ->
  exists R0', rm l R' T R0' /\ settled R0 R0'.
Proof.
  intros l R R' T R0 H. revert T R0. induction H; intros T0 S Hrm.
  - exfalso. eapply rm_empty_inv; eassumption.
  - exfalso. eapply rm_var_inv; eassumption.
  - destruct (rm_ext_inv _ _ _ _ _ _ Hrm) as [(<- & <- & <-) | (Hne & R2 & E & ->)].
    + exists R'. split; [ apply rm_ext_here | assumption ].
    + destruct (IHsettled _ _ E) as (S' & E' & HS).
      exists (row_Ext l0 T S'). split; [ apply rm_ext_skip; assumption | constructor; exact HS ].
  - destruct (rm_maybe_inv _ _ _ _ _ _ _ Hrm) as [(<- & -> & <- & <-) | (Hne & R2 & E & ->)].
    + exists R'. split; [ | assumption ].
      rewrite (hnf_nmu_eq typ_Unit _ I H). apply rm_maybe_here.
    + destruct (IHsettled _ _ E) as (S' & E' & HS).
      exists (row_Maybe l0 Q T S'). split; [ apply rm_maybe_skip; assumption | constructor; assumption ].
Qed.

Lemma settled_exists : forall R,
  (forall l, Forall (fun e => hnf (fst e) typ_Unit \/ hnf (fst e) typ_Bool) (raw l R)) ->
  exists R', settled R R'.
Proof.
  intros R. induction R as [ | r | l T R IH | l P T R IH ]; intros H.
  - eexists. constructor.
  - eexists. constructor.
  - destruct IH as [R' HR'].
    + intros m. specialize (H m). cbn [raw] in H.
      destruct (Nat.eqb m l); [ inversion H; assumption | exact H ].
    + eexists. constructor. exact HR'.
  - destruct IH as [R' HR'].
    + intros m. specialize (H m). cbn [raw] in H.
      destruct (Nat.eqb m l); [ inversion H; assumption | exact H ].
    + specialize (H l). cbn [raw] in H. rewrite Nat.eqb_refl in H.
      inversion H as [ | x xs [Hu | Hb] ]; subst; eexists; constructor; eauto.
Qed.

(* A record literal's row has plain fields only. *)
Lemma field_typing_eq_present : forall D G fs R, field_typing_eq D G fs R ->
  forall l, Forall (fun e => fst e = typ_Unit) (raw l R).
Proof.
  intros D G fs R H. induction H using field_typing_eq_mut with
    (P := fun D G e T _ => True); intros; auto; try (constructor; fail);
    cbn [raw]; destruct (Nat.eqb _ _); auto.
Qed.

Lemma dropT_absent : forall es, Forall (fun e => is_abs (fst e) = true) es -> dropT es = [].
Proof.
  intros es H. induction H as [ | e es He _ IH ]; [ reflexivity | ].
  cbn [dropT]. rewrite IH. unfold cons_d. rewrite He. reflexivity.
Qed.

(* One field: the entry of [Q] that matches it, brought to the front. *)
Lemma field_at : forall D G l e T R Q,
  typing_eq D G e T -> rrel D (geq_conv_eq D) (row_Ext l T R) Q -> literal Q ->
  exists T' Q0, typing_eq D G e T' /\ rrel D (geq_conv_eq D) R Q0 /\ literal Q0
                /\ req (row_Ext l T' Q0) Q.
Proof.
  intros D G l e T R Q He [Ht Hr] Hlit.
  pose proof (Hr l) as Hl. cbn [raw rtail] in Hl. rewrite Nat.eqb_refl in Hl.
  inversion Hl as [ es es' Ha _ _ | P0 T0 P T' es es' HP HT Hrest E1 E2 ]; subst.
  { inversion Ha as [ | x xs Hab ]; subst. unfold absent in Hab. cbn [fst] in Hab.
    pose proof (hnf_nmu_eq typ_Unit _ I Hab) as E. discriminate E. }
  assert (Hnb : ~ hnf typ_Unit typ_Bool).
  { intros Hb. pose proof (hnf_nmu_eq typ_Unit _ I Hb) as E. discriminate E. }
  assert (EP : P = typ_Unit).
  { pose proof (Hlit l) as F. rewrite <- E2 in F. inversion F as [ | x xs [E | E] ]; subst;
      [ exact E | ]. cbn [fst] in E. subst P.
    exfalso. apply Hnb, (geq_keeps_absent D _ _ HP), hnf_here. exact I. }
  subst P. destruct HT as [[Hb _] | HT]; [ contradiction | ].
  destruct (extract_req l Q typ_Unit T' es' (eq_sym E2)) as (Q0 & Hq & Ht0 & Hr0 & Hm0).
  exists T', Q0. split; [ eapply TQ_Conv; eassumption | split; [ | split ] ].
  - apply rr_intro; [ cbn [rtail] in Ht; congruence | ]. intros m.
    destruct (Nat.eq_dec m l) as [-> | Hne].
    + rewrite Hr0. exact Hrest.
    + rewrite (Hm0 m Hne). specialize (Hr m). cbn [raw rtail] in Hr.
      apply Nat.eqb_neq in Hne. rewrite Hne in Hr. exact Hr.
  - intros m. destruct (Nat.eq_dec m l) as [-> | Hne].
    + rewrite Hr0. pose proof (Hlit l) as F. rewrite <- E2 in F. inversion F; assumption.
    + rewrite (Hm0 m Hne). apply Hlit.
  - eapply req_trans; [ apply req_sym, req_pre | apply req_sym; exact Hq ].
Qed.

(* A row with no plain field, and none to match. *)
Lemma req_empty_filled : forall D Q,
  rrel D (geq_conv_eq D) row_Empty Q -> literal Q -> req row_Empty Q.
Proof.
  intros D Q [Ht Hr] Hlit. cbn [rtail] in Ht. apply req_iff_nf. split; [ exact Ht | ].
  intros l. unfold ents. rewrite <- Ht. cbn [raw rtail ents_t dropT].
  rewrite dropT_absent; [ constructor | ].
  assert (Ha : Forall absent (raw l Q))
    by exact (proj1 (erel_absent _ _ _ _ (geq_keeps_absent D) (Hr l)) (Forall_nil _)).
  pose proof (Hlit l) as F. rewrite Forall_forall in Ha, F |- *. intros x Hx.
  destruct (F x Hx) as [E | E]; rewrite E; [ | reflexivity ].
  specialize (Ha x Hx). unfold absent in Ha. rewrite E in Ha.
  pose proof (hnf_nmu_eq typ_Unit _ I Ha) as Eb. discriminate Eb.
Qed.

Lemma fields_at : forall D G fs Rf, field_typing_eq D G fs Rf ->
  forall Q, rrel D (geq_conv_eq D) Rf Q -> literal Q ->
  exists Rm, field_typing_eq D G fs Rm /\ req Rm Q.
Proof.
  intros D G fs. revert D G.
  induction fs as [ | l e fs IH | l e fs IH ]; intros D G Rf H Q Hfill Hlit;
    inversion H; subst.
  - exists row_Empty. split; [ exact H | eapply req_empty_filled; eassumption ].
  - edestruct field_at as (T' & Q0 & He & Hf0 & Hl0 & Hq); try eassumption.
    edestruct IH as (Rm & Hm & Hrm); try eassumption.
    exists (row_Ext l T' Rm). split; [ apply FQ_cons_typing_eq; assumption | ].
    eapply req_trans; [ apply req_head; [ apply teq_refl | exact Hrm ] | exact Hq ].
  - edestruct field_at as (T' & Q0 & He & Hf0 & Hl0 & Hq); try eassumption.
    edestruct IH as (Rm & Hm & Hrm); try eassumption.
    exists (row_Ext l T' Rm). split; [ apply FQ_meth; assumption | ].
    eapply req_trans; [ apply req_head; [ apply teq_refl | exact Hrm ] | exact Hq ].
Qed.

(* The record inversion the safety proof runs on. *)
Theorem record_retype : forall D G fs Rf R,
  field_typing_eq D G fs Rf -> geq_conv_eq D (typ_Record Rf) (typ_Record R) ->
  exists R' Rm, settled R R' /\ field_typing_eq D G fs Rm /\ req Rm R'.
Proof.
  intros D G fs Rf R Hf Hg.
  destruct (settled_exists R) as (R' & HR').
  { destruct (geq_Record_inv _ _ _ Hg) as [_ He]. intros l.
    pose proof (field_typing_eq_present _ _ _ _ Hf l) as Hp.
    induction (He l) as [ es es' _ Ha _ | P T P' T' es es' HP _ _ IH ].
    - eapply Forall_impl; [ | exact Ha ]. intros e Hb. right. exact Hb.
    - inversion Hp as [ | x xs E Hp' ]; subst. cbn [fst] in E. subst P.
      constructor; [ left | apply IH; exact Hp' ]. cbn [fst].
      destruct (geq_hnf_hrel _ _ _ _ HP (hnf_here typ_Unit I)) as (H' & Hh & J).
      inversion J; subst. exact Hh. }
  destruct (fields_at _ _ _ _ Hf R') as (Rm & Hm & Hq).
  - apply geq_Record_inv. eapply geq_trans; [ exact Hg | apply geq_record, settled_rrel; exact HR' ].
  - eapply settled_literal; exact HR'.
  - exists R', Rm. auto.
Qed.

Lemma geq_settled : forall D R R', settled R R' -> geq_conv_eq D (typ_Record R') (typ_Record R).
Proof. intros. apply geq_sym, geq_record, settled_rrel. assumption. Qed.
