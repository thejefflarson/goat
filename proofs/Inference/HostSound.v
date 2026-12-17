(* Soundness of inference in the context of a program's foreign names (phase
   6b).  A term [infer_closed_host] accepts has an elaboration the typing rules
   derive in the host context, and with progress and preservation for the host
   semantics a program so accepted never gets stuck, whatever the host
   returns. *)

From Stdlib Require Import Lia.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Held.Held.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.Sorts.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.HeldSound.
Require Import Goat.Inference.Host.
Require Import Goat.Inference.Held.Statements.
Require Import Goat.Inference.Elaboration.Elab.

Lemma boundary_ap : forall s P, boundary P -> apT s P = P.
Proof.
  intros s P H. destruct P; try contradiction; try reflexivity.
  destruct P; try contradiction. reflexivity.
Qed.

Lemma host_ty_ap : forall s T, host_ty T -> apT s T = T.
Proof.
  intros s T H.
  assert (Harr : forall P R, apT s (typ_Arrow P R) = typ_Arrow (apT s P) (apT s R)) by reflexivity.
  induction H; rewrite Harr, (boundary_ap s P) by assumption.
  - rewrite (boundary_ap s R) by assumption. reflexivity.
  - rewrite IHhost_ty. reflexivity.
Qed.

Lemma boundary_ev : forall P, boundary P -> EvT P.
Proof.
  intros P H. destruct P; try contradiction;
    try (split; intros a Ha; simpl in Ha; fsetdec).
  destruct P; try contradiction.
  split; intros a Ha; simpl in Ha; fsetdec.
Qed.

Lemma host_ty_ev : forall T, host_ty T -> EvT T.
Proof.
  intros T H. induction H; destruct (boundary_ev P H) as [E1 E2];
    [ destruct (boundary_ev R H0) as [F1 F2] | destruct IHhost_ty as [F1 F2] ];
    split; intros a Ha; simpl in Ha;
    apply AtomSetFacts.union_iff in Ha as [Ha|Ha]; auto.
Qed.

Lemma host_env_cons : forall k T Ts,
  host_env_from k (T :: Ts) = (oa k ~ sch_mono T) ++ host_env_from (S k) Ts.
Proof. reflexivity. Qed.

Lemma host_env_dom : forall Ts k a, a `in` dom (host_env_from k Ts) -> exists j, k <= j /\ a = oa j.
Proof.
  induction Ts as [|T rest IH]; intros k a H; [ simpl in H; fsetdec | ].
  rewrite host_env_cons, dom_app in H. simpl in H.
  apply AtomSetFacts.union_iff in H as [H|H].
  - assert (Ha : a = oa k) by fsetdec. exists k. split; [ lia | exact Ha ].
  - destruct (IH _ _ H) as (j & Hj & ->). exists j. split; [ lia | reflexivity ].
Qed.

Lemma oa_inj : forall j k, oa j = oa k -> j = k.
Proof. intros j k H. unfold oa in H. apply idx_atom_inj in H. lia. Qed.

Lemma host_env_uniq : forall Ts k, uniq (host_env_from k Ts).
Proof.
  induction Ts as [|T rest IH]; intros k; [ constructor | ].
  rewrite host_env_cons. apply uniq_app_iff. refine (conj _ (conj (IH _) _)).
  { apply uniq_one. }
  assert (Hn : oa k `notin` dom (host_env_from (S k) rest)).
  { intros Hb. destruct (host_env_dom _ _ _ Hb) as (j & Hj & Heq). apply oa_inj in Heq. lia. }
  unfold disjoint. simpl. fsetdec.
Qed.

Lemma host_env_binds : forall Ts k x s, Forall host_ty Ts ->
  binds x s (host_env_from k Ts) -> exists T, s = sch_mono T /\ host_ty T.
Proof.
  intros Ts k x s HTs. revert k. induction HTs as [|T rest HT HTs IH]; intros k Hb.
  - inversion Hb.
  - rewrite host_env_cons in Hb. apply binds_app_1 in Hb as [Hb|Hb].
    + apply binds_one_iff in Hb as [_ ->]. exists T. split; [ reflexivity | exact HT ].
    + exact (IH _ Hb).
Qed.

Lemma host_env_wf : forall Ts, Forall host_ty Ts -> WfCtx (host_env Ts).
Proof.
  intros Ts HTs. unfold host_env. split; [ apply host_env_uniq | ].
  intros x s Hb. destruct (host_env_binds _ _ _ _ HTs Hb) as (T & -> & HT).
  apply WfSch_mono. exact (host_ty_ev _ HT).
Qed.

Lemma host_env_ap : forall s Ts k, Forall host_ty Ts -> apC s (host_env_from k Ts) = host_env_from k Ts.
Proof.
  intros s Ts k HTs. revert k. induction HTs as [|T rest HT HTs IH]; intros k; [ reflexivity | ].
  rewrite host_env_cons, apC_app, apC_single, IH. unfold apS. simpl. rewrite (host_ty_ap s T HT). reflexivity.
Qed.

Lemma host_env_host : forall Ts, Forall host_ty Ts -> Goat.Soundness.Progress.host_ctx (host_env Ts).
Proof. intros Ts HTs x s Hb. exact (host_env_binds _ _ _ _ HTs Hb). Qed.

Theorem infer_closed_host_sound : forall fuel Ts e D T,
  Forall host_ty Ts -> infer_closed_host fuel Ts e = Some (D, T) ->
  (exists S, supp_ok D S) /\ exists e', typing D (host_env Ts) e' T /\ erase e' = e.
Proof.
  intros fuel Ts e D T HTs H. unfold infer_closed_host in H.
  destruct (infer fuel d_any (host_env Ts) e 0) as [[[[[[s D0] T0] n] e'] Hq]|] eqn:Ei; [|discriminate].
  destruct (dis_top fuel D0 Hq n) as [[[d D1] n1]|] eqn:Ed; [|discriminate].
  inversion H; subst; clear H.
  destruct ((proj1 (infer_sound fuel)) _ _ _ _ _ _ _ _ _ _ Ei (host_env_wf Ts HTs) (d_any_DOk 0))
    as (Gd & _ & HH & Hv & Her & _).
  unfold dis_top in Ed.
  destruct (V_dis _ _ _ _ _ _ _ _ _ _ _ Hv Ed (Good_dok _ _ _ _ _ Gd) HH) as (Gd2 & Hty).
  unfold host_env in *. rewrite !host_env_ap in Hty by exact HTs.
  split; [ destruct (DOk_supp _ _ (Good_dok _ _ _ _ _ Gd2)) as [S HS]; exists S; exact HS | ].
  exists e'. split; [ exact Hty | exact Her ].
Qed.

(* Soundness for a program typed at a kinding environment that constrains
   finitely many atoms, as the algorithm's does. *)
Lemma soundness_host_supp : forall D S G e T e',
  supp_ok D S -> Goat.Soundness.Progress.host_ctx G -> typing D G e T -> @hmultistep G e e' ->
  value e' \/ (exists e'', @hstep G e' e'') \/ (exists k, @htraps G e' k).
Proof.
  intros D S G e T e' HS HG Hty Hms. revert T Hty.
  induction Hms as [ e | e1 e2 e3 Hstep Hms IH ]; intros T Hty.
  - eapply progress_host; eassumption.
  - apply IH with (T := T).
    apply (preservation_host G D S G e1 e2 T);
      [ exact HS | intros x s Hb; exact Hb | exact Hty | exact Hstep ].
Qed.

(* A program the host-context algorithm accepts, over foreign names at
   boundary arrow types, has an elaboration that erases to it and is never
   stuck, whatever values (or traps) the host returns. *)
Theorem infer_closed_host_not_stuck : forall fuel Ts e D T,
  Forall host_ty Ts -> infer_closed_host fuel Ts e = Some (D, T) ->
  exists e', erase e' = e /\ forall e'',
    @hmultistep (host_env Ts) e' e'' ->
    value e'' \/ (exists e3, @hstep (host_env Ts) e'' e3) \/ (exists k, @htraps (host_env Ts) e'' k).
Proof.
  intros fuel Ts e D T HTs H.
  destruct (infer_closed_host_sound _ _ _ _ _ HTs H) as [[S HS] [e' [Hty Her]]].
  exists e'. split; [ exact Her | ].
  intros e'' Hms. exact (soundness_host_supp D S _ e' T e'' HS (host_env_host Ts HTs) Hty Hms).
Qed.
