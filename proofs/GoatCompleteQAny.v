(* Completeness of algorithm W, stage 7.9j (contexts of schemes, stage 7.9k part A): every invented type moves to even
   atoms (docs/design/phase7-proof-plan.md).

   [atyping] (GoatCompleteQAnyRen.v) asks nothing of the atoms its derivation
   names.  [atyping_ctypingQ] converts a derivation to one of [ctypingQ]
   (GoatCompleteQ.v), whose types are even.  At each node the type a rule
   invents is renamed, by an involution that fixes the context and the node's
   own type, to fresh even atoms; the sub-derivations move with it
   ([atyping_ren]) before the induction hypothesis applies.  A conversion step
   keeps a type's atoms ([teq_ats]), so it needs no renaming.

   The context binds schemes.  A swap fixes the context's free atoms ([gats])
   and renames the quantifiers of its schemes with the derivation ([rctx]); the
   renamed context is an alpha-variant of the original ([ctx_alA_swap]), so
   [atyping_al] brings the derivation back to the original context.

   The kinding environment stays pointwise equal to [d_any]: a [let] reads its
   bound variable at the binding's own type, which generalizes no atom, so
   [LEnv] adds nothing and sorts never constrain the renaming.

   [infer_complete_typing_records_any] is the closed headline; it takes any
   derivation of [atyping], whose types need not be even.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatMu.
Require Import Goat.GoatSound.
Require Import Goat.GoatTags.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferSound.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteNf.
Require Import Goat.GoatCompleteFresh.
Require Import Goat.GoatCompleteConv.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSchQ.
Require Import Goat.GoatCompleteQKit.
Require Import Goat.GoatCompleteLetH.
Require Import Goat.GoatCompleteQ.
Require Import Goat.GoatCompleteQCases6.
Require Import Goat.GoatCompletePoly.
Require Import Goat.GoatCompleteQTyping.
Require Import Goat.GoatCompleteQAnySch.
Require Import Goat.GoatCompleteQAnyRen.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

(* ---- the free atoms of a context ---- *)

Definition gats (G : ctx) : atoms := ftv_ctx G `union` frv_ctx G.

Definition GEv (G : ctx) : Prop := EvS (gats G).

Lemma GEv_cons : forall x s G, EvT (s_body s) -> GEv G -> GEv ((x ~ s) ++ G).
Proof.
  intros x s G [H1 H2] HG a Ha. unfold gats in Ha. simpl in Ha.
  apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
  - apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
    + unfold ftv_sch in Ha. apply AtomSetFacts.diff_iff in Ha. exact (H1 a (proj1 Ha)).
    + apply HG. unfold gats. fsetdec.
  - apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha].
    + unfold frv_sch in Ha. apply AtomSetFacts.diff_iff in Ha. exact (H2 a (proj1 Ha)).
    + apply HG. unfold gats. fsetdec.
Qed.

Lemma GEv_nil : GEv nil.
Proof. intros a Ha. exfalso. unfold gats in Ha. simpl in Ha. revert Ha. fsetdec. Qed.

Lemma EvT_ats : forall T, EvT T -> EvS (ats T).
Proof.
  intros T [H1 H2] a Ha. unfold ats in Ha. apply AtomSetFacts.union_iff in Ha.
  destruct Ha as [Ha|Ha]; [ exact (H1 a Ha) | exact (H2 a Ha) ].
Qed.

(* ---- inversions on even types ---- *)

Lemma EvT_spine_inv : forall Ts, EvT (spine Ts) -> Forall EvT Ts.
Proof.
  induction Ts as [|T Ts IH]; intros H; [ constructor | ].
  destruct (EvT_arrow_inv _ _ H) as [H1 H2]. constructor; [ exact H1 | exact (IH H2) ].
Qed.

Lemma EvT_ext_inv : forall l T R, EvT (typ_Record (row_Ext l T R)) -> EvT T /\ EvT (typ_Record R).
Proof.
  intros l T R H. apply EvT_Record in H. destruct (EvR_ext_inv _ _ _ H) as [H1 H2].
  split; [ exact H1 | apply EvT_Record; exact H2 ].
Qed.

Lemma EvT_ext : forall l T R, EvT T -> EvT (typ_Record R) -> EvT (typ_Record (row_Ext l T R)).
Proof. intros l T R H1 H2. apply EvT_Record. apply EvR_ext; [ exact H1 | apply EvT_Record; exact H2 ]. Qed.

(* ---- a chain of conversions is one ---- *)

Lemma atyping_anc : forall D G e T, atyping D G e T -> exists T0, anc D G e T0 /\ teq T0 T.
Proof.
  intros D G e T H. induction H as [ D G e T Ha | D G e T T' H IH Ht ].
  - exists T. split; [ exact Ha | apply teq_refl ].
  - destruct IH as (T0 & Ha & Ht0). exists T0. split; [ exact Ha | exact (teq_trans _ _ _ Ht0 Ht) ].
Qed.

(* ---- the swap at a node ---- *)

Lemma swap_ev : forall (Tn : typ) (Fx : atoms), EvS Fx ->
  exists g, inv g /\ (forall a, a `in` Fx -> g a = a) /\ EvT (rx g Tn).
Proof.
  intros Tn Fx HFx.
  destruct (mk_rename_even (AtomSetImpl.diff (ats Tn) Fx) (Fx `union` ats Tn))
    as (f & N & Hinv & HNB & HNV & HVN & Hfix & HNev).
  assert (HfFx : forall a, a `in` Fx -> f a = a).
  { intros a Ha. apply Hfix.
    - intro Hd. apply AtomSetFacts.diff_iff in Hd. exact (proj2 Hd Ha).
    - intro Hn. apply (HNB a Hn). fsetdec. }
  assert (Hev : forall b, f b `in` ats Tn -> ev b).
  { intros b Hb. destruct (mem_cases (f b) Fx) as [Hf|Hf].
    - pose proof (HfFx _ Hf) as E. rewrite Hinv in E.
      pose proof (HFx _ Hf) as Hv. rewrite <- E in Hv. exact Hv.
    - assert (Hd : f b `in` AtomSetImpl.diff (ats Tn) Fx) by (apply AtomSetFacts.diff_iff; split; assumption).
      pose proof (HVN _ Hd) as Hn. rewrite Hinv in Hn. exact (HNev _ Hn). }
  exists f. refine (conj Hinv (conj HfFx _)). split.
  - intros a Ha. apply (in_ftv_rx f Tn a Hinv) in Ha. apply Hev. unfold ats. fsetdec.
  - intros a Ha. apply (in_frv_rx f Tn a Hinv) in Ha. apply Hev. unfold ats. fsetdec.
Qed.

Lemma swap_node : forall G Tc Tn, GEv G -> EvT Tc ->
  exists g, inv g /\ (forall a, a `in` gats G -> g a = a) /\ rx g Tc = Tc /\ EvT (rx g Tn).
Proof.
  intros G Tc Tn HG HTc.
  destruct (swap_ev Tn (gats G `union` ats Tc)) as (g & Hg & Hfix & HE).
  - intros a Ha. apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha]; [ exact (HG a Ha) | exact (EvT_ats _ HTc a Ha) ].
  - exists g. refine (conj Hg (conj _ (conj _ HE))).
    + intros a Ha. apply Hfix. fsetdec.
    + apply rx_fix. intros a Ha. apply Hfix. fsetdec.
Qed.

(* ---- moving a derivation along a swap ---- *)

Lemma dperm_eq : forall g D, denv_eq D d_any -> denv_eq (dperm g g D) D.
Proof.
  intros g D [H1 H2]. split; intros a; simpl; unfold dperm; simpl.
  - rewrite (H1 (g a)), (H1 a). reflexivity.
  - rewrite (H2 (g a)), (H2 a). reflexivity.
Qed.

Lemma ctx_alA_swap : forall g G, inv g -> (forall a, a `in` gats G -> g a = a) -> ctx_alA (rctx g g G) G.
Proof.
  intros g G Hg Hfix. apply ctx_alA_rctx; [ exact Hg | exact Hg | | ];
    intros a Ha; apply Hfix; unfold gats; fsetdec.
Qed.

Lemma move_node : forall D G e T g, atyping D G e T -> inv g -> (forall a, a `in` gats G -> g a = a) ->
  denv_eq D d_any -> atyping D G e (rx g T).
Proof.
  intros D G e T g H Hg Hfix HD.
  exact (atyping_al _ _ _ _ (atyping_ren g g D G e T Hg Hg H D (dperm_eq g D HD)) G (ctx_alA_swap g G Hg Hfix)).
Qed.

Lemma move_bind : forall D G x T1 e T g, atyping D ((x ~ sch_mono T1) ++ G) e T -> inv g ->
  (forall a, a `in` gats G -> g a = a) -> rx g T = T -> denv_eq D d_any ->
  atyping D ((x ~ sch_mono (rx g T1)) ++ G) e T.
Proof.
  intros D G x T1 e T g H Hg Hfix HT HD.
  pose proof (atyping_ren g g D _ e T Hg Hg H D (dperm_eq g D HD)) as H'.
  change (rxp g g T) with (rx g T) in H'. rewrite HT in H'.
  exact (atyping_al _ _ _ _ H' _ (ctx_alA_cons x _ _ _ _ (sch_alA_rsch_mono g g T1) (ctx_alA_swap g G Hg Hfix))).
Qed.

Lemma move_arms : forall D G w Ts T ars g, aarms D G w Ts T ars -> inv g ->
  (forall a, a `in` gats G -> g a = a) -> rx g T = T -> denv_eq D d_any ->
  aarms D G w (map (rx g) Ts) T ars.
Proof.
  intros D G w Ts T ars g H Hg Hfix HT HD.
  pose proof (proj2 (proj2 (proj2 (atyping_ren_mut g g Hg Hg))) D G w Ts T ars H D (dperm_eq g D HD)) as H'.
  change (rxp g g T) with (rx g T) in H'. rewrite HT in H'.
  exact (proj2 (proj2 (proj2 atyping_al_mut)) D _ w _ T ars H' G (ctx_alA_swap g G Hg Hfix)).
Qed.
