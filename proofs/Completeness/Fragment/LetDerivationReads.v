(* Completeness of algorithm W, stage 7.9g2 (partial): what the generalizing
   [let] reads of the derivation's environment (docs/archive/phase7-proof-plan.md).

   A generalizing [let] types its bound term in the environment
   [extr (ext Dd Vt k) Vr rk], which gives the generalized atoms [Vt] and rows
   [Vr] new sorts and kinds.  The run's state is stated at the derivation's
   environment, so the let case moves a state between the two environments
   when the generalized atoms avoid the images the state mentions.  This file
   holds that move, stated on canonical representatives ([erT]) because a
   conversion can change the field of an absent entry, which no sort reads.

   - [sat_er_loc] and [rkok_er_loc]: a sort or kind is read off the atoms of the
     representative.
   - [LiveG_dd]: the live clauses of [LiveG] move between two derivation
     environments that agree on the atoms of the images' representatives.
   - [CIP_env]: the same for the context relation [CIP].
   - [nv_noqpr]: a type whose presences are all [Unit] has no presence atom, so
     a scheme over such a body quantifies none.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.SatTeq.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Completeness.Core.Generalization.
Require Import Goat.Completeness.Unifier.Sorts.
Require Import Goat.Completeness.Conversion.Representatives.
Require Import Goat.Completeness.Conversion.Schemes.
Require Import Goat.Completeness.Conversion.Live.
Require Import Goat.Completeness.Conversion.ContextRecords.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma sat_er_loc : forall (D D' : denv) k T,
  (forall a, a `in` ftv_typ (erT T) -> D' a = D a) ->
  (forall r, r `in` frv_typ (erT T) -> drk D' r = drk D r) ->
  sat D k T -> sat D' k T.
Proof.
  intros D D' k T Hv Hr Hs.
  apply (sat_teq D' k (erT T) T (proj1 er_teq T)).
  apply (sat_loc D D' k (erT T) Hv Hr).
  exact (sat_teq D k T (erT T) (teq_sym _ _ (proj1 er_teq T)) Hs).
Qed.

Lemma rkok_er_loc : forall (D D' : denv) K R,
  (forall a, a `in` ftv_row (erR R) -> D' a = D a) ->
  (forall r, r `in` frv_row (erR R) -> drk D' r = drk D r) ->
  rkok D K R -> rkok D' K R.
Proof.
  intros D D' K R Hv Hr Hk.
  apply (rkok_req D' K (erR R) R (proj2 er_teq R)).
  apply (rkok_loc D D' K (erR R) Hv Hr).
  exact (rkok_req D K R (erR R) (req_sym _ _ (proj2 er_teq R)) Hk).
Qed.

(* The live clauses read at another derivation environment. *)
Lemma LiveG_dd : forall E F L LR (D Dd Dg : denv) S,
  LiveG E F L LR D Dd S ->
  (forall a, a `in` L -> forall c, c `in` ftv_typ (erT (sT S a)) -> Dg c = Dd c) ->
  (forall a, a `in` L -> forall r, r `in` frv_typ (erT (sT S a)) -> drk Dg r = drk Dd r) ->
  (forall q, q `in` LR -> forall c, c `in` ftv_row (erR (sR S q)) -> Dg c = Dd c) ->
  (forall q, q `in` LR -> forall r, r `in` frv_row (erR (sR S q)) -> drk Dg r = drk Dd r) ->
  LiveG E F L LR D Dg S.
Proof.
  intros E F L LR D Dd Dg S (Hs & Hq & Hb & Hn) A1 A2 B1 B2.
  refine (conj _ (conj _ (conj Hb Hn))).
  - intros a Ha. exact (sat_er_loc Dd Dg _ _ (A1 a Ha) (A2 a Ha) (Hs a Ha)).
  - intros q Hq'. exact (rkok_er_loc Dd Dg _ _ (B1 q Hq') (B2 q Hq') (Hq q Hq')).
Qed.

(* The context relation read at another derivation environment that agrees on
   the atoms and rows of the derivation's context. *)
Lemma CIP_env : forall Pt (Dd Dg : denv) Sg G1 G, CIP Pt Dd Sg G1 G ->
  (forall a, a `in` ftv_ctx G1 -> Dg a = Dd a) -> (forall r, r `in` frv_ctx G1 -> drk Dg r = drk Dd r) ->
  CIP Pt Dg Sg G1 G.
Proof.
  intros Pt Dd Dg Sg G1 G H Hs Hr.
  induction H as [|[x s1] [y sc] G1 G [Hk Hrel] _ IH]; [ constructor | ].
  constructor.
  - simpl in *. split; [ exact Hk | ]. destruct Hrel as [(T1 & T & E1 & E2 & Ht)|Hsch].
    + left. exists T1, T. split; [ exact E1 | split; [ exact E2 | exact Ht ] ].
    + right. unfold SchIP in Hsch |- *. eapply (sch_leQ_env Pt Dd Dg); [ | | exact Hsch ].
      * intros a Ha. apply Hs. apply AtomSetFacts.union_iff. left. exact (ftv_schE_sub _ a Ha).
      * intros r Hrr. apply Hr. apply AtomSetFacts.union_iff. left. exact (frv_schE_sub _ r Hrr).
  - apply IH.
    + intros a Ha. apply Hs. simpl. apply AtomSetFacts.union_iff. right. exact Ha.
    + intros r Ha. apply Hr. simpl. apply AtomSetFacts.union_iff. right. exact Ha.
Qed.

Lemma nv_noqpr : (forall T, nv_no_presence_unifier T -> forall a, ~ qprT a T) /\ (forall R, nvr R -> forall a, ~ qprR a R).
Proof.
  apply typ_row_mutind; cbn [nv_no_presence_unifier nvr qprT qprR]; try (intros; intro Hc; contradiction).
  - intros A IHA B IHB [HA HB] a [H|H]; [ exact (IHA HA a H) | exact (IHB HB a H) ].
  - intros R IH HR a H. exact (IH HR a H).
  - intros w A IH HA a H. exact (IH HA a H).
  - intros l T IHT R IHR [HT HR] a [H|H]; [ exact (IHT HT a H) | exact (IHR HR a H) ].
  - intros l P IHP T IHT R IHR [HP [HT HR]] a [H|[H|H]];
      [ subst P; discriminate H | exact (IHT HT a H) | exact (IHR HR a H) ].
Qed.

(* A scheme over a body with no presence variable asks nothing of an instance's presences. *)
Lemma PresI_nv : forall s st, nv_no_presence_unifier (s_body s) -> PresI s st.
Proof. intros s st Hn a _ Hq. exfalso. exact (proj1 nv_noqpr _ Hn a Hq). Qed.
