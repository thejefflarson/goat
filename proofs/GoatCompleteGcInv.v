(* Completeness of algorithm W, stage 7.8w: the group-contents invariant of a run
   (docs/design/phase7-proof-plan.md).

   [nfT] does not enter a tag group, so an entry the target substitution makes absent
   that sits in a group's contents survives normalization.  [ngc S T] says no group of
   [T] has such an entry ([GoatCompleteBindN.v]); [gokT]/[ngR] ask the same of the
   factorization and of the rewrite.  This file proves what the premise needs to travel
   with a run:

   - [ngc_ap] pulls [ngc] back along a step, as [ldT_ap] does [ldT]: the entries of the
     type are read through [is_abs_pull], the entries of the images through the premises
     on the images ([gimg] names the ones inside a group).  [GcI_comp] composes two steps.
   - [ngc_nf] and [ngc_bs]: the normalization and the [Bool] decision W applies to a type
     before it binds keep [ngc].
   - the group-free fragment, where the premise holds for nothing: [unify_tD_ngsub] says
     every substitution a run on group-free types builds has group-free images, so
     [ngR], [gokT] and [ngc] are met by every type of such a run.

   What a run cannot give is the premise on the images inside a group: it says the target
   substitution does not make an entry absent inside a tag group, and nothing in the
   unifier's steps decides that.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteBindN.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- the premise on the images inside a group ---- *)

(* The images of the atoms inside the contents of the groups of [T] have no absent entry. *)
Fixpoint gimg (S3 s : sub) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => gimg S3 s A /\ gimg S3 s B
  | typ_Record R => gimgR S3 s R
  | typ_Grp _ A => (forall x, x `in` ftv_typ A -> noabsT S3 (sT s x)) /\
                   (forall q, q `in` frv_typ A -> noabsR S3 (sR s q))
  | _ => True
  end
with gimgR (S3 s : sub) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => gimg S3 s T /\ gimgR S3 s R'
  | row_Maybe _ _ T R' => gimg S3 s T /\ gimgR S3 s R'
  | _ => True
  end.

Section Pull.

Variable DT : denv.

(* An entry that is present after a step was present before: the converse of
   [is_abs_pull]. *)
Lemma noabsT_ap : forall S2 S3 s,
  (forall T, pf T -> noabsT S2 T ->
     (forall x, x `in` ftv_typ T -> teqD DT (sT S2 x) (apT S3 (sT s x)) /\ noabsT S3 (sT s x)) ->
     (forall q, q `in` frv_typ T -> noabsR S3 (sR s q)) -> noabsT S3 (apT s T)) /\
  (forall R, prf R -> noabsR S2 R ->
     (forall x, x `in` ftv_row R -> teqD DT (sT S2 x) (apT S3 (sT s x)) /\ noabsT S3 (sT s x)) ->
     (forall q, q `in` frv_row R -> noabsR S3 (sR s q)) -> noabsR S3 (apR s R)).
Proof.
  intros S2 S3 s. unfold apT, apR. apply typ_row_mutind; simpl; try (intros; exact I);
    try (intros; contradiction).
  - intros A IHA B IHB [HA HB] [NA NB] Hx Hq. split;
      [ apply IHA; [ exact HA | exact NA | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHB; [ exact HB | exact NB | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros R IH HR NR Hx Hq. exact (IH HR NR Hx Hq).
  - intros a _ _ Hx Hq. exact (proj2 (Hx a ltac:(fsetdec))).
  - intros w B IH [HB _] NB Hx Hq. exact (IH HB NB Hx Hq).
  - intros r _ _ Hx Hq. exact (Hq r ltac:(fsetdec)).
  - intros l T IHT R IHR [HT HR] [NT NR] Hx Hq. split;
      [ apply IHT; [ exact HT | exact NT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHR; [ exact HR | exact NR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros l P IHP T IHT R IHR [HP [HT HR]] [NP [NT NR]] Hx Hq. refine (conj _ (conj _ _)).
    + change (is_abs (apT S3 (apT s P)) = false).
      apply Bool.not_true_is_false. intros Ea.
      rewrite (is_abs_pull DT S2 S3 s P HP (fun x Hx' => proj1 (Hx x ltac:(fsetdec))) Ea) in NP.
      discriminate NP.
    + apply IHT; [ exact HT | exact NT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ].
    + apply IHR; [ exact HR | exact NR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ].
Qed.

(* The group premise travels back along a step when the images of the atoms outside the
   groups meet it, and the images of the atoms inside a group meet the stronger premise. *)
Lemma ngc_ap : forall S2 S3 s,
  (forall T, pf T -> ngc S2 T -> gimg S3 s T ->
     (forall x, x `in` ftv_typ T -> teqD DT (sT S2 x) (apT S3 (sT s x)) /\ ngc S3 (sT s x)) ->
     (forall q, q `in` frv_typ T -> ngcR S3 (sR s q)) -> ngc S3 (apT s T)) /\
  (forall R, prf R -> ngcR S2 R -> gimgR S3 s R ->
     (forall x, x `in` ftv_row R -> teqD DT (sT S2 x) (apT S3 (sT s x)) /\ ngc S3 (sT s x)) ->
     (forall q, q `in` frv_row R -> ngcR S3 (sR s q)) -> ngcR S3 (apR s R)).
Proof.
  intros S2 S3 s. unfold apT, apR. apply typ_row_mutind; simpl; try (intros; exact I);
    try (intros; contradiction).
  - intros A IHA B IHB [HA HB] [NA NB] [GA GB] Hx Hq. split;
      [ apply IHA; [ exact HA | exact NA | exact GA | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHB; [ exact HB | exact NB | exact GB | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros R IH HR NR GR Hx Hq. exact (IH HR NR GR Hx Hq).
  - intros a _ _ _ Hx Hq. exact (proj2 (Hx a ltac:(fsetdec))).
  - intros w B IH [HB _] NB [Gx Gq] Hx Hq.
    exact (proj1 (noabsT_ap S2 S3 s) B HB NB
             (fun x Hx' => conj (proj1 (Hx x Hx')) (Gx x Hx')) Gq).
  - intros r _ _ _ Hx Hq. exact (Hq r ltac:(fsetdec)).
  - intros l T IHT R IHR [HT HR] [NT NR] [GT GR] Hx Hq. split;
      [ apply IHT; [ exact HT | exact NT | exact GT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHR; [ exact HR | exact NR | exact GR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros l P IHP T IHT R IHR [HP [HT HR]] [NT NR] [GT GR] Hx Hq. split;
      [ apply IHT; [ exact HT | exact NT | exact GT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHR; [ exact HR | exact NR | exact GR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
Qed.

(* ---- the run invariant ---- *)

(* The images of the old atoms meet the group premise under the substitution that is
   left to find. *)
Definition GcI (S2 s : sub) (n : nat) : Prop :=
  (forall x, old n x -> ngc S2 (sT s x)) /\ (forall q, old n q -> ngcR S2 (sR s q)).

Lemma GcI_id : forall S n, GcI S sid n.
Proof. intros S n. split; intros; exact I. Qed.

(* Two steps compose.  The premise of the second step on the atoms inside the groups of the
   first step's images ([gimg]) is the one fact a run does not give: see the file header. *)
Lemma GcI_comp : forall Sg n s1 D1 n1 S2 s2 D2 n2 S3,
  PkgD DT Sg n s1 D1 n1 S2 -> PkgD DT S2 n1 s2 D2 n2 S3 ->
  GcI S2 s1 n -> GcI S3 s2 n1 ->
  (forall x, old n x -> gimg S3 s2 (sT s1 x)) ->
  (forall q, old n q -> gimgR S3 s2 (sR s1 q)) ->
  GcI S3 (scomp s2 s1) n.
Proof.
  intros Sg n s1 D1 n1 S2 s2 D2 n2 S3 P1 P2 [G1x G1q] [G2x G2q] Gx Gq.
  destruct P1 as (Hl1 & Hd1 & Ht1 & Hk1 & Hx1 & Hq1 & _).
  destruct P2 as (Hl2 & Hd2 & Ht2 & Hk2 & Hx2 & Hq2 & _).
  split.
  - intros x Hx. destruct (Hx1 x Hx) as (Hpf & [Ha1 Ha2] & _ & _).
    change (ngc S3 (apT s2 (sT s1 x))).
    refine (proj1 (ngc_ap S2 S3 s2) _ Hpf (G1x x Hx) (Gx x Hx) _ _).
    + intros y Hy. destruct (Hx2 y (Ha1 y Hy)) as (_ & _ & _ & F).
      exact (conj F (G2x y (Ha1 y Hy))).
    + intros q Hq. exact (G2q q (Ha2 q Hq)).
  - intros q Hq. destruct (Hq1 q Hq) as (Hpf & [Ha1 Ha2] & _ & _).
    change (ngcR S3 (apR s2 (sR s1 q))).
    refine (proj2 (ngc_ap S2 S3 s2) _ Hpf (G1q q Hq) (Gq q Hq) _ _).
    + intros y Hy. destruct (Hx2 y (Ha1 y Hy)) as (_ & _ & _ & F).
      exact (conj F (G2x y (Ha1 y Hy))).
    + intros q' Hq'. exact (G2q q' (Ha2 q' Hq')).
Qed.

End Pull.

(* ---- the normalization keeps the premise ---- *)

Lemma is_abs_ap_nf : forall D S P, is_abs (apT S (nfT D P)) = is_abs (apT S P).
Proof.
  intros D S P. destruct P; try reflexivity; unfold apT; cbn [nfT ap_typ is_abs]; reflexivity.
Qed.

Lemma nf_noabs : forall (D : denv) S,
  (forall T, noabsT S T -> noabsT S (nfT D T)) /\ (forall R, noabsR S R -> noabsR S (nfR D R)).
Proof.
  intros D S. apply typ_row_mutind.
  1-5: intros _; exact I.
  - intros A IHA B IHB [NA NB]. exact (conj (IHA NA) (IHB NB)).
  - intros R IH N. exact (IH N).
  - intros a _. exact I.
  - intros i _. exact I.
  - intros B _ _. exact I.
  - intros w A IH N. exact (IH N).
  - intros _. exact I.
  - intros r _. exact I.
  - intros l T IHT R IHR [NT NR]. rewrite nfR_ext. exact (conj (IHT NT) (IHR NR)).
  - intros l P IHP T IHT R IHR [NP [NT NR]]. rewrite nfR_maybe.
    destruct (is_abs P && rlacksD D l (nfR D R)).
    + exact (IHR NR).
    + cbn [noabsR]. rewrite is_abs_ap_nf. exact (conj NP (conj (IHT NT) (IHR NR))).
Qed.

Lemma nf_ngc : forall (D : denv) S,
  (forall T, ngc S T -> ngc S (nfT D T)) /\ (forall R, ngcR S R -> ngcR S (nfR D R)).
Proof.
  intros D S. apply typ_row_mutind.
  1-5: intros _; exact I.
  - intros A IHA B IHB [NA NB]. exact (conj (IHA NA) (IHB NB)).
  - intros R IH N. exact (IH N).
  - intros a _. exact I.
  - intros i _. exact I.
  - intros B _ _. exact I.
  - intros w A _ N. exact (proj1 (nf_noabs D S) A N).
  - intros _. exact I.
  - intros r _. exact I.
  - intros l T IHT R IHR [NT NR]. rewrite nfR_ext. exact (conj (IHT NT) (IHR NR)).
  - intros l P IHP T IHT R IHR [NT NR]. rewrite nfR_maybe.
    destruct (is_abs P && rlacksD D l (nfR D R)).
    + exact (IHR NR).
    + exact (conj (IHT NT) (IHR NR)).
Qed.

(* Deciding presence variables [Bool] that the target already sends there keeps the premise. *)
Lemma bs_ngc : forall (DT : denv) Sg ps, (forall p, In p ps -> sT Sg p = typ_Bool) ->
  (forall T, pf T -> ngc Sg T -> ngc Sg (apT (bool_sub ps) T)) /\
  (forall R, prf R -> ngcR Sg R -> ngcR Sg (apR (bool_sub ps) R)).
Proof.
  intros DT Sg ps Hps. destruct (bool_sub_agree Sg ps Hps) as [A0t A0r].
  assert (Hu1 := bool_sub_T_cases ps). assert (Hu2 := bool_sub_R ps).
  assert (Gx : (forall T, gimg Sg (bool_sub ps) T) /\ (forall R, gimgR Sg (bool_sub ps) R)).
  { apply typ_row_mutind; cbn [gimg gimgR]; try (intros; exact I).
    - intros A IHA B IHB. exact (conj IHA IHB).
    - intros R IH. exact IH.
    - intros w A _. split.
      + intros x _. destruct (Hu1 x) as [E|E]; rewrite E; exact I.
      + intros q _. rewrite Hu2. exact I.
    - intros l T IHT R IHR. exact (conj IHT IHR).
    - intros l P IHP T IHT R IHR. exact (conj IHT IHR). }
  assert (Hx : forall x, teqD DT (sT Sg x) (apT Sg (sT (bool_sub ps) x)) /\ ngc Sg (sT (bool_sub ps) x)).
  { intros x. rewrite <- (A0t x). refine (conj _ _); [ apply teqD_refl | ].
    destruct (Hu1 x) as [E|E]; rewrite E; exact I. }
  assert (Hq : forall q, ngcR Sg (sR (bool_sub ps) q)) by (intros q; rewrite Hu2; exact I).
  split.
  - intros T HT N. exact (proj1 (ngc_ap DT Sg Sg (bool_sub ps)) T HT N (proj1 Gx T) (fun x _ => Hx x) (fun q _ => Hq q)).
  - intros R HR N. exact (proj2 (ngc_ap DT Sg Sg (bool_sub ps)) R HR N (proj2 Gx R) (fun x _ => Hx x) (fun q _ => Hq q)).
Qed.

(* ---- the group-free fragment ---- *)

(* A substitution whose images have no tag group. *)
Definition ngsub (s : sub) : Prop := (forall a, ngT (sT s a)) /\ (forall r, ngR (sR s r)).

Lemma ngT_ap_mut : forall s, ngsub s ->
  (forall T, ngT T -> ngT (apT s T)) /\ (forall R, ngR R -> ngR (apR s R)).
Proof.
  intros s [Ht Hr]. unfold apT, apR. apply typ_row_mutind; simpl; try (intros; exact I);
    try (intros; contradiction).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH H. exact (IH H).
  - intros a _. exact (Ht a).
  - intros r _. exact (Hr r).
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]]. exact (conj (IHP HP) (conj (IHT HT) (IHR HR))).
Qed.

Lemma ngT_apT : forall s T, ngsub s -> ngT T -> ngT (apT s T).
Proof. intros s T Hs H. exact (proj1 (ngT_ap_mut s Hs) T H). Qed.

Lemma ngR_apR : forall s R, ngsub s -> ngR R -> ngR (apR s R).
Proof. intros s R Hs H. exact (proj2 (ngT_ap_mut s Hs) R H). Qed.

Lemma ngT_nf_mut : forall D,
  (forall T, ngT T -> ngT (nfT D T)) /\ (forall R, ngR R -> ngR (nfR D R)).
Proof.
  intros D. apply typ_row_mutind.
  1-5: intros _; exact I.
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH H. exact (IH H).
  - intros a _. exact I.
  - intros i _. exact I.
  - intros B _ _. exact I.
  - intros w A _ H. exact H.
  - intros _. exact I.
  - intros r _. exact I.
  - intros l T IHT R IHR [HT HR]. rewrite nfR_ext. exact (conj (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]]. rewrite nfR_maybe.
    destruct (is_abs P && rlacksD D l (nfR D R)).
    + exact (IHR HR).
    + exact (conj (IHP HP) (conj (IHT HT) (IHR HR))).
Qed.

Lemma ngT_nfT : forall D T, ngT T -> ngT (nfT D T).
Proof. intros D T H. exact (proj1 (ngT_nf_mut D) T H). Qed.

Lemma ngR_nfR : forall D R, ngR R -> ngR (nfR D R).
Proof. intros D R H. exact (proj2 (ngT_nf_mut D) R H). Qed.

Lemma ngs_id : ngsub sid.
Proof. split; intros; exact I. Qed.

Lemma ngs_comp : forall s2 s1, ngsub s2 -> ngsub s1 -> ngsub (scomp s2 s1).
Proof.
  intros s2 s1 H2 H1. split; intros x.
  - exact (ngT_apT s2 _ H2 (proj1 H1 x)).
  - exact (ngR_apR s2 _ H2 (proj2 H1 x)).
Qed.

Lemma ngs_sbT : forall a T, ngT T -> ngsub (sbT a T).
Proof.
  intros a T H. split; cbn [sbT sT sR].
  - intros b. destruct (Atom.eq_dec b a); [ exact H | exact I ].
  - intros r. exact I.
Qed.

Lemma ngs_sbR : forall r R, ngR R -> ngsub (sbR r R).
Proof.
  intros r R H. split; cbn [sbR sT sR].
  - intros b. exact I.
  - intros q. destruct (Atom.eq_dec q r); [ exact H | exact I ].
Qed.

Lemma ngs_meet : forall a b, ngsub (meet_float a b).
Proof. intros a b. exact (ngs_comp _ _ (ngs_sbT b typ_Float I) (ngs_sbT a typ_Float I)). Qed.

Lemma push_sort_ngsub : forall l D k n s D' n', push_sort D k l n = (s, D', n') -> ngsub s.
Proof.
  induction l as [|b l IH]; intros D k n s D' n' H; cbn [push_sort] in H.
  - inversion H; subst; clear H. exact ngs_id.
  - destruct (finer_b (D b) k).
    + exact (IH _ _ _ _ _ _ H).
    + destruct (finer_b k (D b));
        [ | destruct (push_sort D k l n) as [[s1 D1] n1] eqn:E1; inversion H; subst; clear H;
            exact (ngs_comp _ _ (IH _ _ _ _ _ _ E1) (ngs_sbT b typ_Float I)) ].
      destruct (push_sort (upd D (ea n) k) k l (S n)) as [[s1 D1] n1] eqn:E.
      inversion H; subst; clear H.
      exact (ngs_comp _ _ (IH _ _ _ _ _ _ E) (ngs_sbT b (typ_Var (ea n)) I)).
Qed.

Lemma push_sort_r_ngsub : forall l D k n s D' n', push_sort_r D k l n = (s, D', n') -> ngsub s.
Proof.
  induction l as [|b l IH]; intros D k n s D' n' H; cbn [push_sort_r] in H.
  - inversion H; subst; clear H. exact ngs_id.
  - destruct (finer_b (rk_sort (drk D b)) k).
    + exact (IH _ _ _ _ _ _ H).
    + destruct (finer_b k (rk_sort (drk D b))); [ | exact (IH _ _ _ _ _ _ H) ].
      destruct (push_sort_r (rupd D (ea n) (RK k (rk_lacks (drk D b)))) k l (S n)) as [[s1 D1] n1] eqn:E.
      inversion H; subst; clear H.
      exact (ngs_comp _ _ (IH _ _ _ _ _ _ E) (ngs_sbR b (row_Var (ea n)) I)).
Qed.

Lemma bind_prop0_ngsub : forall D a T n s D' n',
  bind_prop0 D a T n = Some (s, D', n') -> ngT T -> ngsub s.
Proof.
  intros D a T n s D' n' H HT. unfold bind_prop0 in H.
  destruct (occT a T); [ discriminate | ].
  destruct (push_sort D (D a) (AtomSetImpl.elements (ftv_live T)) n) as [[sp D1] n1] eqn:Ep.
  destruct (push_sort_r D1 (D1 a) (AtomSetImpl.elements (frv_live T)) n1) as [[sr D2] n2] eqn:Epr.
  cbn zeta in H. destruct (occT a (apT sr (apT sp T))) eqn:Eo; [ discriminate | ].
  destruct (sat_b D2 (D2 a) (apT sr (apT sp T))); [ | discriminate ]. inversion H; subst; clear H.
  pose proof (push_sort_ngsub _ _ _ _ _ _ _ Ep) as Hsp.
  pose proof (push_sort_r_ngsub _ _ _ _ _ _ _ Epr) as Hsr.
  exact (ngs_comp _ _ (ngs_sbT _ _ (ngT_apT _ _ Hsr (ngT_apT _ _ Hsp HT)))
           (ngs_comp _ _ Hsr Hsp)).
Qed.

Lemma ngs_bool_sub : forall ps, ngsub (bool_sub ps).
Proof.
  induction ps as [|p ps IH]; cbn [bool_sub]; [ exact ngs_id | ].
  exact (ngs_comp _ _ IH (ngs_sbT p typ_Bool I)).
Qed.

Lemma bind_prop_ngsub : forall D a T n s D' n',
  bind_prop D a T n = Some (s, D', n') -> ngT T -> ngsub s.
Proof.
  intros D a T n s D' n' H HT. unfold bind_prop in H.
  destruct (bind_prop0 D a T n) as [r|] eqn:E0.
  - inversion H; subst; clear H. exact (bind_prop0_ngsub _ _ _ _ _ _ _ E0 HT).
  - destruct (occT a T); [ discriminate | ].
    destruct (forced (D a) T) as [|p0 ps0]; [ discriminate | ].
    destruct (forallb (fun p => sat_b D (D p) typ_Bool) (p0 :: ps0)); [ | discriminate ].
    destruct (bind_prop0 D a (apT (bool_sub (p0 :: ps0)) T) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate ].
    injection H as <- <- <-.
    change (ngsub (scomp s1 (bool_sub (p0 :: ps0)))).
    exact (ngs_comp _ _ (bind_prop0_ngsub _ _ _ _ _ _ _ E1 (ngT_apT _ _ (ngs_bool_sub _) HT)) (ngs_bool_sub _)).
Qed.

Lemma rewrite_row_ngsub : forall l av D R n P T R' s D' n',
  rewrite_row l av D R n = Some (P, T, R', s, D', n') -> ngsub s.
Proof.
  intros l av D R. induction R as [|r|l' T' R'' IH|l' P' T' R'' IH]; intros n P T R' s D' n' H; simpl in H.
  - injection H as <- <- <- <- <- <-. exact ngs_id.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [discriminate|].
    destruct (rk_lacks (drk D r) l); injection H as <- <- <- <- <- <-;
      apply ngs_sbR; repeat (split || exact I).
  - destruct (Nat.eqb l l'); [ injection H as <- <- <- <- <- <-; exact ngs_id | ].
    destruct (rewrite_row l av D R'' n) as [[[[[[P0 T0] R3] s0] D1] n1]|] eqn:E; [|discriminate].
    injection H as <- <- <- <- <- <-. exact (IH _ _ _ _ _ _ _ E).
  - destruct (Nat.eqb l l'); [ injection H as <- <- <- <- <- <-; exact ngs_id | ].
    destruct (rewrite_row l av D R'' n) as [[[[[[P0 T0] R3] s0] D1] n1]|] eqn:E; [|discriminate].
    injection H as <- <- <- <- <- <-. exact (IH _ _ _ _ _ _ _ E).
Qed.

Lemma bind_row_fin_ngsub : forall r R sq D0 n0 s D' n',
  bind_row_fin r R sq D0 n0 = Some (s, D', n') -> ngsub sq -> ngR R -> ngsub s.
Proof.
  intros r R sq D0 n0 s D' n' H Hsq HR. unfold bind_row_fin in H.
  destruct (push_sort D0 (rk_sort (drk D0 r)) (AtomSetImpl.elements (ftv_fld_row (apR sq R))) n0)
    as [[sp D1] n1] eqn:Ep.
  cbn zeta in H.
  destruct (occR r (apR sp (apR sq R))) eqn:Eo; [ discriminate | ].
  destruct (rsat_b D1 (rk_sort (drk D1 r)) (apR sp (apR sq R))
            && lacks_ok (drk D1 r) (apR sp (apR sq R))); [ | discriminate ].
  inversion H; subst; clear H.
  pose proof (push_sort_ngsub _ _ _ _ _ _ _ Ep) as Hsp.
  exact (ngs_comp _ _ (ngs_sbR _ _ (ngR_apR _ _ Hsp (ngR_apR _ _ Hsq HR)))
           (ngs_comp _ _ Hsp Hsq)).
Qed.

Lemma bind_row_core_ngsub : forall D r R n s D' n',
  bind_row_core D r R n = Some (s, D', n') -> ngR R -> ngsub s.
Proof.
  intros D r R n s D' n' H HR. unfold bind_row_core in H.
  destruct (occR r R); [ discriminate | ].
  destruct (row_tail R) as [q|].
  - exact (bind_row_fin_ngsub _ _ _ _ _ _ _ _ H (ngs_sbR q (row_Var (ea n)) I) HR).
  - exact (bind_row_fin_ngsub _ _ _ _ _ _ _ _ H ngs_id HR).
Qed.

Lemma bind_row0_ngsub : forall D r R n s D' n',
  bind_row0 D r R n = Some (s, D', n') -> ngR R -> ngsub s.
Proof.
  intros D r R n s D' n' H HR. unfold bind_row0 in H. cbn zeta in H.
  destruct (forallb (fun p => sat_b D (D p) typ_Bool) (abs_vars (drk D r) R)); [ | discriminate ].
  destruct (occR r (apR (bool_sub (abs_vars (drk D r) R)) R)); [ discriminate | ].
  destruct (push_sort_r D (rk_sort (drk D r))
              (AtomSetImpl.elements (frv_fld_row (apR (bool_sub (abs_vars (drk D r) R)) R))) n)
    as [[sr D1] n1] eqn:Ep.
  destruct (bind_row_core D1 r (apR sr (apR (bool_sub (abs_vars (drk D r) R)) R)) n1)
    as [[[s1 D2] n2]|] eqn:E; [ | discriminate ].
  inversion H; subst; clear H.
  pose proof (push_sort_r_ngsub _ _ _ _ _ _ _ Ep) as Hsr.
  pose proof (ngs_bool_sub (abs_vars (drk D r) R)) as Hs0.
  exact (ngs_comp _ _ (bind_row_core_ngsub _ _ _ _ _ _ _ E (ngR_apR _ _ Hsr (ngR_apR _ _ Hs0 HR)))
           (ngs_comp _ _ Hsr Hs0)).
Qed.

Lemma bind_row_ngsub : forall D r R n s D' n',
  bind_row D r R n = Some (s, D', n') -> ngR R -> ngsub s.
Proof.
  intros D r R n s D' n' H HR. unfold bind_row in H.
  destruct (bind_row0 D r R n) as [x|] eqn:E0.
  - inversion H; subst; clear H. exact (bind_row0_ngsub _ _ _ _ _ _ _ E0 HR).
  - destruct (forced_row (rk_sort (drk D r)) R) as [|p0 ps0]; [ discriminate | ].
    destruct (forallb (fun p => sat_b D (D p) typ_Bool) (p0 :: ps0)); [ | discriminate ].
    destruct (bind_row0 D r (apR (bool_sub (p0 :: ps0)) R) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate ].
    injection H as <- <- <-.
    change (ngsub (scomp s1 (bool_sub (p0 :: ps0)))).
    exact (ngs_comp _ _ (bind_row0_ngsub _ _ _ _ _ _ _ E1 (ngR_apR _ _ (ngs_bool_sub _) HR)) (ngs_bool_sub _)).
Qed.

Lemma row_head_ng : forall R l P T R',
  row_head R = Some (l, P, T, R') -> ngR R -> ngT P /\ ngT T /\ ngR R'.
Proof.
  intros R l P T R' H HR. destruct R as [|r|l0 T0 R0|l0 P0 T0 R0]; simpl in H; try discriminate;
    injection H as <- <- <- <-.
  - exact (conj I HR).
  - exact HR.
Qed.

Lemma rewrite_row_ng : forall l av D R n P T R' s D' n',
  rewrite_row l av D R n = Some (P, T, R', s, D', n') -> ngR R -> ngT P /\ ngT T /\ ngR R'.
Proof.
  intros l av D R. induction R as [|r|l' T' R'' IH|l' P' T' R'' IH]; intros n P T R' s D' n' H HR; simpl in H.
  - injection H as <- <- <- <- <- <-. exact (conj I (conj I I)).
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [discriminate|].
    destruct (rk_lacks (drk D r) l); injection H as <- <- <- <- <- <-; exact (conj I (conj I I)).
  - destruct HR as [HT' HR''].
    destruct (Nat.eqb l l').
    + injection H as <- <- <- <- <- <-. exact (conj I (conj HT' HR'')).
    + destruct (rewrite_row l av D R'' n) as [[[[[[P0 T0] R3] s0] D1] n1]|] eqn:E; [|discriminate].
      injection H as <- <- <- <- <- <-.
      destruct (IH _ _ _ _ _ _ _ E HR'') as [H0 [H1 H2]].
      pose proof (rewrite_row_ngsub _ _ _ _ _ _ _ _ _ _ _ E) as Hs0.
      exact (conj H0 (conj H1 (conj (ngT_apT _ _ Hs0 HT') H2))).
  - destruct HR as [HP' [HT' HR'']].
    destruct (Nat.eqb l l').
    + injection H as <- <- <- <- <- <-. exact (conj HP' (conj HT' HR'')).
    + destruct (rewrite_row l av D R'' n) as [[[[[[P0 T0] R3] s0] D1] n1]|] eqn:E; [|discriminate].
      injection H as <- <- <- <- <- <-.
      destruct (IH _ _ _ _ _ _ _ E HR'') as [H0 [H1 H2]].
      pose proof (rewrite_row_ngsub _ _ _ _ _ _ _ _ _ _ _ E) as Hs0.
      exact (conj H0 (conj H1 (conj (ngT_apT _ _ Hs0 HP') (conj (ngT_apT _ _ Hs0 HT') H2)))).
Qed.

Lemma bind_rowD_ngsub : forall D r R n s D' n',
  bind_rowD D r R n = Some (s, D', n') -> ngR R -> ngsub s.
Proof.
  intros D r R n s D' n' H HR. unfold bind_rowD in H.
  destruct (bind_row D r R n) as [x|] eqn:E0.
  - inversion H; subst; clear H. exact (bind_row_ngsub _ _ _ _ _ _ _ E0 HR).
  - unfold bind_row_nf in H.
    destruct (forallb (fun p => sat_b D (D p) typ_Bool) (abs_vars (drk D r) R)); [ | discriminate ].
    set (ps := abs_vars (drk D r) R) in *.
    assert (HR0 : ngR (nfR D (apR (bool_sub ps) R))) by (apply ngR_nfR; exact (ngR_apR _ _ (ngs_bool_sub _) HR)).
    remember (nfR D (apR (bool_sub ps) R)) as R0 eqn:EN. clear EN.
    destruct R0 as [| q | l T R' | l P T R'].
    + destruct (bind_row D r row_Empty n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate ].
      inversion H; subst; clear H.
      exact (ngs_comp _ _ (bind_row_ngsub _ _ _ _ _ _ _ E1 HR0) (ngs_bool_sub _)).
    + destruct (Atom.eq_dec q r) as [->|Hne].
      * inversion H; subst; clear H. exact (ngs_bool_sub _).
      * destruct (bind_row D r (row_Var q) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate ].
        inversion H; subst; clear H.
        exact (ngs_comp _ _ (bind_row_ngsub _ _ _ _ _ _ _ E1 HR0) (ngs_bool_sub _)).
    + destruct (bind_row D r (row_Ext l T R') n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate ].
      inversion H; subst; clear H.
      exact (ngs_comp _ _ (bind_row_ngsub _ _ _ _ _ _ _ E1 HR0) (ngs_bool_sub _)).
    + destruct (bind_row D r (row_Maybe l P T R') n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate ].
      inversion H; subst; clear H.
      exact (ngs_comp _ _ (bind_row_ngsub _ _ _ _ _ _ _ E1 HR0) (ngs_bool_sub _)).
Qed.

Lemma bind_propD_ngsub : forall D a T n s D' n',
  bind_propD D a T n = Some (s, D', n') -> ngT T -> ngsub s.
Proof.
  intros D a T n s D' n' H HT. unfold bind_propD in H.
  destruct (bind_prop D a T n) as [x|] eqn:E0.
  - inversion H; subst; clear H. exact (bind_prop_ngsub _ _ _ _ _ _ _ E0 HT).
  - destruct (bind_prop_nf_inv _ _ _ _ _ H) as (s1 & D1 & n1 & Ex & _ & _ & E1).
    inversion Ex; subst; clear Ex H.
    exact (ngs_comp _ _ (bind_prop_ngsub _ _ _ _ _ _ _ E1
             (ngT_nfT _ _ (ngT_apT _ _ (ngs_bool_sub _) HT))) (ngs_bool_sub _)).
Qed.

Theorem unify_tD_ngsub : forall f,
  (forall D T1 T2 n s D' n', unify_tD f D T1 T2 n = Some (s, D', n') ->
     ngT T1 -> ngT T2 -> ngsub s) /\
  (forall D R1 R2 n s D' n', unify_rD f D R1 R2 n = Some (s, D', n') ->
     ngR R1 -> ngR R2 -> ngsub s).
Proof.
  induction f as [|f IH]; [ refine (conj _ _); intros; discriminate | ].
  destruct IH as [IHt IHr].
  refine (conj _ _).
  - intros D T1 T2 n s D' n' H H1 H2. simpl in H.
    destruct T1, T2; try discriminate;
      try (injection H as <- <- <-; exact ngs_id);
      try (exact (bind_propD_ngsub _ _ _ _ _ _ _ H H2));
      try (exact (bind_propD_ngsub _ _ _ _ _ _ _ H H1));
      try (destruct (Atom.eq_dec _ _); [injection H as <- <- <-; exact ngs_id|];
           destruct (finer_b _ _); [ injection H as <- <- <-; apply ngs_sbT; exact I | ];
           destruct (finer_b _ _); injection H as <- <- <-; [ apply ngs_sbT; exact I | apply ngs_meet ]).
    + destruct (unify_tD f D T1_1 T2_1 n) as [[[s1 D1] n1]|] eqn:E1; [|discriminate].
      destruct (unify_tD f D1 (apT s1 T1_2) (apT s1 T2_2) n1) as [[[s2 D2] n2]|] eqn:E2; [|discriminate].
      injection H as <- <- <-.
      pose proof (IHt _ _ _ _ _ _ _ E1 (proj1 H1) (proj1 H2)) as Hs1.
      refine (ngs_comp _ _ _ Hs1).
      eapply IHt; [ exact E2 | apply ngT_apT; [ exact Hs1 | exact (proj2 H1) ]
                             | apply ngT_apT; [ exact Hs1 | exact (proj2 H2) ] ].
    + eapply IHr; [exact H | apply ngR_nfR; exact H1 | apply ngR_nfR; exact H2].
    + destruct (gdecl_eq_dec _ _); [|discriminate].
      exfalso; exact H1.
  - intros D R1 R2 n s D' n' H H1 H2. simpl in H.
    assert (Hgen : forall R1 R2, ngR R1 -> ngR R2 -> forall s D' n',
      (match row_head R1 with
       | None => None
       | Some (l, P, T, R1') =>
           match rewrite_row l (side_av R1) D R2 n with
           | None => None
           | Some (P', T', R2', s0, D0, n1) =>
               match unify_tD f D0 (apT s0 P) P' n1 with
               | None => None
               | Some (sp, D1, n2) =>
                   match unify_tD f D1 (apT sp (apT s0 T)) (apT sp T') n2 with
                   | None =>
                       match absent_clash D1 l (apT sp (apT s0 P)) (apT sp (apT s0 T)) (apT sp T')
                               (apR sp (apR s0 R1')) (apR sp R2') with
                       | None => None
                       | Some p =>
                           match unify_rD f D1 (nfR D1 (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1'))))
                                   (nfR D1 (apR (bool_sub (p :: nil)) (apR sp R2'))) n2 with
                           | None => None
                           | Some (s2, D3, n4) =>
                               Some (scomp s2 (scomp (bool_sub (p :: nil)) (scomp sp s0)), D3, n4)
                           end
                       end
                   | Some (s1, D2, n3) =>
                       match unify_rD f D2 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 with
                       | None => None
                       | Some (s2, D3, n4) => Some (scomp s2 (scomp s1 (scomp sp s0)), D3, n4)
                       end
                   end
               end
           end
       end) = Some (s, D', n') -> ngsub s).
    { intros R1' R2' Hg1 Hg2 s' D'' n'' Hg.
      destruct (row_head R1') as [[[[l P] T] R1'']|] eqn:Eh; [|discriminate].
      destruct (rewrite_row l (side_av R1') D R2' n) as [[[[[[P' T'] R2''] s0] D0] n1]|] eqn:Erw; [|discriminate].
      destruct (unify_tD f D0 (apT s0 P) P' n1) as [[[sp D1] n2]|] eqn:Eu0; [|discriminate].
      destruct (unify_tD f D1 (apT sp (apT s0 T)) (apT sp T') n2) as [[[s1 D2] n3]|] eqn:Eu1.
      2: { destruct (absent_clash D1 l (apT sp (apT s0 P)) (apT sp (apT s0 T)) (apT sp T')
                       (apR sp (apR s0 R1'')) (apR sp R2'')) as [p|] eqn:Eac; [ | discriminate Hg ].
           destruct (unify_rD f D1 (nfR D1 (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1''))))
                       (nfR D1 (apR (bool_sub (p :: nil)) (apR sp R2''))) n2)
             as [[[s2 D3] n4]|] eqn:Eu2; [ | discriminate Hg ].
           injection Hg as <- <- <-.
           destruct (row_head_ng _ _ _ _ _ Eh Hg1) as [HP [HT HR1]].
           destruct (rewrite_row_ng _ _ _ _ _ _ _ _ _ _ _ Erw Hg2) as [M0 [M1 M2]].
           pose proof (rewrite_row_ngsub _ _ _ _ _ _ _ _ _ _ _ Erw) as S0.
           pose proof (IHt _ _ _ _ _ _ _ Eu0 (ngT_apT _ _ S0 HP) M0) as Sp.
           pose proof (ngs_bool_sub (p :: nil)) as Sb.
           pose proof (IHr _ _ _ _ _ _ _ Eu2
                         (ngR_nfR _ _ (ngR_apR _ _ Sb (ngR_apR _ _ Sp (ngR_apR _ _ S0 HR1))))
                         (ngR_nfR _ _ (ngR_apR _ _ Sb (ngR_apR _ _ Sp M2)))) as S2.
           exact (ngs_comp _ _ S2 (ngs_comp _ _ Sb (ngs_comp _ _ Sp S0))). }
      destruct (unify_rD f D2 (nfR D2 (apR s1 (apR sp (apR s0 R1'')))) (nfR D2 (apR s1 (apR sp R2''))) n3)
        as [[[s2 D3] n4]|] eqn:Eu2; [|discriminate].
      injection Hg as <- <- <-.
      destruct (row_head_ng _ _ _ _ _ Eh Hg1) as [HP [HT HR1]].
      destruct (rewrite_row_ng _ _ _ _ _ _ _ _ _ _ _ Erw Hg2) as [M0 [M1 M2]].
      pose proof (rewrite_row_ngsub _ _ _ _ _ _ _ _ _ _ _ Erw) as S0.
      pose proof (IHt _ _ _ _ _ _ _ Eu0 (ngT_apT _ _ S0 HP) M0) as Sp.
      pose proof (IHt _ _ _ _ _ _ _ Eu1 (ngT_apT _ _ Sp (ngT_apT _ _ S0 HT)) (ngT_apT _ _ Sp M1)) as S1.
      pose proof (IHr _ _ _ _ _ _ _ Eu2
                    (ngR_nfR _ _ (ngR_apR _ _ S1 (ngR_apR _ _ Sp (ngR_apR _ _ S0 HR1))))
                    (ngR_nfR _ _ (ngR_apR _ _ S1 (ngR_apR _ _ Sp M2)))) as S2.
      exact (ngs_comp _ _ S2 (ngs_comp _ _ S1 (ngs_comp _ _ Sp S0))). }
    destruct R1 as [|r|l T R1'|lm Pm Tm Rm]; destruct R2 as [|r2|l2 T2 R2'|lm2 Pm2 Tm2 Rm2];
      try (exact (Hgen _ _ H1 H2 _ _ _ H)).
    + injection H as <- <- <-. exact ngs_id.
    + exact (bind_rowD_ngsub _ _ _ _ _ _ _ H H1).
    + eapply IHr; [exact H | exact H2 | exact H1].
    + exact (bind_rowD_ngsub _ _ _ _ _ _ _ H H2).
    + destruct (Atom.eq_dec r r2); [injection H as <- <- <-; exact ngs_id|].
      exact (bind_rowD_ngsub _ _ _ _ _ _ _ H H2).
    + exact (bind_rowD_ngsub _ _ _ _ _ _ _ H H2).
    + exact (bind_rowD_ngsub _ _ _ _ _ _ _ H H2).
    + exact (bind_rowD_ngsub _ _ _ _ _ _ _ H H1).
    + exact (bind_rowD_ngsub _ _ _ _ _ _ _ H H1).
Qed.

(* ---- the premises of the induction, on the group-free fragment ---- *)

Lemma ngT_ngc : forall S,
  (forall T, ngT T -> ngc S T) /\ (forall R, ngR R -> ngcR S R).
Proof.
  intros S. apply typ_row_mutind; cbn [ngT ngR ngc ngcR]; try (intros; exact I);
    try (intros; contradiction).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH H. exact (IH H).
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]]. exact (conj (IHT HT) (IHR HR)).
Qed.

Lemma ngsub_GcI : forall S s n, ngsub s -> GcI S s n.
Proof.
  intros S s n [Ht Hr]. split.
  - intros x _. exact (proj1 (ngT_ngc S) _ (Ht x)).
  - intros q _. exact (proj2 (ngT_ngc S) _ (Hr q)).
Qed.

(* Every step of a run on group-free types has group-free images, so the premises of the
   induction on the groups of a type hold for every type the run builds from them: [ngc]
   (the normal form), [gokT] (the factorization) and [ngR] (the rewrite). *)
Corollary unify_tD_run : forall f D T1 T2 n s D' n',
  unify_tD f D T1 T2 n = Some (s, D', n') -> ngT T1 -> ngT T2 ->
  ngsub s /\
  (forall S S' T, ngT T -> ngc S (apT s T) /\ gokT S S' (apT s T) /\ ngT (apT s T)) /\
  (forall S S' R, ngR R -> ngcR S (apR s R) /\ gokR S S' (apR s R) /\ ngR (apR s R)) /\
  (forall S n0, GcI S s n0).
Proof.
  intros f D T1 T2 n s D' n' H H1 H2.
  pose proof (proj1 (unify_tD_ngsub f) _ _ _ _ _ _ _ H H1 H2) as Hs.
  refine (conj Hs (conj _ (conj _ _))).
  - intros S S' T HT. pose proof (ngT_apT s T Hs HT) as G.
    exact (conj (proj1 (ngT_ngc S) _ G) (conj (proj1 (ngT_gok S S') _ G) G)).
  - intros S S' R HR. pose proof (ngR_apR s R Hs HR) as G.
    exact (conj (proj2 (ngT_ngc S) _ G) (conj (proj2 (ngT_gok S S') _ G) G)).
  - intros S n0. exact (ngsub_GcI S s n0 Hs).
Qed.

Corollary unify_rD_run : forall f D R1 R2 n s D' n',
  unify_rD f D R1 R2 n = Some (s, D', n') -> ngR R1 -> ngR R2 ->
  ngsub s /\ (forall S n0, GcI S s n0).
Proof.
  intros f D R1 R2 n s D' n' H H1 H2.
  pose proof (proj2 (unify_tD_ngsub f) _ _ _ _ _ _ _ H H1 H2) as Hs.
  exact (conj Hs (fun S n0 => ngsub_GcI S s n0 Hs)).
Qed.
