(* Completeness of algorithm W, stage 7.8t: the package that also carries the D-lacks
   invariant (docs/design/phase7-proof-plan.md).

   [nfR D] drops an absent entry only when [D] says the rest lacks its label.  The old
   substitution may make an entry absent without [D] knowing it, so the normalizing route
   of the binding steps ([GoatCompleteBindN.v]) needs the invariant: [ldT D S T] says that
   every entry of [T] that [S] makes absent has a rest [D] says lacks its label.

   [PkgE] is [PkgD] with the invariant on the images of the old atoms at the new
   environment and substitution, and with the kind-respecting facts it needs to push a
   lack through a step ([kres]/[rkres] of the step).  [ldT_ap] pulls the invariant back
   along a step and [PkgE_comp] composes two steps.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompleteRewrite.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompletePkgD.

Fixpoint ldT (D : denv) (S : sub) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => ldT D S A /\ ldT D S B
  | typ_Record R => ldR D S R
  | _ => True
  end
with ldR (D : denv) (S : sub) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => ldT D S T /\ ldR D S R'
  | row_Maybe l P T R' =>
      (is_abs (apT S P) = true -> rlacksD D l R' = true) /\ ldT D S T /\ ldR D S R'
  | _ => True
  end.

Lemma teqD_is_abs : forall D X Y, teqD D X Y -> is_abs X = is_abs Y.
Proof.
  intros D X Y H. pose proof (teq_is_abs _ _ H) as E. rewrite !nfT_is_abs in E. exact E.
Qed.

Section Sorted.

Variable DT : denv.

(* A presence that a step sends to an absent one was absent before: for a variable by
   [teqD] of the factorization, for any other presence by its head. *)
Lemma is_abs_pull : forall S2 S3 s P,
  pf P -> (forall x, x `in` ftv_typ P -> teqD DT (sT S2 x) (apT S3 (sT s x))) ->
  is_abs (apT S3 (apT s P)) = true -> is_abs (apT S2 P) = true.
Proof.
  intros S2 S3 s P HP Hx Ha.
  destruct P as [ | | | | | A B | R | v | i | B | w A ]; try (unfold apT in Ha; cbn in Ha; discriminate Ha);
    try (simpl in HP; contradiction).
  - reflexivity.
  - change (apT S3 (apT s (typ_Var v))) with (apT S3 (sT s v)) in Ha.
    change (apT S2 (typ_Var v)) with (sT S2 v).
    rewrite (teqD_is_abs _ _ _ (Hx v ltac:(simpl; fsetdec))). exact Ha.
Qed.

Lemma ldT_ap : forall (D1 D2 : denv) S2 S3 s,
  rkres D1 D2 (sR s) ->
  (forall T, pf T -> ldT D1 S2 T ->
     (forall x, x `in` ftv_typ T -> teqD DT (sT S2 x) (apT S3 (sT s x)) /\ ldT D2 S3 (sT s x)) ->
     (forall q, q `in` frv_typ T -> ldR D2 S3 (sR s q)) -> ldT D2 S3 (apT s T)) /\
  (forall R, prf R -> ldR D1 S2 R ->
     (forall x, x `in` ftv_row R -> teqD DT (sT S2 x) (apT S3 (sT s x)) /\ ldT D2 S3 (sT s x)) ->
     (forall q, q `in` frv_row R -> ldR D2 S3 (sR s q)) -> ldR D2 S3 (apR s R)).
Proof.
  intros D1 D2 S2 S3 s Hr. unfold apT, apR. apply typ_row_mutind; simpl; try (intros; exact I);
    try (intros; contradiction).
  - intros A IHA B IHB [HA HB] [LA LB] Hx Hq. split;
      [ apply IHA; [ exact HA | exact LA | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHB; [ exact HB | exact LB | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros R IH HR LR Hx Hq. exact (IH HR LR Hx Hq).
  - intros a _ _ Hx Hq. exact (proj2 (Hx a ltac:(fsetdec))).
  - intros r _ _ Hx Hq. exact (Hq r ltac:(fsetdec)).
  - intros l T IHT R IHR [HT HR] [LT LR] Hx Hq. split;
      [ apply IHT; [ exact HT | exact LT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHR; [ exact HR | exact LR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros l P IHP T IHT R IHR [HP [HT HR]] [LP [LT LR]] Hx Hq. refine (conj _ (conj _ _)).
    + intros Ha. change (ap_typ (sT S3) (sR S3) (ap_typ (sT s) (sR s) P)) with (apT S3 (apT s P)) in Ha.
      exact (rlacksD_ap D1 D2 (sT s) (sR s) l _ Hr
               (LP (is_abs_pull S2 S3 s P HP (fun x Hx' => proj1 (Hx x ltac:(fsetdec))) Ha))).
    + apply IHT; [ exact HT | exact LT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ].
    + apply IHR; [ exact HR | exact LR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ].
Qed.

Definition PkgE (D : denv) (Sg : sub) (n : nat) (s : sub) (D' : denv) (n' : nat) (S2 : sub) : Prop :=
  PkgD DT Sg n s D' n' S2 /\ kres D D' (sT s) /\ rkres D D' (sR s) /\
  (forall x, old n x -> ldT D' S2 (sT s x)) /\ (forall q, old n q -> ldR D' S2 (sR s q)).

Lemma PkgE_PkgD : forall D Sg n s D' n' S2, PkgE D Sg n s D' n' S2 -> PkgD DT Sg n s D' n' S2.
Proof. intros D Sg n s D' n' S2 H. exact (proj1 H). Qed.

Lemma PkgE_id : forall Sg D n, DOk D n -> DrowW D -> KR D DT Sg -> PkgE D Sg n sid D n Sg.
Proof.
  intros Sg D n Hd Ht Hk.
  exact (conj (PkgD_id DT Sg D n Hd Ht Hk) (conj (kres_id D) (conj (rkres_id D)
           (conj (fun x _ => I) (fun q _ => I))))).
Qed.

Lemma PkgE_comp : forall D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3,
  PkgE D0 Sg n s1 D1 n1 S2 -> PkgE D1 S2 n1 s2 D2 n2 S3 ->
  (forall x, old n x -> gokT S2 (scomp S3 s2) (sT s1 x)) ->
  (forall q, old n q -> gokR S2 (scomp S3 s2) (sR s1 q)) ->
  PkgE D0 Sg n (scomp s2 s1) D2 n2 S3.
Proof.
  intros D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3 P1 P2 Gx Gq.
  destruct P1 as (P1 & K1 & R1 & L1x & L1q).
  destruct P2 as (P2 & K2 & R2 & L2x & L2q).
  refine (conj (PkgD_comp DT Sg n s1 D1 n1 S2 s2 D2 n2 S3 P1 P2 Gx Gq) (conj _ (conj _ (conj _ _)))).
  - intros a. change (sat D2 (D0 a) (apT s2 (sT s1 a))).
    exact (proj1 (proj1 (sat_ap_mut D1 D2 (sT s2) (sR s2) K2 R2) (sT s1 a)) _ (K1 a)).
  - intros r. change (rkok D2 (drk D0 r) (apR s2 (sR s1 r))).
    exact (rkok_ap D1 D2 (sT s2) (sR s2) (drk D0 r) (sR s1 r) K2 R2 (R1 r)).
  - intros x Hx. destruct P1 as (Hl1 & Hd1 & Ht1 & Hk1 & Hx1 & Hq1 & _).
    destruct (Hx1 x Hx) as (Hpf & [Ha1 Ha2] & _ & _).
    change (ldT D2 S3 (apT s2 (sT s1 x))).
    refine (proj1 (ldT_ap D1 D2 S2 S3 s2 R2) _ Hpf (L1x x Hx) _ _).
    + intros y Hy. destruct P2 as (_ & _ & _ & _ & Hx2 & _).
      destruct (Hx2 y (Ha1 y Hy)) as (_ & _ & _ & F). exact (conj F (L2x y (Ha1 y Hy))).
    + intros q Hq. exact (L2q q (Ha2 q Hq)).
  - intros q Hq. destruct P1 as (Hl1 & Hd1 & Ht1 & Hk1 & Hx1 & Hq1 & _).
    destruct (Hq1 q Hq) as (Hpf & [Ha1 Ha2] & _ & _).
    change (ldR D2 S3 (apR s2 (sR s1 q))).
    refine (proj2 (ldT_ap D1 D2 S2 S3 s2 R2) _ Hpf (L1q q Hq) _ _).
    + intros y Hy. destruct P2 as (_ & _ & _ & _ & Hx2 & _).
      destruct (Hx2 y (Ha1 y Hy)) as (_ & _ & _ & F). exact (conj F (L2x y (Ha1 y Hy))).
    + intros q' Hq'. exact (L2q q' (Ha2 q' Hq')).
Qed.

End Sorted.
