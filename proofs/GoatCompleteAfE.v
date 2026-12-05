(* Completeness of algorithm W, stage 7.8ai (third slice of the induction): the field
   condition at [teqD] and its package (docs/design/phase7-proof-plan.md).

   [af DT S T] is the field condition of the absent entries of [T] under [S]: the field of
   an entry [S] makes absent satisfies [Eq].  [PkgD]/[PkgE] do not say it of the images a
   step produces, and the next recursive call reads it ([pkg_bind_propE] takes [af]).
   [af_pullD] pulls it back along a step whose factorization is at [teqD DT]/[reqD DT]
   (the plain [af_pull] needs [teq]).  [PkgF] is [PkgE] with [af] of the images, and
   [PkgF_comp] composes two steps.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatSatTeq.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.

Lemma af_pullD : forall DT Sg S2 s,
  (forall T, pf T -> af DT Sg T ->
     (forall x, x `in` ftv_typ T -> teqD DT (sT Sg x) (apT S2 (sT s x)) /\ af DT S2 (sT s x)) ->
     (forall q, q `in` frv_typ T -> reqD DT (sR Sg q) (apR S2 (sR s q)) /\ afr DT S2 (sR s q)) ->
     af DT S2 (apT s T)) /\
  (forall R, prf R -> afr DT Sg R ->
     (forall x, x `in` ftv_row R -> teqD DT (sT Sg x) (apT S2 (sT s x)) /\ af DT S2 (sT s x)) ->
     (forall q, q `in` frv_row R -> reqD DT (sR Sg q) (apR S2 (sR s q)) /\ afr DT S2 (sR s q)) ->
     afr DT S2 (apR s R)).
Proof.
  intros DT Sg S2 s. unfold apT, apR. apply typ_row_mutind; simpl; try (intros; exact I);
    try (intros; contradiction).
  - intros A IHA B IHB [HA HB] [FA FB] Hx Hq. split;
      [ apply IHA; [ exact HA | exact FA | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHB; [ exact HB | exact FB | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros R IH HR FR Hx Hq. exact (IH HR FR Hx Hq).
  - intros a _ _ Hx Hq. exact (proj2 (Hx a ltac:(fsetdec))).
  - intros w B IH [HB _] FB Hx Hq. exact (IH HB FB Hx Hq).
  - intros r _ _ Hx Hq. exact (proj2 (Hq r ltac:(fsetdec))).
  - intros l T IHT R IHR [HT HR] [FT FR] Hx Hq. split;
      [ apply IHT; [ exact HT | exact FT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHR; [ exact HR | exact FR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros l P IHP T IHT R IHR [HP [HT HR]] [FP [FT FR]] Hx Hq. refine (conj _ (conj _ _)).
    + change (ap_typ (sT S2) (sR S2) (ap_typ (sT s) (sR s) P)) with (apT S2 (apT s P)).
      change (ap_typ (sT S2) (sR S2) (ap_typ (sT s) (sR s) T)) with (apT S2 (apT s T)).
      assert (HfP : teqD DT (apT Sg P) (apT S2 (apT s P))).
      { apply ap_factorD; [ exact HP | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]. }
      assert (HfT : teqD DT (apT Sg T) (apT S2 (apT s T))).
      { apply ap_factorD; [ exact HT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]. }
      intros Ha. apply (sat_teqD DT k_Eq _ _ HfT). apply FP.
      exact (eq_trans (teqD_is_abs _ _ _ HfP) Ha).
    + apply IHT; [ exact HT | exact FT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ].
    + apply IHR; [ exact HR | exact FR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ].
Qed.

Section Package.

Variable DT : denv.

Definition PkgF (D : denv) (Sg : sub) (n : nat) (s : sub) (D' : denv) (n' : nat) (S2 : sub) : Prop :=
  PkgE DT D Sg n s D' n' S2 /\
  (forall x, old n x -> af DT S2 (sT s x)) /\ (forall q, old n q -> afr DT S2 (sR s q)) /\
  DsrtA D' S2.

Lemma PkgF_id : forall Sg D n, DOk D n -> DsrtA D Sg -> KR D DT Sg -> PkgF D Sg n sid D n Sg.
Proof.
  intros Sg D n Hd Hs Hk.
  exact (conj (PkgE_id DT Sg D n Hd (DsrtA_DrowW _ _ Hs) Hk) (conj (fun x _ => I) (conj (fun q _ => I) Hs))).
Qed.

(* A step whose images of the old atoms are variables, [Float] or [Bool] has no field to
   condition. *)
Lemma PkgF_of_PkgE : forall D Sg n s D' n' S2,
  PkgE DT D Sg n s D' n' S2 ->
  (forall x, old n x -> af DT S2 (sT s x)) -> (forall q, old n q -> afr DT S2 (sR s q)) ->
  DsrtA D' S2 -> PkgF D Sg n s D' n' S2.
Proof. intros D Sg n s D' n' S2 P Ax Aq Ds. exact (conj P (conj Ax (conj Aq Ds))). Qed.

Lemma PkgF_comp : forall D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3,
  PkgF D0 Sg n s1 D1 n1 S2 -> PkgF D1 S2 n1 s2 D2 n2 S3 ->
  PkgF D0 Sg n (scomp s2 s1) D2 n2 S3.
Proof.
  intros D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3 [P1 [A1x [A1q _]]] [P2 [A2x [A2q Ds2]]].
  refine (conj (PkgE_comp DT D0 Sg n s1 D1 n1 S2 s2 D2 n2 S3 P1 P2) (conj _ (conj _ Ds2))).
  - intros x Hx. destruct P1 as ((_ & _ & _ & _ & Hx1 & _) & _).
    destruct (Hx1 x Hx) as (Hpf & [Ha1 Ha2] & _ & _).
    destruct P2 as ((_ & _ & _ & _ & Hx2 & Hq2 & _) & _).
    change (af DT S3 (apT s2 (sT s1 x))).
    refine (proj1 (af_pullD DT S2 S3 s2) _ Hpf (A1x x Hx) _ _).
    + intros y Hy. destruct (Hx2 y (Ha1 y Hy)) as (_ & _ & _ & F). exact (conj F (A2x y (Ha1 y Hy))).
    + intros q Hq. destruct (Hq2 q (Ha2 q Hq)) as (_ & _ & _ & F). exact (conj F (A2q q (Ha2 q Hq))).
  - intros q Hq. destruct P1 as ((_ & _ & _ & _ & _ & Hq1 & _) & _).
    destruct (Hq1 q Hq) as (Hpf & [Ha1 Ha2] & _ & _).
    destruct P2 as ((_ & _ & _ & _ & Hx2 & Hq2 & _) & _).
    change (afr DT S3 (apR s2 (sR s1 q))).
    refine (proj2 (af_pullD DT S2 S3 s2) _ Hpf (A1q q Hq) _ _).
    + intros y Hy. destruct (Hx2 y (Ha1 y Hy)) as (_ & _ & _ & F). exact (conj F (A2x y (Ha1 y Hy))).
    + intros q' Hq'. destruct (Hq2 q' (Ha2 q' Hq')) as (_ & _ & _ & F). exact (conj F (A2q q' (Ha2 q' Hq'))).
Qed.

(* The invariants a step carries to the images of a type. *)
Lemma pkg_afF_T : forall D Sg n s D' n' S2 T,
  PkgF D Sg n s D' n' S2 -> pf T -> atT n T -> af DT Sg T -> af DT S2 (apT s T).
Proof.
  intros D Sg n s D' n' S2 T [P [Ax [Aq _]]] HT [A1 A2] FT.
  destruct P as ((_ & _ & _ & _ & Hx & Hq & _) & _).
  refine (proj1 (af_pullD DT Sg S2 s) T HT FT _ _).
  - intros x Hxin. destruct (Hx x (A1 x Hxin)) as (_ & _ & _ & F). exact (conj F (Ax x (A1 x Hxin))).
  - intros q Hqin. destruct (Hq q (A2 q Hqin)) as (_ & _ & _ & F). exact (conj F (Aq q (A2 q Hqin))).
Qed.

Lemma pkg_afF_R : forall D Sg n s D' n' S2 R,
  PkgF D Sg n s D' n' S2 -> prf R -> atR n R -> afr DT Sg R -> afr DT S2 (apR s R).
Proof.
  intros D Sg n s D' n' S2 R [P [Ax [Aq _]]] HR [A1 A2] FR.
  destruct P as ((_ & _ & _ & _ & Hx & Hq & _) & _).
  refine (proj2 (af_pullD DT Sg S2 s) R HR FR _ _).
  - intros x Hxin. destruct (Hx x (A1 x Hxin)) as (_ & _ & _ & F). exact (conj F (Ax x (A1 x Hxin))).
  - intros q Hqin. destruct (Hq q (A2 q Hqin)) as (_ & _ & _ & F). exact (conj F (Aq q (A2 q Hqin))).
Qed.

End Package.
