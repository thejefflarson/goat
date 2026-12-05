(* Completeness of algorithm W, stage 7.8s: the package a unifier step returns at the
   invariant [reqD] (docs/design/phase7-proof-plan.md).

   [PkgD] is [PkgA] (GoatCompletePsAUnify.v) with [teqD DT]/[reqD DT] for [teq]/[req] in
   the factorization of the old substitution through the step.  Its pull-backs are those
   of [PkgA]: a presence read through [teqD] is [Unit] or [Bool] when it is one of them
   ([psA_pullD]).

   [teqD] normalizes the rows of a type and the contents of its tag groups, so
   substitution is a congruence of [teqD] ([ap_cong_onD]) and a type factors through a
   step from [PkgD] alone ([pkg_facD_T]/[pkg_facD_R]).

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
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompleteRewrite.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteRewriteD.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- a presence read through [teqD] ---- *)

Lemma psA_pullD : forall D S S' s,
  (forall T, pf T -> psA S T ->
     (forall x, x `in` ftv_typ T -> teqD D (sT S x) (apT S' (sT s x)) /\ psA S' (sT s x)) ->
     (forall q, q `in` frv_typ T -> psAr S' (sR s q)) -> psA S' (apT s T)) /\
  (forall R, prf R -> psAr S R ->
     (forall x, x `in` ftv_row R -> teqD D (sT S x) (apT S' (sT s x)) /\ psA S' (sT s x)) ->
     (forall q, q `in` frv_row R -> psAr S' (sR s q)) -> psAr S' (apR s R)).
Proof.
  intros D S S' s. unfold apT, apR. apply typ_row_mutind; simpl; try (intros; exact I);
    try (intros; contradiction).
  - intros A IHA B IHB [HA HB] [PA PB] Hx Hq. split;
      [ apply IHA; [ exact HA | exact PA | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHB; [ exact HB | exact PB | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros R IH HR PR Hx Hq. exact (IH HR PR Hx Hq).
  - intros a _ _ Hx Hq. exact (proj2 (Hx a ltac:(fsetdec))).
  - intros w B IH [HB _] PB Hx Hq. exact (IH HB PB Hx Hq).
  - intros r _ _ Hx Hq. exact (Hq r ltac:(fsetdec)).
  - intros l T IHT R IHR [HT HR] [PT PR] Hx Hq. split;
      [ apply IHT; [ exact HT | exact PT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ]
      | apply IHR; [ exact HR | exact PR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ] ].
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] Hx Hq. refine (conj _ (conj _ _)).
    + destruct (presA_shape S P HP PP) as [-> | [-> | [v [-> Hv]]]];
        [ left; reflexivity | right; reflexivity | ].
      simpl. pose proof (proj1 (Hx v ltac:(simpl; fsetdec))) as Ht.
      destruct Hv as [Hv|Hv]; rewrite Hv in Ht;
        [ left; exact (teqD_Unit_inv _ _ Ht) | right; exact (teqD_Bool_inv _ _ Ht) ].
    + apply IHT; [ exact HT | exact PT | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ].
    + apply IHR; [ exact HR | exact PR | intros x Hx'; apply Hx; fsetdec | intros q Hq'; apply Hq; fsetdec ].
Qed.

Section Sorted.

Variable DT : denv.

Definition PkgD (Sg : sub) (n : nat) (s : sub) (D' : denv) (n' : nat) (S2 : sub) : Prop :=
  n <= n' /\ DOk D' n' /\ DrowW D' /\ KR D' DT S2 /\
  (forall x, old n x -> pf (sT s x) /\ atT n' (sT s x) /\ psA S2 (sT s x) /\
     teqD DT (sT Sg x) (apT S2 (sT s x))) /\
  (forall q, old n q -> prf (sR s q) /\ atR n' (sR s q) /\ psAr S2 (sR s q) /\
     reqD DT (sR Sg q) (apR S2 (sR s q))) /\
  Cov Sg S2.

Lemma PkgA_PkgD : forall Sg n s D' n' S2, PkgA DT Sg n s D' n' S2 -> PkgD Sg n s D' n' S2.
Proof.
  intros Sg n s D' n' S2 (Hl & Hd & Ht & Hk & Hx & Hq & Cv).
  refine (conj Hl (conj Hd (conj Ht (conj Hk (conj _ (conj _ Cv)))))).
  - intros x Hox. destruct (Hx x Hox) as (A & B & C & E). exact (conj A (conj B (conj C (teq_teqD DT _ _ E)))).
  - intros q Hoq. destruct (Hq q Hoq) as (A & B & C & E). exact (conj A (conj B (conj C (req_reqD DT _ _ E)))).
Qed.

Lemma PkgD_id : forall Sg D n, DOk D n -> DrowW D -> KR D DT Sg -> PkgD Sg n sid D n Sg.
Proof.
  intros Sg D n Hd Ht Hk. exact (PkgA_PkgD _ _ _ _ _ _ (PkgA_id DT Sg D n Hd Ht Hk)).
Qed.

Lemma pkg_apD_T : forall Sg n s D' n' S2 T, PkgD Sg n s D' n' S2 -> pf T -> atT n T -> psA Sg T ->
  pf (apT s T) /\ atT n' (apT s T) /\ psA S2 (apT s T).
Proof.
  intros Sg n s D' n' S2 T (Hl & Hd & Ht & Hk & Hx & Hq & _) HT [A1 A2] PT.
  refine (conj _ (conj _ _)).
  - apply (proj1 (pf_ap s)); [ exact HT | intros x Hx'; exact (proj1 (Hx x (A1 x Hx')))
                              | intros q Hq'; exact (proj1 (Hq q (A2 q Hq'))) ].
  - apply atT_ap; [ intros x Hx'; exact (proj1 (proj2 (Hx x (A1 x Hx'))))
                  | intros q Hq'; exact (proj1 (proj2 (Hq q (A2 q Hq')))) ].
  - apply (proj1 (psA_pullD DT Sg S2 s)); [ exact HT | exact PT
      | intros x Hx'; destruct (Hx x (A1 x Hx')) as (_ & _ & P & F); exact (conj F P)
      | intros q Hq'; exact (proj1 (proj2 (proj2 (Hq q (A2 q Hq'))))) ].
Qed.

Lemma pkg_apD_R : forall Sg n s D' n' S2 R, PkgD Sg n s D' n' S2 -> prf R -> atR n R -> psAr Sg R ->
  prf (apR s R) /\ atR n' (apR s R) /\ psAr S2 (apR s R).
Proof.
  intros Sg n s D' n' S2 R (Hl & Hd & Ht & Hk & Hx & Hq & _) HR [A1 A2] PR.
  refine (conj _ (conj _ _)).
  - apply (proj2 (pf_ap s)); [ exact HR | intros x Hx'; exact (proj1 (Hx x (A1 x Hx')))
                              | intros q Hq'; exact (proj1 (Hq q (A2 q Hq'))) ].
  - apply atR_ap; [ intros x Hx'; exact (proj1 (proj2 (Hx x (A1 x Hx'))))
                  | intros q Hq'; exact (proj1 (proj2 (Hq q (A2 q Hq')))) ].
  - apply (proj2 (psA_pullD DT Sg S2 s)); [ exact HR | exact PR
      | intros x Hx'; destruct (Hx x (A1 x Hx')) as (_ & _ & P & F); exact (conj F P)
      | intros q Hq'; exact (proj1 (proj2 (proj2 (Hq q (A2 q Hq'))))) ].
Qed.

(* The factorization of a type. *)
Lemma pkg_facD_T : forall Sg n s D' n' S2 T, PkgD Sg n s D' n' S2 -> pf T -> atT n T ->
  teqD DT (apT Sg T) (apT S2 (apT s T)).
Proof.
  intros Sg n s D' n' S2 T (Hl & Hd & Ht & Hk & Hx & Hq & _) HT [A1 A2].
  rewrite apT_comp. refine (proj1 (ap_cong_onD DT Sg (scomp S2 s)) T HT _ _).
  - intros x Hx'. exact (proj2 (proj2 (proj2 (Hx x (A1 x Hx'))))).
  - intros q Hq'. exact (proj2 (proj2 (proj2 (Hq q (A2 q Hq'))))).
Qed.

Lemma pkg_facD_R : forall Sg n s D' n' S2 R, PkgD Sg n s D' n' S2 -> prf R -> atR n R ->
  reqD DT (apR Sg R) (apR S2 (apR s R)).
Proof.
  intros Sg n s D' n' S2 R (Hl & Hd & Ht & Hk & Hx & Hq & _) HR [A1 A2].
  rewrite apR_comp. refine (proj2 (ap_cong_onD DT Sg (scomp S2 s)) R HR _ _).
  - intros x Hx'. exact (proj2 (proj2 (proj2 (Hx x (A1 x Hx'))))).
  - intros q Hq'. exact (proj2 (proj2 (proj2 (Hq q (A2 q Hq'))))).
Qed.

(* Two steps compose. *)
Lemma PkgD_comp : forall Sg n s1 D1 n1 S2 s2 D2 n2 S3,
  PkgD Sg n s1 D1 n1 S2 -> PkgD S2 n1 s2 D2 n2 S3 ->
  PkgD Sg n (scomp s2 s1) D2 n2 S3.
Proof.
  intros Sg n s1 D1 n1 S2 s2 D2 n2 S3 P1 P2.
  destruct P1 as (Hl1 & Hd1 & Ht1 & Hk1 & Hx1 & Hq1 & Cv1).
  assert (P2' := P2). destruct P2 as (Hl2 & Hd2 & Ht2 & Hk2 & Hx2 & Hq2 & Cv2).
  refine (conj (Nat.le_trans _ _ _ Hl1 Hl2) (conj Hd2 (conj Ht2 (conj Hk2 (conj _ (conj _ (Cov_trans _ _ _ Cv1 Cv2))))))).
  - intros x Hx. destruct (Hx1 x Hx) as (Hpf & Hat & Hps & Hf).
    change (pf (apT s2 (sT s1 x)) /\ atT n2 (apT s2 (sT s1 x)) /\ psA S3 (apT s2 (sT s1 x)) /\
            teqD DT (sT Sg x) (apT S3 (apT s2 (sT s1 x)))).
    destruct (pkg_apD_T S2 n1 s2 D2 n2 S3 _ P2' Hpf Hat Hps) as (A & B & C).
    refine (conj A (conj B (conj C _))).
    exact (teqD_trans _ _ _ _ Hf (pkg_facD_T S2 n1 s2 D2 n2 S3 _ P2' Hpf Hat)).
  - intros q Hq. destruct (Hq1 q Hq) as (Hpf & Hat & Hps & Hf).
    change (prf (apR s2 (sR s1 q)) /\ atR n2 (apR s2 (sR s1 q)) /\ psAr S3 (apR s2 (sR s1 q)) /\
            reqD DT (sR Sg q) (apR S3 (apR s2 (sR s1 q)))).
    destruct (pkg_apD_R S2 n1 s2 D2 n2 S3 _ P2' Hpf Hat Hps) as (A & B & C).
    refine (conj A (conj B (conj C _))).
    exact (reqD_trans _ _ _ _ Hf (pkg_facD_R S2 n1 s2 D2 n2 S3 _ P2' Hpf Hat)).
Qed.

End Sorted.
