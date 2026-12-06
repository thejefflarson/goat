(* Completeness of algorithm W, stage 7.8ay: the lexicographic measure and the peel arm
   (docs/design/phase7-proof-plan.md).

   The peel arm of [unify_rD] calls itself on the rest of an absent front, whose [rsz] is
   the same (an absent entry is not counted), so the induction measures a call by the pair
   ([rsz] of the first row's image, the number of entries of the two rows).  [URFL m k] is
   the induction hypothesis for the calls below that pair; [URFL m 0] is the old [URF m].

   [lack_pkg] is the step that records a lack on a tail variable as a [PkgC]: the extension
   is the old substitution, the kind facts are the lack's, and [DsrtA], [ldR] and the
   field condition survive (a lack only adds lacks).  [peel_armF] is the arm.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteCut.
Require Import Goat.GoatCompletePkgC.
Require Import Goat.GoatCompleteArmE.
Require Import Goat.GoatCompleteTransE.
Require Import Goat.GoatCompletePeel.
Require Import Stdlib.micromega.Lia.

Fixpoint rlen (R : row) : nat :=
  match R with
  | row_Empty => 0
  | row_Var _ => 0
  | row_Ext _ _ R' => S (rlen R')
  | row_Maybe _ _ _ R' => S (rlen R')
  end.

(* ---- a lack on a tail variable ---- *)

Lemma rlacksD_tail_var : forall D S l R r,
  rlacksD D l (apR S R) = true -> row_tail R = Some r -> rlacksD D l (sR S r) = true.
Proof.
  intros D S l R r. induction R as [ | q | l0 T R IH | l0 P T R IH ]; intros H Ht; cbn [row_tail] in Ht;
    try discriminate Ht.
  - injection Ht as <-. exact H.
  - rewrite apR_Ext in H. cbn [rlacksD] in H. apply Bool.andb_true_iff in H as [_ H]. exact (IH H Ht).
  - rewrite apR_Maybe in H. cbn [rlacksD] in H. destruct (Nat.eqb l l0).
    + apply Bool.andb_true_iff in H as [_ H]. exact (IH H Ht).
    + exact (IH H Ht).
Qed.

Lemma lack_tail_dsort : forall D n l R a, dsort (lack_tail D n l R) a = dsort D a.
Proof.
  intros D n l R a. unfold lack_tail. destruct (row_tail R); [ | reflexivity ].
  destruct (inb _ n); reflexivity.
Qed.

Section Measure.

Variable DT : denv.

Lemma KR_lack_tail : forall (D : denv) n l R' Sg,
  KR D DT Sg -> rlacksD DT l (apR Sg R') = true -> KR (lack_tail D n l R') DT Sg.
Proof.
  intros D n l R' Sg Hk Hl. unfold lack_tail.
  destruct (row_tail R') as [r|] eqn:Ht; [ | exact Hk ].
  destruct (inb r n) eqn:Eb; [ | exact Hk ].
  split.
  - intros a. exact (proj1 Hk a).
  - intros q. cbn [drk rupd]. destruct (Atom.eq_dec q r) as [->|Hne]; [ | exact (proj2 Hk q) ].
    destruct (proj2 Hk r) as [Hs Hlk]. split.
    + exact Hs.
    + intros l' Hl'. cbn [rk_lacks rk_lack] in Hl'. apply Bool.orb_true_iff in Hl' as [H|H].
      * apply Nat.eqb_eq in H. subst l'. exact (rlacksD_tail_var DT Sg l R' r Hl Ht).
      * exact (Hlk l' H).
Qed.

Lemma DsrtA_lack_tail : forall (D : denv) n l R' Sg, DsrtA D Sg -> DsrtA (lack_tail D n l R') Sg.
Proof.
  intros D n l R' Sg [Hr Hn]. unfold lack_tail. destruct (row_tail R') as [r|]; [ | exact (conj Hr Hn) ].
  destruct (inb r n); [ | exact (conj Hr Hn) ]. split.
  - intros q. cbn [drk rupd]. destruct (Atom.eq_dec q r) as [->|Hne]; [ | exact (Hr q) ].
    destruct (Hr r) as [H|H]; [ left | right ]; exact H.
  - intros y Hy R. exact (Hn y Hy R).
Qed.

Lemma ld_lack_mono : forall (D : denv) n l' R' Sg,
  (forall T, ldT D Sg T -> ldT (lack_tail D n l' R') Sg T) /\
  (forall R, ldR D Sg R -> ldR (lack_tail D n l' R') Sg R).
Proof.
  intros D n l' R' Sg. apply typ_row_mutind; cbn [ldT ldR]; try (intros; exact I);
    try (intros; contradiction).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH H. exact (IH H).
  - intros w A IH H. exact (IH H).
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]]. refine (conj _ (conj (IHT HT) (IHR HR))).
    intros Ha. exact (lack_tail_mono D n l' R' l R (HP Ha)).
Qed.

(* The step that records the lack, as a package: the substitution is the identity and the
   extension is the old substitution. *)
Lemma lack_pkg : forall (D : denv) Sg n l R',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> rlacksD DT l (apR Sg R') = true ->
  PkgC DT D Sg n sid (lack_tail D n l R') n Sg.
Proof.
  intros D Sg n l R' Hd Hs Hk Hl.
  pose proof (lack_tail_good D n l R' Hd) as G.
  pose proof (KR_lack_tail D n l R' Sg Hk Hl) as Hk1.
  pose proof (DsrtA_lack_tail D n l R' Sg Hs) as Hs1.
  refine (PkgC_same _ _ _ _ _ _ _ (conj (conj (PkgD_id DT Sg _ n (Good_DOk _ _ _ _ _ G) (DsrtA_DrowW _ _ Hs1) Hk1)
            (conj (Good_kres _ _ _ _ _ G) (conj (Good_rkres _ _ _ _ _ G) (conj _ _)))) (conj _ (conj _ Hs1)))).
  - intros x _. exact I.
  - intros q _. exact I.
  - intros x _. exact I.
  - intros q _. exact I.
Qed.

(* The induction hypothesis for row calls below the pair ([m], [k]): a smaller [rsz] of the
   first row's image, or the same [rsz] and fewer entries in the two rows.  The peel and
   forced-absent arms keep [rsz] and shorten the rows; the present arm shrinks [rsz], so it
   needs only [URF]. *)
Definition URFL (m k : nat) : Prop := forall (D : denv) Sg R1 R2 n,
  (rsz (apR Sg R1) < m \/ (rsz (apR Sg R1) = m /\ rlen R1 + rlen R2 < k)) ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> CycleCutAll DT Sg ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  reqD DT (apR Sg R1) (apR Sg R2) ->
  exists s D' n' S2, Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\ PkgC DT D Sg n s D' n' S2.

Lemma URFL_URF : forall m, URFL m 0 -> URF DT m.
Proof.
  intros m H D Sg R1 R2 n Hlt. apply (H D Sg R1 R2 n). left. exact Hlt.
Qed.

Lemma URF_URFL : forall m, URF DT m -> URFL m 0.
Proof.
  intros m H D Sg R1 R2 n [Hlt|[_ Hk]]; [ | lia ].
  apply (H D Sg R1 R2 n Hlt).
Qed.

End Measure.
