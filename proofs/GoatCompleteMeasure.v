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
Require Import Goat.GoatCompleteArm2E.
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

Lemma ldR_lack_mono : forall (D : denv) n l' R' Sg R, ldR D Sg R -> ldR (lack_tail D n l' R') Sg R.
Proof. intros D n l' R' Sg R H. exact (proj2 (ld_lack_mono D n l' R' Sg) R H). Qed.

(* The peel arm: the first row starts with an entry whose presence is the type [Bool]; the
   call is on the rest, one entry shorter, at the same substitution. *)
Lemma peel_armF : forall m k, URFL m k ->
  forall (D : denv) Sg l P T R1' R2 n,
  is_abs P = true -> (forall s, R2 <> row_Var s) ->
  rsz (apR Sg (row_Maybe l P T R1')) <= m -> rlen (row_Maybe l P T R1') + rlen R2 <= k ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> CycleCutAll DT Sg ->
  prf (row_Maybe l P T R1') -> prf R2 -> atR n (row_Maybe l P T R1') -> atR n R2 ->
  psAr Sg (row_Maybe l P T R1') -> psAr Sg R2 ->
  afr DT Sg (row_Maybe l P T R1') -> afr DT Sg R2 ->
  ldR D Sg (row_Maybe l P T R1') -> ldR D Sg R2 -> EvR (row_Maybe l P T R1') -> EvR R2 ->
  reqD DT (apR Sg (row_Maybe l P T R1')) (apR Sg R2) ->
  exists s D' n' S2, Stable (fun f => unify_rD f D (row_Maybe l P T R1') R2 n = Some (s, D', n')) /\
    PkgC DT D Sg n s D' n' S2.
Proof.
  intros m k IH D Sg l P T R1' R2 n Ha Hn2 Hm Hk Hd Hs Hkr Hc HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq.
  destruct (absent_front_of_ld D Sg n l P T R1' Ha LR1) as (D1 & E).
  destruct (absent_front_inv D n _ D1 R1' E) as (l0 & P0 & T0 & R0 & Eq & _ & ED1 & _ & Hl1).
  injection Eq as <- <- <- <-.
  subst D1.
  set (D1 := lack_tail D n l R1') in *.
  destruct LR1 as [Hlab [LT LR1']]. destruct HR1 as [HP0 [HT HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  destruct PR1 as [PP [PT PR1']]. destruct FR1 as [FP [FT FR1']].
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EP & ET & ER1').
  pose proof (is_abs_is_Bool P Ha) as HPb. subst P.
  assert (HabS : is_abs (apT Sg typ_Bool) = true) by reflexivity.
  assert (Hlk : rlacksD DT l (apR Sg R1') = true)
    by exact (rlacksD_ap D DT (sT Sg) (sR Sg) l R1' (proj2 Hkr) (Hlab HabS)).
  assert (HE : reqD DT (apR Sg R1') (apR Sg R2)).
  { eapply reqD_trans; [ | exact Hreq ]. apply reqD_sym. rewrite apR_Maybe. exact (reqD_absD DT l _ _ Hlk). }
  pose proof (lack_pkg D Sg n l R1' Hd Hs Hkr Hlk) as LP.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ (PkgC_PkgF DT _ _ _ _ _ _ _ LP)) as (Hd1 & Hs1 & Hk1).
  destruct (IH D1 Sg R1' R2 n) as (s & D' & n' & S2 & EU & KU).
  - destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne].
    + right. split; [ exact Heq | cbn [rlen] in Hk; lia ].
    + left. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. cbv [is_abs] in Hm. simpl in Hm. lia.
  - exact Hd1.
  - exact Hs1.
  - exact Hk1.
  - exact Hc.
  - exact HR1'.
  - exact HR2.
  - exact AR1'.
  - exact AR2.
  - exact PR1'.
  - exact PR2.
  - exact FR1'.
  - exact FR2.
  - exact (ldR_lack_mono D n l R1' Sg _ LR1').
  - exact (ldR_lack_mono D n l R1' Sg _ LR2).
  - exact ER1'.
  - exact ER2.
  - exact HE.
  - exists s, D', n', S2. split.
    + eapply Stable_mono; [ | exact (Stable_below _ EU) ].
      intros [|f] Hf; [ contradiction | ]. cbn [Below] in Hf.
      destruct R2 as [ | r2 | l2 T2 R2' | l2 P2 T2 R2']; try exact (False_ind _ (Hn2 r2 eq_refl)).
      all: cbn [unify_rD]; rewrite E; exact Hf.
    + exact (PkgC_comp DT _ _ _ _ _ _ _ _ _ _ _ LP KU).
Qed.

End Measure.
