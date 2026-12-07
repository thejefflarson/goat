(* Completeness of algorithm W, stages 7.8ay and 7.8bt: the lexicographic measure and the
   peel arm (docs/design/phase7-proof-plan.md).

   The induction measures a call by the triple ([nuT]/[nuR], the number of atoms of its two
   inputs; [tsz]/[rsz] of the first input's image; for a row call the number of entries of
   the two rows, for a type call 0), ordered lexicographically ([Below3]).  [TRIS v m k] is
   the induction hypothesis for every call below the triple, at a simulation map given
   before the step ([SimT]/[SimR]).  [URFLS v m k] is what the row arms read off it: the
   calls whose atoms number at most [v] and whose pair is below ([m], [k]).  Each arm
   derives the simulation of its recursive call's inputs before the call.  The peel and
   forced-absent arms keep [rsz], shorten the rows and do not add atoms ([nuR_sub],
   [nuR_prog], [nuR_nf]).

   [lack_pkg] is the step that records a lack on a tail variable as a [PkgF]: the extension
   is the old substitution, the kind facts are the lack's, and [DsrtA], [ldR] and the
   field condition survive (a lack only adds lacks), and the simulation asks less of an
   environment that lacks more ([hsim_lacks]).  [peel_armF] and [forced_armF] are the
   arms; [rw_armF] is the present arm, with the field call after a rewrite onto a tail
   taken as the premise [VarLeafS].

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
Require Import Goat.GoatCompleteProgress.
Require Import Goat.GoatCompleteArmE.
Require Import Goat.GoatCompleteTransE.
Require Import Goat.GoatCompleteArm2E.
Require Import Goat.GoatCompletePeel.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsRw.
Require Import Goat.GoatCompleteUnifyE.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompleteRwE.
Require Import Goat.GoatCompleteRwF.
Require Import Stdlib.micromega.Lia.

Fixpoint rlen (R : row) : nat :=
  match R with
  | row_Empty => 0
  | row_Var _ => 0
  | row_Ext _ _ R' => S (rlen R')
  | row_Maybe _ _ _ R' => S (rlen R')
  end.

(* No entry on the spine of [R] has the presence [Bool]: W hands its row calls rows it has
   normalized, and [nfR] drops a [Bool] entry whose rest lacks its label ([snb_nf]). *)
Fixpoint SpineNoBool (R : row) : Prop :=
  match R with
  | row_Ext _ _ R' => SpineNoBool R'
  | row_Maybe _ P _ R' => is_abs P = false /\ SpineNoBool R'
  | _ => True
  end.

Lemma snb_nf : forall D Sg R, ldR D Sg R -> SpineNoBool (nfR D R).
Proof.
  intros D Sg R. induction R as [ | q | l0 T R IH | l0 P T R IH ]; intros LR; try exact I.
  - rewrite nfR_ext. exact (IH (proj2 LR)).
  - destruct LR as (Hl & _ & LR). rewrite nfR_maybe.
    destruct (is_abs P) eqn:Ea; cbn [andb].
    + assert (Hl' : rlacksD D l0 (nfR D R) = true).
      { rewrite nf_rlacksD. apply Hl. rewrite (is_abs_is_Bool P Ea). reflexivity. }
      rewrite Hl'. exact (IH LR).
    + cbn [SpineNoBool]. rewrite nfT_is_abs. exact (conj Ea (IH LR)).
Qed.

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
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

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
  PkgF DT D Sg n sid (lack_tail D n l R') n Sg.
Proof.
  intros D Sg n l R' Hd Hs Hk Hl.
  pose proof (lack_tail_good D n l R' Hd) as G.
  pose proof (KR_lack_tail D n l R' Sg Hk Hl) as Hk1.
  pose proof (DsrtA_lack_tail D n l R' Sg Hs) as Hs1.
  refine (conj (conj (PkgD_id DT Sg _ n (Good_DOk _ _ _ _ _ G) (DsrtA_DrowW _ _ Hs1) Hk1)
            (conj (Good_kres _ _ _ _ _ G) (conj (Good_rkres _ _ _ _ _ G) (conj _ _)))) (conj _ (conj _ Hs1))).
  - intros x _. exact I.
  - intros q _. exact I.
  - intros x _. exact I.
  - intros q _. exact I.
Qed.

Definition Below3 (a b c v m k : nat) : Prop := a < v \/ (a = v /\ (b < m \/ (b = m /\ c < k))).

(* The induction hypothesis takes the simulation map before the step, so the extension [S2]
   it returns may depend on the map: the cut route of the bind leaf picks it from the map. *)
Definition TRIS (v m k : nat) : Prop :=
  (forall (D : denv) Sg T1 T2 n ht hr PA G,
    Below3 (nuT T1 T2) (tsz (apT Sg T1)) 0 v m k -> DOk D n -> DsrtA D Sg -> KR D DT Sg ->
    pf T1 -> pf T2 -> atT n T1 -> atT n T2 -> psA Sg T1 -> psA Sg T2 ->
    af DT Sg T1 -> af DT Sg T2 -> ldT D Sg T1 -> ldT D Sg T2 -> EvT T1 -> EvT T2 ->
    teqD DT (apT Sg T1) (apT Sg T2) -> SimT E DT Sd Sr ht hr PA G D Sg T1 T2 ->
    exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_tD f D T1 T2 n = Some (s, D', n')) /\
      PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2) /\
  (forall (D : denv) Sg R1 R2 n ht hr PA GR,
    Below3 (nuR R1 R2) (rsz (apR Sg R1)) (rlen R1 + rlen R2) v m k -> DOk D n -> DsrtA D Sg -> KR D DT Sg ->
    SpineNoBool R2 -> prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
    afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
    reqD DT (apR Sg R1) (apR Sg R2) -> SimR E DT Sd Sr ht hr PA GR D Sg R1 R2 ->
    exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
      PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2).

Definition URFLS (v m k : nat) : Prop := forall (D : denv) Sg R1 R2 n ht hr PA GR,
  nuR R1 R2 <= v -> (rsz (apR Sg R1) < m \/ (rsz (apR Sg R1) = m /\ rlen R1 + rlen R2 < k)) ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  reqD DT (apR Sg R1) (apR Sg R2) -> SimR E DT Sd Sr ht hr PA GR D Sg R1 R2 ->
  exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.

Lemma TRIS_URFLS : forall v m k, TRIS v m k -> URFLS v m k.
Proof.
  intros v m k [_ H] D Sg R1 R2 n ht hr PA GR Hv Hlt. apply (H D Sg R1 R2 n ht hr PA GR). unfold Below3.
  destruct (Nat.eq_dec (nuR R1 R2) v) as [->|Hne]; [ right; split; [ reflexivity | ] | left; lia ].
  destruct Hlt as [Hlt|[-> Hk]]; [ left; exact Hlt | right; split; [ reflexivity | exact Hk ] ].
Qed.

(* A step that promises [Ptw] for every simulating map gives it at the one map in hand. *)
Lemma xt_use : forall (D : denv) Sg T1 T2 n ht hr PA G,
  (exists s D' n' S2, Stable (fun f => unify_tD f D T1 T2 n = Some (s, D', n')) /\
     PkgF DT D Sg n s D' n' S2 /\ XT E DT Sd Sr D Sg n s D' S2 T1 T2) ->
  SimT E DT Sd Sr ht hr PA G D Sg T1 T2 ->
  exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_tD f D T1 T2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros D Sg T1 T2 n ht hr PA G (s & D' & n' & S2 & EU & KU & XU) (H1 & H2 & O1 & O2).
  destruct (XU ht hr PA G H1 H2 O1 O2) as (ht' & hr' & PA' & Pt).
  exists s, D', n', S2, ht', hr', PA'. exact (conj EU (conj KU Pt)).
Qed.

Lemma xr_use : forall (D : denv) Sg R1 R2 n ht hr PA GR,
  (exists s D' n' S2, Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
     PkgF DT D Sg n s D' n' S2 /\ XR E DT Sd Sr D Sg n s D' S2 R1 R2) ->
  SimR E DT Sd Sr ht hr PA GR D Sg R1 R2 ->
  exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros D Sg R1 R2 n ht hr PA GR (s & D' & n' & S2 & EU & KU & XU) (H1 & H2 & O1 & O2).
  destruct (XU ht hr PA GR H1 H2 O1 O2) as (ht' & hr' & PA' & Pt).
  exists s, D', n', S2, ht', hr', PA'. exact (conj EU (conj KU Pt)).
Qed.

Lemma URF_URFLS : forall v m, URF DT E Sd Sr m -> URFLS v m 0.
Proof.
  intros v m H D Sg R1 R2 n ht hr PA GR _ [Hlt|[_ Hk]] Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2
    Hreq HS; [ | lia ].
  exact (xr_use D Sg R1 R2 n ht hr PA GR
           (H D Sg R1 R2 n Hlt Hd Hs Hkr HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq) HS).
Qed.

Lemma ldR_lack_mono : forall (D : denv) n l' R' Sg R, ldR D Sg R -> ldR (lack_tail D n l' R') Sg R.
Proof. intros D n l' R' Sg R H. exact (proj2 (ld_lack_mono D n l' R' Sg) R H). Qed.

(* The peel arm: the first row starts with an entry whose presence is the type [Bool]; the
   call is on the rest, one entry shorter, at the same substitution. *)
Lemma peel_armF : forall v m k, URFLS v m k ->
  forall (D : denv) Sg l P T R1' R2 n ht hr PA GR,
  is_abs P = true -> (forall s, R2 <> row_Var s) ->
  rsz (apR Sg (row_Maybe l P T R1')) <= m -> rlen (row_Maybe l P T R1') + rlen R2 <= k ->
  nuR (row_Maybe l P T R1') R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf (row_Maybe l P T R1') -> prf R2 -> atR n (row_Maybe l P T R1') -> atR n R2 ->
  psAr Sg (row_Maybe l P T R1') -> psAr Sg R2 ->
  afr DT Sg (row_Maybe l P T R1') -> afr DT Sg R2 ->
  ldR D Sg (row_Maybe l P T R1') -> ldR D Sg R2 -> EvR (row_Maybe l P T R1') -> EvR R2 ->
  reqD DT (apR Sg (row_Maybe l P T R1')) (apR Sg R2) ->
  SimR E DT Sd Sr ht hr PA GR D Sg (row_Maybe l P T R1') R2 ->
  exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_rD f D (row_Maybe l P T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros v m k IH D Sg l P T R1' R2 n ht hr PA GR Ha Hn2 Hm Hk Hv Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2
    LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2).
  assert (Hnu : nuR R1' R2 <= v) by (eapply Nat.le_trans; [ | exact Hv ]; apply nuR_sub; intros y Hy; cbn [ftv_row frv_row ftv_typ frv_typ] in Hy |- *; clear -Hy; fsetdec).
  destruct (absent_front_of_ld D Sg n l P T R1' Ha LR1) as (D1 & Eaf).
  destruct (absent_front_inv D n _ D1 R1' Eaf) as (l0 & P0 & T0 & R0 & Eq & _ & ED1 & _ & Hl1).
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
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP) as (Hd1 & Hs1 & Hk1).
  destruct H1 as [_ HR]. destruct O1 as (_ & _ & OR).
  assert (Hl : forall r m, rk_lacks (drk D r) m = true -> rk_lacks (drk D1 r) m = true)
    by (intros r0 m0 Hm0; exact (lack_tail_lacks D n l R1' r0 m0 Hm0)).
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D D1 Sg Hl) _ _ HR) as HRl.
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D D1 Sg Hl) _ _ H2) as H2'.
  assert (HRg : hsimR E ht hr D1 DT Sd Sr Sg GR R1').
  { refine (hsimR_agree E ht hr D1 DT Sd Sr Sg Hub _ _ _ HRl _). intros m0 Hm0. apply agree_rest_l.
    intros ->. rewrite Hl1 in Hm0. discriminate Hm0. }
  destruct (IH D1 Sg R1' R2 n ht hr PA GR) as (s & D' & n' & S2 & ht' & hr' & PA' & EU & KU & Pt).
  - exact Hnu.
  - destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne].
    + right. split; [ exact Heq | cbn [rlen] in Hk; lia ].
    + left. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. cbv [is_abs] in Hm. simpl in Hm. lia.
  - exact Hd1.
  - exact Hs1.
  - exact Hk1.
  - exact Hsn.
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
  - exact (conj HRg (conj H2' (conj OR O2))).
  - exists s, D', n', S2, ht', hr', PA'. refine (conj _ (conj _ _)).
    + eapply Stable_mono; [ | exact (Stable_below _ EU) ].
      intros [|f] Hf; [ contradiction | ]. cbn [Below] in Hf.
      destruct R2 as [ | r2 | l2 T2 R2' | l2 P2 T2 R2']; try exact (False_ind _ (Hn2 r2 eq_refl)).
      all: cbn [unify_rD]; rewrite Eaf; exact Hf.
    + exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP KU).
    + exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (Ptw_id E DT Sd Sr D D1 PA ht hr n Sg) LP Pt KU).
Qed.

Lemma rlen_nfR_le : forall D R, rlen (nfR D R) <= rlen R.
Proof.
  intros D R. induction R as [ | q | l0 T R IH | l0 P T R IH ]; cbn [rlen nfR]; try lia.
  - destruct (is_abs P && rlacksD D l0 (nfR D R)); cbn [rlen]; lia.
Qed.

Lemma rlen_apR_bs : forall ps R, rlen (apR (bool_sub ps) R) = rlen R.
Proof.
  intros ps R. induction R as [ | q | l0 T R IH | l0 P T R IH ]; try reflexivity.
  - unfold apR. cbn [ap_row]. change (sR (bool_sub ps) q) with (sR (bool_sub ps) q).
    rewrite (bool_sub_R ps q). reflexivity.
  - rewrite apR_Ext. cbn [rlen]. rewrite IH. reflexivity.
  - rewrite apR_Maybe. cbn [rlen]. rewrite IH. reflexivity.
Qed.

(* The forced-absent arm: the first row starts with an optional entry whose presence is a
   variable the substitution reads [Bool], and no rewrite of the second row is possible (the
   guard blocks it, so the presence is not [Unit]).  The arm records the lack, sets the
   variable to [Bool] and continues on the normal forms of the two rests. *)
Lemma forced_armF : forall v m k, URFLS v m k ->
  forall (D : denv) Sg l p T R1' R2 n ht hr PA GR,
  (forall s, R2 <> row_Var s) ->
  rewrite_row l (side_av (row_Maybe l (typ_Var p) T R1')) D R2 n = None ->
  rsz (apR Sg (row_Maybe l (typ_Var p) T R1')) <= m -> rlen (row_Maybe l (typ_Var p) T R1') + rlen R2 <= k ->
  nuR (row_Maybe l (typ_Var p) T R1') R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf (row_Maybe l (typ_Var p) T R1') -> prf R2 -> atR n (row_Maybe l (typ_Var p) T R1') -> atR n R2 ->
  psAr Sg (row_Maybe l (typ_Var p) T R1') -> psAr Sg R2 ->
  afr DT Sg (row_Maybe l (typ_Var p) T R1') -> afr DT Sg R2 ->
  ldR D Sg (row_Maybe l (typ_Var p) T R1') -> ldR D Sg R2 ->
  EvR (row_Maybe l (typ_Var p) T R1') -> EvR R2 ->
  reqD DT (apR Sg (row_Maybe l (typ_Var p) T R1')) (apR Sg R2) ->
  SimR E DT Sd Sr ht hr PA GR D Sg (row_Maybe l (typ_Var p) T R1') R2 ->
  exists s D' n' S2 ht' hr' PA',
    Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros v m k IH D Sg l p T R1' R2 n ht hr PA GR Hn2 Hrw Hm Hk Hv Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2
    LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2).
  assert (Hnu : forall D', nuR (nfR D' (apR (bool_sub (p :: nil)) R1')) (nfR D' (apR (bool_sub (p :: nil)) R2)) <= v).
  { intros D'. eapply Nat.le_trans; [ apply nuR_nf | ]. eapply Nat.le_trans; [ | exact Hv ].
    apply (nuR_prog n n (bool_sub (p :: nil))).
    - apply Prog_bs; [ intros q [<-|[]]; cbn [ftv_row ftv_typ]; clear; fsetdec
                     | exact (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) | exact (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) ].
    - intros y Hy; cbn [ftv_row frv_row ftv_typ frv_typ] in Hy |- *; clear -Hy; fsetdec.
    - intros y Hy; cbn [ftv_row frv_row ftv_typ frv_typ] in Hy |- *; clear -Hy; fsetdec. }
  assert (HPb : sT Sg p = typ_Bool).
  { destruct PR1 as [PP _]. cbn [psA] in PP. change (apT Sg (typ_Var p)) with (sT Sg p) in PP.
    destruct PP as [Eu|Eb]; [ | exact Eb ].
    exfalso. refine (side_guard_passesD DT Sg (row_Maybe l (typ_Var p) T R1') R2 l (typ_Var p) T R1' D n
                       eq_refl _ Hreq Hrw).
    change (apT Sg (typ_Var p)) with (sT Sg p). rewrite Eu. apply teq_refl. }
  destruct (absent_forced_some D DT Sg n l p T R1' Hkr HPb LR1) as (D1 & EF).
  destruct (absent_forced_inv D n _ l R1' p D1 EF) as (_ & _ & ED1 & Hl1). subst D1.
  set (D1 := lack_tail D n l R1') in *.
  destruct LR1 as [Hlab [LT LR1']]. destruct HR1 as [HP0 [HT HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  destruct PR1 as [PP [PT PR1']]. destruct FR1 as [FP [FT FR1']].
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EP & ET & ER1').
  assert (HabS : is_abs (apT Sg (typ_Var p)) = true)
    by (change (is_abs (sT Sg p) = true); rewrite HPb; reflexivity).
  assert (Hlk : rlacksD DT l (apR Sg R1') = true)
    by exact (rlacksD_ap D DT (sT Sg) (sR Sg) l R1' (proj2 Hkr) (Hlab HabS)).
  assert (HE : reqD DT (apR Sg R1') (apR Sg R2)).
  { eapply reqD_trans; [ | exact Hreq ]. apply reqD_sym. rewrite apR_Maybe.
    change (apT Sg (typ_Var p)) with (sT Sg p). rewrite HPb. exact (reqD_absD DT l _ _ Hlk). }
  pose proof (lack_pkg D Sg n l R1' Hd Hs Hkr Hlk) as LP.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP) as (Hd1 & Hs1 & Hk1).
  assert (Hps : forall q, In q (p :: nil) -> sT Sg q = typ_Bool).
  { intros q [<-|[]]. exact HPb. }
  pose proof (PkgF_bs DT D1 Sg n (p :: nil) Hd1 Hs1 Hk1 Hps) as BSF.
  assert (Hevp : ev p) by exact (ev_var_T p EP).
  assert (Hokb : OkS (bool_sub (p :: nil)))
    by exact (OkS_comp _ _ OkS_id (OkS_sbT p typ_Bool Hevp EvT_Bool I)).
  destruct (pkg_next_R DT D1 Sg n _ D1 n Sg R1' BSF HR1' AR1' PR1' FR1' (ldR_lack_mono D n l R1' Sg _ LR1'))
    as (e1 & e2 & e3 & e4 & e5 & e6).
  destruct (pkg_next_R DT D1 Sg n _ D1 n Sg R2 BSF HR2 AR2 PR2 FR2 (ldR_lack_mono D n l R1' Sg _ LR2))
    as (f1 & f2 & f3 & f4 & f5 & f6).
  assert (HC : reqD DT (apR Sg (apR (bool_sub (p :: nil)) R1')) (apR Sg (apR (bool_sub (p :: nil)) R2))).
  { eapply reqD_trans; [ apply reqD_sym; exact e6 | ]. eapply reqD_trans; [ exact HE | exact f6 ]. }
  destruct (nf_pair DT D1 Sg n _ _ (proj2 Hk1) e1 f1 e2 f2 e3 f3 e4 f4 e5 f5
              (EvR_ap _ _ Hokb ER1') (EvR_ap _ _ Hokb ER2) HC)
    as (n1' & n2' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
  destruct H1 as [_ HR]. destruct O1 as (Op & _ & OR).
  assert (Hl : forall r m, rk_lacks (drk D r) m = true -> rk_lacks (drk D1 r) m = true)
    by (intros r0 m0 Hm0; exact (lack_tail_lacks D n l R1' r0 m0 Hm0)).
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D D1 Sg Hl) _ _ HR) as HRl.
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D D1 Sg Hl) _ _ H2) as H2'.
  assert (HRg : hsimR E ht hr D1 DT Sd Sr Sg GR R1').
  { refine (hsimR_agree E ht hr D1 DT Sd Sr Sg Hub _ _ _ HRl _). intros m0 Hm0. apply agree_rest_l.
    intros ->. rewrite Hl1 in Hm0. discriminate Hm0. }
  assert (Hpa : forall q, In q (p :: nil) -> PA q) by (intros q [<-|[]]; exact Op).
  pose proof (Ptw_bs E DT Sd Sr D1 PA ht hr n Sg (p :: nil) Hpa) as Pb.
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pb BSF) as [_ AbR].
  destruct (AbR R1' GR HRg OR AR1') as [Hb1 Ob1]. destruct (AbR R2 GR H2' O2 AR2) as [Hb2 Ob2].
  pose proof (proj2 (hsim_nf E ht hr D1 DT Sd Sr Sg Hub) _ _ Hb1) as Hnf1.
  pose proof (proj2 (hsim_nf E ht hr D1 DT Sd Sr Sg Hub) _ _ Hb2) as Hnf2.
  destruct (IH D1 Sg (nfR D1 (apR (bool_sub (p :: nil)) R1')) (nfR D1 (apR (bool_sub (p :: nil)) R2)) n ht hr PA GR)
    as (s2 & D3 & n4 & S5 & ht' & hr' & PA' & EU & KU & Pt).
  - exact (Hnu D1).
  - destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne].
    + right. split.
      * rewrite Hszn. rewrite <- (reqD_rsz _ _ _ e6). exact Heq.
      * pose proof (rlen_nfR_le D1 (apR (bool_sub (p :: nil)) R1')) as A1.
        pose proof (rlen_nfR_le D1 (apR (bool_sub (p :: nil)) R2)) as A2.
        rewrite rlen_apR_bs in A1, A2. cbn [rlen] in Hk. lia.
    + left. rewrite Hszn. rewrite <- (reqD_rsz _ _ _ e6).
      rewrite apR_Maybe in Hm. cbn [rsz] in Hm. change (apT Sg (typ_Var p)) with (sT Sg p) in Hm.
      rewrite HPb in Hm. cbn [is_abs] in Hm. lia.
  - exact Hd1.
  - exact Hs1.
  - exact Hk1.
  - exact (snb_nf D1 Sg _ f5).
  - exact n1'.
  - exact n2'.
  - exact n3'.
  - exact n4'.
  - exact n5'.
  - exact n6'.
  - exact n7'.
  - exact n8'.
  - exact n9'.
  - exact n10'.
  - exact n11'.
  - exact n12'.
  - exact hC.
  - exact (conj Hnf1 (conj Hnf2 (conj (Pos_nf _ _ _ Ob1) (Pos_nf _ _ _ Ob2)))).
  - exists (scomp s2 (bool_sub (p :: nil))), D3, n4, S5, ht', hr', PA'. refine (conj _ (conj _ _)).
    + eapply Stable_mono; [ | exact (Stable_below _ EU) ].
      intros [|f] Hf; [ contradiction | ]. cbn [Below] in Hf.
      change (unify_rD f D1 (nfR D1 (apR (bool_sub (p :: nil)) R1')) (nfR D1 (apR (bool_sub (p :: nil)) R2)) n
                = Some (s2, D3, n4)) in Hf.
      destruct R2 as [ | r2 | l2 T2 R2' | l2 P2 T2 R2']; try exact (False_ind _ (Hn2 r2 eq_refl));
      cbn [unify_rD absent_front is_abs row_head]; rewrite Hrw, EF;
        exact (f_equal (fun o : option (sub * denv * nat) => match o with
                          | Some (s2', D3', n4') => Some (scomp s2' (bool_sub (p :: nil)), D3', n4')
                          | None => None end) Hf).
    + exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP BSF) KU).
    + exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (Ptw_id E DT Sd Sr D D1 PA ht hr n Sg) LP Pb BSF)
               (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP BSF) Pt KU).
Qed.

(* The variable arm of [unify_tD] at a type against a variable.  It does not recurse, so it
   needs no measure; [rw_armF] takes it for the field call of a rewrite onto a tail, whose
   fresh field variable may occur in the field behind entries the bind cuts (7.8br item 3). *)
Definition VarLeafS : Prop := forall (D : denv) Sg X b n ht hr PA G,
  DOk D n -> DsrtA D Sg -> KR D DT Sg ->
  pf X -> pf (typ_Var b) -> atT n X -> atT n (typ_Var b) -> psA Sg X -> psA Sg (typ_Var b) ->
  af DT Sg X -> af DT Sg (typ_Var b) -> ldT D Sg X -> ldT D Sg (typ_Var b) -> EvT X -> EvT (typ_Var b) ->
  teqD DT (apT Sg X) (apT Sg (typ_Var b)) -> SimT E DT Sd Sr ht hr PA G D Sg X (typ_Var b) ->
  exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_tD f D X (typ_Var b) n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.

(* The present arm: the first row's front entry is present, the rewrite presents its label in
   the second row, and W unifies the presences, the fields and the rests.  The field is
   smaller than the row and the rest has fewer entries counted by [rsz]; the atoms do not
   grow ([atoms_F], [atoms_N]), except on the field call after a rewrite onto a tail. *)
Lemma rw_armF : forall v m k, TRIS v m k -> VarLeafS ->
  forall (D : denv) Sg R1 R2 n l P T R1' ht hr PA GR,
  row_head R1 = Some (l, P, T, R1') -> (forall r, R1 <> row_Var r) -> (forall s, R2 <> row_Var s) ->
  apT Sg P = typ_Unit -> rsz (apR Sg R1) <= m -> nuR R1 R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  reqD DT (apR Sg R1) (apR Sg R2) -> SimR E DT Sd Sr ht hr PA GR D Sg R1 R2 ->
  exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros v m k IH VL D Sg R1 R2 n l P T R1' ht hr PA GR Hh Hn1 Hn2 HP Hm Hv Hd Hs Hk _
    HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (G1 & G2 & Q1 & Q2).
  destruct (row_frontF DT D Sg n R1 l P T R1' Hh HR1 AR1 PR1 FR1 LR1 ER1 HP)
    as (HPf & HTf & Hr1' & Ap & At & Ar1' & PsT & PsR1' & AfT & AfR1' & LdT & LdR1' & EvTT & EvR1' & EvPP & Hsz).
  pose proof (tsz_pos (apT Sg T)) as Hpos.
  destruct (rewrite_ucF DT E Sd Sr Hub D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2)
    as (P' & T' & R2' & s0 & D0 & n1 & S2 & sp & D1 & n2 & S3 & E0 & Pk0 & HPU & F1 & F2 & F3 & F4 & F5
        & F6 & F7 & F8 & HTT & HRR & EA & KAF & Sh0 & XA).
  destruct (rewrite_row_sound l (side_av R1) D R2 n P' T' R2' s0 D0 n1 E0 ER2) as (Hs0 & EP' & ET' & ER2' & _ & _).
  destruct (rw_ldafF DT l (side_av R1) D Sg S2 s0 D0 n n1 Pk0 R2 P' T' R2' E0 HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ Pk0) as (Hd0 & Hss0 & Hk0).
  destruct (stable_okS_T D0 (apT s0 P) P' n1 sp D1 n2 EA Hd0 (EvT_ap s0 P Hs0 EvPP) EP') as (Hsp & _).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KAF) as (Hd1 & Hss1 & Hk1).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk0 KAF) as K01.
  destruct (XA ht hr PA GR G1 G2 Q1 Q2) as (ht1 & hr1 & PA1 & Pt1 & HT' & OT' & HR2' & OR2').
  destruct (front_sim E DT Sd Sr ht hr D Sg PA GR R1 l P T R1' Hh (unit_not_abs Sg P HP) G1 Q1)
    as (HT & OT & HR1' & OR1').
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [A1T A1R].
  destruct (A1T T _ HT OT At) as [HTa OTa]. rewrite <- apT_comp in HTa, OTa.
  (* the fields *)
  destruct (pkg_next_T DT D Sg n s0 D0 n1 S2 T Pk0 HTf At PsT AfT LdT) as (b1 & b2 & b3 & b4 & b5 & b6).
  assert (hBB : teqD DT (apT S2 (apT s0 T)) (apT S2 T')).
  { eapply teqD_trans; [ apply teqD_sym; exact b6 | ]. apply teqD_sym. exact HTT. }
  destruct (arrow_second_call DT D0 S2 n1 sp D1 n2 S3 (apT s0 T) T' KAF b1 F3 b2 F4 b3 F5 b4 AfT' b5 LdT' hBB)
    as (c1 & c1' & c2 & c2' & c3 & c3' & c4 & c4' & c5 & c5' & hB).
  destruct (pkg_next_T DT D0 S2 n1 sp D1 n2 S3 (apT s0 T) KAF b1 b2 b3 b4 b5) as (_ & _ & _ & _ & _ & b7).
  assert (mB : tsz (apT S3 (apT sp (apT s0 T))) < m).
  { rewrite <- (teqD_tsz _ _ _ b7). rewrite <- (teqD_tsz _ _ _ b6). lia. }
  assert (EvB : EvT (apT sp (apT s0 T))) by exact (EvT_ap sp _ Hsp (EvT_ap s0 T Hs0 EvTT)).
  assert (EvB' : EvT (apT sp T')) by exact (EvT_ap sp _ Hsp ET').
  destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ E0) as (W1 & W2 & Cs).
  assert (HsP : forall p, P = typ_Var p -> old n p).
  { intros p ->. apply (proj1 Ap). cbn [ftv_typ]. clear. fsetdec. }
  assert (Below : forall X Y, nuT X Y <= v -> tsz (apT S3 X) < m -> Below3 (nuT X Y) (tsz (apT S3 X)) 0 v m k).
  { intros X Y H1 H2. unfold Below3. destruct (Nat.eq_dec (nuT X Y) v) as [Ev|Ne]; [ right; split; [ exact Ev | left; exact H2 ] | left; lia ]. }
  assert (FB : exists s1 D2 n3 S4 ht2 hr2 PA2,
                 Stable (fun f => unify_tD f D1 (apT sp (apT s0 T)) (apT sp T') n2 = Some (s1, D2, n3)) /\
                 PkgF DT D1 S3 n2 s1 D2 n3 S4 /\ Ptw E DT Sd Sr D1 PA1 PA2 ht1 ht2 hr1 hr2 n2 S3 s1 D2 S4).
  { destruct Cs as [(Es0 & ED0 & En1 & H1 & H2 & H3 & H4)|[(_ & _ & _ & EQ' & _)|[(r & _ & _ & _ & EQ' & _)|(r & Et & _ & Es0 & EQ' & EU' & _ & En1)]]].
    - subst s0 D0 n1. destruct EA as (f0 & EA0). pose proof (EA0 f0 (le_n _)) as EA1. rewrite apT_id in EA1.
      rewrite apR_id in W1, W2.
      destruct (atoms_F f0 D R1 R2 n l P T R1' P' T' R2' sp D1 n2 Hh Hd ER1 ER2 AR1 AR2 H1 H2 H3 H4 W1 W2 EA1) as (Nf & _).
      assert (Nf' : nuT (apT sp (apT sid T)) (apT sp T') <= v) by (rewrite apT_id; exact (Nat.le_trans _ _ _ Nf Hv)).
      exact (proj1 IH D1 S3 (apT sp (apT sid T)) (apT sp T') n2 ht1 hr1 PA1 (gfld GR l) (Below _ _ Nf' mB)
               Hd1 Hss1 Hk1 c1 c1' c2 c2' c3 c3' c4 c4' c5 c5' EvB EvB' hB (conj HTa (conj HT' (conj OTa OT')))).
    - rewrite EQ' in HPU. discriminate HPU.
    - rewrite EQ' in HPU. discriminate HPU.
    - assert (Fa : apT sp T' = typ_Var (ea (S n))).
      { rewrite EU'. change (apT sp (typ_Var (ea (S n)))) with (sT sp (ea (S n))).
        destruct (proj1 (proj2 Sh0) (ea (S n))) as [Ev | [[Hi|Hi] _]]; [ exact Ev | | ].
        - exfalso. rewrite Es0 in Hi. apply (proj2 (apT_sbR_shape _ _ P)) in Hi.
          exact (old_fresh n (S n) ltac:(lia) (HsP _ Hi)).
        - exfalso. rewrite EQ' in Hi. injection Hi as Hi. apply ea_inj in Hi. lia. }
      rewrite Fa in c1', c2', c3', c4', c5', EvB', hB, HT', OT' |- *.
      exact (VL D1 S3 (apT sp (apT s0 T)) (ea (S n)) n2 ht1 hr1 PA1 (gfld GR l) Hd1 Hss1 Hk1
               c1 c1' c2 c2' c3 c3' c4 c4' c5 c5' EvB EvB' hB (conj HTa (conj HT' (conj OTa OT')))). }
  destruct FB as (s1 & D2 & n3 & S4 & ht2 & hr2 & PA2 & EB & KBF & Pt2).
  destruct (stable_okS_T D1 _ _ n2 s1 D2 n3 EB Hd1 EvB EvB') as (Hs1 & _).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KBF) as (Hd2 & Hss2 & Hk2).
  (* the rests *)
  destruct (pkg_next_R DT D Sg n s0 D0 n1 S2 R1' Pk0 Hr1' Ar1' PsR1' AfR1' LdR1') as (e1 & e2 & e3 & e4 & e5 & e6).
  destruct (pkg_next_R DT D0 S2 n1 sp D1 n2 S3 _ KAF e1 e2 e3 e4 e5) as (f1 & f2 & f3 & f4 & f5 & f6).
  destruct (pkg_next_R DT D1 S3 n2 s1 D2 n3 S4 _ KBF f1 f2 f3 f4 f5) as (g1 & g2 & g3 & g4 & g5 & g6).
  destruct (pkg_next_R DT D0 S2 n1 sp D1 n2 S3 R2' KAF F6 F7 F8 AfR2' LdR2') as (f1' & f2' & f3' & f4' & f5' & f6').
  destruct (pkg_next_R DT D1 S3 n2 s1 D2 n3 S4 _ KBF f1' f2' f3' f4' f5') as (g1' & g2' & g3' & g4' & g5' & g6').
  assert (EvR1c : EvR (apR s1 (apR sp (apR s0 R1')))).
  { exact (EvR_ap s1 _ Hs1 (EvR_ap sp _ Hsp (EvR_ap s0 R1' Hs0 EvR1'))). }
  assert (EvR2c : EvR (apR s1 (apR sp R2'))).
  { exact (EvR_ap s1 _ Hs1 (EvR_ap sp _ Hsp ER2')). }
  assert (Hf1 : reqD DT (apR Sg R1') (apR S4 (apR s1 (apR sp (apR s0 R1'))))).
  { eapply reqD_trans; [ exact e6 | ]. eapply reqD_trans; [ exact f6 | ]. exact g6. }
  assert (Hf2 : reqD DT (apR Sg R1') (apR S4 (apR s1 (apR sp R2')))).
  { eapply reqD_trans; [ apply reqD_sym; exact HRR | ]. eapply reqD_trans; [ exact f6' | ]. exact g6'. }
  assert (HC : reqD DT (apR S4 (apR s1 (apR sp (apR s0 R1')))) (apR S4 (apR s1 (apR sp R2')))).
  { eapply reqD_trans; [ apply reqD_sym; exact Hf1 | exact Hf2 ]. }
  destruct (nf_pair DT D2 S4 n3 _ _ (proj2 Hk2) g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' EvR1c EvR2c HC)
    as (n1' & n2' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
  assert (HnuC : nuR (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) <= v).
  { destruct (Stable_and _ _ EA EB) as (f0 & EAB). destruct (EAB f0 (le_n _)) as (EA1 & EB1).
    eapply Nat.le_trans; [ | exact Hv ].
    destruct Cs as [(Es0 & ED0 & En1 & H1 & H2 & H3 & H4)|[(_ & _ & _ & EQ' & _)|[(r & _ & _ & _ & EQ' & _)|(r & Et & _ & Es0 & EQ' & EU' & _ & En1)]]].
    - subst s0 D0 n1. rewrite apT_id in EA1, EB1. rewrite !apR_id in W1, W2 |- *.
      exact (proj2 (atoms_F f0 D R1 R2 n l P T R1' P' T' R2' sp D1 n2 Hh Hd ER1 ER2 AR1 AR2 H1 H2 H3 H4 W1 W2 EA1) s1 D2 n3 EB1 D2).
    - rewrite EQ' in HPU. discriminate HPU.
    - rewrite EQ' in HPU. discriminate HPU.
    - exact (atoms_N f0 D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 r Hh Hd ER1 ER2 AR1 AR2 E0 EA1 Et Es0 EQ' EU' En1 W1 W2 EB1 D2). }
  assert (mC : rsz (apR S4 (nfR D2 (apR s1 (apR sp (apR s0 R1'))))) < m).
  { rewrite Hszn. rewrite <- (reqD_rsz _ _ _ Hf1). lia. }
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2 KBF) as [_ A2R].
  destruct (A1R R1' _ HR1' OR1' Ar1') as [HRa ORa]. rewrite <- apR_comp in HRa, ORa.
  destruct (A2R _ _ HRa ORa f2) as [HRb ORb].
  destruct (A2R _ _ HR2' OR2' f2') as [HRb' ORb'].
  pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb) as HRc.
  pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb') as HRc'.
  destruct (TRIS_URFLS v m k IH D2 S4 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3
              ht2 hr2 PA2 (grest GR l) HnuC (or_introl mC)
              Hd2 Hss2 Hk2 (snb_nf D2 S4 _ g5') n1' n2' n3' n4' n5' n6' n7' n8' n9' n10' n11' n12' hC
              (conj HRc (conj HRc' (conj (Pos_nf _ _ _ ORb) (Pos_nf _ _ _ ORb')))))
    as (s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & EC & KCF & Pt3).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K01 KBF) as K012.
  exists (scomp s2 (scomp s1 (scomp sp s0))), D3, n4, S5, ht3, hr3, PA3. refine (conj _ (conj _ _)).
  - eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ EA (Stable_and _ _ EB EC))) ].
    intros [|f] Hf; [ contradiction | ].
    destruct Hf as (Ha & Hb & Hcc).
    exact (unify_rD_rw f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4
             Hh (unit_not_abs Sg P HP) Hn1 Hn2 E0 Ha Hb Hcc).
  - exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K012 KCF).
  - exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01 Pt2 KBF) K012 Pt3 KCF).
Qed.


End Measure.
