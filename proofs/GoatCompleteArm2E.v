(* Completeness of algorithm W, stage 7.8at (thirteenth slice of the induction): the arm of
   [unify_rD] for a present front (docs/design/phase7-proof-plan.md).

   [pkg_next_R] carries a package's invariants to a row; [PkgF_basic] reads off its
   environment facts.  The present arm itself, [rw_armF], is in GoatCompleteMeasure.v.

   [rewrite_ucF] is the rewrite and the presence call as one step (plan 7.8bl, 7.8bo).
   They are one step for the simulation: when the front of the first row is a plain
   field, the rewrite's fresh presence has no held triple of its own until the presence
   call binds it to [Unit].

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteOcc.
Require Import Goat.GoatCompleteSide.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteUnifyE.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompleteRwE.
Require Import Goat.GoatRowNf.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteArmAD.
Require Import Goat.GoatCompleteRwF.
Require Import Goat.GoatCompleteTransE.
Require Import Goat.GoatCompleteArmE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsRw.
Require Import Goat.GoatLoopsLeaf.
Require Import Goat.GoatCompleteProgress.
Require Import Goat.GoatCompletePeel.
Require Import Stdlib.micromega.Lia.

Lemma teqD_tsz : forall D X Y, teqD D X Y -> tsz X = tsz Y.
Proof.
  intros D X Y H. rewrite <- (proj1 (nf_sz D) X), <- (proj1 (nf_sz D) Y). exact (teq_tsz _ _ H).
Qed.

Lemma reqD_rsz : forall D R R', reqD D R R' -> rsz R = rsz R'.
Proof.
  intros D R R' H. rewrite <- (proj2 (nf_sz D) R), <- (proj2 (nf_sz D) R'). exact (req_rsz _ _ H).
Qed.

Lemma lack_tail_dsort : forall D n l R a, dsort (lack_tail D n l R) a = dsort D a.
Proof.
  intros D n l R a. unfold lack_tail. destruct (row_tail R); [ | reflexivity ].
  destruct (inb _ n); reflexivity.
Qed.

(* A rewrite that finds the label draws no fresh atom. *)
Lemma rewrite_row_raw_found : forall l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> raw l R <> nil -> n1 = n.
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' s0 D0 n1 Er Hr; cbn [rewrite_row] in Er.
  - exfalso. exact (Hr eq_refl).
  - exfalso. exact (Hr eq_refl).
  - cbn [raw] in Hr. destruct (Nat.eqb l l') eqn:El.
    + injection Er as _ _ _ _ _ <-. reflexivity.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as _ _ _ _ _ <-. exact (IH n P0 T0 R3 s1 D1 n2 E1 Hr).
  - cbn [raw] in Hr. destruct (Nat.eqb l l') eqn:El.
    + injection Er as _ _ _ _ _ <-. reflexivity.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
      injection Er as _ _ _ _ _ <-. exact (IH n P0 T0 R3 s1 D1 n2 E1 Hr).
Qed.

Section Arm.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Lemma PkgF_basic : forall D Sg n s D' n' S2, PkgF DT D Sg n s D' n' S2 ->
  DOk D' n' /\ DsrtA D' S2 /\ KR D' DT S2.
Proof.
  intros D Sg n s D' n' S2 [((_ & Hd & _ & Hk & _) & _) [_ [_ Hs]]]. exact (conj Hd (conj Hs Hk)).
Qed.

Lemma pkg_next_R : forall D Sg n s D' n' S2 R,
  PkgF DT D Sg n s D' n' S2 -> prf R -> atR n R -> psAr Sg R -> afr DT Sg R -> ldR D Sg R ->
  prf (apR s R) /\ atR n' (apR s R) /\ psAr S2 (apR s R) /\ afr DT S2 (apR s R) /\
  ldR D' S2 (apR s R) /\ reqD DT (apR Sg R) (apR S2 (apR s R)).
Proof.
  intros D Sg n s D' n' S2 R Pk HR AR PR FR LR.
  destruct (pkg_apD_R DT Sg n s D' n' S2 R (PkgF_PkgD DT _ _ _ _ _ _ _ Pk) HR AR PR) as (A & B & C).
  exact (conj A (conj B (conj C (conj (pkg_afF_R DT D Sg n s D' n' S2 R Pk HR AR FR)
    (conj (pkg_ldE_R DT D Sg n s D' n' S2 R (proj1 Pk) HR AR LR)
          (pkg_facD_R DT Sg n s D' n' S2 R (PkgF_PkgD DT _ _ _ _ _ _ _ Pk) HR AR)))))).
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

Lemma ldR_lack_mono : forall (D : denv) n l' R' Sg R, ldR D Sg R -> ldR (lack_tail D n l' R') Sg R.
Proof. intros D n l' R' Sg R H. exact (proj2 (ld_lack_mono D n l' R' Sg) R H). Qed.

(* The step that records a lack on a tail variable, as a package: the substitution is the
   identity and the extension is the old substitution. *)
Lemma lack_pkg : forall (D : denv) Sg n l R',
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> rlacksD DT l (apR Sg R') = true ->
  PkgF DT D Sg n sid (lack_tail D n l R') n Sg.
Proof.
  intros D Sg n l R' Hd Hs Hk Hl.
  pose proof (lack_tail_good D n l R' Hd) as G.
  pose proof (KR_lack_tail DT D n l R' Sg Hk Hl) as Hk1.
  pose proof (DsrtA_lack_tail D n l R' Sg Hs) as Hs1.
  refine (conj (conj (PkgD_id DT Sg _ n (Good_DOk _ _ _ _ _ G) (DsrtA_DrowW _ _ Hs1) Hk1)
            (conj (Good_kres _ _ _ _ _ G) (conj (Good_rkres _ _ _ _ _ G) (conj _ _)))) (conj _ (conj _ Hs1))).
  - intros x _. exact I.
  - intros q _. exact I.
  - intros x _. exact I.
  - intros q _. exact I.
Qed.

Lemma PkgF_ext : forall D Sg n s s' D' n' S2,
  (forall x, sT s' x = sT s x) -> (forall q, sR s' q = sR s q) ->
  PkgF DT D Sg n s D' n' S2 -> PkgF DT D Sg n s' D' n' S2.
Proof.
  intros D Sg n s s' D' n' S2 Et Er
    [[(Hl & Hd & Hw & Hk & Hx & Hq & Cv) (Kt & Kr & Lt & Lr)] (Ax & Aq & Ds)].
  refine (conj (conj (conj Hl (conj Hd (conj Hw (conj Hk (conj _ (conj _ Cv))))))
                     (conj _ (conj _ (conj _ _)))) (conj _ (conj _ Ds))).
  - intros x Hx'. rewrite Et. exact (Hx x Hx').
  - intros q Hq'. rewrite Er. exact (Hq q Hq').
  - intros a. rewrite Et. exact (Kt a).
  - intros r. rewrite Er. exact (Kr r).
  - intros x Hx'. rewrite Et. exact (Lt x Hx').
  - intros q Hq'. rewrite Er. exact (Lr q Hq').
  - intros x Hx'. rewrite Et. exact (Ax x Hx').
  - intros q Hq'. rewrite Er. exact (Aq q Hq').
Qed.

(* The lack [rewrite_rowD] records after the rewrite, appended to the rewrite's package. *)
Lemma PkgF_lack_rest : forall (D : denv) Sg n s D0 n1 S2 l X R',
  PkgF DT D Sg n s D0 n1 S2 -> (rlacksD D0 l X = true -> rlacksD DT l (apR S2 R') = true) ->
  PkgF DT D Sg n s (lack_rest D0 n1 l X R') n1 S2.
Proof.
  intros D Sg n s D0 n1 S2 l X R' Pk H. unfold lack_rest. destruct (rlacksD D0 l X) eqn:Ec; [ | exact Pk ].
  destruct (PkgF_basic _ _ _ _ _ _ _ Pk) as (Hd0 & Hs0 & Hk0).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk (lack_pkg D0 S2 n1 l R' Hd0 Hs0 Hk0 (H eq_refl))) as Pc.
  refine (PkgF_ext _ _ _ _ _ _ _ _ _ _ Pc).
  - intros x. change (sT (scomp sid s) x) with (apT sid (sT s x)). symmetry. apply apT_id.
  - intros q. change (sR (scomp sid s) q) with (apR sid (sR s q)). symmetry. apply apR_id.
Qed.

(* The lack test of [rewrite_rowD] passes on to the derivation: [R2'] is unified with
   [R1'] under the extension, so it lacks [l] there when [R1'] lacks it at [D0]. *)
Lemma rw_lack_ok : forall (D0 : denv) Sg n s0 n1 S2 l R1' R2',
  PkgD DT Sg n s0 D0 n1 S2 -> prf R1' -> atR n R1' -> reqD DT (apR S2 R2') (apR Sg R1') ->
  rlacksD D0 l (apR s0 R1') = true -> rlacksD DT l (apR S2 R2') = true.
Proof.
  intros D0 Sg n s0 n1 S2 l R1' R2' Pk HR AR Heq Hl.
  pose proof (pkg_facD_R DT Sg n s0 D0 n1 S2 R1' Pk HR AR) as Hf.
  destruct Pk as (_ & _ & _ & Hk0 & _).
  pose proof (rlacksD_ap D0 DT (sT S2) (sR S2) l _ (proj2 Hk0) Hl) as H1.
  change (ap_row (sT S2) (sR S2) (apR s0 R1')) with (apR S2 (apR s0 R1')) in H1.
  rewrite <- nf_rlacksD, (req_rlacksD _ _ Heq DT l), (req_rlacksD _ _ Hf DT l), nf_rlacksD. exact H1.
Qed.

(* [pkg_rewriteAD] for the rewrite the unifiers run, at [PkgF].  The front's rest lacks
   [l] ([ldR] of an absent front), so [rewrite_rowD] records that [R2'] lacks it too; on
   a fresh tail that recorded lack is what makes the bound tail's entry meet [ldR]. *)
Lemma pkg_rewriteAF_of : forall (D : denv) Sg R1 R2 l P T R1' n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Bool ->
  reqD DT (apR Sg R1) (apR Sg R2) -> prf R1 -> atR n R1 -> prf R2 -> atR n R2 -> psAr Sg R2 ->
  rewrite_row l (side_av R1) D R2 n <> None -> sat DT k_Eq (apT Sg T) -> ldR D Sg R1 -> EvR R2 ->
  exists P' T' R2' s0 D0 n1 S2,
    rewrite_rowD l (side_av R1) D R1' R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgF DT D Sg n s0 D0 n1 S2 /\
    ((teq (apT S2 P') typ_Bool /\ teqD DT (apT S2 T') (apT Sg T)) \/ is_abs (apT S2 P') = true) /\
    pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\ reqD DT (apR S2 R2') (apR Sg R1') /\
    (raw l R2 = nil -> apT S2 T' = apT Sg T).
Proof.
  intros D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR1 AR1 HR2 AR2 PR2 Hnn HsatT LR1 ER2.
  destruct (pkg_rewriteAD_of DT D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR2 AR2 PR2 Hnn HsatT)
    as (P' & T' & R2' & s0 & D0r & n1 & S2 & Er & Pk & Hc & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & HRR & Hs2 & HTr).
  assert (Fr : prf R1' /\ atR n R1' /\ rlacksD D l R1' = true).
  { destruct R1 as [ | | l0 T0 R0 | l0 P0 T0 R0 ]; cbn [row_head] in Hh; try discriminate Hh;
      inversion Hh; subst.
    - unfold apT in HP. cbn [ap_typ] in HP. discriminate HP.
    - destruct HR1 as (_ & _ & HR1'). destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as (_ & _ & AR1').
      destruct LR1 as (Lab & _ & _). refine (conj HR1' (conj AR1' (Lab _))). rewrite HP. reflexivity. }
  destruct Fr as (HR1' & AR1' & Lk1).
  destruct (rewrite_row_sound l (side_av R1) D R2 n P' T' R2' s0 D0r n1 Er ER2) as (_ & _ & _ & _ & _ & Gu).
  pose proof (GoodU_Good _ _ _ _ _ Hd Gu) as G0.
  assert (Lk0 : rlacksD D0r l (apR s0 R1') = true)
    by exact (rlacksD_ap D D0r (sT s0) (sR s0) l R1' (Good_rkres _ _ _ _ _ G0) Lk1).
  set (D0 := lack_tail D0r n1 l R2').
  assert (ED : rewrite_rowD l (side_av R1) D R1' R2 n = Some (P', T', R2', s0, D0, n1)).
  { unfold rewrite_rowD. rewrite Er. unfold lack_rest. rewrite Lk0. reflexivity. }
  assert (LkT : rlacksD DT l (apR S2 R2') = true)
    by exact (rw_lack_ok D0r Sg n s0 n1 S2 l R1' R2' Pk HR1' AR1' HRR Lk0).
  destruct (rewrite_rowD_sound _ _ _ _ _ _ _ _ _ _ _ _ ED ER2) as (_ & _ & _ & _ & _ & GuD).
  pose proof (GoodU_Good _ _ _ _ _ Hd GuD) as G.
  pose proof (DsrtA_lack_tail D0r n1 l R2' S2 Hs2) as Hs0.
  assert (Pk0 : PkgD DT Sg n s0 D0 n1 S2).
  { destruct Pk as (Hl & _ & _ & Hk0 & Hx & Hq & Cv).
    exact (conj Hl (conj (Good_dok _ _ _ _ _ G) (conj (DsrtA_DrowW _ _ Hs0)
             (conj (KR_lack_tail DT D0r n1 l R2' S2 Hk0 LkT) (conj Hx (conj Hq Cv)))))). }
  assert (Hraw : n1 <> n -> raw l R2 = nil).
  { intros Hne. destruct (raw l R2) as [|e es] eqn:Ew; [ reflexivity | ].
    exfalso. apply Hne. refine (rewrite_row_raw_found _ _ _ _ _ _ _ _ _ _ _ Er _). rewrite Ew. discriminate. }
  assert (Hsx : forall x, sT s0 x = typ_Var x).
  { intros x. destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ Er) as (_ & _ & Cs).
    destruct Cs as [(-> & _)|[(-> & _)|[(r & _ & _ & -> & _)|(r & _ & _ & -> & _)]]]; reflexivity. }
  assert (Img : forall q, ldR D0 S2 (sR s0 q) /\ afr DT S2 (sR s0 q)).
  { intros q. destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ Er) as (_ & _ & Cs).
    destruct Cs as [(-> & _)|[(-> & _)|[(r & _ & _ & -> & -> & -> & Ht' & Hl & En)|(r & _ & _ & -> & -> & -> & Ht' & En)]]];
      [ exact (conj I I) | exact (conj I I) | | ].
    - cbn [sR sbR]. destruct (Atom.eq_dec q r) as [_|_]; [ | exact (conj I I) ].
      cbn [ldR ldT afr af]. refine (conj (conj (fun _ => _) (conj I I)) (conj (fun _ => _) (conj I I))).
      + change (row_Var (ea (S n))) with (sR sid (ea (S n))).
        refine (rlacksD_tail_var D0 sid l R2' _ _ Ht'). rewrite apR_id.
        exact (lack_tail_mono D0r n1 l R2' l R2' Hl).
      + rewrite (HTr (Hraw ltac:(clear -En; lia))). exact HsatT.
    - cbn [sR sbR]. destruct (Atom.eq_dec q r) as [_|_]; [ | exact (conj I I) ].
      cbn [ldR ldT afr af]. refine (conj (conj (fun _ => _) (conj I I)) (conj (fun _ => _) (conj I I))).
      + unfold D0, lack_tail. rewrite Ht', En, (inb_ea (n + 2) (n + 3) ltac:(lia)).
        cbn [rlacksD drk rupd]. rewrite dec_same. cbn [rk_lacks rk_lack]. rewrite Nat.eqb_refl. reflexivity.
      + rewrite (HTr (Hraw ltac:(clear -En; lia))). exact HsatT. }
  assert (Pk1 : PkgF DT D Sg n s0 D0 n1 S2).
  { refine (conj (conj Pk0 (conj (Good_kres _ _ _ _ _ G) (conj (Good_rkres _ _ _ _ _ G) (conj _ _))))
              (conj _ (conj _ Hs0))).
    - intros x _. rewrite (Hsx x). exact I.
    - intros q _. exact (proj1 (Img q)).
    - intros x _. rewrite (Hsx x). exact I.
    - intros q _. exact (proj2 (Img q)). }
  exists P', T', R2', s0, D0, n1, S2.
  exact (conj ED (conj Pk1 (conj Hc (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7
    (conj F8 (conj HRR HTr)))))))))))).
Qed.

Lemma pkg_rewriteAF : forall (D : denv) Sg R1 R2 l P T R1' n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Bool ->
  reqD DT (apR Sg R1) (apR Sg R2) -> prf R1 -> atR n R1 -> prf R2 -> atR n R2 -> psAr Sg R2 ->
  SideOk Sg R1 R2 -> sat DT k_Eq (apT Sg T) -> ldR D Sg R1 -> EvR R2 ->
  exists P' T' R2' s0 D0 n1 S2,
    rewrite_rowD l (side_av R1) D R1' R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgF DT D Sg n s0 D0 n1 S2 /\
    ((teq (apT S2 P') typ_Bool /\ teqD DT (apT S2 T') (apT Sg T)) \/ is_abs (apT S2 P') = true) /\
    pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\ reqD DT (apR S2 R2') (apR Sg R1') /\
    (raw l R2 = nil -> apT S2 T' = apT Sg T).
Proof.
  intros D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR1 AR1 HR2 AR2 PR2 HS HsatT LR1 ER2.
  refine (pkg_rewriteAF_of D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR1 AR1 HR2 AR2 PR2 _ HsatT LR1 ER2).
  destruct (pkg_rewriteAD DT D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR2 AR2 PR2 HS HsatT) as (P' & T' & R2' & s0 & D0 & n1 & S2 & Er & _).
  rewrite Er. discriminate.
Qed.

(* The rewrite and the presence call as one step.  The presence call is a leaf
   ([pres_callF]); its step binds presence variables only ([pres_call_shape]),
   so the composite keeps the simulation at a map that reads the rewrite's fresh
   presence and field through the generator row at the label ([Ptw_pres]). *)
Lemma rewrite_ucF : forall (D : denv) Sg R1 R2 l P T R1' n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Unit ->
  reqD DT (apR Sg R1) (apR Sg R2) ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  exists P' T' R2' s0 D0 n1 S2 sp D1 n2 S3,
    rewrite_rowD l (side_av R1) D R1' R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgF DT D Sg n s0 D0 n1 S2 /\
    apT S2 P' = typ_Unit /\ pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\
    teqD DT (apT S2 T') (apT Sg T) /\ reqD DT (apR S2 R2') (apR Sg R1') /\
    Stable (fun f => unify_tD f D0 (apT s0 P) P' n1 = Some (sp, D1, n2)) /\ PkgF DT D0 S2 n1 sp D1 n2 S3 /\
    PShape (apT s0 P) P' sp /\
    (forall ht hr PA GR, hsimR E ht hr D DT Sd Sr Sg GR R1 -> hsimR E ht hr D DT Sd Sr Sg GR R2 ->
       PosR PA R1 -> PosR PA R2 ->
       exists ht' hr' PA', Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg (scomp sp s0) D1 S3 /\
         hsim E ht' hr' D1 DT Sd Sr S3 (gfld GR l) (apT sp T') /\ Pos PA' (apT sp T') /\
         hsimR E ht' hr' D1 DT Sd Sr S3 (grest GR l) (apR sp R2') /\ PosR PA' (apR sp R2')) /\
    (exists D0r, rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0r, n1) /\
       PkgF DT D Sg n s0 D0r n1 S2 /\ D0 = lack_rest D0r n1 l (apR s0 R1') R2').
Proof.
  intros D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2.
  destruct (row_frontF DT D Sg n R1 l P T R1' Hh HR1 AR1 PR1 FR1 LR1 ER1 HP)
    as (HPf & _ & Hr1' & Ap & _ & Ar1' & _ & _ & _ & _ & _ & _ & _ & _ & EvPP & _).
  destruct (pres_triv DT D Sg P HPf (or_introl HP)) as (PsP & AfP & LdP).
  destruct (pkg_rewriteUF DT D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR2 AR2 PR2 ER2)
    as (P' & T' & R2' & s0 & D0r & n1 & S2 & E0 & Pk0r & HPU & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & HTT & HRR).
  destruct (rewrite_row_sound l (side_av R1) D R2 n P' T' R2' s0 D0r n1 E0 ER2) as (Hs0 & EP' & _).
  remember (lack_rest D0r n1 l (apR s0 R1') R2') as D0 eqn:ED0.
  assert (E0D : rewrite_rowD l (side_av R1) D R1' R2 n = Some (P', T', R2', s0, D0, n1))
    by (unfold rewrite_rowD; rewrite E0, ED0; reflexivity).
  assert (Pk0 : PkgF DT D Sg n s0 D0 n1 S2).
  { rewrite ED0. exact (PkgF_lack_rest _ _ _ _ _ _ _ _ _ _ Pk0r
      (rw_lack_ok _ _ _ _ _ _ _ _ _ (PkgF_PkgD DT _ _ _ _ _ _ _ Pk0r) Hr1' Ar1' HRR)). }
  destruct (PkgF_basic _ _ _ _ _ _ _ Pk0) as (Hd0 & Hss0 & Hk0).
  destruct (pkg_next_T DT D Sg n s0 D0 n1 S2 P Pk0 HPf Ap PsP AfP LdP) as (a1 & a2 & a3 & a4 & a5 & a6).
  destruct (pres_triv DT D0 S2 P' F1 (or_introl HPU)) as (PsP' & AfP' & LdP').
  assert (hA : teqD DT (apT S2 (apT s0 P)) (apT S2 P')).
  { rewrite HPU. eapply teqD_trans; [ apply teqD_sym; exact a6 | ]. rewrite HP. apply teqD_refl. }
  assert (ShP : P = typ_Unit \/ exists p, P = typ_Var p).
  { destruct P; try discriminate HP; [ left; reflexivity | right; eexists; reflexivity ]. }
  assert (ShP' : P' = typ_Unit \/ exists q, P' = typ_Var q).
  { destruct P'; try discriminate HPU; [ left; reflexivity | right; eexists; reflexivity ]. }
  assert (HsP0 : apT s0 P = P).
  { destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ E0) as (_ & _ & Cs).
    destruct Cs as [(-> & _)|[(-> & _)|[(r & _ & _ & -> & _)|(r & _ & _ & -> & _)]]];
      try apply apT_id; destruct ShP as [-> | (p & ->)]; reflexivity. }
  assert (SP : PresSh (apT s0 P)).
  { rewrite HsP0. destruct ShP as [-> | (p & ->)]; [ left; reflexivity | right; right; exists p; reflexivity ]. }
  assert (SP' : PresSh P').
  { destruct ShP' as [-> | (q & ->)]; [ left; reflexivity | right; right; exists q; reflexivity ]. }
  destruct (pres_callF DT E Sd Sr Hub D0 S2 (apT s0 P) P' n1 SP SP' Hd0 Hss0 Hk0 a2 F2 (EvT_ap s0 P Hs0 EvPP) EP' hA)
    as (sp & D1 & n2 & S3 & EA & KA & _).
  assert (Sh0 : PShape (apT s0 P) P' sp).
  { destruct (pkg_next_T DT D0 S2 n1 sp D1 n2 S3 P' KA F1 F2 PsP' AfP' LdP') as (_ & _ & _ & _ & _ & c6').
    rewrite HPU in c6'. pose proof (teqD_Unit_inv _ _ c6') as HU3'.
    destruct EA as (f1 & EA1). apply (pres_call_shape _ _ _ _ _ _ _ _ (EA1 f1 (le_n _))).
    - rewrite HsP0. exact ShP.
    - exact ShP'.
    - intros q -> Hf. change (apT S3 (sT sp q) = typ_Unit) in HU3'. rewrite Hf in HU3'. discriminate HU3'. }
  exists P', T', R2', s0, D0, n1, S2, sp, D1, n2, S3.
  refine (conj E0D (conj Pk0 (conj HPU (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7
    (conj F8 (conj HTT (conj HRR (conj EA (conj KA (conj Sh0 (conj _ (ex_intro _ D0r (conj E0 (conj Pk0r ED0)))))))))))))))))))).
  intros ht hr PA GR H1 H2 O1 O2.
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk0 KA) as K01.
  destruct (pkg_next_T DT D0 S2 n1 sp D1 n2 S3 P' KA F1 F2 PsP' AfP' LdP') as (_ & _ & _ & _ & _ & c6).
  rewrite HPU in c6. pose proof (teqD_Unit_inv _ _ c6) as HU3.
  pose proof (unit_not_abs S3 _ HU3) as Ha3.
  pose proof (unit_not_abs S2 P' HPU) as Ha2.
  assert (Close : forall ht' hr' PA', Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg (scomp sp s0) D1 S3 ->
    exists ht' hr' PA', Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg (scomp sp s0) D1 S3 /\
      hsim E ht' hr' D1 DT Sd Sr S3 (gfld GR l) (apT sp T') /\ Pos PA' (apT sp T') /\
      hsimR E ht' hr' D1 DT Sd Sr S3 (grest GR l) (apR sp R2') /\ PosR PA' (apR sp R2')).
  { intros ht' hr' PA' Pt. exists ht', hr', PA'. refine (conj Pt _).
    destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt K01) as [_ AR].
    destruct (AR R2 GR H2 O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
    destruct (hsim_rm E DT Sd Sr ht' hr' D1 S3 Hub _ _ _ _ _ _ _ _ _ _ _ _ _ E0 Ha3 HB) as (_ & _ & HT' & HR').
    destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E0 Ha2 OB) as (_ & OT' & OR').
    exact (conj HT' (conj OT' (conj HR' OR'))). }
  assert (Hnf : forall q, P' = typ_Var q -> sT sp q <> typ_Float).
  { intros q -> Hf. change (apT S3 (sT sp q) = typ_Unit) in HU3. rewrite Hf in HU3. discriminate HU3. }
  destruct (front_pres E DT Sd Sr ht hr D Sg Hub R1 l P T R1' GR Hh (unit_not_abs Sg P HP) H1) as (Gnb & Ghp).
  pose proof (front_pos _ _ _ R1 l P T R1' Hh O1) as GPos.
  set (G := gpres GR l) in *.
  destruct EA as (f0 & EA). specialize (EA f0 (le_n _)).
  assert (Hold : forall y, old n y -> forall k, n <= k -> y <> ea k) by (intros y Hy; exact Hy).
  destruct (rw_pre E DT Sd Sr ht hr D Sg _ _ _ _ _ _ _ _ _ _ _ E0 Ha2 H2) as [-> | (r & -> & -> & -> & Hag)].
  - (* the label is found in the second row *)
    rewrite apT_id in EA.
    pose proof (pres_call_shape _ _ _ _ _ _ _ _ EA ShP ShP' Hnf) as Sh.
    assert (H2' : hsimR E ht hr D DT Sd Sr Sg GR (apR sid (apR sid R2))) by (rewrite !apR_id; exact H2).
    assert (O2' : PosR PA (apR sid (apR sid R2))) by (rewrite !apR_id; exact O2).
    assert (Ha2s : is_abs (apT sid P') = false) by (rewrite apT_id; exact Ha2).
    destruct (hsim_rm E DT Sd Sr ht hr D Sg Hub _ _ _ _ _ _ _ _ _ _ _ _ _ E0 Ha2s H2') as (_ & Fhp & _ & _).
    destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sid E0 Ha2 O2') as (FPos & _ & _).
    rewrite apT_id in Fhp, FPos.
    apply (Close ht hr PA).
    refine (Ptw_pres E DT Sd Sr D PA PA ht ht hr hr n Sg _ D1 n2 S3 sp P P' G K01 _ Sh
              (fun _ _ => eq_refl) (fun _ _ => iff_refl _) _ _ _ _).
    + intros y _. reflexivity.
    + intros x _ Hn [Hx|Hx]; subst; [ exact (Hn GPos) | exact (Hn FPos) ].
    + intros y [Hy|Hy]; subst; cbn [hpres presok] in *.
      * exact (conj (proj1 Ghp) GPos).
      * exact (conj (proj1 Fhp) FPos).
    + intros [Hu|Hu]; subst; cbn [hpres] in *; assumption.
    + intros q _. change (sR (scomp sp sid) q) with (apR sp (row_Var q)).
      change (apR sp (row_Var q)) with (sR sp q). rewrite (proj1 Sh q). split; [ | exact I ].
      cbn [hsimR]. intros k _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
  - (* the second row's tail is bound to a fresh entry *)
    set (s0 := sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2))))) in *.
    assert (Hs0P : apT s0 P = P) by (destruct ShP as [-> | (p & ->)]; reflexivity).
    rewrite Hs0P in EA.
    pose proof (pres_call_shape _ _ _ _ _ _ _ _ EA ShP ShP' Hnf) as Sh.
    assert (N0 : ~ old n (ea n)) by (intros H; exact (H n (le_n _) eq_refl)).
    assert (N1 : ~ old n (ea (S n))) by (intros H; exact (H (S n) (le_S _ _ (le_n _)) eq_refl)).
    assert (N2 : ~ old n (ea (n + 2))) by (intros H; apply (H (n + 2)); [ lia | reflexivity ]).
    assert (N01 : ea (S n) <> ea n) by (intros C; apply ea_inj in C; lia).
    set (ht' := fun y => if Atom.eq_dec y (ea n) then G
                         else if Atom.eq_dec y (ea (S n)) then gfld GR l else ht y).
    set (hr' := fun q => if Atom.eq_dec q (ea (n + 2)) then grest (hr r) l else hr q).
    set (PA' := fun y => (PA y /\ old n y) \/ y = ea n).
    assert (Hht : forall y, old n y -> ht' y = ht y).
    { intros y Hy. unfold ht'. destruct (Atom.eq_dec y (ea n)) as [->|_]; [ contradiction | ].
      destruct (Atom.eq_dec y (ea (S n))) as [->|_]; [ contradiction | reflexivity ]. }
    assert (Hp0 : ht' (ea n) = G) by (unfold ht'; destruct (Atom.eq_dec (ea n) (ea n)); [ reflexivity | contradiction ]).
    assert (Ha0 : ht' (ea (S n)) = gfld GR l).
    { unfold ht'. destruct (Atom.eq_dec (ea (S n)) (ea n)) as [C|_]; [ contradiction | ].
      destruct (Atom.eq_dec (ea (S n)) (ea (S n))); [ reflexivity | contradiction ]. }
    assert (Pold : forall p, P = typ_Var p -> old n p).
    { intros p ->. apply (proj1 Ap). cbn [ftv_typ]. fsetdec. }
    assert (IG : forall y, InP P (typ_Var (ea n)) y -> gsimT (ax_live E) G (ht' y) /\ PA' y).
    { intros y [Hy|Hy].
      - subst P. cbn [hpres presok] in Ghp, GPos. pose proof (Pold y eq_refl) as Oy.
        rewrite (Hht y Oy). exact (conj (proj1 Ghp) (or_introl (conj GPos Oy))).
      - injection Hy as <-. rewrite Hp0. exact (conj (sT_refl _ _) (or_intror eq_refl)). }
    destruct Hag as [Agp Agf].
    apply (Close ht' hr' PA').
    refine (Ptw_pres E DT Sd Sr D PA PA' ht ht' hr hr' n Sg _ D1 n2 S3 sp P (typ_Var (ea n)) G K01 _ Sh
              Hht _ _ IG _ _).
    + intros y _. reflexivity.
    + intros y Hy. unfold PA'. split; [ intros [[A _]|C]; [ exact A | subst; contradiction ] | ].
      intros A. left. exact (conj A Hy).
    + intros x Hx Hn [Hi|Hi]; [ subst P; cbn [presok] in GPos; exact (Hn GPos) | ].
      injection Hi as <-. contradiction.
    + intros [Hu|Hu]; [ subst P; exact Ghp | discriminate Hu ].
    + intros q Hq. change (sR (scomp sp s0) q) with (apR sp (sR s0 q)). unfold s0. cbn [sR sbR].
      destruct (Atom.eq_dec q r) as [->|Hne].
      * rewrite apR_Maybe. change (apR sp (row_Var (ea (n + 2)))) with (sR sp (ea (n + 2))).
        rewrite (proj1 Sh (ea (n + 2))).
        assert (Ea0 : apT sp (typ_Var (ea (S n))) = typ_Var (ea (S n))).
        { change (apT sp (typ_Var (ea (S n)))) with (sT sp (ea (S n))).
          destruct (proj1 (proj2 Sh) (ea (S n))) as [Ev | [[Hi|Hi] _]]; [ exact Ev | | ].
          - exfalso. exact (N1 (Pold _ Hi)).
          - injection Hi as C. exact (False_ind _ (N01 (eq_sym C))). }
        rewrite Ea0. split; [ cbn [hsimR]; split | ].
        -- intros Hab. refine (conj _ (conj _ _)).
           ++ intros Hb. exact (Gnb (sT_trans _ _ _ _ Agp Hb)).
           ++ change (apT sp (typ_Var (ea n))) with (sT sp (ea n)) in Hab |- *.
              pose proof (Agf Gnb) as Fg.
              destruct ShP as [EP | (p & EP)].
              ** rewrite (proj2 (proj2 Sh) (ea n) (or_intror eq_refl) (or_introl EP)). cbn [hpres].
                 subst P. exact (sT_trans _ _ _ _ (sT_sym _ _ _ Agp) Ghp).
              ** subst P. cbn [hpres] in Ghp. destruct Ghp as [Gp (pi & phi & nu & Hin & Hl & Hphi & Hdv)].
                 assert (Ez : exists z, sT sp (ea n) = typ_Var z /\ gsimT (ax_live E) G (ht' z)).
                 { destruct (proj1 (proj2 Sh) (ea n)) as [Ev | [_ [(z & Hz & Ev) | (Eu & Hu)]]].
                   - exists (ea n). rewrite Hp0. exact (conj Ev (sT_refl _ _)).
                   - exists z. exact (conj Ev (proj1 (IG z Hz))).
                   - destruct Hu as [Hu|Hu]; discriminate Hu. }
                 destruct Ez as (z & Ev & Gz). rewrite Ev. cbn [hpres].
                 refine (conj (sT_trans _ _ _ _ (sT_sym _ _ _ Agp) Gz) _).
                 exists pi, phi, nu. refine (conj Hin (conj Hl (conj _ _))).
                 { exact (sT_trans _ _ _ _ (sT_sym _ _ _ Fg) Hphi). }
                 change (apT S3 (apT sp (typ_Var (ea n))) = typ_Unit) in HU3.
                 change (apT sp (typ_Var (ea n))) with (sT sp (ea n)) in HU3. rewrite Ev in HU3.
                 change (sT S3 z = typ_Unit) in HU3. rewrite HU3.
                 change (apT Sg (typ_Var p) = typ_Unit) in HP. change (sT Sg p = typ_Unit) in HP.
                 rewrite HP in Hdv. exact Hdv.
           ++ cbn [hsim]. rewrite Ha0. exact (sT_sym _ _ _ (Agf Gnb)).
        -- intros k _. unfold hr'. destruct (Atom.eq_dec (ea (n + 2)) (ea (n + 2))) as [_|C]; [ | contradiction ].
           exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
        -- unfold PosR. cbn [rok]. refine (conj _ (conj _ I)).
           ++ change (apT sp (typ_Var (ea n))) with (sT sp (ea n)).
              destruct (proj1 (proj2 Sh) (ea n)) as [Ev | [_ [(z & Hz & Ev) | (Ev & _)]]]; rewrite Ev.
              ** right. reflexivity.
              ** exact (proj2 (IG z Hz)).
              ** exact I.
           ++ intros [[_ C]|C]; [ exact (N1 C) | exact (N01 C) ].
      * change (apR sp (row_Var q)) with (sR sp q). rewrite (proj1 Sh q). split; [ | exact I ].
        cbn [hsimR]. intros k _. unfold hr'.
        destruct (Atom.eq_dec q (ea (n + 2))) as [->|_]; [ contradiction | ].
        exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
Qed.

End Arm.
