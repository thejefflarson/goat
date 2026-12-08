(* Completeness of algorithm W, stage 7.8cp: the row call at one point of the triple order,
   every arm of [unify_rD] at once (docs/design/phase7-proof-plan.md).

   [URFS] takes the induction hypothesis [TRISA v m k] and a re-choice set [AO], and
   concludes for a row call whose pair is at most ([v], [m], [k]) at a re-choice of [Sg]
   on [AO].  It dispatches on W's own case split: the variable leaves ([row_var_bind]),
   [Empty] against [Empty], [Empty] against an optional entry (the call swapped, at the
   same triple), an absent front ([peel_armA]), a present front ([rw_armF]), and a front
   whose presence is a variable the derivation reads [Bool]: no rewrite ([forced_armA]),
   a rewrite that ends without the label ([fs_armB]), onto a fresh tail ([fs_armN]), or
   that finds it.  In the found case [FsWAt] gives the two fields' values: when they
   agree, [fs_agreeF]; when they clash at a scalar head, the field call is a leaf, and
   either it fails, so [absent_clash] decides the presence absent ([ac_dispatch],
   [ac_armA]), or it succeeds, which is [clash_armF], the arm whose leaf re-chooses.
   The [...A] arms and [clash_armF] pass a re-choice set to their rest call
   ([GoatCompleteThread.v]); the others still conclude at [Sg] itself ([RConcl_of0]).

   The premises that are not statement A's are internal, and each is per call:
   - [RowVarAt]: the cut routes' premises of [row_var_bind] ([rgokR], the kind's lacks for
     [rcut_sim], and the spine), at the variable leaves only.
   - [FsWAt]: (H4s) with [HeadClashOnly], at the found rewrite only; in the clash case
     also that the two fields' atoms lie in [AO].
   - FieldClass of both rows ([FcR]), which [fs_agreeF] reads.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Stdlib.micromega.Lia.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatRowNf.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteArmE.
Require Import Goat.GoatCompleteArmAD.
Require Import Goat.GoatCompleteArm2E.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompletePeel.
Require Import Goat.GoatCompleteProgress.
Require Import Goat.GoatCompleteRecE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsCut.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsBind.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatLoopsLeaf.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatCompleteMeasure.
Require Import Goat.GoatCompleteAcE.
Require Import Goat.GoatCompleteFsE.
Require Import Goat.GoatCompleteFsB.
Require Import Goat.GoatCompleteClash.
Require Import Goat.GoatCompleteVarLeaf.
Require Import Goat.GoatCompleteRechoose.
Require Import Goat.GoatCompleteTrisA.
Require Import Goat.GoatCompleteClashArm.
Require Import Goat.GoatCompleteThread.

(* A rewrite that does not find the label draws a fresh atom. *)
Lemma rewrite_row_raw_nil : forall l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> raw l R = nil -> n < n1.
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ];
    intros n P' T' R' s0 D0 n1 Er Hr; cbn [rewrite_row] in Er; cbn [raw] in Hr.
  - injection Er as _ _ _ _ _ <-. lia.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate Er | ].
    destruct (rk_lacks (drk D r) l); injection Er as _ _ _ _ _ <-; lia.
  - destruct (Nat.eqb l l'); [ discriminate Hr | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
    injection Er as _ _ _ _ _ <-. exact (IH n P0 T0 R3 s1 D1 n2 E1 Hr).
  - destruct (Nat.eqb l l'); [ discriminate Hr | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s1] D1] n2]|] eqn:E1; [ | discriminate Er ].
    injection Er as _ _ _ _ _ <-. exact (IH n P0 T0 R3 s1 D1 n2 E1 Hr).
Qed.

(* A call between two scalars or variables is a leaf: its answer does not depend on fuel. *)
Lemma leaf_fuel : forall f D X1 X2 n, ScalSh X1 -> ScalSh X2 ->
  unify_tD (S f) D X1 X2 n = unify_tD 1 D X1 X2 n.
Proof.
  intros f D X1 X2 n [S1|[a ->]] [S2|[b ->]];
    try destruct S1 as [->|[->|[->|[->| ->]]]]; try destruct S2 as [->|[->|[->|[->| ->]]]]; reflexivity.
Qed.

Lemma nuR_comm : forall R1 R2, nuR R1 R2 = nuR R2 R1.
Proof.
  intros R1 R2. apply Nat.le_antisymm; apply nuR_sub; intros y Hy; clear -Hy; fsetdec.
Qed.

Lemma unify_vv_fuel : forall f D p q n,
  unify_tD (S f) D (typ_Var p) (typ_Var q) n = unify_tD 1 D (typ_Var p) (typ_Var q) n.
Proof. reflexivity. Qed.

Section URFS.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hcut : forall P, loop_pres E P -> gevT Sd Sr P = typ_Bool.
Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

Definition RConcl0 (D : denv) (Sg : sub) (R1 R2 : row) (n : nat) ht hr PA : Prop :=
  exists s D' n' S2 ht' hr' PA', Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.

(* The conclusion at a re-choice of [Sg] on [AO]. *)
Definition RConcl (AO : atoms) (D : denv) (Sg : sub) (R1 R2 : row) (n : nat) ht hr PA : Prop :=
  exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2.

Lemma RConcl_of0 : forall AO (D : denv) Sg R1 R2 n ht hr PA, KR D DT Sg ->
  RConcl0 D Sg R1 R2 n ht hr PA -> RConcl AO D Sg R1 R2 n ht hr PA.
Proof.
  intros AO D Sg R1 R2 n ht hr PA Hk (s & D' & n' & S2 & ht' & hr' & PA' & St & Pk & Pt).
  exists Sg, s, D', n', S2, ht', hr', PA'. exact (conj (ReOk_refl DT AO D Sg Hk) (conj St (conj Pk Pt))).
Qed.

(* The cut routes' premises of [row_var_bind]. *)
Definition RvOk (D : denv) (r : atom) (R : row) : Prop :=
  rgokR r R /\ (forall l, rk_lacks (drk D r) l = true -> rlacksD D l R = true) /\
  (rocc_ex_row r R = true -> spine_lacks D r R).

Definition RowVarAt (D : denv) (R1 R2 : row) : Prop :=
  (forall r, R1 = row_Var r -> RvOk D r R2) /\
  (forall s, R2 = row_Var s -> (forall r, R1 <> row_Var r) -> RvOk D s R1).

(* The found rewrite of a front whose presence variable the derivation reads [Bool]. *)
Definition FoundAt (D : denv) (Sg : sub) (R1 R2 : row) (n : nat) l p T R1' q T' R2' : Prop :=
  R1 = row_Maybe l (typ_Var p) T R1' /\ sT Sg p = typ_Bool /\
  rewrite_row l (side_av R1) D R2 n = Some (typ_Var q, T', R2', sid, D, n) /\ raw l R2 <> nil.

Definition FsWAt (AO : atoms) (D : denv) (Sg : sub) (R1 R2 : row) (n : nat) : Prop :=
  forall l p T R1' q T' R2', FoundAt D Sg R1 R2 n l p T R1' q T' R2' ->
  exists V1 V2, teqD DT (apT Sg T) V1 /\ teqD DT (apT Sg T') V2 /\
    (teqD DT V1 V2 \/ (head_clash V1 V2 /\ forall a, a `in` ftv_typ T `union` ftv_typ T' -> a `in` AO)).

(* The found case.  When the values agree, [fs_agreeF]; when they clash, the field call is a
   leaf, so it fails at every fuel or succeeds at every fuel. *)
Lemma found_armF : forall v m k, TRISA DT E Sd Sr v m k ->
  forall AO (D : denv) Sg l p T R1' R2 n q T' R2' ht hr PA GR (De : denv) Cl,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg (row_Maybe l (typ_Var p) T R1') -> AoR DT AO Sg R2 ->
  FsWAt AO D Sg (row_Maybe l (typ_Var p) T R1') R2 n ->
  FcR De Cl (row_Maybe l (typ_Var p) T R1') -> FcR De Cl R2 ->
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_row l (side_av (row_Maybe l (typ_Var p) T R1')) D R2 n = Some (typ_Var q, T', R2', sid, D, n) ->
  raw l R2 <> nil ->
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
  RConcl AO D Sg (row_Maybe l (typ_Var p) T R1') R2 n ht hr PA.
Proof.
  intros v m k IHA AO D Sg l p T R1' R2 n q T' R2' ht hr PA GR De Cl HAo HAp AoR1 AoR2 FW HF1 HF2 Hn2 HPb Er Hraw Hm Hk Hv
    Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS.
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  assert (Fd : FoundAt D Sg R1 R2 n l p T R1' q T' R2') by exact (conj eq_refl (conj HPb (conj Er Hraw))).
  pose proof (TRISA_TRIS DT E Sd Sr v m k IHA) as IH.
  destruct (FW l p T R1' q T' R2' Fd) as (V1 & V2 & HV1 & HV2 & [Hag|(Hcl & Hin)]).
  { apply (RConcl_of0 AO D Sg _ _ n ht hr PA Hkr). exact (fs_agreeF DT E Sd Sr Hub v m k IH D Sg l p T R1' R2 n q T' R2' ht hr PA GR De Cl Hn2 HPb Er Hraw HF1 HF2
             (teqD_trans _ _ _ _ HV1 (teqD_trans _ _ _ _ Hag (teqD_sym _ _ _ HV2))) Hm Hk Hv Hd Hs Hkr Hsn
             HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS). }
  assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
  assert (HPb' : apT Sg (typ_Var p) = typ_Bool) by exact HPb.
  pose proof HR1 as HR1c. destruct HR1c as [_ [HTf _]].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT _]].
  pose proof FR1 as FR1c. destruct FR1c as [FP _].
  pose proof LR1 as LR1c. destruct LR1c as [Lab _].
  assert (HsatT : sat DT k_Eq (apT Sg T)) by (apply FP; rewrite HPb'; reflexivity).
  destruct (found_abs DT D Sg R1 R2 l (typ_Var p) T R1' n (typ_Var q) T' R2' Hd Hs Hkr Hh HPb' Hreq HR2 AR2 PR2
              HsatT Hraw Er) as (HqB & _).
  change (sT Sg q = typ_Bool) in HqB.
  destruct (rw_factsD DT l (side_av R1) Sg Sg sid D n n (PkgD_id DT Sg D n Hd (DsrtA_DrowW _ _ Hs) Hkr)
              R2 D (typ_Var q) T' R2' (proj1 Hs) Er HR2 AR2 PR2)
    as (_ & Fq & HT' & AT' & _).
  assert (Habp : is_abs (apT Sg (typ_Var p)) = true) by (rewrite HPb'; reflexivity).
  assert (Habq : is_abs (apT Sg (typ_Var q)) = true) by (change (is_abs (sT Sg q) = true); rewrite HqB; reflexivity).
  pose proof (rw_found_lacks _ _ _ _ _ _ _ _ _ _ _ Sg Er Hraw LR2 Habq) as LkR2.
  assert (ErD : rewrite_rowD l (side_av R1) D R1' R2 n = Some (typ_Var q, T', R2', sid, lack_tail D n l R2', n)).
  { unfold rewrite_rowD. rewrite Er. unfold lack_rest. rewrite apR_id, (Lab Habp). reflexivity. }
  assert (Hlen : S (rlen R2') = rlen R2).
  { destruct (rw_found_or_fresh _ _ _ _ _ _ _ _ _ _ _ sid Er eq_refl (fun _ => eq_refl))
      as [(_ & _ & _ & _ & Hl)|Hl]; [ exact Hl | ].
    rewrite apR_id, LkR2 in Hl. discriminate Hl. }
  pose proof (lack_pkg DT D Sg n l R2' Hd Hs Hkr (rlacksD_ap D DT (sT Sg) (sR Sg) l R2' (proj2 Hkr) LkR2)) as LP0.
  set (Dz := lack_tail D n l R2') in *.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP0) as (Hdz & Hsz0 & Hkz).
  assert (hA : teqD DT (sT Sg p) (sT Sg q)) by (rewrite HPb, HqB; apply teqD_refl).
  assert (Op : old n p) by (apply (proj1 AP); cbn [ftv_typ]; fsetdec).
  assert (Oq : old n q) by (apply (proj1 Fq); cbn [ftv_typ]; fsetdec).
  destruct (vv_callF DT E Sd Sr Hub Dz Sg p q n Hdz Hsz0 Hkz Op Oq hA) as (sp & D1 & n2 & S3 & EA & KA & _).
  destruct EA as (f0 & EA). pose proof (EA f0 (le_n _)) as EA0.
  pose proof (unify_vv _ _ _ _ _ _ _ _ EA0) as ED1. pose proof (unify_vv_n _ _ _ _ _ _ _ _ EA0) as En2.
  subst D1 n2.
  pose proof (pkg_facD_T DT Sg n sp Dz n S3 T (PkgF_PkgD DT _ _ _ _ _ _ _ KA) HTf AT) as c1.
  pose proof (pkg_facD_T DT Sg n sp Dz n S3 T' (PkgF_PkgD DT _ _ _ _ _ _ _ KA) HT' AT') as c2.
  assert (H4a : teqD DT (apT S3 (apT sp T)) V1) by exact (teqD_trans _ _ _ _ (teqD_sym _ _ _ c1) HV1).
  assert (H4b : teqD DT (apT S3 (apT sp T')) V2) by exact (teqD_trans _ _ _ _ (teqD_sym _ _ _ c2) HV2).
  destruct (head_clash_scalars V1 V2 Hcl) as (Hv1 & Hv2 & _).
  pose proof (scalsh_img DT S3 _ V1 H4a Hv1) as Sh1. pose proof (scalsh_img DT S3 _ V2 H4b Hv2) as Sh2.
  rewrite <- (nfT_img_scalar DT Dz S3 _ V1 H4a Hv1) in Sh1.
  rewrite <- (nfT_img_scalar DT Dz S3 _ V2 H4b Hv2) in Sh2.
  destruct (unify_tD 1 Dz (nfT Dz (apT sp T)) (nfT Dz (apT sp T')) n) as [x|] eqn:F1.
  - assert (EF : unify_tD (S f0) Dz (nfT Dz (apT sp T)) (nfT Dz (apT sp T')) n = Some x)
      by (rewrite (leaf_fuel f0 Dz _ _ n Sh1 Sh2); exact F1).
    exact (clash_armF DT E Sd Sr Hub v m k IHA AO D Sg l p T R1' R2 n q T' R2' ht hr PA GR V1 V2 (S f0) sp Dz n x
             HAo HAp AoR1 AoR2 Hin Hn2 HPb Er Hraw HV1 HV2 Hcl (EA (S f0) (le_S _ _ (le_n _))) EF Hm Hk Hv
             Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS).
  - assert (HF : unify_tD (S f0) Dz (nfT Dz (apT sp T)) (nfT Dz (apT sp T')) n = None)
      by (rewrite (leaf_fuel f0 Dz _ _ n Sh1 Sh2); exact F1).
    destruct (ac_dispatch DT D Sg l p T R1' R2 n q T' R2' f0 sp Dz n S3 f0 S3 V1 V2 Op HPb HqB Hraw Er EA0 KA
                LR1 LR2 H4a H4b Hcl HF) as (p' & D1' & Eac).
    assert (EP : Stable (fun f => unify_tD f Dz (apT sid (typ_Var p)) (typ_Var q) n = Some (sp, Dz, n)))
      by (exists f0; intros f Hf; rewrite apT_id; exact (EA f Hf)).
    exact (ac_armA DT E Sd Sr Hub v m k (TRISA_URFLSA DT E Sd Sr v m k IHA) AO D Sg l p T R1' R2 n
             (typ_Var q) T' R2' sid Dz n sp Dz n p' D1' ht hr PA GR HAo HAp AoR1 AoR2 Hn2 HPb ErD
             (conj eq_refl (conj eq_refl (conj Hraw Hlen))) EP Eac Hm Hk Hv Hd Hs Hkr Hsn
             HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS).
Qed.

(* A front whose presence is a variable the derivation reads [Bool], by W's rewrite case. *)
Lemma absvar_armF : forall v m k, TRISA DT E Sd Sr v m k ->
  forall AO (D : denv) Sg l p T R1' R2 n ht hr PA GR (De : denv) Cl,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg (row_Maybe l (typ_Var p) T R1') -> AoR DT AO Sg R2 ->
  FsWAt AO D Sg (row_Maybe l (typ_Var p) T R1') R2 n ->
  FcR De Cl (row_Maybe l (typ_Var p) T R1') -> FcR De Cl R2 ->
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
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
  RConcl AO D Sg (row_Maybe l (typ_Var p) T R1') R2 n ht hr PA.
Proof.
  intros v m k IHA AO D Sg l p T R1' R2 n ht hr PA GR De Cl HAo HAp AoR1 AoR2 FW HF1 HF2 Hn2 HPb Hm Hk Hv
    Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS.
  pose proof (varleafS DT E Sd Sr Hcut Hub) as VL.
  pose proof (TRISA_TRIS DT E Sd Sr v m k IHA) as IH.
  pose proof (TRIS_URFLS DT E Sd Sr v m k IH) as IHL.
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  destruct (rewrite_rowD l (side_av R1) D R1' R2 n) as [[[[[[P' T'] R2'] s0] D0] n1]|] eqn:ErD.
  - destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ ErD) as (D0r & Err & _).
    destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ Err) as (_ & _ & Cs).
    destruct Cs as [(-> & -> & -> & _)|[(-> & -> & -> & -> & ->)|[(r & Et & _ & -> & -> & -> & _ & _ & ->)
                    |(r & Et & Hav & -> & -> & -> & _ & ->)]]].
    + assert (Hraw : raw l R2 <> nil).
      { intros Hr. pose proof (rewrite_row_raw_nil _ _ _ _ _ _ _ _ _ _ _ Err Hr) as C. lia. }
      assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
      assert (HPb' : apT Sg (typ_Var p) = typ_Bool) by exact HPb.
      assert (HsatT : sat DT k_Eq (apT Sg T)) by (apply (proj1 FR1); rewrite HPb'; reflexivity).
      destruct (found_abs DT D Sg R1 R2 l (typ_Var p) T R1' n P' T' R2' Hd Hs Hkr Hh HPb' Hreq HR2 AR2 PR2
                  HsatT Hraw Err) as (HP' & _).
      destruct (found_var _ _ _ _ _ _ _ _ _ _ _ Sg Err Hraw Hsn HP') as (q & -> & _).
      exact (found_armF v m k IHA AO D Sg l p T R1' R2 n q T' R2' ht hr PA GR De Cl HAo HAp AoR1 AoR2 FW HF1 HF2 Hn2 HPb Err Hraw
               Hm Hk Hv Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS).
    + apply (RConcl_of0 AO D Sg _ _ n ht hr PA Hkr). exact (fs_armB DT E Sd Sr Hub v m k IH VL D Sg l p T R1' R2 n R2' sid D0 (S n) ht hr PA GR Hn2 HPb ErD
               (or_introl (conj eq_refl eq_refl)) Hv Hd Hs Hkr
               HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS).
    + apply (RConcl_of0 AO D Sg _ _ n ht hr PA Hkr). exact (fs_armB DT E Sd Sr Hub v m k IH VL D Sg l p T R1' R2 n R2' _ D0 (n + 2) ht hr PA GR Hn2 HPb ErD
               (or_intror (ex_intro _ r (conj Et (conj eq_refl eq_refl)))) Hv Hd Hs Hkr
               HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS).
    + apply (RConcl_of0 AO D Sg _ _ n ht hr PA Hkr). exact (fs_armN DT E Sd Sr Hub v m k IHL VL D Sg l p T R1' R2 n _ _ R2' _ D0 (n + 3) r ht hr PA GR Hn2 HPb ErD
               Et Hav eq_refl eq_refl eq_refl eq_refl Hm Hk Hv Hd Hs Hkr Hsn
               HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS).
  - assert (Hrw : rewrite_row l (side_av R1) D R2 n = None).
    { unfold rewrite_rowD in ErD. destruct (rewrite_row l (side_av R1) D R2 n) as [[[[[[? ?] ?] ?] ?] ?]|];
        [ discriminate ErD | reflexivity ]. }
    exact (forced_armA DT E Sd Sr Hub v m k (TRISA_URFLSA DT E Sd Sr v m k IHA) AO D Sg l p T R1' R2 n ht hr PA GR
             HAo HAp AoR1 AoR2 Hn2 Hrw Hm Hk Hv Hd Hs Hkr Hsn
             HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS).
Qed.

(* A first row with a front entry, against a second row that is not a variable. *)
Lemma front_armF : forall v m k, TRISA DT E Sd Sr v m k ->
  forall AO (D : denv) Sg R1 R2 n ht hr PA GR (De : denv) Cl,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg R1 -> AoR DT AO Sg R2 ->
  FsWAt AO D Sg R1 R2 n -> FcR De Cl R1 -> FcR De Cl R2 ->
  (forall r, R1 <> row_Var r) -> R1 <> row_Empty -> (forall s, R2 <> row_Var s) ->
  nuR R1 R2 <= v -> rsz (apR Sg R1) <= m -> rlen R1 + rlen R2 <= k ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  reqD DT (apR Sg R1) (apR Sg R2) -> SimR E DT Sd Sr ht hr PA GR D Sg R1 R2 ->
  RConcl AO D Sg R1 R2 n ht hr PA.
Proof.
  intros v m k IHA AO D Sg R1 R2 n ht hr PA GR De Cl HAo HAp AoR1 AoR2 FW HF1 HF2 Hn1 He1 Hn2 Hv Hm Hk
    Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS.
  pose proof (varleafS DT E Sd Sr Hcut Hub) as VL.
  pose proof (TRISA_TRIS DT E Sd Sr v m k IHA) as IH.
  destruct R1 as [ | r | l T R1' | l P T R1' ].
  - exfalso. exact (He1 eq_refl).
  - exfalso. exact (Hn1 r eq_refl).
  - apply (RConcl_of0 AO D Sg _ _ n ht hr PA Hkr). exact (rw_armF DT E Sd Sr Hub v m k IH VL D Sg (row_Ext l T R1') R2 n l typ_Unit T R1' ht hr PA GR eq_refl Hn1 Hn2 eq_refl
             Hm Hv Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS).
  - destruct (is_abs P) eqn:Ea.
    + exact (peel_armA DT E Sd Sr Hub v m k (TRISA_URFLSA DT E Sd Sr v m k IHA) AO D Sg l P T R1' R2 n ht hr PA GR
               HAo HAp AoR1 AoR2 Ea Hn2 Hm Hk Hv Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS).
    + assert (Hh : row_head (row_Maybe l P T R1') = Some (l, P, T, R1')) by reflexivity.
      assert (Pres : forall P0, apT Sg P0 = typ_Unit -> P0 = P ->
                RConcl AO D Sg (row_Maybe l P T R1') R2 n ht hr PA).
      { intros P0 HP0 ->. apply (RConcl_of0 AO D Sg _ _ n ht hr PA Hkr). 
        exact (rw_armF DT E Sd Sr Hub v m k IH VL D Sg _ R2 n l P T R1' ht hr PA GR Hh Hn1 Hn2 HP0
                 Hm Hv Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS). }
      destruct (presA_shape Sg P (proj1 HR1) (proj1 PR1)) as [->|[->|(a & -> & [Ha|Ha])]].
      * exact (Pres typ_Unit eq_refl eq_refl).
      * discriminate Ea.
      * exact (Pres (typ_Var a) Ha eq_refl).
      * exact (absvar_armF v m k IHA AO D Sg l a T R1' R2 n ht hr PA GR De Cl HAo HAp AoR1 AoR2 FW HF1 HF2 Hn2 Ha Hm Hk Hv
                 Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS).
Qed.

(* A row variable against a row: the bind leaf. *)
Lemma var_leafF : forall (D : denv) Sg r R n ht hr PA GR, RvOk D r R ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> atR n (row_Var r) -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R -> reqD DT (sR Sg r) (apR Sg R) ->
  hsimR E ht hr D DT Sd Sr Sg GR (row_Var r) -> hsimR E ht hr D DT Sd Sr Sg GR R ->
  PosR PA (row_Var r) -> PosR PA R ->
  exists s D' n' S2 ht' hr' PA', bind_rowD D r R n = Some (s, D', n') /\
    PkgF DT D Sg n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s D' S2.
Proof.
  intros D Sg r R n ht hr PA GR (Gk & Lk & Sp) Hd Hs Hkr Ar HR AR PR FR LR Ev ER Hreq H1 H2 O1 O2.
  assert (Or : old n r) by (apply (proj2 Ar); cbn [frv_row]; fsetdec).
  destruct (row_var_bind E ht hr DT Sd Sr Hcut Hub D Sg r R n GR H1 H2 Gk Lk Hd Hs Hkr Or HR AR PR FR LR Ev ER Sp Hreq)
    as (s & D' & n' & S2 & Eb & Pk & XU).
  destruct (XU ht hr PA GR H1 H2 O1 O2) as (ht' & hr' & PA' & Pt).
  exists s, D', n', S2, ht', hr', PA'. exact (conj Eb (conj Pk Pt)).
Qed.

(* The row call at one point of the triple order. *)
Theorem URFS : forall v m k, TRISA DT E Sd Sr v m k ->
  forall AO (D : denv) Sg R1 R2 n ht hr PA GR (De : denv) Cl,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg R1 -> AoR DT AO Sg R2 ->
  RowVarAt D R1 R2 -> FsWAt AO D Sg R1 R2 n -> FcR De Cl R1 -> FcR De Cl R2 ->
  nuR R1 R2 <= v -> rsz (apR Sg R1) <= m -> rlen R1 + rlen R2 <= k ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> SpineNoBool R2 ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  reqD DT (apR Sg R1) (apR Sg R2) -> SimR E DT Sd Sr ht hr PA GR D Sg R1 R2 ->
  RConcl AO D Sg R1 R2 n ht hr PA.
Proof.
  intros v m k IH AO D Sg R1 R2 n ht hr PA GR De Cl HAo HAp AoR1 AoR2 [RV1 RV2] FW HF1 HF2 Hv Hm Hk
    Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS.
  pose proof HS as (H1 & H2 & O1 & O2).
  assert (Done : (forall f, unify_rD (S f) D R1 R2 n = Some (sid, D, n)) -> RConcl AO D Sg R1 R2 n ht hr PA).
  { intros Hf. apply (RConcl_of0 AO D Sg _ _ n ht hr PA Hkr). exists sid, D, n, Sg, ht, hr, PA. refine (conj _ (conj (PkgF_id DT Sg D n Hd Hs Hkr)
      (Ptw_id E DT Sd Sr D D PA ht hr n Sg))).
    exists 1. intros [|f] Hl; [ lia | exact (Hf f) ]. }
  assert (Bind : forall r R, RvOk D r R -> atR n (row_Var r) -> prf R -> atR n R -> psAr Sg R -> afr DT Sg R ->
            ldR D Sg R -> EvR (row_Var r) -> EvR R -> reqD DT (sR Sg r) (apR Sg R) ->
            hsimR E ht hr D DT Sd Sr Sg GR (row_Var r) -> hsimR E ht hr D DT Sd Sr Sg GR R ->
            PosR PA (row_Var r) -> PosR PA R ->
            (forall f s D' n', bind_rowD D r R n = Some (s, D', n') -> unify_rD (S f) D R1 R2 n = Some (s, D', n')) ->
            RConcl AO D Sg R1 R2 n ht hr PA).
  { intros r R Rv Ar HR AR PR FR LR Ev ER Heq G1 G2 Q1 Q2 Hf. apply (RConcl_of0 AO D Sg _ _ n ht hr PA Hkr). 
    destruct (var_leafF D Sg r R n ht hr PA GR Rv Hd Hs Hkr Ar HR AR PR FR LR Ev ER Heq G1 G2 Q1 Q2)
      as (s & D' & n' & S2 & ht' & hr' & PA' & Eb & Pk & Pt).
    exists s, D', n', S2, ht', hr', PA'. refine (conj _ (conj Pk Pt)).
    exists 1. intros [|f] Hl; [ lia | exact (Hf f s D' n' Eb) ]. }
  destruct R1 as [ | r | l1 T1 R1' | l1 P1 T1 R1' ].
  - destruct R2 as [ | s | l2 T2 R2' | l2 P2 T2 R2' ].
    + apply Done. intros f. reflexivity.
    + apply (Bind s row_Empty (RV2 s eq_refl (fun r C => ltac:(discriminate C))) AR2 HR1 AR1 PR1 FR1 LR1 ER2 ER1
               (reqD_sym _ _ _ Hreq) H2 H1 O2 O1).
      intros f s0 D' n' Eb. exact Eb.
    + exfalso. pose proof (reqD_rsz _ _ _ Hreq) as C. rewrite apR_Ext in C. cbn [rsz] in C. discriminate C.
    + set (R2 := row_Maybe l2 P2 T2 R2') in *.
      assert (FW' : FsWAt AO D Sg R2 row_Empty n)
        by (intros l p T R1' q T' R2'' (_ & _ & _ & Hr); exfalso; exact (Hr eq_refl)).
      assert (Hv' : nuR R2 row_Empty <= v) by (rewrite nuR_comm; exact Hv).
      assert (Hm' : rsz (apR Sg R2) <= m) by (rewrite <- (reqD_rsz _ _ _ Hreq); exact Hm).
      assert (Hk' : rlen R2 + rlen row_Empty <= k) by (cbn [rlen] in Hk |- *; lia).
      destruct (front_armF v m k IH AO D Sg R2 row_Empty n ht hr PA GR De Cl HAo HAp AoR2 AoR1 FW' HF2 I
                  (fun r C => ltac:(discriminate C)) (fun C => ltac:(discriminate C)) (fun s C => ltac:(discriminate C))
                  Hv' Hm' Hk' Hd Hs Hkr I HR2 HR1 AR2 AR1 PR2 PR1 FR2 FR1 LR2 LR1 ER2 ER1 (reqD_sym _ _ _ Hreq)
                  (conj H2 (conj H1 (conj O2 O1))))
        as (Sg' & s & D' & n' & S2 & ht' & hr' & PA' & Ro & EU & Pk & Pt).
      exists Sg', s, D', n', S2, ht', hr', PA'. refine (conj Ro (conj _ (conj Pk Pt))).
      eapply Stable_mono; [ | exact (Stable_below _ EU) ].
      intros [|f] Hf; [ contradiction | exact Hf ].
  - assert (Rv : RvOk D r R2) by exact (RV1 r eq_refl).
    destruct R2 as [ | s | l2 T2 R2' | l2 P2 T2 R2' ];
      try (apply (Bind r _ Rv AR1 HR2 AR2 PR2 FR2 LR2 ER1 ER2 Hreq H1 H2 O1 O2);
           intros f s0 D' n' Eb; exact Eb).
    destruct (Atom.eq_dec r s) as [<-|Hne].
    + apply Done. intros f. cbn [unify_rD]. destruct (Atom.eq_dec r r) as [_|C]; [ reflexivity | contradiction ].
    + apply (Bind r _ Rv AR1 HR2 AR2 PR2 FR2 LR2 ER1 ER2 Hreq H1 H2 O1 O2).
      intros f s0 D' n' Eb. cbn [unify_rD]. destruct (Atom.eq_dec r s) as [C|_]; [ contradiction | exact Eb ].
  - destruct R2 as [ | s | l2 T2 R2' | l2 P2 T2 R2' ];
      try (apply (front_armF v m k IH AO D Sg _ _ n ht hr PA GR De Cl HAo HAp AoR1 AoR2 FW HF1 HF2
                    (fun r C => ltac:(discriminate C)) (fun C => ltac:(discriminate C)) (fun s C => ltac:(discriminate C))
                    Hv Hm Hk Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS)).
    apply (Bind s _ (RV2 s eq_refl (fun r C => ltac:(discriminate C))) AR2 HR1 AR1 PR1 FR1 LR1 ER2 ER1
             (reqD_sym _ _ _ Hreq) H2 H1 O2 O1).
    intros f s0 D' n' Eb. exact Eb.
  - destruct R2 as [ | s | l2 T2 R2' | l2 P2 T2 R2' ];
      try (apply (front_armF v m k IH AO D Sg _ _ n ht hr PA GR De Cl HAo HAp AoR1 AoR2 FW HF1 HF2
                    (fun r C => ltac:(discriminate C)) (fun C => ltac:(discriminate C)) (fun s C => ltac:(discriminate C))
                    Hv Hm Hk Hd Hs Hkr Hsn HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq HS)).
    apply (Bind s _ (RV2 s eq_refl (fun r C => ltac:(discriminate C))) AR2 HR1 AR1 PR1 FR1 LR1 ER2 ER1
             (reqD_sym _ _ _ Hreq) H2 H1 O2 O1).
    intros f s0 D' n' Eb. exact Eb.
Qed.

End URFS.
