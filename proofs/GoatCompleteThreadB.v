(* Completeness of algorithm W, stage 7.8cu: the absent-field arms at a re-choice set
   (docs/design/phase7-proof-plan.md, 7.8ct "Next").

   A front whose presence the derivation reads [Bool], against a second row with no entry
   for the label: the rewrite reads the entry absent ([fs_armBA]) or adds it on a fresh
   tail ([fs_armNA]).  Each runs a prefix (the rewrite and the presence call), a field
   call that is the variable leaf and moves nothing, and a rest call.  As in [rw_armA],
   the prefix passes on [AOk] of its composite step, [rest_afterA] makes the rest call at
   that set, and [pull_step] pulls the result back through the prefix.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Stdlib.micromega.Lia.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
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
Require Import Goat.GoatCompleteTransE.
Require Import Goat.GoatCompleteFcStep.
Require Import Goat.GoatCompleteFcLeaf.
Require Import Goat.GoatCompleteFcArm.
Require Import Goat.GoatSubst.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsRw.
Require Import Goat.GoatCompleteUnifyE.
Require Import Goat.GoatCompleteRwE.
Require Import Goat.GoatCompleteRwF.
Require Import Goat.GoatCompleteNvU.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBindA.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteThread.
Require Import Goat.GoatCompleteThreadF.

Lemma Base_up : forall n n' n'' s A Q, Base n n' s A Q -> n' <= n'' -> Base n n'' s A Q.
Proof.
  intros n n' n'' s A Q (Hl & Fx & Fq & Ft & Fr) Hle.
  refine (conj (Nat.le_trans _ _ _ Hl Hle) (conj Fx (conj Fq (conj _ _)))); intros y Hy;
    [ destruct (Ft y Hy) as [H1 H2] | destruct (Fr y Hy) as [H1 H2] ]; exact (conj H1 (old_le _ _ y Hle H2)).
Qed.

Lemma Below3_le : forall a b c v m k, a <= v -> (b < m \/ (b = m /\ c < k)) -> Below3 a b c v m k.
Proof.
  intros a b c v m k Ha Hb. unfold Below3. destruct (Nat.eq_dec a v) as [->|Ne]; [ right; split; [ reflexivity | ] | left; lia ].
  destruct Hb as [Hb|[-> Hc]]; [ left; exact Hb | right; split; [ reflexivity | exact Hc ] ].
Qed.

(* [Ao] at the one atom [z], as a test, so that a set can be filtered by it. *)
Fixpoint aobT (DT : denv) (S : sub) (z : atom) (T : typ) {struct T} : bool :=
  match T with
  | typ_Arrow A B => aobT DT S z A && aobT DT S z B
  | typ_Record R => aobR DT S z R
  | typ_Grp _ A => aobT DT S z A
  | _ => avoidT z T
  end
with aobR (DT : denv) (S : sub) (z : atom) (R : row) {struct R} : bool :=
  match R with
  | row_Empty => true
  | row_Var _ => true
  | row_Ext _ T R' => aobT DT S z T && aobR DT S z R'
  | row_Maybe l P T R' =>
      aobT DT S z P && ((is_abs (apT S P) && rlacksD DT l (apR S R')) || aobT DT S z T) && aobR DT S z R'
  end.

Lemma aob_Ao : forall DT AO S,
  (forall T, (forall z, z `in` AO -> aobT DT S z T = true) -> Ao DT AO S T) /\
  (forall R, (forall z, z `in` AO -> aobR DT S z R = true) -> AoR DT AO S R).
Proof.
  intros DT AO S.
  assert (L : forall T, (forall z, z `in` AO -> avoidT z T = true) -> AoL AO T)
    by (intros T H x Hx; exact (avoidT_true _ _ (H x Hx))).
  apply typ_row_mutind; cbn [Ao AoR aobT aobR]; try (intros; apply L; assumption); try (intros; exact I).
  - intros A IHA B IHB H. split; [ apply IHA | apply IHB ]; intros z Hz; specialize (H z Hz);
      apply Bool.andb_true_iff in H; tauto.
  - intros R IH H. exact (IH H).
  - intros w A IH H. exact (IH H).
  - intros l T IHT R IHR H. split; [ apply IHT | apply IHR ]; intros z Hz; specialize (H z Hz);
      apply Bool.andb_true_iff in H; tauto.
  - intros l P IHP T IHT R IHR H. refine (conj (IHP _) (conj _ (IHR _))).
    + intros z Hz. specialize (H z Hz). apply Bool.andb_true_iff in H as [H _]. apply Bool.andb_true_iff in H. tauto.
    + destruct (is_abs (apT S P) && rlacksD DT l (apR S R)) eqn:Ea; [ left; apply Bool.andb_true_iff in Ea; exact Ea | right ].
      apply IHT. intros z Hz. specialize (H z Hz). apply Bool.andb_true_iff in H as [H _].
      apply Bool.andb_true_iff in H. tauto.
    + intros z Hz. specialize (H z Hz). apply Bool.andb_true_iff in H. tauto.
Qed.

(* The atoms of [AO] that sit in [X] and [Y] only below entries [S] reads absent. *)
Definition AOfld (DT : denv) (S : sub) (AO : atoms) (X Y : typ) : atoms :=
  AtomSetImpl.filter (fun z => aobT DT S z X && aobT DT S z Y) AO.

Lemma AOfld_Ao : forall DT S AO X Y, AOfld DT S AO X Y [<=] AO /\
  Ao DT (AOfld DT S AO X Y) S X /\ Ao DT (AOfld DT S AO X Y) S Y.
Proof.
  intros DT S AO X Y.
  assert (H : forall z, z `in` AOfld DT S AO X Y -> z `in` AO /\ aobT DT S z X = true /\ aobT DT S z Y = true).
  { intros z Hz. apply filter_in in Hz as [Hz Ha]. apply Bool.andb_true_iff in Ha. tauto. }
  refine (conj (fun z Hz => proj1 (H z Hz)) (conj _ _)); apply (proj1 (aob_Ao DT _ S)); intros z Hz; apply H, Hz.
Qed.

Lemma AoStep_mono : forall DT AO AO1 AO1' Sg n s S2, AO1' [<=] AO1 ->
  AoStep DT AO AO1 Sg n s S2 -> AoStep DT AO AO1' Sg n s S2.
Proof.
  intros DT AO AO1 AO1' Sg n s S2 Hs (H0 & Hx & Hq & Nx & Nq).
  destruct (Ao_mono DT AO1 AO1' S2 Hs) as [MT MR].
  assert (Hn : (forall T, NoPres AO1 T -> NoPres AO1' T) /\ (forall R, NoPresR AO1 R -> NoPresR AO1' R)).
  { destruct (tok_ap (fun _ => True) (fun _ => True) (fun p => p `notin` AO1)
                     (fun _ => True) (fun _ => True) (fun p => p `notin` AO1') sid
                     (fun _ _ => I) (fun _ _ => I) (fun p Hp C => Hp (Hs p C))) as [A B].
    split; intros X HX; [ rewrite <- (apT_id X) | rewrite <- (apR_id X) ]; [ exact (A X HX) | exact (B X HX) ]. }
  refine (conj H0 (conj _ (conj _ (conj _ _)))).
  - intros x Ox. destruct (Hx x Ox) as [L|R]; [ left; exact L | right; exact (MT _ R) ].
  - intros q Oq. exact (MR _ (Hq q Oq)).
  - intros x Ox. exact (proj1 Hn _ (Nx x Ox)).
  - intros q Oq. exact (proj2 Hn _ (Nq q Oq)).
Qed.

Section ThreadB.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

(* The field-succeeds arm when the second row ends in [Empty] or in a tail that lacks [l]:
   the rewrite reads the entry absent with a fresh field, the presence call decides the
   front absent ([pcall_vb]), the field call meets the fresh field ([VarLeafS]), and the
   rest call has fewer atoms than the rows ([atoms_B]). *)
Lemma fs_armBA : forall v m k, TRISA DT E Sd Sr v m k -> VarLeafS DT E Sd Sr ->
  forall AO (D : denv) Sg l p T R1' R2 n R2' s0 D0 n1 ht hr PA GR Cf,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg (row_Maybe l (typ_Var p) T R1') -> AoR DT AO Sg R2 ->
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_rowD l (side_av (row_Maybe l (typ_Var p) T R1')) D R1' R2 n =
    Some (typ_Bool, typ_Var (ea n), R2', s0, D0, n1) ->
  ((s0 = sid /\ n1 = S n) \/
   (exists r, row_tail R2 = Some r /\
      s0 = sbR r (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n)))) /\ n1 = n + 2)) ->
  nuR (row_Maybe l (typ_Var p) T R1') R2 <= v ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg ->
  prf (row_Maybe l (typ_Var p) T R1') -> prf R2 -> atR n (row_Maybe l (typ_Var p) T R1') -> atR n R2 ->
  psAr Sg (row_Maybe l (typ_Var p) T R1') -> psAr Sg R2 ->
  afr DT Sg (row_Maybe l (typ_Var p) T R1') -> afr DT Sg R2 ->
  ldR D Sg (row_Maybe l (typ_Var p) T R1') -> ldR D Sg R2 ->
  EvR (row_Maybe l (typ_Var p) T R1') -> EvR R2 ->
  reqD DT (apR Sg (row_Maybe l (typ_Var p) T R1')) (apR Sg R2) ->
  SimR E DT Sd Sr ht hr PA GR D Sg (row_Maybe l (typ_Var p) T R1') R2 ->
  FcR D Cf (row_Maybe l (typ_Var p) T R1') -> FcR D Cf R2 ->
  exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2 /\ FcStep PA n Cf s D'.
Proof.
  intros v m k IHA VL AO D Sg l p T R1' R2 n R2' s0 D0 n1 ht hr PA GR Cf HAo HAp AoR1 AoR2 Hn2 HPb Er Cs Hv Hd Hs Hkr
    HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2) Fc1 Fc2.
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
  assert (Hn1 : forall r0, R1 <> row_Var r0) by (intros r0 C; discriminate C).
  assert (HPb' : apT Sg (typ_Var p) = typ_Bool) by exact HPb.
  assert (Habp : is_abs (apT Sg (typ_Var p)) = true) by (rewrite HPb'; reflexivity).
  pose proof HR1 as HR1c. destruct HR1c as [HP0 [HTf HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  pose proof PR1 as PR1c. destruct PR1c as [PP [PT PR1']].
  pose proof FR1 as FR1c. destruct FR1c as [FP [FT FR1']].
  pose proof LR1 as LR1c. destruct LR1c as [Lab [LT LR1']].
  assert (HsatT : sat DT k_Eq (apT Sg T)) by (apply FP; exact Habp).
  destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ Er) as (D0r & Err & _).
  assert (Hnn : rewrite_row l (side_av R1) D R2 n <> None) by (rewrite Err; discriminate).
  destruct (pkg_rewriteAF_of DT D Sg R1 R2 l (typ_Var p) T R1' n Hd Hs Hkr Hh HPb' Hreq HR1 AR1 HR2 AR2 PR2
              Hnn HsatT LR1 ER2)
    as (P2 & T2 & R2x & s0x & D0x & n1x & S2 & Erx & Pk0 & _ & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & HRR & HTr).
  rewrite Er in Erx. injection Erx as <- <- <- <- <- <-.
  destruct (rewrite_rowD_sound _ _ _ _ _ _ _ _ _ _ _ _ Er ER2) as (Hs0 & _ & _ & EvR2' & _ & _).
  destruct (rewrite_rowD_cases _ _ _ _ _ _ _ _ _ _ _ _ Er) as (W1 & W2 & _).
  assert (Hs0x : forall x, sT s0 x = typ_Var x) by (intros x; destruct Cs as [(-> & _)|(r & _ & -> & _)]; reflexivity).
  assert (Hs0p : apT s0 (typ_Var p) = typ_Var p) by exact (Hs0x p).
  assert (Hle : n < n1) by (destruct Cs as [(_ & ->)|(r & _ & _ & ->)]; lia).
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EvP & EvTT & EvR1').
  destruct (PkgF_basic DT _ _ _ _ _ _ _ Pk0) as (Hd0 & Hss0 & Hk0).
  assert (Hraw : raw l R2 = nil).
  { destruct (raw l R2) as [|e es] eqn:Ew; [ reflexivity | ]. exfalso.
    pose proof (rewrite_row_raw_found _ _ _ _ _ _ _ _ _ _ _ Err ltac:(rewrite Ew; discriminate)) as C.
    clear -C Hle. lia. }
  (* the presence call decides the front absent *)
  assert (Opn : old n p) by (apply (proj1 AP); cbn [ftv_typ]; clear; fsetdec).
  assert (HS2p : teqD DT (sT Sg p) (sT S2 p)).
  { destruct Pk0 as (((_ & _ & _ & _ & Kx & _) & _) & _). destruct (Kx p Opn) as (_ & _ & _ & K).
    rewrite (Hs0x p) in K. exact K. }
  assert (HS2pB : sT S2 p = typ_Bool) by (apply (teqD_Bool_inv DT); rewrite <- HPb at 1; exact HS2p).
  assert (AP1 : atT n1 (typ_Var p)) by exact (atT_mono n n1 _ ltac:(lia) AP).
  assert (AB : atT n1 typ_Bool) by (split; intros x Hx; cbn in Hx; fsetdec).
  assert (hA : teqD DT (apT S2 (typ_Var p)) (apT S2 typ_Bool)).
  { change (apT S2 (typ_Var p)) with (sT S2 p). rewrite HS2pB. apply teqD_refl. }
  destruct (pres_callF DT E Sd Sr Hub D0 S2 (typ_Var p) typ_Bool n1 (or_intror (or_intror (ex_intro _ p eq_refl)))
              (or_intror (or_introl eq_refl)) Hd0 Hss0 Hk0 AP1 AB EvP EvT_Bool hA) as (sp & D1 & n2 & S3 & EA & KA & _).
  destruct EA as (f0 & EA).
  destruct (pcall_vb _ _ _ _ _ _ _ (EA f0 (le_n _))) as (-> & -> & Spp & Spy & Spq).
  destruct (stable_okS_T D0 _ _ n1 sp D0 n1 (ex_intro _ f0 EA) Hd0 EvP EvT_Bool) as (Hsp & _).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk0 KA) as K01.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KA) as (Hd1 & Hs1 & Hk1).
  (* the simulation of the rewrite and the presence call *)
  pose proof (front_pos _ _ _ R1 l (typ_Var p) T R1' Hh O1) as GPos. cbn [presok] in GPos.
  assert (N0 : ~ old n (ea n)) by (intros H; exact (H n (le_n _) eq_refl)).
  set (ht' := fun y => if Atom.eq_dec y (ea n) then gfld GR l else ht y).
  set (PA' := fun y => PA y /\ old n y).
  assert (Hht : forall y, old n y -> ht' y = ht y).
  { intros y Hy. unfold ht'. destruct (Atom.eq_dec y (ea n)) as [->|_]; [ contradiction | reflexivity ]. }
  assert (HPA : forall y, old n y -> (PA' y <-> PA y)) by (intros y Hy; unfold PA'; tauto).
  assert (Pt0 : exists hr', Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg s0 D0 S2).
  { assert (Hsx : forall y, old n y -> sT s0 y = typ_Var y \/ (sT s0 y = typ_Bool /\ PA y))
      by (intros y _; left; apply Hs0x).
    destruct Cs as [(-> & _)|(r & _ & -> & _)].
    - exists hr. apply (Ptw_triv DT E Sd Sr D PA PA' ht ht' hr hr n Sg sid D0 n1 S2 Pk0 Hht HPA Hsx).
      intros q _. cbn [sR sid idr]. split; [ | exact I ]. cbn [hsimR].
      intros m0 _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
    - set (hr' := fun q => if Atom.eq_dec q (ea (S n)) then grest (hr r) l else hr q).
      exists hr'. apply (Ptw_triv DT E Sd Sr D PA PA' ht ht' hr hr' n Sg _ D0 n1 S2 Pk0 Hht HPA Hsx).
      intros q Hq. cbn [sR sbR]. destruct (Atom.eq_dec q r) as [->|Hne].
      + split.
        * cbn [hsimR is_abs]. split; [ intros C; discriminate C | ].
          intros m0 _. unfold hr'. rewrite dec_same. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)).
        * unfold PosR. cbn [rok tok]. refine (conj I (conj _ I)). unfold PA'. intros (_ & C). exact (N0 C).
      + split; [ | exact I ]. cbn [hsimR]. intros m0 _. unfold hr'.
        destruct (Atom.eq_dec q (ea (S n))) as [->|_]; [ exfalso; exact (Hq (S n) (le_S _ _ (le_n _)) eq_refl) | ].
        exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)). }
  destruct Pt0 as (hr' & Pt0).
  assert (Ptp : Ptw E DT Sd Sr D0 PA' PA' ht' ht' hr' hr' n1 S2 sp D0 S3).
  { apply (Ptw_triv DT E Sd Sr D0 PA' PA' ht' ht' hr' hr' n1 S2 sp D0 n1 S3 KA (fun _ _ => eq_refl) (fun _ _ => iff_refl _)).
    - intros y _. destruct (Atom.eq_dec y p) as [->|Hne]; [ right; split; [ exact Spp | ] | left; exact (Spy y Hne) ].
      unfold PA'. exact (conj GPos Opn).
    - intros q _. rewrite Spq. split; [ | exact I ]. cbn [hsimR].
      intros m0 _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)). }
  pose proof (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt0 Pk0 Ptp KA) as Pt1.
  (* the prefix's [Base] and the set it passes on *)
  destruct (row_head_facts _ _ _ _ _ Hh) as (G1 & _).
  set (A := ftv_row R1 `union` ftv_row R2). set (Q := frv_row R1 `union` frv_row R2).
  pose proof (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) as OA.
  pose proof (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) as OQ.
  assert (B0 : Base n n1 s0 A Q).
  { destruct Cs as [(-> & ->)|(r & Et & -> & ->)].
    - exact (Base_up _ _ _ _ _ _ (proj1 (Prog_sid n A Q OA OQ)) (le_S _ _ (le_n _))).
    - assert (Hr : r `in` Q) by (unfold Q; pose proof (row_tail_frv R2 r Et); clear -H; fsetdec).
      refine (proj1 (Base_sbR n (n + 2) r _ A Q ltac:(lia) OA OQ Hr _ _)).
      + clear. intros y Hy. cbn in Hy. assert (y = ea n) as -> by fsetdec.
        split; [ apply old_fresh | apply old_ea ]; lia.
      + clear. intros y Hy. cbn in Hy. assert (y = ea (S n)) as -> by fsetdec.
        split; [ apply old_fresh | apply old_ea ]; lia. }
  destruct (Base_apT _ _ _ _ _ (typ_Var p) B0 ltac:(unfold A; clear -G1; fsetdec) ltac:(cbn; clear; fsetdec))
    as (_ & SXp1 & _). rewrite Hs0p in SXp1.
  destruct (OldS_img _ _ _ _ _ B0) as [O1T O1Q].
  assert (Pp : Prog n1 n1 sp (imgT s0 A Q) (imgR s0 A Q)).
  { apply (unify_atoms_progress f0 D0 (typ_Var p) typ_Bool n1 sp D0 n1 (EA f0 (le_n _)) Hd0 EvP EvT_Bool AP1 AB);
      [ cbn [ftv_typ]; clear -SXp1; cbn [ftv_typ] in SXp1; fsetdec | cbn; clear; fsetdec | exact O1T | exact O1Q ]. }
  pose proof (Base_comp_eq _ _ _ _ _ _ _ B0 (proj1 Pp)) as Bpre.
  set (AOf := AOk AO Sg (scomp sp s0) A Q).
  destruct (AOk_step DT E Sd Sr AO D Sg n (scomp sp s0) D0 n1 S3 A Q PA PA' ht ht' hr hr' K01 Pt1 Bpre HAo HAp)
    as (St & HAo1 & HAp1 & Hy & Hq).
  destruct (Ao_ap DT AO AOf Sg n (scomp sp s0) D0 n1 S3 (PkgF_PkgD DT _ _ _ _ _ _ _ K01) Hy Hq) as [_ ApR].
  destruct AoR1 as (_ & _ & AoR1').
  pose proof (ApR R1' HR1' AR1' AoR1') as AoRa. rewrite <- apR_comp in AoRa.
  pose proof (ApR R2 HR2 AR2 AoR2) as AoR2a. rewrite <- apR_comp in AoR2a.
  destruct (Ao_rw_gen DT AOf S3 l _ D R2 n _ _ R2' s0 D0r n1 Err sp AoR2a) as [[AoR2'a _] _].
  (* the field call *)
  assert (Hpn : ea n <> p) by (intros C; apply N0; rewrite C; exact Opn).
  assert (Fa : apT sp (typ_Var (ea n)) = typ_Var (ea n)) by exact (Spy _ Hpn).
  destruct (rw_ldafFD DT l (side_av R1) D Sg S2 s0 D0 n n1 Pk0 R2 _ _ R2' D0r Err HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  destruct (pkg_next_T DT D Sg n _ D0 n1 S3 T K01 HTf AT PT FT LT) as (b1 & b2 & b3 & b4 & b5 & b6).
  rewrite <- apT_comp in b1, b2, b3, b4, b5, b6.
  destruct (pkg_next_T DT D0 S2 n1 sp D0 n1 S3 _ KA F3 F4 F5 AfT' LdT') as (c1 & c2 & c3 & c4 & c5 & c6').
  rewrite Fa in c1, c2, c3, c4, c5, c6'.
  assert (hB : teqD DT (apT S3 (apT sp (apT s0 T))) (apT S3 (typ_Var (ea n)))).
  { eapply teqD_trans; [ apply teqD_sym; exact b6 | ]. rewrite <- (HTr Hraw). exact c6'. }
  assert (EvX : EvT (apT sp (apT s0 T))) by exact (EvT_ap sp _ Hsp (EvT_ap s0 T Hs0 EvTT)).
  destruct (front_sim E DT Sd Sr ht hr D Sg PA GR R1 l (typ_Var p) T R1' Hh eq_refl H1 O1)
    as (HT & OT & HR1s & OR1s).
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [A1T A1R].
  destruct (A1T T _ HT OT AT) as [HTa OTa]. rewrite <- apT_comp in HTa, OTa.
  assert (HTb : hsim E ht' hr' D0 DT Sd Sr S3 (gfld GR l) (typ_Var (ea n))).
  { cbn [hsim]. unfold ht'. rewrite dec_same. apply sT_refl. }
  assert (OTb : Pos PA' (typ_Var (ea n))) by (unfold Pos; cbn [tok]; unfold PA'; intros (_ & C); exact (N0 C)).
  (* FieldClass: the rewrite and [p := Bool] are a leaf *)
  destruct (fc_head D Cf R1 l (typ_Var p) T R1' Hh Fc1) as (FcP & FcTT & FcR1').
  assert (Fl : FcLeaf PA Cf (scomp sp s0) D0).
  { apply (fc_flat_leaf2 PA Cf sp s0 D0); [ | exact Spq | exact Hs0x | ].
    - intros y. destruct (Atom.eq_dec y p) as [->|Hne]; [ right; right; exact Spp | left; exact (Spy y Hne) ].
    - intros q0. pose proof Cs as Cs2. destruct Cs2 as [(-> & _)|(r & _ & -> & _)]; [ left; reflexivity | ].
      change (sR (sbR r (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n))))) q0)
        with (if Atom.eq_dec q0 r then row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n))) else row_Var q0).
      destruct (Atom.eq_dec q0 r); [ right | left; reflexivity ].
      exists l, typ_Bool, (ea n), (ea (S n)). split; [ reflexivity | right; reflexivity ]. }
  assert (RkU : rkres D D0 (sR (scomp sp s0))) by (destruct K01 as ((_ & _ & Rk & _) & _); exact Rk).
  pose proof (FcLeaf_ap PA Cf _ D D0 Fl RkU) as [FaT0 FaR0].
  assert (FX : FcT D0 (fun b => apT (scomp sp s0) (Cf b)) (nfT D0 (apT sp (apT s0 T)))).
  { pose proof (FaT0 T OT FcTT) as H. rewrite <- apT_comp in H. exact H. }
  destruct (vl_fnf DT E Sd Sr Hub D0 S3 (apT sp (apT s0 T)) (ea n) n1 ht' hr' PA' (gfld GR l) VL Hd1 Hs1 Hk1
              b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 EvX (EvT_ea n) hB (conj HTa (conj HTb (conj OTa OTb))))
    as (s1 & D2 & n3 & S4 & ht2 & hr2 & PA2 & EB & KB & Pt2).
  destruct (stable_okS_T D0 _ _ n1 s1 D2 n3 EB Hd1 (EvT_nfT _ _ EvX) (EvT_nfT _ _ (EvT_ea n))) as (Hs1' & _).
  pose proof EB as (fb & EBf).
  assert (Ob : old n1 (ea n)) by (apply (proj1 c2); cbn [ftv_typ]; clear; fsetdec).
  pose proof (fc_vleaf fb D0 (apT sp (apT s0 T)) (ea n) n1 s1 D2 n3 (fun b => apT (scomp sp s0) (Cf b)) PA' (EBf fb (le_n _)) Hd1 EvX (EvT_ea n) Ob
                b1 OTa OTb FX) as Fl1.
  pose proof (FcLeaf_W PA Cf _ D0 n Fl) as W0.
  pose proof (FcLeaf_W PA' (fun b => apT (scomp sp s0) (Cf b)) s1 D2 n1 Fl1) as Wf.
  pose proof (FcStepW_seq E DT Sd Sr D Sg n _ D0 n1 S3 S3 s1 D2 n3 S4 PA PA' ht ht' hr hr' Cf _ _ K01 Pt1 KB W0 Wf) as Wc1.
  assert (Rk1 : rkres D0 D2 (sR s1)) by (destruct KB as ((_ & _ & Rk & _) & _); exact Rk).
  assert (Kr1 : kres D0 D2 (sT s1)) by (destruct KB as ((_ & Kr & _ & _) & _); exact Kr).
  pose proof (proj2 (FcT_ap D D2 Cf _ _ PA n (rkres_comp D D0 D2 _ s1 RkU Kr1 Rk1) Wc1)) as FaR.
  assert (FcA1 : FcR D2 (fun b => apT s1 (apT (scomp sp s0) (Cf b))) (apR s1 (apR sp (apR s0 R1')))).
  { pose proof (FaR R1' OR1s AR1' FcR1') as H. rewrite <- !apR_comp in H. exact H. }
  assert (FcA2 : FcR D2 (fun b => apT s1 (apT (scomp sp s0) (Cf b))) (apR s1 (apR sp R2'))).
  { pose proof (FaR R2 O2 AR2 Fc2) as H.
    assert (E3 : apR (scomp s1 (scomp sp s0)) R2 = apR (scomp s1 sp) (apR s0 R2)).
    { rewrite apR_comp. apply apR_sext; intros x; [ exact (eq_sym (scomp_assocT s1 sp s0 x)) | exact (eq_sym (scomp_assocR s1 sp s0 x)) ]. }
    rewrite E3 in H. pose proof (fc_rw_gen D2 _ l _ D R2 n _ _ R2' s0 D0r n1 Err (scomp s1 sp) H) as H'.
    rewrite <- apR_comp in H'. exact H'. }
  assert (Bl1 : Base n1 n3 s1 (ftv_typ (apT sp (apT s0 T)) `union` ftv_typ (typ_Var (ea n)))
                              (frv_typ (apT sp (apT s0 T)) `union` frv_typ (typ_Var (ea n)))).
  { refine (proj1 (unify_atoms_progress_nf _ D0 _ _ n1 s1 D2 n3 (EBf fb (le_n _)) Hd1 EvX (EvT_ea n) b2 c2 _ _ _ _ _ _));
      [ intros z Hz; exact Hz | intros z Hz; exact Hz
      | intros x Hx; apply AtomSetImpl.union_1 in Hx as [Hx|Hx]; [ exact (proj1 b2 x Hx) | exact (proj1 c2 x Hx) ]
      | intros x Hx; apply AtomSetImpl.union_1 in Hx as [Hx|Hx]; [ exact (proj2 b2 x Hx) | exact (proj2 c2 x Hx) ] ]. }
  (* the rests *)
  destruct (pkg_next_R DT D Sg n _ D0 n1 S3 R1' K01 HR1' AR1' PR1' FR1' LR1') as (e1 & e2 & e3 & e4 & e5 & e6).
  rewrite <- apR_comp in e1, e2, e3, e4, e5, e6.
  destruct (pkg_next_R DT D0 S2 n1 sp D0 n1 S3 R2' KA F6 F7 F8 AfR2' LdR2') as (e1' & e2' & e3' & e4' & e5' & e6').
  assert (HE3 : reqD DT (apR S3 (apR sp (apR s0 R1'))) (apR S3 (apR sp R2'))).
  { eapply reqD_trans; [ apply reqD_sym; exact e6 | ]. eapply reqD_trans; [ apply reqD_sym; exact HRR | exact e6' ]. }
  assert (Hnu : nuR (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) < nuR R1 R2).
  { destruct (Stable_and _ _ (ex_intro _ f0 EA) EB) as (f1 & EAB). destruct (EAB f1 (le_n _)) as (EA1 & EB1).
    exact (atoms_B f1 R1 R2 n l p T R1' R2' s0 D0 n1 sp D0 n1 s1 D2 n3 Hh AR1 AR2 Cs W1 W2 EA1
             ltac:(rewrite Fa; exact EB1) D2). }
  destruct (A1R R1' _ HR1s OR1s AR1') as [HRa ORa]. rewrite <- apR_comp in HRa, ORa.
  destruct (A1R R2 _ H2 O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
  pose proof (hsim_rm_rest DT E Sd Sr Hub ht' hr' D0 S3 _ _ _ _ _ _ _ _ _ _ _ sp GR Err HB) as HR2s.
  pose proof (rok_rm_rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp Err OB) as OR2s.
  destruct (rest_afterA DT E Sd Sr Hub v m k IHA AOf D0 S3 n1 PA' ht' hr' (grest GR l) (apR sp (apR s0 R1')) (apR sp R2')
              S3 s1 D2 n3 S4 ht2 hr2 PA2 _ _ _ _ HAo1 HAp1 (ReOk_refl DT AOf D0 S3 Hk1) KB Pt2 Bl1 Hs1'
              e1 e1' e2 e2' e3 e3' e4 e4' e5 e5'
              (EvR_ap sp _ Hsp (EvR_ap s0 _ Hs0 EvR1')) (EvR_ap sp _ Hsp EvR2') AoRa AoR2'a
              HRa HR2s ORa OR2s HE3 ltac:(unfold Below3; left; clear -Hnu Hv; lia) Wf FcA1 FcA2)
    as (Sg4 & s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & Ro4 & EC & KC & Pt3 & (C3 & W3 & _)).
  pose proof (FcStepW_seq E DT Sd Sr D Sg n _ D0 n1 S3 Sg4 _ D3 n4 S5 PA PA' ht ht' hr hr' Cf _ C3 K01 Pt1 KC W0 W3) as Wall.
  destruct (pull_step DT E Sd Sr Hub D Sg n (scomp sp s0) D0 n1 S3 AO AOf PA PA' PA3 ht ht' ht3 hr hr' hr3 Sg4 _ D3 n4 S5
              Hkr K01 Pt1 St HAp HAp1 Ro4 KC Pt3) as (Sg5 & Ro5 & Pk5 & Pt5).
  exists Sg5, (scomp s2 (scomp s1 (scomp sp s0))), D3, n4, S5, ht3, hr3, PA3.
  refine (conj Ro5 (conj _ (conj _ (conj _ (ex_intro _ C3 (FcStepW_ext _ _ _ _ _ _ _ _ _ Wall)))))).
  4,5: intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
  - eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EA) (Stable_and _ _ EB EC))) ].
    intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb & Hcc).
    exact (unify_rD_rw f D R1 R2 n l (typ_Var p) T R1' typ_Bool (typ_Var (ea n)) R2' s0 _ n1 sp _ n1
             s1 D2 n3 s2 D3 n4 Hh eq_refl Hn1 Hn2 Er ltac:(rewrite Hs0p; exact Ha) ltac:(rewrite Fa; exact Hb) Hcc).
  - refine (PkgF_ext DT _ _ _ _ _ _ _ _ _ _ Pk5); intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
  - refine (Ptw_ext DT E Sd Sr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt5); intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
Qed.

(* The field-succeeds arm after a rewrite onto a fresh tail: the presence call joins the
   front's presence with the fresh one ([vv_callF]), the field call meets the fresh field
   variable ([VarLeafS]), and the rest call is below the measure: its atoms do not grow
   ([atoms_N]), [rsz] stays (the front is absent) and the rows lose the front entry. *)
Lemma fs_armNA : forall v m k, TRISA DT E Sd Sr v m k -> VarLeafS DT E Sd Sr ->
  forall AO (D : denv) Sg l p T R1' R2 n P' T' R2' s0 D0 n1 r ht hr PA GR Cf,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg (row_Maybe l (typ_Var p) T R1') -> AoR DT AO Sg R2 ->
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_rowD l (side_av (row_Maybe l (typ_Var p) T R1')) D R1' R2 n = Some (P', T', R2', s0, D0, n1) ->
  row_tail R2 = Some r -> r `notin` side_av (row_Maybe l (typ_Var p) T R1') ->
  s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
  P' = typ_Var (ea n) -> T' = typ_Var (ea (S n)) -> n1 = n + 3 ->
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
  FcR D Cf (row_Maybe l (typ_Var p) T R1') -> FcR D Cf R2 ->
  exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2 /\ FcStep PA n Cf s D'.
Proof.
  intros v m k IHA VL AO D Sg l p T R1' R2 n P' T' R2' s0 D0 n1 r ht hr PA GR Cf HAo HAp AoR1 AoR2 Hn2 HPb Er Et Hav Es0
    EP'' ET'' En Hm Hk Hv Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2) Fc1 Fc2.
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
  assert (Hn1 : forall r0, R1 <> row_Var r0) by (intros r0 C; discriminate C).
  assert (HPb' : apT Sg (typ_Var p) = typ_Bool) by exact HPb.
  assert (Habp : is_abs (apT Sg (typ_Var p)) = true) by (rewrite HPb'; reflexivity).
  pose proof HR1 as HR1c. destruct HR1c as [HP0 [HTf HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  pose proof PR1 as PR1c. destruct PR1c as [PP [PT PR1']].
  pose proof FR1 as FR1c. destruct FR1c as [FP [FT FR1']].
  pose proof LR1 as LR1c. destruct LR1c as [Lab [LT LR1']].
  assert (HsatT : sat DT k_Eq (apT Sg T)) by (apply FP; exact Habp).
  assert (HSide : SideOk Sg R1 R2).
  { intros l0 P0 T0 R0 _ _ _ r0 Ht1 Ht2. rewrite Et in Ht2. injection Ht2 as <-. apply Hav.
    unfold side_av. rewrite Ht1. cbv iota. clear. fsetdec. }
  destruct (pkg_rewriteAF DT D Sg R1 R2 l (typ_Var p) T R1' n Hd Hs Hkr Hh HPb' Hreq HR1 AR1 HR2 AR2 PR2
              HSide HsatT LR1 ER2)
    as (P2 & T2 & R2x & s0x & D0x & n1x & S2 & Erx & Pk0 & Hc & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & HRR & HTr).
  rewrite Er in Erx. injection Erx as <- <- <- <- <- <-.
  subst P' T' n1.
  destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ Er) as (D0r & Err & ED0).
  destruct (rewrite_rowD_sound _ _ _ _ _ _ _ _ _ _ _ _ Er ER2) as (Hs0 & EvP' & EvT' & EvR2' & _ & _).
  destruct (rewrite_rowD_cases _ _ _ _ _ _ _ _ _ _ _ _ Er) as (W1 & W2 & _).
  assert (Hs0p : apT s0 (typ_Var p) = typ_Var p) by (rewrite Es0; reflexivity).
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EvP & EvTT & EvR1').
  destruct (PkgF_basic DT _ _ _ _ _ _ _ Pk0) as (Hd0 & Hss0 & Hk0).
  assert (Hraw : raw l R2 = nil).
  { destruct (raw l R2) as [|e es] eqn:Ew; [ reflexivity | ]. exfalso.
    pose proof (rewrite_row_raw_found _ _ _ _ _ _ _ _ _ _ _ Err ltac:(rewrite Ew; discriminate)) as C. clear -C. lia. }
  (* the presence call *)
  assert (HS2p : teqD DT (sT Sg p) (sT S2 p)).
  { destruct Pk0 as (((_ & _ & _ & _ & Kx & _) & _) & _). destruct (Kx p (proj1 AP p ltac:(cbn [ftv_typ]; clear; fsetdec)))
      as (_ & _ & _ & K). rewrite Es0 in K. exact K. }
  assert (HS2a : sT S2 (ea n) = typ_Bool).
  { destruct Hc as [[Hb _]|Hb]; [ exact (teq_Bool_inv _ (teq_sym _ _ Hb)) | exact (is_abs_is_Bool _ Hb) ]. }
  assert (HS2pB : sT S2 p = typ_Bool).
  { apply (teqD_Bool_inv DT). rewrite <- HPb at 1. exact HS2p. }
  assert (hA : teqD DT (sT S2 p) (sT S2 (ea n))) by (rewrite HS2pB, HS2a; apply teqD_refl).
  assert (Opn : old n p) by (apply (proj1 AP); cbn [ftv_typ]; clear; fsetdec).
  assert (Op : old (n + 3) p) by exact (old_le n (n + 3) p ltac:(lia) Opn).
  assert (Oa : old (n + 3) (ea n)) by (apply old_ea; lia).
  destruct (vv_callF DT E Sd Sr Hub D0 S2 p (ea n) (n + 3) Hd0 Hss0 Hk0 Op Oa hA) as (sp & D1 & n2 & S3 & EA & KA & _).
  destruct EA as (f0 & EA). pose proof (EA (S f0) (le_S _ _ (le_n _))) as EP1.
  pose proof (unify_vv _ _ _ _ _ _ _ _ EP1) as ED1. subst D1.
  pose proof (unify_vv_n _ _ _ _ _ _ _ _ EP1) as En2. subst n2.
  destruct (proj1 (unify_tD_sound (S f0)) _ _ _ _ _ _ _ EP1 Hd0 EvP EvP') as (Hsp & Hteq & _).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KA) as (Hd1 & Hs1 & Hk1).
  assert (Hnf : forall q0, typ_Var (ea n) = typ_Var q0 -> sT sp q0 <> typ_Float).
  { intros q0 Eq0 Hf. injection Eq0 as <-.
    destruct (pkg_next_T DT D0 S2 (n + 3) sp D0 (n + 3) S3 (typ_Var (ea n)) KA I (atT_var DT (n + 3) n ltac:(lia))
                (proj1 (pres_triv DT D0 S2 (typ_Var (ea n)) I (or_intror HS2a)))
                (proj1 (proj2 (pres_triv DT D0 S2 (typ_Var (ea n)) I (or_intror HS2a))))
                (proj2 (proj2 (pres_triv DT D0 S2 (typ_Var (ea n)) I (or_intror HS2a))))) as (_ & _ & _ & _ & _ & c).
    change (apT sp (typ_Var (ea n))) with (sT sp (ea n)) in c. rewrite Hf in c.
    change (apT S2 (typ_Var (ea n))) with (sT S2 (ea n)) in c. rewrite HS2a in c.
    pose proof (teqD_Bool_inv _ _ c) as C. discriminate C. }
  pose proof (pres_call_shape _ _ _ _ _ _ _ _ EP1 (or_intror (ex_intro _ p eq_refl))
                (or_intror (ex_intro _ (ea n) eq_refl)) Hnf) as Sh.
  assert (Ep : exists p', apT sp (typ_Var p) = typ_Var p').
  { change (apT sp (typ_Var p)) with (sT sp p).
    destruct (proj1 (proj2 Sh) p) as [Ev | [_ [(z & _ & Ev) | (_ & [Hu|Hu])]]];
      [ exists p; exact Ev | exists z; exact Ev | discriminate Hu | discriminate Hu ]. }
  destruct Ep as (p' & Ep').
  rewrite Ep' in Hteq. pose proof (teqD_Var_inv _ _ _ Hteq) as HP'.
  destruct (pres_triv DT D0 S2 (typ_Var p) HP0 (or_intror HS2pB)) as (PsP & AfP & LdP).
  destruct (pkg_next_T DT D0 S2 (n + 3) sp D0 (n + 3) S3 (typ_Var p) KA HP0 (atT_mono n (n + 3) _ ltac:(lia) AP)
              PsP AfP LdP) as (_ & _ & _ & _ & _ & c6).
  rewrite Ep' in c6. change (apT S2 (typ_Var p)) with (sT S2 p) in c6.
  assert (HS3 : sT S3 p' = typ_Bool).
  { apply (teqD_Bool_inv DT). rewrite <- HS2pB at 1. exact c6. }
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk0 KA) as K01.
  (* the simulation of the rewrite and the presence call *)
  destruct (rw_presA_sim DT E Sd Sr Hub D Sg l p T R1' R2 n R2' s0 D0r D0 sp S3 p' r ht hr PA GR Err Et Es0 K01 Sh HP'
              HS3 HPb Opn H1 H2 O1) as (ht' & hr' & PA' & Pt1 & _).
  (* the prefix's [Base] and the set it passes on *)
  destruct (row_head_facts _ _ _ _ _ Hh) as (G1 & _).
  set (A := ftv_row R1 `union` ftv_row R2). set (Q := frv_row R1 `union` frv_row R2).
  pose proof (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) as OA.
  pose proof (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) as OQ.
  assert (Hr : r `in` Q) by (unfold Q; pose proof (row_tail_frv R2 r Et); clear -H; fsetdec).
  destruct (Base_sbR n (n + 3) r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) A Q
              ltac:(lia) OA OQ Hr) as (B0 & _ & _ & S03 & _).
  { clear. intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
      try (apply AtomSetFacts.singleton_iff in Hy; subst y); try fsetdec;
      (split; [ apply old_fresh | apply old_ea ]; lia). }
  { clear. intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
      try fsetdec. apply AtomSetFacts.singleton_iff in Hy; subst y. split; [ apply old_fresh | apply old_ea ]; lia. }
  rewrite <- Es0 in B0, S03.
  destruct (Base_apT _ _ _ _ _ (typ_Var p) B0 ltac:(unfold A; clear -G1; fsetdec) ltac:(cbn; clear; fsetdec))
    as (_ & SXp1 & _). rewrite Hs0p in SXp1.
  destruct (OldS_img _ _ _ _ _ B0) as [O1T O1Q].
  assert (Pp : Prog (n + 3) (n + 3) sp (imgT s0 A Q) (imgR s0 A Q)).
  { apply (unify_atoms_progress (S f0) D0 (typ_Var p) (typ_Var (ea n)) (n + 3) sp D0 (n + 3) EP1 Hd0 EvP EvP' (atT_mono n (n + 3) _ ltac:(lia) AP)
             (atT_var DT (n + 3) n ltac:(lia)));
      [ | cbn; clear; fsetdec | exact O1T | exact O1Q ].
    intros y Hy. cbn [ftv_typ] in Hy, SXp1. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ exact (SXp1 y Hy) | ].
    apply S03. clear -Hy. cbn. fsetdec. }
  pose proof (Base_comp_eq _ _ _ _ _ _ _ B0 (proj1 Pp)) as Bpre.
  set (AOf := AOk AO Sg (scomp sp s0) A Q).
  destruct (AOk_step DT E Sd Sr AO D Sg n (scomp sp s0) D0 (n + 3) S3 A Q PA PA' ht ht' hr hr' K01 Pt1 Bpre HAo HAp)
    as (St & HAo1 & HAp1 & Hy & Hq).
  destruct (Ao_ap DT AO AOf Sg n (scomp sp s0) D0 (n + 3) S3 (PkgF_PkgD DT _ _ _ _ _ _ _ K01) Hy Hq) as [_ ApR].
  destruct AoR1 as (_ & _ & AoR1').
  pose proof (ApR R1' HR1' AR1' AoR1') as AoRa. rewrite <- apR_comp in AoRa.
  pose proof (ApR R2 HR2 AR2 AoR2) as AoR2a. rewrite <- apR_comp in AoR2a.
  destruct (Ao_rw_gen DT AOf S3 l _ D R2 n _ _ R2' s0 D0r (n + 3) Err sp AoR2a) as [[AoR2'a _] _].
  (* the field call *)
  assert (N1 : ~ old n (ea (S n))) by (intros H; exact (H (S n) (le_S _ _ (le_n _)) eq_refl)).
  assert (Fa : apT sp (typ_Var (ea (S n))) = typ_Var (ea (S n))).
  { change (apT sp (typ_Var (ea (S n)))) with (sT sp (ea (S n))).
    destruct (proj1 (proj2 Sh) (ea (S n))) as [Ev | [[Hi|Hi] _]]; [ exact Ev | | ].
    - injection Hi as C. exfalso. apply N1. rewrite <- C. exact Opn.
    - injection Hi as C. apply ea_inj in C. lia. }
  destruct (rw_ldafFD DT l (side_av R1) D Sg S2 s0 D0 n (n + 3) Pk0 R2 _ _ R2' D0r Err HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  destruct (pkg_next_T DT D Sg n _ D0 (n + 3) S3 T K01 HTf AT PT FT LT) as (b1 & b2 & b3 & b4 & b5 & b6).
  rewrite <- apT_comp in b1, b2, b3, b4, b5, b6.
  destruct (pkg_next_T DT D0 S2 (n + 3) sp D0 (n + 3) S3 _ KA F3 F4 F5 AfT' LdT') as (c1 & c2 & c3 & c4 & c5 & c6').
  rewrite Fa in c1, c2, c3, c4, c5, c6'.
  assert (hB : teqD DT (apT S3 (apT sp (apT s0 T))) (apT S3 (typ_Var (ea (S n))))).
  { eapply teqD_trans; [ apply teqD_sym; exact b6 | ]. rewrite <- (HTr Hraw). exact c6'. }
  assert (EvX : EvT (apT sp (apT s0 T))) by exact (EvT_ap sp _ Hsp (EvT_ap s0 T Hs0 EvTT)).
  destruct (front_sim E DT Sd Sr ht hr D Sg PA GR R1 l (typ_Var p) T R1' Hh eq_refl H1 O1)
    as (HT & OT & HR1s & OR1s).
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [A1T A1R].
  destruct (A1T T _ HT OT AT) as [HTa OTa]. rewrite <- apT_comp in HTa, OTa.
  destruct (A1R R2 _ H2 O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
  assert (Haq : is_abs (apT sp (typ_Var (ea n))) = false) by (rewrite HP'; reflexivity).
  destruct (hsim_rm E DT Sd Sr ht' hr' D0 S3 Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Err Haq HB) as (_ & _ & HTb & HR2s).
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp Err eq_refl OB) as (_ & OTb & OR2s).
  rewrite Fa in HTb, OTb.
  (* FieldClass: the rewrite onto the fresh tail, then the join of [p] with [ea n] *)
  destruct (fc_head D Cf R1 l (typ_Var p) T R1' Hh Fc1) as (FcP & FcTT & FcR1').
  assert (Jn : JoinAt sp p (ea n) p') by exact (pshape_join p (ea n) sp p' Sh (eq_trans Ep' (eq_sym HP')) HP').
  destruct (ptw_facts E DT Sd Sr D Sg n (scomp sp s0) D0 (n + 3) S3 PA PA' ht ht' hr hr' K01 Pt1) as (Fp & Fx & Fq).
  assert (Hs0T : forall y, sT s0 y = typ_Var y) by (intros y; rewrite Es0; reflexivity).
  assert (Fp' : forall b, old n b -> PA b -> presok PA' (sT sp b)).
  { intros b Ob Pb. pose proof (proj1 (Fp b Ob Pb)) as H. change (presok PA' (apT sp (sT s0 b))) in H.
    rewrite Hs0T in H. exact H. }
  assert (Fx' : forall x, old n x -> ~ PA x -> Pos PA' (sT sp x)).
  { intros x Ox Px. pose proof (proj1 (Fx x Ox Px)) as H. change (Pos PA' (apT sp (sT s0 x))) in H.
    rewrite Hs0T in H. exact H. }
  assert (Or : old n r) by (apply (proj2 AR2); exact (row_tail_frv R2 r Et)).
  assert (Er0 : sR (scomp sp s0) r = row_Maybe l (sT sp (ea n)) (sT sp (ea (S n))) (sR sp (ea (n + 2)))).
  { change (apR sp (apR s0 (row_Var r)) = row_Maybe l (sT sp (ea n)) (sT sp (ea (S n))) (sR sp (ea (n + 2)))).
    rewrite Es0, apR_sbR_self, apR_Maybe. reflexivity. }
  pose proof (proj1 (Fq r Or)) as Pr. rewrite Er0 in Pr. destruct Pr as (Pe & Pa & _).
  assert (N1' : ~ old n (ea n)) by exact (old_fresh n n (le_n _)).
  assert (N3 : ea n <> ea (S n)) by (intros C0; apply ea_inj in C0; lia).
  assert (O1' : old (n + 3) (ea (S n))) by (apply old_ea; lia).
  assert (O3 : old (n + 3) (ea (n + 2))) by (apply old_ea; lia).
  assert (Oup : forall y, old n y -> old (n + 3) y) by (intros y; apply old_le; lia).
  assert (Rk0 : rkres D D0 (sR s0)) by (destruct Pk0 as ((_ & _ & Rk & _) & _); exact Rk).
  destruct (pkg_next_T DT D Sg n s0 D0 (n + 3) S2 T Pk0 HTf AT PT FT LT) as (d1 & _ & d3 & _ & d5 & _).
  rewrite Es0 in Rk0, d1, d3, d5.
  destruct (fc_join_fresh D D0 Cf S2 PA PA' n (n + 3) l r (ea n) (ea (S n)) (ea (n + 2)) sp p p' T
              N1' N1 N3 Oa O1' O3 Oup Jn (front_pos _ _ _ R1 l (typ_Var p) T R1' Hh O1) Opn Rk0 Fp' Fx' Pe Pa AT OT FcTT (FcP p eq_refl) d1 d3 d5 F5 LdT')
    as (C1 & K & J1 & J2 & Jc).
  rewrite <- Es0 in J1, Jc. rewrite Fa in Jc.
  set (Cj := joinC sp C1 p' K) in *.
  destruct (vl_fnf DT E Sd Sr Hub D0 S3 (apT sp (apT s0 T)) (ea (S n)) (n + 3) ht' hr' PA' (gfld GR l) VL Hd1 Hs1 Hk1
              b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 EvX (EvT_ea (S n)) hB (conj HTa (conj HTb (conj OTa OTb))))
    as (s1 & D2 & n3 & S4 & ht2 & hr2 & PA2 & EB & KB & Pt2).
  destruct (stable_okS_T D0 _ _ (n + 3) s1 D2 n3 EB Hd1 (EvT_nfT _ _ EvX) (EvT_nfT _ _ (EvT_ea (S n)))) as (Hs1' & _).
  pose proof EB as (fb & EBf).
  pose proof (fc_vleaf fb D0 (apT sp (apT s0 T)) (ea (S n)) (n + 3) s1 D2 n3 Cj PA' (EBf fb (le_n _)) Hd1 EvX (EvT_ea (S n))
                O1' b1 OTa OTb J1) as Fl1.
  pose proof (FcLeaf_W PA' Cj s1 D2 (n + 3) Fl1) as Wf.
  assert (Rk1 : rkres D0 D2 (sR s1)) by (destruct KB as ((_ & _ & Rk & _) & _); exact Rk).
  assert (Kr1 : kres D0 D2 (sT s1)) by (destruct KB as ((_ & Kr & _ & _) & _); exact Kr).
  assert (Meet1 : teqD D2 (apT s1 (nfT D0 (apT sp (apT s0 T)))) (apT s1 (nfT D0 (typ_Var (ea (S n))))))
    by exact (proj1 (proj2 (proj1 (unify_tD_sound fb) _ _ _ _ _ _ _ (EBf fb (le_n _)) Hd1 (EvT_nfT _ _ EvX) (EvT_nfT _ _ (EvT_ea (S n)))))).
  pose proof (Jc s1 D2 _ Rk1 Meet1 Wf) as Wc1.
  assert (RkU : rkres D D0 (sR (scomp sp s0))) by (destruct K01 as ((_ & _ & Rk & _) & _); exact Rk).
  pose proof (proj2 (FcT_ap D D2 Cf _ _ PA n (rkres_comp D D0 D2 _ s1 RkU Kr1 Rk1) Wc1)) as FaR.
  assert (FcA1 : FcR D2 (fun b => apT s1 (Cj b)) (apR s1 (apR sp (apR s0 R1')))).
  { pose proof (FaR R1' OR1s AR1' FcR1') as H. rewrite <- !apR_comp in H. exact H. }
  assert (FcA2 : FcR D2 (fun b => apT s1 (Cj b)) (apR s1 (apR sp R2'))).
  { pose proof (FaR R2 O2 AR2 Fc2) as H.
    assert (E3 : apR (scomp s1 (scomp sp s0)) R2 = apR (scomp s1 sp) (apR s0 R2)).
    { rewrite apR_comp. apply apR_sext; intros x; [ exact (eq_sym (scomp_assocT s1 sp s0 x)) | exact (eq_sym (scomp_assocR s1 sp s0 x)) ]. }
    rewrite E3 in H. pose proof (fc_rw_gen D2 _ l _ D R2 n _ _ R2' s0 D0r (n + 3) Err (scomp s1 sp) H) as H'.
    rewrite <- apR_comp in H'. exact H'. }
  assert (Bl1 : Base (n + 3) n3 s1 (ftv_typ (apT sp (apT s0 T)) `union` ftv_typ (typ_Var (ea (S n))))
                              (frv_typ (apT sp (apT s0 T)) `union` frv_typ (typ_Var (ea (S n))))).
  { refine (proj1 (unify_atoms_progress_nf _ D0 _ _ (n + 3) s1 D2 n3 (EBf fb (le_n _)) Hd1 EvX (EvT_ea (S n)) b2 c2 _ _ _ _ _ _));
      [ intros z Hz; exact Hz | intros z Hz; exact Hz
      | intros x Hx; apply AtomSetImpl.union_1 in Hx as [Hx|Hx]; [ exact (proj1 b2 x Hx) | exact (proj1 c2 x Hx) ]
      | intros x Hx; apply AtomSetImpl.union_1 in Hx as [Hx|Hx]; [ exact (proj2 b2 x Hx) | exact (proj2 c2 x Hx) ] ]. }
  (* the rests *)
  destruct (pkg_next_R DT D Sg n _ D0 (n + 3) S3 R1' K01 HR1' AR1' PR1' FR1' LR1') as (e1 & e2 & e3 & e4 & e5 & e6).
  rewrite <- apR_comp in e1, e2, e3, e4, e5, e6.
  destruct (pkg_next_R DT D0 S2 (n + 3) sp D0 (n + 3) S3 R2' KA F6 F7 F8 AfR2' LdR2') as (e1' & e2' & e3' & e4' & e5' & e6').
  assert (HE3 : reqD DT (apR S3 (apR sp (apR s0 R1'))) (apR S3 (apR sp R2'))).
  { eapply reqD_trans; [ apply reqD_sym; exact e6 | ]. eapply reqD_trans; [ apply reqD_sym; exact HRR | exact e6' ]. }
  assert (Hnu : nuR (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) <= v).
  { destruct (Stable_and _ _ (ex_intro _ f0 EA) EB) as (f1 & EAB). destruct (EAB f1 (le_n _)) as (EA1 & EB1).
    eapply Nat.le_trans; [ | exact Hv ].
    exact (atoms_N f1 D R1 R2 n l (typ_Var p) T R1' (typ_Var (ea n)) (typ_Var (ea (S n))) R2' s0 D0 (n + 3)
             sp D0 (n + 3) s1 D2 n3 r Hh Hd ER1 ER2 AR1 AR2 Er ltac:(rewrite Hs0p; exact EA1) Et Es0
             eq_refl eq_refl eq_refl W1 W2 ltac:(rewrite Fa; exact EB1) D2). }
  destruct (A1R R1' _ HR1s OR1s AR1') as [HRa ORa]. rewrite <- apR_comp in HRa, ORa.
  assert (Rows : forall q, exists q', sR s1 q = row_Var q').
  { refine (field_var_rows fb D0 _ (ea (S n)) (n + 3) s1 D2 n3 (EBf fb (le_n _)) _ (proj1 (at_nf _ D0) _ b2)).
    apply old_ea. lia. }
  assert (Hb : Below3 (nuR (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))))
                 (rsz (apR S3 (apR sp (apR s0 R1'))))
                 (rlen (nfR D2 (apR s1 (apR sp (apR s0 R1')))) + rlen (nfR D2 (apR s1 (apR sp R2')))) v m k).
  { apply (Below3_le _ _ _ _ _ _ Hnu). rewrite <- (reqD_rsz _ _ _ e6).
    assert (HmR : rsz (apR Sg R1') <= m).
    { subst R1. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. rewrite HPb' in Hm. cbn [is_abs] in Hm. exact Hm. }
    assert (Rt1 : forall X, (forall t, row_tail X = Some t -> exists q, sR s1 t = row_Var q))
      by (intros X t _; exact (Rows t)).
    pose proof (rlen_nfR_le D2 (apR s1 (apR sp (apR s0 R1')))) as A1.
    pose proof (rlen_nfR_le D2 (apR s1 (apR sp R2'))) as A2.
    rewrite (rlen_apR_tl s1 _ (Rt1 _)), (rlen_apR_fix sp _ (proj1 Sh)) in A1.
    rewrite (rlen_apR_tl s1 _ (Rt1 _)), (rlen_apR_fix sp _ (proj1 Sh)) in A2.
    rewrite (rlen_apR_tl s0 R1') in A1.
    2:{ intros t Ht. exists t. rewrite Es0. cbn [sR sbR]. destruct (Atom.eq_dec t r) as [->|_]; [ | reflexivity ].
        exfalso. apply Hav. unfold side_av. subst R1. cbn [row_tail]. rewrite Ht. cbv iota. clear. fsetdec. }
    pose proof (rewrite_row_rlen_le _ _ _ _ _ _ _ _ _ _ _ Err) as A3.
    subst R1. cbn [rlen] in Hk.
    destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne]; [ right; split; [ lia | lia ] | left; lia ]. }
  destruct (rest_afterA DT E Sd Sr Hub v m k IHA AOf D0 S3 (n + 3) PA' ht' hr' (grest GR l) (apR sp (apR s0 R1')) (apR sp R2')
              S3 s1 D2 n3 S4 ht2 hr2 PA2 _ _ Cj _ HAo1 HAp1 (ReOk_refl DT AOf D0 S3 Hk1) KB Pt2 Bl1 Hs1'
              e1 e1' e2 e2' e3 e3' e4 e4' e5 e5'
              (EvR_ap sp _ Hsp (EvR_ap s0 _ Hs0 EvR1')) (EvR_ap sp _ Hsp EvR2') AoRa AoR2'a
              HRa HR2s ORa OR2s HE3 Hb Wf FcA1 FcA2)
    as (Sg4 & s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & Ro4 & EC & KC & Pt3 & (C3 & W3 & Rk2)).
  assert (Rk12 : rkres D0 D3 (sR (scomp s2 s1))) by (destruct KC as ((_ & _ & Rk & _) & _); exact Rk).
  assert (Meet2 : teqD D3 (apT (scomp s2 s1) (nfT D0 (apT sp (apT s0 T)))) (apT (scomp s2 s1) (nfT D0 (typ_Var (ea (S n)))))).
  { rewrite <- !apT_comp. exact (teqD_ap D2 D3 (sT s2) (sR s2) _ _ Rk2 Meet1). }
  pose proof (Jc _ D3 C3 Rk12 Meet2 W3) as Wall.
  destruct (pull_step DT E Sd Sr Hub D Sg n (scomp sp s0) D0 (n + 3) S3 AO AOf PA PA' PA3 ht ht' ht3 hr hr' hr3 Sg4 _ D3 n4 S5
              Hkr K01 Pt1 St HAp HAp1 Ro4 KC Pt3) as (Sg5 & Ro5 & Pk5 & Pt5).
  exists Sg5, (scomp s2 (scomp s1 (scomp sp s0))), D3, n4, S5, ht3, hr3, PA3.
  refine (conj Ro5 (conj _ (conj _ (conj _ (ex_intro _ C3 (FcStepW_ext _ _ _ _ _ _ _ _ _ Wall)))))).
  4,5: intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
  - eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EA) (Stable_and _ _ EB EC))) ].
    intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb' & Hcc).
    exact (unify_rD_rw f D R1 R2 n l (typ_Var p) T R1' (typ_Var (ea n)) (typ_Var (ea (S n))) R2' s0 _ (n + 3) sp _ (n + 3)
             s1 D2 n3 s2 D3 n4 Hh eq_refl Hn1 Hn2 Er ltac:(rewrite Hs0p; exact Ha) ltac:(rewrite Fa; exact Hb') Hcc).
  - refine (PkgF_ext DT _ _ _ _ _ _ _ _ _ _ Pk5); intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
  - refine (Ptw_ext DT E Sd Sr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt5); intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
Qed.

(* The found case when the two fields agree under [Sg].  The prefix is the presence call,
   which joins the two presence variables after the rewrite records that [R2'] lacks [l].
   The field call is an induction call at the set the prefix passes on, less the atoms
   live in the two fields ([AOfld]): the front is absent, so [AoR] says nothing of its
   field, which may hold atoms of [AO] live.  [rest_afterA] makes the rest call; it is below the triple by its atoms, or,
   when they stay as many, because the presence and field calls only rename the rows'
   atoms ([nuR_prog_ren]), which keeps their lengths ([rlen_apR_ren]). *)
Lemma fs_agreeA : forall v m k, TRISA DT E Sd Sr v m k ->
  forall AO (D : denv) Sg l p T R1' R2 n q T' R2' ht hr PA GR Cf,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg (row_Maybe l (typ_Var p) T R1') -> AoR DT AO Sg R2 ->
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_row l (side_av (row_Maybe l (typ_Var p) T R1')) D R2 n = Some (typ_Var q, T', R2', sid, D, n) ->
  raw l R2 <> nil -> FcR D Cf (row_Maybe l (typ_Var p) T R1') -> FcR D Cf R2 ->
  teqD DT (apT Sg T) (apT Sg T') ->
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
  exists Sg' s D' n' S2 ht' hr' PA', ReOk DT AO D Sg Sg' /\
    Stable (fun f => unify_rD f D (row_Maybe l (typ_Var p) T R1') R2 n = Some (s, D', n')) /\
    PkgF DT D Sg' n s D' n' S2 /\ Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg' s D' S2 /\ FcStep PA n Cf s D'.
Proof.
  intros v m k IHA AO D Sg l p T R1' R2 n q T' R2' ht hr PA GR Cf HAo HAp AoR1 AoR2 Hn2 HPb Er Hraw HF1 HF2 HTT
    Hm Hk Hv Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2).
  set (R1 := row_Maybe l (typ_Var p) T R1') in *.
  assert (Hh : row_head R1 = Some (l, typ_Var p, T, R1')) by reflexivity.
  assert (Hn1 : forall r, R1 <> row_Var r) by (intros r C; discriminate C).
  assert (HPb' : apT Sg (typ_Var p) = typ_Bool) by exact HPb.
  destruct (rewrite_row_sound _ _ _ _ _ _ _ _ _ _ _ Er ER2) as (_ & EvP' & EvT' & EvR2' & _ & _).
  destruct (EvR_maybe_inv _ _ _ _ ER1) as (EvP & EvTT & EvR1').
  pose proof HR1 as HR1c. destruct HR1c as [HP0 [HTf HR1']].
  destruct (atR_maybe_inv DT _ _ _ _ _ AR1) as [AP [AT AR1']].
  pose proof PR1 as PR1c. destruct PR1c as [PP [PT PR1']].
  pose proof FR1 as FR1c. destruct FR1c as [FP [FT FR1']].
  pose proof LR1 as LR1c. destruct LR1c as [Lab [LT LR1']].
  assert (HsatT : sat DT k_Eq (apT Sg T)) by (apply FP; rewrite HPb'; reflexivity).
  destruct (found_abs DT D Sg R1 R2 l (typ_Var p) T R1' n (typ_Var q) T' R2' Hd Hs Hkr Hh HPb' Hreq HR2 AR2 PR2
              HsatT Hraw Er) as (HqB & HE).
  change (sT Sg q = typ_Bool) in HqB.
  destruct (rw_factsD DT l (side_av R1) Sg Sg sid D n n (PkgD_id DT Sg D n Hd (DsrtA_DrowW _ _ Hs) Hkr)
              R2 D (typ_Var q) T' R2' (proj1 Hs) Er HR2 AR2 PR2)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  pose proof (PkgF_id DT Sg D n Hd Hs Hkr) as K0.
  destruct (rw_ldafF DT l (side_av R1) D Sg Sg sid D n n K0 R2 (typ_Var q) T' R2' Er HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  (* the rewrite records that [R2'] lacks [l], since [R1'] does *)
  assert (Habp : is_abs (apT Sg (typ_Var p)) = true) by (rewrite HPb'; reflexivity).
  assert (Habq : is_abs (apT Sg (typ_Var q)) = true) by (change (is_abs (sT Sg q) = true); rewrite HqB; reflexivity).
  pose proof (rw_found_lacks _ _ _ _ _ _ _ _ _ _ _ Sg Er Hraw LR2 Habq) as LkR2.
  assert (ErD : rewrite_rowD l (side_av R1) D R1' R2 n = Some (typ_Var q, T', R2', sid, lack_tail D n l R2', n)).
  { unfold rewrite_rowD. rewrite Er. unfold lack_rest. rewrite apR_id, (Lab Habp). reflexivity. }
  pose proof (lack_pkg DT D Sg n l R2' Hd Hs Hkr (rlacksD_ap D DT (sT Sg) (sR Sg) l R2' (proj2 Hkr) LkR2)) as LP0.
  set (Dz := lack_tail D n l R2') in *.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ LP0) as (Hdz & Hsz0 & Hkz).
  assert (Hlk : forall r m0, rk_lacks (drk D r) m0 = true -> rk_lacks (drk Dz r) m0 = true)
    by (intros r m0 Hm0; exact (lack_tail_lacks D n l _ r m0 Hm0)).
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D Dz Sg Hlk) _ _ H1) as H1z.
  pose proof (proj2 (hsim_lacks E DT Sd Sr ht hr D Dz Sg Hlk) _ _ H2) as H2z.
  pose proof (proj1 (ld_lack_mono D n l R2' Sg) _ LT) as LTz.
  pose proof (proj1 (ld_lack_mono D n l R2' Sg) _ LdT') as LdTz'.
  pose proof (ldR_lack_mono D n l R2' Sg _ LR1') as LR1z'.
  pose proof (ldR_lack_mono D n l R2' Sg _ LdR2') as LdR2z'.
  pose proof (PkgF_id DT Sg Dz n Hdz Hsz0 Hkz) as K0z.
  (* the presence call *)
  assert (hA : teqD DT (sT Sg p) (sT Sg q)) by (rewrite HPb, HqB; apply teqD_refl).
  assert (Op : old n p) by (apply (proj1 AP); cbn [ftv_typ]; clear; fsetdec).
  assert (Oq : old n q) by (apply (proj1 F2); cbn [ftv_typ]; clear; fsetdec).
  destruct (vv_callF DT E Sd Sr Hub Dz Sg p q n Hdz Hsz0 Hkz Op Oq hA) as (sp & D1 & n2 & S3 & EA & KA & _).
  destruct EA as (f0 & EA). pose proof (EA f0 (le_n _)) as EA0.
  pose proof (unify_vv _ _ _ _ _ _ _ _ EA0) as ED1. subst D1.
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KA) as (Hd1 & Hs1 & Hk1).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K0z KA) as K01.
  destruct (proj1 (unify_tD_sound f0) _ _ _ _ _ _ _ EA0 Hdz EvP EvP') as (Hsp & Hteq & _).
  assert (HqB' : apT Sg (typ_Var q) = typ_Bool) by exact HqB.
  destruct (pres_triv DT Dz Sg (typ_Var q) F1 (or_intror HqB')) as (PsQ & AfQ & LdQ).
  destruct (pkg_next_T DT Dz Sg n sp Dz n2 S3 (typ_Var q) KA F1 F2 PsQ AfQ LdQ) as (_ & _ & _ & _ & _ & cq).
  rewrite HqB' in cq.
  assert (Hnf : forall q0, typ_Var q = typ_Var q0 -> sT sp q0 <> typ_Float).
  { intros q0 Eq0 Hf. injection Eq0 as <-. change (apT sp (typ_Var q)) with (sT sp q) in cq. rewrite Hf in cq.
    pose proof (teqD_Bool_inv _ _ cq) as C. unfold apT in C. cbn [ap_typ] in C. discriminate C. }
  pose proof (pres_call_shape _ _ _ _ _ _ _ _ EA0 (or_intror (ex_intro _ p eq_refl))
                (or_intror (ex_intro _ q eq_refl)) Hnf) as Sh.
  assert (Epq : sT sp p = sT sp q /\ exists z, sT sp q = typ_Var z).
  { change (apT sp (typ_Var p)) with (sT sp p) in Hteq. change (apT sp (typ_Var q)) with (sT sp q) in Hteq.
    destruct (proj1 (proj2 Sh) p) as [Ev | [_ [(z & _ & Ev) | (_ & [Hu|Hu])]]]; try discriminate Hu;
      rewrite Ev in Hteq |- *; pose proof (teqD_Var_inv _ _ _ Hteq) as Eq; rewrite Eq;
      (split; [ reflexivity | eexists; reflexivity ]). }
  destruct Epq as (Epq & zq & Ezq).
  (* the simulation after the presence call *)
  destruct (front_pres E DT Sd Sr ht hr Dz Sg Hub R1 l (typ_Var p) T R1' GR Hh eq_refl H1z) as (Gnb & Ghp).
  pose proof (front_pos _ _ _ R1 l (typ_Var p) T R1' Hh O1) as GPos.
  set (G := gpres GR l) in *.
  assert (H2' : hsimR E ht hr Dz DT Sd Sr Sg GR (apR sid (apR sid R2))) by (rewrite !apR_id; exact H2z).
  assert (O2' : PosR PA (apR sid (apR sid R2))) by (rewrite !apR_id; exact O2).
  assert (Has : is_abs (apT sid (typ_Var q)) = false) by (rewrite apT_id; reflexivity).
  destruct (hsim_rm E DT Sd Sr ht hr Dz Sg Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Er Has H2') as (_ & Fhp & FhT & _).
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sid Er eq_refl O2') as (FPos & FTpos & _).
  rewrite apT_id in Fhp, FPos, FhT, FTpos.
  assert (Pt1 : Ptw E DT Sd Sr Dz PA PA ht ht hr hr n Sg (scomp sp sid) Dz S3).
  { refine (Ptw_pres E DT Sd Sr Dz PA PA ht ht hr hr n Sg _ Dz n2 S3 sp (typ_Var p) (typ_Var q) G K01 _ Sh
              (fun _ _ => eq_refl) (fun _ _ => iff_refl _) _ _ _ _).
    - intros y _. reflexivity.
    - intros x _ Hn [Hx|Hx]; injection Hx as <-; [ exact (Hn GPos) | exact (Hn FPos) ].
    - intros y [Hy|Hy]; injection Hy as <-; cbn [hpres presok] in *.
      + exact (conj (proj1 Ghp) GPos).
      + exact (conj (proj1 Fhp) FPos).
    - intros [Hu|Hu]; discriminate Hu.
    - intros q0 _. change (sR (scomp sp sid) q0) with (apR sp (row_Var q0)).
      change (apR sp (row_Var q0)) with (sR sp q0). rewrite (proj1 Sh q0). split; [ | exact I ].
      cbn [hsimR]. intros k0 _. exact (conj (sT_refl _ _) (fun _ => sT_refl _ _)). }
  (* the prefix from [D]: the lack, then the presence call, as one step [sp] *)
  assert (Kp : PkgF DT D Sg n sp Dz n2 S3).
  { refine (PkgF_ext DT _ _ _ _ _ _ _ _ _ _ (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP0 K01)); intros; reflexivity. }
  assert (Ptp : Ptw E DT Sd Sr D PA PA ht ht hr hr n Sg sp Dz S3).
  { refine (Ptw_ext DT E Sd Sr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 (Ptw_id E DT Sd Sr D Dz PA ht hr n Sg) LP0 Pt1 K01)); intros; reflexivity. }
  destruct (front_sim E DT Sd Sr ht hr Dz Sg PA GR R1 l (typ_Var p) T R1' Hh eq_refl H1z O1)
    as (HTs & OTs & HR1s & OR1s).
  (* FieldClass: the join of [p] and [q] *)
  pose proof (pshape_join p q sp zq Sh Epq Ezq) as Jn.
  pose proof (unify_vv_n _ _ _ _ _ _ _ _ EA0) as En2.
  assert (Rkz : rkres D Dz idr) by (destruct LP0 as ((_ & _ & Rk & _) & _); exact Rk).
  pose proof (FcT_mono D Dz Cf Rkz) as [FmT FmR].
  destruct (fc_head D Cf R1 l (typ_Var p) T R1' Hh HF1) as (FcP & FcTT & FcR1').
  destruct (fc_found D Cf l _ D R2 n q T' R2' sid D n Er Hraw HF2) as (CT' & FT').
  destruct (fc_join_arm Dz Cf Sg PA PA n sp p q zq T T' Jn GPos FPos Op Oq
              (fun a Oa Pa => proj2 (proj2 (proj2 Ptp) a Oa Pa)) (fun x Ox Px => proj2 (proj1 Ptp x Ox Px))
              HTf PT LTz OTs (FmT _ FcTT) (teqD_mono D Dz _ _ Rkz (FcP p eq_refl))
              F3 F5 LdTz' FTpos (FmT _ FT') (teqD_mono D Dz _ _ Rkz CT'))
    as (Kj & J1 & J2 & Jc).
  set (Cj := joinC sp Cf zq Kj) in *.
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [A1T A1R].
  destruct (A1T T _ HTs OTs AT) as [HTa OTa]. rewrite <- apT_comp, apT_id in HTa, OTa.
  destruct (A1T T' _ FhT FTpos F4) as [HTa' OTa']. rewrite <- apT_comp, apT_id in HTa', OTa'.
  (* the prefix's [Base] and the set it passes on *)
  destruct (pkg_next_T DT Dz Sg n sp Dz n2 S3 T KA HTf AT PT FT LTz) as (b1 & b2 & b3 & b4 & b5 & b6).
  destruct (pkg_next_T DT Dz Sg n sp Dz n2 S3 T' KA F3 F4 F5 AfT' LdTz') as (c1 & c2 & c3 & c4 & c5 & c6).
  assert (hB : teqD DT (apT S3 (apT sp T)) (apT S3 (apT sp T'))).
  { eapply teqD_trans; [ apply teqD_sym; exact b6 | ]. eapply teqD_trans; [ exact HTT | exact c6 ]. }
  assert (EvB : EvT (apT sp T)) by exact (EvT_ap sp _ Hsp EvTT).
  assert (EvB' : EvT (apT sp T')) by exact (EvT_ap sp _ Hsp EvT').
  pose proof (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) as OA.
  pose proof (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) as OQ.
  destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ Er) as (W1 & W2 & Cs). rewrite apR_id in W1, W2.
  assert (Wq : ftv_typ (typ_Var q) [<=] ftv_row R2 /\ frv_typ (typ_Var q) [<=] frv_row R2 /\
               ftv_typ T' [<=] ftv_row R2 /\ frv_typ T' [<=] frv_row R2).
  { destruct Cs as [(_ & _ & _ & W3 & W4 & W5 & W6)|[(_ & _ & En & _)|[(r & _ & _ & _ & _ & _ & _ & _ & En)|(r & _ & _ & _ & _ & _ & _ & En)]]];
      [ exact (conj W3 (conj W4 (conj W5 W6))) | exfalso; clear -En; lia | exfalso; clear -En; lia | exfalso; clear -En; lia ]. }
  destruct Wq as (Wq1 & Wq2 & Wq3 & Wq4).
  destruct (row_head_facts _ _ _ _ _ Hh) as (G1 & G2 & G3 & G4 & G5 & G6 & _ & _).
  set (A := ftv_row R1 `union` ftv_row R2). set (Q := frv_row R1 `union` frv_row R2).
  assert (Pp : Prog n n2 sp A Q).
  { apply (unify_atoms_progress f0 Dz (typ_Var p) (typ_Var q) n sp Dz n2 EA0 Hdz EvP EvP' AP F2);
      [ unfold A; clear -G1 Wq1; fsetdec | unfold Q; clear -G2 Wq2; fsetdec | exact OA | exact OQ ]. }
  set (AOf := AOk AO Sg sp A Q).
  destruct (AOk_step DT E Sd Sr AO D Sg n sp Dz n2 S3 A Q PA PA ht ht hr hr Kp Ptp (proj1 Pp) HAo HAp)
    as (St & HAo1 & HAp1 & Hy0 & Hq0).
  destruct (Ao_ap DT AO AOf Sg n sp Dz n2 S3 (PkgF_PkgD DT _ _ _ _ _ _ _ Kp) Hy0 Hq0) as [_ ApR].
  destruct AoR1 as (_ & _ & AoR1').
  pose proof (ApR R1' HR1' AR1' AoR1') as AoRa.
  pose proof (ApR R2 HR2 AR2 AoR2) as AoR2a.
  assert (AoR2b : AoR DT AOf S3 (apR sp (apR sid R2))) by (rewrite apR_id; exact AoR2a).
  destruct (Ao_rw_gen DT AOf S3 l _ D R2 n _ _ R2' sid D n Er sp AoR2b) as [[AoR2'a _] _].
  set (AOg := AOfld DT S3 AOf (apT sp T) (apT sp T')).
  destruct (AOfld_Ao DT S3 AOf (apT sp T) (apT sp T')) as (Sgf & AoFT & AoFT').
  assert (HAog : forall x, x `in` AOg -> old n2 x) by (intros x Hx; exact (HAo1 x (Sgf x Hx))).
  assert (HApg : forall x, x `in` AOg -> ~ PA x) by (intros x Hx; exact (HAp1 x (Sgf x Hx))).
  (* the field call *)
  assert (I5 : ftv_typ T `union` ftv_typ T' [<=] A) by (unfold A; clear -G3 Wq3; fsetdec).
  assert (I6 : frv_typ T `union` frv_typ T' [<=] Q) by (unfold Q; clear -G4 Wq4; fsetdec).
  assert (NuT : nuT (nfT Dz (apT sp T)) (nfT Dz (apT sp T')) < nuR R1 R2).
  { destruct (Atom.eq_dec p q) as [<-|Hne].
    - assert (Esp : sp = sid).
      { destruct f0 as [|f0]; [ discriminate EA0 | ]. cbn [unify_tD] in EA0.
        destruct (Atom.eq_dec p p) as [_|C]; [ injection EA0 as Es _; exact (eq_sym Es) | contradiction ]. }
      subst sp. rewrite !apT_id.
      assert (Hout : p `notin` ftv_typ (nfT Dz T) `union` ftv_typ (nfT Dz T')).
      { destruct HF1 as (HFp & HFT & _).
        destruct (fc_found D Cf l _ D R2 n p T' R2' sid D n Er Hraw HF2) as (HFq & HFT').
        pose proof (fc_out D Dz Cf Sg PA p T GPos (HFp p eq_refl) HTf PT LTz OTs HFT) as N1.
        pose proof (fc_out D Dz Cf Sg PA p T' GPos HFq F3 F5 LdTz' FTpos HFT') as N2.
        clear -N1 N2. fsetdec. }
      pose proof (proj1 (nf_ftv_sub Dz) T) as M1. pose proof (proj1 (nf_ftv_sub Dz) T') as M2.
      pose proof (proj1 (nf_frv_sub Dz) T) as M3. pose proof (proj1 (nf_frv_sub Dz) T') as M4.
      assert (I5' : ftv_typ (nfT Dz T) `union` ftv_typ (nfT Dz T') [<=] ftv_row R1 `union` ftv_row R2)
        by (clear -I5 M1 M2; unfold A in I5; fsetdec).
      assert (I6' : frv_typ (nfT Dz T) `union` frv_typ (nfT Dz T') [<=] frv_row R1 `union` frv_row R2)
        by (clear -I6 M3 M4; unfold Q in I6; fsetdec).
      assert (Hp : p `in` ftv_row R1 `union` ftv_row R2) by (clear -G1; cbn [ftv_typ] in G1; fsetdec).
      pose proof (AtomSetProperties.subset_cardinal_lt I5' Hp Hout) as Lt.
      pose proof (AtomSetProperties.subset_cardinal I6') as Le.
      unfold nuT, nuR, nu. lia.
    - eapply Nat.le_lt_trans; [ apply nuT_nf | ].
      apply (nuT_prog_lt n n2 sp R1 R2 T T' Pp); [ | exact I5 | exact I6 ].
      apply (not_RenInj_eq sp p q _ _ Hne); [ clear -G1; cbn [ftv_typ] in G1; fsetdec
                                             | clear -Wq1; cbn [ftv_typ] in Wq1; fsetdec | exact Epq ]. }
  destruct (trisA_fnf DT E Sd Sr Hub v m k IHA AOg Dz S3 (apT sp T) (apT sp T') n2 ht hr PA (gfld GR l) Cj
              ltac:(unfold Below3; left; clear -NuT Hv; lia) HAog HApg AoFT AoFT'
              Hd1 Hs1 Hk1 b1 c1 b2 c2 b3 c3 b4 c4 b5 c5 EvB EvB' hB (conj HTa (conj HTa' (conj OTa OTa'))) J1 J2)
    as (Sg3 & s1 & D2 & n3 & S4 & ht2 & hr2 & PA2 & Ro3 & EB & KBF & Pt2 & (C2 & Wf)).
  destruct (stable_okS_T Dz _ _ n2 s1 D2 n3 EB Hd1 (EvT_nfT _ _ EvB) (EvT_nfT _ _ EvB')) as (Hs1' & _).
  (* the rests *)
  destruct (pkg_next_R DT Dz Sg n sp Dz n2 S3 R1' KA HR1' AR1' PR1' FR1' LR1z') as (e1 & e2 & e3 & e4 & e5 & e6).
  destruct (pkg_next_R DT Dz Sg n sp Dz n2 S3 R2' KA F6 F7 F8 AfR2' LdR2z') as (e1' & e2' & e3' & e4' & e5' & e6').
  assert (HE3 : reqD DT (apR S3 (apR sp R1')) (apR S3 (apR sp R2'))).
  { eapply reqD_trans; [ apply reqD_sym; exact e6 | ]. eapply reqD_trans; [ exact HE | exact e6' ]. }
  destruct (sound_t _ _ _ _ _ _ _ _ EA0 Hdz EvP EvP') as (_ & Hd0' & _).
  destruct (Base_apT _ _ _ _ _ T (proj1 Pp) ltac:(clear -I5; fsetdec) ltac:(clear -I6; fsetdec)) as (AX1 & S1 & S2).
  destruct (Base_apT _ _ _ _ _ T' (proj1 Pp) ltac:(clear -I5; fsetdec) ltac:(clear -I6; fsetdec)) as (AX2 & S1' & S2').
  destruct (OldS_img _ _ _ _ _ (proj1 Pp)) as (Oi1 & Oi2).
  destruct EB as (f1 & EB). pose proof (EB (Nat.max f0 f1) (Nat.le_max_r _ _)) as EB0.
  assert (Rk1 : rkres Dz D2 (sR s1)) by (destruct KBF as ((_ & _ & Rk & _) & _); exact Rk).
  assert (Meet1 : teqD D2 (apT s1 (nfT Dz (apT sp T))) (apT s1 (nfT Dz (apT sp T'))))
    by exact (proj1 (proj2 (proj1 (unify_tD_sound _) _ _ _ _ _ _ _ EB0 Hd1 (EvT_nfT _ _ EvB) (EvT_nfT _ _ EvB')))).
  pose proof Wf as Wf'. rewrite En2 in Wf'.
  pose proof (Jc s1 D2 C2 Rk1 Meet1 Wf') as Wc1.
  assert (RkC : rkres Dz D2 (sR (scomp s1 sp))).
  { intros q0. change (rkok D2 (drk Dz q0) (apR s1 (sR sp q0))). rewrite (proj1 Sh q0). exact (Rk1 q0). }
  pose proof (proj2 (FcT_ap Dz D2 Cf C2 _ PA n RkC Wc1)) as FaR.
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sid Er eq_refl O2') as (_ & _ & OR2i). rewrite apR_id in OR2i.
  assert (FcA1 : FcR D2 C2 (apR s1 (apR sp R1'))).
  { pose proof (FaR R1' OR1s AR1' (FmR _ FcR1')) as H. rewrite <- apR_comp in H. exact H. }
  assert (FcA2 : FcR D2 C2 (apR s1 (apR sp R2'))).
  { pose proof (FaR R2' OR2i F7 (FmR _ (fc_rw_rest D Cf l _ D R2 n _ _ R2' D n Er Hraw HF2))) as H.
    rewrite <- apR_comp in H. exact H. }
  assert (P1 : Prog n2 n3 s1 (imgT sp A Q) (imgR sp A Q)).
  { apply (unify_atoms_progress_nf _ Dz (apT sp T) (apT sp T') n2 s1 D2 n3 EB0 Hd0' EvB EvB' AX1 AX2);
      [ clear -S1 S1'; fsetdec | clear -S2 S2'; fsetdec | exact Oi1 | exact Oi2 ]. }
  pose proof (Prog_chain _ _ _ _ _ _ _ _ _ Pp P1 (fun y H => H) (fun y H => H)) as P01.
  assert (I7 : ftv_row R1' `union` ftv_row R2' [<=] A) by (unfold A; clear -G5 W1; fsetdec).
  assert (I8 : frv_row R1' `union` frv_row R2' [<=] Q) by (unfold Q; clear -G6 W2; fsetdec).
  pose proof (nuR_prog _ _ _ _ _ _ _ P01 I7 I8) as Nle.
  pose proof (nuR_nf D2 (apR s1 (apR sp R1')) (apR s1 (apR sp R2'))) as Nnf.
  rewrite !apR_comp in Nnf.
  assert (HmR : rsz (apR Sg R1') <= m).
  { subst R1. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. rewrite HPb' in Hm. cbn [is_abs] in Hm. exact Hm. }
  assert (Bl : Below3 (nuR (nfR D2 (apR s1 (apR sp R1'))) (nfR D2 (apR s1 (apR sp R2'))))
                 (rsz (apR S3 (apR sp R1')))
                 (rlen (nfR D2 (apR s1 (apR sp R1'))) + rlen (nfR D2 (apR s1 (apR sp R2')))) v m k).
  { unfold Below3. rewrite <- (reqD_rsz _ _ _ e6).
    destruct (Nat.lt_ge_cases (nuR (nfR D2 (apR s1 (apR sp R1'))) (nfR D2 (apR s1 (apR sp R2')))) v)
      as [Hlt|Hge]; [ left; exact Hlt | right ].
    rewrite !apR_comp in Hge |- *.
    assert (Ren : RenInj (scomp s1 sp) A Q).
    { apply (nuR_prog_ren _ _ _ _ _ _ _ P01 I7 I8). lia. }
    destruct Ren as (_ & Rq & _ & _).
    assert (L1 : rlen (apR (scomp s1 sp) R1') = rlen R1').
    { apply rlen_apR_ren. intros y Hy. apply Rq. clear -Hy I8. fsetdec. }
    assert (L2 : rlen (apR (scomp s1 sp) R2') = rlen R2').
    { apply rlen_apR_ren. intros y Hy. apply Rq. clear -Hy I8. fsetdec. }
    pose proof (rlen_nfR_le D2 (apR (scomp s1 sp) R1')) as A1.
    pose proof (rlen_nfR_le D2 (apR (scomp s1 sp) R2')) as A2.
    destruct (rw_found_or_fresh _ _ _ _ _ _ _ _ _ _ _ sid Er eq_refl (fun q0 => eq_refl))
      as [(_ & _ & _ & _ & Hlen) | Hc].
    2:{ exfalso. rewrite apR_id in Hc. rewrite LkR2 in Hc. discriminate Hc. }
    subst R1. cbn [rlen] in Hk.
    split; [ lia | ].
    destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne]; [ right; split; [ exact Heq | lia ] | left; lia ]. }
  destruct (A1R R1' _ HR1s OR1s AR1') as [HRa ORa]. rewrite <- apR_comp, apR_id in HRa, ORa.
  destruct (A1R R2 _ H2z O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
  assert (Haq : is_abs (apT sp (typ_Var q)) = false).
  { change (apT sp (typ_Var q)) with (sT sp q). rewrite Ezq. reflexivity. }
  destruct (hsim_rm E DT Sd Sr ht hr Dz S3 Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Er Haq HB) as (_ & _ & _ & HR2s).
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp Er eq_refl OB) as (_ & _ & OR2s).
  destruct (rest_afterA DT E Sd Sr Hub v m k IHA AOg Dz S3 n2 PA ht hr (grest GR l) (apR sp R1') (apR sp R2')
              Sg3 s1 D2 n3 S4 ht2 hr2 PA2 _ _ Cj C2 HAog HApg Ro3 KBF Pt2 (proj1 P1) Hs1'
              e1 e1' e2 e2' e3 e3' e4 e4' e5 e5'
              (EvR_ap sp _ Hsp EvR1') (EvR_ap sp _ Hsp EvR2')
              (proj2 (Ao_mono DT AOf AOg S3 Sgf) _ AoRa) (proj2 (Ao_mono DT AOf AOg S3 Sgf) _ AoR2'a)
              HRa HR2s ORa OR2s HE3 Bl Wf FcA1 FcA2)
    as (Sg4 & s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & Ro4 & EC & KC & Pt3 & (C3 & W3 & Rk2)).
  rewrite En2 in W3.
  assert (Rk12 : rkres Dz D3 (sR (scomp s2 s1))) by (destruct KC as ((_ & _ & Rk & _) & _); exact Rk).
  assert (Meet2 : teqD D3 (apT (scomp s2 s1) (nfT Dz (apT sp T))) (apT (scomp s2 s1) (nfT Dz (apT sp T')))).
  { rewrite <- !apT_comp. exact (teqD_ap D2 D3 (sT s2) (sR s2) _ _ Rk2 Meet1). }
  pose proof (Jc _ D3 C3 Rk12 Meet2 W3) as Wall.
  destruct (pull_step DT E Sd Sr Hub D Sg n sp Dz n2 S3 AO AOg PA PA PA3 ht ht ht3 hr hr hr3 Sg4 _ D3 n4 S5
              Hkr Kp Ptp (AoStep_mono DT AO AOf AOg Sg n sp S3 Sgf St) HAp HApg Ro4 KC Pt3) as (Sg5 & Ro5 & Pk5 & Pt5).
  exists Sg5, (scomp s2 (scomp s1 (scomp sp sid))), D3, n4, S5, ht3, hr3, PA3.
  refine (conj Ro5 (conj _ (conj _ (conj _ (ex_intro _ C3 (FcStepW_ext _ _ _ _ _ _ _ _ _ Wall)))))).
  4,5: intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
  - eapply Stable_mono;
      [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EA) (Stable_and _ _ (ex_intro _ f1 EB) EC))) ].
    intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb & Hcc).
    refine (unify_rD_rw f D R1 R2 n l (typ_Var p) T R1' (typ_Var q) T' R2' sid Dz n sp Dz n2 s1 D2 n3 s2 D3 n4
              Hh eq_refl Hn1 Hn2 ErD _ _ _).
    + rewrite apT_id. exact Ha.
    + rewrite apT_id. exact Hb.
    + rewrite !apR_id. exact Hcc.
  - refine (PkgF_ext DT _ _ _ _ _ _ _ _ _ _ Pk5); intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
  - refine (Ptw_ext DT E Sd Sr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt5); intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
Qed.

End ThreadB.
