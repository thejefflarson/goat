(* Completeness of algorithm W, stage 7.8at (thirteenth slice of the induction): the arm of
   [unify_rD] for a present front (docs/design/phase7-proof-plan.md).

   [rw_armF] is the arm that rewrites the second row to present the label of the first
   row's front entry, then unifies the presences, the fields and the rests with the
   substitution threaded: [rw_ldafF], [row_frontF], [pkg_next_T]/[pkg_next_R],
   [stable_okS_*] and [nf_pair] give each call its hypotheses, the induction hypotheses
   give the fields' and the rests' steps, [PkgF_comp] composes the packages and [Ptw_comp]
   the simulation's transfers.

   [rewrite_ucF] is the rewrite and the presence call as one step (plan 7.8bl, 7.8bo).
   They are one step for the simulation: when the front of the first row is a plain
   field, the rewrite's fresh presence has no held triple of its own until the presence
   call binds it to [Unit].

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
Require Import Stdlib.micromega.Lia.

Lemma teqD_tsz : forall D X Y, teqD D X Y -> tsz X = tsz Y.
Proof.
  intros D X Y H. rewrite <- (proj1 (nf_sz D) X), <- (proj1 (nf_sz D) Y). exact (teq_tsz _ _ H).
Qed.

Lemma reqD_rsz : forall D R R', reqD D R R' -> rsz R = rsz R'.
Proof.
  intros D R R' H. rewrite <- (proj2 (nf_sz D) R), <- (proj2 (nf_sz D) R'). exact (req_rsz _ _ H).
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
    rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgF DT D Sg n s0 D0 n1 S2 /\
    apT S2 P' = typ_Unit /\ pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\
    teqD DT (apT S2 T') (apT Sg T) /\ reqD DT (apR S2 R2') (apR Sg R1') /\
    Stable (fun f => unify_tD f D0 (apT s0 P) P' n1 = Some (sp, D1, n2)) /\ PkgF DT D0 S2 n1 sp D1 n2 S3 /\
    (forall ht hr PA GR, hsimR E ht hr D DT Sd Sr Sg GR R1 -> hsimR E ht hr D DT Sd Sr Sg GR R2 ->
       PosR PA R1 -> PosR PA R2 ->
       exists ht' hr' PA', Ptw E DT Sd Sr D PA PA' ht ht' hr hr' n Sg (scomp sp s0) D1 S3 /\
         hsim E ht' hr' D1 DT Sd Sr S3 (gfld GR l) (apT sp T') /\ Pos PA' (apT sp T') /\
         hsimR E ht' hr' D1 DT Sd Sr S3 (grest GR l) (apR sp R2') /\ PosR PA' (apR sp R2')).
Proof.
  intros D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2.
  destruct (row_frontF DT D Sg n R1 l P T R1' Hh HR1 AR1 PR1 FR1 LR1 ER1 HP)
    as (HPf & _ & _ & Ap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EvPP & _).
  destruct (pres_triv DT D Sg P HPf (or_introl HP)) as (PsP & AfP & LdP).
  destruct (pkg_rewriteUF DT D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR2 AR2 PR2 ER2)
    as (P' & T' & R2' & s0 & D0 & n1 & S2 & E0 & Pk0 & HPU & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & HTT & HRR).
  destruct (rewrite_row_sound l (side_av R1) D R2 n P' T' R2' s0 D0 n1 E0 ER2) as (Hs0 & EP' & _).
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
  exists P', T', R2', s0, D0, n1, S2, sp, D1, n2, S3.
  refine (conj E0 (conj Pk0 (conj HPU (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7
    (conj F8 (conj HTT (conj HRR (conj EA (conj KA _))))))))))))))).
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

Lemma rw_armF : forall m, UTF DT E Sd Sr m -> URF DT E Sd Sr m ->
  forall (D : denv) Sg R1 R2 n l P T R1',
  row_head R1 = Some (l, P, T, R1') -> (forall r, R1 <> row_Var r) -> (forall s, R2 <> row_Var s) ->
  apT Sg P = typ_Unit -> rsz (apR Sg R1) < S m ->
  DOk D n -> DsrtA D Sg -> KR D DT Sg ->
  prf R1 -> prf R2 -> atR n R1 -> atR n R2 -> psAr Sg R1 -> psAr Sg R2 ->
  afr DT Sg R1 -> afr DT Sg R2 -> ldR D Sg R1 -> ldR D Sg R2 -> EvR R1 -> EvR R2 ->
  reqD DT (apR Sg R1) (apR Sg R2) ->
  exists s D' n' S2, Stable (fun f => unify_rD f D R1 R2 n = Some (s, D', n')) /\
    PkgF DT D Sg n s D' n' S2 /\ XR E DT Sd Sr D Sg n s D' S2 R1 R2.
Proof.
  intros m IHt IHr D Sg R1 R2 n l P T R1' Hh Hn1 Hn2 HP Hlt Hd Hs Hk
    HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq.
  destruct (row_frontF DT D Sg n R1 l P T R1' Hh HR1 AR1 PR1 FR1 LR1 ER1 HP)
    as (HPf & HTf & Hr1' & Ap & At & Ar1' & PsT & PsR1' & AfT & AfR1' & LdT & LdR1' & EvTT & EvR1' & EvPP & Hsz).
  pose proof (tsz_pos (apT Sg T)) as Hpos.
  destruct (rewrite_ucF D Sg R1 R2 l P T R1' n Hd Hs Hk Hh HP Hreq HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2)
    as (P' & T' & R2' & s0 & D0 & n1 & S2 & sp & D1 & n2 & S3 & E0 & Pk0 & HPU & F1 & F2 & F3 & F4 & F5
        & F6 & F7 & F8 & HTT & HRR & EA & KAF & XA).
  destruct (rewrite_row_sound l (side_av R1) D R2 n P' T' R2' s0 D0 n1 E0 ER2) as (Hs0 & EP' & ET' & ER2' & _ & _).
  destruct (rw_ldafF DT l (side_av R1) D Sg S2 s0 D0 n n1 Pk0 R2 P' T' R2' E0 HR2 AR2 FR2 LR2)
    as (AfT' & LdT' & AfR2' & LdR2' & _).
  destruct (PkgF_basic _ _ _ _ _ _ _ Pk0) as (Hd0 & Hss0 & Hk0).
  destruct (stable_okS_T D0 (apT s0 P) P' n1 sp D1 n2 EA Hd0 (EvT_ap s0 P Hs0 EvPP) EP') as (Hsp & _).
  destruct (PkgF_basic _ _ _ _ _ _ _ KAF) as (Hd1 & Hss1 & Hk1).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ Pk0 KAF) as K01.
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
  destruct (IHt D1 S3 (apT sp (apT s0 T)) (apT sp T') n2 mB Hd1 Hss1 Hk1
              c1 c1' c2 c2' c3 c3' c4 c4' c5 c5' EvB EvB' hB)
    as (s1 & D2 & n3 & S4 & EB & KBF & XB).
  destruct (stable_okS_T D1 _ _ n2 s1 D2 n3 EB Hd1 EvB EvB') as (Hs1 & _).
  destruct (PkgF_basic _ _ _ _ _ _ _ KBF) as (Hd2 & Hss2 & Hk2).
  (* the rests *)
  destruct (pkg_next_R D Sg n s0 D0 n1 S2 R1' Pk0 Hr1' Ar1' PsR1' AfR1' LdR1') as (e1 & e2 & e3 & e4 & e5 & e6).
  destruct (pkg_next_R D0 S2 n1 sp D1 n2 S3 _ KAF e1 e2 e3 e4 e5) as (f1 & f2 & f3 & f4 & f5 & f6).
  destruct (pkg_next_R D1 S3 n2 s1 D2 n3 S4 _ KBF f1 f2 f3 f4 f5) as (g1 & g2 & g3 & g4 & g5 & g6).
  destruct (pkg_next_R D0 S2 n1 sp D1 n2 S3 R2' KAF F6 F7 F8 AfR2' LdR2') as (f1' & f2' & f3' & f4' & f5' & f6').
  destruct (pkg_next_R D1 S3 n2 s1 D2 n3 S4 _ KBF f1' f2' f3' f4' f5') as (g1' & g2' & g3' & g4' & g5' & g6').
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
  assert (mC : rsz (apR S4 (nfR D2 (apR s1 (apR sp (apR s0 R1'))))) < m).
  { rewrite Hszn. rewrite <- (reqD_rsz _ _ _ Hf1). lia. }
  destruct (IHr D2 S4 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 mC
              Hd2 Hss2 Hk2 n1' n2' n3' n4' n5' n6' n7' n8' n9' n10' n11' n12' hC)
    as (s2 & D3 & n4 & S5 & EC & KCF & XC).
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K01 KBF) as K012.
  exists (scomp s2 (scomp s1 (scomp sp s0))), D3, n4, S5. refine (conj _ (conj _ _)).
  - eapply Stable_mono; [ | exact (Stable_below _ (Stable_and _ _ EA (Stable_and _ _ EB EC))) ].
    intros [|f] Hf; [ contradiction | ].
    destruct Hf as (Ha & Hb & Hcc).
    exact (unify_rD_rw f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4
             Hh (unit_not_abs Sg P HP) Hn1 Hn2 E0 Ha Hb Hcc).
  - exact (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ K012 KCF).
  - intros ht hr PA GR H1 H2 O1 O2.
    destruct (XA ht hr PA GR H1 H2 O1 O2) as (ht1 & hr1 & PA1 & Pt1 & HT' & OT' & HR2' & OR2').
    destruct (front_sim E DT Sd Sr ht hr D Sg PA GR R1 l P T R1' Hh (unit_not_abs Sg P HP) H1 O1)
      as (HT & OT & HR1' & OR1').
    destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [A1T A1R].
    destruct (A1T T _ HT OT At) as [HTa OTa]. rewrite <- apT_comp in HTa, OTa.
    destruct (XB ht1 hr1 PA1 (gfld GR l) HTa HT' OTa OT') as (ht2 & hr2 & PA2 & Pt2).
    destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2 KBF) as [_ A2R].
    destruct (A1R R1' _ HR1' OR1' Ar1') as [HRa ORa]. rewrite <- apR_comp in HRa, ORa.
    destruct (A2R _ _ HRa ORa f2) as [HRb ORb].
    destruct (A2R _ _ HR2' OR2' f2') as [HRb' ORb'].
    pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb) as HRc.
    pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb') as HRc'.
    destruct (XC ht2 hr2 PA2 (grest GR l) HRc HRc' (Pos_nf _ _ _ ORb) (Pos_nf _ _ _ ORb'))
      as (ht3 & hr3 & PA3 & Pt3).
    exists ht3, hr3, PA3.
    exact (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01 Pt2 KBF) K012 Pt3 KCF).
Qed.

End Arm.
