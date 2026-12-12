(* Completeness of algorithm W, stage 7.8cr: the clash leaf at a re-choice
   (docs/design/phase7-proof-plan.md, 7.8cq "Next").

   The found case of [unify_rD] whose two fields the derivation reads as scalars of
   different heads, [true] against [1] say, while W's field call succeeds.  The presence
   call joins the two presence variables; the field call is [clash_leafF] at the call's
   extension, which re-chooses the field atoms there; the rest call goes through
   [URFLSA] at the atoms the re-choice still reads as scalars and the leaf leaves alone.
   [pull_step] then pulls the rest call's re-choice back through the leaf, and the
   composite back through the presence call, to a re-choice of the derivation's own
   substitution on [AO].

   The leaf re-chooses on [AOl], the atoms of [AO] that [Sg] reads as scalars: the
   presence call touches only presence atoms, which miss [AO], so every other old atom
   is either in [AOl] or has an image that avoids it, which is [AoStep].  The rest call
   re-chooses on [AO2], the atoms of [AOl] that the re-choice reads as scalars and the
   leaf does not move: a moved atom's presence set after the leaf is not known, while
   an unmoved one keeps its non-presence through [Ptw].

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
Require Import Goat.GoatCompleteNvU.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatCompleteMeasure.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteBindA.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteArmAD.
Require Import Goat.GoatCompleteArmE.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompleteRwF.
Require Import Goat.GoatCompleteTransE.
Require Import Goat.GoatCompleteArm2E.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatLoopsRw.
Require Import Goat.GoatLoopsLeaf.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteProgress.
Require Import Goat.GoatCompleteAcE.
Require Import Goat.GoatCompleteFsE.
Require Import Goat.GoatCompleteRechoose.
Require Import Goat.GoatCompleteClash.
Require Import Goat.GoatCompleteTrisA.
Require Import Goat.GoatCompleteFsE.
Require Import Goat.GoatCompleteFcStep.
Require Import Goat.GoatCompleteFcLeaf.
Require Import Goat.GoatCompleteFcArm.
Require Import Goat.GoatSubst.

Lemma scalsh_img : forall DT S F V, teqD DT (apT S F) V -> scalar_of V -> ScalSh F.
Proof.
  intros DT S F V H Hv. destruct (img_scalar DT S F V H Hv) as [-> | (a & ->)];
    [ left; exact Hv | right; exists a; reflexivity ].
Qed.

Lemma scalsh_frv : forall X q, ScalSh X -> q `notin` frv_typ X.
Proof. intros X q [Sc|(a & ->)]; [ exact (proj2 (scalar_closed X q Sc)) | cbn; fsetdec ]. Qed.

Lemma scalsh_NoPres : forall AO X, ScalSh X -> NoPres AO X.
Proof. intros AO X [Sc|(a & ->)]; [ destruct Sc as [->|[->|[->|[->| ->]]]] | ]; exact I. Qed.

(* [s] leaves [x] where it was. *)
Definition fixb (s : sub) (x : atom) : bool :=
  match sT s x with typ_Var y => if Atom.eq_dec y x then true else false | _ => false end.

Lemma fixb_true : forall s x, fixb s x = true -> sT s x = typ_Var x.
Proof.
  intros s x. unfold fixb. destruct (sT s x); try discriminate. destruct (Atom.eq_dec a x) as [->|_]; [ reflexivity | discriminate ].
Qed.

Lemma fixb_var : forall s x, sT s x = typ_Var x -> fixb s x = true.
Proof. intros s x E. unfold fixb. rewrite E. rewrite dec_same. reflexivity. Qed.

Lemma filter_in : forall (f : atom -> bool) A x, x `in` AtomSetImpl.filter f A <-> x `in` A /\ f x = true.
Proof. intros f A x. apply AtomSetFacts.filter_iff. intros y z ->. reflexivity. Qed.

Section Arm.

Variable DT : denv.
Variable E : geqs.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

Hypothesis Hub : ~ gsimT (ax_live E) gt_Unit gt_Bool.

(* The found case whose fields clash at scalar heads while W's field call succeeds. *)
Lemma clash_armF : forall v m k, TRISA DT E Sd Sr v m k ->
  forall AO (D : denv) Sg l p T R1' R2 n q T' R2' ht hr PA GR V1 V2 fc spc D1c n2c xc Cf,
  (forall x, x `in` AO -> old n x) -> (forall x, x `in` AO -> ~ PA x) ->
  AoR DT AO Sg (row_Maybe l (typ_Var p) T R1') -> AoR DT AO Sg R2 ->
  (forall a, a `in` ftv_typ T `union` ftv_typ T' -> a `in` AO) ->
  (forall s, R2 <> row_Var s) -> sT Sg p = typ_Bool ->
  rewrite_row l (side_av (row_Maybe l (typ_Var p) T R1')) D R2 n = Some (typ_Var q, T', R2', sid, D, n) ->
  raw l R2 <> nil ->
  teqD DT (apT Sg T) V1 -> teqD DT (apT Sg T') V2 -> head_clash V1 V2 ->
  unify_tD fc (lack_tail D n l R2') (typ_Var p) (typ_Var q) n = Some (spc, D1c, n2c) ->
  unify_tD fc D1c (nfT D1c (apT spc T)) (nfT D1c (apT spc T')) n2c = Some xc ->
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
  intros v m k IHA AO D Sg l p T R1' R2 n q T' R2' ht hr PA GR V1 V2 fc spc D1c n2c xc Cf HAo HAp AoR1 AoR2 HAf
    Hn2 HPb Er Hraw HV1 HV2 Hcl EP EF Hm Hk Hv
    Hd Hs Hkr _ HR1 HR2 AR1 AR2 PR1 PR2 FR1 FR2 LR1 LR2 ER1 ER2 Hreq (H1 & H2 & O1 & O2) Fc1 Fc2.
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
  assert (Op : old n p) by (apply (proj1 AP); cbn [ftv_typ]; fsetdec).
  assert (Oq : old n q) by (apply (proj1 F2); cbn [ftv_typ]; fsetdec).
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
  pose proof (pshape_join p q sp zq Sh Epq Ezq) as Jn.
  pose proof (unify_vv_n _ _ _ _ _ _ _ _ EA0) as En2.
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
  destruct (front_sim E DT Sd Sr ht hr Dz Sg PA GR R1 l (typ_Var p) T R1' Hh eq_refl H1z O1)
    as (HTs & OTs & HR1s & OR1s).
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt1 K01) as [A1T A1R].
  destruct (A1T T _ HTs OTs AT) as [HTa OTa]. rewrite <- apT_comp, apT_id in HTa, OTa.
  destruct (A1T T' _ FhT FTpos F4) as [HTa' OTa']. rewrite <- apT_comp, apT_id in HTa', OTa'.
  (* FieldClass: the presence call joins [p] and [q] *)
  assert (Rkz : rkres D Dz idr) by (destruct LP0 as ((_ & _ & Rk & _) & _); exact Rk).
  pose proof (FcT_mono D Dz Cf Rkz) as [FmT FmR].
  destruct (fc_found D Cf l _ D R2 n q T' R2' sid D n Er Hraw Fc2) as (CT' & FT').
  destruct (fc_join_arm Dz Cf Sg PA PA n sp p q zq T T' Jn GPos FPos Op Oq
              (fun a Oa Pa => proj2 (proj2 (proj2 Pt1) a Oa Pa)) (fun x Ox Px => proj2 (proj1 Pt1 x Ox Px))
              HTf PT LTz OTs (FmT _ (proj1 (proj2 Fc1))) (teqD_mono D Dz _ _ Rkz (proj1 Fc1 p eq_refl))
              F3 F5 LdTz' FTpos (FmT _ FT') (teqD_mono D Dz _ _ Rkz CT'))
    as (Kj & _ & _ & Jc).
  set (Cj := joinC sp Cf zq Kj) in *.
  (* the field call *)
  destruct (pkg_next_T DT Dz Sg n sp Dz n2 S3 T KA HTf AT PT FT LTz) as (b1 & b2 & b3 & b4 & b5 & b6).
  destruct (pkg_next_T DT Dz Sg n sp Dz n2 S3 T' KA F3 F4 F5 AfT' LdTz') as (c1 & c2 & c3 & c4 & c5 & c6).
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
  assert (Pp : Prog n n2 sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { apply (unify_atoms_progress f0 Dz (typ_Var p) (typ_Var q) n sp Dz n2 EA0 Hdz EvP EvP' AP F2);
      [ clear -G1 Wq1; fsetdec | clear -G2 Wq2; fsetdec | exact OA | exact OQ ]. }
  assert (I5 : ftv_typ T `union` ftv_typ T' [<=] ftv_row R1 `union` ftv_row R2) by (clear -G3 Wq3; fsetdec).
  assert (I6 : frv_typ T `union` frv_typ T' [<=] frv_row R1 `union` frv_row R2) by (clear -G4 Wq4; fsetdec).
  (* the given presence call is the one [vv_callF] built *)
  pose proof (stable_unique _ _ _ _ _ _ _ (ex_intro _ f0 EA) EP) as Eq.
  injection Eq as Esp ED En. subst spc D1c n2c.
  assert (Le02 : n <= n2) by exact (proj1 (proj1 Pp)).
  (* the field atoms: in [AO], read as scalars by [Sg], fixed by the presence call *)
  destruct (head_clash_scalars V1 V2 Hcl) as (Hv1 & Hv2 & _).
  assert (PAp : PA p) by exact GPos.
  assert (PAq : PA q) by exact FPos.
  set (AOl := AtomSetImpl.filter (fun x => is_scalar_typ (sT Sg x)) AO).
  assert (Ll : forall x, x `in` AOl -> x `in` AO /\ scalar_of (sT Sg x)).
  { intros x Hx. apply filter_in in Hx as [Hx Hs']. exact (conj Hx (is_scalar _ Hs')). }
  assert (HApl : forall x, x `in` AOl -> ~ PA x) by (intros x Hx; exact (HAp x (proj1 (Ll x Hx)))).
  assert (Hfix : forall y, y <> p -> y <> q -> sT sp y = typ_Var y).
  { intros y Hyp Hyq. destruct (proj1 (proj2 Sh) y) as [Ey|[[Hi|Hi] _]]; [ exact Ey | | ];
      injection Hi as Hi; exfalso; [ exact (Hyp (eq_sym Hi)) | exact (Hyq (eq_sym Hi)) ]. }
  assert (FA : forall F V, teqD DT (apT Sg F) V -> scalar_of V -> (forall a, a `in` ftv_typ F -> a `in` AO) ->
            apT sp F = F /\ (forall a, a `in` ftv_typ F -> a `in` AOl)).
  { intros F V HF HV Hin. destruct (img_scalar DT Sg F V HF HV) as [->|(a & ->)].
    - split; [ exact (scalar_apT sp V HV) | intros a Ha; exfalso; exact (proj1 (scalar_closed V a HV) Ha) ].
    - assert (Ha : a `in` AO) by (apply Hin; cbn; fsetdec).
      assert (Hap : a <> p) by (intros ->; exact (HAp p Ha PAp)).
      assert (Haq : a <> q) by (intros ->; exact (HAp q Ha PAq)).
      split; [ exact (Hfix a Hap Haq) | ].
      intros b Hb. cbn [ftv_typ] in Hb. assert (b = a) as -> by fsetdec.
      apply filter_in. split; [ exact Ha | ]. change (teqD DT (sT Sg a) V) in HF.
      rewrite (scalar_teqD _ _ _ HF HV). exact (scalar_is _ HV). }
  destruct (FA T V1 HV1 Hv1 (fun a Ha => HAf a ltac:(fsetdec))) as (EsT & AT1).
  destruct (FA T' V2 HV2 Hv2 (fun a Ha => HAf a ltac:(fsetdec))) as (EsT' & AT2).
  pose proof (scalsh_img DT Sg T V1 HV1 Hv1) as Sh1. pose proof (scalsh_img DT Sg T' V2 HV2 Hv2) as Sh2.
  pose proof (nfT_img_scalar DT Dz Sg T V1 HV1 Hv1) as Nf1. pose proof (nfT_img_scalar DT Dz Sg T' V2 HV2 Hv2) as Nf2.
  rewrite EsT, EsT', Nf1, Nf2 in EF. destruct xc as [[s1 D2] n3].
  assert (H4a : teqD DT (apT S3 T) V1) by (rewrite <- EsT at 1; exact (teqD_trans _ _ _ _ (teqD_sym _ _ _ b6) HV1)).
  assert (H4b : teqD DT (apT S3 T') V2) by (rewrite <- EsT' at 1; exact (teqD_trans _ _ _ _ (teqD_sym _ _ _ c6) HV2)).
  rewrite EsT in b2, HTa, OTa. rewrite EsT' in c2, HTa', OTa'.
  (* the clash leaf at the presence call's extension *)
  destruct (clash_leafF DT E Sd Sr Hub Dz S3 AOl T T' n2 fc s1 D2 n3 V1 V2 ht hr PA (gfld GR l) Sh1 Sh2
              Hd1 Hs1 Hk1 b2 c2 EvTT EvT' H4a H4b Hv1 Hv2
              (fun a Ha => ltac:(apply AtomSetImpl.union_1 in Ha as [Ha|Ha]; [ exact (AT1 a Ha) | exact (AT2 a Ha) ]))
              EF (conj HTa (conj HTa' (conj OTa OTa'))))
    as (S3' & S4 & ht2 & hr2 & PA2 & Ro & EB & KBF & Pt2).
  pose proof (ReOk_ReAgree _ _ _ _ _ Ro) as Ra.
  pose proof Ro as (Rt & Rr & Rc & Rk3).
  pose proof (ReOk_sc _ _ _ _ _ Ro) as Rs.
  (* every atom of the field types is in [AOl], read by [S3'] as a scalar *)
  assert (SA : forall x, x `in` ftv_typ T `union` ftv_typ T' -> x `in` AOl /\ scalar_of (sT S3' x)).
  { intros x Hx.
    assert (Hl : x `in` AOl) by (apply AtomSetImpl.union_1 in Hx as [Hx|Hx]; [ exact (AT1 x Hx) | exact (AT2 x Hx) ]).
    refine (conj Hl _).
    assert (S3x : scalar_of (sT S3 x)).
    { apply AtomSetImpl.union_1 in Hx as [Hx|Hx].
      - destruct Sh1 as [Sc|(a & ->)]; [ exfalso; exact (proj1 (scalar_closed T x Sc) Hx) | ].
        cbn [ftv_typ] in Hx. assert (x = a) as -> by fsetdec. change (teqD DT (sT S3 a) V1) in H4a.
        rewrite (scalar_teqD _ _ _ H4a Hv1). exact Hv1.
      - destruct Sh2 as [Sc|(a & ->)]; [ exfalso; exact (proj1 (scalar_closed T' x Sc) Hx) | ].
        cbn [ftv_typ] in Hx. assert (x = a) as -> by fsetdec. change (teqD DT (sT S3 a) V2) in H4b.
        rewrite (scalar_teqD _ _ _ H4b Hv2). exact Hv2. }
    destruct (Rs x Hl) as [Ex|Sx]; [ rewrite Ex; exact S3x | exact Sx ]. }
  pose proof (fc_scal_leaf _ Dz T T' n2 s1 D2 n3 Cj PA Sh1 Sh2 EF Hd1 EvTT EvT' b2 c2 OTa OTa') as Fl.
  assert (EBn : Stable (fun f => unify_tD f Dz (nfT Dz (apT sp T)) (nfT Dz (apT sp T')) n2 = Some (s1, D2, n3)))
    by (rewrite EsT, EsT', Nf1, Nf2; exact EB).
  destruct (stable_okS_T Dz _ _ n2 s1 D2 n3 EBn Hd1 (EvT_nfT _ _ EvB) (EvT_nfT _ _ EvB')) as (Hs1' & _).
  destruct (PkgF_basic DT _ _ _ _ _ _ _ KBF) as (Hd2 & Hss2 & Hk2).
  assert (Rk1 : rkres Dz D2 (sR s1)) by (destruct KBF as ((_ & _ & Rk & _) & _); exact Rk).
  assert (Kr1 : kres Dz D2 (sT s1)) by (destruct KBF as ((_ & Kr & _ & _) & _); exact Kr).
  assert (Meet1 : teqD D2 (apT s1 (nfT Dz (apT sp T))) (apT s1 (nfT Dz (apT sp T')))).
  { rewrite EsT, EsT', Nf1, Nf2. destruct EBn as (fb & EBb).
    rewrite EsT, EsT', Nf1, Nf2 in EBb.
    exact (proj1 (proj2 (proj1 (unify_tD_sound fb) _ _ _ _ _ _ _ (EBb fb (le_n _)) Hd1 EvTT EvT'))). }
  pose proof (FcLeaf_W PA Cj s1 D2 n2 Fl) as Wl1. rewrite En2 in Wl1.
  pose proof (Jc s1 D2 _ Rk1 Meet1 Wl1) as Wf.
  assert (RkC : rkres Dz D2 (sR (scomp s1 sp))).
  { intros q0. change (rkok D2 (drk Dz q0) (apR s1 (sR sp q0))). rewrite (proj1 Sh q0). exact (Rk1 q0). }
  pose proof (proj2 (FcT_ap Dz D2 Cf _ (scomp s1 sp) PA n RkC Wf)) as FaR.
  (* what the leaf moves *)
  destruct EBn as (f1 & EB1). pose proof (EB1 (Nat.max f0 f1) (Nat.le_max_r _ _)) as EB0.
  destruct (sound_t _ _ _ _ _ _ _ _ EA0 Hdz EvP EvP') as (_ & Hd0' & _).
  assert (Bl1 : Prog n2 n3 s1 (ftv_typ T `union` ftv_typ T') (frv_typ T `union` frv_typ T')).
  { refine (unify_atoms_progress_nf _ Dz (apT sp T) (apT sp T') n2 s1 D2 n3 EB0 Hd0' EvB EvB'
              ltac:(rewrite EsT; exact b2) ltac:(rewrite EsT'; exact c2) _ _ _ _ _ _);
      [ rewrite EsT, EsT'; fsetdec | rewrite EsT, EsT'; fsetdec
      | intros x Hx; apply AtomSetImpl.union_1 in Hx as [Hx|Hx]; [ exact (proj1 b2 x Hx) | exact (proj1 c2 x Hx) ]
      | intros x Hx; apply AtomSetImpl.union_1 in Hx as [Hx|Hx]; [ exact (proj2 b2 x Hx) | exact (proj2 c2 x Hx) ] ]. }
  destruct Bl1 as ((Le23 & Fx1 & Fq1 & _ & _) & _).
  assert (Fq1' : forall q0, old n2 q0 -> sR s1 q0 = row_Var q0).
  { intros q0 Oq0. apply Fq1; [ exact Oq0 | ]. pose proof (scalsh_frv T q0 Sh1). pose proof (scalsh_frv T' q0 Sh2). fsetdec. }
  set (AO2 := AtomSetImpl.filter (fun x => is_scalar_typ (sT S3' x) && fixb s1 x) AOl).
  assert (InA2 : forall x, x `in` AO2 -> x `in` AOl /\ scalar_of (sT S3' x) /\ sT s1 x = typ_Var x).
  { intros x Hx. apply filter_in in Hx as [Hx Hb]. apply Bool.andb_true_iff in Hb as [Hb1 Hb2].
    exact (conj Hx (conj (is_scalar _ Hb1) (fixb_true _ _ Hb2))). }
  assert (Old2 : forall x, x `in` AOl -> old n2 x) by (intros x Hx; exact (old_le n n2 x Le02 (HAo x (proj1 (Ll x Hx))))).
  assert (HAp2 : forall x, x `in` AO2 -> ~ PA2 x).
  { intros x Hx. destruct (InA2 x Hx) as (Hl & _ & Fx).
    destruct (proj1 Pt2 x (Old2 x Hl) (HApl x Hl)) as [_ Ps]. rewrite Fx in Ps. exact Ps. }
  assert (St1 : AoStep DT AOl AO2 S3' n2 s1 S4).
  { refine (conj Old2 (conj _ (conj _ (conj _ _)))).
    - intros x Ox.
      assert (Out : ~ (x `in` AOl /\ scalar_of (sT S3' x)) -> Ao DT AO2 S4 (sT s1 x)).
      { intros Hno. assert (Hn : x `notin` ftv_typ T `union` ftv_typ T') by (intros C; exact (Hno (SA x C))).
        rewrite (Fx1 x Ox Hn). apply (proj1 (Ao_disj DT AO2 S4)). intros z Hz. destruct (InA2 z Hz) as (Hz1 & Hz2 & _).
        split; cbn; [ | fsetdec ]. intros C. assert (z = x) as -> by fsetdec. exact (Hno (conj Hz1 Hz2)). }
      destruct (AtomSetProperties.In_dec x AOl) as [Hl|Hl].
      + destruct (scalar_dec (sT S3' x)) as [Sc|Sc]; [ left; exact (conj Hl Sc) | right; apply Out; intros [_ C]; exact (Sc C) ].
      + right. apply Out. intros [C _]. exact (Hl C).
    - intros q0 Oq0. rewrite (Fq1' q0 Oq0). exact I.
    - intros x Ox. destruct (AtomSetProperties.In_dec x (ftv_typ T `union` ftv_typ T')) as [Hin|Hn];
        [ | rewrite (Fx1 x Ox Hn); exact I ].
      apply scalsh_NoPres. destruct KBF as ((Pd & _) & _). destruct Pd as (_ & _ & _ & _ & Px & _).
      destruct (Px x Ox) as (_ & _ & _ & F). exact (scalsh_img DT S4 _ _ (teqD_sym _ _ _ F) (proj2 (SA x Hin))).
    - intros q0 Oq0. rewrite (Fq1' q0 Oq0). exact I. }
  (* the rests, carried from [Sg] through the presence call and the re-choice *)
  destruct (pkg_next_R DT Dz Sg n sp Dz n2 S3 R1' KA HR1' AR1' PR1' FR1' LR1z') as (e1 & e2 & e3 & e4 & e5 & e6).
  destruct (pkg_next_R DT Dz Sg n sp Dz n2 S3 R2' KA F6 F7 F8 AfR2' LdR2z') as (e1' & e2' & e3' & e4' & e5' & e6').
  destruct (A1R R1' _ HR1s OR1s AR1') as [HRa ORa]. rewrite <- apR_comp, apR_id in HRa, ORa.
  destruct (A1R R2 _ H2z O2 AR2) as [HB OB]. rewrite <- apR_comp in HB, OB.
  assert (Haq : is_abs (apT sp (typ_Var q)) = false).
  { change (apT sp (typ_Var q)) with (sT sp q). rewrite Ezq. reflexivity. }
  destruct (hsim_rm E DT Sd Sr ht hr Dz S3 Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Er Haq HB) as (_ & _ & _ & HR2s).
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp Er eq_refl OB) as (_ & _ & OR2s).
  pose proof (proj2 (Pos_NoPres PA AOl HApl) _ ORa) as No1.
  pose proof (proj2 (Pos_NoPres PA AOl HApl) _ OR2s) as No2.
  assert (Asp : forall AOx, AOx [<=] AO -> forall y, y `notin` AOx -> AoL AOx (sT sp y)).
  { intros AOx Hsub y Hy. destruct (proj1 (proj2 Sh) y) as [Ey|[_ [(z & Hz & Ey)|(Ey & _)]]]; rewrite Ey.
    - intros z Hz. split; cbn; [ | fsetdec ]. intros C. assert (z = y) as -> by fsetdec. contradiction.
    - assert (Hzo : z `notin` AOx).
      { intros C. destruct Hz as [Hz|Hz]; injection Hz as <-; [ exact (HAp p (Hsub p C) PAp) | exact (HAp q (Hsub q C) PAq) ]. }
      intros w Hw. split; cbn; [ | fsetdec ]. intros C. assert (w = z) as -> by fsetdec. contradiction.
    - intros w _. split; cbn; fsetdec. }
  assert (AlSub : AOl [<=] AO) by (intros x Hx; exact (proj1 (Ll x Hx))).
  assert (Asp_R : forall q0, old n q0 -> AoR DT AO S3 (sR sp q0)) by (intros q0 _; rewrite (proj1 Sh q0); exact I).
  pose proof (Ao_ap DT AO AO Sg n sp Dz n2 S3 (PkgF_PkgD DT _ _ _ _ _ _ _ KA)
                (fun y _ Hy => Asp AO (fun z H => H) y Hy) Asp_R) as [_ ApR].
  assert (AoR1' : AoR DT AO Sg R1') by exact (proj2 (proj2 AoR1)).
  assert (AoR2' : AoR DT AO Sg R2') by exact (proj1 (Ao_rw DT AO Sg l _ D R2 n _ _ _ _ _ Er Hraw AoR2)).
  assert (Ar1 : AoR DT AOl S3 (apR sp R1')) by exact (proj2 (Ao_mono DT AO AOl S3 AlSub) _ (ApR R1' HR1' AR1' AoR1')).
  assert (Ar2 : AoR DT AOl S3 (apR sp R2')) by exact (proj2 (Ao_mono DT AO AOl S3 AlSub) _ (ApR R2' F6 F7 AoR2')).
  pose proof (proj2 (psA_re AOl S3 S3' Rt) _ No1 e3) as e3r.
  pose proof (proj2 (psA_re AOl S3 S3' Rt) _ No2 e3') as e3r'.
  pose proof (proj2 (ld_re AOl S3 S3' Rt Dz) _ No1 e5) as e5r.
  pose proof (proj2 (ld_re AOl S3 S3' Rt Dz) _ No2 e5') as e5r'.
  pose proof (proj2 (af_re AOl S3 S3' Rt Rr Rs DT) _ No1 e1 e4) as e4r.
  pose proof (proj2 (af_re AOl S3 S3' Rt Rr Rs DT) _ No2 e1' e4') as e4r'.
  pose proof (proj2 (ao_teqD DT AOl S3 S3' Ra) _ Ar1) as Br1.
  pose proof (proj2 (ao_teqD DT AOl S3 S3' Ra) _ Ar2) as Br2.
  pose proof (proj2 (Ao_re DT AOl S3 S3' Ra) _ No1 e1 e3 Ar1) as Ar1'.
  pose proof (proj2 (Ao_re DT AOl S3 S3' Ra) _ No2 e1' e3' Ar2) as Ar2'.
  destruct (pkg_next_R DT Dz S3' n2 s1 D2 n3 S4 _ KBF e1 e2 e3r e4r e5r) as (g1 & g2 & g3 & g4 & g5 & g6).
  destruct (pkg_next_R DT Dz S3' n2 s1 D2 n3 S4 _ KBF e1' e2' e3r' e4r' e5r') as (g1' & g2' & g3' & g4' & g5' & g6').
  assert (EvR1c : EvR (apR s1 (apR sp R1'))) by exact (EvR_ap s1 _ Hs1' (EvR_ap sp _ Hsp EvR1')).
  assert (EvR2c : EvR (apR s1 (apR sp R2'))) by exact (EvR_ap s1 _ Hs1' (EvR_ap sp _ Hsp EvR2')).
  assert (Hf1 : reqD DT (apR Sg R1') (apR S4 (apR s1 (apR sp R1')))).
  { eapply reqD_trans; [ exact e6 | ]. eapply reqD_trans; [ exact Br1 | exact g6 ]. }
  assert (HC : reqD DT (apR S4 (apR s1 (apR sp R1'))) (apR S4 (apR s1 (apR sp R2')))).
  { eapply reqD_trans; [ apply reqD_sym; exact Hf1 | ]. eapply reqD_trans; [ exact HE | ].
    eapply reqD_trans; [ exact e6' | ]. eapply reqD_trans; [ exact Br2 | exact g6' ]. }
  destruct (nf_pair DT D2 S4 n3 _ _ (proj2 Hk2) g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' EvR1c EvR2c HC)
    as (n1' & n2' & n3' & n4' & n5' & n6' & n7' & n8' & n9' & n10' & n11' & n12' & hC & Hszn).
  (* the rests at [AO2] after the leaf *)
  assert (Asl : forall y, old n2 y -> y `notin` AOl -> AoL AO2 (sT s1 y)).
  { intros y Oy Hy. assert (Hn : y `notin` ftv_typ T `union` ftv_typ T')
      by (intros C; exact (Hy (proj1 (SA y C)))).
    rewrite (Fx1 y Oy Hn). intros z Hz. split; cbn; [ | fsetdec ]. intros C. assert (z = y) as -> by fsetdec.
    exact (Hy (proj1 (InA2 y Hz))). }
  pose proof (Ao_ap DT AOl AO2 S3' n2 s1 D2 n3 S4 (PkgF_PkgD DT _ _ _ _ _ _ _ KBF) Asl
                (fun q0 Oq0 => ltac:(rewrite (Fq1' q0 Oq0); exact I))) as [_ ApR2].
  pose proof (proj2 (Ao_nf DT AO2 D2 S4 (proj2 Hk2)) _ (ApR2 _ e1 e2 Ar1')) as AoN1.
  pose proof (proj2 (Ao_nf DT AO2 D2 S4 (proj2 Hk2)) _ (ApR2 _ e1' e2' Ar2')) as AoN2.
  (* the rest call is below the triple *)
  destruct (Base_apT _ _ _ _ _ T (proj1 Pp) ltac:(clear -I5; fsetdec) ltac:(clear -I6; fsetdec)) as (AX1 & S1 & S2).
  destruct (Base_apT _ _ _ _ _ T' (proj1 Pp) ltac:(clear -I5; fsetdec) ltac:(clear -I6; fsetdec)) as (AX2 & S1' & S2').
  destruct (OldS_img _ _ _ _ _ (proj1 Pp)) as (Oi1 & Oi2).
  assert (P1 : Prog n2 n3 s1 (imgT sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                             (imgR sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))).
  { apply (unify_atoms_progress_nf _ Dz (apT sp T) (apT sp T') n2 s1 D2 n3 EB0 Hd0' EvB EvB' AX1 AX2);
      [ clear -S1 S1'; fsetdec | clear -S2 S2'; fsetdec | exact Oi1 | exact Oi2 ]. }
  pose proof (Prog_chain _ _ _ _ _ _ _ _ _ Pp P1 (fun y H => H) (fun y H => H)) as P01.
  assert (I7 : ftv_row R1' `union` ftv_row R2' [<=] ftv_row R1 `union` ftv_row R2) by (clear -G5 W1; fsetdec).
  assert (I8 : frv_row R1' `union` frv_row R2' [<=] frv_row R1 `union` frv_row R2) by (clear -G6 W2; fsetdec).
  pose proof (nuR_prog _ _ _ _ _ _ _ P01 I7 I8) as Nle.
  pose proof (nuR_nf D2 (apR s1 (apR sp R1')) (apR s1 (apR sp R2'))) as Nnf.
  rewrite !apR_comp in Nnf.
  assert (HmR : rsz (apR Sg R1') <= m).
  { subst R1. rewrite apR_Maybe in Hm. cbn [rsz] in Hm. rewrite HPb' in Hm. cbn [is_abs] in Hm. exact Hm. }
  assert (Hsz : rsz (apR S4 (nfR D2 (apR s1 (apR sp R1')))) = rsz (apR Sg R1')).
  { rewrite Hszn. symmetry. exact (reqD_rsz _ _ _ Hf1). }
  assert (Bl : Below3 (nuR (nfR D2 (apR s1 (apR sp R1'))) (nfR D2 (apR s1 (apR sp R2'))))
                 (rsz (apR S4 (nfR D2 (apR s1 (apR sp R1')))))
                 (rlen (nfR D2 (apR s1 (apR sp R1'))) + rlen (nfR D2 (apR s1 (apR sp R2')))) v m k).
  { unfold Below3. rewrite Hsz.
    destruct (Nat.lt_ge_cases (nuR (nfR D2 (apR s1 (apR sp R1'))) (nfR D2 (apR s1 (apR sp R2')))) v)
      as [Hlt|Hge]; [ left; exact Hlt | right ].
    rewrite !apR_comp in Hge |- *.
    assert (Ren : RenInj (scomp s1 sp) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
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
    2:{ exfalso. rewrite apR_id in Hc. rewrite (rw_found_lacks _ _ _ _ _ _ _ _ _ _ _ Sg Er Hraw LR2 ltac:(rewrite HqB'; reflexivity)) in Hc.
        discriminate Hc. }
    subst R1. cbn [rlen] in Hk.
    split; [ lia | ].
    destruct (Nat.eq_dec (rsz (apR Sg R1')) m) as [Heq|Hne]; [ right; split; [ exact Heq | lia ] | left; lia ]. }
  destruct (Ptw_ap E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ Pt2 KBF) as [_ A2R].
  pose proof (proj2 (hsim_re DT E Sd Sr AOl ht hr Dz S3 S3' Rt) _ _ No1 HRa) as HRa'.
  pose proof (proj2 (hsim_re DT E Sd Sr AOl ht hr Dz S3 S3' Rt) _ _ No2 HR2s) as HR2s'.
  destruct (A2R _ _ HRa' ORa e2) as [HRb ORb].
  destruct (A2R _ _ HR2s' OR2s e2') as [HRb' ORb'].
  pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb) as HRc.
  pose proof (proj2 (hsim_nf E ht2 hr2 D2 DT Sd Sr S4 Hub) _ _ HRb') as HRc'.
  destruct (rok_rm _ _ _ _ _ _ _ _ _ _ _ _ _ _ sid Er eq_refl O2') as (_ & _ & OR2i). rewrite apR_id in OR2i.
  assert (FcN : forall Y, PosR PA Y -> atR n Y -> FcR Dz Cf Y -> FcR D2 (fun b => apT s1 (Cj b)) (nfR D2 (apR s1 (apR sp Y)))).
  { intros Y OY AY FY. apply (proj2 (FcT_nf D2 _)). rewrite apR_comp. exact (FaR Y OY AY FY). }
  destruct (proj2 IHA AO2 D2 S4 (nfR D2 (apR s1 (apR sp R1'))) (nfR D2 (apR s1 (apR sp R2'))) n3
              ht2 hr2 PA2 (grest GR l) (fun b => apT s1 (Cj b)) Bl
              (fun x Hx => old_le n2 n3 x Le23 (Old2 x (proj1 (InA2 x Hx)))) HAp2 AoN1 AoN2
              Hd2 Hss2 Hk2 (snb_nf D2 S4 _ g5')
              n1' n2' n3' n4' n5' n6' n7' n8' n9' n10' n11' n12' hC
              (conj HRc (conj HRc' (conj (Pos_nf _ _ _ ORb) (Pos_nf _ _ _ ORb'))))
              (FcN _ OR1s AR1' (FmR _ (proj2 (proj2 Fc1))))
              (FcN _ OR2i F7 (FmR _ (fc_rw_rest D Cf l _ D R2 n _ _ R2' D n Er Hraw Fc2))))
    as (Sg4 & s2 & D3 & n4 & S5 & ht3 & hr3 & PA3 & Ro2 & EC & KC & Pt3 & (C3 & Wr)).
  pose proof (FcStepW_seq E DT Sd Sr Dz S3' n2 s1 D2 n3 S4 Sg4 s2 D3 n4 S5 PA PA2 ht ht2 hr hr2 Cj _ C3 KBF Pt2 KC (FcLeaf_W PA Cj s1 D2 n2 Fl) Wr)
    as W12.
  (* pull back through the leaf, then through the presence call *)
  destruct (pull_step DT E Sd Sr Hub Dz S3' n2 s1 D2 n3 S4 AOl AO2 PA PA2 PA3 ht ht2 ht3 hr hr2 hr3 Sg4 s2 D3 n4 S5
              Rk3 KBF Pt2 St1 HApl HAp2 Ro2 KC Pt3) as (Sg5 & Ro5 & Pk5 & Pt5).
  pose proof (ReOk_trans _ _ _ _ _ _ Ro Ro5) as Ro35.
  pose proof (PkgF_comp DT _ _ _ _ _ _ _ _ _ _ _ LP0 K01) as Kpre.
  pose proof (Ptw_comp E DT Sd Sr Hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (Ptw_id E DT Sd Sr D Dz PA ht hr n Sg) LP0 Pt1 K01) as Ptpre.
  assert (St2 : AoStep DT AO AOl Sg n (scomp (scomp sp sid) sid) S3).
  { refine (conj HAo (conj _ (conj _ (conj _ _)))).
    - intros x Ox. change (sT (scomp (scomp sp sid) sid) x) with (sT sp x).
      destruct (AtomSetProperties.In_dec x AOl) as [Hl|Hl]; [ left; exact (Ll x Hl) | right ].
      apply (proj1 (Ao_disj DT AOl S3)). exact (Asp AOl AlSub x Hl).
    - intros q0 _. change (sR (scomp (scomp sp sid) sid) q0) with (sR sp q0). rewrite (proj1 Sh q0). exact I.
    - intros x _. change (sT (scomp (scomp sp sid) sid) x) with (sT sp x).
      destruct (proj1 (proj2 Sh) x) as [Ey|[_ [(z & _ & Ey)|(Ey & _)]]]; rewrite Ey; exact I.
    - intros q0 _. change (sR (scomp (scomp sp sid) sid) q0) with (sR sp q0). rewrite (proj1 Sh q0). exact I. }
  destruct (pull_step DT E Sd Sr Hub D Sg n _ Dz n2 S3 AO AOl PA PA PA3 ht ht ht3 hr hr hr3 Sg5 _ D3 n4 S5
              Hkr Kpre Ptpre St2 HAp HApl Ro35 Pk5 Pt5) as (Sg6 & Ro6 & Pk6 & Pt6).
  rewrite En2 in W12.
  assert (Rk2 : rkres Dz D3 (sR (scomp s2 s1))).
  { destruct KC as ((_ & Kr & Rk & _) & _). exact (rkres_comp Dz D2 D3 s1 s2 Rk1 Kr Rk). }
  assert (Meet2 : teqD D3 (apT (scomp s2 s1) (nfT Dz (apT sp T))) (apT (scomp s2 s1) (nfT Dz (apT sp T')))).
  { rewrite <- !apT_comp. destruct KC as ((_ & _ & Rk & _) & _). exact (teqD_ap D2 D3 (sT s2) (sR s2) _ _ Rk Meet1). }
  pose proof (Jc _ D3 C3 Rk2 Meet2 W12) as Wall.
  exists Sg6, (scomp s2 (scomp s1 (scomp sp sid))), D3, n4, S5, ht3, hr3, PA3.
  refine (conj Ro6 (conj _ (conj _ (conj _ (ex_intro _ C3 (FcStepW_ext _ _ _ _ _ _ _ _ _ Wall)))))).
  4,5: intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
  - eapply Stable_mono;
      [ | exact (Stable_below _ (Stable_and _ _ (ex_intro _ f0 EA) (Stable_and _ _ (ex_intro _ f1 EB1) EC))) ].
    intros [|f] Hf; [ contradiction | ]. destruct Hf as (Ha & Hb & Hcc).
    refine (unify_rD_rw f D R1 R2 n l (typ_Var p) T R1' (typ_Var q) T' R2' sid Dz n sp Dz n2 s1 D2 n3 s2 D3 n4
              Hh eq_refl Hn1 Hn2 ErD _ _ _).
    + rewrite apT_id. exact Ha.
    + rewrite apT_id. exact Hb.
    + rewrite !apR_id. exact Hcc.
  - refine (PkgF_ext DT _ _ _ _ _ _ _ _ _ _ Pk6); intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
  - refine (Ptw_ext DT E Sd Sr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pt6); intros; rewrite ?scomp_assocT, ?scomp_assocR; reflexivity.
Qed.

End Arm.
