(* Completeness of algorithm W, stage 7.10a: a recursive group over the fragment
   (docs/design/phase7-proof-plan.md).

   The derivation's rule ([CQ_Letrec], GoatCompleteQ.v) types the group's members
   in the environment that gives the group's generalized atoms their sorts and
   kinds ([LEnv] with the unit type pinning nothing), with the group's name
   bound at the monotype of its row, and the body at the scheme [gen] reads off.
   Like [CQ_Let] it takes the premise's data as functions of a finite set [B] the
   generalized atoms avoid.

   [Q_letrec_core] reads the data at one [B].  The run gives each member a fresh
   variable ([group_row]); the state is extended with the derivation's types for
   them ([QS_fresh_list], GoatCompleteQTagLib.v) and the name's binding, the
   members run from there ([QFields]), [unify_grp_cpl] (GoatCompleteQGrp.v)
   meets each member with its variable, and the body runs from the state
   extended by the generalized group, as for a [let].  [gen_mono_ctxQ] compares
   the derivation's scheme with the run's, which generalizes over the context
   without a pinning binding.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatMu.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferGen.
Require Import Goat.GoatInferRec.
Require Import Goat.GoatInferW.
Require Import Goat.GoatHeld.
Require Import Goat.GoatHeldSound.
Require Import Goat.GoatInferSound.
Require Import Goat.GoatClose.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteGen.
Require Import Goat.GoatCompleteMono.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteEr.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteCore.
Require Import Goat.GoatCompleteLive.
Require Import Goat.GoatCompleteBound.
Require Import Goat.GoatCompleteSchT.
Require Import Goat.GoatCompleteMonoT.
Require Import Goat.GoatCompleteCtxT.
Require Import Goat.GoatCompleteSchQ.
Require Import Goat.GoatCompleteCtxW.
Require Import Goat.GoatCompleteCtxP.
Require Import Goat.GoatCompleteDoneQ.
Require Import Goat.GoatCompleteNvU.
Require Import Goat.GoatCompleteQKit.
Require Import Goat.GoatCompleteQCases.
Require Import Goat.GoatCompleteQCases3.
Require Import Goat.GoatCompleteQRec.
Require Import Goat.GoatCompleteQTagLib.
Require Import Goat.GoatCompleteLetP.
Require Import Goat.GoatCompleteLetM.
Require Import Goat.GoatCompleteLetQ.
Require Import Goat.GoatCompleteLetG.
Require Import Goat.GoatCompleteLetH.
Require Import Goat.GoatCompleteGrp.
Require Import Goat.GoatCompleteQGrp.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* [gen_mono_letQ] for any pair of contexts the run's and the derivation's generalizations are over:
   the group generalizes over the context itself. *)
Lemma gen_mono_ctxQ : forall (Dd D1 : denv) (S2 : sub) (Gp Gq : ctx) (Ta T1 : typ)
  (k : sort_fn) (rk : rkind_fn),
  frozenE S2 Gp Gq -> pf Ta -> ps S2 Ta -> nv Ta -> pf T1 -> teq T1 (apT S2 Ta) -> Drow D1 ->
  (forall b, b `in` s_tq (gen_ren D1 Gp Ta) -> sT S2 b = typ_Var b) ->
  (forall r, r `in` s_rq (gen_ren D1 Gp Ta) -> sR S2 r = row_Var r) ->
  (forall a, a `in` ftv_ctx Gp -> EvT (sT S2 a)) ->
  (forall r, r `in` frv_ctx Gp -> EvR (sR S2 r)) ->
  (forall a, a `in` ftv_typ Ta -> EvT (sT S2 a)) ->
  (forall r, r `in` frv_typ Ta -> EvR (sR S2 r)) ->
  (forall b, b `in` ftv_typ Ta -> NQ (D1 b) -> forall R, sT S2 b <> typ_Record R) ->
  (forall b, b `in` ftv_typ Ta ->
     sat (extr (ext Dd (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx Gq)) k)
               (AtomSetImpl.diff (frv_typ T1) (frv_ctx Gq)) rk) (dsort D1 b) (sT S2 b)) ->
  (forall r, r `in` frv_typ Ta ->
     rkok (extr (ext Dd (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx Gq)) k)
                (AtomSetImpl.diff (frv_typ T1) (frv_ctx Gq)) rk) (drk D1 r) (sR S2 r)) ->
  sch_leQ PQ Dd (gen Gq T1 k rk) (apS S2 (gen_ren D1 Gp Ta)).
Proof.
  intros Dd D1 S2 Gp Gq Ta T1 k rk Hfz Hpf Hps Hnv HpT1 Hteq Hdrow HFt HFr HEt HEr HEt' HEr' HNN Hk Hr.
  assert (Hpe : pf (erT (apT S2 Ta))).
  { exact (proj1 (proj1 teq_pf_er T1 (apT S2 Ta) Hteq) (proj1 pf_er T1 HpT1)). }
  destruct (proj1 (pf_img S2) Ta Hpf Hps Hpe) as [Hpa Hpr].
  assert (HPt : forall a, a `in` ftv_typ Ta -> PL (sT S2 a)).
  { intros a Ha. exact (conj (HEt' a Ha) (pf_lct _ (Hpa a Ha))). }
  assert (HPr : forall r, r `in` frv_typ Ta -> EvR (sR S2 r) /\ lcr 0 (erR (sR S2 r))).
  { intros r Hr0. exact (conj (HEr' r Hr0) (prf_lcr _ (Hpr r Hr0))). }
  pose proof (gen_monoT PL Dd D1 S2 Gp Gq Ta T1 k rk (fun X H => proj2 H) (fun X H => proj1 H) PL_er PL_var PL_ap
                Hfz Hpf Hps Hteq HFt HFr HEt HEr HPt HPr Hk Hr) as (A & B & _).
  refine (conj A (conj B _)).
  intros D' Hd Hdr T (st' & sr' & (t1 & t2 & t3 & t4 & t5 & t6 & t7 & t8) & Hrs & Hnn & Hpi).
  pose proof Hfz as Hfzp.
  destruct (gmT_inst_w PL Dd D1 S2 Gp Gq Ta T1 k rk (fun X H => proj2 H) (fun X H => proj1 H) PL_er PL_var PL_ap
              Hfzp Hpf Hps Hteq HFt HFr HEt HEr HPt HPr Hk Hr D' T st' sr' Hd Hdr t1 t2 t3 t4 t5 t6
              (fun a Ha => conj (proj1 (t7 a Ha)) (proj1 er_lc _ 0 (proj1 t6 a)))
              (fun r Hr0 => proj1 (t8 r Hr0)))
    as (st & sr & (a1 & a2 & a3 & a4 & a5 & a6 & a7) & Ht & Hst & Hsr).
  set (sc := gen_ren D1 Gp Ta) in *.
  assert (HimgT : forall b, b `in` ftv_typ Ta -> pf (ap_typ st' sr' (erT (sT S2 b)))).
  { intros b Hb. apply (proj1 (GoatCompleteRfRows.pf_ap (Sub st' sr'))); [ exact (Hpa b Hb) | | ].
    - intros c _. cbn [sT]. destruct (in_dec_set c (s_tq (gen Gq T1 k rk))) as [Hq|Hq].
      + exact (proj2 (t7 c Hq)).
      + rewrite (t1 c Hq). exact I.
    - intros q _. cbn [sR]. destruct (in_dec_set q (s_rq (gen Gq T1 k rk))) as [Hq|Hq].
      + exact (proj2 (t8 q Hq)).
      + rewrite (t2 q Hq). exact I. }
  assert (HimgR : forall r, r `in` frv_typ Ta -> prf (ap_row st' sr' (erR (sR S2 r)))).
  { intros r Hr0. apply (proj2 (GoatCompleteRfRows.pf_ap (Sub st' sr'))); [ exact (Hpr r Hr0) | | ].
    - intros c _. cbn [sT]. destruct (in_dec_set c (s_tq (gen Gq T1 k rk))) as [Hq|Hq].
      + exact (proj2 (t7 c Hq)).
      + rewrite (t1 c Hq). exact I.
    - intros q _. cbn [sR]. destruct (in_dec_set q (s_rq (gen Gq T1 k rk))) as [Hq|Hq].
      + exact (proj2 (t8 q Hq)).
      + rewrite (t2 q Hq). exact I. }
  exists (ap_typ st sr (s_body (apS S2 sc))). split; [ | exact Ht ].
  exists st, sr.
  refine (conj (conj a1 (conj a2 (conj eq_refl (conj a3 (conj a4 (conj a5 (conj _ _))))))) (conj _ (conj _ _))).
  - intros a Ha. cbn [apS s_tq] in Ha. apply gen_ren_tq in Ha. destruct Ha as (b & Hb & ->).
    pose proof (proj1 (In_la Gp Ta b) Hb) as (Hb' & _).
    refine (conj (proj1 (a6 _ _)) _).
    + cbn [apS s_tq]. apply gen_ren_tq. exists b. split; [ exact Hb | reflexivity ].
    + rewrite (Hst b Hb). exact (HimgT b Hb').
  - intros a Ha. cbn [apS s_rq] in Ha. apply gen_ren_rq in Ha. destruct Ha as (b & Hb & ->).
    pose proof (proj1 (In_lr Gp Ta b) Hb) as (Hb' & _).
    refine (conj (a7 _ _) _).
    + cbn [apS s_rq]. apply gen_ren_rq. exists b. split; [ exact Hb | reflexivity ].
    + rewrite (Hsr b Hb). exact (HimgR b Hb').
  - intros r Hr0. cbn [apS s_rq s_rk] in Hr0 |- *. apply gen_ren_rq in Hr0. destruct Hr0 as (q & Hq & ->).
    unfold sc. cbn [gen_ren s_rk]. rewrite (gen_rk_at D1 _ q Hq). exact (Hdrow q).
  - intros a Ha HQ R0 HR. cbn [apS s_tq] in Ha. apply gen_ren_tq in Ha. destruct Ha as (b & Hb & ->).
    pose proof (proj1 (In_la Gp Ta b) Hb) as (Hb' & _).
    unfold sc in HQ. cbn [apS s_sk gen_ren] in HQ. rewrite (gen_sk_at D1 _ b Hb) in HQ.
    rewrite (Hst b Hb) in HR.
    assert (Hcases : (exists c, sT S2 b = typ_Var c) \/ (exists R1, sT S2 b = typ_Record R1) \/
                     ((forall c, sT S2 b <> typ_Var c) /\ (forall R1, sT S2 b <> typ_Record R1))).
    { destruct (sT S2 b); first [ left; eexists; reflexivity | right; left; eexists; reflexivity
                                | right; right; split; intros; discriminate ]. }
    destruct Hcases as [(c & EX)|[(R1 & EX)|(Hv & Hr1)]].
    + rewrite EX in HR. cbn [erT] in HR. cbn in HR.
      destruct (in_dec_set c (s_tq (gen Gq T1 k rk))) as [Hq|Hq].
      * pose proof (Hk b Hb') as Hs. rewrite EX in Hs. cbn [sat] in Hs.
        assert (Hq' := Hq). cbn [gen s_tq] in Hq'.
        rewrite extr_dsort in Hs. rewrite (ext_in _ _ _ _ Hq') in Hs.
        destruct (finer_NQ _ _ Hs HQ) as [HN|HL].
        -- exact (Hnn c Hq HN R0 HR).
        -- pose proof (t4 c Hq) as H4. cbn [gen s_sk] in H4. rewrite HL, HR in H4. exact H4.
      * rewrite (t1 c Hq) in HR. discriminate HR.
    + exact (HNN b Hb' HQ R1 EX).
    + exact (ap_typ_nonrec st' sr' (erT (sT S2 b)) (erT_novar _ Hv) (erT_norec _ Hr1) R0 HR).
  - intros a Ha Hq. exfalso. cbn [apS s_tq] in Ha. cbn [apS s_body] in Hq.
    pose proof (HFt a Ha) as Hfix.
    assert (Hr0 : qprT a (s_body sc)).
    { refine (proj1 (qpr_ap_mut S2 a Hfix) _ (pf_gen_ren D1 Gp Ta Hpf) _ _ Hq).
      - intros x Hx Hax. destruct (body_ftv D1 Gp Ta x Hx) as [Hxq|[Hxa Hxn]].
        + rewrite (HFt x Hxq) in Hax. simpl in Hax. apply AtomSetFacts.singleton_iff in Hax. exact Hax.
        + exfalso.
          assert (Hxc : x `in` ftv_ctx Gp).
          { destruct (in_dec_set x (ftv_ctx Gp)) as [H|H]; [ exact H | exfalso; apply Hxn; apply In_la; auto ]. }
          exact (ev_od a (proj1 (HEt x Hxc) a Hax) (gen_ren_od_t D1 Gp Ta a Ha)).
      - intros x Hx. destruct (body_frv D1 Gp Ta x Hx) as [Hxq|[Hxa Hxn]].
        + rewrite (HFr x Hxq). simpl. intro H. exfalso. revert H. fsetdec.
        + intro Hax. exfalso.
          assert (Hxc : x `in` frv_ctx Gp).
          { destruct (in_dec_set x (frv_ctx Gp)) as [H|H]; [ exact H | exfalso; apply Hxn; apply In_lr; auto ]. }
          exact (ev_od a (proj1 (HEr x Hxc) a Hax) (gen_ren_od_t D1 Gp Ta a Ha)). }
    exact (proj1 nv_noqpr _ (nv_gen_ren D1 Gp Ta Hnv) a Hr0).
Qed.

Lemma frozenE_pin_r : forall S Gp Gq Tm, frozenE S Gp Gq -> frozenE S Gp (pin_ctx Tm Gq).
Proof.
  intros S Gp Gq Tm [H1 H2]. split.
  - intros a Ha. destruct (H1 a Ha) as [A B]. rewrite ftv_pin_ctx, frv_pin_ctx. split; intros y Hy;
      [ apply AtomSetFacts.union_iff; right; exact (A y Hy) | apply AtomSetFacts.union_iff; right; exact (B y Hy) ].
  - intros r Hr. destruct (H2 r Hr) as [A B]. rewrite ftv_pin_ctx, frv_pin_ctx. split; intros y Hy;
      [ apply AtomSetFacts.union_iff; right; exact (A y Hy) | apply AtomSetFacts.union_iff; right; exact (B y Hy) ].
Qed.

Lemma Q_letrec_core : forall Dd Gd fs e2 T2 R (k : sort_fn) (rk : rkind_fn) (B : atoms) L LR D n Sg G,
  is_fn_group fs = true -> PQ (typ_Record R) -> rll (flabs fs) R ->
  (forall a, a `in` LVt Gd typ_Unit (typ_Record R) -> a `notin` B) ->
  (forall r, r `in` LVr Gd typ_Unit (typ_Record R) -> r `notin` B) ->
  limgT Sg L LR [<=] B -> limgR Sg L LR [<=] B ->
  (forall p, p `notin` dom Gd `union` fv_fields fs ->
     QFields (LEnv Dd Gd typ_Unit (typ_Record R) k rk) ((p ~ sch_mono (typ_Record R)) ++ Gd)
       (open_fields_wrt_exp fs (e_fvar_f p)) R) ->
  (forall x, x `notin` dom Gd `union` fv_exp e2 ->
     QStmt Dd ((x ~ gen (pin_ctx typ_Unit Gd) (typ_Record R) k rk) ++ Gd) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  QS Dd Gd L LR D n Sg G -> DoneQ L LR Dd G (e_letrec fs e2) D n Sg T2.
Proof.
  intros Dd Gd fs e2 T2 R k rk B L LR D n Sg G Hfg HPQ Hrll HBt HBr Hlt Hlr IHf IH2 HQ.
  set (T1 := typ_Record R) in *.
  set (Vt := LVt Gd typ_Unit T1) in *. set (Vr := LVr Gd typ_Unit T1) in *.
  set (Dg := LEnv Dd Gd typ_Unit T1 k rk) in *.
  assert (HdT : forall c, c `notin` Vt -> Dg c = Dd c).
  { intros c Hc. unfold Dg, LEnv. rewrite extr_dsort. exact (ext_out _ _ _ _ Hc). }
  assert (HdR : forall r, r `notin` Vr -> drk Dg r = drk Dd r).
  { intros r Hr. unfold Dg, LEnv. rewrite extr_out by exact Hr. apply ext_drk. }
  assert (HPinT : forall a, a `in` ftv_ctx (pin_ctx typ_Unit Gd) -> a `notin` Vt).
  { intros a Ha Hv. unfold Vt, LVt in Hv. apply AtomSetFacts.diff_iff in Hv. exact (proj2 Hv Ha). }
  assert (HPinR : forall a, a `in` frv_ctx (pin_ctx typ_Unit Gd) -> a `notin` Vr).
  { intros a Ha Hv. unfold Vr, LVr in Hv. apply AtomSetFacts.diff_iff in Hv. exact (proj2 Hv Ha). }
  assert (HGdT : forall a, a `in` ftv_ctx Gd -> a `notin` Vt).
  { intros a Ha. apply HPinT. apply (proj2 (ftv_pin_ctx typ_Unit Gd a)). apply AtomSetFacts.union_iff. right. exact Ha. }
  assert (HGdR : forall a, a `in` frv_ctx Gd -> a `notin` Vr).
  { intros a Ha. apply HPinR. apply (proj2 (frv_pin_ctx typ_Unit Gd a)). apply AtomSetFacts.union_iff. right. exact Ha. }
  pose proof (AvF_init L LR Sg) as HAv0.
  assert (HQg : QS Dg Gd L LR D n Sg G).
  { refine (QS_env Dd Dg Gd L LR D n Sg G (limgT Sg L LR) (limgR Sg L LR) HQ HAv0 _ _ _ _).
    - intros c Hc. apply HdT. intro Hv. exact (HBt c Hv (Hlt c Hc)).
    - intros r Hr. apply HdR. intro Hv. exact (HBr r Hv (Hlr r Hr)).
    - intros a Ha. apply HdT. exact (HGdT a Ha).
    - intros r Hr. apply HdR. exact (HGdR r Hr). }
  (* the members' state: a fresh atom for each member, and the name bound to their row *)
  set (Us := rtys R).
  assert (Hlen : length Us = nfields fs) by (unfold Us; rewrite (rll_length _ _ Hrll), length_flabs; reflexivity).
  pose proof (PQ_rtys _ _ Hrll HPQ) as HFa.
  pose proof (QS_fresh_list Dg Gd LR D G Us n L Sg HQg HFa) as HQx.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & HG & HGL & HPS & HC & HNG).
  set (p := fresh_var G (e_rec fs)).
  assert (Hp : p `notin` dom Gd `union` fv_fields fs).
  { rewrite (CIP_dom _ _ _ _ _ HC). pose proof (fresh_var_notin_dom G (e_rec fs)) as H1.
    pose proof (fresh_var_notin_fv G (e_rec fs)) as H2. simpl in H2. fsetdec. }
  set (R0 := group_row fs n).
  set (Sx := supds Sg n Us). set (Lx' := Lx n Us L).
  assert (HR0 : apR Sx R0 = R) by exact (apR_supds_group fs R n Sg Hrll).
  assert (HU1e : EvT (typ_Record R0)) by exact (proj2 (EvT_Record _) (EvR_group_row fs n)).
  assert (HU1f : ftv_typ (typ_Record R0) [<=] Lx') by exact (ftv_group_Lx fs Us n L Hlen).
  assert (HU1r : frv_typ (typ_Record R0) [<=] LR).
  { intros y Hy. exfalso. pose proof (frv_group_row fs n y Hy) as H. revert H. fsetdec. }
  assert (HQp : QS Dg ((p ~ sch_mono T1) ++ Gd) Lx' LR D (n + length Us) Sx ((p ~ sch_mono (typ_Record R0)) ++ G)).
  { refine (QS_bind Dg Gd Lx' LR D (n + length Us) Sx G p (typ_Record R0) T1 HQx (pf_group_row fs n) _ HU1e HU1f HU1r
              (ps_group_row Sx fs n) (nv_group_row fs n) _).
    - rewrite Hlen. exact (atT_group_row fs n).
    - change (apT Sx (typ_Record R0)) with (typ_Record (apR Sx R0)). rewrite HR0. apply teq_refl. }
  destruct (IHf p Hp Lx' LR D (n + length Us) Sx ((p ~ sch_mono (typ_Record R0)) ++ G) HQp)
    as (s1 & D1 & n1 & Sa & R1 & fs1 & St1 & Sem1x & HN1 & Hnv1 & FTa & Heq1 & Hg1).
  assert (Sem1 : SemW evA evA L LR Dg Sg n s1 D1 n1 Sa) by exact (SemW_unfresh_list Us LR Dg n L Sg s1 D1 n1 Sa Hlo Sem1x).
  destruct St1 as [f1 Hf1]. pose proof (Hf1 f1 (le_n f1)) as Ei1.
  destruct (infer_fields_flabs _ _ _ _ _ _ _ _ _ _ _ _ Ei1) as [Hfl1 Hrl1].
  pose proof (infer_fields_no_meth _ _ _ _ _ _ _ _ _ _ _ _ Ei1) as Hnm1.
  unfold open_fields_wrt_exp in Hfl1, Hrl1. rewrite flabs_open in Hfl1, Hrl1.
  assert (St1 : Stable (fun f => infer_fields true f D ((p ~ sch_mono (typ_Record R0)) ++ G)
                                   (open_fields_wrt_exp fs (e_fvar_f p)) (n + nfields fs) = Some (s1, D1, R1, n1, fs1, nil))).
  { exists f1. intros f Hf. rewrite <- Hlen. exact (Hf1 f Hf). }
  (* the members against their fresh variables *)
  pose proof (QS_next Dg ((p ~ sch_mono T1) ++ Gd) Lx' LR D (n + length Us) Sx ((p ~ sch_mono (typ_Record R0)) ++ G)
                s1 D1 n1 Sa (typ_Record R1) HQp Sem1x HN1 FTa) as HQ1x.
  pose proof (QS_next Dg Gd L LR D n Sg G s1 D1 n1 Sa (typ_Record R1) HQg Sem1 HN1 FTa) as HQ1.
  set (L1x := lnT s1 Lx' LR (typ_Record R1)) in *. set (LR1x := lnR s1 Lx' LR (typ_Record R1)) in *.
  set (L1 := lnT s1 L LR (typ_Record R1)) in *. set (LR1 := lnR s1 L LR (typ_Record R1)) in *.
  pose proof (FrQ_ap Lx' LR Dg Sx (n + length Us) s1 D1 n1 Sa (typ_Record R0) Sem1x HU1f HU1r (pf_group_row fs n)
                (ps_group_row Sx fs n) HU1e) as FX.
  pose proof (ftv_apT_limg s1 Lx' LR (typ_Record R0) HU1f HU1r) as (LX & LXr).
  pose proof (SemW_factor evA evA Lx' LR Dg Sx (n + length Us) s1 D1 n1 Sa (typ_Record R0) Sem1x HU1f HU1r) as FaX.
  pose proof (teq_rec_inv _ _ (FaX : teq (typ_Record (apR Sx R0)) (typ_Record (apR Sa (apR s1 R0))))) as QX.
  rewrite HR0 in QX.
  assert (Hrl2 : rll (flabs fs1) (apR s1 R0)) by (rewrite Hfl1; exact (rll_ap s1 _ _ (rll_group_row fs n))).
  assert (Hrl1' : rll (flabs fs1) R1) by (rewrite Hfl1; exact Hrl1).
  destruct (unify_grp_cpl fs1 Hnm1 Dg _ _ L1x LR1x D1 n1 Sa R1 (apR s1 R0) HQ1x Hrl1' Hrl2 (proj1 FTa) (proj1 FX)
              (ftv_lnT s1 Lx' LR (typ_Record R1)) (frv_lnR s1 Lx' LR (typ_Record R1))
              (fun y Hy => limgT_lnT s1 Lx' LR (typ_Record R1) y (LX y Hy))
              (fun y Hy => limgR_lnR s1 Lx' LR (typ_Record R1) y (LXr y Hy))
              (proj1 (proj2 (proj2 FTa))) (proj1 (proj2 (proj2 FX)))
              (req_trans _ _ _ Heq1 QX) Hnv1 (nv_apT s1 (typ_Record R0) HN1 (nv_group_row fs n)))
    as (s2 & D2 & n2 & S2 & St2 & Sem2x & HN2).
  assert (FaX1 : teq T1 (apT Sa (apT s1 (typ_Record R0)))).
  { change T1 with (typ_Record R). rewrite <- HR0. exact FaX. }
  assert (HL1sub : L1 [<=] L1x).
  { intros y Hy. unfold L1, L1x, lnT in *. apply AtomSetFacts.union_iff in Hy. apply AtomSetFacts.union_iff.
    destruct Hy as [Hy|Hy]; [ left; exact (limgT_mono s1 L Lx' LR LR (Lx_sub Us n L) (fun z Hz => Hz) y Hy) | right; exact Hy ]. }
  assert (HLR1sub : LR1 [<=] LR1x).
  { intros y Hy. unfold LR1, LR1x, lnR in *. apply AtomSetFacts.union_iff in Hy. apply AtomSetFacts.union_iff.
    destruct Hy as [Hy|Hy]; [ left; exact (limgR_mono s1 L Lx' LR LR (Lx_sub Us n L) (fun z Hz => Hz) y Hy) | right; exact Hy ]. }
  pose proof (FrQ_ap L1x LR1x Dg Sa n1 s2 D2 n2 S2 (apT s1 (typ_Record R0)) Sem2x
                (fun y Hy => limgT_lnT s1 Lx' LR (typ_Record R1) y (LX y Hy))
                (fun y Hy => limgR_lnR s1 Lx' LR (typ_Record R1) y (LXr y Hy))
                (proj1 FX) (proj1 (proj2 (proj2 FX))) (proj1 (proj2 (proj2 (proj2 FX))))) as FY2.
  pose proof (SemW_factor evA evA L1x LR1x Dg Sa n1 s2 D2 n2 S2 (apT s1 (typ_Record R0)) Sem2x
                (fun y Hy => limgT_lnT s1 Lx' LR (typ_Record R1) y (LX y Hy))
                (fun y Hy => limgR_lnR s1 Lx' LR (typ_Record R1) y (LXr y Hy))) as FaY.
  set (Ta := apT s2 (apT s1 (typ_Record R0))) in *.
  assert (Hteq0 : teq (apT S2 Ta) T1) by (apply teq_sym; exact (teq_trans _ _ _ FaX1 FaY)).
  assert (Hnvt : nv Ta) by exact (nv_apT s2 _ HN2 (nv_apT s1 (typ_Record R0) HN1 (nv_group_row fs n))).
  assert (Sem2 : SemW evA evA L1 LR1 Dg Sa n1 s2 D2 n2 S2) by exact (SemW_mono evA evA L1 L1x LR1 LR1x Dg Sa n1 s2 D2 n2 S2 HL1sub HLR1sub Sem2x).
  pose proof (QS_next Dg Gd L1 LR1 D1 n1 Sa (apC s1 G) s2 D2 n2 S2 Ta HQ1 Sem2 HN2 FY2) as QS2.
  pose proof (SemW_comp evA evA L LR L1 LR1 Dg Sg n s1 D1 n1 Sa s2 D2 n2 S2 Sem1 (limgT_lnT s1 L LR (typ_Record R1))
                (limgR_lnR s1 L LR (typ_Record R1)) Sem2) as Sem12.
  set (s12 := scomp s2 s1) in *.
  assert (HN12 : NvS s12) by exact (NvS_scomp _ _ HN2 HN1).
  destruct FY2 as (pTa & aTa & sTa & eTa & lTa).
  pose proof QS2 as (Hd1 & Hrow1 & Hlo1 & Hlro1 & HLE1 & HRE1 & HLv1 & HG1 & HGL1 & HPS1 & HC1 & HNG1).
  pose proof HQg as (_ & _ & _ & _ & HLEg & HREg & _ & HGg & HGLg & HPSg & HCg & _).
  destruct (CI_stepP PQ L LR Dg Sg n s12 D2 n2 S2 Gd G Sem12 HLEg HREg HCg HGg HGLg HPSg) as (_ & _ & HGLl & _).
  pose proof (AvF_limg _ _ _ _ _ _ _ _ _ _ _ _ _ HAv0 Sem12) as HAv1.
  set (G1 := apC s2 (apC s1 G)) in *.
  assert (HsG : apC s12 G = G1) by (unfold s12, G1; symmetry; apply apC_comp).
  rewrite HsG in HGLl.
  set (L2 := lnT s2 L1 LR1 Ta) in *. set (LR2 := lnR s2 L1 LR1 Ta) in *.
  assert (HftvL2 : ftv_typ Ta [<=] L2) by exact (ftv_lnT s2 L1 LR1 Ta).
  assert (HfrvL2 : frv_typ Ta [<=] LR2) by exact (frv_lnR s2 L1 LR1 Ta).
  destruct (limgW_chain s1 s2 L LR L1 LR1 L2 LR2 (limgT_lnT s1 L LR (typ_Record R1)) (limgR_lnR s1 L LR (typ_Record R1))
              (limgT_lnT s2 L1 LR1 Ta) (limgR_lnR s2 L1 LR1 Ta)) as [HlT HlR].

  (* the run's scheme *)
  destruct (gen_ren_scQ D2 G1 Ta n2 pTa aTa eTa) as (Hsc & Hscf & Hscr & Hscc & Hscrc).
  set (sc := gen_ren D2 G1 Ta) in *.
  assert (HWf : WfSch sc) by exact (proj1 Hsc).
  set (S1 := sfixS sc S2).
  assert (HS1t : forall y, y `in` L2 -> sT S1 y = sT S2 y).
  { intros y Hy. apply sfixS_tout. intro Hq. exact (ev_od y (HLE1 y Hy) ((proj1 HWf) y Hq)). }
  assert (HS1r : forall q, q `in` LR2 -> sR S1 q = sR S2 q).
  { intros q Hy. apply sfixS_rout. intro Hq. exact (ev_od q (HRE1 q Hy) ((proj1 (proj2 HWf)) q Hq)). }
  assert (HCd : CIP PQ Dd S2 Gd G1).
  { refine (CIP_env PQ Dg Dd S2 Gd G1 HC1 _ _).
    - intros a Ha. symmetry. apply HdT. exact (HGdT a Ha).
    - intros r Hr. symmetry. apply HdR. exact (HGdR r Hr). }
  assert (HCd' : CIP PQ Dd S1 Gd G1) by exact (CIP_agree PQ Dd S2 S1 Gd G1 L2 LR2 HCd HGL1 HS1t HS1r).
  assert (HEtS : forall a, a `in` L2 -> EvT (sT S1 a)).
  { intros a Ha. rewrite (HS1t a Ha). exact (LiveG_EvT _ _ _ _ _ HLv1 a Ha). }
  assert (HErS : forall q, q `in` LR2 -> EvR (sR S1 q)).
  { intros q Hq. rewrite (HS1r q Hq). exact (LiveG_EvR _ _ _ _ _ HLv1 q Hq). }
  destruct (GLiveP_ctx _ _ _ HGL1) as [HGc1 HGc2].
  assert (Hfz : frozenE S1 G1 Gd).
  { exact (CIP_frozen PQ Dd S1 Gd G1 n2 HCd' HG1 HNG1 (fun a Ha => HEtS a (HGc1 a Ha)) (fun r Hr => HErS r (HGc2 r Hr))). }
  pose proof (frozenE_pin_r S1 G1 Gd typ_Unit Hfz) as Hfzp.
  assert (HpsS : ps S1 Ta).
  { refine (proj1 (ps_agree S2 S1) Ta pTa _ sTa). intros x Hx. symmetry. apply HS1t. exact (HftvL2 x Hx). }
  assert (HTeq : teq T1 (apT S1 Ta)).
  { unfold S1. rewrite (sfixS_ev_ap sc S2 Ta HWf eTa). apply teq_sym. exact Hteq0. }
  assert (HkS : forall b, b `in` ftv_typ Ta -> sat Dg (dsort D2 b) (sT S1 b)).
  { intros b Hb. rewrite (HS1t b (HftvL2 b Hb)). exact (proj1 lTa b Hb). }
  assert (HrS : forall r, r `in` frv_typ Ta -> rkok Dg (drk D2 r) (sR S1 r)).
  { intros r Hr. pose proof (HfrvL2 r Hr) as Hr1. rewrite (HS1r r Hr1). exact (proj1 (proj2 lTa) r Hr). }
  assert (HNNS : forall b, b `in` ftv_typ Ta -> NQ (D2 b) -> forall R', sT S1 b <> typ_Record R').
  { intros b Hb HN R'. rewrite (HS1t b (HftvL2 b Hb)). exact (proj2 (proj2 (proj2 lTa)) b Hb HN R'). }
  assert (Hsch : sch_leQ PQ Dd (gen (pin_ctx typ_Unit Gd) T1 k rk) (apS S1 sc)).
  { refine (gen_mono_ctxQ Dd D2 S1 G1 (pin_ctx typ_Unit Gd) Ta T1 k rk Hfzp pTa HpsS Hnvt (proj2 HPQ) HTeq Hrow1 _ _ _ _ _ _
              HNNS HkS HrS).
    - intros b Hb. exact (sfixS_tin sc S2 b Hb).
    - intros r Hr. exact (sfixS_rin sc S2 r Hr).
    - intros a Ha. exact (HEtS a (HGc1 a Ha)).
    - intros r Hr. exact (HErS r (HGc2 r Hr)).
    - intros a Ha. exact (HEtS a (HftvL2 a Ha)).
    - intros r Hr. exact (HErS r (HfrvL2 r Hr)). }
  assert (Hsch2 : SchIP PQ Dd S1 (gen (pin_ctx typ_Unit Gd) T1 k rk) sc).
  { unfold SchIP. rewrite apS_sfixS_fixed; [ exact Hsch | intros q Hq; exact (sfixS_tin sc S2 q Hq)
                                                           | intros r Hr; exact (sfixS_rin sc S2 r Hr) ]. }
  (* the live sets of the body *)
  set (Lb := limgT s12 L LR `union` ftv_sch sc).
  set (LRb := limgR s12 L LR `union` frv_sch sc).
  assert (HscLb : ftv_sch sc [<=] Lb) by (intros y Hy; apply AtomSetFacts.union_iff; right; exact Hy).
  assert (HscRb : frv_sch sc [<=] LRb) by (intros y Hy; apply AtomSetFacts.union_iff; right; exact Hy).
  assert (HlimLb : limgT s12 L LR [<=] Lb) by (intros y Hy; apply AtomSetFacts.union_iff; left; exact Hy).
  assert (HlimRb : limgR s12 L LR [<=] LRb) by (intros y Hy; apply AtomSetFacts.union_iff; left; exact Hy).
  assert (HLbL1 : Lb [<=] L2).
  { intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy];
      [ exact (HlT y Hy) | exact (HftvL2 y (Hscf y Hy)) ]. }
  assert (HLRbLR1 : LRb [<=] LR2).
  { intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy];
      [ exact (HlR y Hy) | exact (HfrvL2 y (Hscr y Hy)) ]. }
  assert (HAvb : AvF (limgT Sg L LR `union` ftv_ctx (pin_ctx typ_Unit Gd)) (limgR Sg L LR `union` frv_ctx (pin_ctx typ_Unit Gd))
                   Lb LRb S1).
  { split.
    - intros x Hx. apply AtomSetFacts.union_iff in Hx. destruct Hx as [Hx|Hx].
      + destruct (proj1 HAv1 x Hx) as [A1 A2]. rewrite (HS1t x (HlT x Hx)). split;
          [ intros y Hy; apply AtomSetFacts.union_iff; left; exact (A1 y Hy)
          | intros y Hy; apply AtomSetFacts.union_iff; left; exact (A2 y Hy) ].
      + destruct (proj1 Hfzp x (Hscc x Hx)) as [A1 A2]. split;
          [ intros y Hy; apply AtomSetFacts.union_iff; right; exact (A1 y Hy)
          | intros y Hy; apply AtomSetFacts.union_iff; right; exact (A2 y Hy) ].
    - intros q Hq. apply AtomSetFacts.union_iff in Hq. destruct Hq as [Hq|Hq].
      + destruct (proj2 HAv1 q Hq) as [A1 A2]. rewrite (HS1r q (HlR q Hq)). split;
          [ intros y Hy; apply AtomSetFacts.union_iff; left; exact (A1 y Hy)
          | intros y Hy; apply AtomSetFacts.union_iff; left; exact (A2 y Hy) ].
      + destruct (proj2 Hfzp q (Hscrc q Hq)) as [A1 A2]. split;
          [ intros y Hy; apply AtomSetFacts.union_iff; right; exact (A1 y Hy)
          | intros y Hy; apply AtomSetFacts.union_iff; right; exact (A2 y Hy) ]. }
  assert (HaT : forall c, c `in` limgT Sg L LR `union` ftv_ctx (pin_ctx typ_Unit Gd) -> Dd c = Dg c).
  { intros c Hc. symmetry. apply HdT. apply AtomSetFacts.union_iff in Hc. destruct Hc as [Hc|Hc];
      [ intro Hv; exact (HBt c Hv (Hlt c Hc)) | exact (HPinT c Hc) ]. }
  assert (HaR : forall r, r `in` limgR Sg L LR `union` frv_ctx (pin_ctx typ_Unit Gd) -> drk Dd r = drk Dg r).
  { intros r Hc. symmetry. apply HdR. apply AtomSetFacts.union_iff in Hc. destruct Hc as [Hc|Hc];
      [ intro Hv; exact (HBr r Hv (Hlr r Hc)) | exact (HPinR r Hc) ]. }
  assert (HLvb : LiveG evA evA Lb LRb D2 Dd S1).
  { refine (LiveG_av evA evA Lb LRb D2 Dg Dd S1 _ _ _ HAvb HaT HaR).
    refine (LiveG_agree evA evA Lb LRb D2 Dg S2 S1 (LiveG_mono _ _ _ _ _ _ _ _ _ HLbL1 HLRbLR1 HLv1) _ _).
    - intros a Ha. exact (HS1t a (HLbL1 a Ha)).
    - intros q Hq. exact (HS1r q (HLRbLR1 q Hq)). }
  assert (HGLb : GLiveP Lb LRb G1) by exact (GLiveP_mono _ _ _ _ _ HlimLb HlimRb HGLl).
  assert (HPSb : GPsP S1 G1) by exact (GPsP_agree n2 L2 LR2 S2 S1 G1 HG1 HGL1 HS1t HPS1).
  assert (HQ0 : QS Dd Gd Lb LRb D2 n2 S1 G1).
  { exact (conj Hd1 (conj Hrow1 (conj (LOld_sub n2 Lb L2 HLbL1 Hlo1) (conj (LOld_sub n2 LRb LR2 HLRbLR1 Hlro1)
      (conj (LEv_sub Lb L2 HLbL1 HLE1) (conj (LEv_sub LRb LR2 HLRbLR1 HRE1) (conj HLvb
      (conj HG1 (conj HGLb (conj HPSb (conj HCd' HNG1))))))))))). }
  assert (Hx : fresh_var G1 e2 `notin` dom Gd `union` fv_exp e2).
  { rewrite (CIP_dom _ _ _ _ _ HC1). pose proof (dom_apC s2 (apC s1 G)) as Hdm. pose proof (dom_apC s1 G) as Hdm1.
    pose proof (fresh_var_notin_dom G1 e2). pose proof (fresh_var_notin_fv G1 e2). fsetdec. }
  set (x := fresh_var G1 e2) in *.
  pose proof (QS_bind_sch Dd Gd Lb LRb D2 n2 S1 G1 x (gen (pin_ctx typ_Unit Gd) T1 k rk) sc HQ0 Hsc HscLb HscRb
                (nv_gen_ren D2 G1 Ta Hnvt) Hsch2) as QSb.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH2 x Hx Lb LRb D2 n2 S1 ((x ~ sc) ++ G1) QSb))
    as (s3 & D3 & n3 & Sb & T & e2' & St3 & Sem3 & HN3 & Hnv3 & Fb & Heq3 & Hg3 & Hl3).
  assert (Sem1e : SemW evA evA L LR Dd Sg n s12 D2 n2 S2).
  { refine (SemW_av evA evA L LR Dg Dd Sg n s12 D2 n2 S2 (limgT Sg L LR) (limgR Sg L LR) Sem12 HAv1 _ _).
    - intros c Hc. symmetry. apply HdT. intro Hv. exact (HBt c Hv (Hlt c Hc)).
    - intros r Hr. symmetry. apply HdR. intro Hv. exact (HBr r Hv (Hlr r Hr)). }
  assert (Sem1' : SemW evA evA L LR Dd Sg n s12 D2 n2 S1).
  { refine (SemW_agree evA evA L LR Dd Sg n s12 D2 n2 S2 S1 Sem1e _ _).
    - intros y Hy. exact (HS1t y (HlT y Hy)).
    - intros q Hq. exact (HS1r q (HlR q Hq)). }
  destruct (SemW_sid_after evA evA L LR Dd Sg n s12 D2 n2 S1 Sem1') as (Sem1s & Hlsid1 & Hlsid2).
  refine (DoneQ_mk L LR Dd G (e_letrec fs e2) D n Sg T2 (scomp s3 (scomp sid s12)) D3 n3 Sb T
            (e_letrec (clf 0 p fs1) (cl 0 x e2')) _
            (SemW_comp evA evA L LR Lb LRb Dd Sg n (scomp sid s12) D2 n2 S1 s3 D3 n3 Sb Sem1s
               (fun y Hy => HlimLb y (Hlsid1 y Hy)) (fun y Hy => HlimRb y (Hlsid2 y Hy)) Sem3)
            (NvS_scomp _ _ HN3 (NvS_scomp _ _ NvS_sid HN12)) Hnv3 Fb Heq3 _ _).
  - pose proof (Stable_below _ (Stable_and _ _ St1 (Stable_and _ _ St2 St3))) as HSt. stable_run HSt.
    destruct Hf as (E1 & E2 & E3). cbn [infer]. rewrite Hfg.
    change (fresh_var G (e_rec fs)) with p. change (group_row fs n) with R0.
    rewrite E1, E2. cbn [apH map length]. rewrite dis_nil. cbv beta iota zeta.
    assert (HsC : apC (scomp sid s12) G = G1) by (rewrite <- apC_comp, apC_sid; exact HsG).
    assert (HsT : apT (scomp sid s12) (typ_Record R0) = Ta).
    { rewrite <- apT_comp, apT_sid. unfold s12, Ta. symmetry. apply apT_comp. }
    assert (HsR : apR (scomp sid (scomp s2 s1)) R0 = apR s2 (apR s1 R0)).
    { pose proof HsT as H. change (typ_Record (apR (scomp sid (scomp s2 s1)) R0) = typ_Record (apR s2 (apR s1 R0))) in H.
      injection H as H. exact H. }
    assert (HsC' : apC (scomp sid (scomp s2 s1)) G = apC s2 (apC s1 G)) by exact HsC.
    rewrite HsR, HsC'.
    change (typ_Record (apR s2 (apR s1 R0))) with Ta.
    change (apC s2 (apC s1 G)) with G1.
    change (gen_ren D2 G1 Ta) with sc.
    change (fresh_var G1 e2) with x.
    rewrite E3. reflexivity.
  - cbn [is_gen_value]. rewrite is_gen_clf, is_gen_cl, Hg1, Hg3, is_gen_open_fields_fvar, is_gen_open_fvar. reflexivity.
  - reflexivity.
Qed.

(* The derivation's premise is given for every finite set [B] of atoms; the case reads it at the
   atoms of the images of the live set. *)
Lemma Q_letrec : forall Dd Gd fs e2 T2 (Rf : atoms -> row) (kf : atoms -> sort_fn) (rkf : atoms -> rkind_fn),
  is_fn_group fs = true ->
  (forall B, PQ (typ_Record (Rf B))) ->
  (forall B, rll (flabs fs) (Rf B)) ->
  (forall B a, a `in` LVt Gd typ_Unit (typ_Record (Rf B)) -> a `notin` B) ->
  (forall B r, r `in` LVr Gd typ_Unit (typ_Record (Rf B)) -> r `notin` B) ->
  (forall B p, p `notin` dom Gd `union` fv_fields fs ->
     QFields (LEnv Dd Gd typ_Unit (typ_Record (Rf B)) (kf B) (rkf B)) ((p ~ sch_mono (typ_Record (Rf B))) ++ Gd)
       (open_fields_wrt_exp fs (e_fvar_f p)) (Rf B)) ->
  (forall B x, x `notin` dom Gd `union` fv_exp e2 ->
     QStmt Dd ((x ~ gen (pin_ctx typ_Unit Gd) (typ_Record (Rf B)) (kf B) (rkf B)) ++ Gd)
       (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  QStmt Dd Gd (e_letrec fs e2) T2.
Proof.
  intros Dd Gd fs e2 T2 Rf kf rkf Hfg HPQ Hrll Hv Hr IHf IH2 L LR D n Sg G HQ.
  set (B := limgT Sg L LR `union` limgR Sg L LR).
  exact (Q_letrec_core Dd Gd fs e2 T2 (Rf B) (kf B) (rkf B) B L LR D n Sg G Hfg (HPQ B) (Hrll B)
           (Hv B) (Hr B) (fun y Hy => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hy))
           (fun y Hy => proj2 (AtomSetFacts.union_iff _ _ _) (or_intror Hy)) (IHf B) (fun x Hx => IH2 B x Hx) HQ).
Qed.
