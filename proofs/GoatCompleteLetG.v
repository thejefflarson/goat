(* Completeness of algorithm W, stage 7.9g4: the generalizing [let]'s comparison over the fragment
   (docs/design/phase7-proof-plan.md).

   [gen_mono_letQ] is [gen_mono_letT] (GoatCompleteCtxT.v) read as [sch_leQ] (GoatCompleteSchQ.v):
   an instance of the derivation's generalization, in the image class [instQ], is convertible to
   an instance of the scheme the run builds, again in [instQ].  The comparison instance
   [gmT_inst_w] (GoatCompleteMonoT.v) builds names its images [ap_typ st' sr' (erT (sT S2 b))];
   this file shows each such image is in the fragment ([pf_img], GoatCompleteLetP.v), and that the
   run's scheme has the sorts, kinds and presence atoms [instQ] asks of an instance.

   - [PL]: the image predicate [gen_monoT] is run at, [EvT] with a closed representative.
   - [gen_mono_letQ]: the comparison.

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
Require Import Goat.GoatCompleteGen.
Require Import Goat.GoatCompleteMono.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteEr.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteLive.
Require Import Goat.GoatCompleteSchT.
Require Import Goat.GoatCompleteMonoT.
Require Import Goat.GoatCompleteCtxT.
Require Import Goat.GoatCompleteSchQ.
Require Import Goat.GoatCompleteNvU.
Require Import Goat.GoatCompleteLetP.
Require Import Goat.GoatCompleteLetM.
Require Import Goat.GoatCompleteLetQ.
Require Import Goat.GoatCompleteQKit.
Require Import Stdlib.Lists.List.
Import ListNotations.

Definition PL (X : typ) : Prop := EvT X /\ lct 0 (erT X).

Lemma PL_er : forall X, PL X -> PL (erT X).
Proof. intros X [H1 H2]. exact (conj (EvT_er _ H1) (proj1 er_lc _ 0 H2)). Qed.

Lemma PL_var : forall c, ev c -> PL (typ_Var c).
Proof. intros c Hc. exact (conj (EvT_var c Hc) I). Qed.

Lemma PL_ap : forall (st : tsub) (sr : rsub) X, lc_sub st sr -> PL X ->
  (forall c, c `in` ftv_typ X -> PL (st c)) -> (forall p, p `in` frv_typ X -> EvR (sr p)) ->
  PL (ap_typ st sr X).
Proof.
  intros st sr X Hl [H1 H2] Hs Hr. split.
  - exact (EvT_ap_gen st sr X H1 (fun c Hc => proj1 (Hs c Hc)) Hr).
  - exact (proj1 (er_ap_lct st sr Hl) X 0 H2).
Qed.

Lemma pf_lct : forall X, pf X -> lct 0 X.
Proof. intros X H. exact (lcb_lct X 0 (proj1 pf_lcb X H 0)). Qed.

Lemma prf_lcr : forall R, prf R -> lcr 0 R.
Proof. intros R H. exact (lcrb_lcr R 0 (proj2 pf_lcb R H 0)). Qed.

Lemma finer_NQ : forall x y, finer x y -> NQ y -> NQ x \/ x = k_Literal.
Proof.
  intros x y H Hy. destruct Hy as [-> | ->]; inversion H; subst;
    first [ left; (left; reflexivity) | left; (right; reflexivity) | right; reflexivity | discriminate ].
Qed.

Lemma ap_typ_nonrec : forall (st : tsub) (sr : rsub) X,
  (forall c, X <> typ_Var c) -> (forall R, X <> typ_Record R) -> forall R, ap_typ st sr X <> typ_Record R.
Proof.
  intros st sr X Hv Hr R. destruct X; simpl; try discriminate.
  - exfalso. first [ exact (Hv _ eq_refl) | exact (Hr _ eq_refl) ].
  - exfalso. first [ exact (Hv _ eq_refl) | exact (Hr _ eq_refl) ].
Qed.

Lemma nv_gen_ren : forall D G Ta, nv Ta -> nv (s_body (gen_ren D G Ta)).
Proof.
  intros D G Ta Hnv. rewrite gen_body.
  change (nv (apT (Sub (rename_t (gen_vars_t G Ta)) (rename_r (gen_vars_r G Ta))) Ta)).
  apply nv_apT; [ | exact Hnv ]. split.
  - intros a. cbn [sT]. unfold rename_t. destruct (in_dec Atom.eq_dec a _); exact I.
  - intros r. cbn [sR]. unfold rename_r. destruct (in_dec Atom.eq_dec r _); exact I.
Qed.

Lemma pf_gen_ren : forall D G Ta, pf Ta -> pf (s_body (gen_ren D G Ta)).
Proof.
  intros D G Ta Hp. rewrite gen_body.
  change (pf (apT (Sub (rename_t (gen_vars_t G Ta)) (rename_r (gen_vars_r G Ta))) Ta)).
  apply (proj1 (GoatCompleteRfRows.pf_ap _)); [ exact Hp | | ].
  - intros a _. cbn [sT]. unfold rename_t. destruct (in_dec Atom.eq_dec a _); exact I.
  - intros r _. cbn [sR]. unfold rename_r. destruct (in_dec Atom.eq_dec r _); exact I.
Qed.

Lemma erT_novar : forall X, (forall c, X <> typ_Var c) -> forall c, erT X <> typ_Var c.
Proof. intros X Hv c. destruct X; cbn [erT]; try discriminate. exfalso. exact (Hv _ eq_refl). Qed.

Lemma erT_norec : forall X, (forall R, X <> typ_Record R) -> forall R, erT X <> typ_Record R.
Proof. intros X Hr R. destruct X; cbn [erT]; try discriminate. exfalso. exact (Hr _ eq_refl). Qed.

Lemma gen_mono_letQ : forall (Dd D1 : denv) (S2 : sub) (Ga Gd : ctx) (Tm Ta T1 : typ) e
  (k : sort_fn) (rk : rkind_fn),
  frozenE S2 Ga Gd -> pf Ta -> ps S2 Ta -> nv Ta -> pf T1 -> teq T1 (apT S2 Ta) -> Drow D1 ->
  (forall b, b `in` s_tq (gen_ren D1 (pin_ctx (let_pin D1 e Ta) Ga) Ta) -> sT S2 b = typ_Var b) ->
  (forall r, r `in` s_rq (gen_ren D1 (pin_ctx (let_pin D1 e Ta) Ga) Ta) -> sR S2 r = row_Var r) ->
  (forall a, a `in` ftv_ctx (pin_ctx (let_pin D1 e Ta) Ga) -> EvT (sT S2 a)) ->
  (forall r, r `in` frv_ctx (pin_ctx (let_pin D1 e Ta) Ga) -> EvR (sR S2 r)) ->
  (forall a, a `in` ftv_typ Ta -> EvT (sT S2 a)) ->
  (forall r, r `in` frv_typ Ta -> EvR (sR S2 r)) ->
  (forall b, b `in` ftv_typ Ta -> NQ (D1 b) -> forall R, sT S2 b <> typ_Record R) ->
  lit_pinned e (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm Gd))) k ->
  (forall b, b `in` ftv_typ Ta ->
     sat (extr (ext Dd (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm Gd))) k)
               (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm Gd))) rk) (dsort D1 b) (sT S2 b)) ->
  (forall r, r `in` frv_typ Ta ->
     rkok (extr (ext Dd (AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm Gd))) k)
                (AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm Gd))) rk) (drk D1 r) (sR S2 r)) ->
  sch_leQ PQ Dd (gen (pin_ctx Tm Gd) T1 k rk) (apS S2 (gen_ren D1 (pin_ctx (let_pin D1 e Ta) Ga) Ta)).
Proof.
  intros Dd D1 S2 Ga Gd Tm Ta T1 e k rk Hfz Hpf Hps Hnv HpT1 Hteq Hdrow HFt HFr HEt HEr HEt' HEr' HNN Hlit Hk Hr.
  set (Gp := pin_ctx (let_pin D1 e Ta) Ga) in *.
  set (Gq := pin_ctx Tm Gd) in *.
  assert (Hpe : pf (erT (apT S2 Ta))).
  { exact (proj1 (proj1 teq_pf_er T1 (apT S2 Ta) Hteq) (proj1 pf_er T1 HpT1)). }
  destruct (proj1 (pf_img S2) Ta Hpf Hps Hpe) as [Hpa Hpr].
  assert (HPt : forall a, a `in` ftv_typ Ta -> PL (sT S2 a)).
  { intros a Ha. exact (conj (HEt' a Ha) (pf_lct _ (Hpa a Ha))). }
  assert (HPr : forall r, r `in` frv_typ Ta -> EvR (sR S2 r) /\ lcr 0 (erR (sR S2 r))).
  { intros r Hr0. exact (conj (HEr' r Hr0) (prf_lcr _ (Hpr r Hr0))). }
  pose proof (gen_mono_letT PL (fun X H => proj2 H) (fun X H => proj1 H) PL_er PL_var PL_ap
                Dd D1 S2 Ga Gd Tm Ta T1 e k rk Hfz Hpf Hps Hteq HFt HFr HEt HEr HPt HPr Hlit Hk Hr) as (A & B & _).
  refine (conj A (conj B _)).
  intros D' Hd Hdr T (st' & sr' & (t1 & t2 & t3 & t4 & t5 & t6 & t7 & t8) & Hrs & Hnn & Hpi).
  pose proof (let_frozenT Dd D1 S2 Ga Gd Tm Ta T1 e k rk Hfz Hpf Hps Hteq Hlit Hk) as Hfzp.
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
