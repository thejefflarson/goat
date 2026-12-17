(* Completeness of algorithm W, stage 7.9g4: the generalizing [let] over the fragment
   (docs/archive/phase7-proof-plan.md).

   The derivation's rule ([CQ_Let], Completeness/Fragment/Induction.v) types the bound term in the environment that
   gives the generalized atoms [LVt] and rows [LVr] their sorts and kinds ([LEnv]), and the body
   at the scheme [gen] reads off.  Which atoms those are depends on the type the premise names,
   so the rule takes the premise's data as functions of a finite set [B] of atoms the generalized
   ones avoid, and the induction picks [B] as the atoms of the images of the live set: the
   derivation's environment for the bound term agrees with the state's on everything live.

   [Q_let_core] reads the data at one [B].  The case moves the state to the extended environment
   ([QS_env]), runs the bound term, moves the step back ([SemW_av]), builds the run's scheme and
   compares it with the derivation's ([gen_mono_letQ]), and runs the body from the state extended
   by the scheme ([QS_bind_sch]).  The run's step is the bound term's followed by the identity
   step [dis] returns when the held equations are [nil].

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Soundness.Sound.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.Sorts.
Require Import Goat.Inference.ElaboratingW.
Require Import Goat.Inference.Held.Held.
Require Import Goat.Inference.Held.Discharge.
Require Import Goat.Inference.Sound.
Require Import Goat.Inference.Elaboration.Close.
Require Import Goat.Completeness.Core.Fuel.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Conversion.Representatives.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Core.Constructs.
Require Import Goat.Completeness.Core.GenMonoLet.
Require Import Goat.Completeness.Conversion.Live.
Require Import Goat.Completeness.Conversion.Bounds.
Require Import Goat.Completeness.Conversion.Schemes.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Conversion.Context.
Require Import Goat.Completeness.Conversion.ContextW.
Require Import Goat.Completeness.Conversion.ContextRecords.
Require Import Goat.Completeness.Conversion.Done.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.Cases.
Require Import Goat.Completeness.Fragment.CasesSequence.
Require Import Goat.Completeness.Fragment.LetRunContext.
Require Import Goat.Completeness.Fragment.LetDerivationReads.
Require Import Goat.Completeness.Fragment.LetComparison.
Require Import Goat.Completeness.Fragment.LetRunState.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma Q_let_core : forall Dd Gd e1 e2 T2 T1 (k : sort_fn) (rk : rkind_fn) Tm (B : atoms) L LR D n Sg G,
  is_gen_value e1 = true -> PQ T1 ->
  lit_pinned e1 (LVt Gd Tm T1) k ->
  (forall a, a `in` LVt Gd Tm T1 -> a `notin` B) -> (forall r, r `in` LVr Gd Tm T1 -> r `notin` B) ->
  limgT Sg L LR [<=] B -> limgR Sg L LR [<=] B ->
  QStmt (LEnv Dd Gd Tm T1 k rk) Gd e1 T1 ->
  (forall x, x `notin` dom Gd `union` fv_exp e2 ->
     QStmt Dd ((x ~ gen (pin_ctx Tm Gd) T1 k rk) ++ Gd) (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  QS Dd Gd L LR D n Sg G -> DoneQ L LR Dd G (e_let e1 e2) D n Sg T2.
Proof.
  intros Dd Gd e1 e2 T2 T1 k rk Tm B L LR D n Sg G Hgv HPQ1 Hlit HVt HVr HBt HBr IH1 IH2 HQ.
  set (Vt := LVt Gd Tm T1) in *. set (Vr := LVr Gd Tm T1) in *. set (Dg := LEnv Dd Gd Tm T1 k rk) in *.
  assert (HdT : forall c, c `notin` Vt -> Dg c = Dd c).
  { intros c Hc. unfold Dg, LEnv. rewrite extr_dsort. exact (ext_out _ _ _ _ Hc). }
  assert (HdR : forall r, r `notin` Vr -> drk Dg r = drk Dd r).
  { intros r Hr. unfold Dg, LEnv. rewrite extr_out by exact Hr. apply ext_drk. }
  assert (HPinT : forall a, a `in` ftv_ctx (pin_ctx Tm Gd) -> a `notin` Vt).
  { intros a Ha Hv. unfold Vt, LVt in Hv. apply AtomSetFacts.diff_iff in Hv. exact (proj2 Hv Ha). }
  assert (HPinR : forall a, a `in` frv_ctx (pin_ctx Tm Gd) -> a `notin` Vr).
  { intros a Ha Hv. unfold Vr, LVr in Hv. apply AtomSetFacts.diff_iff in Hv. exact (proj2 Hv Ha). }
  assert (HGdT : forall a, a `in` ftv_ctx Gd -> a `notin` Vt).
  { intros a Ha. apply HPinT. apply (proj2 (ftv_pin_ctx Tm Gd a)). apply AtomSetFacts.union_iff. right. exact Ha. }
  assert (HGdR : forall a, a `in` frv_ctx Gd -> a `notin` Vr).
  { intros a Ha. apply HPinR. apply (proj2 (frv_pin_ctx Tm Gd a)). apply AtomSetFacts.union_iff. right. exact Ha. }
  (* the bound term's state, in the extended environment *)
  pose proof (AvF_init L LR Sg) as HAv0.
  assert (HQg : QS Dg Gd L LR D n Sg G).
  { refine (QS_env Dd Dg Gd L LR D n Sg G (limgT Sg L LR) (limgR Sg L LR) HQ HAv0 _ _ _ _).
    - intros c Hc. apply HdT. intro Hv. exact (HVt c Hv (HBt c Hc)).
    - intros r Hr. apply HdR. intro Hv. exact (HVr r Hv (HBr r Hr)).
    - intros a Ha. apply HdT. exact (HGdT a Ha).
    - intros r Hr. apply HdR. exact (HGdR r Hr). }
  destruct (Q_run0 Dg Gd e1 T1 L LR D n Sg G IH1 HQg)
    as (s1 & D1 & n1 & Sa & Ta & e1' & St1 & Sem1 & Fa & Heq1 & Hg1 & Hl1 & HN1 & Hnv1 & Acc1 & QS1 & Hs1 & Hs1').
  destruct Fa as (pTa & aTa & sTa & eTa & lTa).
  pose proof QS1 as (Hd1 & Hrow1 & Hlo1 & Hlro1 & HLE1 & HRE1 & HLv1 & HG1 & HGL1 & HPS1 & HC1 & HNG1).
  pose proof HQg as (_ & _ & _ & _ & HLEg & HREg & _ & HGg & HGLg & HPSg & HCg & _).
  destruct (CI_stepP PQ L LR Dg Sg n s1 D1 n1 Sa Gd G Sem1 HLEg HREg HCg HGg HGLg HPSg) as (_ & _ & HGLl & _).
  pose proof (AvF_limg _ _ _ _ _ _ _ _ _ _ _ _ _ HAv0 Sem1) as HAv1.
  set (G1 := apC s1 G) in *.
  set (L1 := lnT s1 L LR Ta) in *. set (LR1 := lnR s1 L LR Ta) in *.
  assert (HftvL1 : ftv_typ Ta [<=] L1) by exact Hs1.
  assert (HfrvL1 : frv_typ Ta [<=] LR1) by exact Hs1'.
  assert (HlT : limgT s1 L LR [<=] L1) by exact (limgT_lnT s1 L LR Ta).
  assert (HlR : limgR s1 L LR [<=] LR1) by exact (limgR_lnR s1 L LR Ta).
  (* the run's scheme *)
  set (G1pin := pin_ctx (let_pin D1 e1' Ta) G1).
  destruct (gen_ren_scQ D1 G1pin Ta n1 pTa aTa eTa) as (Hsc & Hscf & Hscr & Hscc & Hscrc).
  set (sc := gen_ren D1 G1pin Ta) in *.
  assert (HWf : WfSch sc) by exact (proj1 Hsc).
  set (S1 := sfixS sc Sa).
  assert (HS1t : forall y, y `in` L1 -> sT S1 y = sT Sa y).
  { intros y Hy. apply sfixS_tout. intro Hq. exact (ev_od y (HLE1 y Hy) ((proj1 HWf) y Hq)). }
  assert (HS1r : forall q, q `in` LR1 -> sR S1 q = sR Sa q).
  { intros q Hy. apply sfixS_rout. intro Hq. exact (ev_od q (HRE1 q Hy) ((proj1 (proj2 HWf)) q Hq)). }
  assert (HCd : CIP PQ Dd Sa Gd G1).
  { refine (CIP_env PQ Dg Dd Sa Gd G1 HC1 _ _).
    - intros a Ha. symmetry. apply HdT. exact (HGdT a Ha).
    - intros r Hr. symmetry. apply HdR. exact (HGdR r Hr). }
  assert (HCd' : CIP PQ Dd S1 Gd G1) by exact (CIP_agree PQ Dd Sa S1 Gd G1 L1 LR1 HCd HGL1 HS1t HS1r).
  assert (HEtS : forall a, a `in` L1 -> EvT (sT S1 a)).
  { intros a Ha. rewrite (HS1t a Ha). exact (LiveG_EvT _ _ _ _ _ HLv1 a Ha). }
  assert (HErS : forall q, q `in` LR1 -> EvR (sR S1 q)).
  { intros q Hq. rewrite (HS1r q Hq). exact (LiveG_EvR _ _ _ _ _ HLv1 q Hq). }
  destruct (GLiveP_ctx _ _ _ HGL1) as [HGc1 HGc2].
  assert (Hfz : frozenE S1 G1 Gd).
  { exact (CIP_frozen PQ Dd S1 Gd G1 n1 HCd' HG1 HNG1 (fun a Ha => HEtS a (HGc1 a Ha)) (fun r Hr => HErS r (HGc2 r Hr))). }
  assert (HpsS : ps S1 Ta).
  { refine (proj1 (ps_agree Sa S1) Ta pTa _ sTa). intros x Hx. symmetry. apply HS1t. exact (HftvL1 x Hx). }
  assert (HTeq : teq T1 (apT S1 Ta)).
  { unfold S1. rewrite (sfixS_ev_ap sc Sa Ta HWf eTa). apply teq_sym. exact Heq1. }
  assert (Hg1' : is_gen_value e1' = true) by (rewrite Hg1; exact Hgv).
  assert (Hlit' : lit_pinned e1' Vt k) by (intro Ho; apply Hlit; rewrite <- Hl1; exact Ho).
  assert (HkS : forall b, b `in` ftv_typ Ta -> sat Dg (dsort D1 b) (sT S1 b)).
  { intros b Hb. rewrite (HS1t b (HftvL1 b Hb)). exact (proj1 lTa b Hb). }
  assert (HrS : forall r, r `in` frv_typ Ta -> rkok Dg (drk D1 r) (sR S1 r)).
  { intros r Hr. pose proof (HfrvL1 r Hr) as Hr1. rewrite (HS1r r Hr1). exact (proj1 (proj2 lTa) r Hr). }
  assert (Hsch : sch_leQ PQ Dd (gen (pin_ctx Tm Gd) T1 k rk) (apS S1 sc)).
  { refine (gen_mono_letQ Dd D1 S1 G1 Gd Tm Ta T1 e1' k rk Hfz pTa HpsS Hnv1 (proj2 HPQ1) HTeq Hrow1 _ _ _ _ _ _
              Hlit' HkS HrS).
    - intros b Hb. exact (sfixS_tin sc Sa b Hb).
    - intros r Hr. exact (sfixS_rin sc Sa r Hr).
    - intros a Ha. apply (proj1 (ftv_pin_ctx (let_pin D1 e1' Ta) G1 a)) in Ha.
      apply AtomSetFacts.union_iff in Ha. destruct Ha as [Ha|Ha];
        [ exact (HEtS a (HftvL1 a (let_pin_ftv_gen_mono_let D1 e1' Ta a Ha))) | exact (HEtS a (HGc1 a Ha)) ].
    - intros r Hr. apply (proj1 (frv_pin_ctx (let_pin D1 e1' Ta) G1 r)) in Hr.
      apply AtomSetFacts.union_iff in Hr. destruct Hr as [Hr|Hr];
        [ exfalso; exact (let_pin_frv D1 e1' Ta r Hr) | exact (HErS r (HGc2 r Hr)) ].
    - intros a Ha. exact (HEtS a (HftvL1 a Ha)).
    - intros r Hr. exact (HErS r (HfrvL1 r Hr)). }
  assert (Hsch2 : SchIP PQ Dd S1 (gen (pin_ctx Tm Gd) T1 k rk) sc).
  { unfold SchIP. rewrite apS_sfixS_fixed; [ exact Hsch | intros q Hq; exact (sfixS_tin sc Sa q Hq)
                                                           | intros r Hr; exact (sfixS_rin sc Sa r Hr) ]. }
  pose proof (let_frozenT Dd D1 S1 G1 Gd Tm Ta T1 e1' k rk Hfz pTa HpsS HTeq Hlit' HkS) as Hfzp.
  (* the live sets of the body *)
  set (Lb := limgT s1 L LR `union` ftv_sch sc).
  set (LRb := limgR s1 L LR `union` frv_sch sc).
  assert (HscLb : ftv_sch sc [<=] Lb) by (intros y Hy; apply AtomSetFacts.union_iff; right; exact Hy).
  assert (HscRb : frv_sch sc [<=] LRb) by (intros y Hy; apply AtomSetFacts.union_iff; right; exact Hy).
  assert (HlimLb : limgT s1 L LR [<=] Lb) by (intros y Hy; apply AtomSetFacts.union_iff; left; exact Hy).
  assert (HlimRb : limgR s1 L LR [<=] LRb) by (intros y Hy; apply AtomSetFacts.union_iff; left; exact Hy).
  assert (HLbL1 : Lb [<=] L1).
  { intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy];
      [ exact (HlT y Hy) | exact (HftvL1 y (Hscf y Hy)) ]. }
  assert (HLRbLR1 : LRb [<=] LR1).
  { intros y Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy];
      [ exact (HlR y Hy) | exact (HfrvL1 y (Hscr y Hy)) ]. }
  assert (HAvb : AvF (limgT Sg L LR `union` ftv_ctx (pin_ctx Tm Gd)) (limgR Sg L LR `union` frv_ctx (pin_ctx Tm Gd))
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
  assert (HaT : forall c, c `in` limgT Sg L LR `union` ftv_ctx (pin_ctx Tm Gd) -> Dd c = Dg c).
  { intros c Hc. symmetry. apply HdT. apply AtomSetFacts.union_iff in Hc. destruct Hc as [Hc|Hc];
      [ intro Hv; exact (HVt c Hv (HBt c Hc)) | exact (HPinT c Hc) ]. }
  assert (HaR : forall r, r `in` limgR Sg L LR `union` frv_ctx (pin_ctx Tm Gd) -> drk Dd r = drk Dg r).
  { intros r Hc. symmetry. apply HdR. apply AtomSetFacts.union_iff in Hc. destruct Hc as [Hc|Hc];
      [ intro Hv; exact (HVr r Hv (HBr r Hc)) | exact (HPinR r Hc) ]. }
  assert (HLvb : LiveG evA evA Lb LRb D1 Dd S1).
  { refine (LiveG_av evA evA Lb LRb D1 Dg Dd S1 _ _ _ HAvb HaT HaR).
    refine (LiveG_agree evA evA Lb LRb D1 Dg Sa S1 (LiveG_mono _ _ _ _ _ _ _ _ _ HLbL1 HLRbLR1 HLv1) _ _).
    - intros a Ha. exact (HS1t a (HLbL1 a Ha)).
    - intros q Hq. exact (HS1r q (HLRbLR1 q Hq)). }
  assert (HGLb : GLiveP Lb LRb G1) by exact (GLiveP_mono _ _ _ _ _ HlimLb HlimRb HGLl).
  assert (HPSb : GPsP S1 G1) by exact (GPsP_agree n1 L1 LR1 Sa S1 G1 HG1 HGL1 HS1t HPS1).
  assert (HQ0 : QS Dd Gd Lb LRb D1 n1 S1 G1).
  { exact (conj Hd1 (conj Hrow1 (conj (LOld_sub n1 Lb L1 HLbL1 Hlo1) (conj (LOld_sub n1 LRb LR1 HLRbLR1 Hlro1)
      (conj (LEv_sub Lb L1 HLbL1 HLE1) (conj (LEv_sub LRb LR1 HLRbLR1 HRE1) (conj HLvb
      (conj HG1 (conj HGLb (conj HPSb (conj HCd' HNG1))))))))))). }
  assert (Hx : fresh_var G1 e2 `notin` dom Gd `union` fv_exp e2).
  { rewrite (CIP_dom _ _ _ _ _ HC1). pose proof (dom_apC s1 G) as Hdm.
    pose proof (fresh_var_notin_dom G1 e2). pose proof (fresh_var_notin_fv G1 e2). fsetdec. }
  set (x := fresh_var G1 e2) in *.
  pose proof (QS_bind_sch Dd Gd Lb LRb D1 n1 S1 G1 x (gen (pin_ctx Tm Gd) T1 k rk) sc HQ0 Hsc HscLb HscRb
                (nv_gen_ren D1 G1pin Ta Hnv1) Hsch2) as QSb.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH2 x Hx Lb LRb D1 n1 S1 ((x ~ sc) ++ G1) QSb))
    as (s2 & D2 & n2 & Sb & T & e2' & St2 & Sem2 & HN2 & Hnv2 & Fb & Heq2 & Hg2 & Hl2).
  (* the bound term's step, from the original environment and the extension that fixes the scheme *)
  assert (Sem1e : SemW evA evA L LR Dd Sg n s1 D1 n1 Sa).
  { refine (SemW_av evA evA L LR Dg Dd Sg n s1 D1 n1 Sa (limgT Sg L LR) (limgR Sg L LR) Sem1 HAv1 _ _).
    - intros c Hc. symmetry. apply HdT. intro Hv. exact (HVt c Hv (HBt c Hc)).
    - intros r Hr. symmetry. apply HdR. intro Hv. exact (HVr r Hv (HBr r Hr)). }
  assert (Sem1' : SemW evA evA L LR Dd Sg n s1 D1 n1 S1).
  { refine (SemW_agree evA evA L LR Dd Sg n s1 D1 n1 Sa S1 Sem1e _ _).
    - intros y Hy. exact (HS1t y (HlT y Hy)).
    - intros q Hq. exact (HS1r q (HlR q Hq)). }
  destruct (SemW_sid_after evA evA L LR Dd Sg n s1 D1 n1 S1 Sem1') as (Sem1s & Hlsid1 & Hlsid2).
  refine (DoneQ_mk L LR Dd G (e_let e1 e2) D n Sg T2 (scomp s2 (scomp sid s1)) D2 n2 Sb T
            (e_let e1' (cl 0 x e2')) _
            (SemW_comp evA evA L LR Lb LRb Dd Sg n (scomp sid s1) D1 n1 S1 s2 D2 n2 Sb Sem1s
               (fun y Hy => HlimLb y (Hlsid1 y Hy)) (fun y Hy => HlimRb y (Hlsid2 y Hy)) Sem2)
            (NvS_scomp _ _ HN2 (NvS_scomp _ _ NvS_sid HN1)) Hnv2 Fb Heq2 _ _).
  - pose proof (Stable_below _ (Stable_and _ _ St1 St2)) as HSt. stable_run HSt.
    destruct Hf as (E1 & E2). cbn [infer]. rewrite E1, Hg1'. cbn [orb andb filter length]. rewrite dis_nil.
    cbv beta iota zeta. rewrite own_sub_nil, !apT_sid, !apC_sid.
    unfold sc, G1pin, G1 in E2. change (fresh_var (apC s1 G) e2) with x. rewrite E2. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* The derivation's premise is given for every finite set [B] of atoms; the case reads it at the
   atoms of the images of the live set. *)
Lemma Q_let : forall Dd Gd e1 e2 T2 (T1f : atoms -> typ) (kf : atoms -> sort_fn) (rkf : atoms -> rkind_fn)
  (Tmf : atoms -> typ),
  is_gen_value e1 = true ->
  (forall B, PQ (T1f B)) ->
  (forall B, lit_pinned e1 (LVt Gd (Tmf B) (T1f B)) (kf B)) ->
  (forall B a, a `in` LVt Gd (Tmf B) (T1f B) -> a `notin` B) ->
  (forall B r, r `in` LVr Gd (Tmf B) (T1f B) -> r `notin` B) ->
  (forall B, QStmt (LEnv Dd Gd (Tmf B) (T1f B) (kf B) (rkf B)) Gd e1 (T1f B)) ->
  (forall B x, x `notin` dom Gd `union` fv_exp e2 ->
     QStmt Dd ((x ~ gen (pin_ctx (Tmf B) Gd) (T1f B) (kf B) (rkf B)) ++ Gd)
       (open_exp_wrt_exp e2 (e_fvar_f x)) T2) ->
  QStmt Dd Gd (e_let e1 e2) T2.
Proof.
  intros Dd Gd e1 e2 T2 T1f kf rkf Tmf Hgv HPQ Hlit Hv Hr IH1 IH2 L LR D n Sg G HQ.
  set (B := limgT Sg L LR `union` limgR Sg L LR).
  exact (Q_let_core Dd Gd e1 e2 T2 (T1f B) (kf B) (rkf B) (Tmf B) B L LR D n Sg G Hgv (HPQ B) (Hlit B)
           (Hv B) (Hr B) (fun y Hy => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hy))
           (fun y Hy => proj2 (AtomSetFacts.union_iff _ _ _) (or_intror Hy)) (IH1 B) (fun x Hx => IH2 B x Hx) HQ).
Qed.
