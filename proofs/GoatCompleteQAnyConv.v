(* Completeness of algorithm W, stage 7.9j: the conversion of [atyping] to
   [ctypingQ] (docs/design/phase7-proof-plan.md).

   The induction is on the size of the expression.  A derivation ends in a chain
   of conversions over a rule ([atyping_anc]), and the chain is one conversion;
   the rule's own derivation is renamed so that its type is even
   ([cv_atyping]).  Each rule then renames the type it invents to even atoms
   ([cv_anc]), moves its sub-derivations along that swap
   (GoatCompleteQAny.v), and applies the hypothesis to expressions that are
   smaller.  Fields and arms are the inner inductions [cv_fields] and
   [cv_arms].

   The derivation and its image share one context of schemes.  A [let] that
   generalizes nothing binds its variable at the monotype in the derivation and
   at an empty [gen] in [ctypingQ]; [atyping_al] moves the body's derivation
   between the two ([sch_alA_gen_mono]).  A variable's instance is read at even
   images by [instA_instQ].

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatMu.
Require Import Goat.GoatSound.
Require Import Goat.GoatTags.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferSound.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteNf.
Require Import Goat.GoatCompleteSchQ.
Require Import Goat.GoatCompleteQKit.
Require Import Goat.GoatCompleteLetH.
Require Import Goat.GoatCompleteQ.
Require Import Goat.GoatCompleteConv.
Require Import Goat.GoatCompletePoly.
Require Import Goat.GoatCompleteQTyping.
Require Import Goat.GoatCompleteQAnySch.
Require Import Goat.GoatCompleteQAnyRen.
Require Import Goat.GoatCompleteQAny.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

(* ---- a [let] that generalizes nothing ---- *)

Lemma gen_empty_r' : forall Tm G r, ~ r `in` AtomSetImpl.diff (frv_typ Tm) (frv_ctx (pin_ctx Tm G)).
Proof.
  intros Tm G r H. apply AtomSetFacts.diff_iff in H. destruct H as [H1 H2]. apply H2.
  rewrite frv_pin_ctx. fsetdec.
Qed.

Lemma gen_monosch : forall G T k rk, MonoSch (gen (pin_ctx T G) T k rk).
Proof.
  intros G T k rk. split; unfold gen; cbn [s_tq s_rq]; intro a; split; intro H.
  - exfalso. exact (gen_empty _ _ _ H).
  - exfalso. revert H. fsetdec.
  - exfalso. exact (gen_empty_r' _ _ _ H).
  - exfalso. revert H. fsetdec.
Qed.

Lemma move_anc : forall D G e T g, anc D G e T -> inv g -> (forall a, a `in` gats G -> g a = a) ->
  denv_eq D d_any -> anc D G e (rx g T).
Proof.
  intros D G e T g H Hg Hfix HD.
  exact (proj1 (proj2 atyping_al_mut) _ _ _ _
           (proj1 (proj2 (atyping_ren_mut g g Hg Hg)) D G e T H D (dperm_eq g D HD)) G (ctx_alA_swap g G Hg Hfix)).
Qed.

(* A monotype and a [gen] that quantifies nothing have the same instances. *)
Lemma sch_alA_gen_mono : forall G T k rk, sch_alA (sch_mono T) (gen (pin_ctx T G) T k rk).
Proof.
  intros G T k rk. apply sch_alA_equiv. apply sch_equiv_mono; [ apply MonoSch_mono | apply gen_monosch | reflexivity ].
Qed.

(* ---- the induction ---- *)

Definition CV (n : nat) : Prop :=
  (forall e, esz e < n -> forall D G T, atyping D G e T -> GEv G -> EvT T ->
     denv_eq D d_any -> ctypingQ D G e T) /\
  (forall fs, fsz fs < n -> forall D G R, aftyping D G fs R -> GEv G ->
     EvT (typ_Record R) -> denv_eq D d_any -> ftypingQ D G fs R) /\
  (forall ars, asz ars < n -> forall D G w Ts T, aarms D G w Ts T ars -> GEv G ->
     EvT T -> EvT (typ_Grp w (spine Ts)) -> denv_eq D d_any -> armsQ D G w Ts T ars).

Lemma cv_fields : forall n, CV n -> forall D G fs R, aftyping D G fs R -> fsz fs < S n ->
  GEv G -> EvT (typ_Record R) -> denv_eq D d_any -> ftypingQ D G fs R.
Proof.
  intros n (I1 & I2 & I3) D G fs R Hf.
  induction Hf as [ D G Hu | D G l e T fs R He Hf IH ]; intros Hs HG HT HD.
  - exact (FQ_nil D G).
  - simpl in Hs. destruct (EvT_ext_inv _ _ _ HT) as [HT1 HT2].
    exact (FQ_cons D G l e T fs R (I1 e ltac:(lia) D G T He HG HT1 HD) (IH ltac:(lia) HG HT2 HD)).
Qed.

Lemma cv_arms : forall n, CV n -> forall D G w Ts T ars, aarms D G w Ts T ars -> asz ars < S n ->
  GEv G -> EvT T -> EvT (typ_Grp w (spine Ts)) -> denv_eq D d_any -> armsQ D G w Ts T ars.
Proof.
  intros n (I1 & I2 & I3) D G w Ts T ars Ha.
  induction Ha as [ D G w Ts T | D G w Ts T e He | D G w Ts T tg e rest Hb Hr IH ]; intros Hs HG HT HTs HD.
  - exact (AQ_nil D G w Ts T).
  - simpl in Hs. exact (AQ_else D G w Ts T e (I1 e ltac:(lia) D G T He HG HT HD)).
  - simpl in Hs. refine (AQ_cons D G w Ts T tg e rest _ (IH ltac:(lia) HG HT HTs HD)).
    intros x Hx.
    refine (I1 _ _ D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G) T (Hb x Hx)
              (GEv_cons x (sch_mono (tag_payload w Ts tg)) G (EvT_tag_payload w Ts tg (EvT_spine_inv Ts HTs)) HG) HT HD).
    rewrite esz_open. lia.
Qed.

Lemma cv_anc : forall n, CV n -> forall D G e T, anc D G e T -> esz e < S n ->
  GEv G -> EvT T -> denv_eq D d_any -> ctypingQ D G e T.
Proof.
  intros n ICV D G e T Hp. pose proof ICV as (I1 & I2 & I3).
  destruct Hp as [ D0 G0 x s0 T0 Hu Hb Hi | D0 G0 i T0 Hu Hs0 Hp0 | D0 G0 d Hu | D0 G0 Hu | D0 G0 Hu | D0 G0 Hu | D0 G0 q Hu
                 | D0 G0 e0 T1 T2 Hp1 Hb | D0 G0 e1 e2 T1 T2 Hp2 H1 H2 | D0 G0 e1 e2 e3 T0 H1 H2 H3
                 | D0 G0 e0 A Hs0 Hpa H1 | D0 G0 e1 o e2 A B R Hs0 Hpa Hn H1 H2
                 | D0 G0 e1 e2 T1 T2 Hv H1 Hb | D0 G0 e0 l T0 R Hpt Hpr H1 | D0 G0 e0 l T0 R Hpt Hpr Hl H1
                 | D0 G0 fs R Hnm Hf | D0 G0 w tg e0 Ts Htg Hlen Hpg H1 | D0 G0 w Ts e0 ars T0 Hlen Hpg HpT Hwf H1 HA ];
    intros Hs HG HT HD; simpl in Hs.
  - exact (CQ_Var D0 G0 x s0 T0 Hu Hb (instA_instQ _ _ _ Hi HT)).
  - exact (CQ_Num D0 G0 i T0 Hs0 (conj HT Hp0)).
  - exact (CQ_Dec D0 G0 d).
  - exact (CQ_True D0 G0).
  - exact (CQ_False D0 G0).
  - exact (CQ_Unit D0 G0).
  - exact (CQ_Str D0 G0 q).
  - destruct (EvT_arrow_inv _ _ HT) as [HT1 HT2].
    apply CQ_Abs; [ exact (conj HT1 Hp1) | ]. intros x Hx.
    refine (I1 _ _ D0 ((x ~ sch_mono T1) ++ G0) T2 (Hb x Hx) (GEv_cons x (sch_mono T1) G0 HT1 HG) HT2 HD).
    rewrite esz_open. lia.
  - destruct (swap_node G0 T2 T1 HG HT) as (g & Hg & Hfix & HT2 & HE).
    pose proof (move_node _ _ _ _ g H1 Hg Hfix HD) as H1'. rewrite rx_arrow, HT2 in H1'.
    pose proof (move_node _ _ _ _ g H2 Hg Hfix HD) as H2'.
    refine (CQ_App D0 G0 e1 e2 (rx g T1) T2 (conj HT Hp2)
              (I1 e1 ltac:(lia) D0 G0 _ H1' HG (EvT_arrow _ _ HE HT) HD)
              (I1 e2 ltac:(lia) D0 G0 _ H2' HG HE HD)).
  - exact (CQ_If D0 G0 e1 e2 e3 T0 (I1 e1 ltac:(lia) D0 G0 _ H1 HG EvT_Bool HD)
             (I1 e2 ltac:(lia) D0 G0 _ H2 HG HT HD) (I1 e3 ltac:(lia) D0 G0 _ H3 HG HT HD)).
  - destruct (swap_node G0 typ_Float A HG EvT_Float) as (g & Hg & Hfix & _ & HE).
    pose proof (move_node _ _ _ _ g H1 Hg Hfix HD) as H1'.
    exact (CQ_ToFloat D0 G0 e0 (rx g A) (I1 e0 ltac:(lia) D0 G0 _ H1' HG HE HD)
             (sat_rx g D0 D0 _ _ Hg (dperm_eq g D0 HD) Hs0) (conj HE (pf_rx g _ Hpa))).
  - destruct (bin_sig_cases _ _ _ _ _ Hs0) as [(Hk & -> & -> & Hsat) | (Hk & -> & -> & Hsat)].
    + exact (CQ_Arith D0 G0 e1 o e2 A Hk Hsat (conj HT Hpa) Hn
               (I1 e1 ltac:(lia) D0 G0 _ H1 HG HT HD) (I1 e2 ltac:(lia) D0 G0 _ H2 HG HT HD)).
    + destruct (swap_node G0 typ_Bool A HG EvT_Bool) as (g & Hg & Hfix & _ & HE).
      pose proof (move_node _ _ _ _ g H1 Hg Hfix HD) as H1'.
      pose proof (move_node _ _ _ _ g H2 Hg Hfix HD) as H2'.
      exact (CQ_Cmp D0 G0 e1 o e2 (rx g A) Hk (sat_rx g D0 D0 _ _ Hg (dperm_eq g D0 HD) Hsat)
               (conj HE (pf_rx g _ Hpa))
               (I1 e1 ltac:(lia) D0 G0 _ H1' HG HE HD) (I1 e2 ltac:(lia) D0 G0 _ H2' HG HE HD)).
  - destruct (swap_node G0 T2 T1 HG HT) as (g & Hg & Hfix & HT2 & HE).
    pose proof (move_node _ _ _ _ g H1 Hg Hfix HD) as H1'.
    assert (Hb' : forall x, x `notin` dom G0 `union` fv_exp e2 ->
      atyping D0 ((x ~ sch_mono (rx g T1)) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2)
      by (intros x Hx; exact (move_bind _ _ _ _ _ _ g (Hb x Hx) Hg Hfix HT2 HD)).
    destruct (is_gen_value e1) eqn:Eg.
    + refine (CQ_Let D0 G0 e1 e2 T2 (fun _ => rx g T1) (fun _ _ => k_Any) (fun _ _ => rk_any) (fun _ => rx g T1)
                Eg _ _ _ _ _ _).
      * intros B. exact (conj HE (pf_rx g _ (Hv eq_refl))).
      * intros B Hl a Ha. cbv beta. discriminate.
      * intros B a Ha. exfalso. exact (gen_empty _ _ _ Ha).
      * intros B r Hr. exfalso. exact (gen_empty_r' _ _ _ Hr).
      * intros B. cbv beta.
        assert (Hde : denv_eq D0 (LEnv D0 G0 (rx g T1) (rx g T1) (fun _ => k_Any) (fun _ => rk_any)))
          by (apply denv_eq_extr_empty; [ intros a Ha; exact (gen_empty _ _ _ Ha)
                                         | intros r Hr; exact (gen_empty_r' _ _ _ Hr) ]).
        exact (I1 e1 ltac:(lia) _ G0 _ (atyping_pw _ _ _ _ H1' _ Hde) HG HE
                 (denv_eq_trans _ _ _ (denv_eq_sym _ _ Hde) HD)).
      * intros B x Hx. cbv beta.
        refine (I1 _ _ D0 ((x ~ gen (pin_ctx (rx g T1) G0) (rx g T1) (fun _ => k_Any) (fun _ => rk_any)) ++ G0) T2
                  (atyping_al _ _ _ _ (Hb' x Hx) _
                     (ctx_alA_cons x _ _ _ _ (sch_alA_gen_mono G0 _ _ _) (ctx_alA_refl G0)))
                  (GEv_cons x (gen (pin_ctx (rx g T1) G0) (rx g T1) (fun _ => k_Any) (fun _ => rk_any)) G0 HE HG) HT HD).
        rewrite esz_open. lia.
    + refine (CQ_LetMono D0 G0 e1 e2 (rx g T1) T2 Eg (I1 e1 ltac:(lia) D0 G0 _ H1' HG HE HD) _).
      intros x Hx.
      refine (I1 _ _ D0 ((x ~ sch_mono (rx g T1)) ++ G0) T2 (Hb' x Hx) (GEv_cons x (sch_mono (rx g T1)) G0 HE HG) HT HD).
      rewrite esz_open. lia.
  - destruct (swap_node G0 T0 (typ_Record (row_Ext l T0 R)) HG HT) as (g & Hg & Hfix & HT0 & HE).
    pose proof (move_node _ _ _ _ g H1 Hg Hfix HD) as H1'.
    rewrite rx_record, rx_ext, HT0 in H1', HE.
    destruct (EvT_ext_inv _ _ _ HE) as [_ HER].
    exact (CQ_Proj D0 G0 e0 l T0 (rxr g R) (conj HT Hpt) (prf_rxr g _ Hpr) HER
             (I1 e0 ltac:(lia) D0 G0 _ H1' HG HE HD)).
  - destruct (swap_node G0 (typ_Record R) (typ_Record (row_Ext l T0 R)) HG HT) as (g & Hg & Hfix & HR & HE).
    pose proof (move_node _ _ _ _ g H1 Hg Hfix HD) as H1'.
    rewrite rx_record in HR. injection HR as HR'.
    rewrite rx_record, rx_ext, HR' in H1', HE.
    exact (CQ_Restrict D0 G0 e0 l (rx g T0) R (conj (proj1 (EvT_ext_inv _ _ _ HE)) (pf_rx g _ Hpt)) Hpr HT Hl
             (I1 e0 ltac:(lia) D0 G0 _ H1' HG HE HD)).
  - exact (CQ_Rec D0 G0 fs R Hnm (cv_fields n ICV D0 G0 fs R Hf ltac:(lia) HG HT HD)).
  - exact (CQ_Con D0 G0 w tg e0 Ts Htg Hlen (conj HT Hpg)
             (I1 e0 ltac:(lia) D0 G0 _ H1 HG (EvT_tag_payload w Ts tg (EvT_spine_inv Ts HT)) HD)).
  - destruct (swap_node G0 T0 (typ_Grp w (spine Ts)) HG HT) as (g & Hg & Hfix & HT0 & HE).
    pose proof (move_node _ _ _ _ g H1 Hg Hfix HD) as H1'. rewrite rx_grp in H1', HE.
    pose proof (move_arms _ _ _ _ _ _ g HA Hg Hfix HT0 HD) as HA'.
    refine (CQ_Match D0 G0 w (map (rx g) Ts) e0 ars T0 _ (conj HE _) (conj HT HpT)
              (arms_wf_b_complete _ _ Hwf) (I1 e0 ltac:(lia) D0 G0 _ H1' HG HE HD)
              (cv_arms n ICV D0 G0 w _ T0 ars HA' ltac:(lia) HG HT HE HD)).
    + rewrite length_map. exact Hlen.
    + rewrite <- rx_grp. exact (pf_rx g _ Hpg).
Qed.

Lemma cv_atyping : forall n, CV n -> forall D G e T, atyping D G e T -> esz e < S n ->
  GEv G -> EvT T -> denv_eq D d_any -> ctypingQ D G e T.
Proof.
  intros n ICV D G e T Hp Hs HG HT HD.
  destruct (atyping_anc _ _ _ _ Hp) as (T0 & Ha & Ht).
  destruct (swap_node G T T0 HG HT) as (g & Hg & Hfix & HrT & HE).
  pose proof (move_anc D G e T0 g Ha Hg Hfix HD) as Ha'.
  pose proof (cv_anc n ICV D G e (rx g T0) Ha' Hs HG HE HD) as Hq.
  refine (CQ_Conv D G e (rx g T0) T Hq _).
  pose proof (teq_rx g _ _ Ht) as Ht'. rewrite HrT in Ht'. exact Ht'.
Qed.

Theorem CV_all : forall n, CV n.
Proof.
  induction n as [|n IH].
  - refine (conj (fun e Hs => _) (conj (fun fs Hs => _) (fun ars Hs => _))); exfalso; lia.
  - refine (conj _ (conj _ _)).
    + intros e Hs D G T Hp HG HT HD. exact (cv_atyping n IH D G e T Hp Hs HG HT HD).
    + intros fs Hs D G R Hf HG HT HD. exact (cv_fields n IH D G fs R Hf Hs HG HT HD).
    + intros ars Hs D G w Ts T Ha HG HT HTs HD. exact (cv_arms n IH D G w Ts T ars Ha Hs HG HT HTs HD).
Qed.

Theorem atyping_ctypingQ_ev : forall e T, atyping d_any nil e T -> EvT T -> ctypingQ d_any nil e T.
Proof.
  intros e T H HT.
  exact (cv_atyping (esz e) (CV_all (esz e)) d_any nil e T H (Nat.lt_succ_diag_r _) GEv_nil HT (denv_eq_refl _)).
Qed.
