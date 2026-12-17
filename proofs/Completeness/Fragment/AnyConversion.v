(* Completeness of algorithm W, stage 7.9j: the conversion of [atyping] to
   [ctypingQ] (docs/archive/phase7-proof-plan.md).

   The induction is on the size of the expression.  A derivation ends in a chain
   of conversions over a rule ([atyping_anc]), and the chain is one conversion;
   the rule's own derivation is renamed so that its type is even
   ([cv_atyping]).  Each rule then renames the type it invents to even atoms
   ([cv_anc]), moves its sub-derivations along that swap
   (Completeness/Fragment/Any.v), and applies the hypothesis to expressions that are
   smaller.  Fields and arms are the inner inductions [cv_fields] and
   [cv_arms].

   A [let] that generalizes ([AT_LetG]) is [cv_letG]'s (Completeness/Fragment/AnyLet.v).

   The derivation and its image share one context of schemes.  A [let] that
   generalizes nothing binds its variable at the monotype in the derivation and
   at an empty [gen] in [ctypingQ]; [atyping_al] moves the body's derivation
   between the two ([sch_alA_gen_mono]).  A variable's instance is read at even
   images by [instA_instQ].

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Soundness.Sound.
Require Import Goat.Calculus.TagGroups.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.Sound.
Require Import Goat.Inference.UnifySound.
Require Import Goat.Completeness.Core.NormalForm.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Goat.Completeness.Fragment.LetRunState.
Require Import Goat.Completeness.Fragment.Induction.
Require Import Goat.Completeness.Core.MonoConversion.
Require Import Goat.Completeness.Fragment.PolyLet.
Require Import Goat.Completeness.Fragment.FromTyping.
Require Import Goat.Completeness.Fragment.AnySchemes.
Require Import Goat.Completeness.Fragment.AnyRenaming.
Require Import Goat.Completeness.Fragment.Any.
Require Import Goat.Completeness.Fragment.AnyLet.
Require Import Goat.Completeness.Groups.AnyLetrec.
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

Lemma move_anc : forall D G e T gt gr N, anc D G e T -> inv gt -> inv gr -> Dsupp2 D N ->
  FixP gt gr (gats G `union` N) -> anc D G e (rxp gt gr T).
Proof.
  intros D G e T gt gr N H Ht Hr HD Hfix.
  exact (proj1 (proj2 atyping_al_mut) _ _ _ _
           (proj1 (proj2 (atyping_ren_mut gt gr Ht Hr)) D G e T H D (dperm_eqG gt gr D G N HD Ht Hr Hfix))
           G (ctx_alA_swap gt gr G Ht Hr (FixP_G _ _ _ _ Hfix))).
Qed.

(* A monotype and a [gen] that quantifies nothing have the same instances. *)
Lemma sch_alA_gen_mono : forall G T k rk, sch_alA (sch_mono T) (gen (pin_ctx T G) T k rk).
Proof.
  intros G T k rk. apply sch_alA_equiv. apply sch_equiv_mono; [ apply MonoSch_mono | apply gen_monosch | reflexivity ].
Qed.

(* ---- the induction ---- *)

Definition CV (n : nat) : Prop :=
  (forall e, esz e < n -> forall D G T, atyping D G e T -> GEv_any G -> EvT T ->
     forall N, Dsupp2 D N -> ctypingQ D G e T) /\
  (forall fs, fsz fs < n -> forall D G R, aftyping D G fs R -> GEv_any G ->
     EvT (typ_Record R) -> forall N, Dsupp2 D N -> ftypingQ D G fs R) /\
  (forall ars, asz ars < n -> forall D G w Ts T, aarms D G w Ts T ars -> GEv_any G ->
     EvT T -> EvT (typ_Grp w (spine Ts)) -> forall N, Dsupp2 D N -> armsQ D G w Ts T ars).

Lemma cv_fields : forall n, CV n -> forall D G fs R, aftyping D G fs R -> fsz fs < S n ->
  GEv_any G -> EvT (typ_Record R) -> forall N, Dsupp2 D N -> ftypingQ D G fs R.
Proof.
  intros n (I1 & I2 & I3) D G fs R Hf.
  induction Hf as [ D G Hu | D G l e T fs R He Hf IH ]; intros Hs HG HT N HD.
  - exact (FQ_nil D G).
  - simpl in Hs. destruct (EvT_ext_inv _ _ _ HT) as [HT1 HT2].
    exact (FQ_cons D G l e T fs R (I1 e ltac:(lia) D G T He HG HT1 N HD) (IH ltac:(lia) HG HT2 N HD)).
Qed.

Lemma cv_arms : forall n, CV n -> forall D G w Ts T ars, aarms D G w Ts T ars -> asz ars < S n ->
  GEv_any G -> EvT T -> EvT (typ_Grp w (spine Ts)) -> forall N, Dsupp2 D N -> armsQ D G w Ts T ars.
Proof.
  intros n (I1 & I2 & I3) D G w Ts T ars Ha.
  induction Ha as [ D G w Ts T | D G w Ts T e He | D G w Ts T tg e rest Hb Hr IH ]; intros Hs HG HT HTs N HD.
  - exact (AQ_nil D G w Ts T).
  - simpl in Hs. exact (AQ_else D G w Ts T e (I1 e ltac:(lia) D G T He HG HT N HD)).
  - simpl in Hs. refine (AQ_cons D G w Ts T tg e rest _ (IH ltac:(lia) HG HT HTs N HD)).
    intros x Hx.
    refine (I1 _ _ D ((x ~ sch_mono (tag_payload w Ts tg)) ++ G) T (Hb x Hx)
              (GEv_cons_any x (sch_mono (tag_payload w Ts tg)) G (EvT_tag_payload w Ts tg (EvT_spine_inv Ts HTs)) HG) HT N HD).
    rewrite esz_open. lia.
Qed.

Lemma cv_anc : forall n, CV n -> forall D G e T, anc D G e T -> esz e < S n ->
  GEv_any G -> EvT T -> forall N, Dsupp2 D N -> ctypingQ D G e T.
Proof.
  intros n ICV D G e T Hp. pose proof ICV as (I1 & I2 & I3).
  destruct Hp as [ D0 G0 x s0 T0 Hu Hb Hi | D0 G0 i T0 Hu Hs0 Hp0 | D0 G0 d Hu | D0 G0 Hu | D0 G0 Hu | D0 G0 Hu | D0 G0 q Hu
                 | D0 G0 e0 T1 T2 Hp1 Hb | D0 G0 e1 e2 T1 T2 Hp2 H1 H2 | D0 G0 e1 e2 e3 T0 H1 H2 H3
                 | D0 G0 e0 A Hs0 Hpa H1 | D0 G0 e1 o e2 A B R Hs0 Hpa H1 H2
                 | D0 G0 e1 e2 T1 T2 Hv H1 Hb | D0 G0 e1 e2 T1 T2 k rk Tm Hg Hp Hl H1 Hb
                | D0 G0 fs e2 R T0 k rk Hfg Hpr HF Hb
                | D0 G0 e0 l T0 R Hpt Hpr H1 | D0 G0 e0 l T0 R Hpt Hpr Hl H1
                 | D0 G0 fs R Hnm Hdl Hf | D0 G0 w tg e0 Ts Htg Hlen Hpg H1 | D0 G0 w Ts e0 ars T0 Hlen Hpg HpT Hwf H1 HA ];
    intros Hs HG HT N HD; simpl in Hs; pose proof (proj2 (proj2 HD)) as HN.
  - exact (CQ_Var D0 G0 x s0 T0 Hu Hb (instA_instQ _ _ _ Hi HT)).
  - exact (CQ_Num D0 G0 i T0 Hs0 (conj HT Hp0)).
  - exact (CQ_Dec D0 G0 d).
  - exact (CQ_True D0 G0).
  - exact (CQ_False D0 G0).
  - exact (CQ_Unit D0 G0).
  - exact (CQ_Str D0 G0 q).
  - destruct (EvT_arrow_inv _ _ HT) as [HT1 HT2].
    apply CQ_Abs; [ exact (conj HT1 Hp1) | ]. intros x Hx.
    refine (I1 _ _ D0 ((x ~ sch_mono T1) ++ G0) T2 (Hb x Hx) (GEv_cons_any x (sch_mono T1) G0 HT1 HG) HT2 N HD).
    rewrite esz_open. lia.
  - destruct (swap_node G0 N T2 T1 HG HN HT) as (gt & gr & Ht & Hr & Hfix & HT2 & HE).
    pose proof (move_node _ _ _ _ gt gr N H1 Ht Hr HD Hfix) as H1'. rewrite rxp_arrow, HT2 in H1'.
    pose proof (move_node _ _ _ _ gt gr N H2 Ht Hr HD Hfix) as H2'.
    refine (CQ_App D0 G0 e1 e2 (rxp gt gr T1) T2 (conj HT Hp2)
              (I1 e1 ltac:(lia) D0 G0 _ H1' HG (EvT_arrow _ _ HE HT) N HD)
              (I1 e2 ltac:(lia) D0 G0 _ H2' HG HE N HD)).
  - exact (CQ_If D0 G0 e1 e2 e3 T0 (I1 e1 ltac:(lia) D0 G0 _ H1 HG EvT_Bool N HD)
             (I1 e2 ltac:(lia) D0 G0 _ H2 HG HT N HD) (I1 e3 ltac:(lia) D0 G0 _ H3 HG HT N HD)).
  - destruct (swap_node G0 N typ_Float A HG HN EvT_Float) as (gt & gr & Ht & Hr & Hfix & _ & HE).
    pose proof (move_node _ _ _ _ gt gr N H1 Ht Hr HD Hfix) as H1'.
    exact (CQ_ToFloat D0 G0 e0 (rxp gt gr A) (I1 e0 ltac:(lia) D0 G0 _ H1' HG HE N HD)
             (sat_rxp gt gr D0 D0 _ _ Ht Hr (dperm_eqG gt gr D0 G0 N HD Ht Hr Hfix) Hs0) (conj HE (pf_rxp gt gr _ Hpa))).
  - destruct (bin_sig_cases _ _ _ _ _ Hs0) as [(Hk & -> & -> & Hsat) | (Hk & -> & -> & Hsat)].
    + exact (CQ_Arith D0 G0 e1 o e2 A Hk Hsat (conj HT Hpa)
               (I1 e1 ltac:(lia) D0 G0 _ H1 HG HT N HD) (I1 e2 ltac:(lia) D0 G0 _ H2 HG HT N HD)).
    + destruct (swap_node G0 N typ_Bool A HG HN EvT_Bool) as (gt & gr & Ht & Hr & Hfix & _ & HE).
      pose proof (move_node _ _ _ _ gt gr N H1 Ht Hr HD Hfix) as H1'.
      pose proof (move_node _ _ _ _ gt gr N H2 Ht Hr HD Hfix) as H2'.
      exact (CQ_Cmp D0 G0 e1 o e2 (rxp gt gr A) Hk (sat_rxp gt gr D0 D0 _ _ Ht Hr (dperm_eqG gt gr D0 G0 N HD Ht Hr Hfix) Hsat)
               (conj HE (pf_rxp gt gr _ Hpa))
               (I1 e1 ltac:(lia) D0 G0 _ H1' HG HE N HD) (I1 e2 ltac:(lia) D0 G0 _ H2' HG HE N HD)).
  - destruct (swap_node G0 N T2 T1 HG HN HT) as (gt & gr & Ht & Hr & Hfix & HT2 & HE).
    pose proof (move_node _ _ _ _ gt gr N H1 Ht Hr HD Hfix) as H1'.
    assert (Hb' : forall x, x `notin` dom G0 `union` fv_exp e2 ->
      atyping D0 ((x ~ sch_mono (rxp gt gr T1)) ++ G0) (open_exp_wrt_exp e2 (e_fvar_f x)) T2)
      by (intros x Hx; exact (move_bind _ _ _ _ _ _ gt gr N (Hb x Hx) Ht Hr Hfix HT2 HD)).
    destruct (is_gen_value e1) eqn:Eg.
    + refine (CQ_Let D0 G0 e1 e2 T2 (fun _ => rxp gt gr T1) (fun _ _ => k_Any) (fun _ _ => rk_any) (fun _ => rxp gt gr T1)
                Eg _ _ _ _ _ _).
      * intros B. exact (conj HE (pf_rxp gt gr _ (Hv eq_refl))).
      * intros B Hl a Ha. cbv beta. discriminate.
      * intros B a Ha. exfalso. exact (gen_empty _ _ _ Ha).
      * intros B r Hr'. exfalso. exact (gen_empty_r' _ _ _ Hr').
      * intros B. cbv beta.
        assert (Hde : denv_eq D0 (LEnv D0 G0 (rxp gt gr T1) (rxp gt gr T1) (fun _ => k_Any) (fun _ => rk_any)))
          by (apply denv_eq_extr_empty; [ intros a Ha; exact (gen_empty _ _ _ Ha)
                                         | intros r Hr'; exact (gen_empty_r' _ _ _ Hr') ]).
        exact (I1 e1 ltac:(lia) _ G0 _ (atyping_pw _ _ _ _ H1' _ Hde) HG HE N (Dsupp2_eq _ _ _ Hde HD)).
      * intros B x Hx. cbv beta.
        refine (I1 _ _ D0 ((x ~ gen (pin_ctx (rxp gt gr T1) G0) (rxp gt gr T1) (fun _ => k_Any) (fun _ => rk_any)) ++ G0) T2
                  (atyping_al _ _ _ _ (Hb' x Hx) _
                     (ctx_alA_cons x _ _ _ _ (sch_alA_gen_mono G0 _ _ _) (ctx_alA_refl G0)))
                  (GEv_cons_any x (gen (pin_ctx (rxp gt gr T1) G0) (rxp gt gr T1) (fun _ => k_Any) (fun _ => rk_any)) G0 HE HG) HT N HD).
        rewrite esz_open. lia.
    + refine (CQ_LetMono D0 G0 e1 e2 (rxp gt gr T1) T2 Eg (I1 e1 ltac:(lia) D0 G0 _ H1' HG HE N HD) _).
      intros x Hx.
      refine (I1 _ _ D0 ((x ~ sch_mono (rxp gt gr T1)) ++ G0) T2 (Hb' x Hx) (GEv_cons_any x (sch_mono (rxp gt gr T1)) G0 HE HG) HT N HD).
      rewrite esz_open. lia.
  - refine (cv_letG D0 G0 e1 e2 T1 T2 k rk Tm N Hg Hp Hl H1 Hb HG HT HD _ _).
    + intros D' T' N' Hd HT' HN'. exact (I1 e1 ltac:(lia) D' G0 T' Hd HG HT' N' HN').
    + intros x s Hx Hsg Hd.
      refine (I1 _ _ D0 ((x ~ s) ++ G0) T2 Hd Hsg HT N HD). rewrite esz_open. lia.
  - refine (cv_letrec D0 G0 fs e2 R T0 k rk N Hfg Hpr HF Hb HG HT HD _ _).
    + intros p D' R' N' Hp Hd HT' HN'.
      refine (I2 _ _ D' ((p ~ sch_mono (typ_Record R')) ++ G0) R' Hd
                (GEv_cons_any p (sch_mono (typ_Record R')) G0 HT' HG) HT' N' HN').
      rewrite fsz_open. lia.
    + intros x s Hx Hsg Hd.
      refine (I1 _ _ D0 ((x ~ s) ++ G0) T0 Hd Hsg HT N HD). rewrite esz_open. lia.
  - destruct (swap_node G0 N T0 (typ_Record (row_Ext l T0 R)) HG HN HT) as (gt & gr & Ht & Hr & Hfix & HT0 & HE).
    pose proof (move_node _ _ _ _ gt gr N H1 Ht Hr HD Hfix) as H1'.
    rewrite rxp_record, rxp_ext, HT0 in H1', HE.
    destruct (EvT_ext_inv _ _ _ HE) as [_ HER].
    exact (CQ_Proj D0 G0 e0 l T0 (rxpr gt gr R) (conj HT Hpt) (prf_rxpr gt gr _ Hpr) HER
             (I1 e0 ltac:(lia) D0 G0 _ H1' HG HE N HD)).
  - destruct (swap_node G0 N (typ_Record R) (typ_Record (row_Ext l T0 R)) HG HN HT) as (gt & gr & Ht & Hr & Hfix & HR & HE).
    pose proof (move_node _ _ _ _ gt gr N H1 Ht Hr HD Hfix) as H1'.
    rewrite rxp_record in HR. injection HR as HR'.
    rewrite rxp_record, rxp_ext, HR' in H1', HE.
    exact (CQ_Restrict D0 G0 e0 l (rxp gt gr T0) R (conj (proj1 (EvT_ext_inv _ _ _ HE)) (pf_rxp gt gr _ Hpt)) Hpr HT Hl
             (I1 e0 ltac:(lia) D0 G0 _ H1' HG HE N HD)).
  - exact (CQ_Rec D0 G0 fs R Hnm Hdl (cv_fields n ICV D0 G0 fs R Hf ltac:(lia) HG HT N HD)).
  - exact (CQ_Con D0 G0 w tg e0 Ts Htg Hlen (conj HT Hpg)
             (I1 e0 ltac:(lia) D0 G0 _ H1 HG (EvT_tag_payload w Ts tg (EvT_spine_inv Ts HT)) N HD)).
  - destruct (swap_node G0 N T0 (typ_Grp w (spine Ts)) HG HN HT) as (gt & gr & Ht & Hr & Hfix & HT0 & HE).
    pose proof (move_node _ _ _ _ gt gr N H1 Ht Hr HD Hfix) as H1'. rewrite rxp_grp in H1', HE.
    pose proof (move_arms _ _ _ _ _ _ gt gr N HA Ht Hr Hfix HT0 HD) as HA'.
    refine (CQ_Match D0 G0 w (map (rxp gt gr) Ts) e0 ars T0 _ (conj HE _) (conj HT HpT)
              (arms_wf_b_complete _ _ Hwf) (I1 e0 ltac:(lia) D0 G0 _ H1' HG HE N HD)
              (cv_arms n ICV D0 G0 w _ T0 ars HA' ltac:(lia) HG HT HE N HD)).
    + rewrite length_map. exact Hlen.
    + rewrite <- rxp_grp. exact (pf_rxp gt gr _ Hpg).
Qed.

Lemma cv_atyping : forall n, CV n -> forall D G e T, atyping D G e T -> esz e < S n ->
  GEv_any G -> EvT T -> forall N, Dsupp2 D N -> ctypingQ D G e T.
Proof.
  intros n ICV D G e T Hp Hs HG HT N HD.
  destruct (atyping_anc _ _ _ _ Hp) as (T0 & Ha & Ht).
  destruct (swap_node G N T T0 HG (proj2 (proj2 HD)) HT) as (gt & gr & Hgt & Hgr & Hfix & HrT & HE).
  pose proof (move_anc D G e T0 gt gr N Ha Hgt Hgr HD Hfix) as Ha'.
  pose proof (cv_anc n ICV D G e (rxp gt gr T0) Ha' Hs HG HE N HD) as Hq.
  refine (CQ_Conv D G e (rxp gt gr T0) T Hq _).
  pose proof (teq_rxp gt gr _ _ Ht) as Ht'. rewrite HrT in Ht'. exact Ht'.
Qed.

Theorem CV_all : forall n, CV n.
Proof.
  induction n as [|n IH].
  - refine (conj (fun e Hs => _) (conj (fun fs Hs => _) (fun ars Hs => _))); exfalso; lia.
  - refine (conj _ (conj _ _)).
    + intros e Hs D G T Hp HG HT N HD. exact (cv_atyping n IH D G e T Hp Hs HG HT N HD).
    + intros fs Hs D G R Hf HG HT N HD. exact (cv_fields n IH D G fs R Hf Hs HG HT N HD).
    + intros ars Hs D G w Ts T Ha HG HT HTs N HD. exact (cv_arms n IH D G w Ts T ars Ha Hs HG HT HTs N HD).
Qed.

Theorem atyping_ctypingQ_ev : forall e T, atyping d_any nil e T -> EvT T -> ctypingQ d_any nil e T.
Proof.
  intros e T H HT.
  exact (cv_atyping (esz e) (CV_all (esz e)) d_any nil e T H (Nat.lt_succ_diag_r _) GEv_nil HT {} Dsupp2_any).
Qed.
