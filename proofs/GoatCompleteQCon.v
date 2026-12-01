(* Completeness of algorithm W, stage 7.9e: tag construction over the fragment
   (docs/design/phase7-proof-plan.md).

   [con] runs its payload, then unifies the payload's type with the tag's
   payload at one fresh atom per parameter of the group
   (GoatCompleteQTagLib.v); the atoms stand for the derivation's parameters.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatMu.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferW.
Require Import Goat.GoatHeld.
Require Import Goat.GoatHeldSound.
Require Import Goat.GoatInferSound.
Require Import Goat.GoatHeldInst.
Require Import Goat.GoatElab.
Require Import Goat.GoatClose.
Require Import Goat.GoatMeta.
Require Import Goat.GoatCoerce.
Require Import Goat.GoatCompleteHeld.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteCtx.
Require Import Goat.GoatCompleteCore.
Require Import Goat.GoatCompleteLive.
Require Import Goat.GoatCompleteLiveRf.
Require Import Goat.GoatCompleteBound.
Require Import Goat.GoatCompleteCtxW.
Require Import Goat.GoatCompleteSchQ.
Require Import Goat.GoatCompleteCtxP.
Require Import Goat.GoatCompleteDoneQ.
Require Import Goat.GoatCompleteRecs.
Require Import Goat.GoatCompleteQKit.
Require Import Goat.GoatCompleteQCases.
Require Import Goat.GoatCompleteQCases2.
Require Import Goat.GoatCompleteQCases3.
Require Import Goat.GoatCompleteQRec.
Require Import Goat.GoatTags.
Require Import Goat.GoatCompleteQTagLib.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma fresh_tys_length : forall k n, length (fresh_tys n k) = k.
Proof. induction k as [|k IH]; intros n; simpl; [ reflexivity | f_equal; apply IH ]. Qed.

Lemma Forall_fresh_tys : forall (P : typ -> Prop), (forall a, P (typ_Var a)) -> forall k n, Forall P (fresh_tys n k).
Proof.
  intros P HP k. induction k as [|k IH]; intros n; simpl; constructor; [ exact (HP _) | exact (IH _) ].
Qed.

Lemma Q_con : forall Dd Gd w tg e Ts, tg < length (gtags w) -> length Ts = nparams w ->
  PQ (typ_Grp w (spine Ts)) ->
  QStmt Dd Gd e (tag_payload w Ts tg) -> QStmt Dd Gd (e_con w tg e) (typ_Grp w (spine Ts)).
Proof.
  intros Dd Gd w tg e Ts Htg Hlen HPQ IH L LR D n Sg G HQ.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH L LR D n Sg G HQ))
    as (s1 & D1 & n1 & S1 & T1 & e' & H1 & St1 & Sem1 & Fr1 & Ok1 & Heq1 & Hg1 & Hl1).
  destruct (FrQ_pack_inv _ _ _ _ _ _ Fr1) as [FT1 FH1].
  pose proof (Acc_run Dd L LR Sg n s1 D1 n1 S1 T1 H1 Sem1 Ok1 Fr1) as Acc1.
  pose proof (QS_next Dd Gd L LR D n Sg G s1 D1 n1 S1 (pack T1 H1) HQ Sem1 Fr1) as HQ1.
  pose proof (lnT_pack_l s1 L LR T1 H1) as (HsT & HsT').
  set (Lm := lnT s1 L LR (pack T1 H1)) in *. set (LRm := lnR s1 L LR (pack T1 H1)) in *.
  pose proof HQ1 as (Hd1 & Hrow1 & Hlo1 & _).
  pose proof (PQ_spine w Ts HPQ) as HUs.
  assert (Hspn : spn w 0 (spine (fresh_tys n1 (length Ts)))).
  { exact (spn_len w Ts _ 0 (eq_sym (fresh_tys_length (length Ts) n1)) (proj2 (proj2 HPQ))). }
  assert (HFp : Forall pf (fresh_tys n1 (length Ts))) by exact (Forall_fresh_tys pf (fun _ => I) _ _).
  assert (HFs : Forall (fun T => ps (supds S1 n1 Ts) T) (fresh_tys n1 (length Ts)))
    by exact (Forall_fresh_tys (fun T => ps (supds S1 n1 Ts) T) (fun _ => I) _ _).
  set (X2 := tag_payload w (fresh_tys n1 (length Ts)) tg).
  destruct FT1 as (pT & aT & sT & eT & lT).
  assert (HX2e : apT (supds S1 n1 Ts) X2 = tag_payload w Ts tg).
  { unfold X2. rewrite apT_tag_payload, supds_fresh_tys. reflexivity. }
  destruct (QS_unify_fresh_list Dd Gd Lm LRm D1 n1 S1 (apC s1 G) Ts T1 X2 HQ1 HUs pT
              (pf_tag_payload w _ tg HFp Hspn) HsT HsT'
              (fun y Hy => ftv_spine_fresh Ts n1 Lm y (ftv_tag_payload w _ tg y Hy))
              (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) (frv_spine_fresh _ _ y (frv_tag_payload w _ tg y Hy))))
              sT (ps_tag_payload _ w _ tg HFs)
              (eq_ind_r (fun Z => teq _ Z) Heq1 HX2e))
    as (s2 & D2 & n2 & S3 & Stu & Sem & Semx).
  pose proof (Acc_step Dd L LR Sg n s1 D1 n1 S1 H1 Lm LRm s2 D2 n2 S3 typ_Unit nil Acc1 Sem (Forall_nil _)
                (FrQ_heqs_nil _ _ _ _) (proj1 (sub_nil_heqs _)) (proj2 (sub_nil_heqs _)))
    as (Hsem3 & _ & _ & Hok3 & _ & Fr3).
  rewrite app_nil_r in Hok3, Fr3.
  set (V0 := typ_Grp w (spine (fresh_tys n1 (length Ts)))).
  assert (FV : FrQ D2 Dd S3 n2 (apT s2 V0)).
  { refine (FrQ_ap _ _ Dd _ _ s2 D2 n2 S3 V0 Semx (ftv_spine_fresh Ts n1 Lm)
              (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) (frv_spine_fresh _ _ y Hy)))
              (conj (pf_spine_fresh _ _) Hspn) (ps_spine_fresh _ _ _) (EvT_spine _ (EvT_fresh_tys _ _))). }
  refine (DoneQ_mk L LR Dd G (e_con w tg e) D n Sg (typ_Grp w (spine Ts)) (scomp s2 s1) D2 n2 S3
            (apT s2 V0) (e_con w tg e') (apH s2 H1) _ Hsem3 (FrQ_pack _ _ _ _ _ _ FV Fr3) Hok3 _ _ eq_refl).
  - pose proof (Stable_below _ (Stable_and _ _ St1 Stu)) as HSt. stable_run HSt.
    destruct Hf as (E1 & E2). cbn [infer]. rewrite (proj2 (Nat.ltb_lt _ _) Htg), E1. cbn zeta.
    unfold X2 in E2. rewrite <- Hlen. rewrite E2. reflexivity.
  - apply teq_sym. pose proof (SemW_factor evA evA _ _ Dd _ _ s2 D2 n2 S3 V0 Semx (ftv_spine_fresh Ts n1 Lm)
      (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) (frv_spine_fresh _ _ y Hy)))) as F.
    change (apT (supds S1 n1 Ts) V0) with (typ_Grp w (apT (supds S1 n1 Ts) (spine (fresh_tys n1 (length Ts))))) in F.
    rewrite apT_spine, supds_fresh_tys in F. exact F.
  - cbn [is_gen_value]. exact Hg1.
Qed.
