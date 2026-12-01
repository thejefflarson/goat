(* Completeness of algorithm W, stage 7.9d: the induction's cases over the
   fragment (docs/design/phase7-proof-plan.md).

   Each case is a lemma from the statements of its premises ([QStmt]) to the
   statement of the construct, the shape of the cases in GoatCompleteCoreW.v on
   [DoneQ] (GoatCompleteDoneQ.v).  A [QStmt] reads: from any state [QS]
   (GoatCompleteQKit.v) the run of the term is a [DoneQ] whose result type is
   convertible to the derivation's.  A case runs its premises in the order the
   algorithm does, keeping the accumulated step and equations in [Acc]; a
   unifier call is [unify_stepQ].  GoatCompleteQ.v puts the cases under one
   induction.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferW.
Require Import Goat.GoatHeld.
Require Import Goat.GoatHeldSound.
Require Import Goat.GoatElab.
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
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

Definition QStmt (Dd : denv) (Gd : ctx) (e : exp) (T1 : typ) : Prop :=
  forall L LR D n Sg G, QS Dd Gd L LR D n Sg G -> DoneQ L LR Dd G e D n Sg T1.

(* ---- small facts ---- *)

Lemma FrQ_empty : forall D' Dd S n c, pf c -> ps S c -> ftv_typ c [<=] {} -> frv_typ c [<=] {} -> FrQ D' Dd S n c.
Proof.
  intros D' Dd S n c Hp Hs Hf Hr.
  refine (conj Hp (conj (conj _ _) (conj Hs (conj (conj _ _) _)))).
  - intros y Hy. exfalso. exact (proj1 (AtomSetFacts.empty_iff y) (Hf y Hy)).
  - intros y Hy. exfalso. exact (proj1 (AtomSetFacts.empty_iff y) (Hr y Hy)).
  - intros y Hy. exfalso. exact (proj1 (AtomSetFacts.empty_iff y) (Hf y Hy)).
  - intros y Hy. exfalso. exact (proj1 (AtomSetFacts.empty_iff y) (Hr y Hy)).
  - exact (LiveG_mono _ _ _ _ _ _ _ _ _ Hf Hr (LiveG_empty evA evA D' Dd S)).
Qed.

Lemma FrQ_heqs_nil : forall D' Dd S0 n, FrQ D' Dd S0 n (heqs_ty nil).
Proof. intros. exact (FrQ_unit D' Dd S0 n). Qed.

Lemma FrQ_var_fresh : forall D' Dd Sx n L LR,
  LiveG evA evA (L `union` {{ ea n }}) LR D' Dd Sx -> FrQ D' Dd Sx (S n) (typ_Var (ea n)).
Proof.
  intros D' Dd Sx n L LR Hl.
  refine (conj I (conj (conj _ _) (conj I (conj (EvT_var_ea n) _)))).
  - intros y Hy. simpl in Hy. apply AtomSetFacts.singleton_iff in Hy. subst y. apply old_ea. lia.
  - intros y Hy. simpl in Hy. exfalso. revert Hy. fsetdec.
  - refine (LiveG_mono _ _ _ _ _ _ _ _ _ _ _ Hl).
    + intros y Hy. simpl in Hy. apply AtomSetFacts.singleton_iff in Hy. subst y. exact (in_fresh n L).
    + intros y Hy. simpl in Hy. exfalso. revert Hy. fsetdec.
Qed.

Lemma lnT_pack_l : forall s L LR T H,
  ftv_typ T [<=] lnT s L LR (pack T H) /\ frv_typ T [<=] lnR s L LR (pack T H).
Proof.
  intros s L LR T H. split; intros y Hy.
  - apply (ftv_lnT s L LR (pack T H)). unfold pack. simpl. apply AtomSetFacts.union_iff. left. exact Hy.
  - apply (frv_lnR s L LR (pack T H)). unfold pack. simpl. apply AtomSetFacts.union_iff. left. exact Hy.
Qed.

Lemma apT_fresh : forall S n U L V, LOld n L -> ftv_typ V [<=] L -> apT (supd S (ea n) U) V = apT S V.
Proof.
  intros S n U L V Hlo Hv. unfold apT. apply ap_typ_ext.
  - intros a Ha. change (sT (supd S (ea n) U) a = sT S a). apply supd_other.
    intro E. exact (Hlo a (Hv a Ha) n (le_n n) E).
  - intros r _. reflexivity.
Qed.

Lemma ps_fresh : forall S n U L V, LOld n L -> pf V -> ftv_typ V [<=] L -> ps S V -> ps (supd S (ea n) U) V.
Proof.
  intros S n U L V Hlo Hp Hv Hs.
  refine (proj1 (ps_agree S (supd S (ea n) U)) V Hp _ Hs).
  intros x Hx. symmetry. apply supd_other. intro E. exact (Hlo x (Hv x Hx) n (le_n n) E).
Qed.

Lemma Acc_run : forall Dd L LR Sg n s D' n' S2 T H,
  SemW evA evA L LR Dd Sg n s D' n' S2 -> HOkC S2 n' H -> FrQ D' Dd S2 n' (pack T H) ->
  Acc Dd L LR Sg n s D' n' S2 H (lnT s L LR (pack T H)) (lnR s L LR (pack T H)).
Proof.
  intros Dd L LR Sg n s D' n' S2 T H Hs Hok Hfr.
  exact (conj Hs (conj (limgT_lnT s L LR _) (conj (limgR_lnR s L LR _) (conj Hok
           (conj (EqLive_pack s L LR T H) (proj2 (FrQ_pack_inv _ _ _ _ _ _ Hfr))))))).
Qed.

Lemma QS_bind : forall Dd Gd L LR D n Sg G x Ta T1,
  QS Dd Gd L LR D n Sg G -> pf Ta -> atT n Ta -> EvT Ta -> ftv_typ Ta [<=] L -> frv_typ Ta [<=] LR ->
  ps Sg Ta -> teq (apT Sg Ta) T1 ->
  QS Dd ((x ~ sch_mono T1) ++ Gd) L LR D n Sg ((x ~ sch_mono Ta) ++ G).
Proof.
  intros Dd Gd L LR D n Sg G x Ta T1 (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & HG & HGL & HPS & HC & HM)
    Hp Ha He Hl Hr Hps Ht.
  exact (conj Hd (conj Hrow (conj Hlo (conj Hlro (conj HLE (conj HRE (conj HLv
    (conj (GOkP_cons n x _ G (SOkP_mono n Ta Hp Ha He) HG)
    (conj (GLiveP_cons L LR x Ta G Hl Hr HGL)
    (conj (GPsP_cons_mono Sg x Ta G Hp Hps HPS)
      (conj (CIP_cons PQ Dd Sg Gd G x T1 Ta HC Ht)
            (@Forall_cons _ (fun b : atom * scheme => exists T, snd b = sch_mono T) (x, sch_mono Ta) G
               (ex_intro _ Ta eq_refl) HM)))))))))))).
Qed.

(* The unifier on two types over the state's live sets. *)
Lemma QS_unify : forall Dd Gd L LR D n Sx G X1 X2,
  QS Dd Gd L LR D n Sx G -> pf X1 -> pf X2 -> ftv_typ X1 [<=] L -> frv_typ X1 [<=] LR ->
  ftv_typ X2 [<=] L -> frv_typ X2 [<=] LR -> ps Sx X1 -> ps Sx X2 -> teq (apT Sx X1) (apT Sx X2) ->
  exists s D' n' S3, Stable (fun f => unify_coD f D X1 X2 n = Some (s, D', nil, n')) /\
    SemW evA evA L LR Dd Sx n s D' n' S3.
Proof.
  intros Dd Gd L LR D n Sx G X1 X2 (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & _) P1 P2 A1 B1 A2 B2 S1 S2 Heq.
  exact (unify_stepQ Dd D Sx L LR X1 X2 n Hd Hrow Hlo Hlro HLE HRE HLv P1 P2 A1 B1 A2 B2 S1 S2 Heq).
Qed.

(* The unifier against a template over one fresh atom: the run ends in the
   step before the fresh atom, and the atom's image is the derivation's [U]. *)
Lemma QS_unify_fresh : forall Dd Gd L LR D D' n Sx G k U X1 X2,
  QS Dd Gd L LR D n Sx G -> DOk D' (S n) -> Drow D' -> D' (ea n) = k ->
  (forall a, a `in` L -> D' a = D a) -> (forall q, drk D' q = drk D q) ->
  sat Dd k U -> PQ U -> (NQ k -> forall R, U <> typ_Record R) ->
  pf X1 -> pf X2 -> ftv_typ X1 [<=] L -> frv_typ X1 [<=] LR ->
  ftv_typ X2 [<=] L `union` {{ ea n }} -> frv_typ X2 [<=] LR ->
  ps Sx X1 -> ps (supd Sx (ea n) U) X2 -> teq (apT Sx X1) (apT (supd Sx (ea n) U) X2) ->
  exists s D3 n3 S3, Stable (fun f => unify_coD f D' X1 X2 (S n) = Some (s, D3, nil, n3)) /\
    SemW evA evA L LR Dd Sx n s D3 n3 S3 /\ FrQ D3 Dd S3 n3 (apT s (typ_Var (ea n))) /\
    teq U (apT S3 (apT s (typ_Var (ea n)))) /\
    SemW evA evA (L `union` {{ ea n }}) LR Dd (supd Sx (ea n) U) (S n) s D3 n3 S3.
Proof.
  intros Dd Gd L LR D D' n Sx G k U X1 X2 HQ Hd' Hrow' Hk Hag Hdr Hsat HPQ HNQ P1 P2 A1 B1 A2 B2 S1 S2 Heq.
  pose proof HQ as (_ & _ & Hlo & _).
  pose proof (QS_fresh Dd Gd L LR D D' n Sx G k U HQ Hd' Hrow' Hk Hag Hdr Hsat HPQ HNQ)
    as (_ & _ & _ & _ & _ & _ & HLv' & _).
  destruct (unify_stepQ Dd D' (supd Sx (ea n) U) (L `union` {{ ea n }}) LR X1 X2 (S n)
              Hd' Hrow' (LOld_fresh n L Hlo) (LOld_mono n (S n) LR (Nat.le_succ_diag_r n) (proj1 (proj2 (proj2 (proj2 HQ)))))
              (LEv_fresh n L (proj1 (proj2 (proj2 (proj2 (proj2 HQ))))))
              (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HQ)))))) HLv' P1 P2
              (fun y Hy => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl (A1 y Hy))) B1 A2 B2
              (ps_fresh Sx n U L X1 Hlo P1 A1 S1) S2
              (eq_ind_r (fun Z => teq Z _) Heq (apT_fresh Sx n U L X1 Hlo A1)))
    as (s & D3 & n3 & S3 & St & Sem).
  pose proof (SemW_unfresh evA evA L LR Dd Sx n U s D3 n3 S3 Hlo Sem) as Sem'.
  exists s, D3, n3, S3. refine (conj St (conj Sem' (conj _ (conj _ Sem)))).
  - exact (FrQ_ap _ _ _ _ _ _ _ _ _ (typ_Var (ea n)) Sem (ftv_var_fresh n L)
             (fun y Hy => False_rect _ (proj1 (AtomSetFacts.empty_iff y) Hy)) I I (EvT_var_ea n)).
  - pose proof (SemW_F _ _ _ _ _ _ _ _ _ _ _ Sem (ea n) (in_fresh n L)) as F.
    rewrite supd_same in F. rewrite apT_Var. exact F.
Qed.

(* ---- constants ---- *)

Lemma Q_const : forall Dd Gd e c T1,
  (forall D G n f, infer true (S f) D G e n = Some (sid, D, c, n, e, nil)) ->
  (c = typ_Int \/ c = typ_Float \/ c = typ_Bool \/ c = typ_Unit \/ c = typ_String) ->
  teq c T1 -> QStmt Dd Gd e T1.
Proof.
  intros Dd Gd e c T1 Hi Hc Ht L LR D n Sg G HQ.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & _ & _ & HLv & _).
  assert (Hnone : ftv_typ c [<=] {} /\ frv_typ c [<=] {}).
  { destruct Hc as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ]; simpl; split; fsetdec. }
  assert (Hpf : pf c) by (destruct Hc as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ]; exact I).
  assert (Hps : ps Sg c) by (destruct Hc as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ]; exact I).
  refine (DoneQ_mk L LR Dd G e D n Sg T1 sid D n Sg c e nil _ _ _ (Forall_nil _) _ eq_refl eq_refl).
  - exists 1. intros f Hf. destruct f as [|f]; [ lia | exact (Hi D G n f) ].
  - exact (SemW_id evA evA L LR Dd Sg D n Hd Hrow Hlo Hlro HLv).
  - exact (FrQ_pack _ _ _ _ _ _ (FrQ_empty _ _ _ _ c Hpf Hps (proj1 Hnone) (proj2 Hnone)) (FrQ_heqs_nil _ _ _ _)).
  - change (teq (apT Sg c) T1). destruct Hc as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ]; exact Ht.
Qed.

Lemma Q_num : forall Dd Gd i T, sat Dd k_Literal T -> PQ T -> QStmt Dd Gd (e_num i) T.
Proof.
  intros Dd Gd i T Hsat HPQ L LR D n Sg G HQ.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & _ & _ & HLv & _).
  pose proof (QS_fresh Dd Gd L LR D (upd D (ea n) k_Literal) n Sg G k_Literal T HQ
                (DOk_upd D n k_Literal Hd) (Drow_upd _ _ _ Hrow) (upd_same _ _ _)
                (fun a Ha => upd_other D (ea n) k_Literal a (fun E => Hlo a Ha n (le_n n) E))
                (fun _ => eq_refl) Hsat HPQ (ltac:(intros [H|H]; discriminate H)))
    as (_ & _ & _ & _ & _ & _ & HLv' & _).
  refine (DoneQ_mk L LR Dd G (e_num i) D n Sg T sid (upd D (ea n) k_Literal) (S n) (supd Sg (ea n) T)
            (typ_Var (ea n)) (e_num i) nil _ _ _ (Forall_nil _) _ eq_refl eq_refl).
  - exists 1. intros f Hf. destruct f as [|f]; [ lia | reflexivity ].
  - exact (SemW_fresh evA evA L LR Dd D Sg n k_Literal T Hd Hrow Hlo Hlro HLv).
  - exact (FrQ_pack _ _ _ _ _ _ (FrQ_var_fresh _ _ _ n L LR HLv') (FrQ_heqs_nil _ _ _ _)).
  - rewrite apT_Var, supd_same. apply teq_refl.
Qed.
