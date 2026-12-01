(* Completeness of algorithm W, stages 7.9d and 7.9f: variables, conversion,
   projection and restriction (GoatCompleteQCases.v has the machinery).  A
   variable is read at an instance of the scheme the derivation's context binds
   ([instQ], GoatCompleteSchQ.v): the run finds either a monotype there, whose
   instance is the type itself, or a scheme, which [var_sch_doneQ]
   (GoatCompleteVarP.v) instantiates.  Axiom- and admit-free. *)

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
Require Import Goat.GoatCompleteRehold.
Require Import Goat.GoatCompleteVarP.
Require Import Goat.GoatCompleteQKit.
Require Import Goat.GoatCompleteQCases.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma GPsP_lookup : forall Sg G x sc, GPsP Sg G -> lookup x G = Some sc -> ps (sfixU sc Sg) (s_body sc).
Proof.
  intros Sg G x sc H. induction H as [|[y s0] G Hb _ IH]; intros Hl; [ discriminate Hl | ].
  cbn [lookup] in Hl. destruct (Atom.eq_dec x y) as [_|_].
  - injection Hl as Hl. subst s0. exact Hb.
  - exact (IH Hl).
Qed.

Lemma SOkP_mono_ev : forall n T, SOkP n (sch_mono T) -> EvT T.
Proof.
  intros n T ((_ & _ & H1 & H2) & _). split.
  - intros a Ha. apply H1. unfold ftv_sch. cbn [sch_mono s_body s_tq]. fsetdec.
  - intros a Ha. apply H2. unfold frv_sch. cbn [sch_mono s_body s_rq]. fsetdec.
Qed.

Lemma instQ_mono : forall Pt D T, instQ Pt D T (sch_mono T).
Proof.
  intros Pt D T. exists idt, idr.
  refine (conj (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))) (conj _ (conj _ _))).
  - intros a _. reflexivity.
  - intros r _. reflexivity.
  - symmetry. apply ap_typ_pointwise_id; reflexivity.
  - intros a Ha. simpl in Ha. fsetdec.
  - intros r Hr. simpl in Hr. fsetdec.
  - apply lc_sub_id.
  - intros a Ha. simpl in Ha. fsetdec.
  - intros r Hr. simpl in Hr. fsetdec.
  - intros r Hr. simpl in Hr. fsetdec.
  - intros a Ha. simpl in Ha. fsetdec.
  - intros a Ha. simpl in Ha. fsetdec.
Qed.

(* The run's context binds the variable to a monotype. *)
Lemma Q_var_monorun : forall Dd Gd L LR D n Sg G x T' T,
  QS Dd Gd L LR D n Sg G -> lookup x G = Some (sch_mono T') -> teq (apT Sg T') T ->
  DoneQ L LR Dd G (e_fvar_f x) D n Sg T.
Proof.
  intros Dd Gd L LR D n Sg G x T' T HQ Hlk Ht.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & HG & HGL & HPS & HC).
  pose proof (GOkP_lookup n G x _ HG Hlk) as Hso.
  destruct (SOkP_mono_inv n T' Hso) as (Hp & Ha).
  pose proof (SOkP_mono_ev n T' Hso) as He.
  pose proof (GPsP_lookup Sg G x _ HPS Hlk) as Hps0.
  assert (Hps : ps Sg T').
  { refine (proj1 (ps_agree (sfixU (sch_mono T') Sg) Sg) T' Hp _ Hps0).
    intros y _. apply sfixU_tout. simpl. fsetdec. }
  destruct (GLiveP_lookup L LR G x _ HGL Hlk) as (Hf & Hr).
  assert (Hf' : ftv_typ T' [<=] L) by (intros y Hy; exact (Hf y (proj2 (ftv_sch_mono T' y) Hy))).
  assert (Hr' : frv_typ T' [<=] LR) by (intros y Hy; exact (Hr y (proj2 (frv_sch_mono T' y) Hy))).
  refine (DoneQ_mk L LR Dd G (e_fvar_f x) D n Sg T sid D n Sg T' (e_fvar_f x) nil _ _ _ (Forall_nil _) Ht eq_refl eq_refl).
  - exists 1. intros f Hf0. destruct f as [|f]; [ lia | ].
    cbn [infer]. rewrite Hlk, instantiate_mono, inst_pres_mono, rh_t_nil. reflexivity.
  - exact (SemW_id evA evA L LR Dd Sg D n Hd Hrow Hlo Hlro HLv).
  - exact (FrQ_pack _ _ _ _ _ _ (conj Hp (conj Ha (conj Hps (conj He (LiveG_mono _ _ _ _ _ _ _ _ _ Hf' Hr' HLv)))))
             (FrQ_heqs_nil _ _ _ _)).
Qed.

(* The run's context binds the variable to a scheme the derivation's compares
   with: the instance the derivation reads is convertible to an instance of the
   comparison scheme, which [var_sch_doneQ] reads off the run. *)
Lemma Q_var_sch : forall Dd Gd L LR D n Sg G x s sc T,
  QS Dd Gd L LR D n Sg G -> lookup x G = Some sc -> SchIP PQ Dd Sg s sc -> instQ PQ Dd T s ->
  DoneQ L LR Dd G (e_fvar_f x) D n Sg T.
Proof.
  intros Dd Gd L LR D n Sg G x s sc T HQ Hlk Hs Hi.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & HG & HGL & HPS & HC).
  destruct (sch_leQ_inst PQ Dd _ _ T Hs Hi) as (T'' & Hi2 & Hte).
  destruct (instQ_cls PQ Dd T'' sc Sg Hi2) as (st & sr & (t1 & t2 & t3 & t4 & t5 & t6 & t7 & t8) & HRK & HNN & HPI).
  cbn [apS s_tq s_rq s_sk s_rk s_body] in t1, t2, t3, t4, t5, t7, t8.
  refine (var_sch_doneQ PQ L LR Dd D G n Sg x sc st sr T (fun X H => proj1 H) Hd Hrow Hlo Hlro HLv HG HGL Hlk
            (GPsP_lookup Sg G x _ HPS Hlk) HRK HNN HPI t1 t2 t4 t5 t7 t8 _).
  rewrite t3 in Hte. exact Hte.
Qed.

Lemma Q_var : forall Dd Gd x s T, uniq Gd -> binds x s Gd -> instQ PQ Dd T s -> QStmt Dd Gd (e_fvar_f x) T.
Proof.
  intros Dd Gd x s T Hu Hb Hi L LR D n Sg G HQ.
  pose proof HQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HC).
  destruct (CIP_lookup PQ Dd Sg Gd G x s HC Hu Hb) as (sc & Hlk & [(T1 & T0 & E1 & E2 & Ht)|Hs]).
  - subst s sc.
    assert (HT : T = T1).
    { destruct (instQ_instT PQ Dd T _ Hi) as (st & sr & t1 & t2 & t3 & t4 & t5 & t6 & _).
      exact (inst_mono_eq Dd T T1 (ex_intro _ st (ex_intro _ sr (conj t1 (conj t2 (conj t3 (conj t4 (conj t5 t6)))))))). }
    subst T. exact (Q_var_monorun Dd Gd L LR D n Sg G x T0 T1 HQ Hlk Ht).
  - exact (Q_var_sch Dd Gd L LR D n Sg G x s sc T HQ Hlk Hs Hi).
Qed.

Lemma Q_conv : forall Dd Gd e T T', QStmt Dd Gd e T -> teq T T' -> QStmt Dd Gd e T'.
Proof.
  intros Dd Gd e T T' IH Hteq L LR D n Sg G HQ.
  destruct (DoneQ_inv _ _ _ _ _ _ _ _ _ (IH L LR D n Sg G HQ))
    as (s & D' & n' & S2 & T0 & e' & H & Hst & Hsem & Hfr & Hok & Ht & Hg & Hl).
  exact (DoneQ_mk L LR Dd G e D n Sg T' s D' n' S2 T0 e' H Hst Hsem Hfr Hok (teq_trans _ _ _ Ht Hteq) Hg Hl).
Qed.

Lemma Q_proj : forall Dd Gd e1 l A R, PQ A -> prf R -> EvR R ->
  QStmt Dd Gd e1 (typ_Record (row_Ext l A R)) -> QStmt Dd Gd (e_proj e1 l) A.
Proof.
  intros Dd Gd e1 l A R (HEA & HpA) HpR HER IH L LR D n Sg G HQ.
  pose proof HQ as (_ & _ & _ & _ & HLE & HRE & _).
  exact (DoneQ_proj L LR Dd G e1 l D n Sg A R HLE HRE HpA HpR HEA HER (IH L LR D n Sg G HQ)).
Qed.

Lemma Q_restrict : forall Dd Gd e1 l A R, PQ A -> prf R -> EvR R -> rlacksD Dd l R = true ->
  QStmt Dd Gd e1 (typ_Record (row_Ext l A R)) -> QStmt Dd Gd (e_restrict e1 l) (typ_Record R).
Proof.
  intros Dd Gd e1 l A R (HEA & HpA) HpR HER Hlk IH L LR D n Sg G HQ.
  pose proof HQ as (_ & _ & _ & _ & HLE & HRE & _).
  exact (DoneQ_restrict L LR Dd G e1 l D n Sg A R HLE HRE HpA HpR HEA HER Hlk (IH L LR D n Sg G HQ)).
Qed.
