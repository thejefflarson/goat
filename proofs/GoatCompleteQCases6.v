(* Completeness of algorithm W, stage 7.9d: variables bound to monotypes,
   conversion, projection and restriction (GoatCompleteQCases.v has the
   machinery).  A variable bound to a scheme belongs with the generalizing
   [let], which the induction does not yet have.  Axiom- and admit-free. *)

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
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

Lemma GMono_lookup : forall G x sc, GMono G -> lookup x G = Some sc -> exists T, sc = sch_mono T.
Proof.
  intros G x sc H. induction H as [|[y s0] G (T & HT) _ IH]; intros Hl; [ discriminate Hl | ].
  cbn [lookup] in Hl. destruct (Atom.eq_dec x y) as [_|_].
  - injection Hl as Hl. subst s0. exists T. exact HT.
  - exact (IH Hl).
Qed.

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

Lemma Q_var : forall Dd Gd x T, uniq Gd -> binds x (sch_mono T) Gd -> QStmt Dd Gd (e_fvar_f x) T.
Proof.
  intros Dd Gd x T Hu Hb L LR D n Sg G HQ.
  pose proof HQ as (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & HG & HGL & HPS & HC & HM).
  destruct (CIP_lookup PQ Dd Sg Gd G x (sch_mono T) HC Hu Hb) as (sc & Hlk & Hrel).
  destruct (GMono_lookup G x sc HM Hlk) as (T' & ->).
  assert (Ht : teq (apT Sg T') T).
  { destruct Hrel as [(T1 & T2 & E1 & E2 & Ht)|Hs].
    - pose proof (f_equal s_body E1) as F1. pose proof (f_equal s_body E2) as F2. cbn [s_body sch_mono] in F1, F2.
      subst T1 T2. exact Ht.
    - unfold SchIP in Hs.
      destruct (sch_leQ_inst PQ Dd _ _ T Hs (instQ_mono PQ Dd T)) as (T'' & Hi & Hte).
      destruct Hi as (st & sr & (t1 & t2 & t3 & t4 & t5 & t6 & _) & _).
      assert (HE : T'' = apT (sfixS (sch_mono T') Sg) T').
      { apply (inst_mono_eq Dd). exists st, sr. exact (conj t1 (conj t2 (conj t3 (conj t4 (conj t5 t6))))). }
      assert (Hap : apT (sfixS (sch_mono T') Sg) T' = apT Sg T').
      { unfold apT. apply ap_typ_ext.
        - intros a _. change (sT (sfixS (sch_mono T') Sg) a = sT Sg a). apply sfixS_tout. simpl. fsetdec.
        - intros r _. change (sR (sfixS (sch_mono T') Sg) r = sR Sg r). apply sfixS_rout. simpl. fsetdec. }
      rewrite HE, Hap in Hte. apply teq_sym. exact Hte. }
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
