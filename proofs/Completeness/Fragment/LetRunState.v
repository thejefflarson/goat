(* Completeness of algorithm W, stage 7.9g4: moving the run's state across a generalizing [let]
   (docs/archive/phase7-proof-plan.md).

   A generalizing [let] types its bound term in the derivation's environment extended at the
   generalized atoms and rows, and its body in the original one.  The state moves between the two
   when the generalized atoms avoid what the state's images mention, so the avoid-set is stated on
   both the atoms and the row variables of the images' representatives.

   - [AvF]: the atoms ([BT]) and row variables ([BR]) of the representatives of the images of the
     live atoms and rows lie inside two sets; [AvF_init] reads the sets off the substitution
     ([limgT], [limgR]) and [AvF_limg] keeps them across a step ([AvoidE_limg] with its
     row-variable half).
   - [QS_env] and [SemW_av]: the state and a step read at another derivation environment.
   - [SemW_agree] and [SemW_sid_after]: the step's extension changes at atoms the step does not
     read, and a step followed by the identity step is the same step.
   - [QS_bind_sch]: the state extended by a scheme the run binds.
   - [gen_ren_scQ]: what the run's generalization of an even type in the fragment is.

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Calculus.Conversion.
Require Import Goat.Calculus.Subst.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.Sorts.
Require Import Goat.Inference.Generalize.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Goat.Completeness.Unifier.RecordRows.
Require Import Goat.Completeness.Conversion.Representatives.
Require Import Goat.Completeness.Core.Context.
Require Import Goat.Completeness.Conversion.Live.
Require Import Goat.Completeness.Conversion.Bounds.
Require Import Goat.Completeness.Conversion.Schemes.
Require Import Goat.Completeness.Conversion.ImageClass.
Require Import Goat.Completeness.Conversion.ContextRecords.
Require Import Goat.Completeness.Fragment.NoPresenceUnifier.
Require Import Goat.Completeness.Conversion.ContextW.
Require Import Goat.Completeness.Fragment.LetRunContext.
Require Import Goat.Completeness.Fragment.LetScheme.
Require Import Goat.Completeness.Fragment.LetComparison.
Require Import Goat.Completeness.Fragment.LetDerivationReads.
Require Import Goat.Completeness.Fragment.Kit.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- the avoid-set on representatives, atoms and row variables ---- *)

Definition AvF (BT BR L LR : atoms) (S : sub) : Prop :=
  (forall x, x `in` L -> ftv_typ (erT (sT S x)) [<=] BT /\ frv_typ (erT (sT S x)) [<=] BR) /\
  (forall q, q `in` LR -> ftv_row (erR (sR S q)) [<=] BT /\ frv_row (erR (sR S q)) [<=] BR).

Lemma AvF_init : forall L LR S, AvF (limgT S L LR) (limgR S L LR) L LR S.
Proof.
  intros L LR S. split.
  - intros x Hx. destruct (proj1 er_sub (sT S x)) as [E1 E2]. split.
    + intros y Hy. apply limgT_in. left. exists x. split; [ exact Hx | exact (E1 y Hy) ].
    + intros y Hy. apply limgR_in. left. exists x. split; [ exact Hx | exact (E2 y Hy) ].
  - intros q Hq. destruct (proj2 er_sub (sR S q)) as [E1 E2]. split.
    + intros y Hy. apply limgT_in. right. exists q. split; [ exact Hq | exact (E1 y Hy) ].
    + intros y Hy. apply limgR_in. right. exists q. split; [ exact Hq | exact (E2 y Hy) ].
Qed.

Lemma AvF_mono : forall BT BT' BR BR' L LR S, BT [<=] BT' -> BR [<=] BR' ->
  AvF BT BR L LR S -> AvF BT' BR' L LR S.
Proof.
  intros BT BT' BR BR' L LR S Ht Hr (H1 & H2). split.
  - intros x Hx. destruct (H1 x Hx) as [A B]. split; [ intros y Hy; apply Ht; apply A; exact Hy | intros y Hy; apply Hr; apply B; exact Hy ].
  - intros q Hq. destruct (H2 q Hq) as [A B]. split; [ intros y Hy; apply Ht; apply A; exact Hy | intros y Hy; apply Hr; apply B; exact Hy ].
Qed.

Lemma AvF_sub : forall BT BR L L' LR LR' S, L' [<=] L -> LR' [<=] LR -> AvF BT BR L LR S -> AvF BT BR L' LR' S.
Proof.
  intros BT BR L L' LR LR' S Hl Hr (H1 & H2). split.
  - intros x Hx. exact (H1 x (Hl x Hx)).
  - intros q Hq. exact (H2 q (Hr q Hq)).
Qed.

Lemma AvF_agree : forall BT BR L LR S S', AvF BT BR L LR S ->
  (forall a, a `in` L -> sT S' a = sT S a) -> (forall q, q `in` LR -> sR S' q = sR S q) -> AvF BT BR L LR S'.
Proof.
  intros BT BR L LR S S' (H1 & H2) Ha Hq. split.
  - intros x Hx. rewrite (Ha x Hx). exact (H1 x Hx).
  - intros q Hq'. rewrite (Hq q Hq'). exact (H2 q Hq').
Qed.

Lemma teq_er_sub_f : forall A A' BT BR, teq A A' -> ftv_typ (erT A') [<=] BT -> frv_typ (erT A') [<=] BR ->
  ftv_typ (erT A) [<=] BT /\ frv_typ (erT A) [<=] BR.
Proof.
  intros A A' BT BR Ht H1 H2. destruct (proj1 er_inv A A' Ht) as [E1 E2]. split.
  - intros y Hy. apply H1. exact (proj1 (E1 y) Hy).
  - intros y Hy. apply H2. exact (proj1 (E2 y) Hy).
Qed.

Lemma req_er_sub_f : forall R R' BT BR, req R R' -> ftv_row (erR R') [<=] BT -> frv_row (erR R') [<=] BR ->
  ftv_row (erR R) [<=] BT /\ frv_row (erR R) [<=] BR.
Proof.
  intros R R' BT BR Ht H1 H2. destruct (proj2 er_inv R R' Ht) as [E1 E2]. split.
  - intros y Hy. apply H1. exact (proj1 (E1 y) Hy).
  - intros y Hy. apply H2. exact (proj1 (E2 y) Hy).
Qed.

(* The images of the live atoms and rows keep their bounds through a step. *)
Lemma AvF_limg : forall BT BR E F L LR DT Sg n s D' n' S2,
  AvF BT BR L LR Sg -> SemW E F L LR DT Sg n s D' n' S2 ->
  AvF BT BR (limgT s L LR) (limgR s L LR) S2.
Proof.
  intros BT BR E F L LR DT Sg n s D' n' S2 (HA1 & HA2) Hs.
  pose proof (SemW_SIg _ _ _ _ _ _ _ _ _ _ _ Hs) as (_ & Hx & Hq).
  pose proof (SemW_F _ _ _ _ _ _ _ _ _ _ _ Hs) as Fx. pose proof (SemW_FR _ _ _ _ _ _ _ _ _ _ _ Hs) as Fr.
  assert (Ty : forall y, y `in` L -> forall z,
    (z `in` ftv_typ (sT s y) -> ftv_typ (erT (sT S2 z)) [<=] BT /\ frv_typ (erT (sT S2 z)) [<=] BR) /\
    (z `in` frv_typ (sT s y) -> ftv_row (erR (sR S2 z)) [<=] BT /\ frv_row (erR (sR S2 z)) [<=] BR)).
  { intros y Hy z. destruct (Hx y Hy) as (P & _ & PS).
    pose proof (proj1 (er_ap_sub S2) _ P PS) as (E1 & E2).
    pose proof (proj1 (er_ap_sub_frv S2) _ P PS) as (E3 & E4).
    destruct (HA1 y Hy) as [Ha1 Ha2].
    destruct (teq_er_sub_f _ _ BT BR (teq_sym _ _ (Fx y Hy)) Ha1 Ha2) as [Hb1 Hb2].
    split; intros Hz; split; intros y' Hy'.
    - apply Hb1. exact (E1 z Hz y' Hy').
    - apply Hb2. exact (E3 z Hz y' Hy').
    - apply Hb1. exact (E2 z Hz y' Hy').
    - apply Hb2. exact (E4 z Hz y' Hy'). }
  assert (Tq : forall q, q `in` LR -> forall z,
    (z `in` ftv_row (sR s q) -> ftv_typ (erT (sT S2 z)) [<=] BT /\ frv_typ (erT (sT S2 z)) [<=] BR) /\
    (z `in` frv_row (sR s q) -> ftv_row (erR (sR S2 z)) [<=] BT /\ frv_row (erR (sR S2 z)) [<=] BR)).
  { intros q Hq' z. destruct (Hq q Hq') as (P & _ & PS).
    pose proof (proj2 (er_ap_sub S2) _ P PS) as (E1 & E2).
    pose proof (proj2 (er_ap_sub_frv S2) _ P PS) as (E3 & E4).
    destruct (HA2 q Hq') as [Ha1 Ha2].
    destruct (req_er_sub_f _ _ BT BR (req_sym _ _ (Fr q Hq')) Ha1 Ha2) as [Hb1 Hb2].
    split; intros Hz; split; intros y' Hy'.
    - apply Hb1. exact (E1 z Hz y' Hy').
    - apply Hb2. exact (E3 z Hz y' Hy').
    - apply Hb1. exact (E2 z Hz y' Hy').
    - apply Hb2. exact (E4 z Hz y' Hy'). }
  split.
  - intros z Hz. apply limgT_in in Hz. destruct Hz as [(y & Hy & Hz)|(q & Hq' & Hz)];
      [ exact (proj1 (Ty y Hy z) Hz) | exact (proj1 (Tq q Hq' z) Hz) ].
  - intros z Hz. apply limgR_in in Hz. destruct Hz as [(y & Hy & Hz)|(q & Hq' & Hz)];
      [ exact (proj2 (Ty y Hy z) Hz) | exact (proj2 (Tq q Hq' z) Hz) ].
Qed.

(* ---- the derivation's environment moved ---- *)

Lemma LiveG_av : forall E F L LR D (Dd Dg : denv) S BT BR,
  LiveG E F L LR D Dd S -> AvF BT BR L LR S ->
  (forall c, c `in` BT -> Dg c = Dd c) -> (forall r, r `in` BR -> drk Dg r = drk Dd r) ->
  LiveG E F L LR D Dg S.
Proof.
  intros E F L LR D Dd Dg S BT BR H (A1 & A2) Ht Hr.
  refine (LiveG_dd E F L LR D Dd Dg S H _ _ _ _).
  - intros a Ha c Hc. exact (Ht c (proj1 (A1 a Ha) c Hc)).
  - intros a Ha r Hr0. exact (Hr r (proj2 (A1 a Ha) r Hr0)).
  - intros q Hq c Hc. exact (Ht c (proj1 (A2 q Hq) c Hc)).
  - intros q Hq r Hr0. exact (Hr r (proj2 (A2 q Hq) r Hr0)).
Qed.

Lemma QS_env : forall (Dd Dg : denv) Gd L LR D n Sg G BT BR,
  QS Dd Gd L LR D n Sg G -> AvF BT BR L LR Sg ->
  (forall c, c `in` BT -> Dg c = Dd c) -> (forall r, r `in` BR -> drk Dg r = drk Dd r) ->
  (forall a, a `in` ftv_ctx Gd -> Dg a = Dd a) -> (forall r, r `in` frv_ctx Gd -> drk Dg r = drk Dd r) ->
  QS Dg Gd L LR D n Sg G.
Proof.
  intros Dd Dg Gd L LR D n Sg G BT BR (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & HG & HGL & HPS & HC & HN) Hav Ht Hr Hc1 Hc2.
  exact (conj Hd (conj Hrow (conj Hlo (conj Hlro (conj HLE (conj HRE
    (conj (LiveG_av _ _ _ _ _ _ _ _ _ _ HLv Hav Ht Hr)
    (conj HG (conj HGL (conj HPS (conj (CIP_env PQ Dd Dg Sg Gd G HC Hc1 Hc2) HN))))))))))).
Qed.

Lemma SemW_av : forall E F L LR (Dg Dd : denv) Sg n s D' n' S2 BT BR,
  SemW E F L LR Dg Sg n s D' n' S2 -> AvF BT BR (limgT s L LR) (limgR s L LR) S2 ->
  (forall c, c `in` BT -> Dd c = Dg c) -> (forall r, r `in` BR -> drk Dd r = drk Dg r) ->
  SemW E F L LR Dd Sg n s D' n' S2.
Proof.
  intros E F L LR Dg Dd Sg n s D' n' S2 BT BR (Hd & Hw & Hv & HI & F1 & F2 & Ok) Hav Ht Hr.
  exact (conj Hd (conj Hw (conj (LiveG_av _ _ _ _ _ _ _ _ _ _ Hv Hav Ht Hr) (conj HI (conj F1 (conj F2 Ok)))))).
Qed.

(* The step's extension may change at atoms and rows the step does not read. *)
Lemma SemW_agree : forall E F L LR DT Sg n s D' n' S2 S2',
  SemW E F L LR DT Sg n s D' n' S2 ->
  (forall y, y `in` limgT s L LR -> sT S2' y = sT S2 y) ->
  (forall q, q `in` limgR s L LR -> sR S2' q = sR S2 q) ->
  SemW E F L LR DT Sg n s D' n' S2'.
Proof.
  intros E F L LR DT Sg n s D' n' S2 S2' (Hd & Hw & Hv & (Hl & HxS & HqS) & F1 & F2 & Ok) Hat Har.
  assert (Ht : forall x, x `in` L -> forall y, y `in` ftv_typ (sT s x) -> sT S2' y = sT S2 y)
    by (intros x Hx y Hy; apply Hat; apply limgT_in; left; exists x; split; assumption).
  assert (Hr : forall x, x `in` L -> forall y, y `in` frv_typ (sT s x) -> sR S2' y = sR S2 y)
    by (intros x Hx y Hy; apply Har; apply limgR_in; left; exists x; split; assumption).
  assert (Ht' : forall q, q `in` LR -> forall y, y `in` ftv_row (sR s q) -> sT S2' y = sT S2 y)
    by (intros q Hq y Hy; apply Hat; apply limgT_in; right; exists q; split; assumption).
  assert (Hr' : forall q, q `in` LR -> forall y, y `in` frv_row (sR s q) -> sR S2' y = sR S2 y)
    by (intros q Hq y Hy; apply Har; apply limgR_in; right; exists q; split; assumption).
  refine (conj Hd (conj Hw (conj _ (conj _ (conj _ (conj _ Ok)))))).
  - exact (LiveG_agree _ _ _ _ _ _ _ _ Hv Hat Har).
  - refine (conj Hl (conj _ _)).
    + intros x Hx. destruct (HxS x Hx) as (P & A & PS). refine (conj P (conj A _)).
      refine (proj1 (ps_agree S2 S2') _ P _ PS). intros y Hy. symmetry. apply Hat.
      apply limgT_in. left. exists x. split; [ exact Hx | exact Hy ].
    + intros q Hq. destruct (HqS q Hq) as (P & A & PS). refine (conj P (conj A _)).
      refine (proj2 (ps_agree S2 S2') _ P _ PS). intros y Hy. symmetry. apply Hat.
      apply limgT_in. right. exists q. split; [ exact Hq | exact Hy ].
  - intros x Hx. change (teq (sT Sg x) (apT S2' (sT s x))).
    assert (Ef : apT S2' (sT s x) = apT S2 (sT s x))
      by (unfold apT; apply ap_typ_ext; [ exact (Ht x Hx) | exact (Hr x Hx) ]).
    rewrite Ef. exact (F1 x Hx).
  - intros q Hq. change (req (sR Sg q) (apR S2' (sR s q))).
    assert (Ef : apR S2' (sR s q) = apR S2 (sR s q))
      by (unfold apR; apply (proj2 ap_ext_mut); [ exact (Ht' q Hq) | exact (Hr' q Hq) ]).
    rewrite Ef. exact (F2 q Hq).
Qed.

(* A step followed by the identity step is the same step. *)
Lemma SemW_sid_after : forall E F L LR DT Sg n s D1 n1 S1,
  SemW E F L LR DT Sg n s D1 n1 S1 ->
  SemW E F L LR DT Sg n (scomp sid s) D1 n1 S1 /\
  limgT (scomp sid s) L LR [<=] limgT s L LR /\ limgR (scomp sid s) L LR [<=] limgR s L LR.
Proof.
  intros E F L LR DT Sg n s D1 n1 S1 H.
  destruct (limg_scompG s sid L LR) as [A B]. destruct (limgW_sid (limgT s L LR) (limgR s L LR)) as [C D].
  refine (conj _ (conj (fun y Hy => C y (A y Hy)) (fun y Hy => D y (B y Hy)))).
  exact (SemW_comp E F L LR (limgT s L LR) (limgR s L LR) DT Sg n s D1 n1 S1 sid D1 n1 S1 H
           (fun y Hy => Hy) (fun y Hy => Hy)
           (SemW_id E F _ _ DT S1 D1 n1 (SemW_DOk _ _ _ _ _ _ _ _ _ _ _ H) (proj1 (proj2 H))
              (limgT_old n n1 s S1 L LR (SemW_SIg _ _ _ _ _ _ _ _ _ _ _ H))
              (limgR_old n n1 s S1 L LR (SemW_SIg _ _ _ _ _ _ _ _ _ _ _ H))
              (SemW_live _ _ _ _ _ _ _ _ _ _ _ H))).
Qed.

(* ---- the state extended by a scheme ---- *)

Lemma QS_bind_sch : forall Dd Gd L LR D n Sg G x sd sc,
  QS Dd Gd L LR D n Sg G -> SOkP n sc -> ftv_sch sc [<=] L -> frv_sch sc [<=] LR ->
  nv_no_presence_unifier (s_body sc) -> SchIP PQ Dd Sg sd sc ->
  QS Dd ((x ~ sd) ++ Gd) L LR D n Sg ((x ~ sc) ++ G).
Proof.
  intros Dd Gd L LR D n Sg G x sd sc (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & HG & HGL & HPS & HC & HN)
    Hso Hl Hr Hnv Hsch.
  exact (conj Hd (conj Hrow (conj Hlo (conj Hlro (conj HLE (conj HRE (conj HLv
    (conj (GOkP_cons n x sc G Hso HG)
    (conj (GLiveP_cons_sch L LR x sc G Hl Hr HGL)
    (conj (GPsP_cons_sch Sg x sc G (proj1 (nv_ps (sfixU sc Sg)) _ Hnv) HPS)
      (conj (CIP_cons_sch PQ Dd Sg Gd G x sd sc HC Hsch) (GNvP_cons x sc G Hnv HN)))))))))))).
Qed.

(* What the run's generalization of an even type in the fragment is. *)
Lemma gen_ren_scQ : forall D G Ta n, pf Ta -> atT n Ta -> EvT Ta ->
  SOkP n (gen_ren D G Ta) /\ ftv_sch (gen_ren D G Ta) [<=] ftv_typ Ta /\ frv_sch (gen_ren D G Ta) [<=] frv_typ Ta /\
  (forall a, a `in` ftv_sch (gen_ren D G Ta) -> a `in` ftv_ctx G) /\
  (forall a, a `in` frv_sch (gen_ren D G Ta) -> a `in` frv_ctx G).
Proof.
  intros D G Ta n Hp [Ha Hq] HE.
  assert (Hfs : forall a, a `in` ftv_sch (gen_ren D G Ta) -> a `in` ftv_typ Ta /\ a `in` ftv_ctx G).
  { intros a Hin. unfold ftv_sch in Hin. apply AtomSetFacts.diff_iff in Hin. destruct Hin as [Hin Hn].
    destruct (body_ftv D G Ta a Hin) as [Hb|[Hb Hnl]]; [ contradiction | ].
    split; [ exact Hb | ]. destruct (in_dec_set a (ftv_ctx G)) as [H|H]; [ exact H | exfalso; apply Hnl; apply In_la; auto ]. }
  assert (Hfr : forall a, a `in` frv_sch (gen_ren D G Ta) -> a `in` frv_typ Ta /\ a `in` frv_ctx G).
  { intros a Hin. unfold frv_sch in Hin. apply AtomSetFacts.diff_iff in Hin. destruct Hin as [Hin Hn].
    destruct (body_frv D G Ta a Hin) as [Hb|[Hb Hnl]]; [ contradiction | ].
    split; [ exact Hb | ]. destruct (in_dec_set a (frv_ctx G)) as [H|H]; [ exact H | exfalso; apply Hnl; apply In_lr; auto ]. }
  refine (conj (conj (gen_ren_wf D G Ta HE) (conj (pf_gen_ren D G Ta Hp) (conj _ _))) (conj _ (conj _ (conj _ _)))).
  - intros a Hin. exact (Ha a (proj1 (Hfs a Hin))).
  - intros a Hin. exact (Hq a (proj1 (Hfr a Hin))).
  - intros a Hin. exact (proj1 (Hfs a Hin)).
  - intros a Hin. exact (proj1 (Hfr a Hin)).
  - intros a Hin. exact (proj2 (Hfs a Hin)).
  - intros a Hin. exact (proj2 (Hfr a Hin)).
Qed.

(* ---- the derivation's environment of a generalizing [let]'s bound term ---- *)

Definition LVt (Gd : ctx) (Tm T1 : typ) : atoms := AtomSetImpl.diff (ftv_typ T1) (ftv_ctx (pin_ctx Tm Gd)).
Definition LVr (Gd : ctx) (Tm T1 : typ) : atoms := AtomSetImpl.diff (frv_typ T1) (frv_ctx (pin_ctx Tm Gd)).
Definition LEnv (Dd : denv) (Gd : ctx) (Tm T1 : typ) (k : sort_fn) (rk : rkind_fn) : denv :=
  extr (ext Dd (LVt Gd Tm T1) k) (LVr Gd Tm T1) rk.

Lemma LiveG_EvT : forall L LR D Dd S, LiveG evA evA L LR D Dd S -> forall a, a `in` L -> EvT (sT S a).
Proof. intros L LR D Dd S H a Ha. exact (proj1 (proj2 (proj2 H)) a Ha). Qed.

Lemma LiveG_EvR : forall L LR D Dd S, LiveG evA evA L LR D Dd S -> forall q, q `in` LR -> EvR (sR S q).
Proof. intros L LR D Dd S H q Hq. exact (proj2 (proj2 (proj2 H)) q Hq). Qed.

Lemma GLiveP_ctx : forall L LR G, GLiveP L LR G -> ftv_ctx G [<=] L /\ frv_ctx G [<=] LR.
Proof.
  intros L LR G H. induction H as [|[x sc] G (H1 & H2) _ (IH1 & IH2)]; simpl.
  - split; intros y Hy; exfalso; revert Hy; fsetdec.
  - split; intros y Hy; apply AtomSetFacts.union_iff in Hy; destruct Hy as [Hy|Hy];
      [ exact (H1 y Hy) | exact (IH1 y Hy) | exact (H2 y Hy) | exact (IH2 y Hy) ].
Qed.

Lemma apS_sfixS_fixed : forall sc S, (forall q, q `in` s_tq sc -> sT S q = typ_Var q) ->
  (forall r, r `in` s_rq sc -> sR S r = row_Var r) -> apS (sfixS sc S) sc = apS S sc.
Proof.
  intros sc S Ht Hr. unfold apS. cbn [s_tq s_rq s_sk s_rk s_body]. f_equal. unfold apT. apply ap_typ_ext.
  - intros a _. change (sT (sfixS sc S) a = sT S a). destruct (in_dec_set a (s_tq sc)) as [Hq|Hq].
    + rewrite sfixS_tin by exact Hq. symmetry. exact (Ht a Hq).
    + rewrite sfixS_tout by exact Hq. reflexivity.
  - intros r _. change (sR (sfixS sc S) r = sR S r). destruct (in_dec_set r (s_rq sc)) as [Hq|Hq].
    + rewrite sfixS_rin by exact Hq. symmetry. exact (Hr r Hq).
    + rewrite sfixS_rout by exact Hq. reflexivity.
Qed.
