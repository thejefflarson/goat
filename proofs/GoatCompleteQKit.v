(* Completeness of algorithm W, stage 7.9d: the bookkeeping the induction over
   the fragment shares (docs/design/phase7-proof-plan.md).

   The induction's cases (GoatCompleteQCases.v) compose runs the way the core's
   did (GoatCompleteCoreW.v), on [DoneQ] (GoatCompleteDoneQ.v) in place of
   [DoneW].  This file holds what they share.

   - [FrQ] is the facts about a type the run's step carries to the next
     premise: in the fragment, below the supply, every entry present, even,
     and live.  [DoneQ]'s result is [FrQ] of the result type packed with its
     equations, and [FrQ] splits over the arrow that [pack] is.
   - [QS] is the state a premise starts from: the supply, the live sets, the
     sorts, and the context's invariants ([CIP], [GOkP], [GLiveP], [GPsP]).
     [QS_next] is [next_factsP] on it, and [QS_fresh] extends it by a fresh
     atom.
   - [Acc] is the accumulated step of a case, from its own start to the state a
     premise has reached, with the equations held so far and the live sets
     they lie in.  [Acc_step] adds a premise's run or a unifier's step.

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
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- types of the derivation ---- *)

(* A type the derivation names: even and in the fragment. *)
Definition PQ (X : typ) : Prop := EvT X /\ pf X.

(* ---- what a run carries to the next premise ---- *)

Definition FrQ (D' Dd : denv) (S : sub) (n : nat) (V : typ) : Prop :=
  pf V /\ atT n V /\ ps S V /\ EvT V /\ LiveG evA evA (ftv_typ V) (frv_typ V) D' Dd S.

Lemma FrQ_ap : forall L LR DT Sg n s D' n' S2 V,
  SemW evA evA L LR DT Sg n s D' n' S2 -> ftv_typ V [<=] L -> frv_typ V [<=] LR ->
  pf V -> ps Sg V -> EvT V -> FrQ D' DT S2 n' (apT s V).
Proof.
  intros L LR DT Sg n s D' n' S2 V Hs Hl Hr Hp Hps HE.
  destruct (SemG_ap_T Sg S2 s n n' L LR V (SemW_SIg _ _ _ _ _ _ _ _ _ _ _ Hs) Hl Hr Hp Hps
              (SemW_F _ _ _ _ _ _ _ _ _ _ _ Hs)) as (Fp & Fa & Fs).
  exact (conj Fp (conj Fa (conj Fs (conj (EvT_ap s V (SemW_OkS _ _ _ _ _ _ _ _ _ _ _ Hs) HE)
           (SemW_live_ap evA evA L LR DT Sg n s D' n' S2 V Hs Hl Hr))))).
Qed.

Lemma FrQ_unit : forall D' Dd S n, FrQ D' Dd S n typ_Unit.
Proof.
  intros D' Dd S n.
  assert (Hn : forall y, y `in` ftv_typ typ_Unit -> False) by (intros y Hy; simpl in Hy; revert Hy; fsetdec).
  assert (Hr : forall y, y `in` frv_typ typ_Unit -> False) by (intros y Hy; simpl in Hy; revert Hy; fsetdec).
  refine (conj I (conj (conj _ _) (conj I (conj (conj _ _) _)))).
  - intros y Hy. exfalso. exact (Hn y Hy).
  - intros y Hy. exfalso. exact (Hr y Hy).
  - intros y Hy. exfalso. exact (Hn y Hy).
  - intros y Hy. exfalso. exact (Hr y Hy).
  - refine (LiveG_mono _ _ _ _ _ _ _ _ _ _ _ (LiveG_empty evA evA D' Dd S));
      intros y Hy; simpl in Hy; revert Hy; fsetdec.
Qed.

Lemma FrQ_arrow : forall D' Dd S n X Y,
  FrQ D' Dd S n X -> FrQ D' Dd S n Y -> FrQ D' Dd S n (typ_Arrow X Y).
Proof.
  intros D' Dd S n X Y (p1 & (a1 & b1) & s1 & (e1 & f1) & l1) (p2 & (a2 & b2) & s2 & (e2 & f2) & l2).
  refine (conj (conj p1 p2) (conj (conj _ _) (conj (conj s1 s2) (conj (conj _ _) _)))).
  - intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (a1 y Hy) | exact (a2 y Hy) ].
  - intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (b1 y Hy) | exact (b2 y Hy) ].
  - intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (e1 y Hy) | exact (e2 y Hy) ].
  - intros y Hy. simpl in Hy. apply AtomSetFacts.union_iff in Hy. destruct Hy as [Hy|Hy]; [ exact (f1 y Hy) | exact (f2 y Hy) ].
  - exact (LiveG_union _ _ _ _ _ _ _ _ _ l1 l2).
Qed.

Lemma FrQ_arrow_inv : forall D' Dd S n X Y,
  FrQ D' Dd S n (typ_Arrow X Y) -> FrQ D' Dd S n X /\ FrQ D' Dd S n Y.
Proof.
  intros D' Dd S n X Y ((p1 & p2) & (a & b) & (s1 & s2) & (e & f) & l).
  split.
  - refine (conj p1 (conj (conj _ _) (conj s1 (conj (conj _ _) _)))).
    + intros y Hy. apply a. simpl. apply AtomSetFacts.union_iff. left. exact Hy.
    + intros y Hy. apply b. simpl. apply AtomSetFacts.union_iff. left. exact Hy.
    + intros y Hy. apply e. simpl. apply AtomSetFacts.union_iff. left. exact Hy.
    + intros y Hy. apply f. simpl. apply AtomSetFacts.union_iff. left. exact Hy.
    + refine (LiveG_mono _ _ _ _ _ _ _ _ _ _ _ l); intros y Hy; simpl; apply AtomSetFacts.union_iff; left; exact Hy.
  - refine (conj p2 (conj (conj _ _) (conj s2 (conj (conj _ _) _)))).
    + intros y Hy. apply a. simpl. apply AtomSetFacts.union_iff. right. exact Hy.
    + intros y Hy. apply b. simpl. apply AtomSetFacts.union_iff. right. exact Hy.
    + intros y Hy. apply e. simpl. apply AtomSetFacts.union_iff. right. exact Hy.
    + intros y Hy. apply f. simpl. apply AtomSetFacts.union_iff. right. exact Hy.
    + refine (LiveG_mono _ _ _ _ _ _ _ _ _ _ _ l); intros y Hy; simpl; apply AtomSetFacts.union_iff; right; exact Hy.
Qed.

Lemma FrQ_heqs_app : forall D' Dd S n A B,
  FrQ D' Dd S n (heqs_ty A) -> FrQ D' Dd S n (heqs_ty B) -> FrQ D' Dd S n (heqs_ty (A ++ B)).
Proof.
  intros D' Dd S n A B. induction A as [|h A IH]; intros HA HB; [ exact HB | ].
  change (heqs_ty (h :: A)) with (typ_Arrow (typ_Arrow (h_fld h) (h_val h)) (heqs_ty A)) in HA.
  destruct (FrQ_arrow_inv _ _ _ _ _ _ HA) as [H1 H2].
  change (heqs_ty (h :: A ++ B)) with (typ_Arrow (typ_Arrow (h_fld h) (h_val h)) (heqs_ty (A ++ B))).
  exact (FrQ_arrow _ _ _ _ _ _ H1 (IH H2 HB)).
Qed.

Lemma FrQ_pack : forall D' Dd S n T H,
  FrQ D' Dd S n T -> FrQ D' Dd S n (heqs_ty H) -> FrQ D' Dd S n (pack T H).
Proof. intros D' Dd S n T H H1 H2. exact (FrQ_arrow _ _ _ _ _ _ H1 H2). Qed.

Lemma FrQ_pack_inv : forall D' Dd S n T H,
  FrQ D' Dd S n (pack T H) -> FrQ D' Dd S n T /\ FrQ D' Dd S n (heqs_ty H).
Proof. intros D' Dd S n T H H1. exact (FrQ_arrow_inv _ _ _ _ _ _ H1). Qed.

(* ---- the conclusion, with the result type's facts as one ---- *)

Lemma DoneQ_mk : forall L LR D1 G e D n Sg T1 s D' n' S2 T e' H,
  Stable (fun f => infer true f D G e n = Some (s, D', T, n', e', H)) ->
  SemW evA evA L LR D1 Sg n s D' n' S2 -> FrQ D' D1 S2 n' (pack T H) -> HOkC S2 n' H ->
  teq (apT S2 T) T1 -> is_gen_value e' = is_gen_value e -> let_open e' = let_open e ->
  DoneQ L LR D1 G e D n Sg T1.
Proof.
  intros L LR D1 G e D n Sg T1 s D' n' S2 T e' H Hst Hs (p & a & q & v & l) Hok Ht Hg Hl.
  exists s, D', n', S2, T, e', H.
  exact (conj Hst (conj Hs (conj p (conj a (conj q (conj v (conj l (conj Hok (conj Ht (conj Hg Hl)))))))))).
Qed.

Lemma DoneQ_inv : forall L LR D1 G e D n Sg T1,
  DoneQ L LR D1 G e D n Sg T1 ->
  exists s D' n' S2 T e' H,
    Stable (fun f => infer true f D G e n = Some (s, D', T, n', e', H)) /\
    SemW evA evA L LR D1 Sg n s D' n' S2 /\ FrQ D' D1 S2 n' (pack T H) /\ HOkC S2 n' H /\
    teq (apT S2 T) T1 /\ is_gen_value e' = is_gen_value e /\ let_open e' = let_open e.
Proof.
  intros L LR D1 G e D n Sg T1 (s & D' & n' & S2 & T & e' & H & Hst & Hs & p & a & q & v & l & Hok & Ht & Hg & Hl).
  exists s, D', n', S2, T, e', H.
  exact (conj Hst (conj Hs (conj (conj p (conj a (conj q (conj v l)))) (conj Hok (conj Ht (conj Hg Hl)))))).
Qed.

(* ---- the live sets across a step ---- *)

Lemma ftv_apT_limg : forall s L LR T, ftv_typ T [<=] L -> frv_typ T [<=] LR ->
  ftv_typ (apT s T) [<=] limgT s L LR /\ frv_typ (apT s T) [<=] limgR s L LR.
Proof.
  intros s L LR T Hs Hr. split; intros y Hy.
  - apply limgT_in. destruct (ftv_ap_typ _ _ _ _ Hy) as [(b & Hb & Hyb)|(p & Hp & Hyp)].
    + left. exists b. split; [ exact (Hs b Hb) | exact Hyb ].
    + right. exists p. split; [ exact (Hr p Hp) | exact Hyp ].
  - apply limgR_in. destruct (frv_ap_typ _ _ _ _ Hy) as [(b & Hb & Hyb)|(p & Hp & Hyp)].
    + left. exists b. split; [ exact (Hs b Hb) | exact Hyb ].
    + right. exists p. split; [ exact (Hr p Hp) | exact Hyp ].
Qed.

Lemma limgW_chain : forall s1 s2 L LR Lm LRm Ln LRn,
  limgT s1 L LR [<=] Lm -> limgR s1 L LR [<=] LRm ->
  limgT s2 Lm LRm [<=] Ln -> limgR s2 Lm LRm [<=] LRn ->
  limgT (scomp s2 s1) L LR [<=] Ln /\ limgR (scomp s2 s1) L LR [<=] LRn.
Proof.
  intros s1 s2 L LR Lm LRm Ln LRn H1 H2 H3 H4.
  destruct (limg_scompG s1 s2 L LR) as [A B]. split; intros y Hy.
  - apply H3. apply (limgT_mono s2 _ _ _ _ H1 H2). apply A. exact Hy.
  - apply H4. apply (limgR_mono s2 _ _ _ _ H1 H2). apply B. exact Hy.
Qed.

Lemma heqs_app_sub : forall A B,
  ftv_typ (heqs_ty (A ++ B)) [<=] ftv_typ (heqs_ty A) `union` ftv_typ (heqs_ty B) /\
  frv_typ (heqs_ty (A ++ B)) [<=] frv_typ (heqs_ty A) `union` frv_typ (heqs_ty B).
Proof.
  induction A as [|h A IH]; intros B.
  - split; intros y Hy; simpl; fsetdec.
  - destruct (IH B) as [I1 I2].
    change (heqs_ty (h :: A ++ B)) with (typ_Arrow (typ_Arrow (h_fld h) (h_val h)) (heqs_ty (A ++ B))).
    change (heqs_ty (h :: A)) with (typ_Arrow (typ_Arrow (h_fld h) (h_val h)) (heqs_ty A)).
    split; intros y Hy; simpl in Hy |- *; fsetdec.
Qed.

Lemma EqLive_app : forall L LR H1 H2, EqLive L LR H1 -> EqLive L LR H2 -> EqLive L LR (H1 ++ H2).
Proof.
  intros L LR H1 H2 [A B] [C D]. destruct (heqs_app_sub H1 H2) as [E F]. split; intros y Hy.
  - destruct (proj1 (AtomSetFacts.union_iff _ _ _) (E y Hy)) as [H|H]; [ exact (A y H) | exact (C y H) ].
  - destruct (proj1 (AtomSetFacts.union_iff _ _ _) (F y Hy)) as [H|H]; [ exact (B y H) | exact (D y H) ].
Qed.

Lemma EqLive_mono : forall L L' LR LR' H, L [<=] L' -> LR [<=] LR' -> EqLive L LR H -> EqLive L' LR' H.
Proof. intros L L' LR LR' H Hl Hr [A B]. split; intros y Hy; [ apply Hl; apply A | apply Hr; apply B ]; exact Hy. Qed.

Lemma EqLive_ap : forall s L LR H, EqLive L LR H -> EqLive (limgT s L LR) (limgR s L LR) (apH s H).
Proof.
  intros s L LR H [A B]. unfold EqLive. rewrite heqs_apH. exact (ftv_apT_limg s L LR (heqs_ty H) A B).
Qed.

Lemma EqLive_pack : forall s L LR T H,
  EqLive (lnT s L LR (pack T H)) (lnR s L LR (pack T H)) H.
Proof.
  intros s L LR T H. split; intros y Hy.
  - apply (ftv_lnT s L LR (pack T H)). unfold pack. simpl. apply AtomSetFacts.union_iff. right. exact Hy.
  - apply (frv_lnR s L LR (pack T H)). unfold pack. simpl. apply AtomSetFacts.union_iff. right. exact Hy.
Qed.

Lemma EqLive_nil : forall L LR, EqLive L LR nil.
Proof. intros L LR. split; intros y Hy; simpl in Hy; exfalso; revert Hy; fsetdec. Qed.

(* ---- the contexts of the induction bind monotypes ---- *)

Definition GMono (G : ctx) : Prop := Forall (fun b => exists T, snd b = sch_mono T) G.

Lemma GMono_apC : forall s G, GMono G -> GMono (apC s G).
Proof.
  intros s G H. rewrite apC_map. induction H as [|b G (T & HT) _ IH]; simpl; constructor; [ | exact IH ].
  simpl. rewrite HT. exists (apT s T). reflexivity.
Qed.

(* ---- the state a premise starts from ---- *)

Definition QS (Dd : denv) (Gd : ctx) (L LR : atoms) (D : denv) (n : nat) (Sg : sub) (G : ctx) : Prop :=
  DOk D n /\ Drow D /\ LOld n L /\ LOld n LR /\ LEv L /\ LEv LR /\ LiveG evA evA L LR D Dd Sg /\
  GOkP n G /\ GLiveP L LR G /\ GPsP Sg G /\ CIP PQ Dd Sg Gd G /\ GMono G.

Lemma QS_next : forall Dd Gd L LR D n Sg G s D1 n1 S1 U,
  QS Dd Gd L LR D n Sg G -> SemW evA evA L LR Dd Sg n s D1 n1 S1 -> FrQ D1 Dd S1 n1 U ->
  QS Dd Gd (lnT s L LR U) (lnR s L LR U) D1 n1 S1 (apC s G).
Proof.
  intros Dd Gd L LR D n Sg G s D1 n1 S1 U (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & HG & HGL & HPS & HC & HM) Hs
    (Hp & Ha & Hps & Hev & Lv).
  destruct (next_factsP PQ Dd Gd Sg n L LR s D1 n1 S1 U G HLE HRE Hs Hp Ha Hev Lv HG HGL HPS HC)
    as (A & B & C & E & F & G1 & G2 & G3 & G4).
  exact (conj (SemW_DOk _ _ _ _ _ _ _ _ _ _ _ Hs) (conj (proj1 (proj2 Hs))
           (conj A (conj B (conj C (conj E (conj F (conj G1 (conj G2 (conj G3 (conj G4 (GMono_apC s G HM)))))))))))).
Qed.

Lemma GPsP_agree : forall n L LR Sg Sg' G, GOkP n G -> GLiveP L LR G ->
  (forall a, a `in` L -> sT Sg' a = sT Sg a) -> GPsP Sg G -> GPsP Sg' G.
Proof.
  intros n L LR Sg Sg' G HG. induction HG as [|b G Hb _ IH]; intros HGL Hag HPS; [ constructor | ].
  inversion HGL as [|b2 G2 (HL2 & HR2) HL' Eb2]; subst.
  inversion HPS as [|b3 G3 HP3 HPS' Eb3]; subst.
  constructor; [ | exact (IH HL' Hag HPS') ].
  destruct Hb as (Hw & Hp & _ & _). pose proof Hw as (Hq & Hr & _).
  refine (proj1 (ps_agree (sfixU (snd b) Sg) (sfixU (snd b) Sg')) _ Hp _ HP3).
  intros x Hx. destruct (in_dec_set x (s_tq (snd b))) as [Hxq|Hxq].
  - rewrite !sfixU_tin by exact Hxq. reflexivity.
  - rewrite !sfixU_tout by exact Hxq. symmetry. apply Hag. apply HL2.
    unfold ftv_sch. apply AtomSetFacts.diff_iff. split; assumption.
Qed.

Lemma apS_sfixS_agree : forall L LR sc Sg Sg', ftv_sch sc [<=] L -> frv_sch sc [<=] LR ->
  (forall a, a `in` L -> sT Sg' a = sT Sg a) -> (forall q, q `in` LR -> sR Sg' q = sR Sg q) ->
  apS (sfixS sc Sg') sc = apS (sfixS sc Sg) sc.
Proof.
  intros L LR sc Sg Sg' Hl Hr Hag Hagr. unfold apS. f_equal. unfold apT. apply ap_typ_ext.
  - intros a Ha. change (sT (sfixS sc Sg') a = sT (sfixS sc Sg) a).
    destruct (in_dec_set a (s_tq sc)) as [Hq|Hq].
    + rewrite !sfixS_tin by exact Hq. reflexivity.
    + rewrite !sfixS_tout by exact Hq. apply Hag. apply Hl.
      unfold ftv_sch. apply AtomSetFacts.diff_iff. split; assumption.
  - intros r Hr'. change (sR (sfixS sc Sg') r = sR (sfixS sc Sg) r).
    destruct (in_dec_set r (s_rq sc)) as [Hq|Hq].
    + rewrite !sfixS_rin by exact Hq. reflexivity.
    + rewrite !sfixS_rout by exact Hq. apply Hagr. apply Hr.
      unfold frv_sch. apply AtomSetFacts.diff_iff. split; assumption.
Qed.

Lemma CIP_agree : forall Pt D1 Sg Sg' G1 G L LR, CIP Pt D1 Sg G1 G -> GLiveP L LR G ->
  (forall a, a `in` L -> sT Sg' a = sT Sg a) -> (forall q, q `in` LR -> sR Sg' q = sR Sg q) ->
  CIP Pt D1 Sg' G1 G.
Proof.
  intros Pt D1 Sg Sg' G1 G L LR H. induction H as [|[x s1] [y sc] G1 G [Hk Hrel] _ IH]; intros HGL Hag Hagr.
  - constructor.
  - inversion HGL as [|b2 G2 (HL2 & HR2) HL' Eb2]; subst. simpl in *. subst y.
    constructor; [ | exact (IH HL' Hag Hagr) ].
    simpl. split; [ reflexivity | ]. destruct Hrel as [(T1 & T & E1 & E2 & Ht)|Hs].
    + left. exists T1, T. split; [ exact E1 | split; [ exact E2 | ] ].
      subst sc. cbn [ftv_sch frv_sch] in HL2, HR2.
      assert (Ea : apT Sg' T = apT Sg T).
      { unfold apT. apply ap_typ_ext.
        - intros a Ha. apply Hag. apply HL2. apply (proj2 (ftv_sch_mono T a)). exact Ha.
        - intros r Hr. apply Hagr. apply HR2. apply (proj2 (frv_sch_mono T r)). exact Hr. }
      rewrite Ea. exact Ht.
    + right. unfold SchIP in *. rewrite (apS_sfixS_agree L LR sc Sg Sg' HL2 HR2 Hag Hagr). exact Hs.
Qed.

Lemma QS_fresh : forall Dd Gd L LR D D' n Sg G k U,
  QS Dd Gd L LR D n Sg G -> DOk D' (S n) -> Drow D' -> D' (ea n) = k ->
  (forall a, a `in` L -> D' a = D a) -> (forall q, drk D' q = drk D q) ->
  sat Dd k U -> PQ U -> (NQ k -> forall R, U <> typ_Record R) ->
  QS Dd Gd (L `union` {{ ea n }}) LR D' (S n) (supd Sg (ea n) U) G.
Proof.
  intros Dd Gd L LR D D' n Sg G k U (Hd & Hrow & Hlo & Hlro & HLE & HRE & HLv & HG & HGL & HPS & HC & HM)
    Hd' Hrow' Hk Hag Hdr Hsat HPQ HNQ.
  assert (Hne : forall a, a `in` L -> a <> ea n) by (intros a Ha E0; exact (Hlo a Ha n (le_n n) E0)).
  assert (Ag : forall a, a `in` L -> sT (supd Sg (ea n) U) a = sT Sg a)
    by (intros a Ha; exact (supd_other Sg (ea n) U a (Hne a Ha))).
  assert (AgR : forall q, q `in` LR -> sR (supd Sg (ea n) U) q = sR Sg q) by (intros q Hq; reflexivity).
  refine (conj Hd' (conj Hrow' (conj (LOld_fresh n L Hlo) (conj (LOld_mono n (S n) LR (Nat.le_succ_diag_r n) Hlro)
    (conj (LEv_fresh n L HLE) (conj HRE (conj _ (conj (GOkP_mono n (S n) G (Nat.le_succ_diag_r n) HG)
    (conj (GLiveP_mono L (L `union` {{ ea n }}) LR LR G
             (fun y Hy => proj2 (AtomSetFacts.union_iff _ _ _) (or_introl Hy)) (fun y Hy => Hy) HGL)
    (conj (GPsP_agree n L LR Sg _ G HG HGL Ag HPS) (conj (CIP_agree PQ Dd Sg _ Gd G L LR HC HGL Ag AgR) HM))))))))))).
  exact (LiveG_fresh evA evA L LR D D' Dd Sg n k U Hlo HLv Hsat (fun b Hb => proj1 (proj1 HPQ) b Hb)
           (fun q Hq => proj2 (proj1 HPQ) q Hq) HNQ Hk Hag Hdr).
Qed.

(* ---- a case's accumulated step ---- *)

Definition Acc (Dd : denv) (L0 LR0 : atoms) (Sg0 : sub) (n0 : nat) (sa : sub) (D : denv) (n : nat) (S : sub)
  (H : list heq) (Lc LRc : atoms) : Prop :=
  SemW evA evA L0 LR0 Dd Sg0 n0 sa D n S /\ limgT sa L0 LR0 [<=] Lc /\ limgR sa L0 LR0 [<=] LRc /\
  HOkC S n H /\ EqLive Lc LRc H /\ FrQ D Dd S n (heqs_ty H).

Lemma limgW_sid : forall L LR, limgT sid L LR [<=] L /\ limgR sid L LR [<=] LR.
Proof.
  intros L LR. split; intros y Hy.
  - apply limgT_in in Hy. destruct Hy as [(x & Hx & Hy)|(q & Hq & Hy)].
    + cbn [sT sid idt] in Hy. simpl in Hy. apply AtomSetFacts.singleton_iff in Hy. subst y. exact Hx.
    + cbn [sR sid idr] in Hy. simpl in Hy. exfalso. revert Hy. fsetdec.
  - apply limgR_in in Hy. destruct Hy as [(x & Hx & Hy)|(q & Hq & Hy)].
    + cbn [sT sid idt] in Hy. simpl in Hy. exfalso. revert Hy. fsetdec.
    + cbn [sR sid idr] in Hy. simpl in Hy. apply AtomSetFacts.singleton_iff in Hy. subst y. exact Hq.
Qed.

Lemma Acc_init : forall Dd Gd L LR D n Sg G, QS Dd Gd L LR D n Sg G -> Acc Dd L LR Sg n sid D n Sg nil L LR.
Proof.
  intros Dd Gd L LR D n Sg G (Hd & Hrow & Hlo & Hlro & _ & _ & HLv & _).
  destruct (limgW_sid L LR) as [A B].
  exact (conj (SemW_id evA evA L LR Dd Sg D n Hd Hrow Hlo Hlro HLv) (conj A (conj B
           (conj (Forall_nil _) (conj (EqLive_nil L LR) (FrQ_unit D Dd Sg n)))))).
Qed.

Lemma Acc_step : forall Dd L0 LR0 Sg0 n0 sa D n S H Lc LRc s D' n' S2 U H',
  Acc Dd L0 LR0 Sg0 n0 sa D n S H Lc LRc -> SemW evA evA Lc LRc Dd S n s D' n' S2 ->
  HOkC S2 n' H' -> FrQ D' Dd S2 n' (heqs_ty H') ->
  ftv_typ (heqs_ty H') [<=] lnT s Lc LRc U -> frv_typ (heqs_ty H') [<=] lnR s Lc LRc U ->
  Acc Dd L0 LR0 Sg0 n0 (scomp s sa) D' n' S2 (apH s H ++ H') (lnT s Lc LRc U) (lnR s Lc LRc U).
Proof.
  intros Dd L0 LR0 Sg0 n0 sa D n S H Lc LRc s D' n' S2 U H' (Hsem & HT & HR & Hok & Hel & Hfr) Hs Hok' Hfr' Hs1 Hs2.
  destruct (seq_Q L0 LR0 Lc LRc Dd Sg0 n0 sa D n S s D' n' S2 H H' Hsem HT HR Hs Hok Hel Hok') as (Hc & Hok2).
  destruct (limgW_chain sa s L0 LR0 Lc LRc _ _ HT HR (limgT_lnT s Lc LRc U) (limgR_lnR s Lc LRc U)) as [C1 C2].
  refine (conj Hc (conj C1 (conj C2 (conj Hok2 (conj _ _))))).
  - apply EqLive_app.
    + exact (EqLive_mono _ _ _ _ _ (limgT_lnT s Lc LRc U) (limgR_lnR s Lc LRc U) (EqLive_ap s Lc LRc H Hel)).
    + exact (conj Hs1 Hs2).
  - apply FrQ_heqs_app; [ | exact Hfr' ].
    rewrite heqs_apH. destruct Hfr as (p & a & q & v & l). destruct Hel as [E1 E2].
    exact (FrQ_ap Lc LRc Dd S n s D' n' S2 (heqs_ty H) Hs E1 E2 p q v).
Qed.

(* The unifier on two types of the fragment over live atoms: its step is a [SemW]. *)
Lemma unify_stepQ : forall DT D Sg L LR T1 T2 n,
  DOk D n -> Drow D -> LOld n L -> LOld n LR -> LEv L -> LEv LR -> LiveG evA evA L LR D DT Sg ->
  pf T1 -> pf T2 -> ftv_typ T1 [<=] L -> frv_typ T1 [<=] LR -> ftv_typ T2 [<=] L -> frv_typ T2 [<=] LR ->
  ps Sg T1 -> ps Sg T2 -> teq (apT Sg T1) (apT Sg T2) ->
  exists s D' n' S3,
    Stable (fun f => unify_coD f D T1 T2 n = Some (s, D', nil, n')) /\
    SemW evA evA L LR DT Sg n s D' n' S3.
Proof.
  intros DT D Sg L LR T1 T2 n Hd Hrow Ho Hro HLE HRE HL P1 P2 S1 Q1 S2 Q2 PS1 PS2 Heq.
  destruct (unify_stepG evA evA DT D Sg L LR T1 T2 n Hd Hrow Ho Hro HLE HRE HL P1 P2 S1 Q1 S2 Q2 PS1 PS2 Heq)
    as (s & D' & n' & S3 & St & Sem & _).
  exists s, D', n', S3. exact (conj St (SemW_of_G _ _ _ _ _ _ _ _ _ _ _ Sem)).
Qed.
