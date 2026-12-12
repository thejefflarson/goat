(* Completeness of algorithm W, stage 7.8cx: FieldClass's step condition [FcStep]
   (docs/design/phase7-proof-plan.md, 7.8cw).

   A call whose inputs have FieldClass at a class map [C] answers with a step [s] and an
   environment [D'] after which some class map [C'] fits the images: an old presence atom
   that [s] renames to [b] has its class's image equal to [C' b] at [D'], and the image of
   every other old atom has FieldClass at [C'] ([FcStepW]).  [FcT_ap] carries FieldClass of
   any frame type through such a step, [FcStepW_comp] composes two steps, and
   [FcStepW_join] is the presence call followed by the field call, whose composite keeps
   FieldClass although the presence call alone does not ([fc_join] picks the class the
   field call takes at the joined atom).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatRowNf.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteArrowE.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteFsE.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Goat.GoatLoopsSim.
Require Import Goat.GoatLoopsSimSub.
Require Import Goat.GoatLoopsPkg.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompleteArm2E.
Require Import Stdlib.micromega.Lia.

(* [C'] fits the images under [s] at [D'] of the atoms [Ot] and [Or] admit. *)
Definition FcStepO (Ot Or PA : atom -> Prop) (C : atom -> typ) (s : sub) (D' : denv) (C' : atom -> typ) : Prop :=
  (forall a b, Ot a -> PA a -> sT s a = typ_Var b -> teqD D' (apT s (C a)) (C' b)) /\
  (forall q, Or q -> FcR D' C' (sR s q)) /\
  (forall x, Ot x -> ~ PA x -> FcT D' C' (sT s x)).

Definition FcStepW (PA : atom -> Prop) (n : nat) (C : atom -> typ) (s : sub) (D' : denv) (C' : atom -> typ) : Prop :=
  FcStepO (old n) (old n) PA C s D' C'.

Definition FcStep (PA : atom -> Prop) (n : nat) (C : atom -> typ) (s : sub) (D' : denv) : Prop :=
  exists C', FcStepW PA n C s D' C'.

Definition atOT (Ot Or : atom -> Prop) (T : typ) : Prop :=
  (forall x, x `in` ftv_typ T -> Ot x) /\ (forall q, q `in` frv_typ T -> Or q).

Definition atOR (Ot Or : atom -> Prop) (R : row) : Prop :=
  (forall x, x `in` ftv_row R -> Ot x) /\ (forall q, q `in` frv_row R -> Or q).

Lemma apT_var_inv : forall s T b, apT s T = typ_Var b -> exists a, T = typ_Var a /\ sT s a = typ_Var b.
Proof.
  intros s T b H. destruct T; try discriminate H. exists a. exact (conj eq_refl H).
Qed.

Lemma FcT_apO : forall (D D' : denv) C C' s Ot Or PA, rkres D D' (sR s) -> FcStepO Ot Or PA C s D' C' ->
  (forall T, Pos PA T -> atOT Ot Or T -> FcT D C T -> FcT D' C' (apT s T)) /\
  (forall R, PosR PA R -> atOR Ot Or R -> FcR D C R -> FcR D' C' (apR s R)).
Proof.
  intros D D' C C' s Ot Or PA Hk (Hi & Hq & Hx).
  assert (AtA : forall A B, ftv_typ A [<=] ftv_typ B -> frv_typ A [<=] frv_typ B -> atOT Ot Or B -> atOT Ot Or A).
  { intros A B Hf Hr [A1 A2]. split; intros z Hz; [ apply A1; apply Hf | apply A2; apply Hr ]; exact Hz. }
  assert (AtR : forall A B, ftv_row A [<=] ftv_row B -> frv_row A [<=] frv_row B -> atOR Ot Or B -> atOR Ot Or A).
  { intros A B Hf Hr [A1 A2]. split; intros z Hz; [ apply A1; apply Hf | apply A2; apply Hr ]; exact Hz. }
  assert (AtTR : forall A B, ftv_typ A [<=] ftv_row B -> frv_typ A [<=] frv_row B -> atOR Ot Or B -> atOT Ot Or A).
  { intros A B Hf Hr [A1 A2]. split; intros z Hz; [ apply A1; apply Hf | apply A2; apply Hr ]; exact Hz. }
  unfold Pos, PosR. apply typ_row_mutind; cbn [tok rok FcT FcR]; try (intros; exact I).
  - intros A IHA B IHB [OA OB] Ha [FA FB].
    change (FcT D' C' (apT s A) /\ FcT D' C' (apT s B)).
    split; [ apply IHA | apply IHB ]; try assumption; (eapply AtA; [ | | exact Ha ]); cbn [ftv_typ frv_typ];
      clear; fsetdec.
  - intros R IH O' Ha F. exact (IH O' Ha F).
  - intros x O' Ha _. apply Hx; [ apply (proj1 Ha); cbn [ftv_typ]; clear; fsetdec | exact O' ].
  - intros w A IH O' Ha F. change (FcT D' C' (apT s A)). apply IH; [ exact O' | | exact F ].
    eapply AtA; [ | | exact Ha ]; cbn [ftv_typ frv_typ]; clear; fsetdec.
  - intros q _ Ha _. apply Hq. apply (proj2 Ha). cbn [frv_row]. clear; fsetdec.
  - intros l T IHT R IHR [OT OR] Ha [FT FR]. rewrite apR_Ext. cbn [FcR].
    split; [ apply IHT | apply IHR ]; try assumption;
      [ eapply AtTR; [ | | exact Ha ] | eapply AtR; [ | | exact Ha ] ]; cbn [ftv_row frv_row]; clear; fsetdec.
  - intros l P _ T IHT R IHR (OP & OT & OR) Ha (FP & FT & FR). rewrite apR_Maybe. cbn [FcR].
    refine (conj _ (conj (IHT OT _ FT) (IHR OR _ FR)));
      [ | eapply AtTR; [ | | exact Ha ] | eapply AtR; [ | | exact Ha ] ]; cbn [ftv_row frv_row]; try (clear; fsetdec).
    intros b Eb. destruct (apT_var_inv s P b Eb) as (a & -> & Ea).
    assert (Oa : Ot a) by (apply (proj1 Ha); cbn [ftv_row ftv_typ]; clear; fsetdec).
    eapply teqD_trans; [ apply (teqD_ap D D' (sT s) (sR s) _ _ Hk (FP a eq_refl)) | exact (Hi a b Oa OP Ea) ].
Qed.

Lemma FcT_ap : forall (D D' : denv) C C' s PA n, rkres D D' (sR s) -> FcStepW PA n C s D' C' ->
  (forall T, Pos PA T -> atT n T -> FcT D C T -> FcT D' C' (apT s T)) /\
  (forall R, PosR PA R -> atR n R -> FcR D C R -> FcR D' C' (apR s R)).
Proof.
  intros D D' C C' s PA n Hk W. destruct (FcT_apO D D' C C' s (old n) (old n) PA Hk W) as [HT HR].
  split; [ intros T P A F; exact (HT T P A F) | intros R P A F; exact (HR R P A F) ].
Qed.

Lemma FcStepW_id : forall PA n C (D : denv), FcStepW PA n C sid D C.
Proof.
  intros PA n C D. refine (conj _ (conj (fun _ _ => I) (fun _ _ _ => I))).
  intros a b _ _ Ea. change (typ_Var a = typ_Var b) in Ea. injection Ea as <-. rewrite apT_id. apply teqD_refl.
Qed.

Lemma FcStepW_comp : forall PA PA1 n n1 C C1 C2 s1 s2 (D1 D2 : denv),
  (forall a, old n a -> PA a -> presok PA1 (sT s1 a) /\ atT n1 (sT s1 a)) ->
  (forall x, old n x -> ~ PA x -> Pos PA1 (sT s1 x) /\ atT n1 (sT s1 x)) ->
  (forall q, old n q -> PosR PA1 (sR s1 q) /\ atR n1 (sR s1 q)) ->
  rkres D1 D2 (sR s2) ->
  FcStepW PA n C s1 D1 C1 -> FcStepW PA1 n1 C1 s2 D2 C2 -> FcStepW PA n C (scomp s2 s1) D2 C2.
Proof.
  intros PA PA1 n n1 C C1 C2 s1 s2 D1 D2 Hp Hx Hq Hk W1 W2.
  pose proof (FcT_ap D1 D2 C1 C2 s2 PA1 n1 Hk W2) as [AT AR].
  destruct W1 as (I1 & Q1 & X1). destruct W2 as (I2 & _ & _).
  refine (conj _ (conj _ _)).
  - intros a b Oa Pa Eb. change (apT s2 (sT s1 a) = typ_Var b) in Eb.
    destruct (apT_var_inv s2 _ b Eb) as (a1 & E1 & E2).
    destruct (Hp a Oa Pa) as [Pk At]. rewrite E1 in Pk, At. cbn [presok] in Pk.
    assert (O1 : old n1 a1) by (apply (proj1 At); cbn [ftv_typ]; clear; fsetdec).
    rewrite <- apT_comp. eapply teqD_trans; [ | exact (I2 a1 b O1 Pk E2) ].
    exact (teqD_ap D1 D2 (sT s2) (sR s2) _ _ Hk (I1 a a1 Oa Pa E1)).
  - intros q Oq. change (FcR D2 C2 (apR s2 (sR s1 q))). destruct (Hq q Oq) as [Pq Aq].
    exact (AR _ Pq Aq (Q1 q Oq)).
  - intros x Ox Px. change (FcT D2 C2 (apT s2 (sT s1 x))). destruct (Hx x Ox Px) as [Pq Aq].
    exact (AT _ Pq Aq (X1 x Ox Px)).
Qed.

(* FieldClass reads its environment only through [teqD], which a larger environment keeps. *)
Lemma FcT_mono : forall (D D' : denv) C, rkres D D' idr ->
  (forall T, FcT D C T -> FcT D' C T) /\ (forall R, FcR D C R -> FcR D' C R).
Proof.
  intros D D' C Hk.
  assert (M : forall X Y, teqD D X Y -> teqD D' X Y).
  { intros X Y H. pose proof (teqD_ap D D' idt idr X Y Hk H) as H'.
    change (teqD D' (apT sid X) (apT sid Y)) in H'. rewrite !apT_id in H'. exact H'. }
  apply typ_row_mutind; cbn [FcT FcR]; try (intros; exact I).
  - intros A IHA B IHB [FA FB]. exact (conj (IHA FA) (IHB FB)).
  - intros R IH F. exact (IH F).
  - intros w A IH F. exact (IH F).
  - intros l T IHT R IHR [FT FR]. exact (conj (IHT FT) (IHR FR)).
  - intros l P _ T IHT R IHR (FP & FT & FR). refine (conj _ (conj (IHT FT) (IHR FR))).
    intros a Ea. exact (M _ _ (FP a Ea)).
Qed.

Lemma is_abs_ren : forall s P, (forall y, exists y', sT s y = typ_Var y') -> is_abs (apT s P) = is_abs P.
Proof.
  intros s P Hy. destruct P; try reflexivity. destruct (Hy a) as (y' & Ey). change (is_abs (sT s a) = false).
  rewrite Ey. reflexivity.
Qed.

Lemma rlacksD_ren : forall (D : denv) s l, (forall y, exists y', sT s y = typ_Var y') -> (forall r, sR s r = row_Var r) ->
  forall R, rlacksD D l (apR s R) = rlacksD D l R.
Proof.
  intros D s l Hy Hr R. induction R as [ | q | l' T R IH | l' P T R IH ].
  - reflexivity.
  - change (rlacksD D l (sR s q) = rlacksD D l (row_Var q)). rewrite Hr. reflexivity.
  - rewrite apR_Ext. cbn [rlacksD]. rewrite IH. reflexivity.
  - rewrite apR_Maybe. cbn [rlacksD]. rewrite IH, (is_abs_ren s P Hy). reflexivity.
Qed.

(* A step that renames type atoms to type atoms and leaves row atoms alone commutes with the
   normal form: it keeps every presence's absence and every row's lacks. *)
Lemma nf_ren : forall (D : denv) s, (forall y, exists y', sT s y = typ_Var y') -> (forall r, sR s r = row_Var r) ->
  (forall T, nfT D (apT s T) = apT s (nfT D T)) /\ (forall R, nfR D (apR s R) = apR s (nfR D R)).
Proof.
  intros D s Hy Hr.
  apply typ_row_mutind; try (intros; reflexivity).
  - intros A IHA B IHB. change (typ_Arrow (nfT D (apT s A)) (nfT D (apT s B)) = typ_Arrow (apT s (nfT D A)) (apT s (nfT D B))).
    rewrite IHA, IHB. reflexivity.
  - intros R IH. change (typ_Record (nfR D (apR s R)) = typ_Record (apR s (nfR D R))). rewrite IH. reflexivity.
  - intros x. destruct (Hy x) as (y' & Ey). change (nfT D (sT s x) = sT s x). rewrite Ey. reflexivity.
  - intros w A IH. change (typ_Grp w (nfT D (apT s A)) = typ_Grp w (apT s (nfT D A))). rewrite IH. reflexivity.
  - intros q. change (nfR D (sR s q) = sR s q). rewrite Hr. reflexivity.
  - intros l T IHT R IHR. rewrite apR_Ext. cbn [nfR]. rewrite IHT, IHR, apR_Ext. reflexivity.
  - intros l P IHP T IHT R IHR. rewrite apR_Maybe. cbn [nfR]. rewrite IHR, (is_abs_ren s P Hy), (rlacksD_ren D s l Hy Hr).
    destruct (is_abs P && rlacksD D l (nfR D R)); [ reflexivity | ]. rewrite apR_Maybe, IHP, IHT. reflexivity.
Qed.

Lemma nf_teqD_self : forall (D : denv) T, teqD D (nfT D T) T.
Proof.
  intros D T. pose proof (proj1 (nf_ap_teqD D D sid (rkres_id D)) T) as H. rewrite !apT_id in H. exact H.
Qed.

Lemma FcT_nf : forall (D : denv) C,
  (forall T, FcT D C T -> FcT D C (nfT D T)) /\ (forall R, FcR D C R -> FcR D C (nfR D R)).
Proof.
  intros D C. apply typ_row_mutind; cbn [FcT FcR nfT nfR]; try (intros; exact I).
  - intros A IHA B IHB [FA FB]. exact (conj (IHA FA) (IHB FB)).
  - intros R IH F. exact (IH F).
  - intros w A IH F. exact (IH F).
  - intros l T IHT R IHR [FT FR]. exact (conj (IHT FT) (IHR FR)).
  - intros l P _ T IHT R IHR (FP & FT & FR). cbv zeta.
    destruct (is_abs P && rlacksD D l (nfR D R)); [ exact (IHR FR) | ].
    cbn [FcR]. refine (conj _ (conj (IHT FT) (IHR FR))).
    intros a Ea. destruct P; try discriminate Ea. cbn [nfT] in Ea. injection Ea as ->.
    exact (teqD_trans _ _ _ _ (nf_teqD_self D T) (FP a eq_refl)).
Qed.

(* The presence call [sp] joins [p] and [q] into [z] and fixes every other atom. *)
Definition JoinAt (sp : sub) (p q z : atom) : Prop :=
  (z = p \/ z = q) /\ sT sp p = typ_Var z /\ sT sp q = typ_Var z /\
  (forall y, y <> p -> y <> q -> sT sp y = typ_Var y) /\ (forall r, sR sp r = row_Var r).

Lemma JoinAt_ren : forall sp p q z, JoinAt sp p q z -> forall y, exists y', sT sp y = typ_Var y'.
Proof.
  intros sp p q z (_ & Ep & Eq & Ey & _) y.
  destruct (Atom.eq_dec y p) as [->|Hp]; [ exists z; exact Ep | ].
  destruct (Atom.eq_dec y q) as [->|Hq]; [ exists z; exact Eq | ]. exists y. exact (Ey y Hp Hq).
Qed.

Definition joinC (sp : sub) (C : atom -> typ) (z : atom) (K : typ) : atom -> typ :=
  fun y => if Atom.eq_dec y z then K else apT sp (C y).

(* One field after the presence call, when the joined atom's class fits every live presence
   of [p] or [q] in the field. *)
Lemma fc_join_side : forall (Dz : denv) C PA sp p q z K T, JoinAt sp p q z -> PA p -> PA q ->
  (forall a, (a = p \/ a = q) -> a `in` ftv_typ (nfT Dz T) -> teqD Dz (apT sp (C a)) K) ->
  Pos PA T -> FcT Dz C T -> FcT Dz (joinC sp C z K) (nfT Dz (apT sp T)).
Proof.
  intros Dz C PA sp p q z K T J Pp Pq HK OT FT.
  pose proof J as (Hz & Ep & Eq & Ey & Er).
  rewrite (proj1 (nf_ren Dz sp (JoinAt_ren sp p q z J) Er)).
  assert (Rk : rkres Dz Dz (sR sp)) by (intros r; rewrite Er; exact (rkres_id Dz r)).
  set (Ot := fun a => a `in` ftv_typ (nfT Dz T)). set (Or := fun _ : atom => True).
  assert (W : FcStepO Ot Or PA C sp Dz (joinC sp C z K)).
  { refine (conj _ (conj _ _)).
    - intros a b Oa Pa Eb. unfold joinC.
      destruct (Atom.eq_dec a p) as [->|Hp]; [ | destruct (Atom.eq_dec a q) as [->|Hq] ].
      + rewrite Ep in Eb. injection Eb as <-. destruct (Atom.eq_dec z z) as [_|C0]; [ | contradiction ].
        exact (HK p (or_introl eq_refl) Oa).
      + rewrite Eq in Eb. injection Eb as <-. destruct (Atom.eq_dec z z) as [_|C0]; [ | contradiction ].
        exact (HK q (or_intror eq_refl) Oa).
      + rewrite (Ey a Hp Hq) in Eb. injection Eb as <-.
        destruct (Atom.eq_dec a z) as [->|_]; [ destruct Hz; contradiction | apply teqD_refl ].
    - intros r _. rewrite Er. exact I.
    - intros x _ _. destruct (JoinAt_ren sp p q z J x) as (y' & E'). rewrite E'. exact I. }
  apply (proj1 (FcT_apO Dz Dz C _ sp Ot Or PA Rk W)).
  - exact (Pos_nfT PA Dz T OT).
  - split; [ intros x Hx; exact Hx | intros; exact I ].
  - exact (proj1 (FcT_nf Dz C) T FT).
Qed.

(* Both fields after the presence call (7.8co): at most one of [p], [q] is live in the other's
   field, since a live entry sits strictly inside a field of its own class, and the joined
   atom takes that one's class. *)
Lemma fc_join : forall (Dz : denv) C Sg PA sp p q z T T', JoinAt sp p q z -> PA p -> PA q ->
  pf T -> psA Sg T -> ldT Dz Sg T -> Pos PA T -> FcT Dz C T -> teqD Dz T (C p) ->
  pf T' -> psA Sg T' -> ldT Dz Sg T' -> Pos PA T' -> FcT Dz C T' -> teqD Dz T' (C q) ->
  exists K, (K = apT sp (C p) \/ K = apT sp (C q)) /\
    FcT Dz (joinC sp C z K) (nfT Dz (apT sp T)) /\ FcT Dz (joinC sp C z K) (nfT Dz (apT sp T')).
Proof.
  intros Dz C Sg PA sp p q z T T' J Pp Pq HT ST LT OT FT CT HT' ST' LT' OT' FT' CT'.
  pose proof (fc_out Dz Dz C Sg PA p T Pp CT HT ST LT OT FT) as Np.
  pose proof (fc_out Dz Dz C Sg PA q T' Pq CT' HT' ST' LT' OT' FT') as Nq.
  destruct (AtomSetImpl.mem q (ftv_typ (nfT Dz T))) eqn:Mq.
  - apply AtomSetImpl.mem_2 in Mq.
    assert (Np' : p `notin` ftv_typ (nfT Dz T')).
    { intros Hi.
      destruct (proj1 (fc_live Dz Dz C Sg PA q Pq) T HT ST LT OT FT Mq) as (X & HX & Lx).
      destruct (proj1 (fc_live Dz Dz C Sg PA p Pp) T' HT' ST' LT' OT' FT' Hi) as (Y & HY & Ly).
      pose proof (teqD_tsz _ _ _ HX). pose proof (teqD_tsz _ _ _ HY).
      pose proof (teqD_tsz _ _ _ CT). pose proof (teqD_tsz _ _ _ CT'). lia. }
    exists (apT sp (C q)). refine (conj (or_intror eq_refl) (conj _ _));
      apply (fc_join_side Dz C PA sp p q z _ _ J Pp Pq); try assumption;
      intros a [ -> | -> ] Ha; solve [ exfalso; auto | apply teqD_refl ].
  - assert (Nq' : q `notin` ftv_typ (nfT Dz T)).
    { intros Hi. apply AtomSetImpl.mem_1 in Hi. rewrite Hi in Mq. discriminate Mq. }
    exists (apT sp (C p)). refine (conj (or_introl eq_refl) (conj _ _));
      apply (fc_join_side Dz C PA sp p q z _ _ J Pp Pq); try assumption;
      intros a [ -> | -> ] Ha; solve [ exfalso; auto | apply teqD_refl ].
Qed.

(* The field call makes the two fields equal, so their classes meet. *)
Lemma fc_join_meet : forall (Dz D2 : denv) C sp s2 p q z T T', JoinAt sp p q z -> rkres Dz D2 (sR s2) ->
  teqD Dz T (C p) -> teqD Dz T' (C q) ->
  teqD D2 (apT s2 (nfT Dz (apT sp T))) (apT s2 (nfT Dz (apT sp T'))) ->
  teqD D2 (apT s2 (apT sp (C p))) (apT s2 (apT sp (C q))).
Proof.
  intros Dz D2 C sp s2 p q z T T' (_ & _ & _ & _ & Er) Rk CT CT' Hf.
  assert (Rp : rkres Dz Dz (sR sp)) by (intros r; rewrite Er; exact (rkres_id Dz r)).
  assert (L : forall X Y, teqD Dz X Y -> teqD D2 (apT s2 X) (apT s2 Y))
    by (intros X Y H; exact (teqD_ap Dz D2 (sT s2) (sR s2) X Y Rk H)).
  assert (Lp : forall X Y, teqD Dz X Y -> teqD Dz (apT sp X) (apT sp Y))
    by (intros X Y H; exact (teqD_ap Dz Dz (sT sp) (sR sp) X Y Rp H)).
  eapply teqD_trans; [ apply L, Lp, teqD_sym, CT | ].
  eapply teqD_trans; [ apply L, teqD_sym, nf_teqD_self | ].
  eapply teqD_trans; [ exact Hf | ].
  eapply teqD_trans; [ apply L, nf_teqD_self | ].
  apply L, Lp, CT'.
Qed.

(* The presence call and then the field call, as one step: FieldClass holds after it at the
   field call's class map. *)
Lemma FcStepW_join : forall PA PA1 n C K C2 sp s2 (D2 : denv) p q z,
  JoinAt sp p q z -> PA p -> PA q -> old n p -> old n q ->
  (forall a, PA a -> presok PA1 (sT sp a)) -> (forall x, ~ PA x -> Pos PA1 (sT sp x)) ->
  (K = apT sp (C p) \/ K = apT sp (C q)) ->
  teqD D2 (apT s2 (apT sp (C p))) (apT s2 (apT sp (C q))) ->
  FcStepW PA1 n (joinC sp C z K) s2 D2 C2 -> FcStepW PA n C (scomp s2 sp) D2 C2.
Proof.
  intros PA PA1 n C K C2 sp s2 D2 p q z J Pp Pq Op Oq Hpa Hx HK Hm (I2 & Q2 & X2).
  pose proof J as (Hz & Ep & Eq & Ey & Er).
  assert (Oz : old n z) by (destruct Hz as [->| ->]; assumption).
  assert (Pz : PA1 z) by (pose proof (Hpa p Pp) as H; rewrite Ep in H; exact H).
  assert (Kz : joinC sp C z K z = K) by (unfold joinC; destruct (Atom.eq_dec z z); [ reflexivity | contradiction ]).
  refine (conj _ (conj _ _)).
  - intros a b Oa Pa Eb. change (apT s2 (sT sp a) = typ_Var b) in Eb. rewrite <- apT_comp.
    destruct (Atom.eq_dec a p) as [->|Hp]; [ | destruct (Atom.eq_dec a q) as [->|Hq] ].
    + rewrite Ep in Eb. eapply teqD_trans; [ | exact (I2 z b Oz Pz Eb) ]. rewrite Kz.
      destruct HK as [->| ->]; [ apply teqD_refl | exact Hm ].
    + rewrite Eq in Eb. eapply teqD_trans; [ | exact (I2 z b Oz Pz Eb) ]. rewrite Kz.
      destruct HK as [->| ->]; [ exact (teqD_sym _ _ _ Hm) | apply teqD_refl ].
    + rewrite (Ey a Hp Hq) in Eb. pose proof (Hpa a Pa) as H. rewrite (Ey a Hp Hq) in H.
      assert (Ja : joinC sp C z K a = apT sp (C a)).
      { unfold joinC. destruct (Atom.eq_dec a z) as [->|_]; [ destruct Hz; contradiction | reflexivity ]. }
      rewrite <- Ja. exact (I2 a b Oa H Eb).
  - intros r Or. change (FcR D2 C2 (apR s2 (sR sp r))). rewrite Er. exact (Q2 r Or).
  - intros x Ox Px. change (FcT D2 C2 (apT s2 (sT sp x))).
    assert (Hp : x <> p) by (intros ->; exact (Px Pp)). assert (Hq : x <> q) by (intros ->; exact (Px Pq)).
    pose proof (Hx x Px) as H. rewrite (Ey x Hp Hq) in H |- *. exact (X2 x Ox H).
Qed.

Section Ptw.

Variable E : geqs.
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.

(* The composite of two packaged steps, from the first step's simulation facts. *)
Lemma FcStepW_comp_Ptw : forall D Sg n s1 D1 n1 S2 s2 D2 n2 S3 PA PA1 ht ht1 hr hr1 C C1 C2,
  PkgF DT D Sg n s1 D1 n1 S2 -> Ptw E DT Sd Sr D PA PA1 ht ht1 hr hr1 n Sg s1 D1 S2 ->
  PkgF DT D1 S2 n1 s2 D2 n2 S3 ->
  FcStepW PA n C s1 D1 C1 -> FcStepW PA1 n1 C1 s2 D2 C2 -> FcStepW PA n C (scomp s2 s1) D2 C2.
Proof.
  intros D Sg n s1 D1 n1 S2 s2 D2 n2 S3 PA PA1 ht ht1 hr hr1 C C1 C2 K1 (Px & Pq & Pp) K2 W1 W2.
  destruct (PkgF_PkgD DT _ _ _ _ _ _ _ K1) as (_ & _ & _ & _ & Ax & Aq & _).
  destruct K2 as ((_ & _ & Rk & _) & _).
  apply (FcStepW_comp PA PA1 n n1 C C1 C2 s1 s2 D1 D2); try assumption.
  - intros a Oa Pa. exact (conj (proj2 (Pp a Oa Pa)) (proj1 (proj2 (Ax a Oa)))).
  - intros x Ox Px'. exact (conj (proj2 (Px x Ox Px')) (proj1 (proj2 (Ax x Ox)))).
  - intros q Oq. exact (conj (proj2 (Pq q Oq)) (proj1 (proj2 (Aq q Oq)))).
Qed.

End Ptw.
