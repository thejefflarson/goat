(* Completeness of algorithm W, stage 7.8bd: the bind step's cut transfer
   (docs/design/phase7-proof-plan.md, stages 7.8bb to 7.8bd).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatSound.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatSubst.
Require Import Goat.GoatCompleteBindE.
Require Import Goat.GoatCompleteOccRen.
Require Import Goat.GoatCompleteCut.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompletePkgE.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompleteBindN.
Require Import Stdlib.Lists.List.

Lemma occ_any_ftv_mut :
  (forall T a, occ_any a T = true -> a `in` ftv_typ T) /\
  (forall R a, occ_any_row a R = true -> a `in` ftv_row R).
Proof.
  apply typ_row_mutind; cbn [occ_any occ_any_row ftv_typ ftv_row].
  - intros a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros A IHA B IHB a H. apply Bool.orb_true_iff in H as [H|H];
      [ apply IHA in H | apply IHB in H ]; fsetdec.
  - intros R IH a H. exact (IH a H).
  - intros x a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros i a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros B IH a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros w B IH a H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros a H. cbn in H. discriminate H.
  - intros r a H. cbn in H. discriminate H.
  - intros l T IHT R IHR a H. apply Bool.orb_true_iff in H as [H|H];
      [ apply IHT in H | apply IHR in H ]; fsetdec.
  - intros l P IHP T IHT R IHR a H. apply Bool.orb_true_iff in H as [H|H].
    + apply Bool.andb_true_iff in H as [_ H]. apply IHT in H. fsetdec.
    + apply IHR in H. fsetdec.
Qed.

Lemma occ_pres_src_mut :
  (forall T x z, In x (occ_pres z T) -> z `in` ftv_typ T) /\
  (forall R x z, In x (occ_pres_row z R) -> z `in` ftv_row R).
Proof.
  apply typ_row_mutind; cbn [ftv_typ ftv_row].
  - intros x z H. contradiction.
  - intros x z H. contradiction.
  - intros x z H. contradiction.
  - intros x z H. contradiction.
  - intros x z H. contradiction.
  - intros A IHA B IHB x z H. cbn [occ_pres] in H. apply in_app_or in H as [H|H];
      [ apply IHA in H | apply IHB in H ]; fsetdec.
  - intros R IH x z H. cbn [occ_pres] in H. exact (IH x z H).
  - intros y x z H. contradiction.
  - intros i x z H. contradiction.
  - intros B IH x z H. contradiction.
  - intros w B IH x z H. contradiction.
  - intros x z H. contradiction.
  - intros r x z H. contradiction.
  - intros l T IHT R IHR x z H. cbn [occ_pres_row] in H. apply in_app_or in H as [H|H];
      [ apply IHT in H | apply IHR in H ]; fsetdec.
  - intros l P IHP T IHT R IHR x z H. destruct (var_dec P) as [[q ->]|Hnv].
    + cbn [occ_pres_row] in H. apply in_app_or in H as [H|H].
      * destruct (occ_any z T) eqn:Eo; [ | contradiction ].
        pose proof (proj1 occ_any_ftv_mut T z Eo). cbn [ftv_typ]. fsetdec.
      * apply in_app_or in H as [H|H]; [ apply IHT in H | apply IHR in H ]; cbn [ftv_typ]; fsetdec.
    + rewrite (occ_pres_row_nonvar _ _ _ _ _ Hnv) in H. apply in_app_or in H as [H|H].
      * destruct (is_abs P); [ contradiction | apply IHT in H; fsetdec ].
      * apply IHR in H. fsetdec.
Qed.

Lemma occ_pres_src : forall T x z, In x (occ_pres z T) -> z `in` ftv_typ T.
Proof. intros T x z H. exact (proj1 occ_pres_src_mut T x z H). Qed.

(* ---- a presence decision before the binding ---- *)

(* [b] sends each type atom to itself or [Bool] and fixes every row atom ([bool_sub] and its
   compositions). *)
Definition BPre (b : sub) : Prop :=
  (forall x, sT b x = typ_Var x \/ sT b x = typ_Bool) /\ (forall q, sR b q = row_Var q).

Lemma BPre_bs : forall ps, BPre (bool_sub ps).
Proof. intros ps. exact (conj (bool_sub_T_cases ps) (bool_sub_R ps)). Qed.

Lemma BPre_comp : forall b1 b2, BPre b1 -> BPre b2 -> BPre (scomp b2 b1).
Proof.
  intros b1 b2 [T1 R1] [T2 R2]. split.
  - intros x. change (apT b2 (sT b1 x) = typ_Var x \/ apT b2 (sT b1 x) = typ_Bool).
    destruct (T1 x) as [E|E]; rewrite E; [ exact (T2 x) | right; reflexivity ].
  - intros q. change (apR b2 (sR b1 q) = row_Var q). rewrite R1. exact (R2 q).
Qed.

Lemma BPre_ftv : forall b, BPre b ->
  (forall T x, x `in` ftv_typ (apT b T) -> sT b x = typ_Var x /\ x `in` ftv_typ T) /\
  (forall R x, x `in` ftv_row (apR b R) -> sT b x = typ_Var x /\ x `in` ftv_row R).
Proof.
  intros b [Hb Hr]. split.
  - intros T x H. unfold apT in H. destruct (ftv_ap_typ _ _ _ _ H) as [(y & Hy & Hx)|(q & _ & Hx)].
    + destruct (Hb y) as [E|E]; rewrite E in Hx; cbn [ftv_typ] in Hx.
      * apply AtomSetFacts.singleton_iff in Hx. subst y. exact (conj E Hy).
      * fsetdec.
    + rewrite Hr in Hx. cbn [ftv_row] in Hx. fsetdec.
  - intros R x H. unfold apR in H. destruct (proj2 ftv_ap_mut R _ _ x H) as [(y & Hy & Hx)|(q & _ & Hx)].
    + destruct (Hb y) as [E|E]; rewrite E in Hx; cbn [ftv_typ] in Hx.
      * apply AtomSetFacts.singleton_iff in Hx. subst y. exact (conj E Hy).
      * fsetdec.
    + rewrite Hr in Hx. cbn [ftv_row] in Hx. fsetdec.
Qed.

Lemma BPre_frv : forall b, BPre b ->
  (forall T q, q `in` frv_typ (apT b T) -> q `in` frv_typ T) /\
  (forall R q, q `in` frv_row (apR b R) -> q `in` frv_row R).
Proof.
  intros b [Hb Hr]. split.
  - intros T q H. unfold apT in H. destruct (frv_ap_typ _ _ _ _ H) as [(y & _ & Hx)|(q' & Hq' & Hx)].
    + destruct (Hb y) as [E|E]; rewrite E in Hx; cbn [frv_typ] in Hx; fsetdec.
    + rewrite Hr in Hx. cbn [frv_row] in Hx. apply AtomSetFacts.singleton_iff in Hx. subst q'. exact Hq'.
  - intros R q H. unfold apR in H. destruct (proj2 frv_ap_mut R _ _ q H) as [(y & _ & Hx)|(q' & Hq' & Hx)].
    + destruct (Hb y) as [E|E]; rewrite E in Hx; cbn [frv_typ] in Hx; fsetdec.
    + rewrite Hr in Hx. cbn [frv_row] in Hx. apply AtomSetFacts.singleton_iff in Hx. subst q'. exact Hq'.
Qed.

Lemma BPre_at : forall n b, BPre b ->
  (forall T, atT n T -> atT n (apT b T)) /\ (forall R, atR n R -> atR n (apR b R)).
Proof.
  intros n b Hb. destruct (BPre_ftv b Hb) as (FT & FR). destruct (BPre_frv b Hb) as (QT & QR). split.
  - intros T AT. split; [ intros x Hx; exact (proj1 AT x (proj2 (FT T x Hx))) | intros q Hq; exact (proj2 AT q (QT T q Hq)) ].
  - intros R AR. split; [ intros x Hx; exact (proj1 AR x (proj2 (FR R x Hx))) | intros q Hq; exact (proj2 AR q (QR R q Hq)) ].
Qed.

Lemma BPre_pf : forall b, BPre b -> (forall T, pf T -> pf (apT b T)) /\ (forall R, prf R -> prf (apR b R)).
Proof.
  intros b Hb.
  assert (Hpx : forall x, pf (sT b x)) by (intros x; destruct (proj1 Hb x) as [E|E]; rewrite E; exact I).
  assert (Hpq : forall q, exists q', sR b q = row_Var q') by (intros q; exists q; exact (proj2 Hb q)).
  exact (pf_ap b Hpx Hpq).
Qed.

(* The atoms a binding [u0] inserts after [b] are atoms [b] fixes. *)
Lemma BPre_fix : forall b u0, BPre b ->
  (forall y x, x `in` ftv_typ (sT u0 y) -> x = y \/ sT b x = typ_Var x) ->
  (forall q x, x `in` ftv_row (sR u0 q) -> sT b x = typ_Var x) ->
  (forall T0 x, x `in` ftv_typ (apT u0 (apT b T0)) -> sT b x = typ_Var x) /\
  (forall R0 x, x `in` ftv_row (apR u0 (apR b R0)) -> sT b x = typ_Var x).
Proof.
  intros b u0 Hb Hy Hq. destruct (BPre_ftv b Hb) as (FT & FR). split.
  - intros T0 x H. unfold apT at 1 in H. destruct (ftv_ap_typ _ _ _ _ H) as [(y & Hy1 & Hx)|(q & _ & Hx)].
    + destruct (Hy y x Hx) as [->|E]; [ exact (proj1 (FT T0 y Hy1)) | exact E ].
    + exact (Hq q x Hx).
  - intros R0 x H. unfold apR at 1 in H. destruct (proj2 ftv_ap_mut _ _ _ x H) as [(y & Hy1 & Hx)|(q & _ & Hx)].
    + destruct (Hy y x Hx) as [->|E]; [ exact (proj1 (FR R0 y Hy1)) | exact E ].
    + exact (Hq q x Hx).
Qed.

Section Step.

Variable DT : denv.
Variable RC : reach.

Lemma bind_sub_pf_at : forall n a T T0, pf T -> atT n T -> pf T0 -> atT n T0 ->
  pf (apT (sbT a T) T0) /\ atT n (apT (sbT a T) T0).
Proof.
  intros n a T T0 HT AT H0 A0. split.
  - refine (proj1 (pf_ap (sbT a T) _ _) T0 H0).
    + intros x. change (pf (if Atom.eq_dec x a then T else typ_Var x)). destruct (Atom.eq_dec x a); [ exact HT | exact I ].
    + intros q. exists q. reflexivity.
  - apply atT_ap.
    + intros x Hx. change (atT n (if Atom.eq_dec x a then T else typ_Var x)).
      destruct (Atom.eq_dec x a); [ exact AT | (split; intros y Hy; cbn in Hy; [ apply AtomSetFacts.singleton_iff in Hy; subst y; exact (proj1 A0 x Hx) | fsetdec ]) ].
    + intros q Hq. change (atR n (row_Var q)). split; intros y Hy; cbn in Hy; [ fsetdec | apply AtomSetFacts.singleton_iff in Hy; subst y; exact (proj2 A0 q Hq) ].
Qed.

Lemma step_agree : forall n n' rho a T T0,
  RenN n n' rho -> sT rho a = typ_Var a -> old n a -> atT n T0 ->
  apT (scomp (sbT a (apT rho T)) rho) T0 = apT rho (apT (sbT a T) T0).
Proof.
  intros n n' rho a T T0 (Hl & Rt & Rr) Hra Ha A0.
  symmetry. refine (proj1 (ap_agree (scomp (sbT a (apT rho T)) rho) rho (sbT a T)) T0 _ _).
  - intros x Hx. change (apT (sbT a (apT rho T)) (sT rho x) = apT rho (if Atom.eq_dec x a then T else typ_Var x)).
    destruct (Atom.eq_dec x a) as [->|Hne].
    + rewrite Hra. destruct (Atom.eq_dec a a) as [_|Hn]; [ | exfalso; apply Hn; reflexivity ].
      change (sT (sbT a (apT rho T)) a = apT rho T). cbn [sT sbT].
      destruct (Atom.eq_dec a a) as [_|Hn]; [ reflexivity | exfalso; apply Hn; reflexivity ].
    + change (apT (sbT a (apT rho T)) (sT rho x) = sT rho x).
      destruct (Rt x (proj1 A0 x Hx)) as [(y & Ey & Hy)|Ef].
      * rewrite Ey. change (sT (sbT a (apT rho T)) y = typ_Var y). cbn [sT sbT]. destruct (Atom.eq_dec y a) as [->|_]; [ | reflexivity ].
        exfalso. destruct Hy as [Hy|(m & H1 & H2 & H3)].
        -- exact (Hne (eq_sym Hy)).
        -- exact (Ha m H1 H3).
      * rewrite Ef. reflexivity.
  - intros q Hq. destruct (Rr q (proj2 A0 q Hq)) as (q' & Eq' & _).
    change (sR (scomp (sbT a (apT rho T)) rho) q = apR rho (row_Var q)).
    change (apR (sbT a (apT rho T)) (sR rho q) = sR rho q). rewrite Eq'. reflexivity.
Qed.

Lemma s_other_T : forall n n' rho a T x,
  RenN n n' rho -> old n a -> old n x -> x <> a ->
  sT (scomp (sbT a (apT rho T)) rho) x = sT rho x.
Proof.
  intros n n' rho a T x (Hl & Rt & Rr) Ha Hx Hne.
  change (apT (sbT a (apT rho T)) (sT rho x) = sT rho x).
  destruct (Rt x Hx) as [(y & Ey & Hy)|Ef].
  - rewrite Ey. change (sT (sbT a (apT rho T)) y = typ_Var y). cbn [sT sbT].
    destruct (Atom.eq_dec y a) as [->|_]; [ | reflexivity ].
    exfalso. destruct Hy as [Hy|(m & H1 & H2 & H3)].
    + exact (Hne (eq_sym Hy)).
    + exact (Ha m H1 H3).
  - rewrite Ef. reflexivity.
Qed.

Lemma s_other_R : forall n n' rho a T q,
  RenN n n' rho -> old n q ->
  sR (scomp (sbT a (apT rho T)) rho) q = sR rho q.
Proof.
  intros n n' rho a T q (Hl & Rt & Rr) Hq.
  destruct (Rr q Hq) as (q' & Eq' & _).
  change (apR (sbT a (apT rho T)) (sR rho q) = sR rho q). rewrite Eq'. reflexivity.
Qed.

Lemma bind_sub_notin : forall a T T0, a `notin` ftv_typ T -> a `notin` ftv_typ (apT (sbT a T) T0).
Proof.
  intros a T T0 Hna Hin. unfold apT in Hin.
  destruct (ftv_ap_typ _ _ _ _ Hin) as [[b [Hb Hab]]|[q [_ Hab]]].
  - change (a `in` ftv_typ (if Atom.eq_dec b a then T else typ_Var b)) in Hab.
    destruct (Atom.eq_dec b a) as [->|Hne]; [ exact (Hna Hab) | ].
    cbn [ftv_typ] in Hab. apply AtomSetFacts.singleton_iff in Hab. exact (Hne Hab).
  - change (a `in` ftv_row (row_Var q)) in Hab. cbn [ftv_row] in Hab. fsetdec.
Qed.

Lemma cut_bind_T : forall n n' Sg S2 rho a T,
  RenN n n' rho -> RenShape rho -> sT rho a = typ_Var a -> old n a ->
  pf T -> atT n T -> a `notin` ftv_typ T ->
  (forall x, old n x -> teqD DT (sT Sg x) (apT S2 (sT (scomp (sbT a (apT rho T)) rho) x))) ->
  (forall q, old n q -> reqD DT (sR Sg q) (apR S2 (sR (scomp (sbT a (apT rho T)) rho) q))) ->
  CycleCutAt DT RC n Sg ->
  (forall T'', rcT RC n' T'' ->
     exists T0, T'' = apT (scomp (sbT a (apT rho T)) rho) T0 /\
       rcT RC n (apT (sbT a T) T0) /\ pf T0 /\ atT n T0) ->
  forall a'' T'', pf T'' -> rcT RC n' T'' ->
    teqD DT (sT S2 a'') (apT S2 T'') ->
    forall p, In p (occ_pres a'' T'') -> sT S2 p = typ_Bool.
Proof.
  intros n n' Sg S2 rho a T Hrn Hsh Hra Ha HT AT Hna HX HQ Hc Hcl a'' T'' _ Hrc Heq p Hp.
  destruct (Hcl T'' Hrc) as (T0 & E0 & Hrc0 & Hpf0 & Hat0).
  destruct (bind_sub_pf_at n a T T0 HT AT Hpf0 Hat0) as (HT1 & AT1).
  set (T1 := apT (sbT a T) T0) in *.
  assert (EA : T'' = apT rho T1) by (rewrite E0; exact (step_agree n n' rho a T T0 Hrn Hra Ha Hat0)).
  rewrite EA in Hp, Heq.
  destruct ((proj1 (occ_pres_ren_mut rho Hsh)) T1 a'' p Hp) as (z & x & Ez & Ex & Hx).
  assert (Hzin : z `in` ftv_typ T1) by exact (occ_pres_src T1 x z Hx).
  assert (Hxin : x `in` ftv_typ T1) by exact (occ_pres_ftv z T1 x Hx).
  assert (Hna1 : a `notin` ftv_typ T1) by exact (bind_sub_notin a T T0 Hna).
  assert (Hza : z <> a) by (intros ->; exact (Hna1 Hzin)).
  assert (Hxa : x <> a) by (intros ->; exact (Hna1 Hxin)).
  assert (Hzo : old n z) by exact (proj1 AT1 z Hzin).
  assert (Hxo : old n x) by exact (proj1 AT1 x Hxin).
  assert (E1 : teqD DT (sT Sg z) (sT S2 a'')).
  { pose proof (HX z Hzo) as H. rewrite (s_other_T n n' rho a T z Hrn Ha Hzo Hza), Ez in H. exact H. }
  assert (E2 : teqD DT (apT Sg T1) (apT (scomp S2 rho) T1)).
  { refine (proj1 (ap_cong_onD DT Sg (scomp S2 rho)) T1 HT1 _ _).
    - intros y Hy. pose proof (HX y (proj1 AT1 y Hy)) as H.
      assert (Hya : y <> a) by (intros ->; exact (Hna1 Hy)).
      rewrite (s_other_T n n' rho a T y Hrn Ha (proj1 AT1 y Hy) Hya) in H. exact H.
    - intros q Hq. pose proof (HQ q (proj2 AT1 q Hq)) as H.
      rewrite (s_other_R n n' rho a T q Hrn (proj2 AT1 q Hq)) in H. exact H. }
  rewrite <- apT_comp in E2.
  assert (Ecyc : teqD DT (sT Sg z) (apT Sg T1)).
  { refine (teqD_trans _ _ _ _ E1 (teqD_trans _ _ _ _ Heq _)).
    exact (teqD_sym _ _ _ E2). }
  pose proof ((proj1 Hc) z T1 Hzo HT1 AT1 Hrc0 Hzin Ecyc x Hx) as Hb.
  pose proof (HX x Hxo) as H.
  rewrite (s_other_T n n' rho a T x Hrn Ha Hxo Hxa), Ex, Hb in H.
  exact (teqD_Bool_inv _ _ H).
Qed.

Lemma rocc_any_frv_mut :
  (forall T r, rocc_any r T = true -> r `in` frv_typ T) /\
  (forall R r, rocc_any_row r R = true -> r `in` frv_row R).
Proof.
  apply typ_row_mutind; cbn [rocc_any rocc_any_row frv_typ frv_row].
  - intros r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros A IHA B IHB r H. apply Bool.orb_true_iff in H as [H|H];
      [ apply IHA in H | apply IHB in H ]; fsetdec.
  - intros R IH r H. exact (IH r H).
  - intros x r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros i r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros B IH r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros w B IH r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros q r H. cbn in H. first [ discriminate H | exact (proj2 (AtomSetFacts.mem_iff _ _) H) | (exfalso; apply AtomSetFacts.mem_iff in H; fsetdec) ].
  - intros l T IHT R IHR r H. apply Bool.orb_true_iff in H as [H|H];
      [ apply IHT in H | apply IHR in H ]; fsetdec.
  - intros l P IHP T IHT R IHR r H. apply Bool.orb_true_iff in H as [H|H].
    + apply Bool.andb_true_iff in H as [_ H]. apply IHT in H. fsetdec.
    + apply IHR in H. fsetdec.
Qed.

Lemma rocc_pres_src_mut :
  (forall T x r, In x (rocc_pres r T) -> r `in` frv_typ T) /\
  (forall R x r, In x (rocc_pres_row r R) -> r `in` frv_row R).
Proof.
  apply typ_row_mutind; cbn [frv_typ frv_row].
  - intros x r H. contradiction.
  - intros x r H. contradiction.
  - intros x r H. contradiction.
  - intros x r H. contradiction.
  - intros x r H. contradiction.
  - intros A IHA B IHB x r H. cbn [rocc_pres] in H. apply in_app_or in H as [H|H];
      [ apply IHA in H | apply IHB in H ]; fsetdec.
  - intros R IH x r H. cbn [rocc_pres] in H. exact (IH x r H).
  - intros y x r H. contradiction.
  - intros i x r H. contradiction.
  - intros B IH x r H. contradiction.
  - intros w B IH x r H. contradiction.
  - intros x r H. contradiction.
  - intros q x r H. contradiction.
  - intros l T IHT R IHR x r H. cbn [rocc_pres_row] in H. apply in_app_or in H as [H|H];
      [ apply IHT in H | apply IHR in H ]; fsetdec.
  - intros l P IHP T IHT R IHR x r H. destruct (var_dec P) as [[q ->]|Hnv].
    + cbn [rocc_pres_row] in H. apply in_app_or in H as [H|H].
      * destruct (rocc_any r T) eqn:Eo; [ | contradiction ].
        pose proof (proj1 rocc_any_frv_mut T r Eo). cbn [frv_typ]. fsetdec.
      * apply in_app_or in H as [H|H]; [ apply IHT in H | apply IHR in H ]; cbn [frv_typ]; fsetdec.
    + rewrite (rocc_pres_row_nonvar _ _ _ _ _ Hnv) in H. apply in_app_or in H as [H|H].
      * destruct (is_abs P); [ contradiction | apply IHT in H; fsetdec ].
      * apply IHR in H. fsetdec.
Qed.

Lemma rocc_pres_src_row : forall R x r, In x (rocc_pres_row r R) -> r `in` frv_row R.
Proof. intros R x r H. exact (proj2 rocc_pres_src_mut R x r H). Qed.

(* The cut transfer through a step [s] that is a binding [u] after a renaming [rho]: only the
   facts about [u] that the transfer reads. *)
Definition BindShape (n : nat) (rho s u : sub) : Prop :=
  (forall T0, pf T0 -> atT n T0 -> pf (apT u T0) /\ atT n (apT u T0)) /\
  (forall R0, prf R0 -> atR n R0 -> prf (apR u R0) /\ atR n (apR u R0)) /\
  (forall T0, atT n T0 -> apT s T0 = apT rho (apT u T0)) /\
  (forall R0, atR n R0 -> apR s R0 = apR rho (apR u R0)) /\
  (forall T0, atT n T0 ->
     (forall x, x `in` ftv_typ (apT u T0) -> sT s x = sT rho x) /\
     (forall q, q `in` frv_typ (apT u T0) -> sR s q = sR rho q)) /\
  (forall R0, atR n R0 ->
     (forall x, x `in` ftv_row (apR u R0) -> sT s x = sT rho x) /\
     (forall q, q `in` frv_row (apR u R0) -> sR s q = sR rho q)).

Lemma cut_step_R : forall n n' Sg S2 rho s u,
  RenN n n' rho -> RenShape rho -> BindShape n rho s u ->
  (forall x, old n x -> teqD DT (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, old n q -> reqD DT (sR Sg q) (apR S2 (sR s q))) ->
  CycleCutAt DT RC n Sg ->
  (forall R'', rcR RC n' R'' ->
     exists R0, R'' = apR s R0 /\ rcR RC n (apR u R0) /\ prf R0 /\ atR n R0) ->
  forall r'' R'', rcR RC n' R'' ->
    reqD DT (sR S2 r'') (apR S2 R'') ->
    forall p, In p (rocc_pres_row r'' R'') -> sT S2 p = typ_Bool.
Proof.
  intros n n' Sg S2 rho s u Hrn Hsh (HAT & HAR & HgT & HgR & HsT & HsR) HX HQ Hc Hcl r'' R'' Hrc Heq p Hp.
  destruct (Hcl R'' Hrc) as (R0 & E0 & Hrc0 & Hpf0 & Hat0).
  destruct (HAR R0 Hpf0 Hat0) as (HR1 & AR1).
  destruct (HsR R0 Hat0) as (Hx1 & Hq1).
  set (R1 := apR u R0) in *.
  assert (EA : R'' = apR rho R1) by (rewrite E0; exact (HgR R0 Hat0)).
  rewrite EA in Hp, Heq.
  destruct ((proj2 (rocc_pres_ren_mut rho Hsh)) R1 r'' p Hp) as (q & x & Eq & Ex & Hx).
  assert (Hqin : q `in` frv_row R1) by exact (rocc_pres_src_row R1 x q Hx).
  assert (Hxin : x `in` ftv_row R1) by exact (rocc_pres_row_ftv q R1 x Hx).
  assert (Hqo : old n q) by exact (proj2 AR1 q Hqin).
  assert (Hxo : old n x) by exact (proj1 AR1 x Hxin).
  assert (E1 : reqD DT (sR Sg q) (sR S2 r'')).
  { pose proof (HQ q Hqo) as H. rewrite (Hq1 q Hqin), Eq in H. exact H. }
  assert (E2 : reqD DT (apR Sg R1) (apR (scomp S2 rho) R1)).
  { refine (proj2 (ap_cong_onD DT Sg (scomp S2 rho)) R1 HR1 _ _).
    - intros y Hy. pose proof (HX y (proj1 AR1 y Hy)) as H. rewrite (Hx1 y Hy) in H. exact H.
    - intros q' Hq'. pose proof (HQ q' (proj2 AR1 q' Hq')) as H. rewrite (Hq1 q' Hq') in H. exact H. }
  rewrite <- apR_comp in E2.
  assert (Ecyc : reqD DT (sR Sg q) (apR Sg R1)).
  { refine (reqD_trans _ _ _ _ E1 (reqD_trans _ _ _ _ Heq _)).
    exact (reqD_sym _ _ _ E2). }
  pose proof ((proj2 Hc) q R1 Hqo HR1 AR1 Hrc0 Hqin Ecyc x Hx) as Hb.
  pose proof (HX x Hxo) as H.
  rewrite (Hx1 x Hxin), Ex, Hb in H.
  exact (teqD_Bool_inv _ _ H).
Qed.

Lemma cut_step_T : forall n n' Sg S2 rho s u,
  RenN n n' rho -> RenShape rho -> BindShape n rho s u ->
  (forall x, old n x -> teqD DT (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, old n q -> reqD DT (sR Sg q) (apR S2 (sR s q))) ->
  CycleCutAt DT RC n Sg ->
  (forall T'', rcT RC n' T'' ->
     exists T0, T'' = apT s T0 /\ rcT RC n (apT u T0) /\ pf T0 /\ atT n T0) ->
  forall a'' T'', rcT RC n' T'' ->
    teqD DT (sT S2 a'') (apT S2 T'') ->
    forall p, In p (occ_pres a'' T'') -> sT S2 p = typ_Bool.
Proof.
  intros n n' Sg S2 rho s u Hrn Hsh (HAT & HAR & HgT & HgR & HsT & HsR) HX HQ Hc Hcl a'' T'' Hrc Heq p Hp.
  destruct (Hcl T'' Hrc) as (T0 & E0 & Hrc0 & Hpf0 & Hat0).
  destruct (HAT T0 Hpf0 Hat0) as (HT1 & AT1).
  destruct (HsT T0 Hat0) as (Hx1 & Hq1).
  set (T1 := apT u T0) in *.
  assert (EA : T'' = apT rho T1) by (rewrite E0; exact (HgT T0 Hat0)).
  rewrite EA in Hp, Heq.
  destruct ((proj1 (occ_pres_ren_mut rho Hsh)) T1 a'' p Hp) as (z & x & Ez & Ex & Hx).
  assert (Hzin : z `in` ftv_typ T1) by exact (occ_pres_src T1 x z Hx).
  assert (Hxin : x `in` ftv_typ T1) by exact (occ_pres_ftv z T1 x Hx).
  assert (Hzo : old n z) by exact (proj1 AT1 z Hzin).
  assert (Hxo : old n x) by exact (proj1 AT1 x Hxin).
  assert (E1 : teqD DT (sT Sg z) (sT S2 a'')).
  { pose proof (HX z Hzo) as H. rewrite (Hx1 z Hzin), Ez in H. exact H. }
  assert (E2 : teqD DT (apT Sg T1) (apT (scomp S2 rho) T1)).
  { refine (proj1 (ap_cong_onD DT Sg (scomp S2 rho)) T1 HT1 _ _).
    - intros y Hy. pose proof (HX y (proj1 AT1 y Hy)) as H. rewrite (Hx1 y Hy) in H. exact H.
    - intros q Hq. pose proof (HQ q (proj2 AT1 q Hq)) as H. rewrite (Hq1 q Hq) in H. exact H. }
  rewrite <- apT_comp in E2.
  assert (Ecyc : teqD DT (sT Sg z) (apT Sg T1)).
  { refine (teqD_trans _ _ _ _ E1 (teqD_trans _ _ _ _ Heq _)).
    exact (teqD_sym _ _ _ E2). }
  pose proof ((proj1 Hc) z T1 Hzo HT1 AT1 Hrc0 Hzin Ecyc x Hx) as Hb.
  pose proof (HX x Hxo) as H.
  rewrite (Hx1 x Hxin), Ex, Hb in H.
  exact (teqD_Bool_inv _ _ H).
Qed.

Lemma bind_sub_pf_at_R : forall n a T R0, pf T -> atT n T -> prf R0 -> atR n R0 ->
  prf (apR (sbT a T) R0) /\ atR n (apR (sbT a T) R0).
Proof.
  intros n a T R0 HT AT H0 A0. split.
  - refine (proj2 (pf_ap (sbT a T) _ _) R0 H0).
    + intros x. change (pf (if Atom.eq_dec x a then T else typ_Var x)). destruct (Atom.eq_dec x a); [ exact HT | exact I ].
    + intros q. exists q. reflexivity.
  - apply atR_ap.
    + intros x Hx. change (atT n (if Atom.eq_dec x a then T else typ_Var x)).
      destruct (Atom.eq_dec x a); [ exact AT | (split; intros y Hy; cbn in Hy; [ apply AtomSetFacts.singleton_iff in Hy; subst y; exact (proj1 A0 x Hx) | fsetdec ]) ].
    + intros q Hq. change (atR n (row_Var q)). split; intros y Hy; cbn in Hy; [ fsetdec | apply AtomSetFacts.singleton_iff in Hy; subst y; exact (proj2 A0 q Hq) ].
Qed.

Lemma step_agree_R : forall n n' rho a T R0,
  RenN n n' rho -> sT rho a = typ_Var a -> old n a -> atR n R0 ->
  apR (scomp (sbT a (apT rho T)) rho) R0 = apR rho (apR (sbT a T) R0).
Proof.
  intros n n' rho a T R0 (Hl & Rt & Rr) Hra Ha A0.
  symmetry. refine (proj2 (ap_agree (scomp (sbT a (apT rho T)) rho) rho (sbT a T)) R0 _ _).
  - intros x Hx. change (apT (sbT a (apT rho T)) (sT rho x) = apT rho (if Atom.eq_dec x a then T else typ_Var x)).
    destruct (Atom.eq_dec x a) as [->|Hne].
    + rewrite Hra. destruct (Atom.eq_dec a a) as [_|Hn]; [ | exfalso; apply Hn; reflexivity ].
      change (sT (sbT a (apT rho T)) a = apT rho T). cbn [sT sbT].
      destruct (Atom.eq_dec a a) as [_|Hn]; [ reflexivity | exfalso; apply Hn; reflexivity ].
    + change (apT (sbT a (apT rho T)) (sT rho x) = sT rho x).
      exact (s_other_T n n' rho a T x (conj Hl (conj Rt Rr)) Ha (proj1 A0 x Hx) Hne).
  - intros q Hq. destruct (Rr q (proj2 A0 q Hq)) as (q' & Eq' & _).
    change (sR (scomp (sbT a (apT rho T)) rho) q = apR rho (row_Var q)).
    change (apR (sbT a (apT rho T)) (sR rho q) = sR rho q). rewrite Eq'. reflexivity.
Qed.

Lemma bind_sub_notin_R : forall a T R0, a `notin` ftv_typ T -> a `notin` ftv_row (apR (sbT a T) R0).
Proof.
  intros a T R0 Hna Hin. unfold apR in Hin.
  destruct (proj2 ftv_ap_mut _ _ _ _ Hin) as [[b [Hb Hab]]|[q [_ Hab]]].
  - change (a `in` ftv_typ (if Atom.eq_dec b a then T else typ_Var b)) in Hab.
    destruct (Atom.eq_dec b a) as [->|Hne]; [ exact (Hna Hab) | ].
    cbn [ftv_typ] in Hab. apply AtomSetFacts.singleton_iff in Hab. exact (Hne Hab).
  - change (a `in` ftv_row (row_Var q)) in Hab. cbn [ftv_row] in Hab. fsetdec.
Qed.


Lemma bind_sub_at : forall n a T, atT n T ->
  (forall T0, atT n T0 -> atT n (apT (sbT a T) T0)) /\ (forall R0, atR n R0 -> atR n (apR (sbT a T) R0)).
Proof.
  intros n a T AT. split.
  - intros T0 A0. apply atT_ap.
    + intros x Hx. change (atT n (if Atom.eq_dec x a then T else typ_Var x)).
      destruct (Atom.eq_dec x a); [ exact AT | (split; intros y Hy; cbn in Hy; [ apply AtomSetFacts.singleton_iff in Hy; subst y; exact (proj1 A0 x Hx) | fsetdec ]) ].
    + intros q Hq. change (atR n (row_Var q)). split; intros y Hy; cbn in Hy; [ fsetdec | apply AtomSetFacts.singleton_iff in Hy; subst y; exact (proj2 A0 q Hq) ].
  - intros R0 A0. apply atR_ap.
    + intros x Hx. change (atT n (if Atom.eq_dec x a then T else typ_Var x)).
      destruct (Atom.eq_dec x a); [ exact AT | (split; intros y Hy; cbn in Hy; [ apply AtomSetFacts.singleton_iff in Hy; subst y; exact (proj1 A0 x Hx) | fsetdec ]) ].
    + intros q Hq. change (atR n (row_Var q)). split; intros y Hy; cbn in Hy; [ fsetdec | apply AtomSetFacts.singleton_iff in Hy; subst y; exact (proj2 A0 q Hq) ].
Qed.

Lemma bind_shape_T : forall n n' rho a T,
  RenN n n' rho -> sT rho a = typ_Var a -> old n a -> pf T -> atT n T -> a `notin` ftv_typ T ->
  BindShape n rho (scomp (sbT a (apT rho T)) rho) (sbT a T).
Proof.
  intros n n' rho a T Hrn Hra Ha HT AT Hna.
  destruct (bind_sub_at n a T AT) as (BT & BR).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros T0 H0 A0. exact (bind_sub_pf_at n a T T0 HT AT H0 A0).
  - intros R0 H0 A0. exact (bind_sub_pf_at_R n a T R0 HT AT H0 A0).
  - intros T0 A0. exact (step_agree n n' rho a T T0 Hrn Hra Ha A0).
  - intros R0 A0. exact (step_agree_R n n' rho a T R0 Hrn Hra Ha A0).
  - intros T0 A0. split.
    + intros x Hx. assert (Hxa : x <> a) by (intros ->; exact (bind_sub_notin a T T0 Hna Hx)).
      exact (s_other_T n n' rho a T x Hrn Ha (proj1 (BT T0 A0) x Hx) Hxa).
    + intros q Hq. exact (s_other_R n n' rho a T q Hrn (proj2 (BT T0 A0) q Hq)).
  - intros R0 A0. split.
    + intros x Hx. assert (Hxa : x <> a) by (intros ->; exact (bind_sub_notin_R a T R0 Hna Hx)).
      exact (s_other_T n n' rho a T x Hrn Ha (proj1 (BR R0 A0) x Hx) Hxa).
    + intros q Hq. exact (s_other_R n n' rho a T q Hrn (proj2 (BR R0 A0) q Hq)).
Qed.

(* A binding [u0] after a presence decision [b], the step being [s0] after [b]. *)
Lemma bind_shape_pre : forall n rho s0 u0 b s,
  BindShape n rho s0 u0 -> BPre b ->
  (forall T0 x, x `in` ftv_typ (apT u0 (apT b T0)) -> sT b x = typ_Var x) ->
  (forall R0 x, x `in` ftv_row (apR u0 (apR b R0)) -> sT b x = typ_Var x) ->
  (forall x, sT s x = apT s0 (sT b x)) -> (forall q, sR s q = sR s0 q) ->
  BindShape n rho s (scomp u0 b).
Proof.
  intros n rho s0 u0 b s (HAT & HAR & HgT & HgR & HsT & HsR) Hb FxT FxR Ex Eq.
  destruct (BPre_at n b Hb) as (AbT & AbR). destruct (BPre_pf b Hb) as (PbT & PbR).
  assert (EsT : forall T0, apT s T0 = apT s0 (apT b T0)).
  { intros T0. rewrite apT_comp. unfold apT. apply (proj1 ap_ext_mut).
    - intros x _. exact (Ex x).
    - intros q _. change (sR s q = apR s0 (sR b q)). rewrite (proj2 Hb q). exact (Eq q). }
  assert (EsR : forall R0, apR s R0 = apR s0 (apR b R0)).
  { intros R0. rewrite apR_comp. unfold apR. apply (proj2 ap_ext_mut).
    - intros x _. exact (Ex x).
    - intros q _. change (sR s q = apR s0 (sR b q)). rewrite (proj2 Hb q). exact (Eq q). }
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros T0 H0 A0. rewrite <- apT_comp. exact (HAT _ (PbT T0 H0) (AbT T0 A0)).
  - intros R0 H0 A0. rewrite <- apR_comp. exact (HAR _ (PbR R0 H0) (AbR R0 A0)).
  - intros T0 A0. rewrite EsT, <- apT_comp. exact (HgT _ (AbT T0 A0)).
  - intros R0 A0. rewrite EsR, <- apR_comp. exact (HgR _ (AbR R0 A0)).
  - intros T0 A0. destruct (HsT _ (AbT T0 A0)) as (H1 & H2). split.
    + intros x Hx. rewrite <- apT_comp in Hx. rewrite (Ex x), (FxT T0 x Hx).
      change (apT s0 (typ_Var x)) with (sT s0 x). exact (H1 x Hx).
    + intros q Hq. rewrite <- apT_comp in Hq. rewrite (Eq q). exact (H2 q Hq).
  - intros R0 A0. destruct (HsR _ (AbR R0 A0)) as (H1 & H2). split.
    + intros x Hx. rewrite <- apR_comp in Hx. rewrite (Ex x), (FxR R0 x Hx).
      change (apT s0 (typ_Var x)) with (sT s0 x). exact (H1 x Hx).
    + intros q Hq. rewrite <- apR_comp in Hq. rewrite (Eq q). exact (H2 q Hq).
Qed.

(* ---- binding a row variable ---- *)

Lemma s_other_RT : forall n n' rho r R x,
  RenN n n' rho -> old n x -> sT (scomp (sbR r (apR rho R)) rho) x = sT rho x.
Proof.
  intros n n' rho r R x (Hl & Rt & Rr) Hx.
  change (apT (sbR r (apR rho R)) (sT rho x) = sT rho x).
  destruct (Rt x Hx) as [(y & Ey & _)|Ef]; rewrite ?Ey, ?Ef; reflexivity.
Qed.

Lemma s_other_RR : forall n n' rho r R q,
  RenN n n' rho -> old n r -> old n q -> q <> r ->
  sR (scomp (sbR r (apR rho R)) rho) q = sR rho q.
Proof.
  intros n n' rho r R q (Hl & Rt & Rr) Hr Hq Hne.
  change (apR (sbR r (apR rho R)) (sR rho q) = sR rho q).
  destruct (Rr q Hq) as (q' & Eq' & Hq'). rewrite Eq'.
  change (sR (sbR r (apR rho R)) q' = row_Var q'). cbn [sR sbR].
  destruct (Atom.eq_dec q' r) as [->|_]; [ | reflexivity ].
  exfalso. destruct Hq' as [Hq'|(m & H1 & _ & H3)]; [ exact (Hne (eq_sym Hq')) | exact (Hr m H1 H3) ].
Qed.

Lemma sbR_notin : forall r R, r `notin` frv_row R ->
  (forall T0, r `notin` frv_typ (apT (sbR r R) T0)) /\ (forall R0, r `notin` frv_row (apR (sbR r R) R0)).
Proof.
  intros r R Hn. split.
  - intros T0 Hin. unfold apT in Hin. destruct (frv_ap_typ _ _ _ _ Hin) as [(y & _ & Hy)|(q & _ & Hq)].
    + change (r `in` frv_typ (typ_Var y)) in Hy. cbn [frv_typ] in Hy. fsetdec.
    + change (r `in` frv_row (if Atom.eq_dec q r then R else row_Var q)) in Hq.
      destruct (Atom.eq_dec q r) as [_|Hne]; [ exact (Hn Hq) | ].
      cbn [frv_row] in Hq. apply AtomSetFacts.singleton_iff in Hq. exact (Hne Hq).
  - intros R0 Hin. unfold apR in Hin. destruct (proj2 frv_ap_mut _ _ _ _ Hin) as [(y & _ & Hy)|(q & _ & Hq)].
    + change (r `in` frv_typ (typ_Var y)) in Hy. cbn [frv_typ] in Hy. fsetdec.
    + change (r `in` frv_row (if Atom.eq_dec q r then R else row_Var q)) in Hq.
      destruct (Atom.eq_dec q r) as [_|Hne]; [ exact (Hn Hq) | ].
      cbn [frv_row] in Hq. apply AtomSetFacts.singleton_iff in Hq. exact (Hne Hq).
Qed.

Lemma sbR_sub_at : forall n r R, atR n R ->
  (forall T0, atT n T0 -> atT n (apT (sbR r R) T0)) /\ (forall R0, atR n R0 -> atR n (apR (sbR r R) R0)).
Proof.
  intros n r R AR. split.
  - intros T0 A0. apply atT_ap.
    + intros x Hx. change (atT n (typ_Var x)). exact (atT_V DT n x (proj1 A0 x Hx)).
    + intros q Hq. change (atR n (if Atom.eq_dec q r then R else row_Var q)).
      destruct (Atom.eq_dec q r); [ exact AR | exact (atR_V DT n q (proj2 A0 q Hq)) ].
  - intros R0 A0. apply atR_ap.
    + intros x Hx. change (atT n (typ_Var x)). exact (atT_V DT n x (proj1 A0 x Hx)).
    + intros q Hq. change (atR n (if Atom.eq_dec q r then R else row_Var q)).
      destruct (Atom.eq_dec q r); [ exact AR | exact (atR_V DT n q (proj2 A0 q Hq)) ].
Qed.

Lemma sbR_sub_pf : forall r R, prf R ->
  (forall T0, pf T0 -> pf (apT (sbR r R) T0)) /\ (forall R0, prf R0 -> prf (apR (sbR r R) R0)).
Proof.
  intros r R HR.
  assert (Hx : forall x, pf (sT (sbR r R) x)) by (intros x; exact I).
  assert (Hq : forall q, prf (sR (sbR r R) q)).
  { intros q. change (prf (if Atom.eq_dec q r then R else row_Var q)).
    destruct (Atom.eq_dec q r); [ exact HR | exact I ]. }
  split.
  - intros T0 H0. exact (proj1 (GoatCompleteRfRows.pf_ap (sbR r R)) T0 H0 (fun x _ => Hx x) (fun q _ => Hq q)).
  - intros R0 H0. exact (proj2 (GoatCompleteRfRows.pf_ap (sbR r R)) R0 H0 (fun x _ => Hx x) (fun q _ => Hq q)).
Qed.

Lemma bind_shape_R : forall n n' rho r R,
  RenN n n' rho -> sR rho r = row_Var r -> old n r -> prf R -> atR n R -> r `notin` frv_row R ->
  BindShape n rho (scomp (sbR r (apR rho R)) rho) (sbR r R).
Proof.
  intros n n' rho r R Hrn Hrr Hr HR AR Hn.
  destruct (sbR_sub_at n r R AR) as (BT & BR). destruct (sbR_sub_pf r R HR) as (PT & PR).
  destruct (sbR_notin r R Hn) as (NT & NR).
  assert (Hx : forall x, old n x -> sT (scomp (sbR r (apR rho R)) rho) x = apT rho (sT (sbR r R) x)).
  { intros x Hxo. rewrite (s_other_RT n n' rho r R x Hrn Hxo). reflexivity. }
  assert (Hq : forall q, old n q -> sR (scomp (sbR r (apR rho R)) rho) q = apR rho (sR (sbR r R) q)).
  { intros q Hqo. change (sR (scomp (sbR r (apR rho R)) rho) q = apR rho (if Atom.eq_dec q r then R else row_Var q)).
    destruct (Atom.eq_dec q r) as [->|Hne].
    - change (apR (sbR r (apR rho R)) (sR rho r) = apR rho R). rewrite Hrr.
      change (sR (sbR r (apR rho R)) r = apR rho R). cbn [sR sbR].
      destruct (Atom.eq_dec r r) as [_|Hc]; [ reflexivity | exfalso; exact (Hc eq_refl) ].
    - rewrite (s_other_RR n n' rho r R q Hrn Hr Hqo Hne). reflexivity. }
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros T0 H0 A0. exact (conj (PT T0 H0) (BT T0 A0)).
  - intros R0 H0 A0. exact (conj (PR R0 H0) (BR R0 A0)).
  - intros T0 A0. symmetry. refine (proj1 (ap_agree _ rho (sbR r R)) T0 _ _).
    + intros x Hx0. exact (Hx x (proj1 A0 x Hx0)).
    + intros q Hq0. exact (Hq q (proj2 A0 q Hq0)).
  - intros R0 A0. symmetry. refine (proj2 (ap_agree _ rho (sbR r R)) R0 _ _).
    + intros x Hx0. exact (Hx x (proj1 A0 x Hx0)).
    + intros q Hq0. exact (Hq q (proj2 A0 q Hq0)).
  - intros T0 A0. split.
    + intros x Hx0. exact (s_other_RT n n' rho r R x Hrn (proj1 (BT T0 A0) x Hx0)).
    + intros q Hq0. assert (Hne : q <> r) by (intros ->; exact (NT T0 Hq0)).
      exact (s_other_RR n n' rho r R q Hrn Hr (proj2 (BT T0 A0) q Hq0) Hne).
  - intros R0 A0. split.
    + intros x Hx0. exact (s_other_RT n n' rho r R x Hrn (proj1 (BR R0 A0) x Hx0)).
    + intros q Hq0. assert (Hne : q <> r) by (intros ->; exact (NR R0 Hq0)).
      exact (s_other_RR n n' rho r R q Hrn Hr (proj2 (BR R0 A0) q Hq0) Hne).
Qed.

(* ---- the closure and the cut transfer of a whole step ---- *)

(* The ratified closure of the reachability predicate under a step [s] whose binding is
   [u]: what is reachable after the step is the step's image of something whose binding
   is reachable before it. *)
Definition StepClosure (n n' : nat) (s u : sub) : Prop :=
  (forall T'', rcT RC n' T'' ->
     exists T0, T'' = apT s T0 /\ rcT RC n (apT u T0) /\ pf T0 /\ atT n T0) /\
  (forall R'', rcR RC n' R'' ->
     exists R0, R'' = apR s R0 /\ rcR RC n (apR u R0) /\ prf R0 /\ atR n R0).

Lemma StepClosure_ext : forall n n' s s' u,
  (forall x, sT s x = sT s' x) -> (forall q, sR s q = sR s' q) ->
  StepClosure n n' s' u -> StepClosure n n' s u.
Proof.
  intros n n' s s' u Ex Eq (C1 & C2).
  assert (ET : forall T0, apT s' T0 = apT s T0)
    by (intros T0; unfold apT; apply (proj1 ap_ext_mut); intros; symmetry; [ apply Ex | apply Eq ]).
  assert (ER : forall R0, apR s' R0 = apR s R0)
    by (intros R0; unfold apR; apply (proj2 ap_ext_mut); intros; symmetry; [ apply Ex | apply Eq ]).
  split.
  - intros T'' H. destruct (C1 T'' H) as (T0 & E & H1 & H2 & H3). exists T0. rewrite <- ET. exact (conj E (conj H1 (conj H2 H3))).
  - intros R'' H. destruct (C2 R'' H) as (R0 & E & H1 & H2 & H3). exists R0. rewrite <- ER. exact (conj E (conj H1 (conj H2 H3))).
Qed.

Lemma BindShape_ext : forall n rho s s' u,
  (forall x, sT s x = sT s' x) -> (forall q, sR s q = sR s' q) ->
  BindShape n rho s' u -> BindShape n rho s u.
Proof.
  intros n rho s s' u Ex Eq (HAT & HAR & HgT & HgR & HsT & HsR).
  assert (ET : forall T0, apT s' T0 = apT s T0)
    by (intros T0; unfold apT; apply (proj1 ap_ext_mut); intros; symmetry; [ apply Ex | apply Eq ]).
  assert (ER : forall R0, apR s' R0 = apR s R0)
    by (intros R0; unfold apR; apply (proj2 ap_ext_mut); intros; symmetry; [ apply Ex | apply Eq ]).
  refine (conj HAT (conj HAR (conj _ (conj _ (conj _ _))))).
  - intros T0 A0. rewrite <- ET. exact (HgT T0 A0).
  - intros R0 A0. rewrite <- ER. exact (HgR R0 A0).
  - intros T0 A0. destruct (HsT T0 A0) as (H1 & H2). split.
    + intros x Hx. rewrite Ex. exact (H1 x Hx).
    + intros q Hq. rewrite Eq. exact (H2 q Hq).
  - intros R0 A0. destruct (HsR R0 A0) as (H1 & H2). split.
    + intros x Hx. rewrite Ex. exact (H1 x Hx).
    + intros q Hq. rewrite Eq. exact (H2 q Hq).
Qed.

Lemma cut_step : forall n n' Sg S2 rho s u,
  RenN n n' rho -> RenShape rho -> BindShape n rho s u ->
  (forall x, old n x -> teqD DT (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, old n q -> reqD DT (sR Sg q) (apR S2 (sR s q))) ->
  StepClosure n n' s u ->
  CycleCutAt DT RC n Sg -> CycleCutAt DT RC n' S2.
Proof.
  intros n n' Sg S2 rho s u Hrn Hsh BS HX HQ (HclT & HclR) Hc. split.
  - intros a'' T'' _ _ _ Hrc _ Heq p Hp.
    exact (cut_step_T n n' Sg S2 rho s u Hrn Hsh BS HX HQ Hc HclT a'' T'' Hrc Heq p Hp).
  - intros r'' R'' _ _ _ Hrc _ Heq p Hp.
    exact (cut_step_R n n' Sg S2 rho s u Hrn Hsh BS HX HQ Hc HclR r'' R'' Hrc Heq p Hp).
Qed.

End Step.
