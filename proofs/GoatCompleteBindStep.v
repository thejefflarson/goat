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

End Step.
