(* Completeness of algorithm W, stage 7.8t (partial): the normalizing route of
   [bind_propD] (docs/design/phase7-proof-plan.md).

   [bind_propD] binds through [bind_prop] first.  When the variable occurs in the type,
   [bind_prop] refuses and [bind_prop_nf] takes over: the presence variables of the
   entries whose field mentions the variable are bound to [Bool] ([occ_pres]), the type is
   normalized at [D] ([nfT], which drops an absent entry whose rest [D] says lacks its
   label), and the result is bound by [bind_prop].  [pkg_bind_propE2] is its completeness
   at the invariant [PkgD], for a variable that occurs in a record type only in the
   fields of entries [Sg] makes absent ([topabs]), where the old substitution's
   absences are known to [D] ([ldtop], the D-lacks invariant).

   Normalizing is a conversion that substitution respects: [nf_ap_teqD] says
   [apT Sg (nfT D T)] and [apT Sg T] are [teqD] at the environment [Sg] sorts into,
   because the lack that lets [nfT D] drop an entry survives the substitution
   ([rlacksD_ap]).  That is what lets the first route ([pkg_bind_propE]) apply to the
   normalized type with the same [Sg].

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatSatTeq.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteOcc.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Goat.GoatCompleteRewriteD.
Require Import Goat.GoatCompletePkgD.
Require Import Goat.GoatCompleteBindE.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- normalizing only drops ---- *)

Lemma nf_ftv_sub : forall D,
  (forall T, ftv_typ (nfT D T) [<=] ftv_typ T) /\ (forall R, ftv_row (nfR D R) [<=] ftv_row R).
Proof.
  intros D. apply typ_row_mutind; intros;
    first [ rewrite nfR_maybe; match goal with |- context [if ?c then _ else _] => destruct c end;
            cbn [ftv_row]; fsetdec
          | cbn [nfT nfR ftv_typ ftv_row]; fsetdec ].
Qed.

Lemma nf_frv_sub : forall D,
  (forall T, frv_typ (nfT D T) [<=] frv_typ T) /\ (forall R, frv_row (nfR D R) [<=] frv_row R).
Proof.
  intros D. apply typ_row_mutind; intros;
    first [ rewrite nfR_maybe; match goal with |- context [if ?c then _ else _] => destruct c end;
            cbn [frv_row]; fsetdec
          | cbn [nfT nfR frv_typ frv_row]; fsetdec ].
Qed.

Lemma pf_nf : forall D,
  (forall T, pf T -> pf (nfT D T)) /\ (forall R, prf R -> prf (nfR D R)).
Proof.
  intros D. apply typ_row_mutind; try (intros; match goal with H : pf _ |- _ => exact H | H : prf _ |- _ => exact H end).
  - intros A IHA B IHB [HA HB]. exact (conj (IHA HA) (IHB HB)).
  - intros R IH H. exact (IH H).
  - intros l T IHT R IHR [HT HR]. exact (conj (IHT HT) (IHR HR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]]. rewrite nfR_maybe.
    destruct (is_abs P && rlacksD D l (nfR D R)); [ exact (IHR HR) | ].
    exact (conj (IHP HP) (conj (IHT HT) (IHR HR))).
Qed.

(* A presence of the fragment is its own normal form. *)
Lemma nfT_pres : forall D S P, pf P -> (apT S P = typ_Unit \/ apT S P = typ_Bool) -> nfT D P = P.
Proof.
  intros D S P HP E. destruct (presA_shape S P HP E) as [->|[->|[v [-> _]]]]; reflexivity.
Qed.

Lemma psA_nf : forall D S,
  (forall T, pf T -> psA S T -> psA S (nfT D T)) /\
  (forall R, prf R -> psAr S R -> psAr S (nfR D R)).
Proof.
  intros D S. apply typ_row_mutind; try (intros; match goal with H : psA _ _ |- _ => exact H | H : psAr _ _ |- _ => exact H end).
  - intros A IHA B IHB [HA HB] [PA PB]. exact (conj (IHA HA PA) (IHB HB PB)).
  - intros R IH HR PR. exact (IH HR PR).
  - intros l T IHT R IHR [HT HR] [PT PR]. exact (conj (IHT HT PT) (IHR HR PR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]]. rewrite nfR_maybe.
    destruct (is_abs P && rlacksD D l (nfR D R)); [ exact (IHR HR PR) | ].
    cbn [psAr]. rewrite (nfT_pres D S P HP PP). exact (conj PP (conj (IHT HT PT) (IHR HR PR))).
Qed.

(* ---- substitution respects normalizing ---- *)

Section Normal.

Variable DT : denv.

Lemma reqD_rlacksD : forall D R R' l, reqD D R R' -> rlacksD D l R = rlacksD D l R'.
Proof.
  intros D R R' l H. rewrite <- (nf_rlacksD D l R), <- (nf_rlacksD D l R').
  exact (req_rlacksD _ _ H D l).
Qed.

Lemma nf_ap_teqD : forall (D : denv) Sg,
  rkres D DT (sR Sg) ->
  (forall T, teqD DT (apT Sg (nfT D T)) (apT Sg T)) /\
  (forall R, reqD DT (apR Sg (nfR D R)) (apR Sg R)).
Proof.
  intros D Sg Hr. apply typ_row_mutind; try (intros; apply teqD_refl).
  - intros A IHA B IHB. change (teqD DT (apT Sg (typ_Arrow (nfT D A) (nfT D B))) (apT Sg (typ_Arrow A B))).
    unfold apT. cbn [ap_typ]. apply teqD_Arrow; assumption.
  - intros R IH. change (teqD DT (apT Sg (typ_Record (nfR D R))) (apT Sg (typ_Record R))).
    unfold apT. cbn [ap_typ]. apply teqD_Record_reqD. exact IH.
  - intros. apply reqD_refl.
  - intros. apply reqD_refl.
  - intros l T IHT R IHR. rewrite nfR_ext. rewrite !apR_Ext. apply reqD_ext; assumption.
  - intros l P IHP T IHT R IHR. rewrite nfR_maybe.
    destruct (is_abs P && rlacksD D l (nfR D R)) eqn:Ec.
    + apply andb_prop in Ec as [Ha Hl]. pose proof (is_abs_Bool P Ha) as Hp. subst P.
      rewrite apR_Maybe. change (apT Sg typ_Bool) with typ_Bool.
      assert (Hl' : rlacksD DT l (apR Sg (nfR D R)) = true) by exact (rlacksD_ap D DT (sT Sg) (sR Sg) l _ Hr Hl).
      assert (Hl'' : rlacksD DT l (apR Sg R) = true)
        by (rewrite <- (reqD_rlacksD DT _ _ l IHR); exact Hl').
      eapply reqD_trans; [ exact IHR | apply reqD_sym; apply reqD_absD; exact Hl'' ].
    + rewrite !apR_Maybe. apply reqD_maybe; assumption.
Qed.

(* ---- the invariants of the normalizing route ---- *)

(* Every occurrence of [a] in a field of the row is in the field of an entry whose
   presence variable [Sg] sends to [Bool]. *)
Fixpoint topabs (Sg : sub) (a : atom) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => a `notin` ftv_typ T /\ topabs Sg a R'
  | row_Maybe _ P T R' =>
      (a `notin` ftv_typ T \/ exists p, P = typ_Var p /\ sT Sg p = typ_Bool) /\ topabs Sg a R'
  | _ => True
  end.

(* The entries that [topabs] sends to [Bool] have a rest the environment [D] says
   lacks their label: [nfR D] drops them. *)
Fixpoint ldtop (D : denv) (a : atom) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ _ R' => ldtop D a R'
  | row_Maybe l _ T R' => (a `in` ftv_typ T -> rlacksD D l R' = true) /\ ldtop D a R'
  | _ => True
  end.

Lemma occ_pres_bool : forall Sg a R, topabs Sg a R -> forall p, In p (occ_pres a R) -> sT Sg p = typ_Bool.
Proof.
  intros Sg a R. induction R as [ | r | l T R IH | l P T R IH ]; cbn [topabs occ_pres]; intros Ht p Hp;
    try contradiction.
  - exact (IH (proj2 Ht) p Hp).
  - destruct P as [ | | | | | | | v | | | ]; try exact (IH (proj2 Ht) p Hp).
    destruct (AtomSetImpl.mem a (ftv_typ T)) eqn:Em.
    + cbn [app] in Hp. destruct Hp as [<-|Hp].
      * destruct (proj1 Ht) as [Hn|(q & Hq & Hb)].
        -- exfalso. apply AtomSetFacts.mem_iff in Em. exact (Hn Em).
        -- injection Hq as <-. exact Hb.
      * exact (IH (proj2 Ht) p Hp).
    + exact (IH (proj2 Ht) p Hp).
Qed.

Lemma rlacksD_bs : forall D ps l R, rlacksD D l R = true -> rlacksD D l (apR (bool_sub ps) R) = true.
Proof.
  intros D ps l R. induction R as [ | r | l' T R IH | l' P T R IH ]; intros H.
  - reflexivity.
  - cbn [rlacksD]. change (apR (bool_sub ps) (row_Var r)) with (sR (bool_sub ps) r).
    rewrite bool_sub_R. exact H.
  - rewrite apR_Ext. cbn [rlacksD] in H |- *. apply andb_prop in H as [H1 H2]. rewrite H1. exact (IH H2).
  - rewrite apR_Maybe. cbn [rlacksD] in H |- *. destruct (Nat.eqb l l').
    + apply andb_prop in H as [H1 H2]. pose proof (is_abs_Bool _ H1) as ->.
      change (apT (bool_sub ps) typ_Bool) with typ_Bool. cbn [is_abs andb]. exact (IH H2).
    + exact (IH H).
Qed.

Lemma bs_ftv_in_T : forall ps T a, a `in` ftv_typ (apT (bool_sub ps) T) -> a `in` ftv_typ T.
Proof.
  intros ps T a H. unfold apT in H.
  destruct (proj1 ftv_ap_mut T _ _ a H) as [[b [Hb Ha]]|[q [Hq Ha]]].
  - destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E in Ha; simpl in Ha.
    + apply AtomSetFacts.singleton_iff in Ha. subst. exact Hb.
    + exfalso. fsetdec.
  - rewrite bool_sub_R in Ha. simpl in Ha. exfalso. fsetdec.
Qed.

Lemma bs_frv_in_T : forall ps T a, a `in` frv_typ (apT (bool_sub ps) T) -> a `in` frv_typ T.
Proof.
  intros ps T a H. unfold apT in H.
  destruct (proj1 frv_ap_mut T _ _ a H) as [[b [Hb Ha]]|[q [Hq Ha]]].
  - destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E in Ha; simpl in Ha; exfalso; fsetdec.
  - rewrite bool_sub_R in Ha. simpl in Ha. apply AtomSetFacts.singleton_iff in Ha. subst. exact Hq.
Qed.

Lemma af_nf : forall (D : denv) Sg, rkres D DT (sR Sg) ->
  (forall T, pf T -> psA Sg T -> af DT Sg T -> af DT Sg (nfT D T)) /\
  (forall R, prf R -> psAr Sg R -> afr DT Sg R -> afr DT Sg (nfR D R)).
Proof.
  intros D Sg Hr. apply typ_row_mutind; try (intros; exact I).
  - intros A IHA B IHB [HA HB] [PA PB] [FA FB]. exact (conj (IHA HA PA FA) (IHB HB PB FB)).
  - intros R IH HR PR FR. exact (IH HR PR FR).
  - intros w A IH HA PA FA. exact FA.
  - intros l T IHT R IHR [HT HR] [PT PR] [FT FR]. exact (conj (IHT HT PT FT) (IHR HR PR FR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] [FP [FT FR]]. rewrite nfR_maybe.
    destruct (is_abs P && rlacksD D l (nfR D R)); [ exact (IHR HR PR FR) | ].
    cbn [afr]. rewrite (nfT_pres D Sg P HP PP).
    refine (conj _ (conj (IHT HT PT FT) (IHR HR PR FR))). intros Ha.
    refine (sat_teqD DT k_Eq (apT Sg T) (apT Sg (nfT D T)) _ (FP Ha)).
    apply teqD_sym. exact (proj1 (nf_ap_teqD D Sg Hr) T).
Qed.

(* The variable [a] is out of the normal form of the row once the presence variables
   [ps] are [Bool]: the entries with [a] in their field are dropped, and the others
   never had it. *)
Lemma nf_noa : forall (D : denv) Sg a ps,
  sT Sg a <> typ_Unit -> sT Sg a <> typ_Bool ->
  forall R, prf R -> psAr Sg R -> topabs Sg a R -> ldtop D a R -> incl (occ_pres a R) ps ->
  a `notin` ftv_row (nfR D (apR (bool_sub ps) R)).
Proof.
  intros D Sg a ps Hu Hb R. induction R as [ | r | l T R IH | l P T R IH ]; intros HR PR Ht Hl Hi.
  - cbn [apR ap_row nfR ftv_row]. fsetdec.
  - change (apR (bool_sub ps) (row_Var r)) with (sR (bool_sub ps) r). rewrite bool_sub_R.
    cbn [nfR ftv_row]. fsetdec.
  - rewrite apR_Ext, nfR_ext. cbn [ftv_row]. destruct Ht as [Hn Ht]. destruct HR as [HT HR].
    destruct PR as [PT PR]. cbn [ldtop] in Hl. cbn [occ_pres] in Hi.
    pose proof (IH HR PR Ht Hl Hi) as IH'.
    assert (Hn' : a `notin` ftv_typ (nfT D (apT (bool_sub ps) T))).
    { intros Hin. apply Hn. apply (bs_ftv_in_T ps T a). exact (proj1 (nf_ftv_sub D) _ a Hin). }
    fsetdec.
  - rewrite apR_Maybe, nfR_maybe. destruct HR as [HP [HT HR]]. destruct PR as [PP [PT PR]].
    destruct Ht as [Hn Ht]. cbn [ldtop] in Hl. destruct Hl as [Hl Hl'].
    assert (Hi' : incl (occ_pres a R) ps).
    { intros p Hp. apply Hi. destruct P; cbn [occ_pres]; try exact Hp. apply in_or_app. right. exact Hp. }
    pose proof (IH HR PR Ht Hl' Hi') as IH'.
    destruct (is_abs (apT (bool_sub ps) P) && rlacksD D l (nfR D (apR (bool_sub ps) R))) eqn:Ec.
    + exact IH'.
    + cbn [ftv_row].
      assert (HaP : a `notin` ftv_typ (nfT D (apT (bool_sub ps) P))).
      { intros Hin. pose proof (bs_ftv_in_T ps P a (proj1 (nf_ftv_sub D) _ a Hin)) as Hin'.
        destruct (presA_shape Sg P HP PP) as [->|[->|[v [-> Hv]]]]; simpl in Hin';
          try (exfalso; fsetdec).
        apply AtomSetFacts.singleton_iff in Hin'. subst v.
        destruct Hv as [Hv|Hv]; [ exact (Hu Hv) | exact (Hb Hv) ]. }
      assert (HaT : a `notin` ftv_typ T).
      { destruct Hn as [Hn|(p & Hp & Hbp)]; [ exact Hn | ].
        intros Hin. subst P. cbn [occ_pres] in Hi.
        assert (Hpi : In p ps).
        { apply Hi. apply in_or_app. left. apply AtomSetFacts.mem_iff in Hin. rewrite Hin. left. reflexivity. }
        assert (Hab : is_abs (apT (bool_sub ps) (typ_Var p)) = true).
        { change (is_abs (sT (bool_sub ps) p) = true). rewrite (bool_sub_in ps p Hpi). reflexivity. }
        assert (Hlk : rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
        { rewrite nf_rlacksD. exact (rlacksD_bs D ps l R (Hl Hin)). }
        rewrite Hab, Hlk in Ec. discriminate Ec. }
      assert (HaT' : a `notin` ftv_typ (nfT D (apT (bool_sub ps) T))).
      { intros Hin. apply HaT. apply (bs_ftv_in_T ps T a). exact (proj1 (nf_ftv_sub D) _ a Hin). }
      fsetdec.
Qed.

(* ---- the normalizing route ---- *)

Lemma pkg_bind_propE2 : forall (D : denv) Sg a R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> topabs Sg a R -> ldtop D a R -> a `in` ftv_row R ->
  nar (nfR D (apR (bool_sub (occ_pres a R)) R)) = true ->
  teqD DT (sT Sg a) (apT Sg (typ_Record R)) ->
  exists s D' n' S2, bind_propD D a (typ_Record R) n = Some (s, D', n') /\ PkgD DT Sg n s D' n' S2.
Proof.
  intros D Sg a R n Hd Hs Hk Ha HR AR PR FR Htop Hld Hin Hna Heq.
  set (ps := occ_pres a R) in *.
  assert (Hps : forall p, In p ps -> sT Sg p = typ_Bool) by exact (occ_pres_bool Sg a R Htop).
  assert (Hne : sT Sg a <> typ_Unit /\ sT Sg a <> typ_Bool).
  { split; intros Hu; rewrite Hu in Heq; pose proof (teqD_thead _ _ _ Heq) as Hh;
      unfold apT in Hh; cbn [ap_typ thead_tag] in Hh; discriminate Hh. }
  assert (Hnai : ~ In a ps) by (intros H; exact (proj2 Hne (Hps a H))).
  assert (Hchk : forallb (fun p => sat_b D (D p) typ_Bool) ps = true).
  { apply forallb_forall. intros p Hp. apply sat_b_iff.
    pose proof (proj1 Hk p) as H. rewrite (Hps p Hp) in H. exact H. }
  destruct (bool_sub_agree Sg ps Hps) as [A0t A0r].
  assert (Hu1 := bool_sub_T_cases ps). assert (Hu2 := bool_sub_R ps).
  assert (Hpfs : forall x, pf (sT (bool_sub ps) x))
    by (intros x; destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I).
  set (R1 := apR (bool_sub ps) R).
  assert (HR1 : prf R1)
    by exact (proj2 (pf_ap (bool_sub ps)) R HR (fun x _ => Hpfs x) (fun q _ => ltac:(rewrite Hu2; exact I))).
  assert (AR1 : atR n R1).
  { split; [ intros x Hx; exact (proj1 AR x (bs_ftv_in _ Hu1 Hu2 R x Hx))
           | intros q Hq; exact (proj2 AR q (bs_frv_in _ Hu1 Hu2 R q Hq)) ]. }
  assert (PR1 : psAr Sg R1).
  { refine (proj2 (psA_pull Sg Sg (bool_sub ps)) R HR PR _ _).
    - intros x _. rewrite <- (A0t x). refine (conj (teq_refl _) _).
      destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    - intros q _. rewrite Hu2. exact I. }
  assert (FR1 : afr DT Sg R1).
  { refine (proj2 (af_pull DT Sg Sg (bool_sub ps)) R HR FR _ _).
    - intros x _. rewrite <- (A0t x). refine (conj (teq_refl _) _).
      destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    - intros q _. rewrite <- (A0r q). refine (conj (req_refl _) _). rewrite Hu2. exact I. }
  set (R2 := nfR D R1).
  assert (HR2 : prf R2) by exact (proj2 (pf_nf D) R1 HR1).
  assert (AR2 : atR n R2).
  { split; [ intros x Hx; exact (proj1 AR1 x (proj2 (nf_ftv_sub D) R1 x Hx))
           | intros q Hq; exact (proj2 AR1 q (proj2 (nf_frv_sub D) R1 q Hq)) ]. }
  assert (PR2 : psAr Sg R2) by exact (proj2 (psA_nf D Sg) R1 HR1 PR1).
  assert (FR2 : afr DT Sg R2) by exact (proj2 (af_nf D Sg (proj2 Hk)) R1 HR1 PR1 FR1).
  assert (Hocc2 : a `notin` ftv_typ (typ_Record R2))
    by exact (nf_noa D Sg a ps (proj1 Hne) (proj2 Hne) R HR PR Htop Hld (incl_refl _)).
  assert (Heq2 : teqD DT (sT Sg a) (apT Sg (typ_Record R2))).
  { eapply teqD_trans; [ exact Heq | ].
    unfold apT. cbn [ap_typ]. apply teqD_Record_reqD. change (reqD DT (apR Sg R) (apR Sg R2)).
    assert (Hag : apR Sg R1 = apR Sg R)
      by exact (proj2 (ap_agree Sg Sg (bool_sub ps)) R (fun x _ => A0t x) (fun q _ => A0r q)).
    rewrite <- Hag. exact (reqD_sym _ _ _ (proj2 (nf_ap_teqD (D) Sg (proj2 Hk)) R1)). }
  destruct (pkg_bind_propE DT D Sg a (typ_Record R2) n Hd Hs Hk Ha HR2 AR2 PR2 FR2 Hna
              (fun v => ltac:(discriminate)) Hocc2 Heq2)
    as (s & D' & n' & S2 & E & Pk).
  assert (Hoc : occT a (typ_Record R) = true).
  { unfold occT. apply AtomSetFacts.mem_iff in Hin. cbn [ftv_typ]. rewrite Hin. reflexivity. }
  assert (H0 : bind_prop0 D a (typ_Record R) n = None) by (unfold bind_prop0; rewrite Hoc; reflexivity).
  assert (H1 : bind_prop D a (typ_Record R) n = None) by (unfold bind_prop; rewrite H0, Hoc; reflexivity).
  exists (scomp s (bool_sub ps)), D', n', S2. split.
  - unfold bind_propD. rewrite H1. unfold bind_prop_nf. fold ps.
    destruct (in_dec Atom.eq_dec a ps) as [Hc|_]; [ contradiction | ]. rewrite Hchk.
    change (nfT D (apT (bool_sub ps) (typ_Record R))) with (typ_Record R2).
    rewrite E. reflexivity.
  - assert (P1 : PkgD DT Sg n (bool_sub ps) D n Sg).
    { refine (conj (le_n n) (conj Hd (conj (DsrtA_DrowW _ _ Hs) (conj Hk (conj _ (conj _ (Cov_refl Sg))))))).
      - intros x Hx. refine (conj (Hpfs x) (conj _ (conj _ _))).
        + destruct (Hu1 x) as [Ex|Ex]; rewrite Ex.
          * exact (atT_V DT n x Hx).
          * exact (atT_scalar n typ_Bool (fun y => ltac:(simpl; fsetdec)) (fun y => ltac:(simpl; fsetdec))).
        + destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
        + rewrite <- (A0t x). apply teqD_refl.
      - intros q Hq. rewrite Hu2. refine (conj I (conj (atR_V DT n q Hq) (conj I _))).
        exact (reqD_refl _ _). }
    refine (PkgD_comp DT Sg n (bool_sub ps) D n Sg s D' n' S2 P1 Pk _ _).
    + intros x _. destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    + intros q _. rewrite Hu2. exact I.
Qed.

End Normal.
