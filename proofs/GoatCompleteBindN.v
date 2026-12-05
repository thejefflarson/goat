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
Require Import Goat.GoatCompletePkgE.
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
  - intros w B IH [HB Sp]. exact (conj (IH HB) (spn_nf D B w 0 Sp)).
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
  - intros w B IH [HB _] PB. exact (IH HB PB).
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
  - intros w B IH. unfold apT in *. cbn [nfT ap_typ]. apply teqD_Grp. exact IH.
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
  - intros w A IH [HA _] PA FA. exact (IH HA PA FA).
  - intros l T IHT R IHR [HT HR] [PT PR] [FT FR]. exact (conj (IHT HT PT FT) (IHR HR PR FR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] [FP [FT FR]]. rewrite nfR_maybe.
    destruct (is_abs P && rlacksD D l (nfR D R)); [ exact (IHR HR PR FR) | ].
    cbn [afr]. rewrite (nfT_pres D Sg P HP PP).
    refine (conj _ (conj (IHT HT PT FT) (IHR HR PR FR))). intros Ha.
    refine (sat_teqD DT k_Eq (apT Sg T) (apT Sg (nfT D T)) _ (FP Ha)).
    apply teqD_sym. exact (proj1 (nf_ap_teqD D Sg Hr) T).
Qed.

(* ---- what the cuts leave in the normal form ---- *)

Lemma occ_ex_row_unit : forall a l T R,
  occ_ex_row a (row_Maybe l typ_Unit T R) = occ_ex a T || occ_ex_row a R.
Proof. reflexivity. Qed.

Lemma occ_ex_row_bool : forall a l T R,
  occ_ex_row a (row_Maybe l typ_Bool T R) = occ_ex_row a R.
Proof. reflexivity. Qed.

Lemma occ_ex_row_var : forall a l v T R,
  occ_ex_row a (row_Maybe l (typ_Var v) T R) = occ_ex_row a R.
Proof. reflexivity. Qed.

Lemma occ_pres_row_unit : forall a l T R,
  occ_pres_row a (row_Maybe l typ_Unit T R) = occ_pres a T ++ occ_pres_row a R.
Proof. reflexivity. Qed.

Lemma occ_pres_row_bool : forall a l T R,
  occ_pres_row a (row_Maybe l typ_Bool T R) = occ_pres_row a R.
Proof. reflexivity. Qed.

Lemma occ_pres_row_var : forall a l v T R,
  occ_pres_row a (row_Maybe l (typ_Var v) T R) =
    (if occ_ex a T then v :: nil else occ_pres a T) ++ occ_pres_row a R.
Proof. reflexivity. Qed.

(* A presence of the fragment that [Sg] makes [Unit] or [Bool] is [Unit], [Bool], or a
   variable: the one [ps] sends to [Bool] (and [Sg] does), or one it leaves alone. *)
Lemma pres_bs : forall Sg ps P, (forall p, In p ps -> sT Sg p = typ_Bool) -> pf P ->
  (apT Sg P = typ_Unit \/ apT Sg P = typ_Bool) ->
  P = typ_Unit \/ P = typ_Bool \/
  (exists v, P = typ_Var v /\ In v ps /\ sT Sg v = typ_Bool /\ apT (bool_sub ps) P = typ_Bool) \/
  (exists v, P = typ_Var v /\ ~ In v ps /\ apT (bool_sub ps) P = typ_Var v /\
     (sT Sg v = typ_Unit \/ sT Sg v = typ_Bool)).
Proof.
  intros Sg ps P Hps HP E. destruct (presA_shape Sg P HP E) as [->|[->|[v [-> Hv]]]].
  - left. reflexivity.
  - right. left. reflexivity.
  - right. right. destruct (in_dec Atom.eq_dec v ps) as [Hi|Hi].
    + left. exists v. refine (conj eq_refl (conj Hi (conj (Hps v Hi) _))).
      exact (bool_sub_in ps v Hi).
    + right. exists v. refine (conj eq_refl (conj Hi (conj _ Hv))).
      exact (bool_sub_out ps v Hi).
Qed.

(* The variable [a] is out of the normal form of a type once the presence variables
   [ps] are [Bool], when every occurrence of [a] is behind an entry that [occ_pres] cuts
   ([occ_ex a T = false]) or behind an entry [Sg] makes absent: the cut entries are
   dropped, and the others never had it. *)
Lemma nf_noa : forall (D : denv) Sg a ps,
  sT Sg a <> typ_Unit -> sT Sg a <> typ_Bool -> (forall p, In p ps -> sT Sg p = typ_Bool) ->
  (forall T, pf T -> psA Sg T -> ldT D Sg T -> occ_ex a T = false -> incl (occ_pres a T) ps ->
     a `notin` ftv_typ (nfT D (apT (bool_sub ps) T))) /\
  (forall R, prf R -> psAr Sg R -> ldR D Sg R -> occ_ex_row a R = false ->
     incl (occ_pres_row a R) ps -> a `notin` ftv_row (nfR D (apR (bool_sub ps) R))).
Proof.
  intros D Sg a ps Hu Hb Hps. apply typ_row_mutind.
  1-5: intros _ _ _ _ _; unfold apT; cbn [ap_typ nfT ftv_typ]; fsetdec.
  - (* arrow *)
    intros A IHA B IHB [HA HB] [PA PB] [LA LB] Hex Hi.
    cbn [occ_ex] in Hex. apply Bool.orb_false_iff in Hex as [EA EB].
    change (apT (bool_sub ps) (typ_Arrow A B)) with (typ_Arrow (apT (bool_sub ps) A) (apT (bool_sub ps) B)).
    cbn [nfT ftv_typ].
    assert (HiA : incl (occ_pres a A) ps) by (intros p Hp; apply Hi; cbn [occ_pres]; apply in_or_app; left; exact Hp).
    assert (HiB : incl (occ_pres a B) ps) by (intros p Hp; apply Hi; cbn [occ_pres]; apply in_or_app; right; exact Hp).
    pose proof (IHA HA PA LA EA HiA). pose proof (IHB HB PB LB EB HiB). fsetdec.
  - (* record *)
    intros R IH HR PR LR Hex Hi.
    change (apT (bool_sub ps) (typ_Record R)) with (typ_Record (apR (bool_sub ps) R)).
    cbn [nfT ftv_typ]. exact (IH HR PR LR Hex Hi).
  - (* variable *)
    intros b _ _ _ Hex _. cbn [occ_ex ftv_typ] in Hex. apply AtomSetFacts.not_mem_iff in Hex.
    change (apT (bool_sub ps) (typ_Var b)) with (sT (bool_sub ps) b).
    destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E; cbn [nfT ftv_typ]; fsetdec.
  - intros i [].
  - intros B IH [].
  - (* group: the contents are not normalized, and no variable of them is [a] *)
    intros w B IH [HB _] PB _ Hex _. cbn [occ_ex ftv_typ] in Hex. apply AtomSetFacts.not_mem_iff in Hex.
    change (apT (bool_sub ps) (typ_Grp w B)) with (typ_Grp w (apT (bool_sub ps) B)).
    cbn [nfT ftv_typ]. intros Hin. apply Hex.
    exact (bs_ftv_in_T ps B a (proj1 (nf_ftv_sub D) _ a Hin)).
  - intros _ _ _ _ _. cbn [apR ap_row nfR ftv_row]. fsetdec.
  - intros r _ _ _ _ _. change (apR (bool_sub ps) (row_Var r)) with (sR (bool_sub ps) r).
    rewrite bool_sub_R. cbn [nfR ftv_row]. fsetdec.
  - (* a field that is present *)
    intros l T IHT R IHR [HT HR] [PT PR] [LT LR] Hex Hi.
    cbn [occ_ex_row] in Hex. apply Bool.orb_false_iff in Hex as [ET ER].
    rewrite apR_Ext, nfR_ext. cbn [ftv_row].
    assert (HiT : incl (occ_pres a T) ps) by (intros p Hp; apply Hi; cbn [occ_pres_row]; apply in_or_app; left; exact Hp).
    assert (HiR : incl (occ_pres_row a R) ps) by (intros p Hp; apply Hi; cbn [occ_pres_row]; apply in_or_app; right; exact Hp).
    pose proof (IHT HT PT LT ET HiT). pose proof (IHR HR PR LR ER HiR). fsetdec.
  - (* an entry with a presence *)
    intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] [LP [LT LR]] Hex Hi.
    rewrite apR_Maybe, nfR_maybe.
    assert (Hlk : is_abs (apT Sg P) = true -> rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
    { intros Ha. rewrite nf_rlacksD. exact (rlacksD_bs D ps l R (LP Ha)). }
    destruct (pres_bs Sg ps P Hps HP PP) as [->|[->|[(v & -> & Hvi & Hvb & Eb)|(v & -> & Hvi & Ev & Hv)]]].
    + (* Unit *)
      rewrite occ_ex_row_unit in Hex. apply Bool.orb_false_iff in Hex as [ET ER].
      rewrite occ_pres_row_unit in Hi.
      assert (HiT : incl (occ_pres a T) ps) by (intros p Hp; apply Hi; apply in_or_app; left; exact Hp).
      assert (HiR : incl (occ_pres_row a R) ps) by (intros p Hp; apply Hi; apply in_or_app; right; exact Hp).
      pose proof (IHT HT PT LT ET HiT) as FT. pose proof (IHR HR PR LR ER HiR) as FR.
      change (apT (bool_sub ps) typ_Unit) with typ_Unit. cbn [is_abs andb]. cbn [ftv_row nfT ftv_typ]. fsetdec.
    + (* Bool *)
      rewrite occ_ex_row_bool in Hex. rewrite occ_pres_row_bool in Hi.
      pose proof (IHR HR PR LR Hex Hi) as FR.
      change (apT (bool_sub ps) typ_Bool) with typ_Bool. rewrite (Hlk eq_refl). cbn [is_abs andb]. exact FR.
    + (* a variable [ps] sends to [Bool], whose entry is cut *)
      rewrite occ_ex_row_var in Hex.
      assert (ER : occ_ex_row a R = false) by exact Hex.
      assert (HiR : incl (occ_pres_row a R) ps) by (intros p Hp; apply Hi; rewrite occ_pres_row_var; apply in_or_app; right; exact Hp).
      pose proof (IHR HR PR LR ER HiR) as FR.
      assert (Hl : rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
      { apply Hlk. change (is_abs (sT Sg v) = true). rewrite Hvb. reflexivity. }
      rewrite Eb, Hl. cbn [is_abs andb]. exact FR.
    + (* a variable [ps] leaves alone *)
      rewrite occ_ex_row_var in Hex.
      assert (ER : occ_ex_row a R = false) by exact Hex.
      assert (HiR : incl (occ_pres_row a R) ps) by (intros p Hp; apply Hi; rewrite occ_pres_row_var; apply in_or_app; right; exact Hp).
      pose proof (IHR HR PR LR ER HiR) as FR.
      rewrite Ev. cbn [is_abs andb].
      destruct (occ_ex a T) eqn:Eex.
      * assert (Hvps : In v ps) by (apply Hi; rewrite occ_pres_row_var, Eex; left; reflexivity).
        exfalso. exact (Hvi Hvps).
      * assert (HiT : incl (occ_pres a T) ps) by (intros p Hp; apply Hi; rewrite occ_pres_row_var, Eex; apply in_or_app; left; exact Hp).
        pose proof (IHT HT PT LT eq_refl HiT) as FT.
        cbn [ftv_row nfT ftv_typ].
        assert (Hav : a `notin` singleton v).
        { intros Hin. apply AtomSetFacts.singleton_iff in Hin. subst v.
          destruct Hv as [Hv|Hv]; [ exact (Hu Hv) | exact (Hb Hv) ]. }
        fsetdec.
Qed.

(* ---- no entry is absent in the normal form ---- *)

(* The entries of a type are none of them absent under [Sg]: what the normal form cannot
   drop from the contents of a group. *)
Fixpoint noabsT (S : sub) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => noabsT S A /\ noabsT S B
  | typ_Record R => noabsR S R
  | typ_Grp _ A => noabsT S A
  | _ => True
  end
with noabsR (S : sub) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => noabsT S T /\ noabsR S R'
  | row_Maybe _ P T R' => is_abs (apT S P) = false /\ noabsT S T /\ noabsR S R'
  | _ => True
  end.

(* Every group of the type has contents none of whose entries [Sg] makes absent. *)
Fixpoint ngc (S : sub) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => ngc S A /\ ngc S B
  | typ_Record R => ngcR S R
  | typ_Grp _ A => noabsT S A
  | _ => True
  end
with ngcR (S : sub) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => ngc S T /\ ngcR S R'
  | row_Maybe _ _ T R' => ngc S T /\ ngcR S R'
  | _ => True
  end.

Lemma na_noabs : forall Sg ps, (forall p, In p ps -> sT Sg p = typ_Bool) ->
  (forall T, pf T -> psA Sg T -> noabsT Sg T -> na (apT (bool_sub ps) T) = true) /\
  (forall R, prf R -> psAr Sg R -> noabsR Sg R -> nar (apR (bool_sub ps) R) = true).
Proof.
  intros Sg ps Hps. apply typ_row_mutind.
  1-5: intros; reflexivity.
  - intros A IHA B IHB [HA HB] [PA PB] [NA NB].
    change (apT (bool_sub ps) (typ_Arrow A B)) with (typ_Arrow (apT (bool_sub ps) A) (apT (bool_sub ps) B)).
    cbn [na]. rewrite (IHA HA PA NA), (IHB HB PB NB). reflexivity.
  - intros R IH HR PR NR.
    change (apT (bool_sub ps) (typ_Record R)) with (typ_Record (apR (bool_sub ps) R)).
    cbn [na]. exact (IH HR PR NR).
  - intros b _ _ _. change (apT (bool_sub ps) (typ_Var b)) with (sT (bool_sub ps) b).
    destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E; reflexivity.
  - intros i [].
  - intros B IH [].
  - intros w B IH [HB _] PB NB.
    change (apT (bool_sub ps) (typ_Grp w B)) with (typ_Grp w (apT (bool_sub ps) B)).
    cbn [na]. exact (IH HB PB NB).
  - intros _ _ _. reflexivity.
  - intros r _ _ _. change (apR (bool_sub ps) (row_Var r)) with (sR (bool_sub ps) r).
    rewrite bool_sub_R. reflexivity.
  - intros l T IHT R IHR [HT HR] [PT PR] [NT NR].
    rewrite apR_Ext. cbn [nar]. rewrite (IHT HT PT NT), (IHR HR PR NR). reflexivity.
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] [NP [NT NR]].
    rewrite apR_Maybe. cbn [nar]. rewrite (IHT HT PT NT), (IHR HR PR NR).
    destruct (pres_bs Sg ps P Hps HP PP) as [->|[->|[(v & -> & Hvi & Hvb & Eb)|(v & -> & Hvi & Ev & Hv)]]].
    + reflexivity.
    + discriminate NP.
    + exfalso. change (apT Sg (typ_Var v)) with (sT Sg v) in NP. rewrite Hvb in NP. discriminate NP.
    + rewrite Ev. reflexivity.
Qed.

(* Once the presence variables [ps] are [Bool], the normal form of a type has no absent
   entry, when every entry [Sg] makes absent has a rest [D] says lacks its label ([ldT]),
   and no group's contents has one ([ngc]): [nfT] drops the first kind and does not
   reach the second. *)
Lemma na_nf : forall (D : denv) Sg ps, (forall p, In p ps -> sT Sg p = typ_Bool) ->
  (forall T, pf T -> psA Sg T -> ldT D Sg T -> ngc Sg T -> na (nfT D (apT (bool_sub ps) T)) = true) /\
  (forall R, prf R -> psAr Sg R -> ldR D Sg R -> ngcR Sg R ->
     nar (nfR D (apR (bool_sub ps) R)) = true).
Proof.
  intros D Sg ps Hps. apply typ_row_mutind.
  1-5: intros; reflexivity.
  - intros A IHA B IHB [HA HB] [PA PB] [LA LB] [GA GB].
    change (apT (bool_sub ps) (typ_Arrow A B)) with (typ_Arrow (apT (bool_sub ps) A) (apT (bool_sub ps) B)).
    cbn [nfT na]. rewrite (IHA HA PA LA GA), (IHB HB PB LB GB). reflexivity.
  - intros R IH HR PR LR GR.
    change (apT (bool_sub ps) (typ_Record R)) with (typ_Record (apR (bool_sub ps) R)).
    cbn [nfT na]. exact (IH HR PR LR GR).
  - intros b _ _ _ _. change (apT (bool_sub ps) (typ_Var b)) with (sT (bool_sub ps) b).
    destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E; reflexivity.
  - intros i [].
  - intros B IH [].
  - intros w B IH [HB _] PB _ NB.
    change (apT (bool_sub ps) (typ_Grp w B)) with (typ_Grp w (apT (bool_sub ps) B)).
    cbn [nfT na]. pose proof (proj1 (na_noabs Sg ps Hps) B HB PB NB) as Hn.
    rewrite (proj1 (GoatCompletePsAUnify.na_nf D) _ Hn). exact Hn.
  - intros _ _ _ _. reflexivity.
  - intros r _ _ _ _. change (apR (bool_sub ps) (row_Var r)) with (sR (bool_sub ps) r).
    rewrite bool_sub_R. reflexivity.
  - intros l T IHT R IHR [HT HR] [PT PR] [LT LR] [GT GR].
    rewrite apR_Ext, nfR_ext. cbn [nar]. rewrite (IHT HT PT LT GT), (IHR HR PR LR GR). reflexivity.
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] [LP [LT LR]] [GT GR].
    rewrite apR_Maybe, nfR_maybe.
    pose proof (IHR HR PR LR GR) as NR1. pose proof (IHT HT PT LT GT) as NT1.
    assert (Hlk : is_abs (apT Sg P) = true -> rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
    { intros Ha. rewrite nf_rlacksD. exact (rlacksD_bs D ps l R (LP Ha)). }
    destruct (pres_bs Sg ps P Hps HP PP) as [->|[->|[(v & -> & Hvi & Hvb & Eb)|(v & -> & Hvi & Ev & Hv)]]].
    + change (apT (bool_sub ps) typ_Unit) with typ_Unit. cbn [is_abs andb nar nfT na negb].
      rewrite NT1, NR1. reflexivity.
    + change (apT (bool_sub ps) typ_Bool) with typ_Bool. rewrite (Hlk eq_refl). exact NR1.
    + assert (Hl : rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
      { apply Hlk. change (is_abs (sT Sg v) = true). rewrite Hvb. reflexivity. }
      rewrite Eb, Hl. cbn [is_abs andb]. exact NR1.
    + rewrite Ev. cbn [is_abs andb nar nfT na negb]. rewrite NT1, NR1. reflexivity.
Qed.

(* The step that decides presence variables [Bool] changes nothing the old substitution
   did not already say. *)
Lemma PkgD_bs : forall (D : denv) Sg n ps,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> (forall p, In p ps -> sT Sg p = typ_Bool) ->
  PkgD DT Sg n (bool_sub ps) D n Sg.
Proof.
  intros D Sg n ps Hd Hs Hk Hps.
  destruct (bool_sub_agree Sg ps Hps) as [A0t A0r].
  assert (Hu1 := bool_sub_T_cases ps). assert (Hu2 := bool_sub_R ps).
  refine (conj (le_n n) (conj Hd (conj (DsrtA_DrowW _ _ Hs) (conj Hk (conj _ (conj _ (Cov_refl Sg))))))).
  - intros x Hx. refine (conj _ (conj _ (conj _ _))).
    + destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    + destruct (Hu1 x) as [Ex|Ex]; rewrite Ex.
      * exact (atT_V DT n x Hx).
      * exact (atT_scalar n typ_Bool (fun y => ltac:(simpl; fsetdec)) (fun y => ltac:(simpl; fsetdec))).
    + destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    + rewrite <- (A0t x). apply teqD_refl.
  - intros q Hq. rewrite Hu2. refine (conj I (conj (atR_V DT n q Hq) (conj I _))).
    exact (reqD_refl _ _).
Qed.

(* ---- the normalizing route ---- *)

(* The types [bind_prop_nf] reads: an arrow or a record. *)
Definition ra (T : typ) : Prop :=
  match T with typ_Record _ | typ_Arrow _ _ => True | _ => False end.

Lemma bind_prop_nf_ra : forall D a T n, ra T ->
  bind_prop_nf D a T n =
    if in_dec Atom.eq_dec a (occ_pres a T) then None
    else if forallb (fun p => sat_b D (D p) typ_Bool) (occ_pres a T) then
      match bind_prop D a (nfT D (apT (bool_sub (occ_pres a T)) T)) n with
      | Some (s, D', n') => Some (scomp s (bool_sub (occ_pres a T)), D', n')
      | None => None
      end
    else None.
Proof. intros D a T n H. destruct T; try contradiction; reflexivity. Qed.

(* A variable bound to a type it occurs in only behind entries [Sg] makes absent: [bind_prop]
   refuses, and [bind_prop_nf] decides the cut presence variables [Bool] ([occ_pres]),
   drops the entries ([nfT]) and binds.  The cut entries are the deepest that can go absent
   ([occ_ex a T = false]: nothing else holds [a]), they are absent under [Sg], and their
   rests lack their labels at [D] ([ldT]).  The group premise [ngc] is what the normal form
   cannot give: [nfT] does not enter the contents of a group. *)
Lemma pkg_bind_propE2 : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> ldT D Sg T -> ngc Sg T -> ra T ->
  occ_ex a T = false -> (forall p, In p (occ_pres a T) -> sT Sg p = typ_Bool) ->
  a `in` ftv_typ T -> teqD DT (sT Sg a) (apT Sg T) ->
  exists s D' n' S2, bind_propD D a T n = Some (s, D', n') /\ PkgD DT Sg n s D' n' S2.
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT FT LT GT HRA Hex Hps Hin Heq.
  set (ps := occ_pres a T) in *.
  assert (Hne : sT Sg a <> typ_Unit /\ sT Sg a <> typ_Bool).
  { split; intros Hu; rewrite Hu in Heq; pose proof (teqD_thead _ _ _ Heq) as Hh;
      destruct T; try contradiction; unfold apT in Hh; cbn [ap_typ thead_tag] in Hh; discriminate Hh. }
  assert (Hnai : ~ In a ps) by (intros H; exact (proj2 Hne (Hps a H))).
  assert (Hchk : forallb (fun p => sat_b D (D p) typ_Bool) ps = true).
  { apply forallb_forall. intros p Hp. apply sat_b_iff.
    pose proof (proj1 Hk p) as H. rewrite (Hps p Hp) in H. exact H. }
  destruct (bool_sub_agree Sg ps Hps) as [A0t A0r].
  assert (Hu1 := bool_sub_T_cases ps). assert (Hu2 := bool_sub_R ps).
  assert (Hpfs : forall x, pf (sT (bool_sub ps) x))
    by (intros x; destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I).
  set (T1 := apT (bool_sub ps) T).
  assert (HT1 : pf T1)
    by exact (proj1 (pf_ap (bool_sub ps)) T HT (fun x _ => Hpfs x) (fun q _ => ltac:(rewrite Hu2; exact I))).
  assert (AT1 : atT n T1).
  { split; [ intros x Hx; exact (proj1 AT x (bs_ftv_in_T ps T x Hx))
           | intros q Hq; exact (proj2 AT q (bs_frv_in_T ps T q Hq)) ]. }
  assert (PT1 : psA Sg T1).
  { refine (proj1 (psA_pull Sg Sg (bool_sub ps)) T HT PT _ _).
    - intros x _. rewrite <- (A0t x). refine (conj (teq_refl _) _).
      destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    - intros q _. rewrite Hu2. exact I. }
  assert (FT1 : af DT Sg T1).
  { refine (proj1 (af_pull DT Sg Sg (bool_sub ps)) T HT FT _ _).
    - intros x _. rewrite <- (A0t x). refine (conj (teq_refl _) _).
      destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    - intros q _. rewrite <- (A0r q). refine (conj (req_refl _) _). rewrite Hu2. exact I. }
  set (T2 := nfT D T1).
  assert (HT2 : pf T2) by exact (proj1 (pf_nf D) T1 HT1).
  assert (AT2 : atT n T2).
  { split; [ intros x Hx; exact (proj1 AT1 x (proj1 (nf_ftv_sub D) T1 x Hx))
           | intros q Hq; exact (proj2 AT1 q (proj1 (nf_frv_sub D) T1 q Hq)) ]. }
  assert (PT2 : psA Sg T2) by exact (proj1 (psA_nf D Sg) T1 HT1 PT1).
  assert (FT2 : af DT Sg T2) by exact (proj1 (af_nf D Sg (proj2 Hk)) T1 HT1 PT1 FT1).
  assert (Hna : na T2 = true) by exact (proj1 (na_nf D Sg ps Hps) T HT PT LT GT).
  assert (Hocc2 : a `notin` ftv_typ T2)
    by exact (proj1 (nf_noa D Sg a ps (proj1 Hne) (proj2 Hne) Hps) T HT PT LT Hex (incl_refl _)).
  assert (Hv : forall v, T2 <> typ_Var v).
  { intros v H. unfold T2, T1, apT in H. destruct T; try contradiction; discriminate H. }
  assert (Heq2 : teqD DT (sT Sg a) (apT Sg T2)).
  { eapply teqD_trans; [ exact Heq | ].
    assert (Hag : apT Sg T1 = apT Sg T)
      by exact (proj1 (ap_agree Sg Sg (bool_sub ps)) T (fun x _ => A0t x) (fun q _ => A0r q)).
    rewrite <- Hag. exact (teqD_sym _ _ _ (proj1 (nf_ap_teqD D Sg (proj2 Hk)) T1)). }
  destruct (pkg_bind_propE DT D Sg a T2 n Hd Hs Hk Ha HT2 AT2 PT2 FT2 Hna Hv Hocc2 Heq2)
    as (s & D' & n' & S2 & E & Pk).
  assert (Hoc : occT a T = true).
  { unfold occT. apply AtomSetFacts.mem_iff in Hin. rewrite Hin. reflexivity. }
  assert (H0 : bind_prop0 D a T n = None) by (unfold bind_prop0; rewrite Hoc; reflexivity).
  assert (H1 : bind_prop D a T n = None) by (unfold bind_prop; rewrite H0, Hoc; reflexivity).
  exists (scomp s (bool_sub ps)), D', n', S2. split.
  - unfold bind_propD. rewrite H1, (bind_prop_nf_ra D a T n HRA).
    destruct (in_dec Atom.eq_dec a (occ_pres a T)) as [Hc|_]; [ contradiction | ].
    fold ps. rewrite Hchk. change (nfT D (apT (bool_sub ps) T)) with T2. rewrite E. reflexivity.
  - refine (PkgD_comp DT Sg n (bool_sub ps) D n Sg s D' n' S2 (PkgD_bs D Sg n ps Hd Hs Hk Hps) Pk _ _).
    + intros x _. destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I.
    + intros q _. rewrite Hu2. exact I.
Qed.

(* ---- a row variable that is the tail of its own row ---- *)

(* [R] is a spine of entries, each for a label the kind of [r] lacks, ending in [r]. *)
Fixpoint spine_lacks (D : denv) (r : atom) (R : row) {struct R} : Prop :=
  match R with
  | row_Var q => q = r
  | row_Maybe l _ _ R' => rk_lacks (drk D r) l = true /\ spine_lacks D r R'
  | row_Ext l _ R' => rk_lacks (drk D r) l = true /\ spine_lacks D r R'
  | row_Empty => False
  end.

Fixpoint allabs (Sg : sub) (R : row) {struct R} : bool :=
  match R with
  | row_Var _ => true
  | row_Maybe _ P _ R' => is_abs (apT Sg P) && allabs Sg R'
  | _ => false
  end.

Lemma spine_tail : forall D r R, spine_lacks D r R -> row_tail R = Some r.
Proof.
  intros D r R. induction R as [ | q | l T R IH | l P T R IH ]; cbn [spine_lacks row_tail]; intros H;
    try contradiction.
  - rewrite H. reflexivity.
  - exact (IH (proj2 H)).
  - exact (IH (proj2 H)).
Qed.

Lemma spine_por : forall S D r R, spine_lacks D r R -> por S (fun _ => False) (eq r) R.
Proof.
  intros S D r R. induction R as [ | q | l T R IH | l P T R IH ]; cbn [spine_lacks por]; intros H;
    try contradiction.
  - exact (eq_sym H).
  - right. exact (IH (proj2 H)).
  - right. exact (IH (proj2 H)).
Qed.

Lemma spine_pos : forall Sg D r R, spine_lacks D r R -> allabs Sg R = false ->
  pos Sg (fun _ => False) (eq r) R.
Proof.
  intros Sg D r R. induction R as [ | q | l T R IH | l P T R IH ]; cbn [spine_lacks]; intros Hs Ha;
    try contradiction.
  - cbn in Ha. discriminate Ha.
  - cbn [pos]. right. exact (spine_por Sg D r R (proj2 Hs)).
  - cbn [pos allabs] in *. destruct (is_abs (apT Sg P)) eqn:Eab.
    + right. exact (IH (proj2 Hs) Ha).
    + left. exact (conj eq_refl (or_intror (spine_por Sg D r R (proj2 Hs)))).
Qed.

(* A row variable the unifier makes equal to its own row, and that is the tail of the
   row, sees only entries it makes absent. *)
Lemma spine_allabs : forall Sg D r R, spine_lacks D r R -> reqD DT (sR Sg r) (apR Sg R) ->
  allabs Sg R = true.
Proof.
  intros Sg D r R Hs Hreq. destruct (allabs Sg R) eqn:E; [ reflexivity | exfalso ].
  exact (bind_row_occ Sg DT r R Hreq (fun _ => spine_pos Sg D r R Hs E)
           (row_tail_in R r (spine_tail D r R Hs))).
Qed.

Lemma spine_nf : forall (D : denv) Sg r ps,
  forall R, prf R -> psAr Sg R -> spine_lacks D r R -> allabs Sg R = true ->
  incl (abs_vars (drk D r) R) ps -> nfR D (apR (bool_sub ps) R) = row_Var r.
Proof.
  intros D Sg r ps R. induction R as [ | q | l T R IH | l P T R IH ]; intros HR PR Hs Ha Hi;
    try contradiction.
  - change (apR (bool_sub ps) (row_Var q)) with (sR (bool_sub ps) q). rewrite bool_sub_R.
    cbn [nfR]. cbn [spine_lacks] in Hs. rewrite Hs. reflexivity.
  - cbn in Ha. discriminate Ha.
  - cbn [spine_lacks] in Hs. destruct Hs as [Hlk Hs]. cbn [allabs] in Ha.
    apply Bool.andb_true_iff in Ha as [Hab Ha]. destruct HR as [HP [HT HR]]. destruct PR as [PP [PT PR]].
    assert (Hi' : incl (abs_vars (drk D r) R) ps).
    { intros p Hp. apply Hi. destruct P; cbn [abs_vars]; try exact Hp.
      destruct (rk_lacks (drk D r) l); [ right; exact Hp | exact Hp ]. }
    rewrite apR_Maybe, nfR_maybe, (IH HR PR Hs Ha Hi'). cbn [rlacksD]. rewrite Hlk.
    assert (Habs : is_abs (apT (bool_sub ps) P) = true).
    { destruct (presA_shape Sg P HP PP) as [->|[->|[v [-> Hv]]]].
      - unfold apT in Hab. cbn in Hab. discriminate Hab.
      - reflexivity.
      - assert (Hvi : In v ps).
        { apply Hi. cbn [abs_vars]. rewrite Hlk. left. reflexivity. }
        change (is_abs (sT (bool_sub ps) v) = true). rewrite (bool_sub_in ps v Hvi). reflexivity. }
    rewrite Habs. reflexivity.
Qed.

Lemma row0_tail_none : forall D r R n, row_tail R = Some r -> bind_row0 D r R n = None.
Proof.
  intros D r R n Ht. unfold bind_row0. cbv zeta.
  destruct (forallb (fun p => sat_b D (D p) typ_Bool) (abs_vars (drk D r) R)); [ | reflexivity ].
  assert (Ht' : forall ps R', row_tail R' = Some r -> row_tail (apR (bool_sub ps) R') = Some r).
  { intros ps R'. induction R' as [ | q | l T R'' IH | l P T R'' IH ]; cbn [row_tail]; intros H;
      try discriminate.
    - change (apR (bool_sub ps) (row_Var q)) with (sR (bool_sub ps) q). rewrite bool_sub_R. exact H.
    - rewrite apR_Ext. cbn [row_tail]. exact (IH H).
    - rewrite apR_Maybe. cbn [row_tail]. exact (IH H). }
  assert (Hocc : occR r (apR (bool_sub (abs_vars (drk D r) R)) R) = true).
  { unfold occR. apply Bool.orb_true_iff. left. apply AtomSetFacts.mem_iff.
    exact (row_tail_in _ _ (Ht' _ R Ht)). }
  rewrite Hocc. reflexivity.
Qed.

Lemma bind_row_tail_none : forall D r R n, row_tail R = Some r -> bind_row D r R n = None.
Proof.
  intros D r R n Ht. unfold bind_row. rewrite (row0_tail_none D r R n Ht).
  destruct (forced_row (rk_sort (drk D r)) R) as [|p0 ps0]; [ reflexivity | ].
  destruct (forallb (fun p => sat_b D (D p) typ_Bool) (p0 :: ps0)); [ | reflexivity ].
  assert (Ht' : row_tail (apR (bool_sub (p0 :: ps0)) R) = Some r).
  { clear -Ht. induction R as [ | q | l T R' IH | l P T R' IH ]; cbn [row_tail] in Ht |- *; try discriminate.
    - change (apR (bool_sub (p0 :: ps0)) (row_Var q)) with (sR (bool_sub (p0 :: ps0)) q). rewrite bool_sub_R. exact Ht.
    - rewrite apR_Ext. cbn [row_tail]. exact (IH Ht).
    - rewrite apR_Maybe. cbn [row_tail]. exact (IH Ht). }
  rewrite (row0_tail_none D r _ n Ht'). reflexivity.
Qed.

(* A row variable bound to a row it is the tail of, behind entries for labels its kind
   lacks that the old substitution makes absent: [bind_row] refuses, and [bind_row_nf]
   decides the presence variables [Bool], after which the entries are no part of the row
   and the row is the variable itself. *)
Lemma pkg_bind_rowE2 : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> prf R -> psAr Sg R -> spine_lacks D r R ->
  reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_rowD D r R n = Some (s, D', n') /\ PkgD DT Sg n s D' n' S2.
Proof.
  intros D Sg r R n Hd Hs Hk HR PR Hsp Hreq.
  set (ps := abs_vars (drk D r) R).
  assert (HLK : LK DT (drk D r) (apR Sg R)).
  { apply LK_rkok. exact (rkok_reqD DT _ _ _ Hreq (proj2 Hk r)). }
  assert (Hps : forall p, In p ps -> sT Sg p = typ_Bool) by exact (abs_vars_bool DT _ Sg R HLK).
  assert (Hchk : forallb (fun p => sat_b D (D p) typ_Bool) ps = true).
  { apply forallb_forall. intros p Hp. apply sat_b_iff.
    pose proof (proj1 Hk p) as H. rewrite (Hps p Hp) in H. exact H. }
  pose proof (spine_nf D Sg r ps R HR PR Hsp (spine_allabs Sg D r R Hsp Hreq) (incl_refl _)) as Hnf.
  exists (bool_sub ps), D, n, Sg. split.
  - unfold bind_rowD. rewrite (bind_row_tail_none D r R n (spine_tail D r R Hsp)).
    unfold bind_row_nf. fold ps. rewrite Hchk, Hnf.
    destruct (Atom.eq_dec r r) as [_|Hn]; [ reflexivity | exfalso; apply Hn; reflexivity ].
  - exact (PkgD_bs D Sg n ps Hd Hs Hk Hps).
Qed.

End Normal.
