(* Completeness of algorithm W, stage 7.8di: the bind leaves that cut, concluded at a
   re-choice (docs/design/phase7-proof-plan.md, slice (1) of 7.8dh's migration).

   A leaf that cuts sends every presence atom of its cut set [ps] to [Bool].  The old
   leaves ([pkg_bind_propE2], [pkg_bind_rowE3], [pkg_bind_rowE2E]) ask that the derivation
   read each of them [Bool] already.  Here a cut atom may also be read [Unit], provided it
   is hidden: it occurs only inside the field of an entry whose presence is literally
   [Bool] or one of [ps] ([HidT]).  Those entries are the ones [lack_pres] skips and [nfT]
   drops, so W's answer does not depend on what sits in their fields, and the outermost of
   them is read absent with a rest [D] says lacks its label ([ldT]).

   The leaves keep the full [ldT] of their inputs at [Sg] and conclude at the re-choice
   [reB Sg ps], which reads every atom of [ps] [Bool]: the step is proved at [Sg] up to the
   normal form, which no longer holds an atom of [ps], and the normal form reads alike at
   [Sg] and at the re-choice.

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
Require Goat.GoatSubst.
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
Require Import Goat.GoatCompleteAfE.
Require Import Goat.GoatCompleteBindE.
Require Import Goat.GoatCompleteBindN.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* ---- hidden atoms ---- *)

(* A presence that a cut takes away: literally [Bool], or a variable of [ps]. *)
Definition cob (ps : list atom) (P : typ) : Prop :=
  P = typ_Bool \/ exists p, P = typ_Var p /\ In p ps.

Lemma cob_cases : forall ps P,
  P = typ_Bool \/ (exists v, P = typ_Var v /\ In v ps) \/ ~ cob ps P.
Proof.
  intros ps P. destruct P as [ | | | | | A B | R | v | i | B | w A ];
    try (right; right; intros [C|(p & C & _)]; discriminate C).
  - left. reflexivity.
  - destruct (in_dec Atom.eq_dec v ps) as [Hi|Hi].
    + right. left. exists v. exact (conj eq_refl Hi).
    + right. right. intros [C|(p & C & Hp)]; [ discriminate C | injection C as <-; exact (Hi Hp) ].
Qed.

Fixpoint HidT (ps : list atom) (x : atom) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Arrow A B => HidT ps x A /\ HidT ps x B
  | typ_Record R => HidR ps x R
  | typ_Grp _ A => HidT ps x A
  | _ => x `notin` ftv_typ T
  end
with HidR (ps : list atom) (x : atom) (R : row) {struct R} : Prop :=
  match R with
  | row_Ext _ T R' => HidT ps x T /\ HidR ps x R'
  | row_Maybe _ P T R' => x `notin` ftv_typ P /\ (~ cob ps P -> HidT ps x T) /\ HidR ps x R'
  | _ => True
  end.

(* The leaves' cut premise: every cut atom is read [Bool], or read [Unit] and hidden. *)
Definition CutRe (Sg : sub) (ps : list atom) (T : typ) : Prop :=
  forall p, In p ps -> sT Sg p = typ_Bool \/ (sT Sg p = typ_Unit /\ HidT ps p T).

Definition CutReR (Sg : sub) (ps : list atom) (R : row) : Prop :=
  forall p, In p ps -> sT Sg p = typ_Bool \/ (sT Sg p = typ_Unit /\ HidR ps p R).

Section Inv.

Variable Sg : sub.
Variable ps : list atom.

Lemma CutRe_arrow : forall A B, CutRe Sg ps (typ_Arrow A B) -> CutRe Sg ps A /\ CutRe Sg ps B.
Proof.
  intros A B H. split; intros p Hp; destruct (H p Hp) as [E|[E [HA HB]]];
    solve [ left; exact E | right; split; assumption ].
Qed.

Lemma CutReR_ext : forall l T R, CutReR Sg ps (row_Ext l T R) -> CutRe Sg ps T /\ CutReR Sg ps R.
Proof.
  intros l T R H. split; intros p Hp; destruct (H p Hp) as [E|[E [HT HR]]];
    solve [ left; exact E | right; split; assumption ].
Qed.

Lemma CutReR_maybe : forall l P T R, CutReR Sg ps (row_Maybe l P T R) ->
  (forall v, P = typ_Var v -> In v ps -> sT Sg v = typ_Bool) /\
  (~ cob ps P -> CutRe Sg ps T) /\ CutReR Sg ps R.
Proof.
  intros l P T R H. refine (conj _ (conj _ _)).
  - intros v -> Hv. destruct (H v Hv) as [E|[_ [C _]]]; [ exact E | ].
    exfalso. apply C. cbn [ftv_typ]. fsetdec.
  - intros Hc p Hp. destruct (H p Hp) as [E|[E (_ & HT & _)]]; [ left; exact E | right; exact (conj E (HT Hc)) ].
  - intros p Hp. destruct (H p Hp) as [E|[E (_ & _ & HR)]]; [ left; exact E | right; exact (conj E HR) ].
Qed.

Lemma CutRe_var : forall b, CutRe Sg ps (typ_Var b) -> In b ps -> sT Sg b = typ_Bool.
Proof.
  intros b H Hb. destruct (H b Hb) as [E|[_ C]]; [ exact E | ].
  exfalso. apply C. cbn [ftv_typ]. fsetdec.
Qed.

(* The presence form of [CutReR_maybe]'s first conjunct, as [pres_bs] takes it. *)
Lemma pres_bs_re : forall P, (forall v, P = typ_Var v -> In v ps -> sT Sg v = typ_Bool) -> pf P ->
  (apT Sg P = typ_Unit \/ apT Sg P = typ_Bool) ->
  P = typ_Unit \/ P = typ_Bool \/
  (exists v, P = typ_Var v /\ In v ps /\ sT Sg v = typ_Bool /\ apT (bool_sub ps) P = typ_Bool) \/
  (exists v, P = typ_Var v /\ ~ In v ps /\ apT (bool_sub ps) P = typ_Var v /\
     (sT Sg v = typ_Unit \/ sT Sg v = typ_Bool)).
Proof.
  intros P Hps HP E. destruct (presA_shape Sg P HP E) as [->|[->|[v [-> Hv]]]].
  - left. reflexivity.
  - right. left. reflexivity.
  - right. right. destruct (in_dec Atom.eq_dec v ps) as [Hi|Hi].
    + left. exists v. refine (conj eq_refl (conj Hi (conj (Hps v eq_refl Hi) _))).
      exact (bool_sub_in ps v Hi).
    + right. exists v. refine (conj eq_refl (conj Hi (conj _ Hv))).
      exact (bool_sub_out ps v Hi).
Qed.

Lemma not_cob_var : forall v, ~ In v ps -> ~ cob ps (typ_Var v).
Proof. intros v Hv [C|(p & C & Hp)]; [ discriminate C | injection C as <-; exact (Hv Hp) ]. Qed.

Lemma not_cob_unit : ~ cob ps typ_Unit.
Proof. intros [C|(p & C & _)]; discriminate C. Qed.

End Inv.

(* ---- the re-choice ---- *)

Definition reB (Sg : sub) (ps : list atom) : sub :=
  Sub (fun x => if in_dec Atom.eq_dec x ps then typ_Bool else sT Sg x) (sR Sg).

Lemma reB_in : forall Sg ps x, In x ps -> sT (reB Sg ps) x = typ_Bool.
Proof. intros Sg ps x H. cbn [reB sT]. destruct (in_dec Atom.eq_dec x ps); [ reflexivity | contradiction ]. Qed.

Lemma reB_out : forall Sg ps x, ~ In x ps -> sT (reB Sg ps) x = sT Sg x.
Proof. intros Sg ps x H. cbn [reB sT]. destruct (in_dec Atom.eq_dec x ps); [ contradiction | reflexivity ]. Qed.

Lemma reB_KR : forall (D DT : denv) Sg ps, KR D DT Sg ->
  (forall p, In p ps -> sT Sg p = typ_Unit \/ sT Sg p = typ_Bool) -> KR D DT (reB Sg ps).
Proof.
  intros D DT Sg ps [Hk Hr] Hu. split; [ | exact Hr ].
  intros a. cbn [reB sT]. destruct (in_dec Atom.eq_dec a ps) as [Hi|Hi]; [ | exact (Hk a) ].
  pose proof (Hk a) as H. destruct (Hu a Hi) as [E|E]; rewrite E in H; exact H.
Qed.

Lemma reB_DsrtA : forall (D : denv) Sg ps, DsrtA D Sg -> DsrtA D (reB Sg ps).
Proof.
  intros D Sg ps [Hd Hn]. refine (conj Hd _). intros y Hq R E. cbn [reB sT] in E.
  destruct (in_dec Atom.eq_dec y ps); [ discriminate E | exact (Hn y Hq R E) ].
Qed.

(* What reads only the atoms outside [ps] reads alike at [Sg] and at the re-choice. *)
Section Agree.

Variable DT : denv.
Variable Sg : sub.
Variable ps : list atom.

Lemma reB_apT : forall T, (forall x, x `in` ftv_typ T -> ~ In x ps) -> apT (reB Sg ps) T = apT Sg T.
Proof.
  intros T H. unfold apT. apply GoatSubst.ap_typ_ext.
  - intros x Hx. exact (reB_out Sg ps x (H x Hx)).
  - intros q _. reflexivity.
Qed.

Lemma reB_apR : forall R, (forall x, x `in` ftv_row R -> ~ In x ps) -> apR (reB Sg ps) R = apR Sg R.
Proof.
  intros R H. unfold apR. apply (proj2 GoatSubst.ap_ext_mut).
  - intros x Hx. exact (reB_out Sg ps x (H x Hx)).
  - intros q _. reflexivity.
Qed.

Lemma reB_psA : forall T, pf T -> (forall x, x `in` ftv_typ T -> ~ In x ps) -> psA Sg T -> psA (reB Sg ps) T.
Proof.
  intros T HT H P. rewrite <- (apT_id T).
  refine (proj1 (psA_pull Sg (reB Sg ps) sid) T HT P _ _).
  - intros x Hx. change (sT sid x) with (typ_Var x). change (apT (reB Sg ps) (typ_Var x)) with (sT (reB Sg ps) x).
    rewrite (reB_out Sg ps x (H x Hx)). exact (conj (teq_refl _) I).
  - intros q _. exact I.
Qed.

Lemma reB_psAr : forall R, prf R -> (forall x, x `in` ftv_row R -> ~ In x ps) -> psAr Sg R -> psAr (reB Sg ps) R.
Proof.
  intros R HR H P. rewrite <- (apR_id R).
  refine (proj2 (psA_pull Sg (reB Sg ps) sid) R HR P _ _).
  - intros x Hx. change (sT sid x) with (typ_Var x). change (apT (reB Sg ps) (typ_Var x)) with (sT (reB Sg ps) x).
    rewrite (reB_out Sg ps x (H x Hx)). exact (conj (teq_refl _) I).
  - intros q _. exact I.
Qed.

Lemma reB_af : forall T, pf T -> (forall x, x `in` ftv_typ T -> ~ In x ps) -> af DT Sg T -> af DT (reB Sg ps) T.
Proof.
  intros T HT H F. rewrite <- (apT_id T).
  refine (proj1 (af_pull DT Sg (reB Sg ps) sid) T HT F _ _).
  - intros x Hx. change (sT sid x) with (typ_Var x). change (apT (reB Sg ps) (typ_Var x)) with (sT (reB Sg ps) x).
    rewrite (reB_out Sg ps x (H x Hx)). exact (conj (teq_refl _) I).
  - intros q _. exact (conj (req_refl _) I).
Qed.

Lemma reB_afr : forall R, prf R -> (forall x, x `in` ftv_row R -> ~ In x ps) -> afr DT Sg R -> afr DT (reB Sg ps) R.
Proof.
  intros R HR H F. rewrite <- (apR_id R).
  refine (proj2 (af_pull DT Sg (reB Sg ps) sid) R HR F _ _).
  - intros x Hx. change (sT sid x) with (typ_Var x). change (apT (reB Sg ps) (typ_Var x)) with (sT (reB Sg ps) x).
    rewrite (reB_out Sg ps x (H x Hx)). exact (conj (teq_refl _) I).
  - intros q _. exact (conj (req_refl _) I).
Qed.

Lemma reB_ldT : forall (D : denv) T, pf T -> (forall x, x `in` ftv_typ T -> ~ In x ps) -> ldT D Sg T -> ldT D (reB Sg ps) T.
Proof.
  intros D T HT H L. rewrite <- (apT_id T).
  refine (proj1 (ldT_ap DT D D Sg (reB Sg ps) sid (rkres_id D)) T HT L _ _).
  - intros x Hx. change (sT sid x) with (typ_Var x). change (apT (reB Sg ps) (typ_Var x)) with (sT (reB Sg ps) x).
    rewrite (reB_out Sg ps x (H x Hx)). exact (conj (teqD_refl _ _) I).
  - intros q _. exact I.
Qed.

Lemma reB_ldR : forall (D : denv) R, prf R -> (forall x, x `in` ftv_row R -> ~ In x ps) -> ldR D Sg R -> ldR D (reB Sg ps) R.
Proof.
  intros D R HR H L. rewrite <- (apR_id R).
  refine (proj2 (ldT_ap DT D D Sg (reB Sg ps) sid (rkres_id D)) R HR L _ _).
  - intros x Hx. change (sT sid x) with (typ_Var x). change (apT (reB Sg ps) (typ_Var x)) with (sT (reB Sg ps) x).
    rewrite (reB_out Sg ps x (H x Hx)). exact (conj (teqD_refl _ _) I).
  - intros q _. exact I.
Qed.

End Agree.

(* ---- the cut route, read at [Sg] ---- *)

Lemma bs_ftv_out_T : forall ps p T, In p ps -> p `notin` ftv_typ (apT (bool_sub ps) T).
Proof.
  intros ps p T Hp Hin. unfold apT in Hin.
  destruct (proj1 ftv_ap_mut T _ _ p Hin) as [[b [Hb Ha]]|[q [Hq Ha]]].
  - destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E in Ha; simpl in Ha.
    + apply AtomSetFacts.singleton_iff in Ha. subst b.
      rewrite (bool_sub_in ps p Hp) in E. discriminate E.
    + fsetdec.
  - rewrite bool_sub_R in Ha. simpl in Ha. fsetdec.
Qed.


Lemma lack_pres_row_other : forall D n ps l P T R, ~ cob ps P ->
  lack_pres_row D n ps (row_Maybe l P T R) = lack_pres_row (lack_pres D n ps T) n ps R.
Proof.
  intros D n ps l P T R H.
  destruct P as [ | | | | | A B | R0 | v | i | B | w A ]; cbn [lack_pres_row]; try reflexivity;
    try (exfalso; apply H; left; reflexivity).
  destruct (in_dec Atom.eq_dec v ps) as [Hi|Hi]; [ | reflexivity ].
  exfalso. apply H. right. exists v. exact (conj eq_refl Hi).
Qed.

(* [lack_pres] records nothing: every entry it reaches whose presence is cut is one the
   derivation reads absent, and [ldT] gives its rest the lack. *)
Lemma lack_pres_re : forall (D : denv) Sg n ps,
  (forall T, CutRe Sg ps T -> ldT D Sg T -> lack_pres D n ps T = D) /\
  (forall R, CutReR Sg ps R -> ldR D Sg R -> lack_pres_row D n ps R = D).
Proof.
  intros D Sg n ps. apply typ_row_mutind; try (intros; reflexivity).
  - intros A IHA B IHB H [LA LB]. destruct (CutRe_arrow Sg ps A B H) as [HA HB].
    cbn [lack_pres]. rewrite (IHA HA LA). exact (IHB HB LB).
  - intros R IH H L. exact (IH H L).
  - intros w A IH H L. exact (IH H L).
  - intros l T IHT R IHR H [LT LR]. destruct (CutReR_ext Sg ps l T R H) as [HT HR].
    cbn [lack_pres_row]. rewrite (IHT HT LT). exact (IHR HR LR).
  - intros l P IHP T IHT R IHR H [LP [LT LR]]. destruct (CutReR_maybe Sg ps l P T R H) as (Hv & HT & HR).
    destruct (cob_cases ps P) as [->|[(v & -> & Hi)|Hc]].
    + cbn [lack_pres_row]. exact (IHR HR LR).
    + cbn [lack_pres_row]. destruct (in_dec Atom.eq_dec v ps) as [_|C]; [ | contradiction ].
      assert (Hl : tail_lacks D l R = true).
      { apply rlacksD_tail_lacks, LP. change (is_abs (sT Sg v) = true). rewrite (Hv v eq_refl Hi). reflexivity. }
      rewrite Hl. exact (IHR HR LR).
    + rewrite (lack_pres_row_other D n ps l P T R Hc), (IHT (HT Hc) LT). exact (IHR HR LR).
Qed.

Section Normal.

Variable DT : denv.

(* The normal form after the cut reads, at [Sg], as the input does: the cut entries the
   normal form drops are the ones the derivation reads absent, with a rest that lacks
   the label. *)
Lemma cut_nf_teqD : forall (D : denv) Sg ps, rkres D DT (sR Sg) ->
  (forall T, pf T -> psA Sg T -> ldT D Sg T -> CutRe Sg ps T ->
     teqD DT (apT Sg T) (apT Sg (nfT D (apT (bool_sub ps) T)))) /\
  (forall R, prf R -> psAr Sg R -> ldR D Sg R -> CutReR Sg ps R ->
     reqD DT (apR Sg R) (apR Sg (nfR D (apR (bool_sub ps) R)))).
Proof.
  intros D Sg ps Hr. apply typ_row_mutind.
  1-5: intros; unfold apT; cbn [ap_typ nfT]; apply teqD_refl.
  - intros A IHA B IHB [HA HB] [PA PB] [LA LB] H. destruct (CutRe_arrow Sg ps A B H) as [CA CB].
    change (apT (bool_sub ps) (typ_Arrow A B)) with (typ_Arrow (apT (bool_sub ps) A) (apT (bool_sub ps) B)).
    cbn [nfT]. change (apT Sg (typ_Arrow ?X ?Y)) with (typ_Arrow (apT Sg X) (apT Sg Y)).
    exact (teqD_Arrow _ _ _ _ _ (IHA HA PA LA CA) (IHB HB PB LB CB)).
  - intros R IH HR PR LR H.
    change (apT (bool_sub ps) (typ_Record R)) with (typ_Record (apR (bool_sub ps) R)).
    cbn [nfT]. change (apT Sg (typ_Record ?X)) with (typ_Record (apR Sg X)).
    exact (teqD_Record_reqD _ _ _ (IH HR PR LR H)).
  - intros b _ _ _ H. change (apT (bool_sub ps) (typ_Var b)) with (sT (bool_sub ps) b).
    destruct (in_dec Atom.eq_dec b ps) as [Hi|Hi].
    + rewrite (bool_sub_in ps b Hi). change (apT Sg (typ_Var b)) with (sT Sg b).
      rewrite (CutRe_var Sg ps b H Hi). unfold apT. cbn [ap_typ nfT]. apply teqD_refl.
    + rewrite (bool_sub_out ps b Hi). cbn [nfT]. apply teqD_refl.
  - intros i [].
  - intros B IH [].
  - intros w B IH [HB _] PB LB H.
    change (apT (bool_sub ps) (typ_Grp w B)) with (typ_Grp w (apT (bool_sub ps) B)).
    cbn [nfT]. change (apT Sg (typ_Grp w ?X)) with (typ_Grp w (apT Sg X)).
    exact (teqD_Grp _ _ _ _ (IH HB PB LB H)).
  - intros _ _ _ _. cbn [apR ap_row nfR]. apply reqD_refl.
  - intros q _ _ _ _. change (apR (bool_sub ps) (row_Var q)) with (sR (bool_sub ps) q).
    rewrite bool_sub_R. cbn [nfR]. apply reqD_refl.
  - intros l T IHT R IHR [HT HR] [PT PR] [LT LR] H. destruct (CutReR_ext Sg ps l T R H) as [CT CR].
    rewrite (apR_Ext (bool_sub ps)), nfR_ext, !apR_Ext. exact (reqD_ext _ _ _ _ _ _ (IHT HT PT LT CT) (IHR HR PR LR CR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] [LP [LT LR]] H.
    destruct (CutReR_maybe Sg ps l P T R H) as (Hv & CT & CR).
    rewrite (apR_Maybe (bool_sub ps)), nfR_maybe.
    pose proof (IHR HR PR LR CR) as ER.
    assert (Hlk : is_abs (apT Sg P) = true -> rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
    { intros Ha. rewrite nf_rlacksD. exact (rlacksD_bs D ps l R (LP Ha)). }
    assert (Drop : apT Sg P = typ_Bool -> reqD DT (apR Sg (row_Maybe l P T R)) (apR Sg (nfR D (apR (bool_sub ps) R)))).
    { intros Eb. rewrite apR_Maybe, Eb.
      assert (Hl : rlacksD DT l (apR Sg R) = true).
      { apply (rlacksD_ap D DT (sT Sg) (sR Sg) l R Hr). apply LP. rewrite Eb. reflexivity. }
      eapply reqD_trans; [ exact (reqD_absD _ _ _ _ Hl) | exact ER ]. }
    destruct (pres_bs_re Sg ps P Hv HP PP) as [->|[->|[(v & -> & Hvi & Hvb & Eb)|(v & -> & Hvi & Ev & _)]]].
    + change (apT (bool_sub ps) typ_Unit) with typ_Unit. cbn [is_abs andb nfT].
      rewrite !apR_Maybe. exact (reqD_maybe _ _ _ _ _ _ _ _ (teqD_refl _ _) (IHT HT PT LT (CT (not_cob_unit ps))) ER).
    + change (apT (bool_sub ps) typ_Bool) with typ_Bool. rewrite (Hlk eq_refl). cbn [is_abs andb].
      exact (Drop eq_refl).
    + assert (Hl : rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
      { apply Hlk. change (is_abs (sT Sg v) = true). rewrite Hvb. reflexivity. }
      rewrite Eb, Hl. cbn [is_abs andb]. exact (Drop Hvb).
    + rewrite Ev. cbn [is_abs andb nfT]. rewrite !apR_Maybe.
      exact (reqD_maybe _ _ _ _ _ _ _ _ (teqD_refl _ _) (IHT HT PT LT (CT (not_cob_var ps v Hvi))) ER).
Qed.

Lemma ld_nf_re : forall (D : denv) Sg ps,
  (forall T, pf T -> psA Sg T -> ldT D Sg T -> CutRe Sg ps T -> ldT D Sg (nfT D (apT (bool_sub ps) T))) /\
  (forall R, prf R -> psAr Sg R -> ldR D Sg R -> CutReR Sg ps R -> ldR D Sg (nfR D (apR (bool_sub ps) R))).
Proof.
  intros D Sg ps. apply typ_row_mutind.
  1-5: intros; exact I.
  - intros A IHA B IHB [HA HB] [PA PB] [LA LB] H. destruct (CutRe_arrow Sg ps A B H) as [CA CB].
    change (apT (bool_sub ps) (typ_Arrow A B)) with (typ_Arrow (apT (bool_sub ps) A) (apT (bool_sub ps) B)).
    cbn [nfT ldT]. exact (conj (IHA HA PA LA CA) (IHB HB PB LB CB)).
  - intros R IH HR PR LR H.
    change (apT (bool_sub ps) (typ_Record R)) with (typ_Record (apR (bool_sub ps) R)).
    cbn [nfT ldT]. exact (IH HR PR LR H).
  - intros b _ _ _ _. change (apT (bool_sub ps) (typ_Var b)) with (sT (bool_sub ps) b).
    destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E; exact I.
  - intros i [].
  - intros B IH [].
  - intros w B IH [HB _] PB LB H.
    change (apT (bool_sub ps) (typ_Grp w B)) with (typ_Grp w (apT (bool_sub ps) B)).
    cbn [nfT ldT]. exact (IH HB PB LB H).
  - intros _ _ _ _. exact I.
  - intros r _ _ _ _. change (apR (bool_sub ps) (row_Var r)) with (sR (bool_sub ps) r).
    rewrite bool_sub_R. exact I.
  - intros l T IHT R IHR [HT HR] [PT PR] [LT LR] H. destruct (CutReR_ext Sg ps l T R H) as [CT CR].
    rewrite apR_Ext, nfR_ext. cbn [ldR]. exact (conj (IHT HT PT LT CT) (IHR HR PR LR CR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] [LP [LT LR]] H.
    destruct (CutReR_maybe Sg ps l P T R H) as (Hv & CT & CR).
    rewrite apR_Maybe, nfR_maybe.
    pose proof (IHR HR PR LR CR) as NR1.
    assert (Hlk : is_abs (apT Sg P) = true -> rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
    { intros Ha. rewrite nf_rlacksD. exact (rlacksD_bs D ps l R (LP Ha)). }
    destruct (pres_bs_re Sg ps P Hv HP PP) as [->|[->|[(v & -> & Hvi & Hvb & Eb)|(v & -> & Hvi & Ev & Hv')]]].
    + change (apT (bool_sub ps) typ_Unit) with typ_Unit. cbn [is_abs andb nfT ldR].
      refine (conj _ (conj (IHT HT PT LT (CT (not_cob_unit ps))) NR1)).
      intros Ha. exfalso. unfold apT in Ha. cbn in Ha. discriminate Ha.
    + change (apT (bool_sub ps) typ_Bool) with typ_Bool. rewrite (Hlk eq_refl). exact NR1.
    + assert (Hl : rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
      { apply Hlk. change (is_abs (sT Sg v) = true). rewrite Hvb. reflexivity. }
      rewrite Eb, Hl. cbn [is_abs andb]. exact NR1.
    + rewrite Ev. cbn [is_abs andb nfT ldR].
      exact (conj Hlk (conj (IHT HT PT LT (CT (not_cob_var ps v Hvi))) NR1)).
Qed.

Lemma af_nf_re : forall (D : denv) Sg ps, rkres D DT (sR Sg) ->
  (forall T, pf T -> psA Sg T -> ldT D Sg T -> CutRe Sg ps T -> af DT Sg T ->
     af DT Sg (nfT D (apT (bool_sub ps) T))) /\
  (forall R, prf R -> psAr Sg R -> ldR D Sg R -> CutReR Sg ps R -> afr DT Sg R ->
     afr DT Sg (nfR D (apR (bool_sub ps) R))).
Proof.
  intros D Sg ps Hr. apply typ_row_mutind.
  1-5: intros; unfold apT; cbn [ap_typ nfT af]; exact I.
  - intros A IHA B IHB [HA HB] [PA PB] [LA LB] H [FA FB]. destruct (CutRe_arrow Sg ps A B H) as [CA CB].
    change (apT (bool_sub ps) (typ_Arrow A B)) with (typ_Arrow (apT (bool_sub ps) A) (apT (bool_sub ps) B)).
    cbn [nfT af]. exact (conj (IHA HA PA LA CA FA) (IHB HB PB LB CB FB)).
  - intros R IH HR PR LR H FR.
    change (apT (bool_sub ps) (typ_Record R)) with (typ_Record (apR (bool_sub ps) R)).
    cbn [nfT af]. exact (IH HR PR LR H FR).
  - intros b _ _ _ _ _. change (apT (bool_sub ps) (typ_Var b)) with (sT (bool_sub ps) b).
    destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E; exact I.
  - intros i [].
  - intros B IH [].
  - intros w B IH [HB _] PB LB H FB.
    change (apT (bool_sub ps) (typ_Grp w B)) with (typ_Grp w (apT (bool_sub ps) B)).
    cbn [nfT af]. exact (IH HB PB LB H FB).
  - intros _ _ _ _ _. exact I.
  - intros r _ _ _ _ _. change (apR (bool_sub ps) (row_Var r)) with (sR (bool_sub ps) r).
    rewrite bool_sub_R. exact I.
  - intros l T IHT R IHR [HT HR] [PT PR] [LT LR] H [FT FR]. destruct (CutReR_ext Sg ps l T R H) as [CT CR].
    rewrite apR_Ext, nfR_ext. cbn [afr]. exact (conj (IHT HT PT LT CT FT) (IHR HR PR LR CR FR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] [LP [LT LR]] H [FP [FT FR]].
    destruct (CutReR_maybe Sg ps l P T R H) as (Hv & CT & CR).
    rewrite apR_Maybe, nfR_maybe.
    pose proof (IHR HR PR LR CR FR) as NR1.
    assert (Hlk : is_abs (apT Sg P) = true -> rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
    { intros Ha. rewrite nf_rlacksD. exact (rlacksD_bs D ps l R (LP Ha)). }
    assert (Keep : ~ cob ps P -> apT (bool_sub ps) P = P -> nfT D P = P ->
              afr DT Sg (row_Maybe l P (nfT D (apT (bool_sub ps) T)) (nfR D (apR (bool_sub ps) R)))).
    { intros Hc _ _. cbn [afr]. refine (conj _ (conj (IHT HT PT LT (CT Hc) FT) NR1)).
      intros Ha. refine (sat_teqD DT k_Eq _ _ _ (FP Ha)).
      exact (proj1 (cut_nf_teqD D Sg ps Hr) T HT PT LT (CT Hc)). }
    destruct (pres_bs_re Sg ps P Hv HP PP) as [->|[->|[(v & -> & Hvi & Hvb & Eb)|(v & -> & Hvi & Ev & _)]]].
    + change (apT (bool_sub ps) typ_Unit) with typ_Unit. cbn [is_abs andb nfT].
      exact (Keep (not_cob_unit ps) eq_refl eq_refl).
    + change (apT (bool_sub ps) typ_Bool) with typ_Bool. rewrite (Hlk eq_refl). exact NR1.
    + assert (Hl : rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
      { apply Hlk. change (is_abs (sT Sg v) = true). rewrite Hvb. reflexivity. }
      rewrite Eb, Hl. cbn [is_abs andb]. exact NR1.
    + rewrite Ev. cbn [is_abs andb nfT]. exact (Keep (not_cob_var ps v Hvi) Ev eq_refl).
Qed.

(* The variable [a] is out of the normal form after the cut: [nf_noa] with the cut premise
   in place of "every cut atom is read [Bool]". *)
Lemma nf_noa_re : forall (D : denv) Sg a ps,
  sT Sg a <> typ_Unit -> sT Sg a <> typ_Bool ->
  (forall T, pf T -> psA Sg T -> ldT D Sg T -> CutRe Sg ps T -> occ_ex a T = false -> incl (occ_pres a T) ps ->
     a `notin` ftv_typ (nfT D (apT (bool_sub ps) T))) /\
  (forall R, prf R -> psAr Sg R -> ldR D Sg R -> CutReR Sg ps R -> occ_ex_row a R = false ->
     incl (occ_pres_row a R) ps -> a `notin` ftv_row (nfR D (apR (bool_sub ps) R))).
Proof.
  intros D Sg a ps Hu Hb. apply typ_row_mutind.
  1-5: intros _ _ _ _ _ _; unfold apT; cbn [ap_typ nfT ftv_typ]; fsetdec.
  - intros A IHA B IHB [HA HB] [PA PB] [LA LB] H Hex Hi. destruct (CutRe_arrow Sg ps A B H) as [CA CB].
    cbn [occ_ex] in Hex. apply Bool.orb_false_iff in Hex as [EA EB].
    change (apT (bool_sub ps) (typ_Arrow A B)) with (typ_Arrow (apT (bool_sub ps) A) (apT (bool_sub ps) B)).
    cbn [nfT ftv_typ].
    assert (HiA : incl (occ_pres a A) ps) by (intros p Hp; apply Hi; cbn [occ_pres]; apply in_or_app; left; exact Hp).
    assert (HiB : incl (occ_pres a B) ps) by (intros p Hp; apply Hi; cbn [occ_pres]; apply in_or_app; right; exact Hp).
    pose proof (IHA HA PA LA CA EA HiA). pose proof (IHB HB PB LB CB EB HiB). fsetdec.
  - intros R IH HR PR LR H Hex Hi.
    change (apT (bool_sub ps) (typ_Record R)) with (typ_Record (apR (bool_sub ps) R)).
    cbn [nfT ftv_typ]. exact (IH HR PR LR H Hex Hi).
  - intros b _ _ _ _ Hex _. cbn [occ_ex ftv_typ] in Hex. apply AtomSetFacts.not_mem_iff in Hex.
    change (apT (bool_sub ps) (typ_Var b)) with (sT (bool_sub ps) b).
    destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E; cbn [nfT ftv_typ]; fsetdec.
  - intros i [].
  - intros B IH [].
  - intros w B IH [HB _] PB LB H Hex Hi. cbn [occ_ex] in Hex.
    change (apT (bool_sub ps) (typ_Grp w B)) with (typ_Grp w (apT (bool_sub ps) B)).
    cbn [nfT ftv_typ]. exact (IH HB PB LB H Hex Hi).
  - intros _ _ _ _ _ _. cbn [apR ap_row nfR ftv_row]. fsetdec.
  - intros r _ _ _ _ _ _. change (apR (bool_sub ps) (row_Var r)) with (sR (bool_sub ps) r).
    rewrite bool_sub_R. cbn [nfR ftv_row]. fsetdec.
  - intros l T IHT R IHR [HT HR] [PT PR] [LT LR] H Hex Hi. destruct (CutReR_ext Sg ps l T R H) as [CT CR].
    cbn [occ_ex_row] in Hex. apply Bool.orb_false_iff in Hex as [ET ER].
    rewrite apR_Ext, nfR_ext. cbn [ftv_row].
    assert (HiT : incl (occ_pres a T) ps) by (intros p Hp; apply Hi; cbn [occ_pres_row]; apply in_or_app; left; exact Hp).
    assert (HiR : incl (occ_pres_row a R) ps) by (intros p Hp; apply Hi; cbn [occ_pres_row]; apply in_or_app; right; exact Hp).
    pose proof (IHT HT PT LT CT ET HiT). pose proof (IHR HR PR LR CR ER HiR). fsetdec.
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] [LP [LT LR]] H Hex Hi.
    destruct (CutReR_maybe Sg ps l P T R H) as (Hv & CT & CR).
    rewrite apR_Maybe, nfR_maybe.
    assert (Hlk : is_abs (apT Sg P) = true -> rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
    { intros Ha. rewrite nf_rlacksD. exact (rlacksD_bs D ps l R (LP Ha)). }
    destruct (pres_bs_re Sg ps P Hv HP PP) as [->|[->|[(v & -> & Hvi & Hvb & Eb)|(v & -> & Hvi & Ev & Hv')]]].
    + rewrite occ_ex_row_unit in Hex. apply Bool.orb_false_iff in Hex as [ET ER].
      rewrite occ_pres_row_unit in Hi.
      assert (HiT : incl (occ_pres a T) ps) by (intros p Hp; apply Hi; apply in_or_app; left; exact Hp).
      assert (HiR : incl (occ_pres_row a R) ps) by (intros p Hp; apply Hi; apply in_or_app; right; exact Hp).
      pose proof (IHT HT PT LT (CT (not_cob_unit ps)) ET HiT) as FT. pose proof (IHR HR PR LR CR ER HiR) as FR.
      change (apT (bool_sub ps) typ_Unit) with typ_Unit. cbn [is_abs andb]. cbn [ftv_row nfT ftv_typ]. fsetdec.
    + rewrite occ_ex_row_bool in Hex. rewrite occ_pres_row_bool in Hi.
      pose proof (IHR HR PR LR CR Hex Hi) as FR.
      change (apT (bool_sub ps) typ_Bool) with typ_Bool. rewrite (Hlk eq_refl). cbn [is_abs andb]. exact FR.
    + rewrite occ_ex_row_var in Hex.
      assert (ER : occ_ex_row a R = false) by exact Hex.
      assert (HiR : incl (occ_pres_row a R) ps)
        by (intros p Hp; apply Hi; rewrite occ_pres_row_var; apply in_or_app; right; apply in_or_app; right; exact Hp).
      pose proof (IHR HR PR LR CR ER HiR) as FR.
      assert (Hl : rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
      { apply Hlk. change (is_abs (sT Sg v) = true). rewrite Hvb. reflexivity. }
      rewrite Eb, Hl. cbn [is_abs andb]. exact FR.
    + rewrite occ_ex_row_var in Hex.
      assert (ER : occ_ex_row a R = false) by exact Hex.
      assert (HiR : incl (occ_pres_row a R) ps)
        by (intros p Hp; apply Hi; rewrite occ_pres_row_var; apply in_or_app; right; apply in_or_app; right; exact Hp).
      pose proof (IHR HR PR LR CR ER HiR) as FR.
      rewrite Ev. cbn [is_abs andb].
      destruct (occ_any a T) eqn:Eany.
      * assert (Hvps : In v ps) by (apply Hi; rewrite occ_pres_row_var, Eany; left; reflexivity).
        exfalso. exact (Hvi Hvps).
      * assert (Eex : occ_ex a T = false)
          by (destruct (occ_ex a T) eqn:E; [ rewrite (occ_ex_any a T E) in Eany; discriminate | reflexivity ]).
        assert (HiT : incl (occ_pres a T) ps)
          by (intros p Hp; apply Hi; rewrite occ_pres_row_var, Eany; cbn [app]; apply in_or_app; left; exact Hp).
        pose proof (IHT HT PT LT (CT (not_cob_var ps v Hvi)) Eex HiT) as FT.
        cbn [ftv_row nfT ftv_typ].
        assert (Hav : a `notin` singleton v).
        { intros Hin. apply AtomSetFacts.singleton_iff in Hin. subst v.
          destruct Hv' as [Hv'|Hv']; [ exact (Hu Hv') | exact (Hb Hv') ]. }
        fsetdec.
Qed.

(* The row variable [r] is out of the normal form after the cut ([nf_norow]'s re form). *)
Lemma nf_norow_re : forall (D : denv) Sg r ps,
  (forall T, pf T -> psA Sg T -> ldT D Sg T -> CutRe Sg ps T -> rocc_ex r T = false -> incl (rocc_pres r T) ps ->
     r `notin` frv_typ (nfT D (apT (bool_sub ps) T))) /\
  (forall R, prf R -> psAr Sg R -> ldR D Sg R -> CutReR Sg ps R -> rocc_ex_row r R = false ->
     incl (rocc_pres_row r R) ps -> r `notin` frv_row (nfR D (apR (bool_sub ps) R))).
Proof.
  intros D Sg r ps. apply typ_row_mutind.
  1-5: intros _ _ _ _ _ _; unfold apT; cbn [ap_typ nfT frv_typ]; fsetdec.
  - intros A IHA B IHB [HA HB] [PA PB] [LA LB] H Hex Hi. destruct (CutRe_arrow Sg ps A B H) as [CA CB].
    cbn [rocc_ex] in Hex. apply Bool.orb_false_iff in Hex as [EA EB].
    change (apT (bool_sub ps) (typ_Arrow A B)) with (typ_Arrow (apT (bool_sub ps) A) (apT (bool_sub ps) B)).
    cbn [nfT frv_typ].
    assert (HiA : incl (rocc_pres r A) ps) by (intros p Hp; apply Hi; cbn [rocc_pres]; apply in_or_app; left; exact Hp).
    assert (HiB : incl (rocc_pres r B) ps) by (intros p Hp; apply Hi; cbn [rocc_pres]; apply in_or_app; right; exact Hp).
    pose proof (IHA HA PA LA CA EA HiA). pose proof (IHB HB PB LB CB EB HiB). fsetdec.
  - intros R IH HR PR LR H Hex Hi.
    change (apT (bool_sub ps) (typ_Record R)) with (typ_Record (apR (bool_sub ps) R)).
    cbn [nfT frv_typ]. exact (IH HR PR LR H Hex Hi).
  - intros b _ _ _ _ _ _. change (apT (bool_sub ps) (typ_Var b)) with (sT (bool_sub ps) b).
    destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E; cbn [nfT frv_typ]; fsetdec.
  - intros i [].
  - intros B IH [].
  - intros w B IH [HB _] PB LB H Hex Hi.
    change (apT (bool_sub ps) (typ_Grp w B)) with (typ_Grp w (apT (bool_sub ps) B)).
    cbn [nfT frv_typ]. exact (IH HB PB LB H Hex Hi).
  - intros _ _ _ _ _ _. cbn [apR ap_row nfR frv_row]. fsetdec.
  - intros q _ _ _ _ Hex _. change (apR (bool_sub ps) (row_Var q)) with (sR (bool_sub ps) q).
    rewrite bool_sub_R. cbn [rocc_ex_row] in Hex. apply AtomSetFacts.not_mem_iff in Hex.
    cbn [nfR frv_row] in Hex |- *. exact Hex.
  - intros l T IHT R IHR [HT HR] [PT PR] [LT LR] H Hex Hi. destruct (CutReR_ext Sg ps l T R H) as [CT CR].
    cbn [rocc_ex_row] in Hex. apply Bool.orb_false_iff in Hex as [ET ER].
    rewrite apR_Ext, nfR_ext. cbn [frv_row].
    assert (HiT : incl (rocc_pres r T) ps) by (intros p Hp; apply Hi; cbn [rocc_pres_row]; apply in_or_app; left; exact Hp).
    assert (HiR : incl (rocc_pres_row r R) ps) by (intros p Hp; apply Hi; cbn [rocc_pres_row]; apply in_or_app; right; exact Hp).
    pose proof (IHT HT PT LT CT ET HiT). pose proof (IHR HR PR LR CR ER HiR). fsetdec.
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] [LP [LT LR]] H Hex Hi.
    destruct (CutReR_maybe Sg ps l P T R H) as (Hv & CT & CR).
    rewrite apR_Maybe, nfR_maybe.
    assert (Hlk : is_abs (apT Sg P) = true -> rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
    { intros Ha. rewrite nf_rlacksD. exact (rlacksD_bs D ps l R (LP Ha)). }
    destruct (pres_bs_re Sg ps P Hv HP PP) as [->|[->|[(v & -> & Hvi & Hvb & Eb)|(v & -> & Hvi & Ev & Hv')]]].
    + rewrite rocc_ex_row_unit in Hex. apply Bool.orb_false_iff in Hex as [ET ER].
      rewrite rocc_pres_row_unit in Hi.
      assert (HiT : incl (rocc_pres r T) ps) by (intros p Hp; apply Hi; apply in_or_app; left; exact Hp).
      assert (HiR : incl (rocc_pres_row r R) ps) by (intros p Hp; apply Hi; apply in_or_app; right; exact Hp).
      pose proof (IHT HT PT LT (CT (not_cob_unit ps)) ET HiT) as FT. pose proof (IHR HR PR LR CR ER HiR) as FR.
      change (apT (bool_sub ps) typ_Unit) with typ_Unit. cbn [is_abs andb]. cbn [frv_row nfT frv_typ]. fsetdec.
    + rewrite rocc_ex_row_bool in Hex. rewrite rocc_pres_row_bool in Hi.
      pose proof (IHR HR PR LR CR Hex Hi) as FR.
      change (apT (bool_sub ps) typ_Bool) with typ_Bool. rewrite (Hlk eq_refl). cbn [is_abs andb]. exact FR.
    + rewrite rocc_ex_row_var in Hex.
      assert (ER : rocc_ex_row r R = false) by exact Hex.
      assert (HiR : incl (rocc_pres_row r R) ps)
        by (intros p Hp; apply Hi; rewrite rocc_pres_row_var; apply in_or_app; right; apply in_or_app; right; exact Hp).
      pose proof (IHR HR PR LR CR ER HiR) as FR.
      assert (Hl : rlacksD D l (nfR D (apR (bool_sub ps) R)) = true).
      { apply Hlk. change (is_abs (sT Sg v) = true). rewrite Hvb. reflexivity. }
      rewrite Eb, Hl. cbn [is_abs andb]. exact FR.
    + rewrite rocc_ex_row_var in Hex.
      assert (ER : rocc_ex_row r R = false) by exact Hex.
      assert (HiR : incl (rocc_pres_row r R) ps)
        by (intros p Hp; apply Hi; rewrite rocc_pres_row_var; apply in_or_app; right; apply in_or_app; right; exact Hp).
      pose proof (IHR HR PR LR CR ER HiR) as FR.
      rewrite Ev. cbn [is_abs andb].
      destruct (rocc_any r T) eqn:Eany.
      * assert (Hvps : In v ps) by (apply Hi; rewrite rocc_pres_row_var, Eany; left; reflexivity).
        exfalso. exact (Hvi Hvps).
      * assert (Eex : rocc_ex r T = false)
          by (destruct (rocc_ex r T) eqn:E; [ rewrite (rocc_ex_any r T E) in Eany; discriminate | reflexivity ]).
        assert (HiT : incl (rocc_pres r T) ps)
          by (intros p Hp; apply Hi; rewrite rocc_pres_row_var, Eany; cbn [app]; apply in_or_app; left; exact Hp).
        pose proof (IHT HT PT LT (CT (not_cob_var ps v Hvi)) Eex HiT) as FT.
        cbn [frv_row nfT frv_typ]. fsetdec.
Qed.

(* Deciding presence atoms [Bool] keeps the presence sort of a type at any substitution. *)
Lemma psA_bs : forall Sg ps,
  (forall T, pf T -> psA Sg T -> psA Sg (apT (bool_sub ps) T)) /\
  (forall R, prf R -> psAr Sg R -> psAr Sg (apR (bool_sub ps) R)).
Proof.
  intros Sg ps. apply typ_row_mutind.
  1-5: intros; unfold apT; cbn [ap_typ psA]; exact I.
  - intros A IHA B IHB [HA HB] [PA PB]. exact (conj (IHA HA PA) (IHB HB PB)).
  - intros R IH HR PR. exact (IH HR PR).
  - intros b _ _. change (apT (bool_sub ps) (typ_Var b)) with (sT (bool_sub ps) b).
    destruct (bool_sub_T_cases ps b) as [E|E]; rewrite E; exact I.
  - intros i [].
  - intros B IH [].
  - intros w A IH [HA _] PA. exact (IH HA PA).
  - intros _ _. exact I.
  - intros q _ _. change (apR (bool_sub ps) (row_Var q)) with (sR (bool_sub ps) q). rewrite bool_sub_R. exact I.
  - intros l T IHT R IHR [HT HR] [PT PR]. rewrite apR_Ext. exact (conj (IHT HT PT) (IHR HR PR)).
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]]. rewrite apR_Maybe.
    refine (conj _ (conj (IHT HT PT) (IHR HR PR))).
    destruct (presA_shape Sg P HP PP) as [->|[->|[v [-> _]]]].
    + left. reflexivity.
    + right. reflexivity.
    + change (apT (bool_sub ps) (typ_Var v)) with (sT (bool_sub ps) v).
      destruct (in_dec Atom.eq_dec v ps) as [Hi|Hi].
      * rewrite (bool_sub_in ps v Hi). right. reflexivity.
      * rewrite (bool_sub_out ps v Hi). exact PP.
Qed.

(* ---- the leaves ---- *)

Lemma cut_unit_bool : forall Sg ps T, CutRe Sg ps T ->
  forall p, In p ps -> sT Sg p = typ_Unit \/ sT Sg p = typ_Bool.
Proof. intros Sg ps T H p Hp. destruct (H p Hp) as [E|[E _]]; [ right | left ]; exact E. Qed.

Lemma cutR_unit_bool : forall Sg ps R, CutReR Sg ps R ->
  forall p, In p ps -> sT Sg p = typ_Unit \/ sT Sg p = typ_Bool.
Proof. intros Sg ps R H p Hp. destruct (H p Hp) as [E|[E _]]; [ right | left ]; exact E. Qed.

(* [pkg_bind_propE2] with the cut premise: a cut atom the derivation reads [Unit] is
   hidden, and the step stands at the re-choice that reads it [Bool]. *)
Lemma pkg_bind_propE2R : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  af DT Sg T -> ldT D Sg T -> ra T -> EvT (typ_Var a) -> EvT T ->
  occ_ex a T = false -> CutRe Sg (occ_pres a T) T ->
  a `in` ftv_typ T -> teqD DT (sT Sg a) (apT Sg T) ->
  exists s D' n' S2 rho, bind_propD D a T n = Some (s, D', n') /\
    PkgF DT D (reB Sg (occ_pres a T)) n s D' n' S2 /\
    RenN n n' rho /\ RenShape rho /\ sT rho a = typ_Var a /\
    pf (nfT D (apT (bool_sub (occ_pres a T)) T)) /\ atT n (nfT D (apT (bool_sub (occ_pres a T)) T)) /\
    a `notin` ftv_typ (nfT D (apT (bool_sub (occ_pres a T)) T)) /\
    s = scomp (scomp (sbT a (apT rho (nfT D (apT (bool_sub (occ_pres a T)) T)))) rho) (bool_sub (occ_pres a T)) /\
    (exists f g, LInvT n rho f /\ LInvR n rho g) /\
    (forall x, x `notin` ftv_fld (nfT D (apT (bool_sub (occ_pres a T)) T)) -> sT rho x = typ_Var x).
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT FT LT HRA Hea HeT Hex Hps Hin Heq.
  set (ps := occ_pres a T) in *.
  set (Sg' := reB Sg ps).
  assert (Hne : sT Sg a <> typ_Unit /\ sT Sg a <> typ_Bool).
  { split; intros Hu; rewrite Hu in Heq; pose proof (teqD_thead _ _ _ Heq) as Hh;
      destruct T; try contradiction; unfold apT in Hh; cbn [ap_typ thead_tag] in Hh; discriminate Hh. }
  assert (Hnai : ~ In a ps).
  { intros H. destruct (cut_unit_bool Sg ps T Hps a H) as [E|E]; [ exact (proj1 Hne E) | exact (proj2 Hne E) ]. }
  assert (Hs' : DsrtA D Sg') by exact (reB_DsrtA D Sg ps Hs).
  assert (Hk' : KR D DT Sg') by exact (reB_KR D DT Sg ps Hk (cut_unit_bool Sg ps T Hps)).
  assert (Hps' : forall p, In p ps -> sT Sg' p = typ_Bool) by (intros p Hp; exact (reB_in Sg ps p Hp)).
  assert (Hchk : forallb (fun p => sat_b D (D p) typ_Bool) ps = true).
  { apply forallb_forall. intros p Hp. apply sat_b_iff.
    pose proof (proj1 Hk' p) as H. rewrite (Hps' p Hp) in H. exact H. }
  assert (Hu1 := bool_sub_T_cases ps). assert (Hu2 := bool_sub_R ps).
  assert (Hpfs : forall x, pf (sT (bool_sub ps) x))
    by (intros x; destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I).
  set (T1 := apT (bool_sub ps) T).
  assert (HT1 : pf T1)
    by exact (proj1 (pf_ap (bool_sub ps)) T HT (fun x _ => Hpfs x) (fun q _ => ltac:(rewrite Hu2; exact I))).
  assert (PT1 : psA Sg T1) by exact (proj1 (psA_bs Sg ps) T HT PT).
  set (T2 := nfT D T1).
  assert (HT2 : pf T2) by exact (proj1 (pf_nf D) T1 HT1).
  assert (AT2 : atT n T2).
  { split; [ intros x Hx; exact (proj1 AT x (bs_ftv_in_T DT ps T x (proj1 (nf_ftv_sub D) T1 x Hx)))
           | intros q Hq; exact (proj2 AT q (bs_frv_in_T DT ps T q (proj1 (nf_frv_sub D) T1 q Hq))) ]. }
  assert (Hout : forall x, x `in` ftv_typ T2 -> ~ In x ps)
    by (intros x Hx Hi; exact (bs_ftv_out_T ps x T Hi (proj1 (nf_ftv_sub D) T1 x Hx))).
  assert (PT2 : psA Sg' T2) by exact (reB_psA Sg ps T2 HT2 Hout (proj1 (psA_nf D Sg) T1 HT1 PT1)).
  assert (FT2 : af DT Sg' T2)
    by exact (reB_af DT Sg ps T2 HT2 Hout (proj1 (af_nf_re D Sg ps (proj2 Hk)) T HT PT LT Hps FT)).
  assert (LT2 : ldT D Sg' T2) by exact (reB_ldT DT Sg ps D T2 HT2 Hout (proj1 (ld_nf_re D Sg ps) T HT PT LT Hps)).
  assert (Hocc2 : a `notin` ftv_typ T2)
    by exact (proj1 (nf_noa_re D Sg a ps (proj1 Hne) (proj2 Hne)) T HT PT LT Hps Hex (incl_refl _)).
  assert (Hv : forall v, T2 <> typ_Var v).
  { intros v H. unfold T2, T1, apT in H. destruct T; try contradiction; discriminate H. }
  assert (Heq2 : teqD DT (sT Sg' a) (apT Sg' T2)).
  { unfold Sg'. rewrite (reB_out Sg ps a Hnai), (reB_apT Sg ps T2 Hout).
    exact (teqD_trans _ _ _ _ Heq (proj1 (cut_nf_teqD D Sg ps (proj2 Hk)) T HT PT LT Hps)). }
  assert (Hevps : forall p, In p ps -> ev p)
    by (intros p Hp; apply (proj1 HeT); exact (occ_pres_ftv _ _ _ Hp)).
  destruct (bool_sub_ok D ps Hevps Hchk) as (Hs0 & _ & _).
  assert (HeT2 : EvT T2) by (apply EvT_nfT; apply EvT_ap; assumption).
  destruct (pkg_bind_propE DT D Sg' a T2 n Hd Hs' Hk' Ha HT2 AT2 PT2 FT2 LT2 Hea HeT2 Hv Hocc2 Heq2)
    as (s & D' & n' & S2 & rho & E & Pk & Rr & Rs & Ra & Es & LI & FX).
  assert (Hoc : occT a T = true).
  { unfold occT. apply AtomSetFacts.mem_iff in Hin. rewrite Hin. reflexivity. }
  assert (H0 : bind_prop0 D a T n = None) by (unfold bind_prop0; rewrite Hoc; reflexivity).
  assert (H1 : bind_prop D a T n = None) by (unfold bind_prop; rewrite H0, Hoc; reflexivity).
  exists (scomp s (bool_sub ps)), D', n', S2, rho.
  refine (conj _ (conj _ (conj Rr (conj Rs (conj Ra (conj HT2 (conj AT2 (conj Hocc2 _)))))))).
  - unfold bind_propD. rewrite H1, (bind_prop_nf_ra D a T n HRA).
    destruct (in_dec Atom.eq_dec a (occ_pres a T)) as [Hc|_]; [ contradiction | ].
    fold ps. rewrite Hchk, (proj1 (lack_pres_re D Sg n ps) T Hps LT).
    change (nfT D (apT (bool_sub ps) T)) with T2. rewrite E. reflexivity.
  - exact (PkgF_comp DT D Sg' n (bool_sub ps) D n Sg' s D' n' S2 (PkgF_bs DT D Sg' n ps Hd Hs' Hk' Hps') Pk).
  - refine (conj _ (conj LI FX)). rewrite Es. reflexivity.
Qed.

(* The row leaves' cut premise: the atoms [rocc_pres_row] cuts; the others of [cut_vars],
   for labels the kind lacks, the equation reads [Bool] ([abs_vars_bool]). *)
Definition RCutRe (D : denv) (Sg : sub) (r : atom) (R : row) : Prop :=
  forall p, In p (rocc_pres_row r R) ->
    sT Sg p = typ_Bool \/ (sT Sg p = typ_Unit /\ HidR (cut_vars D r R) p R).

Lemma RCutRe_cut : forall (D : denv) Sg r R, KR D DT Sg -> reqD DT (sR Sg r) (apR Sg R) ->
  RCutRe D Sg r R -> CutReR Sg (cut_vars D r R) R.
Proof.
  intros D Sg r R Hk Hreq H p Hp.
  assert (HLK : LK DT (drk D r) (apR Sg R)).
  { apply LK_rkok. exact (rkok_reqD DT _ _ _ Hreq (proj2 Hk r)). }
  unfold cut_vars in Hp. apply in_app_or in Hp as [Hp|Hp].
  - left. exact (abs_vars_bool DT _ Sg R HLK p Hp).
  - exact (H p Hp).
Qed.

(* [pkg_bind_rowE3] with the cut premise, at the re-choice. *)
Lemma pkg_bind_rowE3R : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  afr DT Sg R -> ldR D Sg R -> EvR (row_Var r) -> EvR R ->
  rocc_ex_row r R = false -> RCutRe D Sg r R ->
  r `in` frv_row R -> reqD DT (sR Sg r) (apR Sg R) ->
  exists s D' n' S2 rho, bind_rowD D r R n = Some (s, D', n') /\
    PkgF DT D (reB Sg (cut_vars D r R)) n s D' n' S2 /\
    RenN n n' rho /\ RenShape rho /\ sR rho r = row_Var r /\
    let R2 := nfR D (apR (bool_sub (cut_vars D r R)) R) in
    let b := scomp (bool_sub (abs_vars (drk D r) R2)) (bool_sub (cut_vars D r R)) in
    prf (apR (bool_sub (abs_vars (drk D r) R2)) R2) /\ atR n (apR (bool_sub (abs_vars (drk D r) R2)) R2) /\
    r `notin` frv_row (apR (bool_sub (abs_vars (drk D r) R2)) R2) /\
    (forall x, sT s x = sT (scomp (scomp (sbR r (apR rho (apR (bool_sub (abs_vars (drk D r) R2)) R2))) rho) b) x) /\
    (forall q, sR s q = sR (scomp (scomp (sbR r (apR rho (apR (bool_sub (abs_vars (drk D r) R2)) R2))) rho) b) q) /\
    (exists f g, LInvT n rho f /\ LInvR n rho g) /\
    (forall x, x `notin` ftv_fld_row (apR (bool_sub (abs_vars (drk D r) R2)) R2) -> sT rho x = typ_Var x).
Proof.
  intros D Sg r R n Hd Hs Hk Hr HR AR PR FR LR Hev HeR Hex Hrp Hin Hreq.
  set (ps := cut_vars D r R).
  assert (Hps : CutReR Sg ps R) by exact (RCutRe_cut D Sg r R Hk Hreq Hrp).
  set (Sg' := reB Sg ps).
  assert (Hs' : DsrtA D Sg') by exact (reB_DsrtA D Sg ps Hs).
  assert (Hk' : KR D DT Sg') by exact (reB_KR D DT Sg ps Hk (cutR_unit_bool Sg ps R Hps)).
  assert (Hps' : forall p, In p ps -> sT Sg' p = typ_Bool) by (intros p Hp; exact (reB_in Sg ps p Hp)).
  assert (Hchk : forallb (fun p => sat_b D (D p) typ_Bool) ps = true).
  { apply forallb_forall. intros p Hp. apply sat_b_iff.
    pose proof (proj1 Hk' p) as H. rewrite (Hps' p Hp) in H. exact H. }
  assert (Hu1 := bool_sub_T_cases ps). assert (Hu2 := bool_sub_R ps).
  assert (Hpfs : forall x, pf (sT (bool_sub ps) x))
    by (intros x; destruct (Hu1 x) as [Ex|Ex]; rewrite Ex; exact I).
  set (R1 := apR (bool_sub ps) R).
  assert (HR1 : prf R1)
    by exact (proj2 (pf_ap (bool_sub ps)) R HR (fun x _ => Hpfs x) (fun q _ => ltac:(rewrite Hu2; exact I))).
  assert (AR1 : atR n R1).
  { split; [ intros x Hx; exact (proj1 AR x (bs_ftv_in _ Hu1 Hu2 R x Hx))
           | intros q Hq; exact (proj2 AR q (bs_frv_in _ Hu1 Hu2 R q Hq)) ]. }
  assert (PR1 : psAr Sg R1) by exact (proj2 (psA_bs Sg ps) R HR PR).
  set (R2 := nfR D R1).
  assert (HR2 : prf R2) by exact (proj2 (pf_nf D) R1 HR1).
  assert (AR2 : atR n R2).
  { split; [ intros x Hx; exact (proj1 AR1 x (proj2 (nf_ftv_sub D) R1 x Hx))
           | intros q Hq; exact (proj2 AR1 q (proj2 (nf_frv_sub D) R1 q Hq)) ]. }
  assert (Hout : forall x, x `in` ftv_row R2 -> ~ In x ps)
    by (intros x Hx Hi; exact (bs_ftv_out DT ps x R Hi (proj2 (nf_ftv_sub D) R1 x Hx))).
  assert (PR2 : psAr Sg' R2) by exact (reB_psAr Sg ps R2 HR2 Hout (proj2 (psA_nf D Sg) R1 HR1 PR1)).
  assert (FR2 : afr DT Sg' R2)
    by exact (reB_afr DT Sg ps R2 HR2 Hout (proj2 (af_nf_re D Sg ps (proj2 Hk)) R HR PR LR Hps FR)).
  assert (LR2 : ldR D Sg' R2) by exact (reB_ldR DT Sg ps D R2 HR2 Hout (proj2 (ld_nf_re D Sg ps) R HR PR LR Hps)).
  assert (Hevps : forall p, In p ps -> ev p)
    by (intros p Hp; apply (proj1 HeR); exact (cut_vars_ftv _ _ _ _ Hp)).
  destruct (bool_sub_ok D ps Hevps Hchk) as (Hs0 & _ & _).
  assert (HeR2 : EvR R2) by (apply EvR_nfR; apply EvR_ap; assumption).
  assert (Hocc2 : r `notin` frv_row R2)
    by exact (proj2 (nf_norow_re D Sg r ps) R HR PR LR Hps Hex (fun p Hp => in_or_app _ _ _ (or_intror Hp))).
  assert (Hne : R2 <> row_Var r).
  { intros H. rewrite H in Hocc2. cbn [frv_row] in Hocc2. fsetdec. }
  assert (Heq2 : reqD DT (sR Sg' r) (apR Sg' R2)).
  { unfold Sg'. rewrite (reB_apR Sg ps R2 Hout). change (sR (reB Sg ps) r) with (sR Sg r).
    exact (reqD_trans _ _ _ _ Hreq (proj2 (cut_nf_teqD D Sg ps (proj2 Hk)) R HR PR LR Hps)). }
  destruct (pkg_bind_rowE DT D Sg' r R2 n Hd Hs' Hk' Hr HR2 AR2 PR2 FR2 LR2 Hev HeR2 Hocc2 Heq2)
    as (s & D' & n' & S2 & rho & E & Pk & Rr & Rs & Rrr & P0 & A0 & N0 & ET & ER & LI & FX).
  exists (scomp s (bool_sub ps)), D', n', S2, rho.
  refine (conj _ (conj _ (conj Rr (conj Rs (conj Rrr _))))).
  - unfold bind_rowD. rewrite (bind_row_occ_none DT D r R n Hin).
    rewrite (bind_row_nf_call D r R n R2 Hchk (proj2 (lack_pres_re D Sg n ps) R Hps LR) eq_refl Hne).
    rewrite E. reflexivity.
  - exact (PkgF_comp DT D Sg' n (bool_sub ps) D n Sg' s D' n' S2 (PkgF_bs DT D Sg' n ps Hd Hs' Hk' Hps') Pk).
  - cbv zeta. fold ps R1 R2. refine (conj P0 (conj A0 (conj N0 _))).
    set (A := scomp (sbR r (apR rho (apR (bool_sub (abs_vars (drk D r) R2)) R2))) rho).
    assert (EA : forall Y, apT s Y = apT A (apT (bool_sub (abs_vars (drk D r) R2)) Y)).
    { intros Y. rewrite (apT_comp A). unfold apT. apply (proj1 GoatSubst.ap_ext_mut).
      - intros x _. exact (ET x).
      - intros q _. exact (ER q). }
    refine (conj _ (conj _ (conj LI FX))).
    + intros x. change (apT s (sT (bool_sub ps) x) =
                        apT A (apT (bool_sub (abs_vars (drk D r) R2)) (sT (bool_sub ps) x))).
      exact (EA _).
    + intros q. change (apR s (sR (bool_sub ps) q) =
                        apR A (apR (bool_sub (abs_vars (drk D r) R2)) (sR (bool_sub ps) q))).
      rewrite !bool_sub_R. change (sR s q = apR A (sR (bool_sub (abs_vars (drk D r) R2)) q)).
      rewrite bool_sub_R, (ER q). change (apR A (sR (bool_sub (abs_vars (drk D r) R2)) q) = apR A (row_Var q)).
      rewrite bool_sub_R. reflexivity.
Qed.

(* [pkg_bind_rowE2E] with the cut premise, at the re-choice: the variable is the tail of
   its row, behind entries for labels its kind lacks. *)
Lemma pkg_bind_rowE2ER : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> prf R -> psAr Sg R -> ldR D Sg R -> spine_lacks D r R ->
  RCutRe D Sg r R -> reqD DT (sR Sg r) (apR Sg R) ->
  exists s, bind_rowD D r R n = Some (s, D, n) /\
    PkgF DT D (reB Sg (cut_vars D r R)) n s D n (reB Sg (cut_vars D r R)) /\ s = bool_sub (cut_vars D r R).
Proof.
  intros D Sg r R n Hd Hs Hk HR PR LR Hsp Hrp Hreq.
  set (ps := cut_vars D r R).
  assert (Hps : CutReR Sg ps R) by exact (RCutRe_cut D Sg r R Hk Hreq Hrp).
  assert (Hs' : DsrtA D (reB Sg ps)) by exact (reB_DsrtA D Sg ps Hs).
  assert (Hk' : KR D DT (reB Sg ps)) by exact (reB_KR D DT Sg ps Hk (cutR_unit_bool Sg ps R Hps)).
  assert (Hps' : forall p, In p ps -> sT (reB Sg ps) p = typ_Bool) by (intros p Hp; exact (reB_in Sg ps p Hp)).
  assert (Hchk : forallb (fun p => sat_b D (D p) typ_Bool) ps = true).
  { apply forallb_forall. intros p Hp. apply sat_b_iff.
    pose proof (proj1 Hk' p) as H. rewrite (Hps' p Hp) in H. exact H. }
  pose proof (spine_nf D Sg r ps R HR PR Hsp (spine_allabs DT Sg D r R Hsp Hreq)
                (fun p Hp => in_or_app _ _ _ (or_introl Hp))) as Hnf.
  exists (bool_sub ps). split.
  - unfold bind_rowD. rewrite (bind_row_tail_none D r R n (spine_tail D r R Hsp)).
    unfold bind_row_nf. fold ps. rewrite Hchk. cbv zeta.
    rewrite (proj2 (lack_pres_re D Sg n ps) R Hps LR), Hnf.
    destruct (Atom.eq_dec r r) as [_|Hn]; [ reflexivity | exfalso; apply Hn; reflexivity ].
  - exact (conj (PkgF_bs DT D (reB Sg ps) n ps Hd Hs' Hk' Hps') eq_refl).
Qed.

End Normal.
