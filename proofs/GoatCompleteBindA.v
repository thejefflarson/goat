(* Completeness of algorithm W, stage 7.8n (partial): the two binding steps of the
   unifier at the fragment with absent entries, returning [PkgB]
   (docs/design/phase7-proof-plan.md).

   [pkg_bind_propA] and [pkg_bind_rowA] are [pkg_bind_prop] and [pkg_bind_row]
   (GoatCompleteRfRows.v) with [psA] for [ps].  What [ps] gave them for nothing they
   take from the predicates of GoatCompleteAbsPreds.v:

   - the occurs check: a variable that occurs in a type of the fragment is read by
     [OccT]/[OccR] as an occurrence under present entries.  An occurrence in a
     presence position cannot be the variable bound to a type that is not a
     variable: its image is [Unit] or [Bool] and the type's head is not
     ([psA_ftv_ao], [psA_frv_aor]);
   - the field condition [fld] at the sort of the bound variable comes from [af]
     through [psA_fld].

   Two conditions of the algorithm stay hypotheses of the step: the type or row has no
   syntactic [Bool] presence ([na], which [bind_prop0] needs to read its live atoms
   as its atoms) and, for a row variable, no entry of a label its kind lacks is left
   to make absent ([abs_vars] is [nil]).

   [pkg_rewriteA] is the rewrite of the second row at an absent front.  It returns
   [PkgA] and not [PkgB]: the image of a row variable whose kind lacks the label is an
   entry [S2] makes absent with a fresh field variable behind it, which breaks the
   occurrence predicate ([occR_fresh_absent]).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatUnifySpec.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatSatTeq.
Require Import Goat.GoatCompleteRows.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteOcc.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatCompleteSide.
Require Import Goat.GoatCompleteRewriteA.
Require Import Goat.GoatSound.
Require Import Goat.GoatCompleteUnify.
Require Import Goat.GoatCompleteRewrite.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteSortsA.
Require Import Goat.GoatCompletePsA.
Require Import Goat.GoatCompletePsAUnify.
Require Import Goat.GoatCompleteAbsPreds.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

(* ---- the consumer side of the occurrence predicate ---- *)

(* A variable [S] sends to neither [Unit] nor [Bool] that occurs in a type of the
   fragment occurs outside a presence position: a presence is [Unit], [Bool] or a
   variable [S] sends to one of them. *)
Lemma psA_ftv_ao : forall S a, sT S a <> typ_Unit -> sT S a <> typ_Bool ->
  (forall T, pf T -> psA S T -> a `in` ftv_typ T -> ao (eq a) (fun _ => False) T) /\
  (forall R, prf R -> psAr S R -> a `in` ftv_row R -> aor (eq a) (fun _ => False) R).
Proof.
  intros S a Hu Hb. apply typ_row_mutind; simpl; try (intros; exfalso; fsetdec); try (intros; contradiction).
  - intros A IHA B IHB [HA HB] [PA PB] Hin. apply AtomSetFacts.union_iff in Hin.
    destruct Hin as [H|H]; [ left; exact (IHA HA PA H) | right; exact (IHB HB PB H) ].
  - intros R IH HR PR Hin. exact (IH HR PR Hin).
  - intros b _ _ Hin. apply AtomSetFacts.singleton_iff in Hin. symmetry. exact Hin.
  - intros w B IH [HB _] PB Hin. exact (IH HB PB Hin).
  - intros l T IHT R IHR [HT HR] [PT PR] Hin. apply AtomSetFacts.union_iff in Hin.
    destruct Hin as [H|H]; [ left; exact (IHT HT PT H) | right; exact (IHR HR PR H) ].
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] Hin.
    apply AtomSetFacts.union_iff in Hin. destruct Hin as [Hin|Hin].
    + exfalso. destruct (presA_shape S P HP PP) as [-> | [-> | [v [-> Hv]]]]; simpl in Hin; try fsetdec.
      apply AtomSetFacts.singleton_iff in Hin. subst v. destruct Hv as [Hv|Hv]; [ exact (Hu Hv) | exact (Hb Hv) ].
    + apply AtomSetFacts.union_iff in Hin. destruct Hin as [Hin|Hin];
        [ left; exact (IHT HT PT Hin) | right; exact (IHR HR PR Hin) ].
Qed.

(* A row variable occurs outside a presence position wherever it occurs: a presence
   of the fragment has no row variable. *)
Lemma psA_frv_aor : forall S q,
  (forall T, pf T -> psA S T -> q `in` frv_typ T -> ao (fun _ => False) (eq q) T) /\
  (forall R, prf R -> psAr S R -> q `in` frv_row R -> aor (fun _ => False) (eq q) R).
Proof.
  intros S q. apply typ_row_mutind; simpl; try (intros; exfalso; fsetdec); try (intros; contradiction).
  - intros A IHA B IHB [HA HB] [PA PB] Hin. apply AtomSetFacts.union_iff in Hin.
    destruct Hin as [H|H]; [ left; exact (IHA HA PA H) | right; exact (IHB HB PB H) ].
  - intros R IH HR PR Hin. exact (IH HR PR Hin).
  - intros w B IH [HB _] PB Hin. exact (IH HB PB Hin).
  - intros r _ _ Hin. apply AtomSetFacts.singleton_iff in Hin. symmetry. exact Hin.
  - intros l T IHT R IHR [HT HR] [PT PR] Hin. apply AtomSetFacts.union_iff in Hin.
    destruct Hin as [H|H]; [ left; exact (IHT HT PT H) | right; exact (IHR HR PR H) ].
  - intros l P IHP T IHT R IHR [HP [HT HR]] [PP [PT PR]] Hin.
    apply AtomSetFacts.union_iff in Hin. destruct Hin as [Hin|Hin].
    + exfalso. destruct (presA_shape S P HP PP) as [-> | [-> | [v [-> _]]]]; simpl in Hin; fsetdec.
    + apply AtomSetFacts.union_iff in Hin. destruct Hin as [Hin|Hin];
        [ left; exact (IHT HT PT Hin) | right; exact (IHR HR PR Hin) ].
Qed.

(* [bind_prop_occ]'s hypothesis from [OccT]: the variable bound to a type that is not a
   variable and is [teq] to it under [Sg] occurs under present entries if it occurs. *)
Lemma occT_ftv_po : forall Sg a T, pf T -> psA Sg T -> OccT Sg T -> (forall v, T <> typ_Var v) ->
  teq (sT Sg a) (apT Sg T) ->
  a `in` ftv_typ T -> po Sg (eq a) (fun _ => False) T.
Proof.
  intros Sg a T HT PT OT Hv Heq Hin.
  assert (Hne : sT Sg a <> typ_Unit /\ sT Sg a <> typ_Bool).
  { split; intros Hu; rewrite Hu in Heq; pose proof (teq_thead _ _ Heq) as Hh;
      destruct T; simpl in Hin; try fsetdec; try (exfalso; exact (Hv _ eq_refl));
      unfold apT in Hh; cbn [ap_typ thead_tag] in Hh; discriminate Hh. }
  exact (proj1 OT a (proj1 (psA_ftv_ao Sg a (proj1 Hne) (proj2 Hne)) T HT PT Hin)).
Qed.

Lemma occR_frv_pos : forall Sg r R, prf R -> psAr Sg R -> OccR Sg R -> (forall q, R <> row_Var q) ->
  r `in` frv_row R -> pos Sg (fun _ => False) (eq r) R.
Proof.
  intros Sg r R HR PR [_ [_ O3]] Hnv Hin.
  exact (O3 r (proj2 (psA_frv_aor Sg r) R HR PR Hin) Hnv).
Qed.

(* ---- a variable image satisfies the predicates ---- *)

Lemma OccT_var : forall S y, OccT S (typ_Var y).
Proof. intros S y. split; intros a H; exact H. Qed.

Lemma OccT_float : forall S, OccT S typ_Float.
Proof. intros S. split; intros a H; exact H. Qed.

Lemma OccR_var : forall S y, OccR S (row_Var y).
Proof.
  intros S y. refine (conj _ (conj _ _)); [ intros a H; exact H | intros a H; exact H | ].
  intros a _ Hnv. exfalso. exact (Hnv y eq_refl).
Qed.

(* The occurrence predicate does not hold of the entry [rewrite_row] gives a row
   variable whose kind lacks the label: the fresh field variable occurs only behind an
   entry [S] makes absent.  So [PkgB]'s occurrence half cannot be promised for the
   image of that row variable; [pkg_rewriteA] returns [PkgA]. *)
Lemma occR_fresh_absent : forall S l a b c, apT S (typ_Var a) = typ_Bool ->
  ~ OccR S (row_Maybe l (typ_Var a) (typ_Var b) (row_Var c)).
Proof.
  intros S l a b c Ha [O1 _]. pose proof (O1 b (or_introl eq_refl)) as H. simpl in H.
  destruct H as [[Hf _]|H]; [ | exact H ].
  rewrite Ha in Hf. discriminate Hf.
Qed.

(* ---- renamings carry the fragment with absent entries ---- *)

Section Sorted.

Variable DT : denv.

Lemma ren_psA_T : forall Sg S2 rho n n' T, RenN n n' rho -> pf T -> atT n T -> psA Sg T ->
  (forall x, x `in` ftv_typ T -> teq (sT Sg x) (apT S2 (sT rho x))) -> psA S2 (apT rho T).
Proof.
  intros Sg S2 rho n n' T (Hl & Rt & Rr) PT [A1 A2] PS Hf.
  apply (proj1 (psA_pull Sg S2 rho)); [ exact PT | exact PS | | ].
  - intros x Hx. destruct (Rt x (A1 x Hx)) as [(y & Ey & _)|Ef].
    + refine (conj (Hf x Hx) _). rewrite Ey. exact I.
    + refine (conj (Hf x Hx) _). rewrite Ef. exact I.
  - intros q Hq. destruct (Rr q (A2 q Hq)) as (q' & Eq' & _). rewrite Eq'. exact I.
Qed.

Lemma ren_psA_R : forall Sg S2 rho n n' R, RenN n n' rho -> prf R -> atR n R -> psAr Sg R ->
  (forall x, x `in` ftv_row R -> teq (sT Sg x) (apT S2 (sT rho x))) -> psAr S2 (apR rho R).
Proof.
  intros Sg S2 rho n n' R (Hl & Rt & Rr) PR [A1 A2] PS Hf.
  apply (proj2 (psA_pull Sg S2 rho)); [ exact PR | exact PS | | ].
  - intros x Hx. destruct (Rt x (A1 x Hx)) as [(y & Ey & _)|Ef].
    + refine (conj (Hf x Hx) _). rewrite Ey. exact I.
    + refine (conj (Hf x Hx) _). rewrite Ef. exact I.
  - intros q Hq. destruct (Rr q (A2 q Hq)) as (q' & Eq' & _). rewrite Eq'. exact I.
Qed.

(* The occurrence and field predicates of a renamed type, given those of the type. *)
Lemma ren_occ_T : forall Sg S2 rho n n' T, RenN n n' rho -> atT n T -> OccT Sg T -> af DT Sg T -> pf T ->
  (forall x, x `in` ftv_typ T -> teq (sT Sg x) (apT S2 (sT rho x))) ->
  (forall q, q `in` frv_typ T -> req (sR Sg q) (apR S2 (sR rho q))) ->
  OccT S2 (apT rho T) /\ af DT S2 (apT rho T).
Proof.
  intros Sg S2 rho n n' T (Hl & Rt & Rr) [A1 A2] OT FT HT Hf Hq.
  split.
  - refine (occT_pull Sg S2 rho T OT _ _).
    + intros x Hx. refine (conj (Hf x Hx) _). destruct (Rt x (A1 x Hx)) as [(y & Ey & _)|Ef];
        [ rewrite Ey; apply OccT_var | rewrite Ef; apply OccT_float ].
    + intros q Hq'. refine (conj (Hq q Hq') _). destruct (Rr q (A2 q Hq')) as (q' & Eq' & _). rewrite Eq'. apply OccR_var.
  - refine (proj1 (af_pull DT Sg S2 rho) T HT FT _ _).
    + intros x Hx. refine (conj (Hf x Hx) _). destruct (Rt x (A1 x Hx)) as [(y & Ey & _)|Ef];
        [ rewrite Ey; exact I | rewrite Ef; exact I ].
    + intros q Hq'. refine (conj (Hq q Hq') _). destruct (Rr q (A2 q Hq')) as (q' & Eq' & _). rewrite Eq'. exact I.
Qed.

Lemma ren_occ_R : forall Sg S2 rho n n' R, RenN n n' rho -> atR n R -> OccR Sg R -> afr DT Sg R -> prf R ->
  (forall x, x `in` ftv_row R -> teq (sT Sg x) (apT S2 (sT rho x))) ->
  (forall q, q `in` frv_row R -> req (sR Sg q) (apR S2 (sR rho q))) ->
  OccR S2 (apR rho R) /\ afr DT S2 (apR rho R).
Proof.
  intros Sg S2 rho n n' R (Hl & Rt & Rr) [A1 A2] OR FR HR Hf Hq.
  split.
  - refine (occR_pull Sg S2 rho R OR _ _).
    + intros x Hx. refine (conj (Hf x Hx) _). destruct (Rt x (A1 x Hx)) as [(y & Ey & _)|Ef];
        [ rewrite Ey; apply OccT_var | rewrite Ef; apply OccT_float ].
    + intros q Hq'. refine (conj (Hq q Hq') _). destruct (Rr q (A2 q Hq')) as (q' & Eq' & _). rewrite Eq'. apply OccR_var.
  - refine (proj2 (af_pull DT Sg S2 rho) R HR FR _ _).
    + intros x Hx. refine (conj (Hf x Hx) _). destruct (Rt x (A1 x Hx)) as [(y & Ey & _)|Ef];
        [ rewrite Ey; exact I | rewrite Ef; exact I ].
    + intros q Hq'. refine (conj (Hq q Hq') _). destruct (Rr q (A2 q Hq')) as (q' & Eq' & _). rewrite Eq'. exact I.
Qed.

(* ---- binding a type variable ---- *)

(* The step that binds [a] to [T] renamed by [rho]: the images of the old atoms are
   renamings, except [a], whose image is the renamed type; the images satisfy the
   predicates of [PkgB]. *)
Lemma pkg_close_TB : forall Sg S2 n n' a T rho s,
  RenN n n' rho -> old n a -> pf T -> atT n T -> psA Sg T -> OccT Sg T -> af DT Sg T ->
  a `notin` ftv_typ T ->
  (forall x, sT s x = apT (sbT a (apT rho T)) (sT rho x)) ->
  (forall q, sR s q = apR (sbT a (apT rho T)) (sR rho q)) ->
  (forall x, old n x -> teq (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, old n q -> req (sR Sg q) (apR S2 (sR s q))) ->
  (forall x, old n x -> pf (sT s x) /\ atT n' (sT s x) /\ psA S2 (sT s x) /\
     teq (sT Sg x) (apT S2 (sT s x))) /\
  (forall q, old n q -> prf (sR s q) /\ atR n' (sR s q) /\ psAr S2 (sR s q) /\
     req (sR Sg q) (apR S2 (sR s q))) /\
  (forall x, old n x -> OccT S2 (sT s x) /\ af DT S2 (sT s x)) /\
  (forall q, old n q -> OccR S2 (sR s q) /\ afr DT S2 (sR s q)).
Proof.
  intros Sg S2 n n' a T rho s Rho Ha HT AT PT OT FT Hna Hsx Hsr Fx Fr.
  pose proof Rho as (Hl & Rt & Rr).
  destruct (ren_ap_T DT n n' rho T Rho HT AT) as [P1 A1].
  assert (Hother : forall x, x `in` ftv_typ T -> sT s x = sT rho x).
  { intros x Hx. rewrite (Hsx x). destruct (Rt x (proj1 AT x Hx)) as [(y & Ey & Hy)|Ef].
    - rewrite Ey.
      change (apT (sbT a (apT rho T)) (typ_Var y)) with (sT (sbT a (apT rho T)) y). cbn [sT sbT].
      destruct (Atom.eq_dec y a) as [Hya|Hya]; [ exfalso | reflexivity ].
      destruct Hy as [Hyx|[m [H1 [H2 H3]]]].
      + apply Hna. rewrite <- Hya, Hyx. exact Hx.
      + exact (Ha m H1 (eq_trans (eq_sym Hya) H3)).
    - rewrite Ef. reflexivity. }
  assert (Hotherr : forall q, old n q -> sR s q = sR rho q).
  { intros q Hq. rewrite (Hsr q). destruct (Rr q Hq) as (q' & Eq' & _). rewrite Eq'.
    change (apR (sbT a (apT rho T)) (row_Var q')) with (sR (sbT a (apT rho T)) q'). reflexivity. }
  assert (PS : psA S2 (apT rho T)).
  { refine (ren_psA_T Sg S2 rho n n' T Rho HT AT PT _). intros x Hx.
    pose proof (Fx x (proj1 AT x Hx)) as F. rewrite (Hother x Hx) in F. exact F. }
  assert (HO : OccT S2 (apT rho T) /\ af DT S2 (apT rho T)).
  { refine (ren_occ_T Sg S2 rho n n' T Rho AT OT FT HT _ _).
    - intros x Hx. pose proof (Fx x (proj1 AT x Hx)) as F. rewrite (Hother x Hx) in F. exact F.
    - intros q Hq. pose proof (Fr q (proj2 AT q Hq)) as F. rewrite (Hotherr q (proj2 AT q Hq)) in F. exact F. }
  refine (conj _ (conj _ (conj _ _))).
  - intros x Hx. destruct (Rt x Hx) as [(y & Ey & Hy)|Ef].
    + pose proof (Fx x Hx) as F.
      assert (Esx : sT s x = if Atom.eq_dec y a then apT rho T else typ_Var y).
      { rewrite (Hsx x), Ey.
        change (apT (sbT a (apT rho T)) (typ_Var y)) with (sT (sbT a (apT rho T)) y). cbn [sT sbT]. reflexivity. }
      rewrite Esx in F |- *.
      revert F. destruct (Atom.eq_dec y a) as [Hya|Hya]; intro F.
      * exact (conj P1 (conj A1 (conj PS F))).
      * exact (conj I (conj (atT_V DT n' y (old_ren n n' x y Hl Hx Hy)) (conj I F))).
    + pose proof (Fx x Hx) as F.
      assert (Esx : sT s x = typ_Float) by (rewrite (Hsx x), Ef; reflexivity).
      rewrite Esx in F |- *. exact (conj I (conj (atT_float DT n') (conj I F))).
  - intros q Hq. destruct (Rr q Hq) as (q' & Eq' & Hq').
    assert (Esr : sR s q = row_Var q').
    { rewrite (Hsr q), Eq'.
      change (apR (sbT a (apT rho T)) (row_Var q')) with (sR (sbT a (apT rho T)) q'). reflexivity. }
    pose proof (Fr q Hq) as F. rewrite Esr in F |- *.
    exact (conj I (conj (atR_V DT n' q' (old_ren n n' q q' Hl Hq Hq')) (conj I F))).
  - intros x Hx. destruct (Rt x Hx) as [(y & Ey & Hy)|Ef].
    + assert (Esx : sT s x = if Atom.eq_dec y a then apT rho T else typ_Var y).
      { rewrite (Hsx x), Ey.
        change (apT (sbT a (apT rho T)) (typ_Var y)) with (sT (sbT a (apT rho T)) y). cbn [sT sbT]. reflexivity. }
      rewrite Esx. destruct (Atom.eq_dec y a) as [Hya|Hya]; [ exact HO | exact (conj (OccT_var S2 y) I) ].
    + assert (Esx : sT s x = typ_Float) by (rewrite (Hsx x), Ef; reflexivity).
      rewrite Esx. exact (conj (OccT_float S2) I).
  - intros q Hq. destruct (Rr q Hq) as (q' & Eq' & Hq').
    assert (Esr : sR s q = row_Var q').
    { rewrite (Hsr q), Eq'.
      change (apR (sbT a (apT rho T)) (row_Var q')) with (sR (sbT a (apT rho T)) q'). reflexivity. }
    rewrite Esr. exact (conj (OccR_var S2 q') I).
Qed.

(* A variable of sort [Any] or [Eq] bound to a type of the fragment with absent entries:
   the field condition comes from [af]. *)
Lemma pkg_bind_prop_aeA : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  OccT Sg T -> af DT Sg T -> na T = true ->
  a `notin` ftv_typ T -> (D a = k_Any \/ D a = k_Eq) -> teq (sT Sg a) (apT Sg T) ->
  exists s D' n' S2, bind_prop D a T n = Some (s, D', n') /\ PkgB DT Sg n s D' n' S2.
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT OT FT Hna Hocc HaE Heq.
  assert (Hlc : lcb 0 T = true) by exact (proj1 pf_lcb T HT 0).
  assert (Hfld : fld DT Sg (D a) T) by exact (proj1 (psA_fld DT Sg (D a) HaE) T HT PT FT).
  destruct (bind_prop0_sorted_complete false D DT Sg a T n Hd Hk Ha Hocc (proj1 AT) (proj2 AT)
              (fun q _ => cmpb_any_eq _ _ HaE) HT Hlc Hna Hfld Heq)
    as (s & D' & n' & S2 & E & Hk' & Hl & Hd' & Fx & Fr & _ & Cv).
  destruct (bind_prop_unfold D a T n s D' n' E Hna) as (sp & D1 & n1 & sr & Ep & Er & Es).
  assert (Holdl : forall b, In b (AtomSetImpl.elements (ftv_fld T)) -> old n b)
    by (intros b Hb; apply (proj1 AT); apply ftv_fld_sub; apply in_elts; exact Hb).
  assert (R1 : RenN n n1 sp) by exact (RenN_push _ _ _ _ _ _ _ Ep Holdl).
  assert (Holdr : forall q, In q (AtomSetImpl.elements (frv_fld T)) -> old n1 q).
  { intros q Hq. exact (old_le n n1 q (proj1 R1) (proj2 AT q (frv_fld_sub T q (proj1 (in_elts _ _) Hq)))). }
  assert (R2 : RenN n1 n' sr) by exact (RenN_push_r _ _ _ _ _ _ _ Er Holdr).
  assert (Rho : RenN n n' (scomp sr sp)) by exact (RenN_comp _ _ _ _ _ R1 R2).
  destruct (push_sort_facts _ _ _ _ _ _ _ Ep Holdl) as (_ & _ & _ & _ & P5 & _).
  destruct (push_sort_r_facts _ _ _ _ _ _ _ Er Holdr) as (Q1 & _ & Q3 & _ & _ & _ & _).
  assert (HD1a : D1 a = D a) by exact (P5 a Ha).
  assert (Hrow1 : DrowA D1) by exact (push_sort_drowA _ _ _ _ _ _ _ Ep (proj1 Hs) HaE).
  assert (Hrow' : DrowA D') by exact (push_sort_r_drowA _ _ _ _ _ _ _ Er Hrow1 (eq_ind_r (fun k => k = k_Any \/ k = k_Eq) HaE HD1a)).
  assert (Hcomp : apT sr (apT sp T) = apT (scomp sr sp) T) by exact (apT_comp sr sp T).
  rewrite Hcomp in Es.
  destruct (pkg_close_TB Sg S2 n n' a T (scomp sr sp) s Rho Ha HT AT PT OT FT Hocc
              (fun x => ltac:(rewrite Es; reflexivity)) (fun q => ltac:(rewrite Es; reflexivity))
              Fx (fun q Hq => ltac:(rewrite (Fr q Hq); apply req_refl))) as (Ct & Cr & Ot & Or).
  assert (HNN : NNA D' S2).
  { intros y Hy R.
    assert (HD'y : NQ (D1 y)).
    { change (NQ (dsort D' y)) in Hy. rewrite Q3 in Hy. exact Hy. }
    destruct (push_sort_sortsA _ _ _ _ _ _ _ Ep y) as [H1|H1].
    2: { rewrite H1 in HD'y. destruct HaE as [E1|E1]; rewrite E1 in HD'y; destruct HD'y as [Ez|Ez]; discriminate Ez. }
    rewrite H1 in HD'y.
    pose proof (nq_oldA D n y Hd HD'y) as Hyo.
    assert (Hya : y <> a).
    { intros ->. destruct HaE as [E1|E1]; rewrite E1 in HD'y; destruct HD'y as [Ez|Ez]; discriminate Ez. }
    assert (Hspy : sT sp y = typ_Var y).
    { refine (push_sort_keepsA _ _ _ _ _ _ _ Ep y _ Hyo).
      destruct HD'y as [Ez|Ez]; rewrite Ez; destruct HaE as [E1|E1]; rewrite E1; reflexivity. }
    assert (Hsy : sT s y = typ_Var y).
    { rewrite Es. change (apT (sbT a (apT (scomp sr sp) T)) (apT sr (sT sp y)) = typ_Var y).
      rewrite Hspy. change (apT sr (typ_Var y)) with (sT sr y). rewrite (Q1 y).
      change (apT (sbT a (apT (scomp sr sp) T)) (typ_Var y)) with (sT (sbT a (apT (scomp sr sp) T)) y).
      cbn [sT sbT]. destruct (Atom.eq_dec y a) as [E1|_]; [ exfalso; exact (Hya E1) | reflexivity ]. }
    pose proof (Fx y Hyo) as F. rewrite Hsy in F.
    exact (teq_not_recordA _ _ F (proj2 Hs y HD'y) R). }
  exists s, D', n', S2. refine (conj (bind_prop_of0 _ _ _ _ _ E) _).
  exact (conj (conj Hl (conj Hd' (conj (DsrtA_DrowW _ _ (conj Hrow' HNN)) (conj Hk' (conj Ct (conj Cr Cv)))))) (conj Ot Or)).
Qed.

(* A variable of sort [Numeric], [Literal] or [Quot] is bound to a scalar, which has no
   entry. *)
Lemma pkg_bind_prop_nlA : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  OccT Sg T -> af DT Sg T ->
  (forall v, T <> typ_Var v) -> (D a = k_Numeric \/ D a = k_Literal \/ D a = k_Quot) -> teq (sT Sg a) (apT Sg T) ->
  exists s D' n' S2, bind_prop D a T n = Some (s, D', n') /\ PkgB DT Sg n s D' n' S2.
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT OT FT Hv HaN Heq.
  assert (Hsat : sat DT (D a) (apT Sg T)) by exact (sat_teq DT (D a) _ _ Heq (proj1 Hk a)).
  assert (Hsc : (T = typ_Int /\ D a <> k_Quot) \/ T = typ_Float).
  { destruct T as [ | | | | | A B | R | x | i | B | w A ]; try (right; reflexivity);
      try (simpl in HT; contradiction); try (exfalso; exact (Hv _ eq_refl));
      try (exfalso; destruct HaN as [E|[E|E]]; rewrite E in Hsat; simpl in Hsat;
           first [ discriminate Hsat | contradiction | (destruct Hsat as [H|H]; discriminate H) ]; fail).
    - left. split; [ reflexivity | intros E; rewrite E in Hsat; simpl in Hsat; exact Hsat ].
    - exfalso. destruct HaN as [E|[E|E]]; rewrite E in Hsat; simpl in Hsat.
      + exact (teq_not_recordA _ _ Heq (proj2 Hs a (or_introl E)) (apR Sg R) eq_refl).
      + exact Hsat.
      + exact (teq_not_recordA _ _ Heq (proj2 Hs a (or_intror E)) (apR Sg R) eq_refl). }
  assert (Hsb : sat_b D (D a) T = true).
  { destruct Hsc as [[HT0 HQ]|HT0]; rewrite HT0; destruct HaN as [E|[E|E]]; rewrite E; first [ reflexivity | (exfalso; exact (HQ E)) ]. }
  assert (Hscl : T = typ_Int \/ T = typ_Float \/ T = typ_Bool \/ T = typ_Unit \/ T = typ_String)
    by (destruct Hsc as [[H _]|H]; [ left; exact H | right; left; exact H ]).
  exists (scomp (sbT a T) (scomp sid sid)), D, n, Sg. split.
  - exact (bind_prop_scalar D a T n Hscl Hsb).
  - refine (conj (conj (le_n n) (conj Hd (conj (DsrtA_DrowW _ _ Hs) (conj Hk (conj _ (conj _ (Cov_refl Sg))))))) (conj _ _)).
    + intros x Hx. change (pf (apT (sbT a T) (typ_Var x)) /\ atT n (apT (sbT a T) (typ_Var x)) /\
        psA Sg (apT (sbT a T) (typ_Var x)) /\ teq (sT Sg x) (apT Sg (apT (sbT a T) (typ_Var x)))).
      change (apT (sbT a T) (typ_Var x)) with (sT (sbT a T) x). cbn [sT sbT].
      destruct (Atom.eq_dec x a) as [->|Hne].
      * exact (conj HT (conj AT (conj PT Heq))).
      * refine (conj I (conj _ (conj I (teq_refl _)))). split; intros y Hy; simpl in Hy; [ | fsetdec ].
        apply AtomSetFacts.singleton_iff in Hy. subst. exact Hx.
    + intros q Hq. change (prf (apR (sbT a T) (row_Var q)) /\ atR n (apR (sbT a T) (row_Var q)) /\
        psAr Sg (apR (sbT a T) (row_Var q)) /\ req (sR Sg q) (apR Sg (apR (sbT a T) (row_Var q)))).
      change (apR (sbT a T) (row_Var q)) with (sR (sbT a T) q). cbn [sR sbT idr].
      refine (conj I (conj _ (conj I (req_refl _)))). split; intros y Hy; simpl in Hy; [ fsetdec | ].
      apply AtomSetFacts.singleton_iff in Hy. subst. exact Hq.
    + intros x Hx. change (OccT Sg (apT (sbT a T) (typ_Var x)) /\ af DT Sg (apT (sbT a T) (typ_Var x))).
      change (apT (sbT a T) (typ_Var x)) with (sT (sbT a T) x). cbn [sT sbT].
      destruct (Atom.eq_dec x a) as [->|Hne]; [ exact (conj OT FT) | exact (conj (OccT_var Sg x) I) ].
    + intros q Hq. change (OccR Sg (apR (sbT a T) (row_Var q)) /\ afr DT Sg (apR (sbT a T) (row_Var q))).
      change (apR (sbT a T) (row_Var q)) with (sR (sbT a T) q). cbn [sR sbT idr].
      exact (conj (OccR_var Sg q) I).
Qed.

(* A variable bound to a type of the fragment with absent entries that is not a
   variable.  [na] stays a hypothesis: the recursion's types carry a syntactic [Bool]
   presence once a presence variable has been decided absent. *)
Lemma pkg_bind_propA : forall (D : denv) Sg a T n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n a -> pf T -> atT n T -> psA Sg T ->
  OccT Sg T -> af DT Sg T -> na T = true -> (forall v, T <> typ_Var v) ->
  teq (sT Sg a) (apT Sg T) ->
  exists s D' n' S2, bind_prop D a T n = Some (s, D', n') /\ PkgB DT Sg n s D' n' S2.
Proof.
  intros D Sg a T n Hd Hs Hk Ha HT AT PT OT FT Hna Hv Heq.
  assert (Hocc : a `notin` ftv_typ T).
  { intros Hin. refine (bind_prop_occ Sg DT a T Hv (teq_teqD _ _ _ Heq) _ Hin).
    intros Hin'. exact (occT_ftv_po Sg a T HT PT OT Hv Heq Hin'). }
  destruct (D a) eqn:Eda.
  - exact (pkg_bind_prop_aeA D Sg a T n Hd Hs Hk Ha HT AT PT OT FT Hna Hocc (or_introl Eda) Heq).
  - exact (pkg_bind_prop_aeA D Sg a T n Hd Hs Hk Ha HT AT PT OT FT Hna Hocc (or_intror Eda) Heq).
  - exact (pkg_bind_prop_nlA D Sg a T n Hd Hs Hk Ha HT AT PT OT FT Hv (or_introl Eda) Heq).
  - exact (pkg_bind_prop_nlA D Sg a T n Hd Hs Hk Ha HT AT PT OT FT Hv (or_intror (or_introl Eda)) Heq).
  - exact (pkg_bind_prop_nlA D Sg a T n Hd Hs Hk Ha HT AT PT OT FT Hv (or_intror (or_intror Eda)) Heq).
Qed.

(* ---- binding a row variable ---- *)

Lemma pkg_close_RB : forall Sg S2 n n' r R rho s,
  RenN n n' rho -> old n r -> prf R -> atR n R -> psAr Sg R -> OccR Sg R -> afr DT Sg R ->
  r `notin` frv_row R ->
  (forall x, sT s x = apT (sbR r (apR rho R)) (sT rho x)) ->
  (forall q, sR s q = apR (sbR r (apR rho R)) (sR rho q)) ->
  (forall x, old n x -> teq (sT Sg x) (apT S2 (sT s x))) ->
  (forall q, old n q -> req (sR Sg q) (apR S2 (sR s q))) ->
  (forall x, old n x -> pf (sT s x) /\ atT n' (sT s x) /\ psA S2 (sT s x) /\
     teq (sT Sg x) (apT S2 (sT s x))) /\
  (forall q, old n q -> prf (sR s q) /\ atR n' (sR s q) /\ psAr S2 (sR s q) /\
     req (sR Sg q) (apR S2 (sR s q))) /\
  (forall x, old n x -> OccT S2 (sT s x) /\ af DT S2 (sT s x)) /\
  (forall q, old n q -> OccR S2 (sR s q) /\ afr DT S2 (sR s q)).
Proof.
  intros Sg S2 n n' r R rho s Rho Hr HR AR PR OR FR Hnot Hsx Hsr Fx Fr.
  pose proof Rho as (Hl & Rt & Rr).
  destruct (ren_ap_R DT n n' rho R Rho HR AR) as [P1 A1].
  assert (Hty : forall x, old n x -> sT s x = sT rho x).
  { intros x Hx. rewrite (Hsx x). destruct (Rt x Hx) as [(y & Ey & _)|Ef]; [ rewrite Ey | rewrite Ef ]; reflexivity. }
  assert (Hrow : forall q, q `in` frv_row R -> sR s q = sR rho q).
  { intros q Hq. rewrite (Hsr q). destruct (Rr q (proj2 AR q Hq)) as (q' & Eq' & Hq'). rewrite Eq'.
    change (apR (sbR r (apR rho R)) (row_Var q')) with (sR (sbR r (apR rho R)) q'). cbn [sR sbR].
    destruct (Atom.eq_dec q' r) as [Hqr|Hqr]; [ exfalso | reflexivity ].
    destruct Hq' as [->|[m [H1 [H2 H3]]]].
    - apply Hnot. rewrite <- Hqr. exact Hq.
    - exact (Hr m H1 (eq_trans (eq_sym Hqr) H3)). }
  assert (PS : psAr S2 (apR rho R)).
  { refine (ren_psA_R Sg S2 rho n n' R Rho HR AR PR _). intros x Hx.
    pose proof (Fx x (proj1 AR x Hx)) as F. rewrite (Hty x (proj1 AR x Hx)) in F. exact F. }
  assert (HO : OccR S2 (apR rho R) /\ afr DT S2 (apR rho R)).
  { refine (ren_occ_R Sg S2 rho n n' R Rho AR OR FR HR _ _).
    - intros x Hx. pose proof (Fx x (proj1 AR x Hx)) as F. rewrite (Hty x (proj1 AR x Hx)) in F. exact F.
    - intros q Hq. pose proof (Fr q (proj2 AR q Hq)) as F. rewrite (Hrow q Hq) in F. exact F. }
  refine (conj _ (conj _ (conj _ _))).
  - intros x Hx. destruct (Rt x Hx) as [(y & Ey & Hy)|Ef].
    + pose proof (Fx x Hx) as F. rewrite (Hty x Hx), Ey in F |- *.
      exact (conj I (conj (atT_V DT n' y (old_ren n n' x y Hl Hx Hy)) (conj I F))).
    + pose proof (Fx x Hx) as F. rewrite (Hty x Hx), Ef in F |- *.
      exact (conj I (conj (atT_float DT n') (conj I F))).
  - intros q Hq. destruct (Rr q Hq) as (q' & Eq' & Hq').
    pose proof (Fr q Hq) as F. rewrite (Hsr q), Eq' in F |- *.
    change (apR (sbR r (apR rho R)) (row_Var q')) with (sR (sbR r (apR rho R)) q') in F |- *.
    cbn [sR sbR] in F |- *.
    revert F. destruct (Atom.eq_dec q' r) as [Hqr|Hqr]; intro F.
    + exact (conj P1 (conj A1 (conj PS F))).
    + exact (conj I (conj (atR_V DT n' q' (old_ren n n' q q' Hl Hq Hq')) (conj I F))).
  - intros x Hx. destruct (Rt x Hx) as [(y & Ey & Hy)|Ef].
    + rewrite (Hty x Hx), Ey. exact (conj (OccT_var S2 y) I).
    + rewrite (Hty x Hx), Ef. exact (conj (OccT_float S2) I).
  - intros q Hq. destruct (Rr q Hq) as (q' & Eq' & Hq'). rewrite (Hsr q), Eq'.
    change (apR (sbR r (apR rho R)) (row_Var q')) with (sR (sbR r (apR rho R)) q'). cbn [sR sbR].
    destruct (Atom.eq_dec q' r) as [Hqr|Hqr]; [ exact HO | exact (conj (OccR_var S2 q') I) ].
Qed.

(* A row variable bound to a row of the fragment with absent entries that is not a
   variable.  The row has no entry of a label the kind of the variable lacks left to
   make absent ([abs_vars] is [nil]); the general case threads [bool_sub] through the
   renaming and is not done here. *)
Lemma pkg_bind_rowA : forall (D : denv) Sg r R n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> old n r -> prf R -> atR n R -> psAr Sg R ->
  OccR Sg R -> afr DT Sg R -> abs_vars (drk D r) R = nil ->
  (forall q, R = row_Var q -> q <> r) -> req (sR Sg r) (apR Sg R) ->
  exists s D' n' S2, bind_row D r R n = Some (s, D', n') /\ PkgB DT Sg n s D' n' S2.
Proof.
  intros D Sg r R n Hd Hae Hk Hr HR AR PR OR FR Hav Hvar Hreq.
  assert (Hnot : r `notin` frv_row R).
  { intros Hin. destruct R as [ | q | l T R' | l P T R' ].
    - simpl in Hin. fsetdec.
    - simpl in Hin. apply AtomSetFacts.singleton_iff in Hin. exact (Hvar q eq_refl Hin).
    - exact (bind_row_occ Sg D r _ (req_reqD D _ _ Hreq)
               (fun Hin' => occR_frv_pos Sg r _ HR PR OR (fun q E => ltac:(discriminate E)) Hin') Hin).
    - exact (bind_row_occ Sg D r _ (req_reqD D _ _ Hreq)
               (fun Hin' => occR_frv_pos Sg r _ HR PR OR (fun q E => ltac:(discriminate E)) Hin') Hin). }
  assert (Hlc : lcrb 0 R = true) by exact (proj2 pf_lcb R HR 0).
  assert (Hfld : frld DT Sg (rk_sort (drk D r)) R)
    by exact (proj2 (psA_fld DT Sg _ (proj1 Hae r)) R HR PR FR).
  destruct (bind_row0_sorted_complete false D DT Sg r R n Hd Hk Hr (proj1 AR) (proj2 AR) HR Hlc Hnot
              (fun q _ => cmpb_any_eq _ _ (proj1 Hae r))
              Hfld Hreq)
    as (s & D' & n' & S2 & E & Hk' & Hl & Hd' & Fx & Fr & Cv).
  destruct (bind_row_unfold D r R n s D' n' E Hav) as (sr & D1 & n1 & s' & Er & Ec & Es).
  assert (Holdr : forall q, In q (AtomSetImpl.elements (frv_fld_row R)) -> old n q)
    by (intros q Hq; apply (proj2 AR); apply frv_fld_row_sub; apply in_elts; exact Hq).
  assert (Rsr : RenN n n1 sr) by exact (RenN_push_r _ _ _ _ _ _ _ Er Holdr).
  destruct (push_sort_r_facts _ _ _ _ _ _ _ Er Holdr) as (Q1 & _ & Q3 & _ & Q5 & _ & _).
  assert (Hrsr : rren sr) by exact (conj Q1 Q5).
  assert (Hae1 : DrowA D1) by exact (push_sort_r_drowA _ _ _ _ _ _ _ Er (proj1 Hae) (proj1 Hae r)).
  assert (Hcase : exists sq D0 n0, rren sq /\ RenN n1 n0 sq /\ DrowA D0 /\ (forall y, D0 y = D1 y) /\
            bind_row_fin r (apR sr R) sq D0 n0 = Some (s', D', n')).
  { destruct (bind_row_core_unfold _ _ _ _ _ _ _ Ec) as [Ef|[q Ef]].
    - exists sid, D1, n1. exact (conj rren_sid (conj (RenN_id n1) (conj Hae1 (conj (fun y => eq_refl) Ef)))).
    - exists (sbR q (row_Var (ea n1))), (rupd D1 (ea n1) (rk_join (drk D1 r) (drk D1 q))), (S n1).
      exact (conj (rren_sbR q (ea n1)) (conj (RenN_tail n1 q)
               (conj (DrowA_rupd _ _ _ Hae1 (DrowA_join D1 r q Hae1)) (conj (fun y => eq_refl) Ef)))). }
  destruct Hcase as (sq & D0 & n0 & Hrsq & Rsq & Hae0 & HD0 & Ef).
  destruct (bind_row_fin_unfold _ _ _ _ _ _ _ _ Ef) as (sp & Epp & Es').
  assert (Holdp : forall c, In c (AtomSetImpl.elements (ftv_fld_row (apR sq (apR sr R)))) -> old n0 c).
  { intros c Hc. apply in_elts in Hc. apply ftv_fld_row_sub in Hc.
    rewrite (proj2 (ftv_rren sq Hrsq)), (proj2 (ftv_rren sr Hrsr)) in Hc.
    exact (old_le n n0 c (Nat.le_trans _ _ _ (proj1 Rsr) (proj1 Rsq)) (proj1 AR c Hc)). }
  assert (Rsp : RenN n0 n' sp) by exact (RenN_push _ _ _ _ _ _ _ Epp Holdp).
  assert (Hae' : DrowA D') by exact (push_sort_drowA _ _ _ _ _ _ _ Epp Hae0 (Hae0 r)).
  assert (Rsr' : RenN n n1 (scomp sr sid)) by exact (RenN_comp _ _ _ _ _ (RenN_id n) Rsr).
  assert (Rspq : RenN n1 n' (scomp sp sq)) by exact (RenN_comp _ _ _ _ _ Rsq Rsp).
  assert (Rho : RenN n n' (scomp (scomp sp sq) (scomp sr sid))) by exact (RenN_comp _ _ _ _ _ Rsr' Rspq).
  assert (HR1 : apR sp (apR sq (apR sr R)) = apR (scomp (scomp sp sq) (scomp sr sid)) R).
  { rewrite <- apR_comp, <- apR_comp, <- apR_comp, apR_id. reflexivity. }
  rewrite HR1 in Es'.
  assert (Hs : s = scomp (scomp (sbR r (apR (scomp (scomp sp sq) (scomp sr sid)) R)) (scomp sp sq))
                         (scomp sr sid)).
  { rewrite Es, Es'. reflexivity. }
  exists s, D', n', S2. refine (conj (bind_row_of0 _ _ _ _ _ E) _).
  destruct (pkg_close_RB Sg S2 n n' r R (scomp (scomp sp sq) (scomp sr sid)) s Rho Hr HR AR PR OR FR Hnot
              (fun x => ltac:(rewrite Hs, sT_comp3; reflexivity))
              (fun q => ltac:(rewrite Hs, sR_comp3; reflexivity))
              Fx Fr) as (Ct & Cr & Ot & Or).
  assert (HNN : NNA D' S2).
  { intros y Hy R'.
    destruct (push_sort_sortsA _ _ _ _ _ _ _ Epp y) as [H1|H1].
    2: { rewrite H1 in Hy. destruct (Hae0 r) as [E1|E1]; rewrite E1 in Hy; destruct Hy as [Ez|Ez]; discriminate Ez. }
    rewrite H1, (HD0 y) in Hy. change (NQ (dsort D1 y)) in Hy. rewrite Q3 in Hy.
    change (NQ (D y)) in Hy.
    pose proof (nq_oldA D n y Hd Hy) as Hyo.
    assert (Hyo0 : old n0 y) by exact (old_le n n0 y (Nat.le_trans _ _ _ (proj1 Rsr) (proj1 Rsq)) Hyo).
    assert (Hspy : sT sp y = typ_Var y).
    { refine (push_sort_keepsA _ _ _ _ _ _ _ Epp y _ Hyo0).
      assert (HD1y : NQ (D1 y)) by (change (NQ (dsort D1 y)); rewrite Q3; exact Hy).
      rewrite (HD0 y). destruct HD1y as [Ez|Ez]; rewrite Ez; destruct (Hae0 r) as [E1|E1]; rewrite E1; reflexivity. }
    assert (Hrho_y : sT (scomp (scomp sp sq) (scomp sr sid)) y = typ_Var y).
    { change (apT (scomp sp sq) (apT sr (typ_Var y)) = typ_Var y).
      change (apT sr (typ_Var y)) with (sT sr y). rewrite (proj1 Hrsr y).
      change (apT (scomp sp sq) (typ_Var y)) with (sT (scomp sp sq) y).
      change (sT (scomp sp sq) y) with (apT sp (sT sq y)). rewrite (proj1 Hrsq y).
      change (apT sp (typ_Var y)) with (sT sp y). exact Hspy. }
    assert (Hsy : sT s y = typ_Var y).
    { rewrite Hs, sT_comp3, Hrho_y.
      change (apT (sbR r (apR (scomp (scomp sp sq) (scomp sr sid)) R)) (typ_Var y)) with
        (sT (sbR r (apR (scomp (scomp sp sq) (scomp sr sid)) R)) y). reflexivity. }
    pose proof (Fx y Hyo) as F. rewrite Hsy in F.
    exact (teq_not_recordA _ _ F (proj2 Hae y Hy) R'). }
  exact (conj (conj Hl (conj Hd' (conj (DsrtA_DrowW _ _ (conj Hae' HNN)) (conj Hk' (conj Ct (conj Cr Cv)))))) (conj Ot Or)).
Qed.


(* The pieces [rewrite_row] returns are in the fragment, over the new supply, with every
   entry present under the extension [S2]. *)
Lemma rw_factsA : forall l av Sg S2 s0 D0 n n1, PkgA DT Sg n s0 D0 n1 S2 ->
  forall R D P' T' R', DrowA D -> rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
    prf R -> atR n R -> psAr Sg R ->
    pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\ prf R' /\ atR n1 R' /\ psAr S2 R'.
Proof.
  intros l av Sg S2 s0 D0 n n1 Hk.
  induction R as [ | r | l' T R IH | l' P T R IH ]; intros D P' T' R' HD E HR AR PR;
    cbn [rewrite_row] in E.
  - inversion E; subst. refine (conj I (conj _ (conj I (conj _ (conj I (conj I (conj _ I))))))).
    + apply atT_scalar; intros; simpl; fsetdec.
    + exact (atT_var DT _ _ (Nat.lt_succ_diag_r n)).
    + split; simpl; intros; fsetdec.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate | ]. cbn zeta in E.
    destruct (rk_lacks (drk D r) l) eqn:Hl; inversion E; subst.
    + refine (conj I (conj _ (conj I (conj _ (conj I (conj I (conj _ I))))))).
      * apply atT_scalar; intros; simpl; fsetdec.
      * exact (atT_var DT (n + 2) n ltac:(lia)).
      * exact (atR_var DT (n + 2) (S n) ltac:(lia)).
    + refine (conj I (conj _ (conj I (conj _ (conj I (conj I (conj _ I))))))).
      * exact (atT_var DT (n + 3) n ltac:(lia)).
      * exact (atT_var DT (n + 3) (S n) ltac:(lia)).
      * exact (atR_var DT (n + 3) (n + 2) ltac:(lia)).
  - destruct (Nat.eqb l l') eqn:Ell.
    + inversion E; subst. destruct HR as [HT HR']. destruct (atR_ext_inv DT _ _ _ _ AR) as [AT AR'].
      destruct PR as [PT PR'].
      destruct (pkg_apA_T DT _ _ _ _ _ _ _ Hk HT AT PT) as (A1 & A2 & A3). rewrite apT_id in A1, A2, A3.
      destruct (pkg_apA_R DT _ _ _ _ _ _ _ Hk HR' AR' PR') as (B1 & B2 & B3). rewrite apR_id in B1, B2, B3.
      refine (conj I (conj _ (conj A1 (conj A2 (conj A3 (conj B1 (conj B2 B3))))))).
      apply atT_scalar; intros; simpl; fsetdec.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate ].
      inversion E; subst. destruct HR as [HT HR']. destruct (atR_ext_inv DT _ _ _ _ AR) as [AT AR'].
      destruct PR as [PT PR'].
      destruct (IH D _ _ _ HD E1 HR' AR' PR') as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
      destruct (pkg_apA_T DT _ _ _ _ _ _ _ Hk HT AT PT) as (A1 & A2 & A3).
      refine (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj (conj A1 I6) (conj (atR_ext_mk _ _ _ _ A2 I7) (conj A3 I8)))))))).
  - destruct (Nat.eqb l l') eqn:Ell.
    + inversion E; subst. destruct HR as [HP [HT HR']]. destruct (atR_maybe_inv DT _ _ _ _ _ AR) as [AP [AT AR']].
      destruct PR as [PP [PT PR']].
      destruct (pkg_apA_T DT _ _ _ _ _ _ _ Hk HT AT PT) as (A1 & A2 & A3). rewrite apT_id in A1, A2, A3.
      destruct (pkg_apA_R DT _ _ _ _ _ _ _ Hk HR' AR' PR') as (B1 & B2 & B3). rewrite apR_id in B1, B2, B3.
      refine (conj HP (conj (atT_mono _ _ _ (proj1 Hk) AP) (conj A1 (conj A2 (conj A3 (conj B1 (conj B2 B3))))))).
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate ].
      inversion E; subst. destruct HR as [HP [HT HR']]. destruct (atR_maybe_inv DT _ _ _ _ _ AR) as [AP [AT AR']].
      destruct PR as [PP [PT PR']].
      destruct (IH D _ _ _ HD E1 HR' AR' PR') as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
      destruct (pkg_apA_R DT _ _ _ _ _ _ (row_Maybe l' P T R) Hk (conj HP (conj HT HR')) AR (conj PP (conj PT PR')))
        as (A1 & A2 & A3).
      destruct A1 as (A1P & A1T & _). destruct A3 as (A3P & A3T & _).
      destruct (atR_maybe_inv DT _ _ _ _ _ A2) as (A2P & A2T & _).
      refine (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj (conj A1P (conj A1T I6)) (conj (atR_maybe_mk _ _ _ _ _ A2P A2T I7) (conj A3P (conj A3T I8))))))))).
Qed.

(* What [rewrite_row] does to the substitution: nothing; or the row variable of the
   tail is bound to an entry for the label, absent from the start when the kind of the
   variable lacks the label, and with a presence variable otherwise.  The supply moves
   by 2 or 3.  As in [rw_shapeW], the [NQ] atoms of [D0] are those of [D] when no row
   variable has an [NQ] sort. *)
Lemma rw_shapeAW : forall l av R D n P' T' R' s0 D0 n1, DrowW D ->
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
  n <= n1 /\ DrowW D0 /\ (NRA D -> NRA D0) /\ (NRA D -> forall y, NQ (D0 y) -> NQ (D y)) /\
  (s0 = sid \/
   (exists r, r `in` frv_row R /\ P' = typ_Bool /\ T' = typ_Var (ea n) /\
      n1 = n + 2 /\ s0 = sbR r (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n))))) \/
   (exists r, r `in` frv_row R /\ P' = typ_Var (ea n) /\ T' = typ_Var (ea (S n)) /\
      n1 = n + 3 /\
      s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))))).
Proof.
  intros l av R. induction R as [ | r | l' T R IH | l' P T R IH ]; intros D n P' T' R' s0 D0 n1 HD E;
    cbn [rewrite_row] in E.
  - inversion E; subst. refine (conj _ (conj HD (conj (fun H => H) (conj (fun _ y H => H) (or_introl eq_refl))))). lia.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate | ]. cbn zeta in E.
    pose proof (HD r) as Hrs.
    destruct (rk_lacks (drk D r) l) eqn:Hl; inversion E; subst.
    + refine (conj _ (conj _ (conj _ (conj _ (or_intror (or_introl (ex_intro _ r (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))))).
      * lia.
      * apply DrowW_rupd; [ exact HD | exact Hrs ].
      * intros HN. apply NRA_rupd; [ exact HN | exact (HN r) ].
      * intros _ y H. exact H.
      * simpl. fsetdec.
    + refine (conj _ (conj _ (conj _ (conj _ (or_intror (or_intror (ex_intro _ r (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))))).
      * lia.
      * apply DrowW_rupd; [ intros q; cbn [upd drk]; apply HD | exact Hrs ].
      * intros HN. apply NRA_rupd; [ intros q; cbn [upd drk]; apply HN | exact (HN r) ].
      * intros HN y H. cbn [rupd upd dsort] in H. destruct (Atom.eq_dec y (ea (S n))) as [->|Hne].
        -- exfalso. exact (HN r H).
        -- exact H.
      * simpl. fsetdec.
  - destruct (Nat.eqb l l'); [ inversion E; subst; exact (conj (le_n _) (conj HD (conj (fun H => H) (conj (fun _ y H => H) (or_introl eq_refl))))) | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate ].
    inversion E; subst. destruct (IH _ _ _ _ _ _ _ _ HD E1) as (H1 & H2 & H2n & H2' & H3).
    refine (conj H1 (conj H2 (conj H2n (conj H2' _)))).
    destruct H3 as [H3|[(r & Hr & H3)|(r & Hr & H3)]]; [ left; exact H3 | right; left | right; right ];
      exists r; (split; [ simpl; fsetdec | exact H3 ]).
  - destruct (Nat.eqb l l'); [ inversion E; subst; exact (conj (le_n _) (conj HD (conj (fun H => H) (conj (fun _ y H => H) (or_introl eq_refl))))) | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate ].
    inversion E; subst. destruct (IH _ _ _ _ _ _ _ _ HD E1) as (H1 & H2 & H2n & H2' & H3).
    refine (conj H1 (conj H2 (conj H2n (conj H2' _)))).
    destruct H3 as [H3|[(r & Hr & H3)|(r & Hr & H3)]]; [ left; exact H3 | right; left | right; right ];
      exists r; (split; [ simpl; fsetdec | exact H3 ]).
Qed.

Lemma rw_shapeA : forall l av R D n P' T' R' s0 D0 n1, DrowA D ->
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
  n <= n1 /\ DrowA D0 /\ (forall y, NQ (D0 y) -> NQ (D y)) /\
  (s0 = sid \/
   (exists r, r `in` frv_row R /\ P' = typ_Bool /\ T' = typ_Var (ea n) /\
      n1 = n + 2 /\ s0 = sbR r (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n))))) \/
   (exists r, r `in` frv_row R /\ P' = typ_Var (ea n) /\ T' = typ_Var (ea (S n)) /\
      n1 = n + 3 /\
      s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))))).
Proof.
  intros l av R D n P' T' R' s0 D0 n1 HD E. apply DrowA_split in HD as [Hw Hn].
  destruct (rw_shapeAW l av R D n P' T' R' s0 D0 n1 Hw E) as (H1 & H2 & H3 & H4 & H5).
  exact (conj H1 (conj (proj2 (DrowA_split D0) (conj H2 (H3 Hn))) (conj (H4 Hn) H5))).
Qed.


(* ---- rewriting the second row to present an absent front ---- *)

(* The field of an absent front entry has the sort [Eq]. *)
Lemma afr_head : forall Sg R l P T R1', row_head R = Some (l, P, T, R1') -> afr DT Sg R ->
  apT Sg P = typ_Bool -> sat DT k_Eq (apT Sg T).
Proof.
  intros Sg R l P T R1' Hh FR HP. destruct R as [ | | l0 T0 R0 | l0 P0 T0 R0 ]; simpl in Hh;
    try discriminate; inversion Hh; subst.
  - unfold apT in HP. cbn [ap_typ] in HP. discriminate HP.
  - destruct FR as [FP _]. apply FP. rewrite HP. reflexivity.
Qed.

Lemma Bnd_apT : forall E F S T, Bnd E F S ->
  (forall x, x `in` ftv_typ (apT S T) -> E x) /\ (forall q, q `in` frv_typ (apT S T) -> F q).
Proof.
  intros E F S T (B1 & B2 & B3 & B4). split.
  - intros x Hx. destruct (ftv_ap_typ _ _ _ _ Hx) as [[b [_ H]]|[p [_ H]]]; [ exact (B1 b x H) | exact (B3 p x H) ].
  - intros q Hq. destruct (frv_ap_typ _ _ _ _ Hq) as [[b [_ H]]|[p [_ H]]]; [ exact (B2 b q H) | exact (B4 p q H) ].
Qed.

(* The step that rewrites the second row to present the label of an absent front: the
   rewrite succeeds when the pair is not the one the guard blocks ([SideOk]); [S2]
   reads the rewritten entry as the front's, or both are absent; the rests are equal. *)
Lemma pkg_rewriteA : forall (D : denv) Sg R1 R2 l P T R1' n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Bool ->
  req (apR Sg R1) (apR Sg R2) -> prf R2 -> atR n R2 -> psAr Sg R2 -> SideOk Sg R1 R2 ->
  sat DT k_Eq (apT Sg T) ->
  exists P' T' R2' s0 D0 n1 S2,
    rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgA DT Sg n s0 D0 n1 S2 /\
    ((teq (apT S2 P') typ_Bool /\ teq (apT S2 T') (apT Sg T)) \/ is_abs (apT S2 P') = true) /\
    pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\ req (apR S2 R2') (apR Sg R1').
Proof.
  intros D Sg R1 R2 l P T R1' n Hd Ht Hk Hh HP Hreq HR AR PR HS HsatT.
  assert (Hnn : rewrite_row l (side_av R1) D R2 n <> None).
  { apply rewrite_row_total. intros Hnil r Hr. unfold side_av.
    destruct (row_tail R1) as [q|] eqn:Hq.
    - destruct (Atom.eq_dec q r) as [->|Hne].
      + exfalso. exact (HS l P T R1' Hh HP Hnil r Hq Hr).
      + apply AtomSetFacts.not_mem_iff. intros Hin. apply Hne. fsetdec.
    - apply AtomSetFacts.not_mem_iff. intros Hin. fsetdec. }
  destruct (rewrite_row l (side_av R1) D R2 n) as [[[[[[P' T'] R2'] s0] D0] n1] | ] eqn:E;
    [ | contradiction ].
  assert (Hfront : req (apR Sg R2) (row_Maybe l typ_Bool (apT Sg T) (apR Sg R1'))).
  { apply req_sym in Hreq. eapply req_trans; [ exact Hreq | ].
    destruct R1 as [ | | l0 T0 R0 | l0 P0 T0 R0 ]; simpl in Hh; try discriminate;
      inversion Hh; subst.
    - unfold apT in HP. cbn [ap_typ] in HP. discriminate HP.
    - cbn [apR ap_row]. change (ap_typ (sT Sg) (sR Sg) P) with (apT Sg P). rewrite HP. apply req_refl. }
  assert (HF : forall r, r `in` frv_row R2 -> rk_lacks (drk D r) l = false ->
                 sat DT (rk_sort (drk D r)) (apT Sg T)).
  { intros r _ _. destruct (proj1 Ht r) as [E1|E1]; rewrite E1; [ apply sat_any | exact HsatT ]. }
  assert (HT0 : forall E F, Bnd E F Sg ->
                  (forall x, x `in` ftv_typ (apT Sg T) -> E x) /\ (forall q, q `in` frv_typ (apT Sg T) -> F q))
    by (intros E0 F0 HB; exact (Bnd_apT E0 F0 Sg T HB)).
  destruct (rewrite_row_frontA l (side_av R1) R2 D n DT Sg (apT Sg T) (apR Sg R1') Hd Hk (proj1 AR) (proj2 AR)
              Hfront HF HT0 P' T' R2' s0 D0 n1 E)
    as (S2 & HK2 & Hn & Hd2 & Hf1 & Hf2 & Hr & Hc & HCov).
  destruct (rw_shapeA l (side_av R1) R2 D n P' T' R2' s0 D0 n1 (proj1 Ht) E) as (_ & Hrow0 & Hnum & Hsh).
  assert (Hsx : forall x, sT s0 x = typ_Var x).
  { intros x. destruct Hsh as [-> | [(r & _ & _ & _ & _ & ->) | (r & _ & _ & _ & _ & ->)]]; reflexivity. }
  assert (Ht0 : DsrtA D0 S2).
  { refine (conj Hrow0 _). intros y Hy. pose proof (nq_oldA D n y Hd (Hnum y Hy)) as Hold.
    pose proof (Hf1 y Hold) as F. rewrite (Hsx y) in F.
    exact (teq_not_recordA _ _ F (proj2 Ht y (Hnum y Hy))). }
  assert (Hpk : PkgA DT Sg n s0 D0 n1 S2).
  { refine (conj Hn (conj Hd2 (conj (DsrtA_DrowW _ _ Ht0) (conj HK2 (conj _ (conj _ HCov)))))).
    - intros x Hx. rewrite (Hsx x). refine (conj I (conj _ (conj I _))).
      + split; simpl; intros y Hy; [ | fsetdec ]. apply AtomSetFacts.singleton_iff in Hy. subst.
        exact (old_le n n1 _ Hn Hx).
      + rewrite <- (Hsx x). exact (Hf1 x Hx).
    - intros q Hq. destruct Hsh as [Hs | [(r & Hr' & HP' & HT' & Hn1 & Hs) | (r & Hr' & HP' & HT' & Hn1 & Hs)]].
      + subst s0. cbn [sR sid idr]. refine (conj I (conj _ (conj I _))).
        * split; simpl; intros y Hy; [ fsetdec | ]. apply AtomSetFacts.singleton_iff in Hy. subst.
          exact (old_le n n1 _ Hn Hq).
        * exact (Hf2 q Hq).
      + subst s0. cbn [sR sbR]. destruct (Atom.eq_dec q r) as [->|Hne].
        * refine (conj _ (conj _ (conj _ _))).
          -- exact (conj I (conj I I)).
          -- rewrite Hn1. apply atR_maybe_mk; [ apply atT_scalar; intros; simpl; fsetdec
                                            | exact (atT_var DT (n + 2) n ltac:(lia))
                                            | exact (atR_var DT (n + 2) (S n) ltac:(lia)) ].
          -- refine (conj (or_intror _) (conj I I)). reflexivity.
          -- pose proof (Hf2 r Hq) as Hf. cbn [sR sbR] in Hf. rewrite dec_same in Hf. exact Hf.
        * refine (conj I (conj _ (conj I _))).
          -- split; simpl; intros y Hy; [ fsetdec | ]. apply AtomSetFacts.singleton_iff in Hy. destruct Hy.
             exact (old_le n n1 _ Hn Hq).
          -- pose proof (Hf2 q Hq) as Hf. cbn [sR sbR] in Hf. rewrite (dec_diff _ _ _ _ _ Hne) in Hf. exact Hf.
      + subst s0 P'. cbn [sR sbR]. destruct (Atom.eq_dec q r) as [->|Hne].
        * assert (HPb : apT S2 (typ_Var (ea n)) = typ_Bool).
          { destruct Hc as [[H1 _]|H1]; [ exact (teq_Bool_inv _ (teq_sym _ _ H1)) | exact (is_abs_Bool _ H1) ]. }
          refine (conj _ (conj _ (conj _ _))).
          -- exact (conj I (conj I I)).
          -- rewrite Hn1. apply atR_maybe_mk; [ exact (atT_var DT (n + 3) n ltac:(lia))
                                            | exact (atT_var DT (n + 3) (S n) ltac:(lia))
                                            | exact (atR_var DT (n + 3) (n + 2) ltac:(lia)) ].
          -- exact (conj (or_intror HPb) (conj I I)).
          -- pose proof (Hf2 r Hq) as Hf. cbn [sR sbR] in Hf. rewrite dec_same in Hf. exact Hf.
        * refine (conj I (conj _ (conj I _))).
          -- split; simpl; intros y Hy; [ fsetdec | ]. apply AtomSetFacts.singleton_iff in Hy. destruct Hy.
             exact (old_le n n1 _ Hn Hq).
          -- pose proof (Hf2 q Hq) as Hf. cbn [sR sbR] in Hf. rewrite (dec_diff _ _ _ _ _ Hne) in Hf. exact Hf. }
  destruct (rw_factsA l (side_av R1) Sg S2 s0 D0 n n1 Hpk R2 D P' T' R2' (proj1 Ht) E HR AR PR)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  exists P', T', R2', s0, D0, n1, S2.
  exact (conj eq_refl (conj Hpk (conj Hc (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 Hr))))))))))).
Qed.
End Sorted.
