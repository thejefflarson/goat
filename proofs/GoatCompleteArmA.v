(* Completeness of algorithm W, stage 7.8o (partial): the arm of the unifier that rewrites
   the second row to present a present front, at the fragment with absent entries
   (docs/design/phase7-proof-plan.md).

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

Require Import Goat.GoatCompleteBindA.

Section Sorted.

Variable DT : denv.

Lemma pkg_rewriteU : forall (D : denv) Sg R1 R2 l P T R1' n,
  DOk D n -> DsrtA D Sg -> KR D DT Sg -> row_head R1 = Some (l, P, T, R1') -> apT Sg P = typ_Unit ->
  req (apR Sg R1) (apR Sg R2) -> prf R2 -> atR n R2 -> psAr Sg R2 ->
  exists P' T' R2' s0 D0 n1 S2,
    rewrite_row l (side_av R1) D R2 n = Some (P', T', R2', s0, D0, n1) /\ PkgA DT Sg n s0 D0 n1 S2 /\
    apT S2 P' = typ_Unit /\ pf P' /\ atT n1 P' /\ pf T' /\ atT n1 T' /\ psA S2 T' /\
    prf R2' /\ atR n1 R2' /\ psAr S2 R2' /\
    teq (apT S2 T') (apT Sg T) /\ req (apR S2 R2') (apR Sg R1').
Proof.
  intros D Sg R1 R2 l P T R1' n Hd Ht Hk Hh HP Hreq HR AR PR.
  assert (HPt : teq (apT Sg P) typ_Unit) by (rewrite HP; apply teq_refl).
  destruct (rewrite_row_complete Sg R1 R2 l P T R1' D n DT Hh HPt Hreq Hd Hk (proj1 AR) (proj2 AR))
    as (P' & T' & R2' & s0 & D0 & n1 & S2 & E & Hk0 & Hn & Hd0 & Hf1 & Hf2 & HPP & HTT & HRR & Hcv0).
  destruct (rw_shapeA DT l (side_av R1) R2 D n P' T' R2' s0 D0 n1 (proj1 Ht) E) as (_ & Hrow0 & Hnum & Hsh0).
  assert (HPU : apT S2 P' = typ_Unit).
  { rewrite HP in HPP. exact (teq_Unit_inv _ (teq_sym _ _ HPP)). }
  assert (Hsh : s0 = sid \/ exists r, r `in` frv_row R2 /\ P' = typ_Var (ea n) /\ T' = typ_Var (ea (S n)) /\
     n1 = n + 3 /\
     s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2))))).
  { destruct Hsh0 as [-> | [(r & _ & HPb & _) | H]]; [ left; reflexivity | | right; exact H ].
    exfalso. subst P'. unfold apT in HPU. cbn [ap_typ] in HPU. discriminate HPU. }
  assert (Hsx : forall x, sT s0 x = typ_Var x).
  { intros x. destruct Hsh as [-> | (r & _ & _ & _ & _ & ->)]; reflexivity. }
  assert (Ht0 : DsrtA D0 S2).
  { refine (conj Hrow0 _). intros y Hy. pose proof (nq_oldA D n y Hd (Hnum y Hy)) as Hold.
    pose proof (Hf1 y Hold) as F. rewrite (Hsx y) in F.
    exact (teq_not_recordA _ _ F (proj2 Ht y (Hnum y Hy))). }
  assert (Hpk : PkgA DT Sg n s0 D0 n1 S2).
  { refine (conj Hn (conj Hd0 (conj (DsrtA_DrowW _ _ Ht0) (conj Hk0 (conj _ (conj _ Hcv0)))))).
    - intros x Hx. rewrite (Hsx x). refine (conj I (conj _ (conj I _))).
      + split; simpl; intros y Hy; [ | fsetdec ]. apply AtomSetFacts.singleton_iff in Hy. subst.
        exact (old_le n n1 _ Hn Hx).
      + rewrite <- (Hsx x). exact (Hf1 x Hx).
    - intros q Hq. destruct Hsh as [-> | (r & Hr & HP' & HT' & Hn1 & ->)].
      + cbn [sR sid idr]. refine (conj I (conj _ (conj I _))).
        * split; simpl; intros y Hy; [ fsetdec | ]. apply AtomSetFacts.singleton_iff in Hy. subst.
          exact (old_le n n1 _ Hn Hq).
        * exact (Hf2 q Hq).
      + cbn [sR sbR]. destruct (Atom.eq_dec q r) as [->|Hne].
        * subst P'. refine (conj _ (conj _ (conj _ _))).
          -- exact (conj I (conj I I)).
          -- rewrite Hn1. apply atR_maybe_mk; [ exact (atT_var DT (n + 3) n ltac:(lia)) | exact (atT_var DT (n + 3) (S n) ltac:(lia))
                                           | exact (atR_var DT (n + 3) (n + 2) ltac:(lia)) ].
          -- exact (conj (or_introl HPU) (conj I I)).
          -- pose proof (Hf2 r Hq) as Hf. cbn [sR sbR] in Hf. rewrite dec_same in Hf. exact Hf.
        * refine (conj I (conj _ (conj I _))).
          -- split; simpl; intros y Hy; [ fsetdec | ]. apply AtomSetFacts.singleton_iff in Hy. destruct Hy.
             exact (old_le n n1 _ Hn Hq).
          -- pose proof (Hf2 q Hq) as Hf. cbn [sR sbR] in Hf. rewrite (dec_diff _ _ _ _ _ Hne) in Hf. exact Hf. }
  destruct (rw_factsA DT l (side_av R1) Sg S2 s0 D0 n n1 Hpk R2 D P' T' R2' (proj1 Ht) E HR AR PR)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  exists P', T', R2', s0, D0, n1, S2. exact (conj E (conj Hpk (conj HPU (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 (conj HTT HRR)))))))))))).
Qed.

End Sorted.

(* The rows a recursive call of [unify_rD] receives are [nfR D2] of the substituted rests.
   Normalizing keeps a row in the fragment, over the same atoms, with presences [Unit] or
   [Bool] under [S]: it only drops entries. *)
Lemma nf_at : forall D n,
  (forall T, atT n T -> atT n (nfT D T)) /\ (forall R, atR n R -> atR n (nfR D R)).
Proof.
  intros D n. destruct (nf_fv_mut D) as [A B]. split.
  - intros T [H1 H2]. split; intros y Hy; [ apply H1; exact (proj1 (A T) y Hy) | apply H2; exact (proj2 (A T) y Hy) ].
  - intros R [H1 H2]. split; intros y Hy; [ apply H1; exact (proj1 (B R) y Hy) | apply H2; exact (proj2 (B R) y Hy) ].
Qed.

Lemma nf_pf_psA : forall D S,
  (forall T, pf T -> psA S T -> pf (nfT D T) /\ psA S (nfT D T)) /\
  (forall R, prf R -> psAr S R -> prf (nfR D R) /\ psAr S (nfR D R)).
Proof.
  intros D S. apply typ_row_mutind; cbn [nfT nfR pf prf psA psAr]; try (intros; split; assumption).
  - intros A IHA B IHB [PA PB] [SA SB]. destruct (IHA PA SA) as [A1 A2]. destruct (IHB PB SB) as [B1 B2].
    exact (conj (conj A1 B1) (conj A2 B2)).
  - intros R IH PR SR. exact (IH PR SR).
  - intros w A IH [PA Sp] SA. destruct (IH PA SA) as [A1 A2]. exact (conj (conj A1 (spn_nf D A w 0 Sp)) A2).
  - intros l T IHT R IHR [PT PR] [ST SR]. destruct (IHT PT ST) as [T1 T2]. destruct (IHR PR SR) as [R1 R2].
    exact (conj (conj T1 R1) (conj T2 R2)).
  - intros l P IHP T IHT R IHR [PP [PT PR]] [SP [ST SR]].
    destruct (IHT PT ST) as [T1 T2]. destruct (IHR PR SR) as [R1 R2].
    destruct (is_abs P && rlacksD D l (nfR D R)) eqn:Eb.
    + exact (conj R1 R2).
    + assert (HnP : nfT D P = P).
      { destruct (presA_shape S P PP SP) as [-> | [-> | (v & -> & _)]]; reflexivity. }
      rewrite HnP. exact (conj (conj PP (conj T1 R1)) (conj SP (conj T2 R2))).
Qed.
