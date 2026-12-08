(* Completeness of algorithm W, stage 7.8bs: the unifier never raises the number of atoms
   (docs/design/phase7-proof-plan.md, stage 7.8br item (1)).

   [unify_atoms_progress] reads W alone, with no derivation.  The atoms of a call are its
   type atoms and its row atoms, counted apart ([nu]); the images of a set of atoms under a
   substitution are [imgT]/[imgR].  For a successful [unify_tD]/[unify_rD] on inputs whose
   atoms are below the supply, [Prog] says: the result fixes every old atom outside the
   inputs, the images of the inputs hold only input atoms and atoms the call drew, their
   count is at most the inputs' count, and it is equal only when the result renames the
   inputs' atoms injectively to atoms ([RenInj]).  The count over a frame of other types
   follows ([Prog_widen]).

   The arms that draw atoms are the rewrite of a row onto its tail and onto [row_Empty].
   The rewrite onto a tail adds a presence, a field and a row atom and removes the tail;
   the presence call and the field call that follow are calls of a variable that the call
   does not mention ([vcall]), and each removes one atom.  The rest call is not a renaming,
   because the two rests end in different row atoms ([rest_tails]), or, when the first row
   ends in the tail itself, because the first rest still holds an entry for the label that
   the second rest lacks ([nbP]).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatSubst.
Require Import Goat.GoatSound.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferSub.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRf.
Require Import Goat.GoatCompleteBindRow.
Require Import Goat.GoatCompleteRfRows.
Require Import Goat.GoatCompleteBindN.
Require Import Goat.GoatCompleteFuel.
Require Import Goat.GoatCompleteUnify.
Require Import Stdlib.Lists.List.
Require Import Stdlib.micromega.Lia.
Import ListNotations.

Notation card := AtomSetImpl.cardinal.

(* ---- unions over a finite set ---- *)

Definition Ul (h : atom -> atoms) (l : list atom) : atoms :=
  fold_right (fun x acc => h x `union` acc) empty l.

Definition U (h : atom -> atoms) (A : atoms) : atoms := Ul h (AtomSetImpl.elements A).

Lemma Ul_iff : forall h l y, y `in` Ul h l <-> exists x, In x l /\ y `in` h x.
Proof.
  intros h l y. induction l as [|x l IH]; unfold Ul in *; cbn [fold_right].
  - split; [ intros H; fsetdec | intros (x & [] & _) ].
  - rewrite AtomSetFacts.union_iff, IH. split.
    + intros [H|(z & Hz & H)].
      * exists x. split; [ left; reflexivity | exact H ].
      * exists z. split; [ right; exact Hz | exact H ].
    + intros (z & [<-|Hz] & H); [ left; exact H | right; exists z; split; assumption ].
Qed.

Lemma in_elements : forall x A, In x (AtomSetImpl.elements A) <-> x `in` A.
Proof.
  intros x A. rewrite AtomSetFacts.elements_iff, SetoidList.InA_alt. split.
  - intros H. exists x. split; [ reflexivity | exact H ].
  - intros (y & <- & H). exact H.
Qed.

Lemma U_iff : forall h A y, y `in` U h A <-> exists x, x `in` A /\ y `in` h x.
Proof.
  intros h A y. unfold U. rewrite Ul_iff. split; intros (x & Hx & H); exists x;
    (split; [ apply in_elements; exact Hx | exact H ]).
Qed.

Lemma Ul_card : forall h l, (forall x, In x l -> card (h x) <= 1) -> card (Ul h l) <= length l.
Proof.
  intros h l. induction l as [|x l IH]; intros Hh; unfold Ul in *; cbn [fold_right length].
  - rewrite AtomSetProperties.empty_cardinal. lia.
  - pose proof (AtomSetProperties.union_cardinal_le (h x) (fold_right (fun x acc => h x `union` acc) empty l)).
    pose proof (Hh x (or_introl eq_refl)). pose proof (IH (fun y Hy => Hh y (or_intror Hy))). lia.
Qed.

Lemma Ul_card_eq : forall h l, (forall x, In x l -> card (h x) <= 1) -> card (Ul h l) = length l ->
  (forall x, In x l -> card (h x) = 1) /\
  (forall x x' y, In x l -> In x' l -> y `in` h x -> y `in` h x' -> x = x').
Proof.
  intros h l. induction l as [|x l IH]; intros Hh He.
  - split; [ intros x' [] | intros x' x'' y [] ].
  - unfold Ul in He. cbn [fold_right length] in He. fold (Ul h l) in He.
    pose proof (AtomSetProperties.union_cardinal_inter (h x) (Ul h l)) as Hi.
    pose proof (Hh x (or_introl eq_refl)) as H1.
    pose proof (Ul_card h l (fun y Hy => Hh y (or_intror Hy))) as H2.
    assert (Hx1 : card (h x) = 1) by lia.
    assert (Hl : card (Ul h l) = length l) by lia.
    assert (H0 : card (AtomSetImpl.inter (h x) (Ul h l)) = 0) by lia.
    apply AtomSetProperties.cardinal_Empty in H0.
    destruct (IH (fun y Hy => Hh y (or_intror Hy)) Hl) as [IH1 IH2].
    assert (Hd : forall x' y, In x' l -> y `in` h x -> y `in` h x' -> False).
    { intros x' y Hx' Hy Hy'. apply (H0 y). apply AtomSetFacts.inter_iff. split; [ exact Hy | ].
      apply Ul_iff. exists x'. split; assumption. }
    split.
    + intros z [<-|Hz]; [ exact Hx1 | exact (IH1 z Hz) ].
    + intros z z' y [<-|Hz] [<-|Hz'] Hy Hy'.
      * reflexivity.
      * exfalso. exact (Hd z' y Hz' Hy Hy').
      * exfalso. exact (Hd z y Hz Hy' Hy).
      * exact (IH2 z z' y Hz Hz' Hy Hy').
Qed.

Lemma U_card : forall h A, (forall x, x `in` A -> card (h x) <= 1) -> card (U h A) <= card A.
Proof.
  intros h A Hh. unfold U. rewrite (AtomSetImpl.cardinal_1 A).
  apply Ul_card. intros x Hx. apply Hh. apply in_elements. exact Hx.
Qed.

Lemma U_card_eq : forall h A, (forall x, x `in` A -> card (h x) <= 1) -> card (U h A) = card A ->
  (forall x, x `in` A -> card (h x) = 1) /\
  (forall x x' y, x `in` A -> x' `in` A -> y `in` h x -> y `in` h x' -> x = x').
Proof.
  intros h A Hh He. unfold U in He. rewrite (AtomSetImpl.cardinal_1 A) in He.
  destruct (Ul_card_eq h _ (fun x Hx => Hh x (proj1 (in_elements x A) Hx)) He) as [H1 H2].
  split.
  - intros x Hx. apply H1. apply in_elements. exact Hx.
  - intros x x' y Hx Hx'. apply H2; apply in_elements; assumption.
Qed.

Lemma U_mono : forall h A A', A [<=] A' -> U h A [<=] U h A'.
Proof.
  intros h A A' Hs y Hy. apply U_iff in Hy. destruct Hy as (x & Hx & Hy).
  apply U_iff. exists x. split; [ apply Hs; exact Hx | exact Hy ].
Qed.

(* ---- images of a set of atoms ---- *)

Definition imgT (s : sub) (A Q : atoms) : atoms :=
  U (fun x => ftv_typ (sT s x)) A `union` U (fun q => ftv_row (sR s q)) Q.
Definition imgR (s : sub) (A Q : atoms) : atoms :=
  U (fun x => frv_typ (sT s x)) A `union` U (fun q => frv_row (sR s q)) Q.

Definition nu (A Q : atoms) : nat := card A + card Q.

Lemma imgT_iff : forall s A Q y, y `in` imgT s A Q <->
  (exists x, x `in` A /\ y `in` ftv_typ (sT s x)) \/ (exists q, q `in` Q /\ y `in` ftv_row (sR s q)).
Proof. intros s A Q y. unfold imgT. rewrite AtomSetFacts.union_iff, !U_iff. reflexivity. Qed.

Lemma imgR_iff : forall s A Q y, y `in` imgR s A Q <->
  (exists x, x `in` A /\ y `in` frv_typ (sT s x)) \/ (exists q, q `in` Q /\ y `in` frv_row (sR s q)).
Proof. intros s A Q y. unfold imgR. rewrite AtomSetFacts.union_iff, !U_iff. reflexivity. Qed.

Lemma img_mono : forall s A Q A' Q', A [<=] A' -> Q [<=] Q' ->
  imgT s A Q [<=] imgT s A' Q' /\ imgR s A Q [<=] imgR s A' Q'.
Proof.
  intros s A Q A' Q' HA HQ. split; intros y Hy;
    [ apply imgT_iff in Hy; apply imgT_iff | apply imgR_iff in Hy; apply imgR_iff ];
    (destruct Hy as [(x & Hx & H)|(q & Hq & H)];
     [ left; exists x; split; [ apply HA; exact Hx | exact H ]
     | right; exists q; split; [ apply HQ; exact Hq | exact H ] ]).
Qed.

Lemma img_apT : forall s T,
  ftv_typ (apT s T) [=] imgT s (ftv_typ T) (frv_typ T) /\ frv_typ (apT s T) [=] imgR s (ftv_typ T) (frv_typ T).
Proof.
  intros s T. split; intros y; split; intros Hy.
  - apply imgT_iff. exact (ftv_ap_typ _ _ _ _ Hy).
  - apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)];
      [ exact (ftv_ap_in1 _ _ _ _ _ Hx H) | exact (ftv_ap_in2 _ _ _ _ _ Hq H) ].
  - apply imgR_iff. exact (frv_ap_typ _ _ _ _ Hy).
  - apply imgR_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)];
      [ exact (frv_ap_in1 _ _ _ _ _ Hx H) | exact (frv_ap_in2 _ _ _ _ _ Hq H) ].
Qed.

Lemma img_apR : forall s R,
  ftv_row (apR s R) [=] imgT s (ftv_row R) (frv_row R) /\ frv_row (apR s R) [=] imgR s (ftv_row R) (frv_row R).
Proof.
  intros s R.
  assert (E1 : ftv_row (apR s R) = ftv_typ (apT s (typ_Record R))) by reflexivity.
  assert (E2 : frv_row (apR s R) = frv_typ (apT s (typ_Record R))) by reflexivity.
  rewrite E1, E2. exact (img_apT s (typ_Record R)).
Qed.

Lemma sT_comp : forall s2 s1 x, sT (scomp s2 s1) x = apT s2 (sT s1 x).
Proof. reflexivity. Qed.

Lemma sR_comp : forall s2 s1 q, sR (scomp s2 s1) q = apR s2 (sR s1 q).
Proof. reflexivity. Qed.

Lemma img_comp : forall s2 s1 A Q,
  imgT (scomp s2 s1) A Q [=] imgT s2 (imgT s1 A Q) (imgR s1 A Q) /\
  imgR (scomp s2 s1) A Q [=] imgR s2 (imgT s1 A Q) (imgR s1 A Q).
Proof.
  intros s2 s1 A Q. split; intros y; split; intros Hy.
  - apply imgT_iff in Hy. apply imgT_iff.
    destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    + rewrite sT_comp in H. apply (proj1 (img_apT s2 (sT s1 x))) in H. apply imgT_iff in H.
      destruct H as [(b & Hb & H)|(p & Hp & H)].
      * left. exists b. split; [ apply imgT_iff; left; exists x; split; assumption | exact H ].
      * right. exists p. split; [ apply imgR_iff; left; exists x; split; assumption | exact H ].
    + rewrite sR_comp in H. apply (proj1 (img_apR s2 (sR s1 q))) in H. apply imgT_iff in H.
      destruct H as [(b & Hb & H)|(p & Hp & H)].
      * left. exists b. split; [ apply imgT_iff; right; exists q; split; assumption | exact H ].
      * right. exists p. split; [ apply imgR_iff; right; exists q; split; assumption | exact H ].
  - apply imgT_iff in Hy. apply imgT_iff.
    destruct Hy as [(b & Hb & H)|(p & Hp & H)].
    + apply imgT_iff in Hb. destruct Hb as [(x & Hx & Hb)|(q & Hq & Hb)].
      * left. exists x. split; [ exact Hx | ]. rewrite sT_comp.
        apply (proj1 (img_apT s2 (sT s1 x))). apply imgT_iff. left. exists b. split; assumption.
      * right. exists q. split; [ exact Hq | ]. rewrite sR_comp.
        apply (proj1 (img_apR s2 (sR s1 q))). apply imgT_iff. left. exists b. split; assumption.
    + apply imgR_iff in Hp. destruct Hp as [(x & Hx & Hp)|(q & Hq & Hp)].
      * left. exists x. split; [ exact Hx | ]. rewrite sT_comp.
        apply (proj1 (img_apT s2 (sT s1 x))). apply imgT_iff. right. exists p. split; assumption.
      * right. exists q. split; [ exact Hq | ]. rewrite sR_comp.
        apply (proj1 (img_apR s2 (sR s1 q))). apply imgT_iff. right. exists p. split; assumption.
  - apply imgR_iff in Hy. apply imgR_iff.
    destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    + rewrite sT_comp in H. apply (proj2 (img_apT s2 (sT s1 x))) in H. apply imgR_iff in H.
      destruct H as [(b & Hb & H)|(p & Hp & H)].
      * left. exists b. split; [ apply imgT_iff; left; exists x; split; assumption | exact H ].
      * right. exists p. split; [ apply imgR_iff; left; exists x; split; assumption | exact H ].
    + rewrite sR_comp in H. apply (proj2 (img_apR s2 (sR s1 q))) in H. apply imgR_iff in H.
      destruct H as [(b & Hb & H)|(p & Hp & H)].
      * left. exists b. split; [ apply imgT_iff; right; exists q; split; assumption | exact H ].
      * right. exists p. split; [ apply imgR_iff; right; exists q; split; assumption | exact H ].
  - apply imgR_iff in Hy. apply imgR_iff.
    destruct Hy as [(b & Hb & H)|(p & Hp & H)].
    + apply imgT_iff in Hb. destruct Hb as [(x & Hx & Hb)|(q & Hq & Hb)].
      * left. exists x. split; [ exact Hx | ]. rewrite sT_comp.
        apply (proj2 (img_apT s2 (sT s1 x))). apply imgR_iff. left. exists b. split; assumption.
      * right. exists q. split; [ exact Hq | ]. rewrite sR_comp.
        apply (proj2 (img_apR s2 (sR s1 q))). apply imgR_iff. left. exists b. split; assumption.
    + apply imgR_iff in Hp. destruct Hp as [(x & Hx & Hp)|(q & Hq & Hp)].
      * left. exists x. split; [ exact Hx | ]. rewrite sT_comp.
        apply (proj2 (img_apT s2 (sT s1 x))). apply imgR_iff. right. exists p. split; assumption.
      * right. exists q. split; [ exact Hq | ]. rewrite sR_comp.
        apply (proj2 (img_apR s2 (sR s1 q))). apply imgR_iff. right. exists p. split; assumption.
Qed.

Lemma img_sid : forall A Q, imgT sid A Q [=] A /\ imgR sid A Q [=] Q.
Proof.
  intros A Q. split; intros y; split; intros Hy.
  - apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)]; cbn [sT sR sid idt idr ftv_typ ftv_row] in H.
    + apply AtomSetFacts.singleton_iff in H. subst. exact Hx.
    + fsetdec.
  - apply imgT_iff. left. exists y. split; [ exact Hy | cbn; fsetdec ].
  - apply imgR_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)]; cbn [sT sR sid idt idr frv_typ frv_row] in H.
    + fsetdec.
    + apply AtomSetFacts.singleton_iff in H. subst. exact Hq.
  - apply imgR_iff. right. exists y. split; [ exact Hy | cbn; fsetdec ].
Qed.

(* ---- what a call promises ---- *)

Definition OldS (n : nat) (A : atoms) : Prop := forall x, x `in` A -> old n x.

Definition Base (n n' : nat) (s : sub) (A Q : atoms) : Prop :=
  n <= n' /\
  (forall x, old n x -> x `notin` A -> sT s x = typ_Var x) /\
  (forall q, old n q -> q `notin` Q -> sR s q = row_Var q) /\
  (forall y, y `in` imgT s A Q -> (y `in` A \/ ~ old n y) /\ old n' y) /\
  (forall y, y `in` imgR s A Q -> (y `in` Q \/ ~ old n y) /\ old n' y).

Definition RenInj (s : sub) (A Q : atoms) : Prop :=
  (forall x, x `in` A -> exists y, sT s x = typ_Var y) /\
  (forall q, q `in` Q -> exists q', sR s q = row_Var q') /\
  (forall x x', x `in` A -> x' `in` A -> sT s x = sT s x' -> x = x') /\
  (forall q q', q `in` Q -> q' `in` Q -> sR s q = sR s q' -> q = q').

Definition Cnt (s : sub) (A Q : atoms) : Prop :=
  nu (imgT s A Q) (imgR s A Q) <= nu A Q /\
  (nu (imgT s A Q) (imgR s A Q) = nu A Q -> RenInj s A Q).

Definition Prog (n n' : nat) (s : sub) (A Q : atoms) : Prop := Base n n' s A Q /\ Cnt s A Q.

Lemma not_old_mono : forall n n' y, n <= n' -> ~ old n' y -> ~ old n y.
Proof. intros n n' y Hl H Ho. exact (H (old_le n n' y Hl Ho)). Qed.

Lemma Base_widen : forall n n' s A Q A' Q', Base n n' s A Q -> A [<=] A' -> Q [<=] Q' ->
  OldS n A' -> OldS n Q' -> Base n n' s A' Q'.
Proof.
  intros n n' s A Q A' Q' (Hl & Fx & Fq & Ft & Fr) HA HQ OA OQ.
  refine (conj Hl (conj _ (conj _ (conj _ _)))).
  - intros x Hx Hn. apply Fx; [ exact Hx | fsetdec ].
  - intros q Hq Hn. apply Fq; [ exact Hq | fsetdec ].
  - intros y Hy. apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    + destruct (AtomSetProperties.In_dec x A) as [Hi|Hn].
      * destruct (Ft y (proj2 (imgT_iff s A Q y) (or_introl (ex_intro _ x (conj Hi H))))) as [[H1|H1] H2].
        -- exact (conj (or_introl (HA y H1)) H2).
        -- exact (conj (or_intror H1) H2).
      * rewrite (Fx x (OA x Hx) Hn) in H. cbn [ftv_typ] in H. apply AtomSetFacts.singleton_iff in H. subst y.
        exact (conj (or_introl Hx) (old_le n n' x Hl (OA x Hx))).
    + destruct (AtomSetProperties.In_dec q Q) as [Hi|Hn].
      * destruct (Ft y (proj2 (imgT_iff s A Q y) (or_intror (ex_intro _ q (conj Hi H))))) as [[H1|H1] H2].
        -- exact (conj (or_introl (HA y H1)) H2).
        -- exact (conj (or_intror H1) H2).
      * rewrite (Fq q (OQ q Hq) Hn) in H. cbn [ftv_row] in H. fsetdec.
  - intros y Hy. apply imgR_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    + destruct (AtomSetProperties.In_dec x A) as [Hi|Hn].
      * destruct (Fr y (proj2 (imgR_iff s A Q y) (or_introl (ex_intro _ x (conj Hi H))))) as [[H1|H1] H2].
        -- exact (conj (or_introl (HQ y H1)) H2).
        -- exact (conj (or_intror H1) H2).
      * rewrite (Fx x (OA x Hx) Hn) in H. cbn [frv_typ] in H. fsetdec.
    + destruct (AtomSetProperties.In_dec q Q) as [Hi|Hn].
      * destruct (Fr y (proj2 (imgR_iff s A Q y) (or_intror (ex_intro _ q (conj Hi H))))) as [[H1|H1] H2].
        -- exact (conj (or_introl (HQ y H1)) H2).
        -- exact (conj (or_intror H1) H2).
      * rewrite (Fq q (OQ q Hq) Hn) in H. cbn [frv_row] in H. apply AtomSetFacts.singleton_iff in H. subst y.
        exact (conj (or_introl Hq) (old_le n n' q Hl (OQ q Hq))).
Qed.

Lemma Base_comp : forall n n1 n2 s1 s2 A Q A' Q',
  Base n n1 s1 A Q -> Base n1 n2 s2 A' Q' ->
  imgT s1 A Q [<=] A' -> imgR s1 A Q [<=] Q' ->
  (forall y, y `in` A' -> y `in` imgT s1 A Q \/ ~ old n y) ->
  (forall y, y `in` Q' -> y `in` imgR s1 A Q \/ ~ old n y) ->
  Base n n2 (scomp s2 s1) A Q.
Proof.
  intros n n1 n2 s1 s2 A Q A' Q' (Hl1 & Fx1 & Fq1 & Ft1 & Fr1) (Hl2 & Fx2 & Fq2 & Ft2 & Fr2) HA HQ BA BQ.
  refine (conj (Nat.le_trans _ _ _ Hl1 Hl2) (conj _ (conj _ (conj _ _)))).
  - intros x Hx Hn. rewrite sT_comp, (Fx1 x Hx Hn). apply (Fx2 x (old_le n n1 x Hl1 Hx)).
    intros Hi. destruct (BA x Hi) as [Hm|Hm]; [ | exact (Hm Hx) ].
    destruct (Ft1 x Hm) as [[H|H] _]; [ exact (Hn H) | exact (H Hx) ].
  - intros q Hq Hn. rewrite sR_comp, (Fq1 q Hq Hn). apply (Fq2 q (old_le n n1 q Hl1 Hq)).
    intros Hi. destruct (BQ q Hi) as [Hm|Hm]; [ | exact (Hm Hq) ].
    destruct (Fr1 q Hm) as [[H|H] _]; [ exact (Hn H) | exact (H Hq) ].
  - intros y Hy. apply (proj1 (img_comp s2 s1 A Q)) in Hy.
    apply (proj1 (img_mono s2 _ _ _ _ HA HQ)) in Hy. destruct (Ft2 y Hy) as [[H|H] H2]; split; try exact H2.
    + destruct (BA y H) as [Hm|Hm]; [ exact (proj1 (Ft1 y Hm)) | right; exact Hm ].
    + right. exact (not_old_mono n n1 y Hl1 H).
  - intros y Hy. apply (proj2 (img_comp s2 s1 A Q)) in Hy.
    apply (proj2 (img_mono s2 _ _ _ _ HA HQ)) in Hy. destruct (Fr2 y Hy) as [[H|H] H2]; split; try exact H2.
    + destruct (BQ y H) as [Hm|Hm]; [ exact (proj1 (Fr1 y Hm)) | right; exact Hm ].
    + right. exact (not_old_mono n n1 y Hl1 H).
Qed.

Lemma Base_comp_eq : forall n n1 n2 s1 s2 A Q,
  Base n n1 s1 A Q -> Base n1 n2 s2 (imgT s1 A Q) (imgR s1 A Q) -> Base n n2 (scomp s2 s1) A Q.
Proof.
  intros n n1 n2 s1 s2 A Q B1 B2.
  refine (Base_comp _ _ _ _ _ _ _ _ _ B1 B2 _ _ _ _);
    [ intros y H; exact H | intros y H; exact H | intros y H; left; exact H | intros y H; left; exact H ].
Qed.

Lemma card_diff_add : forall A A', A [<=] A' -> card A' = card A + card (AtomSetImpl.diff A' A).
Proof.
  intros A A' Hs. pose proof (AtomSetProperties.diff_inter_cardinal A' A) as H.
  assert (E : AtomSetImpl.inter A' A [=] A) by fsetdec.
  rewrite (AtomSetProperties.Equal_cardinal E) in H. lia.
Qed.

Lemma RenInj_widen : forall n n' s A Q A' Q', Base n n' s A Q -> RenInj s A Q -> OldS n A' -> OldS n Q' ->
  RenInj s A' Q'.
Proof.
  intros n n' s A Q A' Q' (Hl & Fx & Fq & Ft & Fr) (R1 & R2 & R3 & R4) OA OQ.
  assert (Gx : forall x, x `in` A' -> x `notin` A -> sT s x = typ_Var x) by (intros x Hx Hn; exact (Fx x (OA x Hx) Hn)).
  assert (Gq : forall q, q `in` Q' -> q `notin` Q -> sR s q = row_Var q) by (intros q Hq Hn; exact (Fq q (OQ q Hq) Hn)).
  assert (Nx : forall x x', x `in` A' -> x `notin` A -> x' `in` A -> sT s x' = typ_Var x -> False).
  { intros x x' Hx Hn Hx' E. assert (Hi : x `in` imgT s A Q).
    { apply imgT_iff. left. exists x'. split; [ exact Hx' | rewrite E; cbn; fsetdec ]. }
    destruct (Ft x Hi) as [[H|H] _]; [ exact (Hn H) | exact (H (OA x Hx)) ]. }
  assert (Nq : forall q q', q `in` Q' -> q `notin` Q -> q' `in` Q -> sR s q' = row_Var q -> False).
  { intros q q' Hq Hn Hq' E. assert (Hi : q `in` imgR s A Q).
    { apply imgR_iff. right. exists q'. split; [ exact Hq' | rewrite E; cbn; fsetdec ]. }
    destruct (Fr q Hi) as [[H|H] _]; [ exact (Hn H) | exact (H (OQ q Hq)) ]. }
  refine (conj _ (conj _ (conj _ _))).
  - intros x Hx. destruct (AtomSetProperties.In_dec x A) as [Hi|Hn]; [ exact (R1 x Hi) | exists x; exact (Gx x Hx Hn) ].
  - intros q Hq. destruct (AtomSetProperties.In_dec q Q) as [Hi|Hn]; [ exact (R2 q Hi) | exists q; exact (Gq q Hq Hn) ].
  - intros x x' Hx Hx' E.
    destruct (AtomSetProperties.In_dec x A) as [Hi|Hn]; destruct (AtomSetProperties.In_dec x' A) as [Hi'|Hn'].
    + exact (R3 x x' Hi Hi' E).
    + rewrite (Gx x' Hx' Hn') in E. exfalso. exact (Nx x' x Hx' Hn' Hi E).
    + rewrite (Gx x Hx Hn) in E. exfalso. exact (Nx x x' Hx Hn Hi' (eq_sym E)).
    + rewrite (Gx x Hx Hn), (Gx x' Hx' Hn') in E. injection E as E. exact E.
  - intros q q' Hq Hq' E.
    destruct (AtomSetProperties.In_dec q Q) as [Hi|Hn]; destruct (AtomSetProperties.In_dec q' Q) as [Hi'|Hn'].
    + exact (R4 q q' Hi Hi' E).
    + rewrite (Gq q' Hq' Hn') in E. exfalso. exact (Nq q' q Hq' Hn' Hi E).
    + rewrite (Gq q Hq Hn) in E. exfalso. exact (Nq q q' Hq Hn Hi' (eq_sym E)).
    + rewrite (Gq q Hq Hn), (Gq q' Hq' Hn') in E. injection E as E. exact E.
Qed.

(* Widening keeps the count: the atoms outside the inputs map to themselves. *)
Lemma img_widen_sub : forall n n' s A Q A' Q', Base n n' s A Q -> OldS n A' -> OldS n Q' ->
  imgT s A' Q' [<=] imgT s A Q `union` AtomSetImpl.diff A' A /\
  imgR s A' Q' [<=] imgR s A Q `union` AtomSetImpl.diff Q' Q.
Proof.
  intros n n' s A Q A' Q' (Hl & Fx & Fq & _ & _) OA OQ. split; intros y Hy.
  - apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    + destruct (AtomSetProperties.In_dec x A) as [Hi|Hn].
      * apply AtomSetFacts.union_iff. left. apply imgT_iff. left. exists x. split; assumption.
      * rewrite (Fx x (OA x Hx) Hn) in H. cbn [ftv_typ] in H. apply AtomSetFacts.singleton_iff in H. subst y. fsetdec.
    + destruct (AtomSetProperties.In_dec q Q) as [Hi|Hn].
      * apply AtomSetFacts.union_iff. left. apply imgT_iff. right. exists q. split; assumption.
      * rewrite (Fq q (OQ q Hq) Hn) in H. cbn [ftv_row] in H. fsetdec.
  - apply imgR_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    + destruct (AtomSetProperties.In_dec x A) as [Hi|Hn].
      * apply AtomSetFacts.union_iff. left. apply imgR_iff. left. exists x. split; assumption.
      * rewrite (Fx x (OA x Hx) Hn) in H. cbn [frv_typ] in H. fsetdec.
    + destruct (AtomSetProperties.In_dec q Q) as [Hi|Hn].
      * apply AtomSetFacts.union_iff. left. apply imgR_iff. right. exists q. split; assumption.
      * rewrite (Fq q (OQ q Hq) Hn) in H. cbn [frv_row] in H. apply AtomSetFacts.singleton_iff in H. subst y. fsetdec.
Qed.

Lemma nu_widen : forall n n' s A Q A' Q', Base n n' s A Q -> A [<=] A' -> Q [<=] Q' -> OldS n A' -> OldS n Q' ->
  nu (imgT s A' Q') (imgR s A' Q') + nu A Q <= nu (imgT s A Q) (imgR s A Q) + nu A' Q'.
Proof.
  intros n n' s A Q A' Q' B HA HQ OA OQ.
  destruct (img_widen_sub n n' s A Q A' Q' B OA OQ) as [H1 H2].
  pose proof (AtomSetProperties.subset_cardinal H1) as C1.
  pose proof (AtomSetProperties.subset_cardinal H2) as C2.
  pose proof (AtomSetProperties.union_cardinal_le (imgT s A Q) (AtomSetImpl.diff A' A)).
  pose proof (AtomSetProperties.union_cardinal_le (imgR s A Q) (AtomSetImpl.diff Q' Q)).
  pose proof (card_diff_add A A' HA). pose proof (card_diff_add Q Q' HQ). unfold nu. lia.
Qed.

Lemma Cnt_widen : forall n n' s A Q A' Q', Base n n' s A Q -> Cnt s A Q -> A [<=] A' -> Q [<=] Q' ->
  OldS n A' -> OldS n Q' -> Cnt s A' Q'.
Proof.
  intros n n' s A Q A' Q' B [C1 C2] HA HQ OA OQ.
  pose proof (nu_widen n n' s A Q A' Q' B HA HQ OA OQ) as W. split.
  - lia.
  - intros E. exact (RenInj_widen n n' s A Q A' Q' B (C2 ltac:(lia)) OA OQ).
Qed.

(* The strict form: a call that lowers the count of its inputs lowers that of a frame. *)
Lemma lt_widen : forall n n' s A Q A' Q', Base n n' s A Q -> A [<=] A' -> Q [<=] Q' ->
  OldS n A' -> OldS n Q' -> nu (imgT s A Q) (imgR s A Q) < nu A Q ->
  nu (imgT s A' Q') (imgR s A' Q') < nu A' Q'.
Proof. intros n n' s A Q A' Q' B HA HQ OA OQ H. pose proof (nu_widen n n' s A Q A' Q' B HA HQ OA OQ). lia. Qed.

Lemma Prog_widen : forall n n' s A Q A' Q', Prog n n' s A Q -> A [<=] A' -> Q [<=] Q' ->
  OldS n A' -> OldS n Q' -> Prog n n' s A' Q'.
Proof.
  intros n n' s A Q A' Q' [B C] HA HQ OA OQ.
  exact (conj (Base_widen n n' s A Q A' Q' B HA HQ OA OQ) (Cnt_widen n n' s A Q A' Q' B C HA HQ OA OQ)).
Qed.

Lemma nu_eq : forall A Q A' Q', A [=] A' -> Q [=] Q' -> nu A Q = nu A' Q'.
Proof.
  intros A Q A' Q' H1 H2. unfold nu.
  rewrite (AtomSetProperties.Equal_cardinal H1), (AtomSetProperties.Equal_cardinal H2). reflexivity.
Qed.

Lemma nu_comp : forall s2 s1 A Q,
  nu (imgT (scomp s2 s1) A Q) (imgR (scomp s2 s1) A Q) =
  nu (imgT s2 (imgT s1 A Q) (imgR s1 A Q)) (imgR s2 (imgT s1 A Q) (imgR s1 A Q)).
Proof. intros s2 s1 A Q. destruct (img_comp s2 s1 A Q) as [H1 H2]. exact (nu_eq _ _ _ _ H1 H2). Qed.

Lemma RenInj_comp : forall s2 s1 A Q, RenInj s1 A Q -> RenInj s2 (imgT s1 A Q) (imgR s1 A Q) ->
  RenInj (scomp s2 s1) A Q.
Proof.
  intros s2 s1 A Q (R1 & R2 & R3 & R4) (S1 & S2 & S3 & S4).
  assert (Ix : forall x y, x `in` A -> sT s1 x = typ_Var y -> y `in` imgT s1 A Q).
  { intros x y Hx E. apply imgT_iff. left. exists x. split; [ exact Hx | rewrite E; cbn; fsetdec ]. }
  assert (Iq : forall q y, q `in` Q -> sR s1 q = row_Var y -> y `in` imgR s1 A Q).
  { intros q y Hq E. apply imgR_iff. right. exists q. split; [ exact Hq | rewrite E; cbn; fsetdec ]. }
  refine (conj _ (conj _ (conj _ _))).
  - intros x Hx. destruct (R1 x Hx) as [y E]. rewrite sT_comp, E. exact (S1 y (Ix x y Hx E)).
  - intros q Hq. destruct (R2 q Hq) as [y E]. rewrite sR_comp, E. exact (S2 y (Iq q y Hq E)).
  - intros x x' Hx Hx' E. destruct (R1 x Hx) as [y Ey]. destruct (R1 x' Hx') as [y' Ey'].
    rewrite !sT_comp, Ey, Ey' in E. cbn in E.
    assert (y = y') by exact (S3 y y' (Ix x y Hx Ey) (Ix x' y' Hx' Ey') E). subst y'.
    apply (R3 x x' Hx Hx'). rewrite Ey, Ey'. reflexivity.
  - intros q q' Hq Hq' E. destruct (R2 q Hq) as [y Ey]. destruct (R2 q' Hq') as [y' Ey'].
    rewrite !sR_comp, Ey, Ey' in E. cbn in E.
    assert (y = y') by exact (S4 y y' (Iq q y Hq Ey) (Iq q' y' Hq' Ey') E). subst y'.
    apply (R4 q q' Hq Hq'). rewrite Ey, Ey'. reflexivity.
Qed.

Lemma Cnt_comp : forall s2 s1 A Q, Cnt s1 A Q -> Cnt s2 (imgT s1 A Q) (imgR s1 A Q) -> Cnt (scomp s2 s1) A Q.
Proof.
  intros s2 s1 A Q [C1 E1] [C2 E2]. unfold Cnt. rewrite (nu_comp s2 s1 A Q). split; [ lia | ].
  intros E. exact (RenInj_comp s2 s1 A Q (E1 ltac:(lia)) (E2 ltac:(lia))).
Qed.

Lemma Prog_comp : forall n n1 n2 s1 s2 A Q,
  Prog n n1 s1 A Q -> Prog n1 n2 s2 (imgT s1 A Q) (imgR s1 A Q) -> Prog n n2 (scomp s2 s1) A Q.
Proof.
  intros n n1 n2 s1 s2 A Q [B1 C1] [B2 C2].
  exact (conj (Base_comp_eq n n1 n2 s1 s2 A Q B1 B2) (Cnt_comp s2 s1 A Q C1 C2)).
Qed.

Lemma OldS_img : forall n n' s A Q, Base n n' s A Q -> OldS n' (imgT s A Q) /\ OldS n' (imgR s A Q).
Proof.
  intros n n' s A Q (_ & _ & _ & Ft & Fr). split; intros y Hy; [ exact (proj2 (Ft y Hy)) | exact (proj2 (Fr y Hy)) ].
Qed.

Lemma Prog_sid : forall n A Q, OldS n A -> OldS n Q -> Prog n n sid A Q.
Proof.
  intros n A Q OA OQ. destruct (img_sid A Q) as [E1 E2]. split.
  - refine (conj (le_n n) (conj (fun x _ _ => eq_refl) (conj (fun q _ _ => eq_refl) (conj _ _)))).
    + intros y Hy. apply E1 in Hy. exact (conj (or_introl Hy) (OA y Hy)).
    + intros y Hy. apply E2 in Hy. exact (conj (or_introl Hy) (OQ y Hy)).
  - unfold Cnt. rewrite (nu_eq _ _ _ _ E1 E2). split; [ lia | intros _ ].
    refine (conj (fun x _ => ex_intro _ x eq_refl) (conj (fun q _ => ex_intro _ q eq_refl) (conj _ _))).
    + intros x x' _ _ E. cbn in E. injection E as E. exact E.
    + intros q q' _ _ E. cbn in E. injection E as E. exact E.
Qed.

(* ---- a substitution that renames or closes each atom ---- *)

Lemma card_le1_T : forall T, (exists y, T = typ_Var y) \/ T = typ_Bool \/ T = typ_Float -> card (ftv_typ T) <= 1.
Proof.
  intros T [(y & ->)|[->| ->]]; cbn [ftv_typ];
    [ rewrite AtomSetProperties.singleton_cardinal | rewrite AtomSetProperties.empty_cardinal .. ]; lia.
Qed.

Definition Shp (s : sub) (A Q : atoms) : Prop :=
  (forall x, x `in` A -> (exists y, sT s x = typ_Var y) \/ sT s x = typ_Bool \/ sT s x = typ_Float) /\
  (forall q, q `in` Q -> exists q', sR s q = row_Var q').

Lemma img_shp : forall s A Q, Shp s A Q ->
  imgT s A Q [=] U (fun x => ftv_typ (sT s x)) A /\ imgR s A Q [=] U (fun q => frv_row (sR s q)) Q.
Proof.
  intros s A Q [Hx Hq]. split; intros y.
  - unfold imgT. rewrite AtomSetFacts.union_iff. split; [ intros [H|H]; [ exact H | ] | intros H; left; exact H ].
    apply U_iff in H. destruct H as (q & Hq' & H). destruct (Hq q Hq') as (q' & E). rewrite E in H. cbn in H. fsetdec.
  - unfold imgR. rewrite AtomSetFacts.union_iff. split; [ intros [H|H]; [ | exact H ] | intros H; right; exact H ].
    apply U_iff in H. destruct H as (x & Hx' & H).
    destruct (Hx x Hx') as [(y' & E)|[E|E]]; rewrite E in H; cbn in H; fsetdec.
Qed.

Lemma rd_cnt : forall s A Q, Shp s A Q -> Cnt s A Q.
Proof.
  intros s A Q Hs. destruct (img_shp s A Q Hs) as [ET ER]. destruct Hs as [Hx Hq].
  assert (HT : forall x, x `in` A -> card (ftv_typ (sT s x)) <= 1).
  { intros x Hx'. apply card_le1_T. exact (Hx x Hx'). }
  assert (HR : forall q, q `in` Q -> card (frv_row (sR s q)) <= 1).
  { intros q Hq'. destruct (Hq q Hq') as (q' & E). rewrite E. cbn [frv_row].
    rewrite AtomSetProperties.singleton_cardinal. lia. }
  pose proof (U_card _ A HT) as CT. pose proof (U_card _ Q HR) as CR.
  unfold Cnt. rewrite (nu_eq _ _ _ _ ET ER). unfold nu. split; [ lia | intros E ].
  destruct (U_card_eq _ A HT ltac:(lia)) as [T1 T2]. destruct (U_card_eq _ Q HR ltac:(lia)) as [R1 R2].
  assert (Nv : forall x, x `in` A -> exists y, sT s x = typ_Var y).
  { intros x Hx'. destruct (Hx x Hx') as [Hv|[E'|E']]; [ exact Hv | | ];
      exfalso; pose proof (T1 x Hx') as C; rewrite E' in C; cbn [ftv_typ] in C;
      rewrite AtomSetProperties.empty_cardinal in C; discriminate C. }
  refine (conj Nv (conj Hq (conj _ _))).
  - intros x x' Hx1 Hx2 E'. destruct (Nv x Hx1) as (y & Ey).
    apply (T2 x x' y Hx1 Hx2); [ rewrite Ey; cbn; fsetdec | rewrite <- E', Ey; cbn; fsetdec ].
  - intros q q' Hq1 Hq2 E'. destruct (Hq q Hq1) as (y & Ey).
    apply (R2 q q' y Hq1 Hq2); [ rewrite Ey; cbn; fsetdec | rewrite <- E', Ey; cbn; fsetdec ].
Qed.

Lemma rd_prog : forall n n' s A Q, n <= n' ->
  (forall x, old n x -> x `notin` A -> sT s x = typ_Var x) ->
  (forall q, old n q -> q `notin` Q -> sR s q = row_Var q) ->
  (forall x, x `in` A -> (exists y, sT s x = typ_Var y /\ (y `in` A \/ ~ old n y) /\ old n' y) \/
                         sT s x = typ_Bool \/ sT s x = typ_Float) ->
  (forall q, q `in` Q -> exists q', sR s q = row_Var q' /\ (q' `in` Q \/ ~ old n q') /\ old n' q') ->
  Prog n n' s A Q.
Proof.
  intros n n' s A Q Hl Fx Fq Hx Hq.
  assert (Hs : Shp s A Q).
  { split.
    - intros x Hx'. destruct (Hx x Hx') as [(y & E & _)|[E|E]]; [ left; exists y; exact E | right; left; exact E | right; right; exact E ].
    - intros q Hq'. destruct (Hq q Hq') as (q' & E & _). exists q'. exact E. }
  destruct (img_shp s A Q Hs) as [ET ER].
  split; [ | exact (rd_cnt s A Q Hs) ].
  refine (conj Hl (conj Fx (conj Fq (conj _ _)))).
  - intros y Hy. apply ET in Hy. apply U_iff in Hy. destruct Hy as (x & Hx' & H).
    destruct (Hx x Hx') as [(y' & E & H1 & H2)|[E|E]]; rewrite E in H; cbn in H; [ | fsetdec | fsetdec ].
    apply AtomSetFacts.singleton_iff in H. subst y'. exact (conj H1 H2).
  - intros y Hy. apply ER in Hy. apply U_iff in Hy. destruct Hy as (q & Hq' & H).
    destruct (Hq q Hq') as (q' & E & H1 & H2). rewrite E in H. cbn in H.
    apply AtomSetFacts.singleton_iff in H. subst q'. exact (conj H1 H2).
Qed.

(* ---- calls that bind one atom and rename or close the others ---- *)

Definition TyOk (n n' : nat) (x : atom) (T : typ) : Prop :=
  (exists y, T = typ_Var y /\ (y = x \/ exists m, n <= m /\ m < n' /\ y = ea m)) \/ T = typ_Bool \/ T = typ_Float.
Definition RwOk (n n' : nat) (q : atom) (R : row) : Prop :=
  exists q', R = row_Var q' /\ (q' = q \/ exists m, n <= m /\ m < n' /\ q' = ea m).

(* [et] and [er] are the atoms the call binds; every other type atom is renamed to itself or
   to a drawn atom, or closed to [Bool] or [Float], and every other row atom is renamed, one to one
   on the old atoms. *)
Definition RD (n n' : nat) (s : sub) (et er : atom -> Prop) : Prop :=
  (forall x, ~ et x -> TyOk n n' x (sT s x)) /\
  (forall q, ~ er q -> RwOk n n' q (sR s q)) /\
  (forall q q', old n q -> old n q' -> ~ er q -> ~ er q' -> sR s q = sR s q' -> q = q').

Definition nob : atom -> Prop := fun _ => False.

Lemma old_fresh : forall n m, n <= m -> ~ old n (ea m).
Proof. intros n m Hm H. exact (H m Hm eq_refl). Qed.

Lemma RwOk_old : forall n n' q R q', RwOk n n' q R -> R = row_Var q' -> old n q -> old n' q' /\ n <= n' \/ q' = q.
Proof.
  intros n n' q R q' (q0 & E & [<-|(m & H1 & H2 & ->)]) E'; rewrite E in E'; injection E' as <-.
  - right. reflexivity.
  - left. split; [ apply old_ea; exact H2 | lia ].
Qed.

Lemma RD_comp : forall n n1 n2 s1 s2 et er, n <= n1 -> n1 <= n2 ->
  RD n n1 s1 nob nob -> RD n1 n2 s2 et er ->
  (forall m, n <= m -> ~ et (ea m)) -> (forall m, n <= m -> ~ er (ea m)) ->
  RD n n2 (scomp s2 s1) et er.
Proof.
  intros n n1 n2 s1 s2 et er Hl Hl2 [T1 [R1 I1]] [T2 [R2 I2]] Et Er.
  refine (conj _ (conj _ _)).
  - intros x Hx. rewrite sT_comp. destruct (T1 x (fun H => H)) as [(y & E & Hy)|[E|E]]; rewrite E; [ | right; left; reflexivity | right; right; reflexivity ].
    assert (Hny : ~ et y) by (destruct Hy as [->|(m & Hm & _ & ->)]; [ exact Hx | exact (Et m Hm) ]).
    change (apT s2 (typ_Var y)) with (sT s2 y).
    destruct (T2 y Hny) as [(z & Ez & Hz)|[Ez|Ez]]; rewrite Ez; [ left; exists z; split; [ reflexivity | ] | right; left; reflexivity | right; right; reflexivity ].
    destruct Hy as [->|(m & Hm1 & Hm2 & ->)]; destruct Hz as [->|(m' & Hm1' & Hm2' & ->)].
    + left. reflexivity.
    + right. exists m'. split; [ lia | split; [ exact Hm2' | reflexivity ] ].
    + right. exists m. split; [ exact Hm1 | split; [ lia | reflexivity ] ].
    + right. exists m'. split; [ lia | split; [ exact Hm2' | reflexivity ] ].
  - intros q Hq. rewrite sR_comp. destruct (R1 q (fun H => H)) as (y & E & Hy). rewrite E.
    assert (Hny : ~ er y) by (destruct Hy as [->|(m & Hm & _ & ->)]; [ exact Hq | exact (Er m Hm) ]).
    change (apR s2 (row_Var y)) with (sR s2 y).
    destruct (R2 y Hny) as (z & Ez & Hz). rewrite Ez. exists z. split; [ reflexivity | ].
    destruct Hy as [->|(m & Hm1 & Hm2 & ->)]; destruct Hz as [->|(m' & Hm1' & Hm2' & ->)].
    + left. reflexivity.
    + right. exists m'. split; [ lia | split; [ exact Hm2' | reflexivity ] ].
    + right. exists m. split; [ exact Hm1 | split; [ lia | reflexivity ] ].
    + right. exists m'. split; [ lia | split; [ exact Hm2' | reflexivity ] ].
  - intros q q' Hq Hq' Nq Nq' E. rewrite !sR_comp in E.
    destruct (R1 q (fun H => H)) as (y & Ey & Hy). destruct (R1 q' (fun H => H)) as (y' & Ey' & Hy').
    rewrite Ey, Ey' in E. change (sR s2 y = sR s2 y') in E.
    assert (Oy : old n1 y) by (destruct Hy as [->|(m & _ & Hm & ->)]; [ exact (old_le n n1 q Hl Hq) | exact (old_ea n1 m Hm) ]).
    assert (Oy' : old n1 y') by (destruct Hy' as [->|(m & _ & Hm & ->)]; [ exact (old_le n n1 q' Hl Hq') | exact (old_ea n1 m Hm) ]).
    assert (Ny : ~ er y) by (destruct Hy as [->|(m & Hm & _ & ->)]; [ exact Nq | exact (Er m Hm) ]).
    assert (Ny' : ~ er y') by (destruct Hy' as [->|(m & Hm & _ & ->)]; [ exact Nq' | exact (Er m Hm) ]).
    pose proof (I2 y y' Oy Oy' Ny Ny' E) as <-. apply (I1 q q' Hq Hq' (fun H => H) (fun H => H)). rewrite Ey, Ey'. reflexivity.
Qed.

Lemma RD_weaken : forall n n' s et er, RD n n' s nob nob -> RD n n' s et er.
Proof.
  intros n n' s et er [H1 [H2 H3]]. refine (conj (fun x _ => H1 x (fun H => H)) (conj (fun q _ => H2 q (fun H => H)) _)).
  intros q q' O1 O2 _ _ E. exact (H3 q q' O1 O2 (fun H => H) (fun H => H) E).
Qed.

Lemma RD_sid : forall n et er, RD n n sid et er.
Proof.
  intros n et er. refine (conj _ (conj _ _)).
  - intros x _. left. exists x. split; [ reflexivity | left; reflexivity ].
  - intros q _. exists q. split; [ reflexivity | left; reflexivity ].
  - intros q q' _ _ _ _ E. cbn in E. injection E as E. exact E.
Qed.

Lemma RD_bs : forall n ps, RD n n (bool_sub ps) nob nob.
Proof.
  intros n ps. refine (conj _ (conj _ _)).
  - intros x _. destruct (bool_sub_T_cases ps x) as [E|E]; rewrite E;
      [ left; exists x; split; [ reflexivity | left; reflexivity ] | right; left; reflexivity ].
  - intros q _. rewrite bool_sub_R. exists q. split; [ reflexivity | left; reflexivity ].
  - intros q q' _ _ _ _ E. rewrite !bool_sub_R in E. injection E as E. exact E.
Qed.

Lemma RD_push : forall l D k n sp D' n', push_sort D k l n = (sp, D', n') -> (forall b, In b l -> old n b) ->
  n <= n' /\ RD n n' sp nob nob /\ (forall x, ~ In x l -> sT sp x = typ_Var x) /\ (forall q, sR sp q = row_Var q).
Proof.
  intros l D k n sp D' n' H Hold.
  destruct (push_sort_facts l D k n sp D' n' H Hold) as (Hr & Hl & Hfx & _).
  pose proof (proj1 (push_sort_shape l D k n sp D' n' H Hold)) as Hs.
  pose proof (push_sort_new l D k n sp D' n' H Hold) as Hn.
  refine (conj Hl (conj (conj _ (conj _ _)) (conj Hfx Hr))).
  - intros x _. destruct (Hs x) as [(y & E & _)|(E & _)]; [ | right; right; exact E ].
    left. exists y. split; [ exact E | ].
    destruct (Hn x y E) as [->|(m & H1 & H2 & ->)]; [ left; reflexivity | right; exists m; auto ].
  - intros q _. rewrite Hr. exists q. split; [ reflexivity | left; reflexivity ].
  - intros q q' _ _ _ _ E. rewrite !Hr in E. injection E as E. exact E.
Qed.

Lemma RD_push_r : forall l D k n sr D' n', push_sort_r D k l n = (sr, D', n') -> (forall q, In q l -> old n q) ->
  n <= n' /\ RD n n' sr nob nob /\ (forall q, ~ In q l -> sR sr q = row_Var q) /\ (forall x, sT sr x = typ_Var x).
Proof.
  intros l D k n sr D' n' H Hold.
  destruct (push_sort_r_facts l D k n sr D' n' H Hold) as (Ht & Hl & _ & Hfx & Hv & _).
  destruct (push_sort_r_linv l D k n sr D' n' H Hold) as (g & Hg).
  refine (conj Hl (conj (conj _ (conj _ _)) (conj Hfx Ht))).
  - intros x _. rewrite Ht. left. exists x. split; [ reflexivity | left; reflexivity ].
  - intros q _. destruct (in_dec Atom.eq_dec q l) as [Hi|Hn].
    + destruct (Hv q) as (q' & E). exists q'. split; [ exact E | ].
      destruct (push_sort_r_new l D k n sr D' n' H Hold q q' (Hold q Hi) E) as [->|(m & H1 & H2 & ->)];
        [ left; reflexivity | right; exists m; auto ].
    + rewrite (Hfx q Hn). exists q. split; [ reflexivity | left; reflexivity ].
  - intros q q' Hq Hq' _ _ E. destruct (Hv q) as (y & Ey). rewrite Ey in E. symmetry in E.
    pose proof (Hg q y Hq Ey) as G1. pose proof (Hg q' y Hq' E) as G2. congruence.
Qed.

Lemma RD_ren1 : forall n q, RD n (S n) (sbR q (row_Var (ea n))) nob nob.
Proof.
  intros n q. refine (conj _ (conj _ _)).
  - intros x _. left. exists x. split; [ reflexivity | left; reflexivity ].
  - intros q0 _. cbn [sR sbR]. destruct (Atom.eq_dec q0 q) as [_|_].
    + exists (ea n). split; [ reflexivity | right; exists n; split; [ lia | split; [ lia | reflexivity ] ] ].
    + exists q0. split; [ reflexivity | left; reflexivity ].
  - intros q1 q2 H1 H2 _ _ E. cbn [sR sbR] in E.
    destruct (Atom.eq_dec q1 q) as [->|N1]; destruct (Atom.eq_dec q2 q) as [->|N2]; try reflexivity.
    + injection E as E. exfalso. exact (H2 n (le_n n) (eq_sym E)).
    + injection E as E. exfalso. exact (H1 n (le_n n) E).
    + injection E as E. exact E.
Qed.

Lemma rd_imgT : forall n n1 rho A Q y, RD n n1 rho nob nob -> y `in` imgT rho A Q ->
  exists x, x `in` A /\ sT rho x = typ_Var y.
Proof.
  intros n n1 rho A Q y [Ht [Hr _]] Hy. apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
  - exists x. split; [ exact Hx | ]. destruct (Ht x (fun H => H)) as [(z & E & _)|[E|E]]; rewrite E in H |- *;
      cbn in H; [ | fsetdec | fsetdec ]. apply AtomSetFacts.singleton_iff in H. subst. reflexivity.
  - destruct (Hr q (fun H => H)) as (q' & E & _). rewrite E in H. cbn in H. fsetdec.
Qed.

Lemma rd_imgR : forall n n1 rho A Q y, RD n n1 rho nob nob -> y `in` imgR rho A Q ->
  exists q, q `in` Q /\ sR rho q = row_Var y.
Proof.
  intros n n1 rho A Q y [Ht [Hr _]] Hy. apply imgR_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
  - destruct (Ht x (fun H => H)) as [(z & E & _)|[E|E]]; rewrite E in H; cbn in H; fsetdec.
  - exists q. split; [ exact Hq | ]. destruct (Hr q (fun H => H)) as (q' & E & _). rewrite E in H |- *.
    cbn in H. apply AtomSetFacts.singleton_iff in H. subst. reflexivity.
Qed.

Lemma at_rd : forall n n1 rho, n <= n1 -> RD n n1 rho nob nob ->
  (forall T, atT n T -> atT n1 (apT rho T)) /\ (forall R, atR n R -> atR n1 (apR rho R)).
Proof.
  intros n n1 rho Hl Hr.
  assert (Ox : forall x y, old n x -> sT rho x = typ_Var y -> old n1 y).
  { intros x y Ox E. destruct (proj1 Hr x (fun H => H)) as [(z & Ez & Hz)|[Ez|Ez]]; rewrite E in Ez; try discriminate Ez.
    injection Ez as <-. destruct Hz as [->|(m & _ & Hm & ->)]; [ exact (old_le n n1 x Hl Ox) | exact (old_ea n1 m Hm) ]. }
  assert (Oq : forall q y, old n q -> sR rho q = row_Var y -> old n1 y).
  { intros q y Oq E. destruct (proj1 (proj2 Hr) q (fun H => H)) as (z & Ez & Hz). rewrite E in Ez.
    injection Ez as <-. destruct Hz as [->|(m & _ & Hm & ->)]; [ exact (old_le n n1 q Hl Oq) | exact (old_ea n1 m Hm) ]. }
  split.
  - intros T [A1 A2]. split; intros y Hy.
    + apply (proj1 (img_apT rho T)) in Hy. destruct (rd_imgT n n1 rho _ _ y Hr Hy) as (x & Hx & E). exact (Ox x y (A1 x Hx) E).
    + apply (proj2 (img_apT rho T)) in Hy. destruct (rd_imgR n n1 rho _ _ y Hr Hy) as (q & Hq & E). exact (Oq q y (A2 q Hq) E).
  - intros R [A1 A2]. split; intros y Hy.
    + apply (proj1 (img_apR rho R)) in Hy. destruct (rd_imgT n n1 rho _ _ y Hr Hy) as (x & Hx & E). exact (Ox x y (A1 x Hx) E).
    + apply (proj2 (img_apR rho R)) in Hy. destruct (rd_imgR n n1 rho _ _ y Hr Hy) as (q & Hq & E). exact (Oq q y (A2 q Hq) E).
Qed.

Lemma at_nf : forall n D, (forall T, atT n T -> atT n (nfT D T)) /\ (forall R, atR n R -> atR n (nfR D R)).
Proof.
  intros n D. split.
  - intros T [A1 A2]. split; intros y Hy; [ apply A1; exact (proj1 (nf_ftv_sub D) T y Hy) | apply A2; exact (proj1 (nf_frv_sub D) T y Hy) ].
  - intros R [A1 A2]. split; intros y Hy; [ apply A1; exact (proj2 (nf_ftv_sub D) R y Hy) | apply A2; exact (proj2 (nf_frv_sub D) R y Hy) ].
Qed.

(* ---- a call that binds one type atom ---- *)

Definition VC (n n' : nat) (s : sub) (b : atom) (X : typ) : Prop :=
  n <= n' /\ RD n n' s (eq b) nob /\
  (forall x, old n x -> x <> b -> x `notin` ftv_typ X -> sT s x = typ_Var x) /\
  (forall q, old n q -> q `notin` frv_typ X -> sR s q = row_Var q) /\
  ftv_typ (sT s b) [<=] imgT s (AtomSetImpl.remove b (ftv_typ X)) (frv_typ X) /\
  frv_typ (sT s b) [<=] imgR s (AtomSetImpl.remove b (ftv_typ X)) (frv_typ X).

(* ---- a call that binds one row atom, or leaves it in place ---- *)

Definition VCR (n n' : nat) (s : sub) (r : atom) (R : row) : Prop :=
  n <= n' /\ RD n n' s nob (eq r) /\
  (forall x, old n x -> x `notin` ftv_row R -> sT s x = typ_Var x) /\
  (forall q, old n q -> q <> r -> q `notin` frv_row R -> sR s q = row_Var q) /\
  (sR s r = row_Var r \/
   (ftv_row (sR s r) [<=] imgT s (ftv_row R) (AtomSetImpl.remove r (frv_row R)) /\
    frv_row (sR s r) [<=] imgR s (ftv_row R) (AtomSetImpl.remove r (frv_row R)))).

Lemma not_in_rd_img : forall n n1 rho A Q x, RD n n1 rho nob nob -> old n x -> x `notin` A ->
  x `notin` imgT rho A Q.
Proof.
  intros n n1 rho A Q x Hr Ox Hn Hi. destruct (rd_imgT n n1 rho A Q x Hr Hi) as (x0 & Hx0 & E).
  destruct (proj1 Hr x0 (fun H => H)) as [(y & Ey & Hy)|[Ey|Ey]]; rewrite E in Ey; try discriminate Ey.
  injection Ey as <-. destruct Hy as [->|(m & Hm & _ & ->)]; [ exact (Hn Hx0) | exact (Ox m Hm eq_refl) ].
Qed.

Lemma not_in_rd_imgR : forall n n1 rho A Q q, RD n n1 rho nob nob -> old n q -> q `notin` Q ->
  q `notin` imgR rho A Q.
Proof.
  intros n n1 rho A Q q Hr Oq Hn Hi. destruct (rd_imgR n n1 rho A Q q Hr Hi) as (q0 & Hq0 & E).
  destruct (proj1 (proj2 Hr) q0 (fun H => H)) as (y & Ey & Hy). rewrite E in Ey.
  injection Ey as <-. destruct Hy as [->|(m & Hm & _ & ->)]; [ exact (Hn Hq0) | exact (Oq m Hm eq_refl) ].
Qed.

Lemma VC_pre : forall n n1 n' rho s' b X Z, n <= n1 ->
  RD n n1 rho nob nob ->
  (forall x, old n x -> x `notin` ftv_typ X -> sT rho x = typ_Var x) ->
  (forall q, old n q -> q `notin` frv_typ X -> sR rho q = row_Var q) ->
  sT rho b = typ_Var b -> old n b ->
  ftv_typ Z [<=] ftv_typ (apT rho X) -> frv_typ Z [<=] frv_typ (apT rho X) ->
  VC n1 n' s' b Z -> VC n n' (scomp s' rho) b X.
Proof.
  intros n n1 n' rho s' b X Z Hl Hr Fx Fq Eb Ob HZt HZr (Hl' & Hr' & Fx' & Fq' & Bt & Br).
  assert (Nx : forall x, old n x -> x `notin` ftv_typ X -> x `notin` ftv_typ Z).
  { intros x Ox Hn Hi. apply HZt in Hi. apply (proj1 (img_apT rho X)) in Hi.
    exact (not_in_rd_img n n1 rho _ _ x Hr Ox Hn Hi). }
  assert (Nq : forall q, old n q -> q `notin` frv_typ X -> q `notin` frv_typ Z).
  { intros q Oq Hn Hi. apply HZr in Hi. apply (proj2 (img_apT rho X)) in Hi.
    exact (not_in_rd_imgR n n1 rho _ _ q Hr Oq Hn Hi). }
  assert (P1 : AtomSetImpl.remove b (ftv_typ Z) [<=] imgT rho (AtomSetImpl.remove b (ftv_typ X)) (frv_typ X)).
  { intros y Hy. apply AtomSetFacts.remove_iff in Hy. destruct Hy as [Hy Hyb]. apply HZt in Hy.
    apply (proj1 (img_apT rho X)) in Hy. destruct (rd_imgT n n1 rho _ _ y Hr Hy) as (x0 & Hx0 & E).
    apply imgT_iff. left. exists x0. split; [ | rewrite E; cbn; fsetdec ].
    apply AtomSetFacts.remove_iff. split; [ exact Hx0 | intros <-; rewrite Eb in E; injection E as E; exact (Hyb E) ]. }
  assert (P2 : frv_typ Z [<=] imgR rho (AtomSetImpl.remove b (ftv_typ X)) (frv_typ X)).
  { intros y Hy. apply HZr in Hy. apply (proj2 (img_apT rho X)) in Hy.
    destruct (rd_imgR n n1 rho _ _ y Hr Hy) as (q0 & Hq0 & E).
    apply imgR_iff. right. exists q0. split; [ exact Hq0 | rewrite E; cbn; fsetdec ]. }
  destruct (img_mono s' _ _ _ _ P1 P2) as [M1 M2].
  destruct (img_comp s' rho (AtomSetImpl.remove b (ftv_typ X)) (frv_typ X)) as [C1 C2].
  refine (conj (Nat.le_trans _ _ _ Hl Hl') (conj (RD_comp n n1 n' rho s' (eq b) nob Hl Hl' Hr Hr' _ _) (conj _ (conj _ (conj _ _))))).
  - intros m Hm E. subst b. exact (Ob m Hm eq_refl).
  - intros m Hm H. exact H.
  - intros x Ox Hb Hn. rewrite sT_comp, (Fx x Ox Hn). exact (Fx' x (old_le n n1 x Hl Ox) Hb (Nx x Ox Hn)).
  - intros q Oq Hn. rewrite sR_comp, (Fq q Oq Hn). exact (Fq' q (old_le n n1 q Hl Oq) (Nq q Oq Hn)).
  - rewrite sT_comp, Eb. intros y Hy. apply C1. apply M1. exact (Bt y Hy).
  - rewrite sT_comp, Eb. intros y Hy. apply C2. apply M2. exact (Br y Hy).
Qed.

Lemma VCR_pre : forall n n1 n' rho s' r R Z, n <= n1 ->
  RD n n1 rho nob nob ->
  (forall x, old n x -> x `notin` ftv_row R -> sT rho x = typ_Var x) ->
  (forall q, old n q -> q `notin` frv_row R -> sR rho q = row_Var q) ->
  sR rho r = row_Var r -> old n r ->
  ftv_row Z [<=] ftv_row (apR rho R) -> frv_row Z [<=] frv_row (apR rho R) ->
  VCR n1 n' s' r Z -> VCR n n' (scomp s' rho) r R.
Proof.
  intros n n1 n' rho s' r R Z Hl Hr Fx Fq Er Or HZt HZr (Hl' & Hr' & Fx' & Fq' & Bq).
  assert (Nx : forall x, old n x -> x `notin` ftv_row R -> x `notin` ftv_row Z).
  { intros x Ox Hn Hi. apply HZt in Hi. apply (proj1 (img_apR rho R)) in Hi.
    exact (not_in_rd_img n n1 rho _ _ x Hr Ox Hn Hi). }
  assert (Nq : forall q, old n q -> q `notin` frv_row R -> q `notin` frv_row Z).
  { intros q Oq Hn Hi. apply HZr in Hi. apply (proj2 (img_apR rho R)) in Hi.
    exact (not_in_rd_imgR n n1 rho _ _ q Hr Oq Hn Hi). }
  refine (conj (Nat.le_trans _ _ _ Hl Hl') (conj (RD_comp n n1 n' rho s' nob (eq r) Hl Hl' Hr Hr' _ _) (conj _ (conj _ _)))).
  - intros m Hm H. exact H.
  - intros m Hm E. subst r. exact (Or m Hm eq_refl).
  - intros x Ox Hn. rewrite sT_comp, (Fx x Ox Hn). exact (Fx' x (old_le n n1 x Hl Ox) (Nx x Ox Hn)).
  - intros q Oq Hb Hn. rewrite sR_comp, (Fq q Oq Hn). exact (Fq' q (old_le n n1 q Hl Oq) Hb (Nq q Oq Hn)).
  - rewrite sR_comp, Er. change (apR s' (row_Var r)) with (sR s' r).
    destruct Bq as [Bq|[Bt Br]]; [ left; exact Bq | right ].
    assert (P1 : ftv_row Z [<=] imgT rho (ftv_row R) (AtomSetImpl.remove r (frv_row R))).
    { intros y Hy. apply HZt in Hy. apply (proj1 (img_apR rho R)) in Hy.
      destruct (rd_imgT n n1 rho _ _ y Hr Hy) as (x0 & Hx0 & E).
      apply imgT_iff. left. exists x0. split; [ exact Hx0 | rewrite E; cbn; fsetdec ]. }
    assert (P2 : AtomSetImpl.remove r (frv_row Z) [<=] imgR rho (ftv_row R) (AtomSetImpl.remove r (frv_row R))).
    { intros y Hy. apply AtomSetFacts.remove_iff in Hy. destruct Hy as [Hy Hyr]. apply HZr in Hy.
      apply (proj2 (img_apR rho R)) in Hy. destruct (rd_imgR n n1 rho _ _ y Hr Hy) as (q0 & Hq0 & E).
      apply imgR_iff. right. exists q0. split; [ | rewrite E; cbn; fsetdec ].
      apply AtomSetFacts.remove_iff. split; [ exact Hq0 | intros <-; rewrite Er in E; injection E as E; exact (Hyr E) ]. }
    destruct (img_mono s' _ _ _ _ P1 P2) as [M1 M2].
    destruct (img_comp s' rho (ftv_row R) (AtomSetImpl.remove r (frv_row R))) as [C1 C2].
    split; intros y Hy; [ apply C1; apply M1; exact (Bt y Hy) | apply C2; apply M2; exact (Br y Hy) ].
Qed.

Lemma VC_sbT : forall n b T, b `notin` ftv_typ T -> VC n n (sbT b T) b T.
Proof.
  intros n b T Hb.
  assert (Id : forall x, x <> b -> sT (sbT b T) x = typ_Var x).
  { intros x Hx. cbn [sT sbT]. destruct (Atom.eq_dec x b) as [->|_]; [ contradiction | reflexivity ]. }
  refine (conj (le_n n) (conj (conj _ (conj _ _)) (conj _ (conj _ (conj _ _))))).
  - intros x Hx. rewrite (Id x (fun E => Hx (eq_sym E))). left. exists x. split; [ reflexivity | left; reflexivity ].
  - intros q _. exists q. split; [ reflexivity | left; reflexivity ].
  - intros q q' _ _ _ _ E. cbn in E. injection E as E. exact E.
  - intros x _ Hx _. exact (Id x Hx).
  - intros q _ _. reflexivity.
  - cbn [sT sbT]. destruct (Atom.eq_dec b b) as [_|C]; [ | contradiction ].
    intros y Hy. apply imgT_iff. left. exists y. split.
    + apply AtomSetFacts.remove_iff. split; [ exact Hy | intros <-; exact (Hb Hy) ].
    + assert (Hyb : y <> b) by (intros ->; exact (Hb Hy)). rewrite (Id y Hyb). cbn. fsetdec.
  - cbn [sT sbT]. destruct (Atom.eq_dec b b) as [_|C]; [ | contradiction ].
    intros y Hy. apply imgR_iff. right. exists y. split; [ exact Hy | cbn; fsetdec ].
Qed.

Lemma VCR_sbR : forall n r R, r `notin` frv_row R -> VCR n n (sbR r R) r R.
Proof.
  intros n r R Hr.
  assert (Id : forall q, q <> r -> sR (sbR r R) q = row_Var q).
  { intros q Hq. cbn [sR sbR]. destruct (Atom.eq_dec q r) as [->|_]; [ contradiction | reflexivity ]. }
  refine (conj (le_n n) (conj (conj _ (conj _ _)) (conj _ (conj _ _)))).
  - intros x _. left. exists x. split; [ reflexivity | left; reflexivity ].
  - intros q Hq. rewrite (Id q (fun E => Hq (eq_sym E))). exists q. split; [ reflexivity | left; reflexivity ].
  - intros q q' _ _ Hq Hq' E. rewrite (Id q (fun E => Hq (eq_sym E))), (Id q' (fun E => Hq' (eq_sym E))) in E.
    injection E as E. exact E.
  - intros x _ _. reflexivity.
  - intros q _ Hq _. exact (Id q Hq).
  - right. cbn [sR sbR]. destruct (Atom.eq_dec r r) as [_|C]; [ | contradiction ]. split; intros y Hy.
    + apply imgT_iff. left. exists y. split; [ exact Hy | cbn; fsetdec ].
    + apply imgR_iff. right. exists y. split.
      * apply AtomSetFacts.remove_iff. split; [ exact Hy | intros <-; exact (Hr Hy) ].
      * assert (Hyr : y <> r) by (intros ->; exact (Hr Hy)). rewrite (Id y Hyr). cbn. fsetdec.
Qed.

Lemma occT_false : forall a T, occT a T = false -> a `notin` ftv_typ T.
Proof. intros a T H. unfold occT in H. apply Bool.orb_false_iff in H as [H _]. apply AtomSetFacts.not_mem_iff. exact H. Qed.

Lemma occR_false : forall r R, occR r R = false -> r `notin` frv_row R.
Proof. intros r R H. unfold occR in H. apply Bool.orb_false_iff in H as [H _]. apply AtomSetFacts.not_mem_iff. exact H. Qed.

Lemma VC_bs : forall n n' ps b X Z s', (forall p, In p ps -> p `in` ftv_typ X) -> ~ In b ps -> old n b ->
  ftv_typ Z [<=] ftv_typ (apT (bool_sub ps) X) -> frv_typ Z [<=] frv_typ (apT (bool_sub ps) X) ->
  VC n n' s' b Z -> VC n n' (scomp s' (bool_sub ps)) b X.
Proof.
  intros n n' ps b X Z s' Hps Hb Ob H1 H2 V.
  apply (VC_pre n n n' (bool_sub ps) s' b X Z (le_n n) (RD_bs n ps)); try assumption.
  - intros x _ Hn. apply bool_sub_out. intros Hi. exact (Hn (Hps x Hi)).
  - intros q _ _. apply bool_sub_R.
  - apply bool_sub_out. exact Hb.
Qed.

Lemma VCR_bs : forall n n' ps r R Z s', (forall p, In p ps -> p `in` ftv_row R) -> old n r ->
  ftv_row Z [<=] ftv_row (apR (bool_sub ps) R) -> frv_row Z [<=] frv_row (apR (bool_sub ps) R) ->
  VCR n n' s' r Z -> VCR n n' (scomp s' (bool_sub ps)) r R.
Proof.
  intros n n' ps r R Z s' Hps Or H1 H2 V.
  apply (VCR_pre n n n' (bool_sub ps) s' r R Z (le_n n) (RD_bs n ps)); try assumption.
  - intros x _ Hn. apply bool_sub_out. intros Hi. exact (Hn (Hps x Hi)).
  - intros q _ _. apply bool_sub_R.
  - apply bool_sub_R.
Qed.

Lemma elements_old : forall n S S', S [<=] S' -> OldS n S' -> forall c, In c (AtomSetImpl.elements S) -> old n c.
Proof. intros n S S' Hs O c Hc. apply O. apply Hs. apply in_elements. exact Hc. Qed.

Lemma bind_prop0_vc : forall D b T n s D' n', bind_prop0 D b T n = Some (s, D', n') -> old n b -> atT n T ->
  VC n n' s b T.
Proof.
  intros D b T n s D' n' H Ob [AT AR]. unfold bind_prop0 in H.
  destruct (occT b T) eqn:O1; [ discriminate H | ].
  destruct (push_sort D (D b) (AtomSetImpl.elements (ftv_live T)) n) as [[sp D1] n1] eqn:E1.
  destruct (push_sort_r D1 (D1 b) (AtomSetImpl.elements (frv_live T)) n1) as [[sr D2] n2] eqn:E2.
  destruct (occT b (apT sr (apT sp T))) eqn:O2; [ discriminate H | ].
  destruct (sat_b D2 (D2 b) (apT sr (apT sp T))); [ | discriminate H ].
  injection H as <- <- <-.
  pose proof (elements_old n _ _ (ftv_live_sub T) AT) as L1.
  destruct (RD_push _ _ _ _ _ _ _ E1 L1) as (Hl1 & R1 & F1 & G1).
  assert (L2 : forall c, In c (AtomSetImpl.elements (frv_live T)) -> old n1 c).
  { intros c Hc. apply (old_le n n1 c Hl1). exact (elements_old n _ _ (frv_live_sub T) AR c Hc). }
  destruct (RD_push_r _ _ _ _ _ _ _ E2 L2) as (Hl2 & R2 & F2 & G2).
  pose proof (occT_false _ _ O1) as N1.
  assert (Rr : RD n n2 (scomp sr sp) nob nob)
    by exact (RD_comp n n1 n2 sp sr nob nob Hl1 Hl2 R1 R2 (fun _ _ H => H) (fun _ _ H => H)).
  assert (Ez : apT sr (apT sp T) = apT (scomp sr sp) T) by exact (apT_comp sr sp T).
  refine (VC_pre n n2 n2 (scomp sr sp) (sbT b (apT sr (apT sp T))) b T (apT sr (apT sp T))
            ltac:(lia) Rr _ _ _ Ob _ _ (VC_sbT n2 b _ (occT_false _ _ O2))).
  - intros x Ox Hn. rewrite sT_comp.
    rewrite (F1 x (fun Hi => Hn (ftv_live_sub T x (proj1 (in_elements x _) Hi)))).
    exact (G2 x).
  - intros q Oq Hn. rewrite sR_comp, G1. exact (F2 q (fun Hi => Hn (frv_live_sub T q (proj1 (in_elements q _) Hi)))).
  - rewrite sT_comp. rewrite (F1 b (fun Hi => N1 (ftv_live_sub T b (proj1 (in_elements b _) Hi)))). exact (G2 b).
  - rewrite Ez. intros y Hy; exact Hy.
  - rewrite Ez. intros y Hy; exact Hy.
Qed.

Lemma atT_bs : forall n ps T, atT n T -> atT n (apT (bool_sub ps) T).
Proof. intros n ps T H. exact (proj1 (at_rd n n (bool_sub ps) (le_n n) (RD_bs n ps)) T H). Qed.

Lemma atR_bs : forall n ps R, atR n R -> atR n (apR (bool_sub ps) R).
Proof. intros n ps R H. exact (proj2 (at_rd n n (bool_sub ps) (le_n n) (RD_bs n ps)) R H). Qed.

Lemma bind_prop_vc : forall D b T n s D' n', bind_prop D b T n = Some (s, D', n') -> old n b -> atT n T ->
  VC n n' s b T.
Proof.
  intros D b T n s D' n' H Ob AT. unfold bind_prop in H.
  destruct (bind_prop0 D b T n) as [[[s0 D0] n0]|] eqn:E0.
  - injection H as <- <- <-. exact (bind_prop0_vc _ _ _ _ _ _ _ E0 Ob AT).
  - destruct (occT b T) eqn:O1; [ discriminate H | ].
    destruct (forced (D b) T) as [|p ps'] eqn:Ef; [ discriminate H | ].
    destruct (forallb _ _); [ | discriminate H ].
    destruct (bind_prop0 D b (apT (bool_sub (p :: ps')) T) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
    injection H as <- <- <-.
    assert (Hps : forall x, In x (p :: ps') -> x `in` ftv_typ T)
      by (intros x Hx; rewrite <- Ef in Hx; exact (forced_ftv _ _ _ Hx)).
    apply (VC_bs n n1 (p :: ps') b T (apT (bool_sub (p :: ps')) T) s1 Hps).
    + intros Hi. exact (occT_false _ _ O1 (Hps b Hi)).
    + exact Ob.
    + intros y Hy; exact Hy.
    + intros y Hy; exact Hy.
    + exact (bind_prop0_vc _ _ _ _ _ _ _ E1 Ob (atT_bs n _ T AT)).
Qed.

Lemma bind_prop_nf_vc : forall D b T n s D' n', bind_prop_nf D b T n = Some (s, D', n') -> old n b -> atT n T ->
  VC n n' s b T.
Proof.
  intros D b T n s D' n' H Ob AT.
  destruct (bind_prop_nf_inv D b T n _ H) as (s1 & D1 & n1 & Ex & Nin & _ & E1).
  injection Ex as Es ED En. subst s D' n'.
  apply (VC_bs n n1 (occ_pres b T) b T (nfT (lack_pres D n (occ_pres b T) T) (apT (bool_sub (occ_pres b T)) T)) s1 (occ_pres_ftv b T) Nin Ob).
  - apply (proj1 (nf_ftv_sub _)).
  - apply (proj1 (nf_frv_sub _)).
  - apply (bind_prop_vc _ b _ n s1 D1 n1 E1 Ob). apply (proj1 (at_nf n _)). apply atT_bs. exact AT.
Qed.

Lemma bind_propD_vc : forall D b T n s D' n', bind_propD D b T n = Some (s, D', n') -> old n b -> atT n T ->
  VC n n' s b T.
Proof.
  intros D b T n s D' n' H Ob AT. unfold bind_propD in H.
  destruct (bind_prop D b T n) as [x|] eqn:E.
  - injection H as ->. exact (bind_prop_vc _ _ _ _ _ _ _ E Ob AT).
  - exact (bind_prop_nf_vc _ _ _ _ _ _ _ H Ob AT).
Qed.

(* ---- the row binders ---- *)

Lemma ftv_row_ren : forall n n0 sq R, RD n n0 sq nob nob -> (forall x, sT sq x = typ_Var x) ->
  ftv_row (apR sq R) [<=] ftv_row R.
Proof.
  intros n n0 sq R Hr Ht y Hy. apply (proj1 (img_apR sq R)) in Hy.
  destruct (rd_imgT n n0 sq _ _ y Hr Hy) as (x & Hx & E). rewrite Ht in E. injection E as <-. exact Hx.
Qed.

Lemma frv_row_bs : forall ps R, frv_row (apR (bool_sub ps) R) [<=] frv_row R.
Proof.
  intros ps R y Hy. apply (proj2 (img_apR _ R)) in Hy.
  destruct (rd_imgR 0 0 (bool_sub ps) _ _ y (RD_bs 0 ps) Hy) as (q & Hq & E).
  rewrite bool_sub_R in E. injection E as <-. exact Hq.
Qed.

Lemma bind_row_fin_vcr : forall r R sq D0 n n0 s D' n',
  bind_row_fin r R sq D0 n0 = Some (s, D', n') -> n <= n0 -> RD n n0 sq nob nob ->
  (forall x, sT sq x = typ_Var x) -> sR sq r = row_Var r ->
  (forall q, old n q -> q `notin` frv_row R -> sR sq q = row_Var q) ->
  old n r -> atR n R -> VCR n n' s r R.
Proof.
  intros r R sq D0 n n0 s D' n' H Hl Hq Ht Er Fq Or [AT AR]. unfold bind_row_fin in H. cbv zeta in H.
  destruct (push_sort D0 (rk_sort (drk D0 r)) (AtomSetImpl.elements (ftv_fld_row (apR sq R))) n0)
    as [[sp D1] n1] eqn:E1.
  destruct (occR r (apR sp (apR sq R))) eqn:O; [ discriminate H | ].
  destruct (rsat_b D1 (rk_sort (drk D1 r)) (apR sp (apR sq R)) && lacks_ok (drk D1 r) (apR sp (apR sq R)));
    [ | discriminate H ].
  injection H as <- <- <-.
  assert (Sft : ftv_row (apR sq R) [<=] ftv_row R) by exact (ftv_row_ren n n0 sq R Hq Ht).
  assert (L1 : forall c, In c (AtomSetImpl.elements (ftv_fld_row (apR sq R))) -> old n0 c).
  { intros c Hc. apply (old_le n n0 c Hl). apply AT. apply Sft. apply ftv_fld_row_sub. apply in_elements. exact Hc. }
  destruct (RD_push _ _ _ _ _ _ _ E1 L1) as (Hl1 & R1 & F1 & G1).
  assert (Rr : RD n n1 (scomp sp sq) nob nob)
    by exact (RD_comp n n0 n1 sq sp nob nob Hl Hl1 Hq R1 (fun _ _ H => H) (fun _ _ H => H)).
  assert (Ez : apR sp (apR sq R) = apR (scomp sp sq) R) by exact (apR_comp sp sq R).
  refine (VCR_pre n n1 n1 (scomp sp sq) (sbR r (apR sp (apR sq R))) r R (apR sp (apR sq R))
            ltac:(lia) Rr _ _ _ Or _ _ (VCR_sbR n1 r _ (occR_false _ _ O))).
  - intros x Ox Hn. rewrite sT_comp, Ht. change (apT sp (typ_Var x)) with (sT sp x).
    apply F1. intros Hi. apply in_elements in Hi. exact (Hn (Sft x (ftv_fld_row_sub _ x Hi))).
  - intros q Oq Hn. rewrite sR_comp, (Fq q Oq Hn). exact (G1 q).
  - rewrite sR_comp, Er. exact (G1 r).
  - rewrite Ez. intros y Hy; exact Hy.
  - rewrite Ez. intros y Hy; exact Hy.
Qed.

Lemma bind_row_core_vcr : forall D r R n s D' n', bind_row_core D r R n = Some (s, D', n') -> old n r -> atR n R ->
  VCR n n' s r R.
Proof.
  intros D r R n s D' n' H Or AR. unfold bind_row_core in H.
  destruct (occR r R) eqn:O; [ discriminate H | ]. pose proof (occR_false _ _ O) as Nr.
  destruct (row_tail R) as [q|] eqn:Et.
  - apply (bind_row_fin_vcr r R _ _ n (S n) s D' n' H (le_S _ _ (le_n n)) (RD_ren1 n q)).
    + intros x. reflexivity.
    + cbn [sR sbR]. destruct (Atom.eq_dec r q) as [->|_]; [ exfalso; exact (Nr (row_tail_frv R q Et)) | reflexivity ].
    + intros q' _ Hn. cbn [sR sbR].
      destruct (Atom.eq_dec q' q) as [->|_]; [ exfalso; exact (Hn (row_tail_frv R q Et)) | reflexivity ].
    + exact Or.
    + exact AR.
  - apply (bind_row_fin_vcr r R sid D n n s D' n' H (le_n n) (RD_sid n nob nob)).
    + intros x. reflexivity.
    + reflexivity.
    + intros q _ _. reflexivity.
    + exact Or.
    + exact AR.
Qed.

Lemma bind_row0_vcr : forall D r R n s D' n', bind_row0 D r R n = Some (s, D', n') -> old n r -> atR n R ->
  VCR n n' s r R.
Proof.
  intros D r R n s D' n' H Or AR. unfold bind_row0 in H. cbv zeta in H.
  destruct (forallb (fun p => sat_b D (D p) typ_Bool) (abs_vars (drk D r) R)); [ | discriminate H ].
  destruct (occR r (apR (bool_sub (abs_vars (drk D r) R)) R)) eqn:O; [ discriminate H | ].
  set (ps := abs_vars (drk D r) R) in *.
  set (R0 := apR (bool_sub ps) R) in *.
  destruct (push_sort_r D (rk_sort (drk D r)) (AtomSetImpl.elements (frv_fld_row R0)) n) as [[sr D1] n1] eqn:E1.
  destruct (bind_row_core D1 r (apR sr R0) n1) as [[[s1 D2] n2]|] eqn:E2; [ | discriminate H ].
  injection H as <- <- <-.
  assert (Sfr : frv_row R0 [<=] frv_row R) by exact (frv_row_bs ps R).
  assert (L1 : forall c, In c (AtomSetImpl.elements (frv_fld_row R0)) -> old n c).
  { intros c Hc. apply (proj2 AR). apply Sfr. apply frv_fld_row_sub. apply in_elements. exact Hc. }
  destruct (RD_push_r _ _ _ _ _ _ _ E1 L1) as (Hl1 & R1 & F1 & G1).
  pose proof (occR_false _ _ O) as Nr.
  assert (Rr : RD n n1 (scomp sr (bool_sub ps)) nob nob)
    by exact (RD_comp n n n1 (bool_sub ps) sr nob nob (le_n n) Hl1 (RD_bs n ps) R1 (fun _ _ H => H) (fun _ _ H => H)).
  assert (Ez : apR sr R0 = apR (scomp sr (bool_sub ps)) R) by exact (apR_comp sr (bool_sub ps) R).
  assert (AR0 : atR n1 (apR sr R0)) by (rewrite Ez; exact (proj2 (at_rd n n1 _ Hl1 Rr) R AR)).
  refine (VCR_pre n n1 n2 (scomp sr (bool_sub ps)) s1 r R (apR sr R0) Hl1 Rr _ _ _ Or _ _
            (bind_row_core_vcr D1 r (apR sr R0) n1 s1 D2 n2 E2 (old_le n n1 r Hl1 Or) AR0)).
  - intros x Ox Hn. rewrite sT_comp. rewrite (bool_sub_out ps x (fun Hi => Hn (abs_vars_ftv _ _ _ Hi))). exact (G1 x).
  - intros q Oq Hn. rewrite sR_comp, bool_sub_R. change (apR sr (row_Var q)) with (sR sr q).
    apply F1. intros Hi. apply in_elements in Hi. exact (Hn (Sfr q (frv_fld_row_sub _ q Hi))).
  - rewrite sR_comp, bool_sub_R. change (apR sr (row_Var r)) with (sR sr r).
    apply F1. intros Hi. apply in_elements in Hi. exact (Nr (frv_fld_row_sub _ r Hi)).
  - rewrite Ez. intros y Hy; exact Hy.
  - rewrite Ez. intros y Hy; exact Hy.
Qed.

Lemma bind_row_vcr : forall D r R n s D' n', bind_row D r R n = Some (s, D', n') -> old n r -> atR n R ->
  VCR n n' s r R.
Proof.
  intros D r R n s D' n' H Or AR. unfold bind_row in H.
  destruct (bind_row0 D r R n) as [[[s0 D0] n0]|] eqn:E0.
  - injection H as <- <- <-. exact (bind_row0_vcr _ _ _ _ _ _ _ E0 Or AR).
  - destruct (forced_row (rk_sort (drk D r)) R) as [|p ps'] eqn:Ef; [ discriminate H | ].
    destruct (forallb _ _); [ | discriminate H ].
    destruct (bind_row0 D r (apR (bool_sub (p :: ps')) R) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
    injection H as <- <- <-.
    assert (Hps : forall x, In x (p :: ps') -> x `in` ftv_row R)
      by (intros x Hx; rewrite <- Ef in Hx; exact (forced_row_ftv _ _ _ Hx)).
    apply (VCR_bs n n1 (p :: ps') r R (apR (bool_sub (p :: ps')) R) s1 Hps Or).
    + intros y Hy; exact Hy.
    + intros y Hy; exact Hy.
    + exact (bind_row0_vcr _ _ _ _ _ _ _ E1 Or (atR_bs n _ R AR)).
Qed.

Lemma VCR_bs_only : forall n ps r R, (forall p, In p ps -> p `in` ftv_row R) -> VCR n n (bool_sub ps) r R.
Proof.
  intros n ps r R Hps.
  refine (conj (le_n n) (conj (RD_weaken _ _ _ _ _ (RD_bs n ps)) (conj _ (conj _ (or_introl (bool_sub_R ps r)))))).
  - intros x _ Hn. apply bool_sub_out. intros Hi. exact (Hn (Hps x Hi)).
  - intros q _ _ _. apply bool_sub_R.
Qed.

Lemma bind_row_nf_vcr : forall D r R n s D' n', bind_row_nf D r R n = Some (s, D', n') -> old n r -> atR n R ->
  VCR n n' s r R.
Proof.
  intros D r R n s D' n' H Or AR. unfold bind_row_nf in H. cbv zeta in H.
  destruct (forallb (fun p => sat_b D (D p) typ_Bool) (cut_vars D r R)); [ | discriminate H ].
  set (DL := lack_pres_row D n (cut_vars D r R) R) in H.
  assert (Hps : forall p, In p (cut_vars D r R) -> p `in` ftv_row R) by exact (cut_vars_ftv D r R).
  assert (AN : atR n (nfR DL (apR (bool_sub (cut_vars D r R)) R)))
    by exact (proj2 (at_nf n DL) _ (atR_bs n _ R AR)).
  pose proof (proj2 (nf_ftv_sub DL) (apR (bool_sub (cut_vars D r R)) R)) as N1.
  pose proof (proj2 (nf_frv_sub DL) (apR (bool_sub (cut_vars D r R)) R)) as N2.
  revert H AN N1 N2. generalize (nfR DL (apR (bool_sub (cut_vars D r R)) R)). intros N H AN N1 N2.
  assert (K : forall s1 D1 n1, bind_row DL r N n = Some (s1, D1, n1) ->
                VCR n n1 (scomp s1 (bool_sub (cut_vars D r R))) r R).
  { intros s1 D1 n1 E1. exact (VCR_bs n n1 _ r R N s1 Hps Or N1 N2 (bind_row_vcr DL r N n s1 D1 n1 E1 Or AN)). }
  destruct N as [ | q | l0 T0 R0 | l0 P0 T0 R0 ].
  - destruct (bind_row DL r row_Empty n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
    injection H as <- <- <-. exact (K _ _ _ eq_refl).
  - destruct (Atom.eq_dec q r) as [->|Hne].
    + injection H as <- <- <-. exact (VCR_bs_only n _ r R Hps).
    + destruct (bind_row DL r (row_Var q) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
      injection H as <- <- <-. exact (K _ _ _ eq_refl).
  - destruct (bind_row DL r (row_Ext l0 T0 R0) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
    injection H as <- <- <-. exact (K _ _ _ eq_refl).
  - destruct (bind_row DL r (row_Maybe l0 P0 T0 R0) n) as [[[s1 D1] n1]|] eqn:E1; [ | discriminate H ].
    injection H as <- <- <-. exact (K _ _ _ eq_refl).
Qed.

Lemma bind_rowD_vcr : forall D r R n s D' n', bind_rowD D r R n = Some (s, D', n') -> old n r -> atR n R ->
  VCR n n' s r R.
Proof.
  intros D r R n s D' n' H Or AR. unfold bind_rowD in H.
  destruct (bind_row D r R n) as [x|] eqn:E.
  - injection H as ->. exact (bind_row_vcr _ _ _ _ _ _ _ E Or AR).
  - exact (bind_row_nf_vcr _ _ _ _ _ _ _ H Or AR).
Qed.

(* ---- what a binding call promises ---- *)

Lemma vc_base : forall n n' s b X A Q, VC n n' s b X -> OldS n A -> OldS n Q -> b `in` A ->
  ftv_typ X [<=] A -> frv_typ X [<=] Q ->
  Base n n' s A Q /\ Cnt s (AtomSetImpl.remove b A) Q /\
  imgT s A Q [<=] imgT s (AtomSetImpl.remove b A) Q /\ imgR s A Q [<=] imgR s (AtomSetImpl.remove b A) Q.
Proof.
  intros n n' s b X A Q (Hl & (Tt & Rr & _) & Fx & Fq & Bt & Br) OA OQ Hb HX HQ.
  assert (Mr : AtomSetImpl.remove b (ftv_typ X) [<=] AtomSetImpl.remove b A) by fsetdec.
  destruct (img_mono s _ _ _ _ Mr HQ) as [M1 M2].
  assert (S1 : imgT s A Q [<=] imgT s (AtomSetImpl.remove b A) Q).
  { intros y Hy. apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    - destruct (Atom.eq_dec x b) as [->|Hne].
      + apply M1. exact (Bt y H).
      + apply imgT_iff. left. exists x. split; [ fsetdec | exact H ].
    - apply imgT_iff. right. exists q. split; assumption. }
  assert (S2 : imgR s A Q [<=] imgR s (AtomSetImpl.remove b A) Q).
  { intros y Hy. apply imgR_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    - destruct (Atom.eq_dec x b) as [->|Hne].
      + apply M2. exact (Br y H).
      + apply imgR_iff. left. exists x. split; [ fsetdec | exact H ].
    - apply imgR_iff. right. exists q. split; assumption. }
  assert (Sh : Shp s (AtomSetImpl.remove b A) Q).
  { split.
    - intros x Hx. assert (Hne : b <> x) by fsetdec.
      destruct (Tt x Hne) as [(y & E & _)|[E|E]]; [ left; exists y; exact E | right; left; exact E | right; right; exact E ].
    - intros q _. destruct (Rr q (fun H => H)) as (q' & E & _). exists q'. exact E. }
  refine (conj _ (conj (rd_cnt _ _ _ Sh) (conj S1 S2))).
  refine (conj Hl (conj _ (conj _ (conj _ _)))).
  - intros x Ox Hn. apply Fx; [ exact Ox | intros ->; exact (Hn Hb) | intros Hi; exact (Hn (HX x Hi)) ].
  - intros q Oq Hn. apply Fq; [ exact Oq | intros Hi; exact (Hn (HQ q Hi)) ].
  - intros y Hy. apply S1 in Hy. apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    + assert (Hne : b <> x) by fsetdec. assert (Hxa : x `in` A) by fsetdec.
      destruct (Tt x Hne) as [(z & E & Hz)|[E|E]]; rewrite E in H; cbn in H; [ | fsetdec | fsetdec ].
      apply AtomSetFacts.singleton_iff in H. subst z.
      destruct Hz as [Ey|(m & Hm1 & Hm2 & Ey)]; subst y.
      * exact (conj (or_introl Hxa) (old_le n n' x Hl (OA x Hxa))).
      * exact (conj (or_intror (old_fresh n m Hm1)) (old_ea n' m Hm2)).
    + destruct (Rr q (fun H => H)) as (q' & E & _). rewrite E in H. cbn in H. fsetdec.
  - intros y Hy. apply S2 in Hy. apply imgR_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    + assert (Hne : b <> x) by fsetdec.
      destruct (Tt x Hne) as [(z & E & _)|[E|E]]; rewrite E in H; cbn in H; fsetdec.
    + destruct (Rr q (fun H => H)) as (q' & E & Hz). rewrite E in H. cbn in H.
      apply AtomSetFacts.singleton_iff in H. subst q'.
      destruct Hz as [Ey|(m & Hm1 & Hm2 & Ey)]; subst y.
      * exact (conj (or_introl Hq) (old_le n n' q Hl (OQ q Hq))).
      * exact (conj (or_intror (old_fresh n m Hm1)) (old_ea n' m Hm2)).
Qed.

Lemma vc_prog : forall n n' s b X A Q, VC n n' s b X -> OldS n A -> OldS n Q -> b `in` A ->
  ftv_typ X [<=] A -> frv_typ X [<=] Q -> Prog n n' s A Q /\ nu (imgT s A Q) (imgR s A Q) < nu A Q.
Proof.
  intros n n' s b X A Q V OA OQ Hb HX HQ.
  destruct (vc_base n n' s b X A Q V OA OQ Hb HX HQ) as (B & [C _] & S1 & S2).
  pose proof (AtomSetProperties.subset_cardinal S1). pose proof (AtomSetProperties.subset_cardinal S2).
  pose proof (AtomSetProperties.remove_cardinal_1 Hb). unfold nu in *.
  assert (Hlt : card (imgT s A Q) + card (imgR s A Q) < card A + card Q) by lia.
  refine (conj (conj B (conj _ _)) Hlt); unfold nu; [ lia | intros E; lia ].
Qed.

Lemma vcr_prog : forall n n' s r R A Q, VCR n n' s r R -> OldS n A -> OldS n Q -> r `in` Q ->
  ftv_row R [<=] A -> frv_row R [<=] Q -> Prog n n' s A Q.
Proof.
  intros n n' s r R A Q (Hl & (Tt & Rr & _) & Fx & Fq & Br) OA OQ Hr HX HQ.
  assert (TA : forall x, x `in` A -> (exists y, sT s x = typ_Var y /\ (y `in` A \/ ~ old n y) /\ old n' y) \/
                                     sT s x = typ_Bool \/ sT s x = typ_Float).
  { intros x Hx. destruct (Tt x (fun H => H)) as [(y & E & Hy)|[E|E]]; [ left; exists y; split; [ exact E | ] | right; left; exact E | right; right; exact E ].
    destruct Hy as [->|(m & Hm1 & Hm2 & ->)];
      [ exact (conj (or_introl Hx) (old_le n n' x Hl (OA x Hx))) | exact (conj (or_intror (old_fresh n m Hm1)) (old_ea n' m Hm2)) ]. }
  assert (QA : forall q, q `in` Q -> q <> r -> exists q', sR s q = row_Var q' /\ (q' `in` Q \/ ~ old n q') /\ old n' q').
  { intros q Hq Hne. destruct (Rr q (fun E => Hne (eq_sym E))) as (y & E & Hy). exists y. split; [ exact E | ].
    destruct Hy as [->|(m & Hm1 & Hm2 & ->)];
      [ exact (conj (or_introl Hq) (old_le n n' q Hl (OQ q Hq))) | exact (conj (or_intror (old_fresh n m Hm1)) (old_ea n' m Hm2)) ]. }
  assert (FX : forall x, old n x -> x `notin` A -> sT s x = typ_Var x) by (intros x Ox Hn; apply Fx; [ exact Ox | intros Hi; exact (Hn (HX x Hi)) ]).
  assert (FQ : forall q, old n q -> q `notin` Q -> sR s q = row_Var q)
    by (intros q Oq Hn; apply Fq; [ exact Oq | intros ->; exact (Hn Hr) | intros Hi; exact (Hn (HQ q Hi)) ]).
  destruct Br as [Er|[Bt Bq]].
  - apply (rd_prog n n' s A Q Hl FX FQ TA). intros q Hq. destruct (Atom.eq_dec q r) as [->|Hne].
    + exists r. split; [ exact Er | exact (conj (or_introl Hr) (old_le n n' r Hl (OQ r Hr))) ].
    + exact (QA q Hq Hne).
  - assert (Mr : AtomSetImpl.remove r (frv_row R) [<=] AtomSetImpl.remove r Q) by fsetdec.
    destruct (img_mono s _ _ _ _ HX Mr) as [M1 M2].
    assert (S1 : imgT s A Q [<=] imgT s A (AtomSetImpl.remove r Q)).
    { intros y Hy. apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
      - apply imgT_iff. left. exists x. split; assumption.
      - destruct (Atom.eq_dec q r) as [->|Hne]; [ apply M1; exact (Bt y H) | ].
        apply imgT_iff. right. exists q. split; [ fsetdec | exact H ]. }
    assert (S2 : imgR s A Q [<=] imgR s A (AtomSetImpl.remove r Q)).
    { intros y Hy. apply imgR_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
      - apply imgR_iff. left. exists x. split; assumption.
      - destruct (Atom.eq_dec q r) as [->|Hne]; [ apply M2; exact (Bq y H) | ].
        apply imgR_iff. right. exists q. split; [ fsetdec | exact H ]. }
    assert (Sh : Shp s A (AtomSetImpl.remove r Q)).
    { split.
      - intros x Hx. destruct (TA x Hx) as [(y & E & _)|[E|E]]; [ left; exists y; exact E | right; left; exact E | right; right; exact E ].
      - intros q Hq. destruct (QA q ltac:(fsetdec) ltac:(fsetdec)) as (q' & E & _). exists q'. exact E. }
    destruct (rd_cnt s A _ Sh) as [C _].
    pose proof (AtomSetProperties.subset_cardinal S1) as K1. pose proof (AtomSetProperties.subset_cardinal S2) as K2.
    pose proof (AtomSetProperties.remove_cardinal_1 Hr) as K3. unfold nu in *.
    split; [ | split; unfold nu; [ lia | intros E; lia ] ].
    refine (conj Hl (conj FX (conj FQ (conj _ _)))).
    + intros y Hy. apply S1 in Hy. apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
      * destruct (TA x Hx) as [(z & E & Hz)|[E|E]]; rewrite E in H; cbn in H; [ | fsetdec | fsetdec ].
        apply AtomSetFacts.singleton_iff in H. subst z. exact Hz.
      * destruct (QA q ltac:(fsetdec) ltac:(fsetdec)) as (q' & E & _). rewrite E in H. cbn in H. fsetdec.
    + intros y Hy. apply S2 in Hy. apply imgR_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
      * destruct (TA x Hx) as [(z & E & _)|[E|E]]; rewrite E in H; cbn in H; fsetdec.
      * destruct (QA q ltac:(fsetdec) ltac:(fsetdec)) as (q' & E & Hz). rewrite E in H. cbn in H.
        apply AtomSetFacts.singleton_iff in H. subst q'. exact Hz.
Qed.

(* ---- the rewrite of the second row ---- *)

Lemma rewrite_row_cases : forall l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
  ftv_row R' [<=] ftv_row (apR s0 R) /\ frv_row R' [<=] frv_row (apR s0 R) /\
  ((s0 = sid /\ D0 = D /\ n1 = n /\ ftv_typ P' [<=] ftv_row R /\ frv_typ P' [<=] frv_row R /\
      ftv_typ T' [<=] ftv_row R /\ frv_typ T' [<=] frv_row R) \/
   (s0 = sid /\ D0 = D /\ n1 = S n /\ P' = typ_Bool /\ T' = typ_Var (ea n)) \/
   (exists r, row_tail R = Some r /\ rk_lacks (drk D r) l = true /\
      s0 = sbR r (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n)))) /\
      P' = typ_Bool /\ T' = typ_Var (ea n) /\ row_tail R' = Some (ea (S n)) /\
      rlacksD D0 l R' = true /\ n1 = n + 2) \/
   (exists r, row_tail R = Some r /\ r `notin` av /\
      s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) /\
      P' = typ_Var (ea n) /\ T' = typ_Var (ea (S n)) /\ row_tail R' = Some (ea (n + 2)) /\ n1 = n + 3)).
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ]; intros n P' T' R' s0 D0 n1 E;
    cbn [rewrite_row] in E.
  - injection E as <- <- <- <- <- <-. rewrite apR_id. refine (conj (fun y H => H) (conj (fun y H => H) _)).
    right. left. repeat split.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)) eqn:G; [ discriminate E | ].
    destruct (rk_lacks (drk D r) l) eqn:Lk.
    + injection E as <- <- <- <- <- <-.
      split; [ intros y Hy; cbn in Hy; fsetdec | split; [ intros y Hy; cbn [frv_row] in Hy; apply AtomSetFacts.singleton_iff in Hy; subst y;
        cbn [apR ap_row sR sbR]; destruct (Atom.eq_dec r r) as [_|C]; [ cbn; fsetdec | contradiction ] | ] ].
      right. right. left. exists r. refine (conj eq_refl (conj Lk (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj _ eq_refl))))))).
      cbn [rlacksD drk rupd]. destruct (Atom.eq_dec (ea (S n)) (ea (S n))) as [_|C]; [ exact Lk | contradiction ].
    + injection E as <- <- <- <- <- <-.
      split; [ intros y Hy; cbn in Hy; fsetdec | split; [ intros y Hy; cbn [frv_row] in Hy; apply AtomSetFacts.singleton_iff in Hy; subst y;
        cbn [apR ap_row sR sbR]; destruct (Atom.eq_dec r r) as [_|C]; [ cbn; fsetdec | contradiction ] | ] ].
      right. right. right. exists r. refine (conj eq_refl (conj _ (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
      rewrite Bool.andb_true_r in G. apply AtomSetFacts.not_mem_iff. exact G.
  - destruct (Nat.eqb l l') eqn:El.
    + injection E as <- <- <- <- <- <-. rewrite apR_id.
      split; [ intros y Hy; cbn [ftv_row]; fsetdec | split; [ intros y Hy; cbn [frv_row]; fsetdec | ] ].
      left. repeat split; intros y Hy; cbn in *; fsetdec.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- <- <- <- <- <-.
      destruct (IH n _ _ _ _ _ _ E1) as (H1 & H2 & HC).
      rewrite apR_Ext. split; [ intros y Hy; cbn [ftv_row] in Hy |- *; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply H1 in Hy; fsetdec ] | ].
      split; [ intros y Hy; cbn [frv_row] in Hy |- *; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply H2 in Hy; fsetdec ] | ].
      destruct HC as [(-> & -> & -> & F1 & F2 & F3 & F4)|[(-> & -> & -> & -> & ->)|[(q & Et & Lk & -> & -> & -> & Et' & Hl & ->)|(q & Et & Na & -> & -> & -> & Et' & ->)]]].
      * left. repeat split; intros y Hy; cbn [ftv_row frv_row]; [ apply F1 in Hy | apply F2 in Hy | apply F3 in Hy | apply F4 in Hy ]; fsetdec.
      * right. left. repeat split.
      * right. right. left. exists q. cbn [row_tail rlacksD]. refine (conj Et (conj Lk (conj eq_refl (conj eq_refl (conj eq_refl (conj Et' (conj _ eq_refl))))))).
        rewrite El, Hl. reflexivity.
      * right. right. right. exists q. cbn [row_tail]. exact (conj Et (conj Na (conj eq_refl (conj eq_refl (conj eq_refl (conj Et' eq_refl)))))).
  - destruct (Nat.eqb l l') eqn:El.
    + injection E as <- <- <- <- <- <-. rewrite apR_id.
      split; [ intros y Hy; cbn [ftv_row]; fsetdec | split; [ intros y Hy; cbn [frv_row]; fsetdec | ] ].
      left. repeat split; intros y Hy; cbn in *; fsetdec.
    + destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
      injection E as <- <- <- <- <- <-.
      destruct (IH n _ _ _ _ _ _ E1) as (H1 & H2 & HC).
      rewrite apR_Maybe. split; [ intros y Hy; cbn [ftv_row] in Hy |- *; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply H1 in Hy; fsetdec ] ] | ].
      split; [ intros y Hy; cbn [frv_row] in Hy |- *; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply H2 in Hy; fsetdec ] ] | ].
      destruct HC as [(-> & -> & -> & F1 & F2 & F3 & F4)|[(-> & -> & -> & -> & ->)|[(q & Et & Lk & -> & -> & -> & Et' & Hl & ->)|(q & Et & Na & -> & -> & -> & Et' & ->)]]].
      * left. repeat split; intros y Hy; cbn [ftv_row frv_row]; [ apply F1 in Hy | apply F2 in Hy | apply F3 in Hy | apply F4 in Hy ]; fsetdec.
      * right. left. repeat split.
      * right. right. left. exists q. cbn [row_tail rlacksD]. rewrite El. exact (conj Et (conj Lk (conj eq_refl (conj eq_refl (conj eq_refl (conj Et' (conj Hl eq_refl))))))).
      * right. right. right. exists q. cbn [row_tail]. exact (conj Et (conj Na (conj eq_refl (conj eq_refl (conj eq_refl (conj Et' eq_refl)))))).
Qed.

(* The environment after [rewrite_row] differs from the one before only at the atoms the
   rewrite draws. *)
Lemma rewrite_row_env : forall l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) ->
  (forall a, a <> ea (S n) -> D0 a = D a) /\ (forall t, old n t -> drk D0 t = drk D t).
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ]; intros n P' T' R' s0 D0 n1 E;
    cbn [rewrite_row] in E.
  - injection E as <- <- <- <- <- <-. split; reflexivity.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate E | ].
    destruct (rk_lacks (drk D r) l); injection E as <- <- <- <- <- <-; split; intros a Ha; cbn [rupd upd dsort drk];
      repeat match goal with |- context [Atom.eq_dec ?x ?y] => destruct (Atom.eq_dec x y) end;
      solve [ reflexivity | contradiction | subst; exfalso; eapply old_fresh; [ | exact Ha ]; lia ].
  - destruct (Nat.eqb l l'); [ injection E as <- <- <- <- <- <-; split; reflexivity | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
    injection E as <- <- <- <- <- <-. exact (IH _ _ _ _ _ _ _ E1).
  - destruct (Nat.eqb l l'); [ injection E as <- <- <- <- <- <-; split; reflexivity | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
    injection E as <- <- <- <- <- <-. exact (IH _ _ _ _ _ _ _ E1).
Qed.

Lemma rewrite_row_closed : forall l av D R n P' T' R' s0 D0 n1,
  rewrite_row l av D R n = Some (P', T', R', s0, D0, n1) -> n1 = S n -> row_tail R' = None.
Proof.
  intros l av D R. induction R as [ | r | l' T R IH | l' P T R IH ]; intros n P' T' R' s0 D0 n1 E Hn;
    cbn [rewrite_row] in E.
  - injection E as <- <- <- <- <- <-. reflexivity.
  - destruct (AtomSetImpl.mem r av && negb (rk_lacks (drk D r) l)); [ discriminate E | ].
    destruct (rk_lacks (drk D r) l); injection E as <- <- <- <- <- <-; lia.
  - destruct (Nat.eqb l l'); [ injection E as <- <- <- <- <- <-; lia | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
    injection E as <- <- <- <- <- <-. exact (IH _ _ _ _ _ _ _ E1 Hn).
  - destruct (Nat.eqb l l'); [ injection E as <- <- <- <- <- <-; lia | ].
    destruct (rewrite_row l av D R n) as [[[[[[P0 T0] R3] s] D1] n2]|] eqn:E1; [ | discriminate E ].
    injection E as <- <- <- <- <- <-. exact (IH _ _ _ _ _ _ _ E1 Hn).
Qed.

Lemma lack_rest_mono : forall D n l X R' l0 R,
  rlacksD D l0 R = true -> rlacksD (lack_rest D n l X R') l0 R = true.
Proof.
  intros D n l X R' l0 R H. unfold lack_rest. destruct (rlacksD D l X); [ | exact H ].
  unfold lack_tail. destruct (row_tail R') as [r|]; [ | exact H ]. destruct (inb r n); [ | exact H ].
  induction R as [ | q | l1 T R IH | l1 P T R IH ].
  - reflexivity.
  - cbn [rlacksD] in H |- *. cbn [drk rupd]. destruct (Atom.eq_dec q r) as [->|Hne]; [ | exact H ].
    cbn [rk_lacks rk_lack]. rewrite H. apply Bool.orb_true_r.
  - cbn [rlacksD] in H |- *. apply Bool.andb_true_iff in H as [H1 H2]. rewrite H1. exact (IH H2).
  - cbn [rlacksD] in H |- *. destruct (Nat.eqb l0 l1).
    + apply Bool.andb_true_iff in H as [H1 H2]. rewrite H1. cbn [andb]. exact (IH H2).
    + exact (IH H).
Qed.

Lemma lack_rest_drk : forall D n l X R t, row_tail R <> Some t -> drk (lack_rest D n l X R) t = drk D t.
Proof.
  intros D n l X R t H. unfold lack_rest, lack_tail. destruct (rlacksD D l X); [ | reflexivity ].
  destruct (row_tail R) as [q|]; [ | reflexivity ]. destruct (inb q n); [ | reflexivity ].
  cbn [drk rupd]. destruct (Atom.eq_dec t q) as [->|_]; [ contradiction | reflexivity ].
Qed.

(* [rewrite_row_cases] for the rewrite the unifiers run: in the found case the environment
   may also record that the second row's rest lacks [l]. *)
Lemma rewrite_rowD_cases : forall l av D R1' R n P' T' R' s0 D0 n1,
  rewrite_rowD l av D R1' R n = Some (P', T', R', s0, D0, n1) ->
  ftv_row R' [<=] ftv_row (apR s0 R) /\ frv_row R' [<=] frv_row (apR s0 R) /\
  ((s0 = sid /\ D0 = lack_rest D n l R1' R' /\ n1 = n /\ ftv_typ P' [<=] ftv_row R /\ frv_typ P' [<=] frv_row R /\
      ftv_typ T' [<=] ftv_row R /\ frv_typ T' [<=] frv_row R) \/
   (s0 = sid /\ D0 = D /\ n1 = S n /\ P' = typ_Bool /\ T' = typ_Var (ea n)) \/
   (exists r, row_tail R = Some r /\ rk_lacks (drk D r) l = true /\
      s0 = sbR r (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n)))) /\
      P' = typ_Bool /\ T' = typ_Var (ea n) /\ row_tail R' = Some (ea (S n)) /\
      rlacksD D0 l R' = true /\ n1 = n + 2) \/
   (exists r, row_tail R = Some r /\ r `notin` av /\
      s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) /\
      P' = typ_Var (ea n) /\ T' = typ_Var (ea (S n)) /\ row_tail R' = Some (ea (n + 2)) /\ n1 = n + 3)).
Proof.
  intros l av D R1' R n P' T' R' s0 D0 n1 H.
  destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ H) as (D0' & E & ->).
  pose proof (rewrite_row_closed _ _ _ _ _ _ _ _ _ _ _ E) as Hc.
  destruct (rewrite_row_cases _ _ _ _ _ _ _ _ _ _ _ E) as (H1 & H2 & C).
  refine (conj H1 (conj H2 _)).
  destruct C as [(-> & -> & -> & F)|[(-> & -> & -> & -> & ->)|[(r & Et & Lk & Es & EP & ET & Et' & Hl & En)|C4]]].
  - left. rewrite apR_id. exact (conj eq_refl (conj eq_refl (conj eq_refl F))).
  - right. left. rewrite (lack_rest_closed _ _ _ _ _ (Hc eq_refl)). repeat split.
  - right. right. left. exists r.
    exact (conj Et (conj Lk (conj Es (conj EP (conj ET (conj Et' (conj (lack_rest_mono _ _ _ _ _ _ _ Hl) En))))))).
  - right. right. right. exact C4.
Qed.

Lemma rewrite_rowD_env : forall l av D R1' R n P' T' R' s0 D0 n1,
  rewrite_rowD l av D R1' R n = Some (P', T', R', s0, D0, n1) ->
  (forall a, a <> ea (S n) -> D0 a = D a) /\ (forall t, old n t -> row_tail R' <> Some t -> drk D0 t = drk D t).
Proof.
  intros l av D R1' R n P' T' R' s0 D0 n1 H.
  destruct (rewrite_rowD_inv _ _ _ _ _ _ _ _ _ _ _ _ H) as (D0' & E & ->).
  destruct (rewrite_row_env _ _ _ _ _ _ _ _ _ _ _ E) as (Ens & Enr). split.
  - intros a Ha. rewrite lack_rest_sort. exact (Ens a Ha).
  - intros t Ot Ht. rewrite (lack_rest_drk _ _ _ _ _ _ Ht). exact (Enr t Ot).
Qed.

Lemma inb_ea : forall k n, k < n -> inb (ea k) n = true.
Proof.
  intros k n H. unfold inb. apply existsb_exists. exists k. split; [ apply in_seq; lia | ].
  destruct (Atom.eq_dec (ea k) (ea k)) as [_|C]; [ reflexivity | contradiction ].
Qed.

Lemma inb_old : forall t n m, old n t -> n <= m -> inb t m = inb t n.
Proof.
  intros t n m Ho Hl. destruct (inb t n) eqn:E.
  - destruct (inb_lt _ _ E) as (k & Hk & ->). apply inb_ea. lia.
  - destruct (inb t m) eqn:E2; [ | reflexivity ]. destruct (inb_lt _ _ E2) as (k & Hk & ->).
    destruct (Nat.lt_ge_cases k n) as [Lt|Ge].
    + rewrite (inb_ea k n Lt) in E. discriminate E.
    + exfalso. exact (Ho k Ge eq_refl).
Qed.

(* ---- tails, and an entry for a label ---- *)

Lemma req_tail_mut : (forall T T', teq T T' -> True) /\ (forall R R', req R R' -> row_tail R = row_tail R').
Proof. apply teq_req_mutind; intros; try exact I; cbn [row_tail]; congruence. Qed.

Lemma nfR_tail : forall D R, row_tail (nfR D R) = row_tail R.
Proof.
  intros D R. induction R as [ | q | l T R IH | l P T R IH ]; try reflexivity.
  - cbn [nfR row_tail]. exact IH.
  - rewrite nfR_maybe. destruct (is_abs P && rlacksD D l (nfR D R)); cbn [row_tail]; exact IH.
Qed.

(* A unifier that renames the atoms of two rows makes their tails one. *)
Lemma ren_tails : forall f D X Y n s D' n', unify_rD f D X Y n = Some (s, D', n') -> DOk D n -> EvR X -> EvR Y ->
  RenInj s (ftv_row X `union` ftv_row Y) (frv_row X `union` frv_row Y) -> row_tail X = row_tail Y.
Proof.
  intros f D X Y n s D' n' E Hd EX EY (_ & R2 & _ & R4).
  destruct (proj2 (unify_tD_sound f) D X Y n s D' n' E Hd EX EY) as (_ & Hq & _).
  unfold reqD in Hq. pose proof (proj2 req_tail_mut _ _ Hq) as Ht. rewrite !nfR_tail in Ht. unfold apR in Ht.
  destruct (row_tail X) as [qx|] eqn:Ex; destruct (row_tail Y) as [qy|] eqn:Ey; try reflexivity.
  - assert (Hx : qx `in` frv_row X `union` frv_row Y) by (pose proof (row_tail_frv X qx Ex); fsetdec).
    assert (Hy : qy `in` frv_row X `union` frv_row Y) by (pose proof (row_tail_frv Y qy Ey); fsetdec).
    destruct (R2 qx Hx) as (zx & Zx). destruct (R2 qy Hy) as (zy & Zy).
    rewrite (row_tail_ap_var _ _ X qx Ex), (row_tail_ap_var _ _ Y qy Ey), Zx, Zy in Ht.
    cbn in Ht. injection Ht as Ez. subst zy. f_equal. apply (R4 qx qy Hx Hy). rewrite Zx, Zy. reflexivity.
  - exfalso. assert (Hx : qx `in` frv_row X `union` frv_row Y) by (pose proof (row_tail_frv X qx Ex); fsetdec).
    destruct (R2 qx Hx) as (zx & Zx).
    rewrite (row_tail_ap_var _ _ X qx Ex), (row_tail_ap_none _ _ Y Ey), Zx in Ht. discriminate Ht.
  - exfalso. assert (Hy : qy `in` frv_row X `union` frv_row Y) by (pose proof (row_tail_frv Y qy Ey); fsetdec).
    destruct (R2 qy Hy) as (zy & Zy).
    rewrite (row_tail_ap_none _ _ X Ex), (row_tail_ap_var _ _ Y qy Ey), Zy in Ht. discriminate Ht.
Qed.

(* [nbW l R P]: an entry of [R]'s spine has label [l] and the presence [P], which is not [Bool]. *)
Fixpoint nbW (l : label) (R : row) (P : typ) : Prop :=
  match R with
  | row_Ext l' _ R' => (l = l' /\ P = typ_Unit) \/ nbW l R' P
  | row_Maybe l' P' _ R' => (l = l' /\ P = P' /\ is_abs P' = false) \/ nbW l R' P
  | _ => False
  end.

Lemma nbW_abs : forall l R P, nbW l R P -> is_abs P = false.
Proof.
  intros l R P. induction R as [ | q | l' T R IH | l' P' T R IH ]; cbn [nbW]; intros H; try contradiction.
  - destruct H as [(_ & ->)|H]; [ reflexivity | exact (IH H) ].
  - destruct H as [(_ & -> & H)|H]; [ exact H | exact (IH H) ].
Qed.

Lemma nbW_rlacks : forall D l R P, nbW l R P -> rlacksD D l R = false.
Proof.
  intros D l R P. induction R as [ | q | l' T R IH | l' P' T R IH ]; cbn [nbW rlacksD]; intros H; try contradiction.
  - destruct H as [(-> & _)|H]; [ rewrite Nat.eqb_refl; reflexivity | rewrite (IH H); apply Bool.andb_false_r ].
  - destruct H as [(-> & _ & Ha)|H]; [ rewrite Nat.eqb_refl, Ha; reflexivity | ].
    rewrite (IH H). destruct (Nat.eqb l l'); [ apply Bool.andb_false_r | reflexivity ].
Qed.

Lemma nbW_of_rlacks : forall D l R, rlacksD D l R = false ->
  (forall r, row_tail R = Some r -> rk_lacks (drk D r) l = true) -> exists P, nbW l R P.
Proof.
  intros D l R. induction R as [ | q | l' T R IH | l' P' T R IH ]; cbn [rlacksD row_tail nbW]; intros H Ht.
  - discriminate H.
  - rewrite (Ht q eq_refl) in H. discriminate H.
  - destruct (Nat.eqb l l') eqn:E; cbn in H.
    + apply Nat.eqb_eq in E. exists typ_Unit. left. split; [ exact E | reflexivity ].
    + destruct (IH H Ht) as (P & HP). exists P. right. exact HP.
  - destruct (Nat.eqb l l') eqn:E.
    + destruct (is_abs P') eqn:Ea; cbn in H.
      * destruct (IH H Ht) as (P & HP). exists P. right. exact HP.
      * apply Nat.eqb_eq in E. exists P'. left. exact (conj E (conj eq_refl eq_refl)).
    + destruct (IH H Ht) as (P & HP). exists P. right. exact HP.
Qed.

(* A row that does not lack [l] still does not after a substitution that keeps every
   entry with label [l] present and fixes the tail, read at an environment that gives the
   tail the same kind. *)
Lemma rlacksD_false_ap : forall (Da Db : denv) s l R, rlacksD Da l R = false ->
  (forall P, nbW l R P -> is_abs (apT s P) = false) ->
  (forall t, row_tail R = Some t -> sR s t = row_Var t /\ drk Db t = drk Da t) ->
  rlacksD Db l (apR s R) = false.
Proof.
  intros Da Db s l R. induction R as [ | q | l' T R IH | l' P T R IH ]; intros H Hn Ht.
  - discriminate H.
  - destruct (Ht q eq_refl) as [E1 E2]. unfold apR. cbn [ap_row]. rewrite E1. cbn [rlacksD] in H |- *.
    rewrite E2. exact H.
  - rewrite apR_Ext. cbn [rlacksD] in H |- *. destruct (Nat.eqb l l'); cbn [negb andb] in H |- *; [ reflexivity | ].
    apply IH; [ exact H | intros P0 HP; apply Hn; cbn [nbW]; right; exact HP | intros t Et; apply Ht; exact Et ].
  - rewrite apR_Maybe. cbn [rlacksD] in H |- *. destruct (Nat.eqb l l') eqn:E.
    + destruct (is_abs P) eqn:Ea.
      * pose proof (is_abs_is_Bool _ Ea) as ->. change (apT s typ_Bool) with typ_Bool. cbn [is_abs andb] in H |- *.
        apply IH; [ exact H | intros P0 HP; apply Hn; cbn [nbW]; right; exact HP | intros t Et; apply Ht; exact Et ].
      * apply Nat.eqb_eq in E. subst l'.
        rewrite (Hn P ltac:(cbn [nbW]; left; exact (conj eq_refl (conj eq_refl Ea)))). reflexivity.
    + apply IH; [ exact H | intros P0 HP; apply Hn; cbn [nbW]; right; exact HP | intros t Et; apply Ht; exact Et ].
Qed.

Lemma is_abs_nfT : forall D P, is_abs (nfT D P) = is_abs P.
Proof. intros D P. destruct P; reflexivity. Qed.

Lemma nbW_nf : forall D l R P, nbW l R P -> nbW l (nfR D R) (nfT D P).
Proof.
  intros D l R P. induction R as [ | q | l' T R IH | l' P' T R IH ]; cbn [nbW]; intros H; try contradiction.
  - cbn [nfR nbW]. destruct H as [(-> & ->)|H]; [ left; split; reflexivity | right; exact (IH H) ].
  - rewrite nfR_maybe. destruct H as [(-> & -> & Ha)|H].
    + rewrite Ha. cbn [andb nbW]. left. split; [ reflexivity | split; [ reflexivity | rewrite is_abs_nfT; exact Ha ] ].
    + destruct (is_abs P' && rlacksD D l' (nfR D R)); [ exact (IH H) | right; exact (IH H) ].
Qed.

Lemma nbW_ap : forall s l R P, nbW l R P -> is_abs (apT s P) = false -> nbW l (apR s R) (apT s P).
Proof.
  intros s l R P. induction R as [ | q | l' T R IH | l' P' T R IH ]; cbn [nbW]; intros H Ha; try contradiction.
  - rewrite apR_Ext. cbn [nbW]. destruct H as [(-> & ->)|H]; [ left; split; reflexivity | right; exact (IH H Ha) ].
  - rewrite apR_Maybe. cbn [nbW]. destruct H as [(-> & -> & _)|H];
      [ left; exact (conj eq_refl (conj eq_refl Ha)) | right; exact (IH H Ha) ].
Qed.

Lemma nbW_ftv : forall l R y, nbW l R (typ_Var y) -> y `in` ftv_row R.
Proof.
  intros l R y. induction R as [ | q | l' T R IH | l' P' T R IH ]; cbn [nbW ftv_row]; intros H; try contradiction.
  - destruct H as [(_ & E)|H]; [ discriminate E | apply IH in H; fsetdec ].
  - destruct H as [(_ & <- & _)|H]; [ cbn; fsetdec | apply IH in H; fsetdec ].
Qed.

Lemma is_abs_ap : forall s P, is_abs P = false -> (forall z, P = typ_Var z -> is_abs (sT s z) = false) ->
  is_abs (apT s P) = false.
Proof. intros s P H Hz. destruct P; try reflexivity; [ discriminate H | exact (Hz _ eq_refl) ]. Qed.

Lemma apT_nonvar : forall s T, (forall y, T <> typ_Var y) -> forall y, apT s T <> typ_Var y.
Proof. intros s T H y. destruct T; try discriminate; exfalso; exact (H _ eq_refl). Qed.

(* ---- the presence call after a rewrite onto a tail leaves the new field atom alone ---- *)

Section Guard.
Variables (lg : label) (p0 a0 r0 : atom).

Fixpoint Gd (T : typ) : Prop :=
  match T with
  | typ_Var x => x <> a0
  | typ_Arrow A B => Gd A /\ Gd B
  | typ_Record R => GdR R
  | typ_Mu B => Gd B
  | typ_Grp _ A => Gd A
  | _ => True
  end
with GdR (R : row) : Prop :=
  match R with
  | row_Empty => True
  | row_Var q => q <> r0
  | row_Ext _ T R' => Gd T /\ GdR R'
  | row_Maybe l' P T R' =>
      (l' = lg /\ P = typ_Var p0 /\ T = typ_Var a0 /\ R' = row_Var r0) \/ (Gd P /\ Gd T /\ GdR R')
  end.

Definition nodeg : row := row_Maybe lg (typ_Var p0) (typ_Var a0) (row_Var r0).

Lemma Gd_s0 : forall r,
  (forall T, a0 `notin` ftv_typ T -> r0 `notin` frv_typ T -> Gd (apT (sbR r nodeg) T)) /\
  (forall R, a0 `notin` ftv_row R -> r0 `notin` frv_row R -> GdR (apR (sbR r nodeg) R)).
Proof.
  intros r. unfold apT, apR. apply typ_row_mutind; try (intros; exact I).
  - intros A IHA B IHB Ha Hr. cbn [ap_typ Gd]. cbn [ftv_typ frv_typ] in Ha, Hr. split; [ apply IHA | apply IHB ]; fsetdec.
  - intros R IH Ha Hr. cbn [ap_typ Gd]. exact (IH Ha Hr).
  - intros a Ha _. cbn [ap_typ sT sbR idt Gd]. intros E. apply Ha. rewrite E. cbn [ftv_typ]. fsetdec.
  - intros B IH Ha Hr. cbn [ap_typ Gd]. exact (IH Ha Hr).
  - intros w A IH Ha Hr. cbn [ap_typ Gd]. exact (IH Ha Hr).
  - intros q Ha Hr. cbn [ap_row sR sbR]. destruct (Atom.eq_dec q r) as [_|_].
    + cbn [nodeg GdR]. left. repeat split.
    + cbn [GdR]. intros E. apply Hr. rewrite E. cbn [frv_row]. fsetdec.
  - intros l T IHT R IHR Ha Hr. cbn [ap_row GdR]. cbn [ftv_row frv_row] in Ha, Hr. split; [ apply IHT | apply IHR ]; fsetdec.
  - intros l P IHP T IHT R IHR Ha Hr. cbn [ap_row GdR]. cbn [ftv_row frv_row] in Ha, Hr. right.
    split; [ apply IHP | split; [ apply IHT | apply IHR ] ]; fsetdec.
Qed.

Lemma Gd_noa :
  (forall T, Gd T -> p0 `notin` ftv_typ T -> a0 `notin` ftv_typ T /\ r0 `notin` frv_typ T) /\
  (forall R, GdR R -> p0 `notin` ftv_row R -> a0 `notin` ftv_row R /\ r0 `notin` frv_row R).
Proof.
  apply typ_row_mutind; try (intros; cbn; split; fsetdec).
  - intros A IHA B IHB [GA GB] Hp. cbn [ftv_typ frv_typ] in *.
    destruct (IHA GA ltac:(fsetdec)), (IHB GB ltac:(fsetdec)). split; fsetdec.
  - intros R IH G Hp. exact (IH G Hp).
  - intros a G _. cbn [ftv_typ frv_typ]. cbn [Gd] in G. split; [ intros H; apply AtomSetFacts.singleton_iff in H; exact (G H) | fsetdec ].
  - intros B IH G Hp. exact (IH G Hp).
  - intros w A IH G Hp. exact (IH G Hp).
  - intros q G _. cbn [GdR] in G. cbn [ftv_row frv_row]. split; [ fsetdec | intros H; apply AtomSetFacts.singleton_iff in H; exact (G H) ].
  - intros l T IHT R IHR [GT GR] Hp. cbn [ftv_row frv_row] in *.
    destruct (IHT GT ltac:(fsetdec)), (IHR GR ltac:(fsetdec)). split; fsetdec.
  - intros l P IHP T IHT R IHR G Hp. cbn [ftv_row frv_row] in *.
    destruct G as [(_ & -> & _ & _)|(GP & GT & GR)].
    + exfalso. apply Hp. cbn. fsetdec.
    + destruct (IHP GP ltac:(fsetdec)), (IHT GT ltac:(fsetdec)), (IHR GR ltac:(fsetdec)). split; fsetdec.
Qed.

Lemma Gd_bs : forall ps, ~ In p0 ps -> ~ In a0 ps ->
  (forall T, Gd T -> Gd (apT (bool_sub ps) T)) /\ (forall R, GdR R -> GdR (apR (bool_sub ps) R)).
Proof.
  intros ps Hp Ha. apply typ_row_mutind; try (intros; exact I).
  - intros A IHA B IHB [GA GB]. exact (conj (IHA GA) (IHB GB)).
  - intros R IH G. exact (IH G).
  - intros a G. destruct (in_dec Atom.eq_dec a ps) as [Hi|Hn].
    + change (apT (bool_sub ps) (typ_Var a)) with (sT (bool_sub ps) a). rewrite (bool_sub_in ps a Hi). exact I.
    + change (apT (bool_sub ps) (typ_Var a)) with (sT (bool_sub ps) a). rewrite (bool_sub_out ps a Hn). exact G.
  - intros B IH G. exact (IH G).
  - intros w A IH G. exact (IH G).
  - intros q G. change (apR (bool_sub ps) (row_Var q)) with (sR (bool_sub ps) q). rewrite bool_sub_R. exact G.
  - intros l T IHT R IHR [GT GR]. rewrite apR_Ext. exact (conj (IHT GT) (IHR GR)).
  - intros l P IHP T IHT R IHR G. rewrite apR_Maybe. destruct G as [(-> & -> & -> & ->)|(GP & GT & GR)].
    + left. change (apT (bool_sub ps) (typ_Var p0)) with (sT (bool_sub ps) p0).
      change (apT (bool_sub ps) (typ_Var a0)) with (sT (bool_sub ps) a0).
      change (apR (bool_sub ps) (row_Var r0)) with (sR (bool_sub ps) r0).
      rewrite (bool_sub_out ps p0 Hp), (bool_sub_out ps a0 Ha), bool_sub_R. repeat split.
    + right. exact (conj (IHP GP) (conj (IHT GT) (IHR GR))).
Qed.

Lemma Gd_nf : forall D, (forall T, Gd T -> Gd (nfT D T)) /\ (forall R, GdR R -> GdR (nfR D R)).
Proof.
  intros D. apply typ_row_mutind; try (intros; exact I).
  - intros A IHA B IHB [GA GB]. exact (conj (IHA GA) (IHB GB)).
  - intros R IH G. exact (IH G).
  - intros a G. exact G.
  - intros B IH G. exact G.
  - intros w A IH G. exact (IH G).
  - intros q G. exact G.
  - intros l T IHT R IHR [GT GR]. exact (conj (IHT GT) (IHR GR)).
  - intros l P IHP T IHT R IHR G. rewrite nfR_maybe. destruct G as [(-> & -> & -> & ->)|(GP & GT & GR)].
    + cbn [is_abs andb nfT nfR]. left. repeat split.
    + destruct (is_abs P && rlacksD D l (nfR D R)); [ exact (IHR GR) | right; exact (conj (IHP GP) (conj (IHT GT) (IHR GR))) ].
Qed.

Lemma Gd_occ : forall x, p0 <> a0 ->
  (forall T, Gd T -> ~ In a0 (occ_pres x T)) /\ (forall R, GdR R -> ~ In a0 (occ_pres_row x R)).
Proof.
  intros x Hne. apply typ_row_mutind; try (intros; cbn; tauto).
  - intros A IHA B IHB [GA GB]. cbn [occ_pres]. intros H. apply in_app_or in H as [H|H]; [ exact (IHA GA H) | exact (IHB GB H) ].
  - intros l T IHT R IHR [GT GR]. cbn [occ_pres_row]. intros H. apply in_app_or in H as [H|H]; [ exact (IHT GT H) | exact (IHR GR H) ].
  - intros l P IHP T IHT R IHR G. destruct G as [(-> & -> & -> & ->)|(GP & GT & GR)].
    + cbn [occ_pres_row occ_pres]. rewrite app_nil_r. destruct (occ_any x (typ_Var a0)); cbn; [ intros [H|[]]; exact (Hne H) | tauto ].
    + intros H. destruct P as [ | | | | | A B | R0 | p | i | B | w A ]; cbn [occ_pres_row] in H;
        repeat (apply in_app_or in H as [H|H]); try exact (IHT GT H); try exact (IHR GR H); try exact (IHP GP H);
        try (destruct (occ_any x T); cbn in H; [ destruct H as [H|[]]; cbn [Gd] in GP; exact (GP H) | contradiction ]);
        try (cbn [is_abs] in H; contradiction).
Qed.

End Guard.

Lemma bind_prop_occ : forall D b X n s D' n', bind_prop D b X n = Some (s, D', n') -> b `notin` ftv_typ X.
Proof.
  intros D b X n s D' n' H. unfold bind_prop in H.
  destruct (bind_prop0 D b X n) eqn:E0.
  - unfold bind_prop0 in E0. destruct (occT b X) eqn:O; [ discriminate E0 | exact (occT_false _ _ O) ].
  - destruct (occT b X) eqn:O; [ discriminate H | exact (occT_false _ _ O) ].
Qed.

Lemma bpd_fix : forall lg p0 a0 r0 D X n s D' n', bind_propD D p0 X n = Some (s, D', n') ->
  Gd lg p0 a0 r0 X -> p0 <> a0 -> old n a0 -> old n p0 -> atT n X -> sT s a0 = typ_Var a0.
Proof.
  intros lg p0 a0 r0 D X n s D' n' E G Hne Oa Op AX. unfold bind_propD in E.
  destruct (bind_prop D p0 X n) as [[[s1 D1] n1]|] eqn:E1.
  - injection E as <- <- <-. pose proof (bind_prop_occ _ _ _ _ _ _ _ E1) as Np.
    destruct (proj1 (Gd_noa lg p0 a0 r0) X G Np) as [Na _].
    destruct (bind_prop_vc _ _ _ _ _ _ _ E1 Op AX) as (_ & _ & Fx & _).
    exact (Fx a0 Oa (fun E => Hne (eq_sym E)) Na).
  - destruct (bind_prop_nf_inv D p0 X n _ E) as (s1 & D1 & n1 & Ex & Nin & _ & E2).
    injection Ex as Es ED En. subst s D' n'.
    assert (Na' : ~ In a0 (occ_pres p0 X)) by exact (proj1 (Gd_occ lg p0 a0 r0 p0 Hne) X G).
    assert (GZ : Gd lg p0 a0 r0 (nfT (lack_pres D n (occ_pres p0 X) X) (apT (bool_sub (occ_pres p0 X)) X)))
      by exact (proj1 (Gd_nf lg p0 a0 r0 _) _ (proj1 (Gd_bs lg p0 a0 r0 _ Nin Na') X G)).
    pose proof (bind_prop_occ _ _ _ _ _ _ _ E2) as Np.
    destruct (proj1 (Gd_noa lg p0 a0 r0) _ GZ Np) as [Na _].
    destruct (bind_prop_vc _ _ _ _ _ _ _ E2 Op (proj1 (at_nf n _) _ (atT_bs n _ X AX))) as (_ & _ & Fx & _).
    rewrite sT_comp, (bool_sub_out _ a0 Na'). change (sT s1 a0 = typ_Var a0).
    exact (Fx a0 Oa (fun E => Hne (eq_sym E)) Na).
Qed.

Lemma pcall_fix : forall lg p0 a0 r0 f D X n s D' n', unify_tD f D X (typ_Var p0) n = Some (s, D', n') ->
  Gd lg p0 a0 r0 X -> p0 <> a0 -> old n a0 -> old n p0 -> atT n X -> sT s a0 = typ_Var a0.
Proof.
  intros lg p0 a0 r0 f D X n s D' n' E G Hne Oa Op AX.
  destruct f as [|f]; [ discriminate E | ].
  destruct X as [ | | | | | A B | R | q | i | B | w A ]; cbn [unify_tD] in E;
    try exact (bpd_fix lg p0 a0 r0 D _ n s D' n' E G Hne Oa Op AX).
  cbn [Gd] in G.
  destruct (Atom.eq_dec q p0) as [->|Hq]; [ injection E as <- _ _; reflexivity | ].
  destruct (finer_b (D p0) (D q)); [ injection E as <- _ _; cbn [sT sbT]; destruct (Atom.eq_dec a0 q) as [C|_]; [ exfalso; exact (G (eq_sym C)) | reflexivity ] | ].
  destruct (finer_b (D q) (D p0)); [ injection E as <- _ _; cbn [sT sbT]; destruct (Atom.eq_dec a0 p0) as [C|_]; [ exfalso; exact (Hne (eq_sym C)) | reflexivity ] | ].
  injection E as <- _ _. unfold meet_float. rewrite sT_comp. cbn [sT sbT].
  destruct (Atom.eq_dec a0 q) as [C|_]; [ exfalso; exact (G (eq_sym C)) | ].
  change (apT (sbT p0 typ_Float) (typ_Var a0)) with (sT (sbT p0 typ_Float) a0). cbn [sT sbT].
  destruct (Atom.eq_dec a0 p0) as [C|_]; [ exfalso; exact (Hne (eq_sym C)) | reflexivity ].
Qed.

(* ---- small tools for the induction ---- *)

Lemma U_ext : forall h h' A, (forall x, h x = h' x) -> U h A = U h' A.
Proof.
  intros h h' A H. unfold U, Ul. induction (AtomSetImpl.elements A) as [|x l IH]; cbn [fold_right];
    [ reflexivity | rewrite H, IH; reflexivity ].
Qed.

Lemma Prog_ext : forall n n' s s' A Q, (forall x, sT s x = sT s' x) -> (forall q, sR s q = sR s' q) ->
  Prog n n' s A Q -> Prog n n' s' A Q.
Proof.
  intros n n' s s' A Q Ht Hr P.
  assert (ET : imgT s A Q = imgT s' A Q).
  { unfold imgT. rewrite (U_ext _ (fun x => ftv_typ (sT s' x)) A (fun x => f_equal _ (Ht x))).
    rewrite (U_ext _ (fun q => ftv_row (sR s' q)) Q (fun q => f_equal _ (Hr q))). reflexivity. }
  assert (ER : imgR s A Q = imgR s' A Q).
  { unfold imgR. rewrite (U_ext _ (fun x => frv_typ (sT s' x)) A (fun x => f_equal _ (Ht x))).
    rewrite (U_ext _ (fun q => frv_row (sR s' q)) Q (fun q => f_equal _ (Hr q))). reflexivity. }
  destruct P as [(Hl & Fx & Fq & Ft & Fr) (C1 & C2)].
  refine (conj (conj Hl (conj _ (conj _ (conj _ _)))) (conj _ _)).
  - intros x O N. rewrite <- Ht. exact (Fx x O N).
  - intros q O N. rewrite <- Hr. exact (Fq q O N).
  - intros y Hy. rewrite <- ET in Hy. exact (Ft y Hy).
  - intros y Hy. rewrite <- ER in Hy. exact (Fr y Hy).
  - rewrite <- ET, <- ER. exact C1.
  - intros E. rewrite <- ET, <- ER in E. destruct (C2 E) as (R1 & R2 & R3 & R4).
    refine (conj _ (conj _ (conj _ _))).
    + intros x Hx. rewrite <- Ht. exact (R1 x Hx).
    + intros q Hq. rewrite <- Hr. exact (R2 q Hq).
    + intros x x' Hx Hx' E'. rewrite <- !Ht in E'. exact (R3 x x' Hx Hx' E').
    + intros q q' Hq Hq' E'. rewrite <- !Hr in E'. exact (R4 q q' Hq Hq' E').
Qed.

Lemma Prog_chain : forall n n1 n2 s1 s2 A Q A2 Q2, Prog n n1 s1 A Q -> Prog n1 n2 s2 A2 Q2 ->
  A2 [<=] imgT s1 A Q -> Q2 [<=] imgR s1 A Q -> Prog n n2 (scomp s2 s1) A Q.
Proof.
  intros n n1 n2 s1 s2 A Q A2 Q2 P1 P2 H1 H2. destruct (OldS_img _ _ _ _ _ (proj1 P1)) as [O1 O2].
  exact (Prog_comp n n1 n2 s1 s2 A Q P1 (Prog_widen _ _ _ _ _ _ _ P2 H1 H2 O1 O2)).
Qed.

Lemma Base_apT : forall n n1 s A Q T, Base n n1 s A Q -> ftv_typ T [<=] A -> frv_typ T [<=] Q ->
  atT n1 (apT s T) /\ ftv_typ (apT s T) [<=] imgT s A Q /\ frv_typ (apT s T) [<=] imgR s A Q.
Proof.
  intros n n1 s A Q T B H1 H2. destruct (img_mono s _ _ _ _ H1 H2) as [M1 M2]. destruct (img_apT s T) as [E1 E2].
  destruct (OldS_img _ _ _ _ _ B) as [O1 O2].
  assert (S1 : ftv_typ (apT s T) [<=] imgT s A Q) by (intros y Hy; apply M1; apply E1; exact Hy).
  assert (S2 : frv_typ (apT s T) [<=] imgR s A Q) by (intros y Hy; apply M2; apply E2; exact Hy).
  refine (conj (conj _ _) (conj S1 S2)); intros y Hy; [ apply O1; apply S1 | apply O2; apply S2 ]; exact Hy.
Qed.

Lemma Base_apR : forall n n1 s A Q R, Base n n1 s A Q -> ftv_row R [<=] A -> frv_row R [<=] Q ->
  atR n1 (apR s R) /\ ftv_row (apR s R) [<=] imgT s A Q /\ frv_row (apR s R) [<=] imgR s A Q.
Proof.
  intros n n1 s A Q R B H1 H2. destruct (img_mono s _ _ _ _ H1 H2) as [M1 M2]. destruct (img_apR s R) as [E1 E2].
  destruct (OldS_img _ _ _ _ _ B) as [O1 O2].
  assert (S1 : ftv_row (apR s R) [<=] imgT s A Q) by (intros y Hy; apply M1; apply E1; exact Hy).
  assert (S2 : frv_row (apR s R) [<=] imgR s A Q) by (intros y Hy; apply M2; apply E2; exact Hy).
  refine (conj (conj _ _) (conj S1 S2)); intros y Hy; [ apply O1; apply S1 | apply O2; apply S2 ]; exact Hy.
Qed.

Lemma sound_t : forall f D T1 T2 n s D' n', unify_tD f D T1 T2 n = Some (s, D', n') -> DOk D n -> EvT T1 -> EvT T2 ->
  OkS s /\ DOk D' n' /\ KR D D' s.
Proof.
  intros f D T1 T2 n s D' n' E Hd H1 H2.
  destruct (proj1 (unify_tD_sound f) D T1 T2 n s D' n' E Hd H1 H2) as (Ho & _ & [_ Hg]).
  destruct (Hg Hd) as (_ & _ & Hd' & _ & _ & Hk). exact (conj Ho (conj Hd' Hk)).
Qed.

Lemma sound_t_nf : forall f D T1 T2 n s D' n', unify_tD f D (nfT D T1) (nfT D T2) n = Some (s, D', n') ->
  DOk D n -> EvT T1 -> EvT T2 -> OkS s /\ DOk D' n' /\ KR D D' s.
Proof. intros f D T1 T2 n s D' n' E Hd H1 H2. exact (sound_t _ _ _ _ _ _ _ _ E Hd (EvT_nfT _ _ H1) (EvT_nfT _ _ H2)). Qed.

Lemma sound_r : forall f D R1 R2 n s D' n', unify_rD f D R1 R2 n = Some (s, D', n') -> DOk D n -> EvR R1 -> EvR R2 ->
  OkS s /\ DOk D' n' /\ KR D D' s /\ reqD D' (apR s R1) (apR s R2).
Proof.
  intros f D R1 R2 n s D' n' E Hd H1 H2.
  destruct (proj2 (unify_tD_sound f) D R1 R2 n s D' n' E Hd H1 H2) as (Ho & Hq & [_ Hg]).
  destruct (Hg Hd) as (_ & _ & Hd' & _ & _ & Hk). exact (conj Ho (conj Hd' (conj Hk Hq))).
Qed.

Lemma EvT_sub : forall T A Q, EvS A -> EvS Q -> ftv_typ T [<=] A -> frv_typ T [<=] Q -> EvT T.
Proof. intros T A Q HA HQ H1 H2. split; intros y Hy; [ apply HA; apply H1 | apply HQ; apply H2 ]; exact Hy. Qed.

Lemma EvR_sub : forall R A Q, EvS A -> EvS Q -> ftv_row R [<=] A -> frv_row R [<=] Q -> EvR R.
Proof. intros R A Q HA HQ H1 H2. split; intros y Hy; [ apply HA; apply H1 | apply HQ; apply H2 ]; exact Hy. Qed.

Lemma atT_sub : forall n T A Q, OldS n A -> OldS n Q -> ftv_typ T [<=] A -> frv_typ T [<=] Q -> atT n T.
Proof. intros n T A Q HA HQ H1 H2. split; intros y Hy; [ apply HA; apply H1 | apply HQ; apply H2 ]; exact Hy. Qed.

Lemma atR_sub : forall n R A Q, OldS n A -> OldS n Q -> ftv_row R [<=] A -> frv_row R [<=] Q -> atR n R.
Proof. intros n R A Q HA HQ H1 H2. split; intros y Hy; [ apply HA; apply H1 | apply HQ; apply H2 ]; exact Hy. Qed.

Lemma row_head_facts : forall R l P T R', row_head R = Some (l, P, T, R') ->
  ftv_typ P [<=] ftv_row R /\ frv_typ P [<=] frv_row R /\ ftv_typ T [<=] ftv_row R /\ frv_typ T [<=] frv_row R /\
  ftv_row R' [<=] ftv_row R /\ frv_row R' [<=] frv_row R /\ row_tail R' = row_tail R /\
  (R = row_Ext l T R' /\ P = typ_Unit \/ R = row_Maybe l P T R').
Proof.
  intros R l P T R' H. destruct R as [ | q | l0 T0 R0 | l0 P0 T0 R0 ]; cbn [row_head] in H; try discriminate H;
    injection H as <- <- <- <-.
  - cbn [ftv_row frv_row ftv_typ frv_typ row_tail]. repeat split; try (intros y Hy; fsetdec). left. split; reflexivity.
  - cbn [ftv_row frv_row row_tail]. repeat split; try (intros y Hy; fsetdec). right. reflexivity.
Qed.

Lemma Prog_bs : forall n ps A Q, (forall p, In p ps -> p `in` A) -> OldS n A -> OldS n Q -> Prog n n (bool_sub ps) A Q.
Proof.
  intros n ps A Q Hps OA OQ. apply (rd_prog n n _ A Q (le_n n)).
  - intros x _ Hn. apply bool_sub_out. intros Hi. exact (Hn (Hps x Hi)).
  - intros q _ _. apply bool_sub_R.
  - intros x Hx. destruct (bool_sub_T_cases ps x) as [E|E]; [ left; exists x; exact (conj E (conj (or_introl Hx) (OA x Hx))) | right; left; exact E ].
  - intros q Hq. exists q. exact (conj (bool_sub_R ps q) (conj (or_introl Hq) (OQ q Hq))).
Qed.

(* ---- a call of a variable the other side does not mention ---- *)

Lemma vvar_shape : forall a b s, a <> b -> (s = sbT a (typ_Var b) \/ s = sbT b (typ_Var a) \/ s = meet_float a b) ->
  (forall q, sR s q = row_Var q) /\
  (forall x, x <> a -> x <> b -> sT s x = typ_Var x) /\
  ((sT s a = typ_Var b /\ sT s b = typ_Var b) \/ (sT s a = typ_Var a /\ sT s b = typ_Var a) \/
   (sT s a = typ_Float /\ sT s b = typ_Float)).
Proof.
  intros a b s Hab [->|[->| ->]].
  - refine (conj (fun q => eq_refl) (conj _ _)).
    + intros x Ha _. cbn [sT sbT]. destruct (Atom.eq_dec x a) as [C|_]; [ contradiction | reflexivity ].
    + left. cbn [sT sbT]. destruct (Atom.eq_dec a a) as [_|C]; [ | contradiction ].
      destruct (Atom.eq_dec b a) as [C|_]; [ exfalso; exact (Hab (eq_sym C)) | split; reflexivity ].
  - refine (conj (fun q => eq_refl) (conj _ _)).
    + intros x _ Hb. cbn [sT sbT]. destruct (Atom.eq_dec x b) as [C|_]; [ contradiction | reflexivity ].
    + right. left. cbn [sT sbT]. destruct (Atom.eq_dec b b) as [_|C]; [ | contradiction ].
      destruct (Atom.eq_dec a b) as [C|_]; [ contradiction | split; reflexivity ].
  - unfold meet_float. refine (conj (fun q => eq_refl) (conj _ _)).
    + intros x Ha Hb. rewrite sT_comp. cbn [sT sbT]. destruct (Atom.eq_dec x a) as [C|_]; [ contradiction | ].
      change (apT (sbT b typ_Float) (typ_Var x)) with (sT (sbT b typ_Float) x). cbn [sT sbT].
      destruct (Atom.eq_dec x b) as [C|_]; [ contradiction | reflexivity ].
    + right. right. rewrite !sT_comp. cbn [sT sbT]. destruct (Atom.eq_dec a a) as [_|C]; [ | contradiction ].
      destruct (Atom.eq_dec b a) as [C|_]; [ exfalso; exact (Hab (eq_sym C)) | ].
      change (apT (sbT b typ_Float) (typ_Var b)) with (sT (sbT b typ_Float) b). cbn [sT sbT].
      destruct (Atom.eq_dec b b) as [_|C]; [ split; reflexivity | contradiction ].
Qed.

Lemma bcount : forall s b A Q, Cnt s (AtomSetImpl.remove b A) Q ->
  imgT s A Q [<=] imgT s (AtomSetImpl.remove b A) Q -> imgR s A Q [<=] imgR s (AtomSetImpl.remove b A) Q ->
  nu (imgT s A Q) (imgR s A Q) <= nu (AtomSetImpl.remove b A) Q /\
  (nu (imgT s A Q) (imgR s A Q) = nu (AtomSetImpl.remove b A) Q -> RenInj s (AtomSetImpl.remove b A) Q).
Proof.
  intros s b A Q [C1 C2] S1 S2. pose proof (AtomSetProperties.subset_cardinal S1) as K1.
  pose proof (AtomSetProperties.subset_cardinal S2) as K2. unfold nu in *. split; [ lia | intros E; apply C2; lia ].
Qed.

Definition VCall (n n' : nat) (s : sub) (b : atom) (X : typ) : Prop :=
  n <= n' /\
  (forall q, exists q', sR s q = row_Var q' /\ (q' = q \/ exists m, n <= m /\ m < n' /\ q' = ea m)) /\
  (forall q q', old n q -> old n q' -> sR s q = sR s q' -> q = q') /\
  (forall x y, x <> b -> sT s x = typ_Var y -> y = x \/ y = b \/ exists m, n <= m /\ m < n' /\ y = ea m) /\
  (forall x, old n x -> x <> b -> x `notin` ftv_typ X -> sT s x = typ_Var x) /\
  (forall A Q, OldS n A -> OldS n Q -> b `in` A -> ftv_typ X [<=] A -> frv_typ X [<=] Q ->
     Base n n' s A Q /\ nu (imgT s A Q) (imgR s A Q) <= nu (AtomSetImpl.remove b A) Q /\
     (nu (imgT s A Q) (imgR s A Q) = nu (AtomSetImpl.remove b A) Q -> RenInj s (AtomSetImpl.remove b A) Q)).

Lemma vcall_vc : forall n n' s b X, VC n n' s b X -> VCall n n' s b X.
Proof.
  intros n n' s b X V. pose proof V as (Hl & (Tt & Rr & Ii) & Fx & Fq & Bt & Br).
  refine (conj Hl (conj _ (conj _ (conj _ (conj Fx _))))).
  - intros q. destruct (Rr q (fun H => H)) as (q' & E1 & H1). exists q'. exact (conj E1 H1).
  - intros q q' O1 O2 E1. exact (Ii q q' O1 O2 (fun H => H) (fun H => H) E1).
  - intros x y Hx E1. destruct (Tt x (fun E2 => Hx (eq_sym E2))) as [(z & Ez & Hz)|[Ez|Ez]]; rewrite E1 in Ez; try discriminate Ez.
    injection Ez as <-. destruct Hz as [->|Hz]; [ left; reflexivity | right; right; exact Hz ].
  - intros A Q OA OQ Hb HX HQ. destruct (vc_base _ _ _ _ _ _ _ V OA OQ Hb HX HQ) as (B & C & S1 & S2).
    exact (conj B (bcount s b A Q C S1 S2)).
Qed.

Lemma vcall_var : forall n a b s, a <> b -> (s = sbT a (typ_Var b) \/ s = sbT b (typ_Var a) \/ s = meet_float a b) ->
  VCall n n s b (typ_Var a).
Proof.
  intros n a b s Hab Hs. destruct (vvar_shape a b s Hab Hs) as (Hr & Hx & Hab').
  refine (conj (le_n n) (conj _ (conj _ (conj _ (conj _ _))))).
  - intros q. exists q. split; [ exact (Hr q) | left; reflexivity ].
  - intros q q' _ _ E. rewrite !Hr in E. injection E as E. exact E.
  - intros x y Hxb E. destruct (Atom.eq_dec x a) as [->|Hxa].
    + destruct Hab' as [(E1 & _)|[(E1 & _)|(E1 & _)]]; rewrite E1 in E; try discriminate E; injection E as <-;
        [ right; left; reflexivity | left; reflexivity ].
    + rewrite (Hx x Hxa Hxb) in E. injection E as <-. left. reflexivity.
  - intros x _ Hxb Hn. apply Hx; [ intros ->; apply Hn; cbn; fsetdec | exact Hxb ].
  - intros A Q OA OQ Hb HX HQ. assert (Ha : a `in` A) by (apply HX; cbn; fsetdec).
    assert (P : Prog n n s A Q).
    { apply (rd_prog n n s A Q (le_n n)).
      - intros x Ox Hn. apply Hx; intros ->; contradiction.
      - intros q _ _. apply Hr.
      - intros x Hxa. destruct (Atom.eq_dec x a) as [->|Hne1]; [ | destruct (Atom.eq_dec x b) as [->|Hne2] ].
        + destruct Hab' as [(E1 & _)|[(E1 & _)|(E1 & _)]]; rewrite E1;
            [ left; exists b; exact (conj eq_refl (conj (or_introl Hb) (OA b Hb)))
            | left; exists a; exact (conj eq_refl (conj (or_introl Ha) (OA a Ha)))
            | right; right; reflexivity ].
        + destruct Hab' as [(_ & E1)|[(_ & E1)|(_ & E1)]]; rewrite E1;
            [ left; exists b; exact (conj eq_refl (conj (or_introl Hb) (OA b Hb)))
            | left; exists a; exact (conj eq_refl (conj (or_introl Ha) (OA a Ha)))
            | right; right; reflexivity ].
        + rewrite (Hx x Hne1 Hne2). left. exists x. exact (conj eq_refl (conj (or_introl Hxa) (OA x Hxa))).
      - intros q Hq. exists q. exact (conj (Hr q) (conj (or_introl Hq) (OQ q Hq))). }
    split; [ exact (proj1 P) | ].
    assert (Sh : Shp s (AtomSetImpl.remove b A) Q).
    { split.
      - intros x Hxr. destruct (Atom.eq_dec x a) as [->|Hne1].
        + destruct Hab' as [(E1 & _)|[(E1 & _)|(E1 & _)]]; rewrite E1;
            [ left; exists b; reflexivity | left; exists a; reflexivity | right; right; reflexivity ].
        + assert (Hne2 : x <> b) by (intros ->; fsetdec). rewrite (Hx x Hne1 Hne2). left. exists x. reflexivity.
      - intros q _. exists q. exact (Hr q). }
    apply (bcount s b A Q (rd_cnt _ _ _ Sh)).
    + intros y Hy. apply imgT_iff in Hy. apply imgT_iff. destruct Hy as [(x & Hxa & H)|(q & Hq & H)].
      * destruct (Atom.eq_dec x b) as [->|Hne]; [ | left; exists x; split; [ fsetdec | exact H ] ].
        left. exists a. split; [ fsetdec | ].
        destruct Hab' as [(E1 & E2)|[(E1 & E2)|(E1 & E2)]]; rewrite E2 in H; rewrite E1; cbn in H |- *; [ exact H | exact H | fsetdec ].
      * right. exists q. split; assumption.
    + intros y Hy. apply imgR_iff in Hy. apply imgR_iff. destruct Hy as [(x & Hxa & H)|(q & Hq & H)].
      * exfalso. destruct (Atom.eq_dec x a) as [->|Hne1]; [ | destruct (Atom.eq_dec x b) as [->|Hne2] ].
        -- destruct Hab' as [(E1 & _)|[(E1 & _)|(E1 & _)]]; rewrite E1 in H; cbn in H; fsetdec.
        -- destruct Hab' as [(_ & E1)|[(_ & E1)|(_ & E1)]]; rewrite E1 in H; cbn in H; fsetdec.
        -- rewrite (Hx x Hne1 Hne2) in H. cbn in H. fsetdec.
      * right. exists q. split; assumption.
Qed.

Lemma vcall : forall f D X b n s D' n', unify_tD f D X (typ_Var b) n = Some (s, D', n') ->
  X <> typ_Var b -> old n b -> atT n X -> VCall n n' s b X.
Proof.
  intros f D X b n s D' n' E Hne Ob AX.
  destruct f as [|f]; [ discriminate E | ].
  destruct X as [ | | | | | A0 B0 | R0 | a | i | B0 | w A0 ]; cbn [unify_tD] in E;
    try exact (vcall_vc _ _ _ _ _ (bind_propD_vc _ _ _ _ _ _ _ E Ob AX)).
  assert (Ha : a <> b) by (intros ->; exact (Hne eq_refl)).
  destruct (Atom.eq_dec a b) as [C|_]; [ contradiction | ].
  destruct (finer_b (D b) (D a)); [ injection E as <- _ <-; exact (vcall_var n a b _ Ha (or_introl eq_refl)) | ].
  destruct (finer_b (D a) (D b)); [ injection E as <- _ <-; exact (vcall_var n a b _ Ha (or_intror (or_introl eq_refl))) | ].
  injection E as <- _ <-. exact (vcall_var n a b _ Ha (or_intror (or_intror eq_refl))).
Qed.

Lemma pres_bool : forall f D X n s D' n', unify_tD f D X typ_Bool n = Some (s, D', n') ->
  (X = typ_Bool /\ s = sid /\ D' = D /\ n' = n) \/ (exists q, X = typ_Var q /\ bind_propD D q typ_Bool n = Some (s, D', n')).
Proof.
  intros f D X n s D' n' E. destruct f as [|f]; [ discriminate E | ].
  destruct X; cbn [unify_tD] in E; try discriminate E.
  - injection E as <- <- <-. left. repeat split.
  - right. eexists. split; [ reflexivity | exact E ].
Qed.

Lemma Base_sbR : forall n n1 r X A Q, n <= n1 -> OldS n A -> OldS n Q -> r `in` Q ->
  (forall y, y `in` ftv_row X -> ~ old n y /\ old n1 y) -> (forall y, y `in` frv_row X -> ~ old n y /\ old n1 y) ->
  Base n n1 (sbR r X) A Q /\
  imgT (sbR r X) A Q [<=] A `union` ftv_row X /\ imgR (sbR r X) A Q [<=] AtomSetImpl.remove r Q `union` frv_row X /\
  ftv_row X [<=] imgT (sbR r X) A Q /\ frv_row X [<=] imgR (sbR r X) A Q.
Proof.
  intros n n1 r X A Q Hl OA OQ Hr HXt HXr.
  assert (S1 : imgT (sbR r X) A Q [<=] A `union` ftv_row X).
  { intros y Hy. apply imgT_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    - cbn [sT sbR idt ftv_typ] in H. apply AtomSetFacts.singleton_iff in H. subst. fsetdec.
    - cbn [sR sbR] in H. destruct (Atom.eq_dec q r) as [_|_]; [ fsetdec | cbn in H; fsetdec ]. }
  assert (S2 : imgR (sbR r X) A Q [<=] AtomSetImpl.remove r Q `union` frv_row X).
  { intros y Hy. apply imgR_iff in Hy. destruct Hy as [(x & Hx & H)|(q & Hq & H)].
    - cbn [sT sbR idt frv_typ] in H. fsetdec.
    - cbn [sR sbR] in H. destruct (Atom.eq_dec q r) as [_|Hne]; [ fsetdec | ].
      cbn in H. apply AtomSetFacts.singleton_iff in H. subst. fsetdec. }
  assert (S3 : ftv_row X [<=] imgT (sbR r X) A Q).
  { intros y Hy. apply imgT_iff. right. exists r. split; [ exact Hr | cbn [sR sbR] ].
    destruct (Atom.eq_dec r r) as [_|C]; [ exact Hy | contradiction ]. }
  assert (S4 : frv_row X [<=] imgR (sbR r X) A Q).
  { intros y Hy. apply imgR_iff. right. exists r. split; [ exact Hr | cbn [sR sbR] ].
    destruct (Atom.eq_dec r r) as [_|C]; [ exact Hy | contradiction ]. }
  refine (conj (conj Hl (conj _ (conj _ (conj _ _)))) (conj S1 (conj S2 (conj S3 S4)))).
  - intros x _ _. reflexivity.
  - intros q _ Hn. cbn [sR sbR]. destruct (Atom.eq_dec q r) as [->|_]; [ contradiction | reflexivity ].
  - intros y Hy. apply S1 in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy].
    + exact (conj (or_introl Hy) (old_le n n1 y Hl (OA y Hy))).
    + destruct (HXt y Hy) as [H1 H2]. exact (conj (or_intror H1) H2).
  - intros y Hy. apply S2 in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy].
    + assert (Hq : y `in` Q) by fsetdec. exact (conj (or_introl Hq) (old_le n n1 y Hl (OQ y Hq))).
    + destruct (HXr y Hy) as [H1 H2]. exact (conj (or_intror H1) H2).
Qed.

(* ---- the induction ---- *)

Definition PT (f : nat) : Prop := forall D T1 T2 n s D' n',
  unify_tD f D T1 T2 n = Some (s, D', n') -> DOk D n -> EvT T1 -> EvT T2 -> atT n T1 -> atT n T2 ->
  Prog n n' s (ftv_typ T1 `union` ftv_typ T2) (frv_typ T1 `union` frv_typ T2).

Definition PR (f : nat) : Prop := forall D R1 R2 n s D' n',
  unify_rD f D R1 R2 n = Some (s, D', n') -> DOk D n -> EvR R1 -> EvR R2 -> atR n R1 -> atR n R2 ->
  Prog n n' s (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2).

(* The field call of [unify_rD] runs on normal forms, whose atoms are among the fields'. *)
Lemma IT_nf : forall f, PT f -> forall D X Y n s D' n',
  unify_tD f D (nfT D X) (nfT D Y) n = Some (s, D', n') -> DOk D n -> EvT X -> EvT Y -> atT n X -> atT n Y ->
  Prog n n' s (ftv_typ X `union` ftv_typ Y) (frv_typ X `union` frv_typ Y).
Proof.
  intros f IT D X Y n s D' n' E Hd EX EY AX AY.
  pose proof (IT _ _ _ _ _ _ _ E Hd (EvT_nfT _ _ EX) (EvT_nfT _ _ EY)
                (proj1 (at_nf n D) _ AX) (proj1 (at_nf n D) _ AY)) as P.
  pose proof (proj1 (nf_ftv_sub D) X) as A1. pose proof (proj1 (nf_ftv_sub D) Y) as A2.
  pose proof (proj1 (nf_frv_sub D) X) as B1. pose proof (proj1 (nf_frv_sub D) Y) as B2.
  apply (Prog_widen _ _ _ _ _ _ _ P).
  - clear -A1 A2. intros y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy];
      apply AtomSetFacts.union_iff; [ left; apply A1 | right; apply A2 ]; exact Hy.
  - clear -B1 B2. intros y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy];
      apply AtomSetFacts.union_iff; [ left; apply B1 | right; apply B2 ]; exact Hy.
  - intros y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ exact (proj1 AX y Hy) | exact (proj1 AY y Hy) ].
  - intros y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ exact (proj2 AX y Hy) | exact (proj2 AY y Hy) ].
Qed.

Lemma Prog_lower : forall n n1 n2 s A Q, n <= n1 -> Prog n1 n2 s A Q -> Prog n n2 s A Q.
Proof.
  intros n n1 n2 s A Q Hl [(Hl1 & Fx & Fq & Ft & Fr) C]. refine (conj (conj (Nat.le_trans _ _ _ Hl Hl1) (conj _ (conj _ (conj _ _)))) C).
  - intros x Ox Hn. exact (Fx x (old_le n n1 x Hl Ox) Hn).
  - intros q Oq Hn. exact (Fq q (old_le n n1 q Hl Oq) Hn).
  - intros y Hy. destruct (Ft y Hy) as [[H|H] H2]; [ exact (conj (or_introl H) H2) | exact (conj (or_intror (not_old_mono n n1 y Hl H)) H2) ].
  - intros y Hy. destruct (Fr y Hy) as [[H|H] H2]; [ exact (conj (or_introl H) H2) | exact (conj (or_intror (not_old_mono n n1 y Hl H)) H2) ].
Qed.

Lemma RenInj_sub : forall s A Q A' Q', RenInj s A Q -> A' [<=] A -> Q' [<=] Q -> RenInj s A' Q'.
Proof.
  intros s A Q A' Q' (R1 & R2 & R3 & R4) HA HQ. refine (conj _ (conj _ (conj _ _))).
  - intros x Hx. exact (R1 x (HA x Hx)).
  - intros q Hq. exact (R2 q (HQ q Hq)).
  - intros x x' Hx Hx' E. exact (R3 x x' (HA x Hx) (HA x' Hx') E).
  - intros q q' Hq Hq' E. exact (R4 q q' (HQ q Hq) (HQ q' Hq') E).
Qed.

Lemma seq_count : forall n n1 n2 s1 s2 A Q A' Q', Base n n1 s1 A Q -> Base n1 n2 s2 A' Q' ->
  imgT s1 A Q [<=] A' -> imgR s1 A Q [<=] Q' ->
  (forall y, y `in` A' -> y `in` imgT s1 A Q \/ ~ old n y) -> (forall y, y `in` Q' -> y `in` imgR s1 A Q \/ ~ old n y) ->
  Base n n2 (scomp s2 s1) A Q /\
  nu (imgT (scomp s2 s1) A Q) (imgR (scomp s2 s1) A Q) <= nu (imgT s2 A' Q') (imgR s2 A' Q') /\
  imgT (scomp s2 s1) A Q [<=] imgT s2 A' Q' /\ imgR (scomp s2 s1) A Q [<=] imgR s2 A' Q' /\
  (RenInj s1 A Q -> RenInj s2 A' Q' -> RenInj (scomp s2 s1) A Q).
Proof.
  intros n n1 n2 s1 s2 A Q A' Q' B1 B2 H1 H2 H3 H4.
  destruct (img_comp s2 s1 A Q) as [C1 C2]. destruct (img_mono s2 _ _ _ _ H1 H2) as [M1 M2].
  assert (S1 : imgT (scomp s2 s1) A Q [<=] imgT s2 A' Q') by (intros y Hy; apply M1; apply C1; exact Hy).
  assert (S2 : imgR (scomp s2 s1) A Q [<=] imgR s2 A' Q') by (intros y Hy; apply M2; apply C2; exact Hy).
  refine (conj (Base_comp n n1 n2 s1 s2 A Q A' Q' B1 B2 H1 H2 H3 H4) (conj _ (conj S1 (conj S2 _)))).
  - pose proof (AtomSetProperties.subset_cardinal S1). pose proof (AtomSetProperties.subset_cardinal S2). unfold nu. lia.
  - intros R1 R2. exact (RenInj_comp s2 s1 A Q R1 (RenInj_sub s2 A' Q' _ _ R2 H1 H2)).
Qed.

Lemma absent_clash_var : forall D m l P T T' R R' p D', absent_clash D m l P T T' R R' = Some (p :: nil, D') ->
  P = typ_Var p.
Proof.
  intros D m l P T T' R R' p D' H.
  destruct (absent_clash_inv _ _ _ _ _ _ _ _ _ _ H) as ([(q & -> & Eq & _)|(_ & Eq)] & _); [ | discriminate Eq ].
  injection Eq as ->. reflexivity.
Qed.

Lemma absent_clash_ps : forall D m l P T T' R R' ps D', absent_clash D m l P T T' R R' = Some (ps, D') ->
  forall q, In q ps -> P = typ_Var q.
Proof.
  intros D m l P T T' R R' ps D' H q Hq.
  destruct (absent_clash_inv _ _ _ _ _ _ _ _ _ _ H) as ([(p & -> & -> & _)|(_ & ->)] & _);
    [ destruct Hq as [<-|[]]; reflexivity | destruct Hq ].
Qed.

Definition Ctx (f : nat) (D : denv) (R1 R2 : row) (n : nat) (l : label) (P T : typ) (R1' : row)
  (P' T' : typ) (R2' : row) (s0 : sub) (D0 : denv) (n1 : nat) (sp : sub) (D1 : denv) (n2 : nat) : Prop :=
  PT f /\ PR f /\ row_head R1 = Some (l, P, T, R1') /\ DOk D n /\ EvR R1 /\ EvR R2 /\ atR n R1 /\ atR n R2 /\
  rewrite_rowD l (side_av R1) D R1' R2 n = Some (P', T', R2', s0, D0, n1) /\
  unify_tD f D0 (apT s0 P) P' n1 = Some (sp, D1, n2).

(* What every arm reads off the context. *)
Lemma ctx_facts : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2,
  Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ->
  let JT := ftv_row R1 `union` ftv_row R2 in let JQ := frv_row R1 `union` frv_row R2 in
  OldS n JT /\ OldS n JQ /\ EvS JT /\ EvS JQ /\
  ftv_typ P [<=] JT /\ frv_typ P [<=] JQ /\ ftv_typ T [<=] JT /\ frv_typ T [<=] JQ /\
  ftv_row R1' [<=] JT /\ frv_row R1' [<=] JQ /\ ftv_row R2 [<=] JT /\ frv_row R2 [<=] JQ /\
  EvT P /\ EvT T /\ EvR R1' /\ atT n P /\ atT n T /\ atR n R1' /\
  OkS s0 /\ EvT P' /\ EvT T' /\ EvR R2' /\ DOk D0 n1 /\ n <= n1 /\
  OkS sp /\ DOk D1 n2 /\ KR D0 D1 sp /\ row_tail R1' = row_tail R1 /\
  (R1 = row_Ext l T R1' /\ P = typ_Unit \/ R1 = row_Maybe l P T R1').
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 (IT & IR & Hh & Hd & ER1 & ER2 & AR1 & AR2 & E0 & E1) JT JQ.
  destruct (row_head_facts _ _ _ _ _ Hh) as (F1 & F2 & F3 & F4 & F5 & F6 & Ft & Fs).
  assert (OT : OldS n JT) by (intros y Hy; unfold JT in Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy];
                              [ exact (proj1 AR1 y Hy) | exact (proj1 AR2 y Hy) ]).
  assert (OQ : OldS n JQ) by (intros y Hy; unfold JQ in Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy];
                              [ exact (proj2 AR1 y Hy) | exact (proj2 AR2 y Hy) ]).
  assert (VT : EvS JT) by (intros y Hy; unfold JT in Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy];
                           [ exact (proj1 ER1 y Hy) | exact (proj1 ER2 y Hy) ]).
  assert (VQ : EvS JQ) by (intros y Hy; unfold JQ in Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy];
                           [ exact (proj2 ER1 y Hy) | exact (proj2 ER2 y Hy) ]).
  assert (G1 : ftv_typ P [<=] JT) by (unfold JT; fsetdec). assert (G2 : frv_typ P [<=] JQ) by (unfold JQ; fsetdec).
  assert (G3 : ftv_typ T [<=] JT) by (unfold JT; fsetdec). assert (G4 : frv_typ T [<=] JQ) by (unfold JQ; fsetdec).
  assert (G5 : ftv_row R1' [<=] JT) by (unfold JT; fsetdec). assert (G6 : frv_row R1' [<=] JQ) by (unfold JQ; fsetdec).
  assert (G7 : ftv_row R2 [<=] JT) by (unfold JT; fsetdec). assert (G8 : frv_row R2 [<=] JQ) by (unfold JQ; fsetdec).
  destruct (rewrite_rowD_sound _ _ _ _ _ _ _ _ _ _ _ _ E0 ER2) as (Ok0 & EP' & ET' & ER2' & _ & [Hl0 G0]).
  destruct (G0 Hd) as (_ & _ & Hd0 & _).
  pose proof (EvT_sub P JT JQ VT VQ G1 G2) as EP. pose proof (EvT_sub T JT JQ VT VQ G3 G4) as ET.
  pose proof (EvR_sub R1' JT JQ VT VQ G5 G6) as ER1'.
  destruct (sound_t _ _ _ _ _ _ _ _ E1 Hd0 (EvT_ap _ _ Ok0 EP) EP') as (Okp & Hd1 & Kp).
  refine (conj OT (conj OQ (conj VT (conj VQ (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj G6 (conj G7 (conj G8
    (conj EP (conj ET (conj ER1' (conj (atT_sub n P JT JQ OT OQ G1 G2) (conj (atT_sub n T JT JQ OT OQ G3 G4)
    (conj (atR_sub n R1' JT JQ OT OQ G5 G6) (conj Ok0 (conj EP' (conj ET' (conj ER2' (conj Hd0 (conj Hl0
    (conj Okp (conj Hd1 (conj Kp (conj Ft Fs)))))))))))))))))))))))))))).
Qed.

Lemma OldS_le : forall n n' A, n <= n' -> OldS n A -> OldS n' A.
Proof. intros n n' A Hl H y Hy. exact (old_le n n' y Hl (H y Hy)). Qed.

(* ---- the arm on a found entry ---- *)

Lemma ok_F : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4,
  Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ->
  s0 = sid -> n1 = n ->
  ftv_typ P' [<=] ftv_row R2 -> frv_typ P' [<=] frv_row R2 -> ftv_typ T' [<=] ftv_row R2 -> frv_typ T' [<=] frv_row R2 ->
  ftv_row R2' [<=] ftv_row (apR s0 R2) -> frv_row R2' [<=] frv_row (apR s0 R2) ->
  unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp T')) n2 = Some (s1, D2, n3) ->
  unify_rD f D2 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 = Some (s2, D3, n4) ->
  Prog n n4 (scomp s2 (scomp s1 (scomp sp s0))) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2).
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4 Cx E0' En HP1 HP2 HT1 HT2 HR1 HR2 E2 E3.
  pose proof (ctx_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx) as Fs. cbv zeta in Fs.
  destruct Fs as (OT & OQ & VT & VQ & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & EP & ET & ER1' & AP & AT & AR1' &
                  Ok0 & EP' & ET' & ER2' & Hd0 & Hl0 & Okp & Hd1 & Kp & _ & _).
  destruct Cx as (IT & IR & _ & Hd & ER1 & ER2 & AR1 & AR2 & E0 & E1). subst s0 n1.
  rewrite apT_id in E1, E2. rewrite apR_id in E3, HR1, HR2.
  set (JT := ftv_row R1 `union` ftv_row R2) in *. set (JQ := frv_row R1 `union` frv_row R2) in *.
  assert (AP' : atT n P') by exact (atT_sub n P' JT JQ OT OQ ltac:(unfold JT; fsetdec) ltac:(unfold JQ; fsetdec)).
  assert (AT' : atT n T') by exact (atT_sub n T' JT JQ OT OQ ltac:(unfold JT; fsetdec) ltac:(unfold JQ; fsetdec)).
  pose proof (IT _ _ _ _ _ _ _ E1 Hd0 EP EP' AP AP') as Pp.
  assert (Pp' : Prog n n2 sp JT JQ)
    by (apply (Prog_widen _ _ _ _ _ _ _ Pp); [ unfold JT; fsetdec | unfold JQ; fsetdec | exact OT | exact OQ ]).
  destruct (Base_apT _ _ _ _ _ T (proj1 Pp') G3 G4) as (AT1 & S1 & S2).
  destruct (Base_apT _ _ _ _ _ T' (proj1 Pp') ltac:(unfold JT; fsetdec) ltac:(unfold JQ; fsetdec)) as (AT1' & S1' & S2').
  pose proof (IT_nf _ IT _ _ _ _ _ _ _ E2 Hd1 (EvT_ap _ _ Okp ET) (EvT_ap _ _ Okp ET') AT1 AT1') as P1.
  pose proof (Prog_chain _ _ _ _ _ _ _ _ _ Pp' P1 ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply S1 | apply S1' ]; exact Hy)
                ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply S2 | apply S2' ]; exact Hy)) as P01.
  destruct (sound_t_nf _ _ _ _ _ _ _ _ E2 Hd1 (EvT_ap _ _ Okp ET) (EvT_ap _ _ Okp ET')) as (Ok1 & Hd2 & _).
  rewrite !apR_comp in E3.
  destruct (Base_apR _ _ _ _ _ R1' (proj1 P01) G5 G6) as (AX1 & X11 & X12).
  destruct (Base_apR _ _ _ _ _ R2' (proj1 P01) ltac:(unfold JT; fsetdec) ltac:(unfold JQ; fsetdec)) as (AX2 & X21 & X22).
  assert (Ok01 : OkS (scomp s1 sp)) by exact (OkS_comp _ _ Ok1 Okp).
  pose proof (IR _ _ _ _ _ _ _ E3 Hd2 (EvR_nfR _ _ (EvR_ap _ _ Ok01 ER1')) (EvR_nfR _ _ (EvR_ap _ _ Ok01 ER2'))
                (proj2 (at_nf n3 D2) _ AX1) (proj2 (at_nf n3 D2) _ AX2)) as P2.
  pose proof (proj2 (nf_ftv_sub D2)) as N1. pose proof (proj2 (nf_frv_sub D2)) as N2.
  pose proof (Prog_chain _ _ _ _ _ _ _ _ _ P01 P2
    ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X11; apply N1; exact Hy | apply X21; apply N1; exact Hy ])
    ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X12; apply N2; exact Hy | apply X22; apply N2; exact Hy ])) as Pf.
  exact (Prog_ext _ _ _ _ _ _ (fun x => eq_refl) (fun q => eq_refl) Pf).
Qed.

Lemma ac_F : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ps D1' s2 D3 n4,
  Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ->
  s0 = sid -> n1 = n ->
  ftv_typ P' [<=] ftv_row R2 -> frv_typ P' [<=] frv_row R2 ->
  ftv_row R2' [<=] ftv_row (apR s0 R2) -> frv_row R2' [<=] frv_row (apR s0 R2) ->
  absent_clash D1 n2 l (apT sp (apT s0 P)) (apT sp (apT s0 T)) (apT sp T') (apR sp (apR s0 R1')) (apR sp R2') = Some (ps, D1') ->
  unify_rD f D1' (nfR D1' (apR (bool_sub ps) (apR sp (apR s0 R1'))))
    (nfR D1' (apR (bool_sub ps) (apR sp R2'))) n2 = Some (s2, D3, n4) ->
  Prog n n4 (scomp s2 (scomp (bool_sub ps) (scomp sp s0))) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2).
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ps D1' s2 D3 n4 Cx E0' En HP1 HP2 HR1 HR2 Eac E3.
  pose proof (ctx_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx) as Fs. cbv zeta in Fs.
  destruct Fs as (OT & OQ & VT & VQ & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & EP & ET & ER1' & AP & AT & AR1' &
                  Ok0 & EP' & ET' & ER2' & Hd0 & Hl0 & Okp & Hd1 & Kp & _ & _).
  destruct Cx as (IT & IR & _ & Hd & ER1 & ER2 & AR1 & AR2 & E0 & E1). subst s0 n1.
  rewrite apT_id in E1, Eac. rewrite !apR_id in E3, Eac, HR1, HR2.
  set (JT := ftv_row R1 `union` ftv_row R2) in *. set (JQ := frv_row R1 `union` frv_row R2) in *.
  assert (AP' : atT n P') by exact (atT_sub n P' JT JQ OT OQ ltac:(unfold JT; fsetdec) ltac:(unfold JQ; fsetdec)).
  pose proof (IT _ _ _ _ _ _ _ E1 Hd0 EP EP' AP AP') as Pp.
  assert (Pp' : Prog n n2 sp JT JQ)
    by (apply (Prog_widen _ _ _ _ _ _ _ Pp); [ unfold JT; fsetdec | unfold JQ; fsetdec | exact OT | exact OQ ]).
  pose proof (absent_clash_ps _ _ _ _ _ _ _ _ _ _ Eac) as Hp.
  destruct (absent_clash_inv _ _ _ _ _ _ _ _ _ _ Eac) as (_ & ED1' & _).
  assert (Hd1' : DOk D1' n2) by (rewrite ED1'; exact (Good_DOk _ _ _ _ _ (lack_both_good _ _ l _ _ Hd1))).
  destruct (Base_apT _ _ _ _ _ P (proj1 Pp') G1 G2) as (_ & SP & _).
  assert (Hpi : forall x, In x ps -> x `in` imgT sp JT JQ) by (intros x Hx; apply SP; rewrite (Hp x Hx); cbn; fsetdec).
  destruct (OldS_img _ _ _ _ _ (proj1 Pp')) as [O1 O2].
  pose proof (Prog_bs n2 ps _ _ Hpi O1 O2) as Pb.
  pose proof (Prog_chain _ _ _ _ _ _ _ _ _ Pp' Pb (fun y H => H) (fun y H => H)) as P01.
  destruct (absent_clash_bool _ _ _ _ _ _ _ _ _ _ Eac (EvT_ap _ _ Okp EP)) as (_ & Hev & Hf).
  assert (Okb : OkS (bool_sub ps)) by exact (proj1 (bool_sub_ok D1' ps Hev Hf)).
  assert (Ok01 : OkS (scomp (bool_sub ps) sp)) by exact (OkS_comp _ _ Okb Okp).
  rewrite !apR_comp in E3.
  destruct (Base_apR _ _ _ _ _ R1' (proj1 P01) G5 G6) as (AX1 & X11 & X12).
  destruct (Base_apR _ _ _ _ _ R2' (proj1 P01) ltac:(unfold JT; fsetdec) ltac:(unfold JQ; fsetdec)) as (AX2 & X21 & X22).
  pose proof (IR _ _ _ _ _ _ _ E3 Hd1' (EvR_nfR _ _ (EvR_ap _ _ Ok01 ER1')) (EvR_nfR _ _ (EvR_ap _ _ Ok01 ER2'))
                (proj2 (at_nf n2 D1') _ AX1) (proj2 (at_nf n2 D1') _ AX2)) as P2.
  pose proof (proj2 (nf_ftv_sub D1')) as N1. pose proof (proj2 (nf_frv_sub D1')) as N2.
  pose proof (Prog_chain _ _ _ _ _ _ _ _ _ P01 P2
    ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X11; apply N1; exact Hy | apply X21; apply N1; exact Hy ])
    ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X12; apply N2; exact Hy | apply X22; apply N2; exact Hy ])) as Pf.
  exact (Prog_ext _ _ _ _ _ _ (fun x => eq_refl) (fun q => eq_refl) Pf).
Qed.

(* ---- row atoms renamed one to one ---- *)

Definition RowRD (n n' : nat) (u : sub) : Prop :=
  (forall q, exists q', sR u q = row_Var q' /\ (q' = q \/ exists m, n <= m /\ m < n' /\ q' = ea m)) /\
  (forall q q', old n q -> old n q' -> sR u q = sR u q' -> q = q').

Lemma RowRD_comp : forall n n1 n2 u1 u2, n <= n1 -> n1 <= n2 -> RowRD n n1 u1 -> RowRD n1 n2 u2 -> RowRD n n2 (scomp u2 u1).
Proof.
  intros n n1 n2 u1 u2 H1 H2 [R1 I1] [R2 I2]. split.
  - intros q. rewrite sR_comp. destruct (R1 q) as (y & Ey & Hy). rewrite Ey. change (apR u2 (row_Var y)) with (sR u2 y).
    destruct (R2 y) as (z & Ez & Hz). rewrite Ez. exists z. split; [ reflexivity | ].
    destruct Hy as [->|(m & Hm1 & Hm2 & ->)]; destruct Hz as [->|(m' & Hm1' & Hm2' & ->)].
    + left. reflexivity.
    + right. exists m'. split; [ lia | split; [ exact Hm2' | reflexivity ] ].
    + right. exists m. split; [ exact Hm1 | split; [ lia | reflexivity ] ].
    + right. exists m'. split; [ lia | split; [ exact Hm2' | reflexivity ] ].
  - intros q q' Hq Hq' E. rewrite !sR_comp in E.
    destruct (R1 q) as (y & Ey & Hy). destruct (R1 q') as (y' & Ey' & Hy'). rewrite Ey, Ey' in E. change (sR u2 y = sR u2 y') in E.
    assert (Oy : old n1 y) by (destruct Hy as [->|(m & _ & Hm & ->)]; [ exact (old_le n n1 q H1 Hq) | exact (old_ea n1 m Hm) ]).
    assert (Oy' : old n1 y') by (destruct Hy' as [->|(m & _ & Hm & ->)]; [ exact (old_le n n1 q' H1 Hq') | exact (old_ea n1 m Hm) ]).
    pose proof (I2 y y' Oy Oy' E) as <-. apply (I1 q q' Hq Hq'). rewrite Ey, Ey'. reflexivity.
Qed.

Lemma RowRD_id : forall n s, (forall q, sR s q = row_Var q) -> RowRD n n s.
Proof.
  intros n s H. split; [ intros q; exists q; split; [ exact (H q) | left; reflexivity ] | ].
  intros q q' _ _ E. rewrite !H in E. injection E as E. exact E.
Qed.

Lemma ne_tail : forall n n' u R R' r0, RowRD n n' u -> row_tail R' = Some r0 -> old n r0 ->
  (forall t, row_tail R = Some t -> t <> r0 /\ old n t) -> row_tail (apR u R) <> row_tail (apR u R').
Proof.
  intros n n' u R R' r0 [Ru Iu] Et' Or Ht. unfold apR. rewrite (row_tail_ap_var _ _ R' r0 Et').
  destruct (Ru r0) as (v & Ev & _). rewrite Ev. cbn [row_tail].
  destruct (row_tail R) as [t|] eqn:Et.
  - rewrite (row_tail_ap_var _ _ R t Et). destruct (Ru t) as (w & Ew & _). rewrite Ew. cbn [row_tail].
    intros E. injection E as E. subst w. destruct (Ht t eq_refl) as [Hne Ot].
    apply Hne. apply (Iu t r0 Ot Or). rewrite Ew, Ev. reflexivity.
  - rewrite (row_tail_ap_none _ _ R Et). discriminate.
Qed.

Lemma rest_strict : forall f D X Y n s D' n', unify_rD f D X Y n = Some (s, D', n') -> DOk D n -> EvR X -> EvR Y ->
  row_tail X <> row_tail Y -> Cnt s (ftv_row X `union` ftv_row Y) (frv_row X `union` frv_row Y) ->
  nu (imgT s (ftv_row X `union` ftv_row Y) (frv_row X `union` frv_row Y))
     (imgR s (ftv_row X `union` ftv_row Y) (frv_row X `union` frv_row Y)) <
  nu (ftv_row X `union` ftv_row Y) (frv_row X `union` frv_row Y).
Proof.
  intros f D X Y n s D' n' E Hd EX EY Ht [C1 C2].
  destruct (Nat.eq_dec (nu (imgT s (ftv_row X `union` ftv_row Y) (frv_row X `union` frv_row Y))
                           (imgR s (ftv_row X `union` ftv_row Y) (frv_row X `union` frv_row Y)))
                       (nu (ftv_row X `union` ftv_row Y) (frv_row X `union` frv_row Y))) as [Eq|Ne]; [ | lia ].
  exfalso. exact (Ht (ren_tails f D X Y n s D' n' E Hd EX EY (C2 Eq))).
Qed.

Lemma VCall_sub : forall n n' s b X X', VCall n n' s b X' ->
  ftv_typ X' [<=] ftv_typ X -> frv_typ X' [<=] frv_typ X -> VCall n n' s b X.
Proof.
  intros n n' s b X X' (Hl & R & I & T & F & B) H1 H2.
  refine (conj Hl (conj R (conj I (conj T (conj _ _))))).
  - intros x Ox Hb Hx. apply (F x Ox Hb). intros Hi. exact (Hx (H1 x Hi)).
  - intros A Q OA OQ Hb HA HQ. apply (B A Q OA OQ Hb); [ clear -H1 HA | clear -H2 HQ ]; fsetdec.
Qed.

Lemma nfT_var_inv : forall D X b, nfT D X = typ_Var b -> X = typ_Var b.
Proof. intros D X b H. destruct X; cbn [nfT] in H; congruence. Qed.

(* The field call meets a fresh variable on normal forms. *)
Lemma vcall_nf : forall f D X b n s D' n', unify_tD f D (nfT D X) (nfT D (typ_Var b)) n = Some (s, D', n') ->
  X <> typ_Var b -> old n b -> atT n X -> VCall n n' s b X.
Proof.
  intros f D X b n s D' n' E Hne Ob AX.
  apply (VCall_sub _ _ _ _ X (nfT D X)); [ | exact (proj1 (nf_ftv_sub D) X) | exact (proj1 (nf_frv_sub D) X) ].
  exact (vcall _ _ _ _ _ _ _ _ E (fun H => Hne (nfT_var_inv D X b H)) Ob (proj1 (at_nf n D) _ AX)).
Qed.

Lemma vcall_rowrd : forall n n' s b X, VCall n n' s b X -> RowRD n n' s.
Proof. intros n n' s b X (_ & R & I & _). exact (conj R I). Qed.

Lemma EvT_ea : forall m, EvT (typ_Var (ea m)).
Proof. intros m. split; intros y Hy; cbn in Hy; [ apply AtomSetFacts.singleton_iff in Hy; subst; apply ev_ea | fsetdec ]. Qed.

Lemma apT_sbR_var : forall r X z, apT (sbR r X) (typ_Var z) = typ_Var z.
Proof. reflexivity. Qed.

Lemma apT_sbR_shape : forall r X P, (apT (sbR r X) P = typ_Bool -> P = typ_Bool) /\
  (forall q, apT (sbR r X) P = typ_Var q -> P = typ_Var q).
Proof.
  intros r X P. split; [ | intros q ];
    destruct P as [ | | | | | A B | R | a | i | B | w A ]; intros H; first
    [ reflexivity | exact H | discriminate H | (change (typ_Var a = typ_Bool) in H; discriminate H) ].
Qed.

Lemma clash_any : forall (D : denv) A b, D b = k_Any -> clash D A (typ_Var b) = false.
Proof.
  intros D A b H. unfold clash. destruct A; cbn [is_scalar_typ andb]; try reflexivity;
    rewrite H, sat_b_any; reflexivity.
Qed.

Lemma fresh_any : forall (D : denv) n, DOk D n -> D (ea n) = k_Any.
Proof. intros D n Hd. apply (proj1 Hd). intros m Hm E. apply ea_inj in E. lia. Qed.

(* Against [Bool], the presence call reads the presence [Bool] and changes no sort, and it
   binds nothing but the presence's own variable.  The field it is compared with is a
   variable no sort constrains, so [absent_clash] finds no clash. *)
Lemma ac_fresh : forall f D0 X n1 sp D1 n2 b m l T R R' ps D1',
  unify_tD f D0 X typ_Bool n1 = Some (sp, D1, n2) -> D0 b = k_Any -> (forall q, X = typ_Var q -> q <> b) ->
  absent_clash D1 m l (apT sp X) T (apT sp (typ_Var b)) R R' = Some (ps, D1') -> False.
Proof.
  intros f D0 X n1 sp D1 n2 b m l T R R' ps D1' E Hb Hq Eac.
  assert (K : apT sp X = typ_Bool /\ D1 = D0 /\ sT sp b = typ_Var b).
  { destruct (pres_bool _ _ _ _ _ _ _ E) as [(-> & -> & -> & _)|(q & -> & Eb)];
      [ split; [ reflexivity | split; reflexivity ] | ].
    destruct (sat_b D0 (D0 q) typ_Bool) eqn:Hs.
    - unfold bind_propD in Eb.
      rewrite (bind_prop_scalar D0 q typ_Bool n1 (or_intror (or_intror (or_introl eq_refl))) Hs) in Eb.
      injection Eb as <- <- _. pose proof (Hq q eq_refl) as Hne. cbn.
      destruct (Atom.eq_dec q q) as [_|C]; [ | contradiction ].
      destruct (Atom.eq_dec b q) as [C|_]; [ exfalso; exact (Hne (eq_sym C)) | ].
      split; [ reflexivity | split; reflexivity ].
    - rewrite (bind_propD_scalar_none D0 q typ_Bool n1 eq_refl Hs) in Eb. discriminate Eb. }
  destruct K as (E1 & -> & E2).
  change (apT sp (typ_Var b)) with (sT sp b) in Eac. rewrite E1, E2 in Eac.
  unfold absent_clash in Eac. cbv zeta in Eac. rewrite (clash_any D0 T b Hb) in Eac. discriminate Eac.
Qed.

Lemma pcall_bool : forall f D0 X b n1 sp D1 n2, unify_tD f D0 X (typ_Var b) n1 = Some (sp, D1, n2) ->
  D0 b = k_Any -> (forall q, X = typ_Var q -> q <> b) -> apT sp X = typ_Bool ->
  X = typ_Bool /\ sp = scomp (sbT b typ_Bool) (scomp sid sid) /\ D1 = D0 /\ n2 = n1.
Proof.
  intros f D0 X b n1 sp D1 n2 E Hb Hq Hx. destruct f as [|f]; [ discriminate E | ].
  destruct X as [ | | | | | A B | R | a | i | B | w A ]; cbn [unify_tD] in E;
    try (cbn [apT ap_typ] in Hx; discriminate Hx).
  - unfold bind_propD in E.
    rewrite (bind_prop_scalar D0 b typ_Bool n1 (or_intror (or_intror (or_introl eq_refl)))
               ltac:(rewrite Hb; apply sat_b_any)) in E.
    injection E as <- <- <-. split; [ reflexivity | split; [ reflexivity | split; reflexivity ] ].
  - exfalso. destruct (Atom.eq_dec a b) as [->|Hab]; [ exact (Hq b eq_refl eq_refl) | ].
    destruct (finer_b (D0 b) (D0 a)); [ injection E as <- _ _ | destruct (finer_b (D0 a) (D0 b));
      [ injection E as <- _ _ | injection E as <- _ _; unfold meet_float in Hx ] ];
      cbn in Hx; repeat match type of Hx with context [Atom.eq_dec ?x ?y] => destruct (Atom.eq_dec x y); cbn in Hx end;
      discriminate Hx.
Qed.

Lemma apT_sp_bool : forall b Y, apT (scomp (sbT b typ_Bool) (scomp sid sid)) Y = typ_Bool ->
  Y = typ_Bool \/ Y = typ_Var b.
Proof.
  intros b Y H. destruct Y as [ | | | | | A B | R | a | i | B | w A ]; cbn in H; try discriminate H.
  - left. reflexivity.
  - destruct (Atom.eq_dec a b) as [->|_]; [ right; reflexivity | discriminate H ].
Qed.

Lemma card_le2 : forall a b, card ({{a}} `union` ({{b}} `union` empty)) <= 2.
Proof.
  intros a b. pose proof (AtomSetProperties.union_cardinal_le {{a}} ({{b}} `union` empty)).
  pose proof (AtomSetProperties.union_cardinal_le {{b}} empty).
  rewrite !AtomSetProperties.singleton_cardinal, AtomSetProperties.empty_cardinal in *. lia.
Qed.

Lemma card_le1 : forall b, card (empty `union` (empty `union` {{b}})) <= 1.
Proof.
  intros b. pose proof (AtomSetProperties.union_cardinal_le empty (empty `union` {{b}})).
  pose proof (AtomSetProperties.union_cardinal_le empty {{b}}).
  rewrite !AtomSetProperties.singleton_cardinal, AtomSetProperties.empty_cardinal in *. lia.
Qed.

Lemma nu_sbR : forall r X A Q, r `in` Q ->
  imgT (sbR r X) A Q [<=] A `union` ftv_row X -> imgR (sbR r X) A Q [<=] AtomSetImpl.remove r Q `union` frv_row X ->
  nu (imgT (sbR r X) A Q) (imgR (sbR r X) A Q) + 1 <= nu A Q + card (ftv_row X) + card (frv_row X).
Proof.
  intros r X A Q Hr S1 S2. pose proof (AtomSetProperties.subset_cardinal S1). pose proof (AtomSetProperties.subset_cardinal S2).
  pose proof (AtomSetProperties.union_cardinal_le A (ftv_row X)).
  pose proof (AtomSetProperties.union_cardinal_le (AtomSetImpl.remove r Q) (frv_row X)).
  pose proof (AtomSetProperties.remove_cardinal_1 Hr). unfold nu in *. lia.
Qed.

Lemma AB_at : forall n, atT n typ_Bool.
Proof. intros n. split; intros y Hy; cbn in Hy; fsetdec. Qed.

(* ---- the arm on a row that ends without the label ---- *)

Lemma ok_E : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4,
  Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ->
  s0 = sid -> n1 = S n -> P' = typ_Bool -> T' = typ_Var (ea n) ->
  ftv_row R2' [<=] ftv_row (apR s0 R2) -> frv_row R2' [<=] frv_row (apR s0 R2) ->
  unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp T')) n2 = Some (s1, D2, n3) ->
  unify_rD f D2 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 = Some (s2, D3, n4) ->
  Prog n n4 (scomp s2 (scomp s1 (scomp sp s0))) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2).
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4 Cx E0' En EP'' ET'' HR1 HR2 E2 E3.
  pose proof (ctx_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx) as Fs. cbv zeta in Fs.
  destruct Fs as (OT & OQ & VT & VQ & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & EP & ET & ER1' & AP & AT & AR1' &
                  Ok0 & EP' & ET' & ER2' & Hd0 & Hl0 & Okp & Hd1 & Kp & _ & _).
  destruct Cx as (IT & IR & _ & Hd & ER1 & ER2 & AR1 & AR2 & E0 & E1). subst s0 n1 P' T'.
  rewrite apT_id in E1, E2. rewrite apR_id in E3, HR1, HR2.
  set (JT := ftv_row R1 `union` ftv_row R2) in *. set (JQ := frv_row R1 `union` frv_row R2) in *.
  assert (Oa1 : old (S n) (ea n)) by (apply old_ea; lia).
  assert (Na : ~ old n (ea n)) by (apply old_fresh; lia).
  assert (OT1 : OldS (S n) JT) by exact (OldS_le n (S n) JT ltac:(lia) OT).
  assert (OQ1 : OldS (S n) JQ) by exact (OldS_le n (S n) JQ ltac:(lia) OQ).
  assert (PS : Prog (S n) n2 sp JT JQ /\ sT sp (ea n) = typ_Var (ea n)).
  { destruct (pres_bool _ _ _ _ _ _ _ E1) as [(-> & -> & -> & ->)|(q & -> & Eb)].
    - split; [ exact (Prog_sid _ _ _ OT1 OQ1) | reflexivity ].
    - assert (Hq : q `in` JT) by (apply G1; cbn; fsetdec).
      pose proof (bind_propD_vc _ _ _ _ _ _ _ Eb (OT1 q Hq) (AB_at (S n))) as V.
      split; [ exact (proj1 (vc_prog _ _ _ _ _ _ _ V OT1 OQ1 Hq ltac:(cbn; fsetdec) ltac:(cbn; fsetdec))) | ].
      destruct V as (_ & _ & Fx & _). apply Fx; [ exact Oa1 | intros E; subst q; exact (Na (OT _ Hq)) | cbn; fsetdec ]. }
  destruct PS as (Pp & Fa).
  pose proof (Prog_lower n (S n) n2 sp JT JQ ltac:(lia) Pp) as Pp0.
  set (J1T := imgT sp JT JQ) in *. set (J1Q := imgR sp JT JQ) in *.
  destruct (OldS_img _ _ _ _ _ (proj1 Pp)) as [O1T O1Q].
  assert (NaJ : ea n `notin` J1T).
  { intros Hi. destruct (proj1 (proj2 (proj2 (proj2 (proj1 Pp)))) _ Hi) as [[H|H] _]; [ exact (Na (OT _ H)) | exact (H Oa1) ]. }
  change (apT sp (typ_Var (ea n))) with (sT sp (ea n)) in E2. rewrite Fa in E2.
  destruct (Base_apT _ _ _ _ _ T (proj1 Pp) G3 G4) as (AX & SX1 & SX2).
  assert (Hl1 : S n <= n2) by exact (proj1 (proj1 Pp)).
  assert (Oa2 : old n2 (ea n)) by (apply old_ea; lia).
  assert (HX : apT sp T <> typ_Var (ea n)) by (intros E; apply NaJ; apply SX1; rewrite E; cbn; fsetdec).
  pose proof (vcall_nf _ _ _ _ _ _ _ _ E2 HX Oa2 AX) as V1.
  destruct V1 as (_ & _ & _ & _ & _ & VC1).
  assert (OA2 : OldS n2 (AtomSetImpl.add (ea n) J1T)) by (intros y Hy; apply AtomSetFacts.add_iff in Hy as [<-|Hy]; [ exact Oa2 | exact (O1T y Hy) ]).
  destruct (VC1 (AtomSetImpl.add (ea n) J1T) J1Q OA2 O1Q ltac:(fsetdec) ltac:(intros y Hy; apply SX1 in Hy; fsetdec) SX2) as (B1 & C1 & C1e).
  assert (Erm : AtomSetImpl.remove (ea n) (AtomSetImpl.add (ea n) J1T) [=] J1T) by fsetdec.
  rewrite (nu_eq _ _ _ _ Erm (AtomSetProperties.equal_refl J1Q)) in C1.
  destruct (seq_count n n2 n3 sp s1 JT JQ (AtomSetImpl.add (ea n) J1T) J1Q (proj1 Pp0) B1 ltac:(intros y Hy; fsetdec) (fun y H => H)
              ltac:(intros y Hy; apply AtomSetFacts.add_iff in Hy as [<-|Hy]; [ right; exact Na | left; exact Hy ])
              (fun y H => or_introl H)) as (B01 & N01 & _ & _ & _).
  destruct (sound_t_nf _ _ _ _ _ _ _ _ E2 Hd1 (EvT_ap _ _ Okp ET) (EvT_ea n)) as (Ok1 & Hd2 & _).
  rewrite !apR_comp in E3.
  destruct (Base_apR _ _ _ _ _ R1' B01 G5 G6) as (AX1 & X11 & X12).
  destruct (Base_apR _ _ _ _ _ R2' B01 ltac:(unfold JT; fsetdec) ltac:(unfold JQ; fsetdec)) as (AX2 & X21 & X22).
  assert (Ok01 : OkS (scomp s1 sp)) by exact (OkS_comp _ _ Ok1 Okp).
  pose proof (IR _ _ _ _ _ _ _ E3 Hd2 (EvR_nfR _ _ (EvR_ap _ _ Ok01 ER1')) (EvR_nfR _ _ (EvR_ap _ _ Ok01 ER2'))
                (proj2 (at_nf n3 D2) _ AX1) (proj2 (at_nf n3 D2) _ AX2)) as P2.
  pose proof (proj2 (nf_ftv_sub D2)) as N1. pose proof (proj2 (nf_frv_sub D2)) as N2.
  destruct (OldS_img _ _ _ _ _ B01) as [OKT OKQ].
  pose proof (Prog_widen _ _ _ _ _ _ _ P2
    ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X11; apply N1; exact Hy | apply X21; apply N1; exact Hy ])
    ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X12; apply N2; exact Hy | apply X22; apply N2; exact Hy ])
    OKT OKQ) as [B2 [C2 C2e]].
  destruct (seq_count n n3 n4 (scomp s1 sp) s2 JT JQ _ _ B01 B2 (fun y H => H) (fun y H => H) (fun y H => or_introl H) (fun y H => or_introl H))
    as (B012 & N012 & _ & _ & _).
  destruct Pp0 as [_ [Cp Cpe]].
  apply (Prog_ext n n4 (scomp s2 (scomp s1 sp))); [ intros x; reflexivity | intros q; reflexivity | ].
  refine (conj B012 (conj _ _)).
  { eapply Nat.le_trans; [ exact N012 | ]. eapply Nat.le_trans; [ exact C2 | ].
    eapply Nat.le_trans; [ exact N01 | ]. eapply Nat.le_trans; [ exact C1 | exact Cp ]. }
  intros E.
  assert (L1 : nu JT JQ <= nu (imgT s1 (AtomSetImpl.add (ea n) J1T) J1Q) (imgR s1 (AtomSetImpl.add (ea n) J1T) J1Q)).
  { rewrite <- E. eapply Nat.le_trans; [ exact N012 | ]. eapply Nat.le_trans; [ exact C2 | exact N01 ]. }
  assert (L2 : nu JT JQ <= nu (imgT s2 (imgT (scomp s1 sp) JT JQ) (imgR (scomp s1 sp) JT JQ))
                              (imgR s2 (imgT (scomp s1 sp) JT JQ) (imgR (scomp s1 sp) JT JQ))).
  { rewrite <- E. exact N012. }
  assert (L3 : nu (imgT (scomp s1 sp) JT JQ) (imgR (scomp s1 sp) JT JQ) <=
               nu (imgT s1 (AtomSetImpl.add (ea n) J1T) J1Q) (imgR s1 (AtomSetImpl.add (ea n) J1T) J1Q)) by exact N01.
  assert (Ep : nu J1T J1Q = nu JT JQ) by (apply Nat.le_antisymm; [ exact Cp | exact (Nat.le_trans _ _ _ L1 C1) ]).
  assert (E1' : nu (imgT s1 (AtomSetImpl.add (ea n) J1T) J1Q) (imgR s1 (AtomSetImpl.add (ea n) J1T) J1Q) = nu J1T J1Q)
    by (apply Nat.le_antisymm; [ exact C1 | rewrite Ep; exact L1 ]).
  rewrite <- (nu_eq _ _ _ _ Erm (AtomSetProperties.equal_refl J1Q)) in E1'.
  assert (Rs1 : RenInj s1 J1T J1Q) by exact (RenInj_sub _ _ _ _ _ (C1e E1') ltac:(rewrite Erm; intros y H; exact H) (fun y H => H)).
  pose proof (RenInj_comp s1 sp JT JQ (Cpe Ep) Rs1) as R01.
  apply (RenInj_comp s2 (scomp s1 sp) JT JQ R01). apply C2e. apply Nat.le_antisymm; [ exact C2 | ].
  apply (Nat.le_trans _ (nu JT JQ)); [ | exact L2 ].
  eapply Nat.le_trans; [ exact L3 | ]. eapply Nat.le_trans; [ exact C1 | exact Cp ].
Qed.

Lemma ac_E : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ps D1',
  Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 -> s0 = sid -> D0 = D -> P' = typ_Bool ->
  T' = typ_Var (ea n) ->
  absent_clash D1 n2 l (apT sp (apT s0 P)) (apT sp (apT s0 T)) (apT sp T') (apR sp (apR s0 R1')) (apR sp R2') = Some (ps, D1') -> False.
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ps D1' Cx E0' ED EP'' ET'' Eac.
  pose proof (ctx_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx) as Fs. cbv zeta in Fs.
  destruct Fs as (OT & _ & _ & _ & G1 & _).
  destruct Cx as (_ & _ & _ & Hd & _ & _ & _ & _ & _ & E1). subst s0 P' T' D0.
  rewrite apT_id in E1. rewrite !apT_id in Eac.
  refine (ac_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1 (fresh_any D n Hd) _ Eac).
  intros q -> ->. exact (old_fresh n n (le_n n) (OT (ea n) (G1 (ea n) ltac:(cbn; clear; fsetdec)))).
Qed.

(* ---- the arms on a row rewritten onto its tail ---- *)

Lemma img_comp3 : forall s1 sp s0 A Q,
  imgT s1 (imgT sp (imgT s0 A Q) (imgR s0 A Q)) (imgR sp (imgT s0 A Q) (imgR s0 A Q)) [=] imgT (scomp s1 (scomp sp s0)) A Q /\
  imgR s1 (imgT sp (imgT s0 A Q) (imgR s0 A Q)) (imgR sp (imgT s0 A Q) (imgR s0 A Q)) [=] imgR (scomp s1 (scomp sp s0)) A Q.
Proof.
  intros s1 sp s0 A Q. destruct (img_comp s1 (scomp sp s0) A Q) as [C1 C2]. destruct (img_comp sp s0 A Q) as [D1 D2].
  assert (M1 : imgT (scomp sp s0) A Q [<=] imgT sp (imgT s0 A Q) (imgR s0 A Q)) by (intros y Hy; apply D1; exact Hy).
  assert (M2 : imgR (scomp sp s0) A Q [<=] imgR sp (imgT s0 A Q) (imgR s0 A Q)) by (intros y Hy; apply D2; exact Hy).
  assert (M3 : imgT sp (imgT s0 A Q) (imgR s0 A Q) [<=] imgT (scomp sp s0) A Q) by (intros y Hy; apply D1; exact Hy).
  assert (M4 : imgR sp (imgT s0 A Q) (imgR s0 A Q) [<=] imgR (scomp sp s0) A Q) by (intros y Hy; apply D2; exact Hy).
  destruct (img_mono s1 _ _ _ _ M1 M2) as [K1 K2]. destruct (img_mono s1 _ _ _ _ M3 M4) as [K3 K4].
  split; intros y; split; intros Hy.
  - apply C1. apply K3. exact Hy.
  - apply K1. apply C1. exact Hy.
  - apply C2. apply K4. exact Hy.
  - apply K2. apply C2. exact Hy.
Qed.

Lemma tail_sbR_ne : forall r X R, (forall t, row_tail R = Some t -> t <> r) -> row_tail (apR (sbR r X) R) = row_tail R.
Proof.
  intros r X R H. destruct (row_tail R) as [t|] eqn:Et.
  - unfold apR. rewrite (row_tail_ap_var _ _ R t Et). cbn [sR sbR].
    destruct (Atom.eq_dec t r) as [E|_]; [ exfalso; exact (H t eq_refl E) | reflexivity ].
  - unfold apR. exact (row_tail_ap_none _ _ R Et).
Qed.

Lemma Base_apR3 : forall n n1 n2 n3 s0 sp s1 A Q R, Base n n1 s0 A Q ->
  Base n1 n2 sp (imgT s0 A Q) (imgR s0 A Q) ->
  Base n2 n3 s1 (imgT sp (imgT s0 A Q) (imgR s0 A Q)) (imgR sp (imgT s0 A Q) (imgR s0 A Q)) ->
  ftv_row R [<=] imgT s0 A Q -> frv_row R [<=] imgR s0 A Q ->
  atR n3 (apR s1 (apR sp R)) /\
  ftv_row (apR s1 (apR sp R)) [<=] imgT s1 (imgT sp (imgT s0 A Q) (imgR s0 A Q)) (imgR sp (imgT s0 A Q) (imgR s0 A Q)) /\
  frv_row (apR s1 (apR sp R)) [<=] imgR s1 (imgT sp (imgT s0 A Q) (imgR s0 A Q)) (imgR sp (imgT s0 A Q) (imgR s0 A Q)).
Proof.
  intros n n1 n2 n3 s0 sp s1 A Q R B0 Bp B1 H1 H2.
  destruct (Base_apR _ _ _ _ _ R Bp H1 H2) as (_ & K1 & K2).
  exact (Base_apR _ _ _ _ _ _ B1 K1 K2).
Qed.

Lemma ok_N : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4 r,
  Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ->
  row_tail R2 = Some r -> r `notin` side_av R1 ->
  s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
  P' = typ_Var (ea n) -> T' = typ_Var (ea (S n)) -> row_tail R2' = Some (ea (n + 2)) -> n1 = n + 3 ->
  ftv_row R2' [<=] ftv_row (apR s0 R2) -> frv_row R2' [<=] frv_row (apR s0 R2) ->
  unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp T')) n2 = Some (s1, D2, n3) ->
  unify_rD f D2 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 = Some (s2, D3, n4) ->
  Prog n n4 (scomp s2 (scomp s1 (scomp sp s0))) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2).
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4 r Cx Et Hav E0' EP'' ET'' Et' En HR1 HR2 E2 E3.
  pose proof (ctx_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx) as Fs. cbv zeta in Fs.
  destruct Fs as (OT & OQ & VT & VQ & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & EP & ET & ER1' & AP & AT & AR1' &
                  Ok0 & EP' & ET' & ER2' & Hd0 & Hl0 & Okp & Hd1 & Kp & Ftl & _).
  destruct Cx as (IT & IR & _ & Hd & ER1 & ER2 & AR1 & AR2 & E0 & E1). subst P' T' n1.
  assert (Hr : r `in` frv_row R1 `union` frv_row R2) by (apply G8; exact (row_tail_frv R2 r Et)).
  assert (Fr1 : forall y, y `in` ftv_row (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
                 ~ old n y /\ old (n + 3) y).
  { intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
      try (apply AtomSetFacts.singleton_iff in Hy; subst y); try fsetdec;
      (split; [ apply old_fresh | apply old_ea ]; lia). }
  assert (Fr2 : forall y, y `in` frv_row (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
                 ~ old n y /\ old (n + 3) y).
  { intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
      try fsetdec. apply AtomSetFacts.singleton_iff in Hy; subst y. split; [ apply old_fresh | apply old_ea ]; lia. }
  destruct (Base_sbR n (n + 3) r _ _ _ ltac:(lia) OT OQ Hr Fr1 Fr2) as (B0 & S01 & S02 & S03 & S04).
  rewrite <- E0' in B0, S01, S02, S03, S04.
  pose proof (nu_sbR r _ _ _ Hr ltac:(rewrite <- E0'; exact S01) ltac:(rewrite <- E0'; exact S02)) as N0.
  rewrite <- E0' in N0. pose proof (card_le2 (ea n) (ea (S n))) as K2. pose proof (card_le1 (ea (n + 2))) as K1.
  cbn [ftv_row frv_row ftv_typ frv_typ] in N0.
  assert (Hp0 : ea n `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) by (apply S03; cbn; fsetdec).
  assert (Ha0 : ea (S n) `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) by (apply S03; cbn; fsetdec).
  assert (Op1 : old (n + 3) (ea n)) by (apply old_ea; lia).
  assert (Oa1 : old (n + 3) (ea (S n))) by (apply old_ea; lia).
  assert (Na1 : ~ old n (ea (S n))) by (apply old_fresh; lia).
  assert (HXp : apT s0 P <> typ_Var (ea n)).
  { intros E. rewrite E0' in E. apply (proj2 (apT_sbR_shape _ _ P)) in E. subst P.
    exact (old_fresh n n (le_n n) (OT (ea n) (G1 (ea n) ltac:(cbn; fsetdec)))). }
  destruct (Base_apT _ _ _ _ _ P B0 G1 G2) as (AXp & SXp1 & SXp2).
  pose proof (vcall _ _ _ _ _ _ _ _ E1 HXp Op1 AXp) as Vp.
  pose proof (vcall_rowrd _ _ _ _ _ Vp) as RRp.
  destruct Vp as (Hlp & _ & _ & Typ & _ & VCp).
  destruct (OldS_img _ _ _ _ _ B0) as [O1T O1Q].
  destruct (VCp _ _ O1T O1Q Hp0 SXp1 SXp2) as (Bp & Cp & _).
  pose proof (AtomSetProperties.remove_cardinal_1 Hp0) as Rp.
  assert (Gp : Gd l (ea n) (ea (S n)) (ea (n + 2)) (apT s0 P)).
  { rewrite E0'. apply (proj1 (Gd_s0 l (ea n) (ea (S n)) (ea (n + 2)) r)).
    - intros Hi. exact (Na1 (OT _ (G1 _ Hi))).
    - intros Hi. exact (old_fresh n (n + 2) ltac:(lia) (OQ _ (G2 _ Hi))). }
  assert (Hne : ea n <> ea (S n)) by (intros E; apply ea_inj in E; lia).
  pose proof (pcall_fix l (ea n) (ea (S n)) (ea (n + 2)) f D0 (apT s0 P) (n + 3) sp D1 n2 E1 Gp Hne Oa1 Op1 AXp) as Fa.
  change (apT sp (typ_Var (ea (S n)))) with (sT sp (ea (S n))) in E2. rewrite Fa in E2.
  destruct (Base_apT _ _ _ _ _ T B0 G3 G4) as (_ & ST1 & ST2).
  destruct (Base_apT _ _ _ _ _ (apT s0 T) Bp ST1 ST2) as (AX' & SX1 & SX2).
  assert (HX' : apT sp (apT s0 T) <> typ_Var (ea (S n))).
  { destruct T as [ | | | | | A B | R | y | i | B | w A ]; try (apply apT_nonvar; intros z; rewrite E0'; apply apT_nonvar; intros z' E'; discriminate E').
    rewrite E0', apT_sbR_var. change (apT sp (typ_Var y)) with (sT sp y). intros E.
    assert (Oy : old n y) by (apply OT; apply G3; cbn; fsetdec).
    assert (Hyp : y <> ea n) by (intros ->; exact (old_fresh n n (le_n n) Oy)).
    destruct (Typ y (ea (S n)) Hyp E) as [E'|[E'|(m & Hm1 & _ & E')]].
    - subst y. exact (Na1 Oy).
    - apply ea_inj in E'. lia.
    - apply ea_inj in E'. lia. }
  assert (Oa2 : old n2 (ea (S n))) by (apply old_ea; lia).
  pose proof (vcall_nf _ _ _ _ _ _ _ _ E2 HX' Oa2 AX') as V1.
  pose proof (vcall_rowrd _ _ _ _ _ V1) as RR1.
  destruct V1 as (Hl1 & _ & _ & _ & _ & VC1).
  assert (Ha2 : ea (S n) `in` imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                      (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))).
  { apply imgT_iff. left. exists (ea (S n)). split; [ exact Ha0 | rewrite Fa; cbn; fsetdec ]. }
  destruct (OldS_img _ _ _ _ _ Bp) as [O2T O2Q].
  destruct (VC1 _ _ O2T O2Q Ha2 SX1 SX2) as (B1 & C1 & _).
  pose proof (AtomSetProperties.remove_cardinal_1 Ha2) as R1c.
  destruct (seq_count _ _ _ _ _ _ _ _ _ B0 Bp (fun y H => H) (fun y H => H) (fun y H => or_introl H) (fun y H => or_introl H))
    as (B01 & N01 & I01 & I01' & _).
  destruct (img_comp sp s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) as [Q1 Q2].
  destruct (seq_count _ _ _ _ _ _ _ _ _ B01 B1 I01 I01' ltac:(intros y Hy; left; apply Q1; exact Hy) ltac:(intros y Hy; left; apply Q2; exact Hy))
    as (B012 & N012 & I012 & I012' & _).
  destruct (sound_t_nf _ _ _ _ _ _ _ _ E2 Hd1 (EvT_ap _ _ Okp (EvT_ap _ _ Ok0 ET)) (EvT_ea (S n))) as (Ok1 & Hd2 & _).
  destruct (Base_apR3 _ _ _ _ _ _ _ _ _ (apR s0 R1') B0 Bp B1 ltac:(destruct (Base_apR _ _ _ _ _ R1' B0 G5 G6) as (_ & H & _); exact H)
              ltac:(destruct (Base_apR _ _ _ _ _ R1' B0 G5 G6) as (_ & _ & H); exact H)) as (AX1 & X11 & X12).
  assert (HR21 : ftv_row R2' [<=] imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros y Hy. apply HR1 in Hy. apply (proj1 (img_apR s0 R2)) in Hy. exact (proj1 (img_mono s0 _ _ _ _ G7 G8) y Hy). }
  assert (HR22 : frv_row R2' [<=] imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros y Hy. apply HR2 in Hy. apply (proj2 (img_apR s0 R2)) in Hy. exact (proj2 (img_mono s0 _ _ _ _ G7 G8) y Hy). }
  destruct (Base_apR3 _ _ _ _ _ _ _ _ _ R2' B0 Bp B1 HR21 HR22) as (AX2 & X21 & X22).
  pose proof (proj2 (nf_ftv_sub D2)) as N1. pose proof (proj2 (nf_frv_sub D2)) as N2.
  assert (EX1 : EvR (nfR D2 (apR s1 (apR sp (apR s0 R1'))))) by exact (EvR_nfR _ _ (EvR_ap _ _ Ok1 (EvR_ap _ _ Okp (EvR_ap _ _ Ok0 ER1')))).
  assert (EX2 : EvR (nfR D2 (apR s1 (apR sp R2')))) by exact (EvR_nfR _ _ (EvR_ap _ _ Ok1 (EvR_ap _ _ Okp ER2'))).
  pose proof (IR _ _ _ _ _ _ _ E3 Hd2 EX1 EX2 (proj2 (at_nf n3 D2) _ AX1) (proj2 (at_nf n3 D2) _ AX2)) as P2.
  assert (Ht : row_tail (nfR D2 (apR s1 (apR sp (apR s0 R1')))) <> row_tail (nfR D2 (apR s1 (apR sp R2')))).
  { rewrite !nfR_tail, (apR_comp s1 sp (apR s0 R1')), (apR_comp s1 sp R2').
    apply (ne_tail (n + 3) n3 (scomp s1 sp) _ R2' (ea (n + 2)) (RowRD_comp _ _ _ _ _ Hlp Hl1 RRp RR1) Et' ltac:(apply old_ea; lia)).
    intros t Ht0. rewrite E0' in Ht0. rewrite tail_sbR_ne in Ht0.
    - assert (Ot : old n t) by (apply OQ; apply G6; exact (row_tail_frv R1' t Ht0)).
      split; [ intros ->; exact (old_fresh n (n + 2) ltac:(lia) Ot) | exact (old_le n (n + 3) t ltac:(lia) Ot) ].
    - intros t' Et1 ->. apply Hav. unfold side_av. rewrite <- Ftl, Et1. fsetdec. }
  pose proof (rest_strict _ _ _ _ _ _ _ _ E3 Hd2 EX1 EX2 Ht (proj2 P2)) as Lt.
  destruct (OldS_img _ _ _ _ _ B1) as [O3T O3Q].
  assert (W1 : ftv_row (nfR D2 (apR s1 (apR sp (apR s0 R1')))) `union` ftv_row (nfR D2 (apR s1 (apR sp R2'))) [<=]
               imgT s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
    by (intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X11; apply N1; exact Hy | apply X21; apply N1; exact Hy ]).
  assert (W2 : frv_row (nfR D2 (apR s1 (apR sp (apR s0 R1')))) `union` frv_row (nfR D2 (apR s1 (apR sp R2'))) [<=]
               imgR s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
    by (intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X12; apply N2; exact Hy | apply X22; apply N2; exact Hy ]).
  pose proof (lt_widen _ _ _ _ _ _ _ (proj1 P2) W1 W2 O3T O3Q Lt) as Lt'.
  pose proof (Base_widen _ _ _ _ _ _ _ (proj1 P2) W1 W2 O3T O3Q) as B2.
  destruct (img_comp3 s1 sp s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) as [Z1 Z2].
  destruct (seq_count _ _ _ _ _ _ _ _ _ B012 B2 I012 I012' ltac:(intros y Hy; left; apply Z1; exact Hy) ltac:(intros y Hy; left; apply Z2; exact Hy))
    as (B & N & _ & _ & _).
  unfold nu in *.
  assert (a1 : card (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) +
               card (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) <=
               card (ftv_row R1 `union` ftv_row R2) + card (frv_row R1 `union` frv_row R2) + 2) by lia.
  clear N0 K1 K2.
  assert (a2 : card (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))) +
               card (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))) + 1 <=
               card (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) +
               card (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))) by lia.
  clear Cp Rp.
  assert (a3 : card (imgT s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                              (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))) +
               card (imgR s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                              (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))) + 1 <=
               card (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))) +
               card (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))) by lia.
  clear C1 R1c.
  pose proof (Nat.le_lt_trans _ _ _ N Lt') as a4.
  refine (conj B (conj _ _)).
  - unfold nu. clear -a1 a2 a3 a4. lia.
  - intros E. exfalso. unfold nu in E. clear -E a1 a2 a3 a4. lia.
Qed.

Lemma ac_N : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 p D1' s2 D3 n4 r,
  Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ->
  row_tail R2 = Some r -> r `notin` side_av R1 ->
  s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
  P' = typ_Var (ea n) -> T' = typ_Var (ea (S n)) -> row_tail R2' = Some (ea (n + 2)) -> n1 = n + 3 ->
  ftv_row R2' [<=] ftv_row (apR s0 R2) -> frv_row R2' [<=] frv_row (apR s0 R2) ->
  absent_clash D1 n2 l (apT sp (apT s0 P)) (apT sp (apT s0 T)) (apT sp T') (apR sp (apR s0 R1')) (apR sp R2') = Some (p :: nil, D1') ->
  unify_rD f D1' (nfR D1' (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1'))))
    (nfR D1' (apR (bool_sub (p :: nil)) (apR sp R2'))) n2 = Some (s2, D3, n4) ->
  Prog n n4 (scomp s2 (scomp (bool_sub (p :: nil)) (scomp sp s0))) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2).
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 p D1' s2 D3 n4 r Cx Et Hav E0' EP'' ET'' Et' En HR1 HR2 Eac E3.
  pose proof (ctx_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx) as Fs. cbv zeta in Fs.
  destruct Fs as (OT & OQ & VT & VQ & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & EP & ET & ER1' & AP & AT & AR1' &
                  Ok0 & EP' & ET' & ER2' & Hd0 & Hl0 & Okp & Hd1 & Kp & Ftl & _).
  destruct Cx as (IT & IR & _ & Hd & ER1 & ER2 & AR1 & AR2 & E0 & E1). subst P' T' n1.
  assert (Hr : r `in` frv_row R1 `union` frv_row R2) by (apply G8; exact (row_tail_frv R2 r Et)).
  assert (Fr1 : forall y, y `in` ftv_row (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
                 ~ old n y /\ old (n + 3) y).
  { intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
      try (apply AtomSetFacts.singleton_iff in Hy; subst y); try fsetdec;
      (split; [ apply old_fresh | apply old_ea ]; lia). }
  assert (Fr2 : forall y, y `in` frv_row (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
                 ~ old n y /\ old (n + 3) y).
  { intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
      try fsetdec. apply AtomSetFacts.singleton_iff in Hy; subst y. split; [ apply old_fresh | apply old_ea ]; lia. }
  destruct (Base_sbR n (n + 3) r _ _ _ ltac:(lia) OT OQ Hr Fr1 Fr2) as (B0 & S01 & S02 & S03 & S04).
  rewrite <- E0' in B0, S01, S02, S03, S04.
  pose proof (nu_sbR r _ _ _ Hr ltac:(rewrite <- E0'; exact S01) ltac:(rewrite <- E0'; exact S02)) as N0.
  rewrite <- E0' in N0. pose proof (card_le2 (ea n) (ea (S n))) as K2. pose proof (card_le1 (ea (n + 2))) as K1.
  cbn [ftv_row frv_row ftv_typ frv_typ] in N0.
  assert (Hp0 : ea n `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) by (apply S03; cbn; fsetdec).
  assert (Ha0 : ea (S n) `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) by (apply S03; cbn; fsetdec).
  assert (Op1 : old (n + 3) (ea n)) by (apply old_ea; lia).
  assert (Oa1 : old (n + 3) (ea (S n))) by (apply old_ea; lia).
  assert (Na1 : ~ old n (ea (S n))) by (apply old_fresh; lia).
  assert (HXp : apT s0 P <> typ_Var (ea n)).
  { intros E. rewrite E0' in E. apply (proj2 (apT_sbR_shape _ _ P)) in E. subst P.
    exact (old_fresh n n (le_n n) (OT (ea n) (G1 (ea n) ltac:(cbn; fsetdec)))). }
  destruct (Base_apT _ _ _ _ _ P B0 G1 G2) as (AXp & SXp1 & SXp2).
  pose proof (vcall _ _ _ _ _ _ _ _ E1 HXp Op1 AXp) as Vp.
  pose proof (vcall_rowrd _ _ _ _ _ Vp) as RRp.
  destruct Vp as (Hlp & _ & _ & Typ & _ & VCp).
  destruct (OldS_img _ _ _ _ _ B0) as [O1T O1Q].
  destruct (VCp _ _ O1T O1Q Hp0 SXp1 SXp2) as (Bp & Cp & _).
  pose proof (AtomSetProperties.remove_cardinal_1 Hp0) as Rp.
  assert (Gp : Gd l (ea n) (ea (S n)) (ea (n + 2)) (apT s0 P)).
  { rewrite E0'. apply (proj1 (Gd_s0 l (ea n) (ea (S n)) (ea (n + 2)) r)).
    - intros Hi. exact (Na1 (OT _ (G1 _ Hi))).
    - intros Hi. exact (old_fresh n (n + 2) ltac:(lia) (OQ _ (G2 _ Hi))). }
  assert (Hne : ea n <> ea (S n)) by (intros E; apply ea_inj in E; lia).
  pose proof (pcall_fix l (ea n) (ea (S n)) (ea (n + 2)) f D0 (apT s0 P) (n + 3) sp D1 n2 E1 Gp Hne Oa1 Op1 AXp) as Fa.
  pose proof (absent_clash_var _ _ _ _ _ _ _ _ _ _ Eac) as Hp.
  destruct (absent_clash_inv _ _ _ _ _ _ _ _ _ _ Eac) as (_ & ED1' & _).
  assert (Hd1' : DOk D1' n2) by (rewrite ED1'; exact (Good_DOk _ _ _ _ _ (lack_both_good _ _ l _ _ Hd1))).
  destruct (Base_apT _ _ _ _ _ (apT s0 P) Bp SXp1 SXp2) as (_ & SP1 & _).
  assert (Hpi : p `in` imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
    by (apply SP1; rewrite Hp; cbn; fsetdec).
  destruct (OldS_img _ _ _ _ _ Bp) as [O2T O2Q].
  pose proof (Prog_bs n2 (p :: nil) _ _ (fun x Hx => match Hx with or_introl E => eq_ind p (fun z => z `in` _) Hpi x E | or_intror F => False_ind _ F end) O2T O2Q) as Pb.
  destruct Pb as [B1 [Cb Cbe]].
  assert (Lb : nu (imgT (bool_sub (p :: nil)) (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                         (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
                  (imgR (bool_sub (p :: nil)) (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                         (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))) <
             nu (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))).
  { match goal with |- ?a < ?b => destruct (Nat.eq_dec a b) as [Eq|Ne] end; [ exfalso | clear -Cb Ne; lia ].
    destruct (Cbe Eq) as (Rv & _). destruct (Rv p Hpi) as (y & Ey). rewrite (bool_sub_in (p :: nil) p (or_introl eq_refl)) in Ey. discriminate Ey. }
  assert (Hev : ev p) by (destruct (EvT_ap _ _ Okp (EvT_ap _ _ Ok0 EP)) as [H _]; rewrite Hp in H; apply H; cbn; fsetdec).
  assert (Okb : OkS (bool_sub (p :: nil))) by exact (OkS_comp _ _ OkS_id (OkS_sbT p typ_Bool Hev EvT_Bool I)).
  destruct (seq_count _ _ _ _ _ _ _ _ _ B0 Bp (fun y H => H) (fun y H => H) (fun y H => or_introl H) (fun y H => or_introl H))
    as (B01 & N01 & I01 & I01' & _).
  destruct (img_comp sp s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) as [Q1 Q2].
  destruct (seq_count _ _ _ _ _ _ _ _ _ B01 B1 I01 I01' ltac:(intros y Hy; left; apply Q1; exact Hy) ltac:(intros y Hy; left; apply Q2; exact Hy))
    as (B012 & N012 & I012 & I012' & _).
  destruct (Base_apR3 _ _ _ _ _ _ _ _ _ (apR s0 R1') B0 Bp B1 ltac:(destruct (Base_apR _ _ _ _ _ R1' B0 G5 G6) as (_ & H & _); exact H)
              ltac:(destruct (Base_apR _ _ _ _ _ R1' B0 G5 G6) as (_ & _ & H); exact H)) as (AX1 & X11 & X12).
  assert (HR21 : ftv_row R2' [<=] imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros y Hy. apply HR1 in Hy. apply (proj1 (img_apR s0 R2)) in Hy. exact (proj1 (img_mono s0 _ _ _ _ G7 G8) y Hy). }
  assert (HR22 : frv_row R2' [<=] imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros y Hy. apply HR2 in Hy. apply (proj2 (img_apR s0 R2)) in Hy. exact (proj2 (img_mono s0 _ _ _ _ G7 G8) y Hy). }
  destruct (Base_apR3 _ _ _ _ _ _ _ _ _ R2' B0 Bp B1 HR21 HR22) as (AX2 & X21 & X22).
  pose proof (proj2 (nf_ftv_sub D1')) as N1. pose proof (proj2 (nf_frv_sub D1')) as N2.
  assert (EX1 : EvR (nfR D1' (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1')))))
    by exact (EvR_nfR _ _ (EvR_ap _ _ Okb (EvR_ap _ _ Okp (EvR_ap _ _ Ok0 ER1')))).
  assert (EX2 : EvR (nfR D1' (apR (bool_sub (p :: nil)) (apR sp R2')))) by exact (EvR_nfR _ _ (EvR_ap _ _ Okb (EvR_ap _ _ Okp ER2'))).
  pose proof (IR _ _ _ _ _ _ _ E3 Hd1' EX1 EX2 (proj2 (at_nf n2 D1') _ AX1) (proj2 (at_nf n2 D1') _ AX2)) as P2.
  assert (Ht : row_tail (nfR D1' (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1')))) <>
               row_tail (nfR D1' (apR (bool_sub (p :: nil)) (apR sp R2')))).
  { rewrite !nfR_tail, (apR_comp (bool_sub (p :: nil)) sp (apR s0 R1')), (apR_comp (bool_sub (p :: nil)) sp R2').
    apply (ne_tail (n + 3) n2 (scomp (bool_sub (p :: nil)) sp) _ R2' (ea (n + 2))
             (RowRD_comp _ _ _ _ _ Hlp (le_n n2) RRp (RowRD_id n2 _ (bool_sub_R _))) Et' ltac:(apply old_ea; lia)).
    intros t Ht0. rewrite E0' in Ht0. rewrite tail_sbR_ne in Ht0.
    - assert (Ot : old n t) by (apply OQ; apply G6; exact (row_tail_frv R1' t Ht0)).
      split; [ intros ->; exact (old_fresh n (n + 2) ltac:(lia) Ot) | exact (old_le n (n + 3) t ltac:(lia) Ot) ].
    - intros t' Et1 ->. apply Hav. unfold side_av. rewrite <- Ftl, Et1. fsetdec. }
  pose proof (rest_strict _ _ _ _ _ _ _ _ E3 Hd1' EX1 EX2 Ht (proj2 P2)) as Lt.
  destruct (OldS_img _ _ _ _ _ B1) as [O3T O3Q].
  assert (W1 : ftv_row (nfR D1' (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1')))) `union` ftv_row (nfR D1' (apR (bool_sub (p :: nil)) (apR sp R2'))) [<=]
               imgT (bool_sub (p :: nil)) (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
    by (intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X11; apply N1; exact Hy | apply X21; apply N1; exact Hy ]).
  assert (W2 : frv_row (nfR D1' (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1')))) `union` frv_row (nfR D1' (apR (bool_sub (p :: nil)) (apR sp R2'))) [<=]
               imgR (bool_sub (p :: nil)) (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
    by (intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X12; apply N2; exact Hy | apply X22; apply N2; exact Hy ]).
  pose proof (lt_widen _ _ _ _ _ _ _ (proj1 P2) W1 W2 O3T O3Q Lt) as Lt'.
  pose proof (Base_widen _ _ _ _ _ _ _ (proj1 P2) W1 W2 O3T O3Q) as B2.
  destruct (img_comp3 (bool_sub (p :: nil)) sp s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) as [Z1 Z2].
  destruct (seq_count _ _ _ _ _ _ _ _ _ B012 B2 I012 I012' ltac:(intros y Hy; left; apply Z1; exact Hy) ltac:(intros y Hy; left; apply Z2; exact Hy))
    as (B & N & _ & _ & _).
  pose proof (Nat.le_lt_trans _ _ _ N Lt') as a4.
  unfold nu in *.
  refine (conj B (conj _ _)).
  - unfold nu. clear -N0 K1 K2 Cp Rp Lb a4. lia.
  - intros E. exfalso. unfold nu in E. clear -E N0 K1 K2 Cp Rp Lb a4. lia.
Qed.


(* On a rewrite onto a fresh tail the presence call reads [Bool] only from a front entry
   that is already absent, which [absent_front] declined because the rest does not lack the
   label.  The rest still does not lack it after the rewrite, so [absent_clash] refuses. *)
Lemma ac_N_bool : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 D1' r,
  Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ->
  absent_front D n R1 = None ->
  row_tail R2 = Some r -> r `notin` side_av R1 ->
  s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
  P' = typ_Var (ea n) -> row_tail R2' = Some (ea (n + 2)) -> n1 = n + 3 ->
  apT sp (apT s0 P) = typ_Bool -> D1' = lack_both D1 n2 l (apR sp (apR s0 R1')) (apR sp R2') ->
  rlacksD D1' l (apR sp (apR s0 R1')) = true -> False.
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 D1' r Cx Haf Et Hav E0' EP'' Et' En Hb ED1' Hl.
  pose proof (ctx_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx) as Fs. cbv zeta in Fs.
  destruct Fs as (OT & OQ & _ & _ & G1 & _ & _ & _ & G5 & G6 & _ & _ & _ & _ & _ & _ & _ & _ &
                  _ & _ & _ & _ & _ & _ & _ & _ & _ & Ftl & Fsh).
  destruct Cx as (_ & _ & _ & Hd & _ & _ & _ & _ & E0 & E1). subst P' n1.
  destruct (rewrite_rowD_env _ _ _ _ _ _ _ _ _ _ _ _ E0) as (Ens & Enr).
  assert (Hb0 : D0 (ea n) = k_Any).
  { rewrite (Ens (ea n) ltac:(intros C; apply ea_inj in C; lia)). exact (fresh_any D n Hd). }
  assert (Hq0 : forall q, apT s0 P = typ_Var q -> q <> ea n).
  { intros q Eq ->. rewrite E0' in Eq. pose proof (proj2 (apT_sbR_shape _ _ P) _ Eq) as ->.
    exact (old_fresh n n (le_n n) (OT (ea n) (G1 (ea n) ltac:(cbn; clear; fsetdec)))). }
  destruct (pcall_bool _ _ _ _ _ _ _ _ E1 Hb0 Hq0 Hb) as (EX & -> & -> & ->).
  assert (HPb : P = typ_Bool) by (rewrite E0' in EX; exact (proj1 (apT_sbR_shape _ _ P) EX)).
  subst P. destruct Fsh as [(_ & C)|ER1]; [ discriminate C | ].
  assert (Hf : rlacksD (lack_tail D n l R1') l R1' = false).
  { rewrite ER1 in Haf. unfold absent_front in Haf. cbn [is_abs] in Haf.
    destruct (rlacksD (lack_tail D n l R1') l R1'); [ discriminate Haf | reflexivity ]. }
  assert (Ht1 : forall t, row_tail R1' = Some t -> t <> r).
  { intros t Et1 ->. apply Hav. unfold side_av. rewrite <- Ftl, Et1. fsetdec. }
  assert (HS : forall t, row_tail R1' = Some t ->
                 sR (scomp (scomp (sbT (ea n) typ_Bool) (scomp sid sid)) s0) t = row_Var t).
  { intros t Et1. pose proof (Ht1 t Et1) as Htr. rewrite E0'. cbn.
    destruct (Atom.eq_dec t r) as [C|_]; [ contradiction | reflexivity ]. }
  assert (Hc : rlacksD D1' l (apR (scomp (scomp (sbT (ea n) typ_Bool) (scomp sid sid)) s0) R1') = false).
  { apply (rlacksD_false_ap (lack_tail D n l R1') D1' _ l R1' Hf).
    - intros P0 HP0. destruct (is_abs (apT (scomp (scomp (sbT (ea n) typ_Bool) (scomp sid sid)) s0) P0)) eqn:Ea;
        [ exfalso | reflexivity ].
      apply is_abs_is_Bool in Ea. rewrite <- apT_comp in Ea.
      destruct (apT_sp_bool _ _ Ea) as [EY|EY]; rewrite E0' in EY.
      + pose proof (proj1 (apT_sbR_shape _ _ P0) EY) as ->. pose proof (nbW_abs _ _ _ HP0) as C. discriminate C.
      + pose proof (proj2 (apT_sbR_shape _ _ P0) _ EY) as ->.
        exact (old_fresh n n (le_n n) (OT (ea n) (G5 (ea n) (nbW_ftv _ _ _ HP0)))).
    - intros t Et1. split; [ exact (HS t Et1) | ].
      assert (Ot : old n t) by (apply OQ; apply G6; exact (row_tail_frv R1' t Et1)).
      assert (Hne : t <> ea (n + 2)) by (intros ->; exact (old_fresh n (n + 2) ltac:(lia) Ot)).
      assert (Tl1 : row_tail (apR (scomp (sbT (ea n) typ_Bool) (scomp sid sid)) (apR s0 R1')) = Some t).
      { rewrite apR_comp. unfold apR. rewrite (row_tail_ap_var _ _ _ t Et1). fold (sR (scomp (scomp (sbT (ea n) typ_Bool) (scomp sid sid)) s0) t).
        rewrite (HS t Et1). reflexivity. }
      assert (Tl2 : row_tail (apR (scomp (sbT (ea n) typ_Bool) (scomp sid sid)) R2') = Some (ea (n + 2))).
      { unfold apR. rewrite (row_tail_ap_var _ _ _ _ Et'). reflexivity. }
      rewrite ED1'. unfold lack_both, lack_tail. rewrite Tl1, Tl2, Et1, (inb_old t n (n + 3) Ot ltac:(lia)).
      destruct (inb (ea (n + 2)) (n + 3)); destruct (inb t n); cbn [drk rupd];
        repeat match goal with |- context [Atom.eq_dec ?x ?y] => destruct (Atom.eq_dec x y); try contradiction end;
        rewrite ?(Enr t Ot ltac:(rewrite Et'; intros C; injection C as C; exact (Hne (eq_sym C)))); reflexivity. }
  rewrite <- apR_comp, Hl in Hc. discriminate Hc.
Qed.

Lemma card_le1' : forall a, card (empty `union` ({{a}} `union` empty)) <= 1.
Proof.
  intros a. pose proof (AtomSetProperties.union_cardinal_le empty ({{a}} `union` empty)).
  pose proof (AtomSetProperties.union_cardinal_le {{a}} empty).
  rewrite !AtomSetProperties.singleton_cardinal, AtomSetProperties.empty_cardinal in *. lia.
Qed.

Lemma lack_tail_lacks : forall D n l R r l', rk_lacks (drk D r) l' = true ->
  rk_lacks (drk (lack_tail D n l R) r) l' = true.
Proof.
  intros D n l R r l' H. unfold lack_tail. destruct (row_tail R) as [t|]; [ | exact H ].
  destruct (inb t n); [ | exact H ]. cbn [drk rupd]. destruct (Atom.eq_dec r t); [ | exact H ].
  subst t. cbn [rk_lack rk_lacks]. rewrite H. apply Bool.orb_true_r.
Qed.

Lemma ok_L : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4 r,
  Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 ->
  absent_front D n R1 = None ->
  row_tail R2 = Some r -> rk_lacks (drk D r) l = true ->
  s0 = sbR r (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n)))) ->
  P' = typ_Bool -> T' = typ_Var (ea n) -> row_tail R2' = Some (ea (S n)) -> rlacksD D0 l R2' = true -> n1 = n + 2 ->
  ftv_row R2' [<=] ftv_row (apR s0 R2) -> frv_row R2' [<=] frv_row (apR s0 R2) ->
  unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp T')) n2 = Some (s1, D2, n3) ->
  unify_rD f D2 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 = Some (s2, D3, n4) ->
  Prog n n4 (scomp s2 (scomp s1 (scomp sp s0))) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2).
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 s2 D3 n4 r Cx Haf Et Lk E0' EP'' ET'' Et' Hl2 En HR1 HR2 E2 E3.
  pose proof (ctx_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx) as Fs. cbv zeta in Fs.
  destruct Fs as (OT & OQ & VT & VQ & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & EP & ET & ER1' & AP & AT & AR1' &
                  Ok0 & EP' & ET' & ER2' & Hd0 & Hl0 & Okp & Hd1 & Kp & Ftl & Fsh).
  destruct Cx as (IT & IR & _ & Hd & ER1 & ER2 & AR1 & AR2 & E0 & E1). subst P' T' n1.
  assert (Hr : r `in` frv_row R1 `union` frv_row R2) by (apply G8; exact (row_tail_frv R2 r Et)).
  assert (Fr1 : forall y, y `in` ftv_row (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n)))) -> ~ old n y /\ old (n + 2) y).
  { intros y Hy. cbn in Hy. assert (y = ea n) by (clear -Hy; fsetdec). subst y. split; [ apply old_fresh | apply old_ea ]; lia. }
  assert (Fr2 : forall y, y `in` frv_row (row_Maybe l typ_Bool (typ_Var (ea n)) (row_Var (ea (S n)))) -> ~ old n y /\ old (n + 2) y).
  { intros y Hy. cbn in Hy. assert (y = ea (S n)) by (clear -Hy; fsetdec). subst y. split; [ apply old_fresh | apply old_ea ]; lia. }
  destruct (Base_sbR n (n + 2) r _ _ _ ltac:(lia) OT OQ Hr Fr1 Fr2) as (B0 & S01 & S02 & S03 & S04).
  rewrite <- E0' in B0, S01, S02, S03, S04.
  pose proof (nu_sbR r _ _ _ Hr ltac:(rewrite <- E0'; exact S01) ltac:(rewrite <- E0'; exact S02)) as N0.
  rewrite <- E0' in N0. pose proof (card_le1' (ea n)) as K2. pose proof (card_le1 (ea (S n))) as K1.
  cbn [ftv_row frv_row ftv_typ frv_typ] in N0.
  assert (Ha0 : ea n `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) by (apply S03; cbn; fsetdec).
  assert (Oa1 : old (n + 2) (ea n)) by (apply old_ea; lia).
  assert (Na : ~ old n (ea n)) by (apply old_fresh; lia).
  destruct (OldS_img _ _ _ _ _ B0) as [O1T O1Q].
  assert (InJ1 : forall z, z `in` ftv_row R1 `union` ftv_row R2 -> z `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros z Hz. apply imgT_iff. left. exists z. split; [ exact Hz | rewrite E0'; cbn; fsetdec ]. }
  (* the presence call *)
  assert (PS : Base (n + 2) n2 sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                  (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) /\
               Cnt sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                      (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) /\
               sT sp (ea n) = typ_Var (ea n) /\ (forall y, old n y -> sT sp y <> typ_Var (ea n)) /\ RowRD (n + 2) n2 sp /\
               ((P = typ_Bool /\ sp = sid /\ D1 = D0 /\ n2 = n + 2) \/
                nu (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                            (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                   (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                            (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))) <
                nu (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                   (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))).
  { destruct (pres_bool _ _ _ _ _ _ _ E1) as [(EPb & -> & -> & ->)|(q & EPq & Eb)].
    - pose proof (Prog_sid (n + 2) _ _ O1T O1Q) as Ps.
      refine (conj (proj1 Ps) (conj (proj2 Ps) (conj eq_refl (conj _ (conj (RowRD_id (n + 2) sid (fun q => eq_refl)) (or_introl _)))))).
      + intros y Oy E. cbn in E. injection E as ->. exact (Na Oy).
      + rewrite E0' in EPb. exact (conj (proj1 (apT_sbR_shape _ _ P) EPb) (conj eq_refl (conj eq_refl eq_refl))).
    - rewrite E0' in EPq. pose proof (proj2 (apT_sbR_shape _ _ P) q EPq) as ->.
      assert (Oq : old n q) by (apply OT; apply G1; cbn; fsetdec).
      assert (Hq : q `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) by (apply InJ1; apply G1; cbn; fsetdec).
      pose proof (bind_propD_vc _ _ _ _ _ _ _ Eb (old_le n (n + 2) q ltac:(lia) Oq) (AB_at _)) as V.
      destruct (vc_prog _ _ _ _ _ _ _ V O1T O1Q Hq ltac:(intros y Hy; cbn in Hy; clear -Hy; fsetdec)
                  ltac:(intros y Hy; cbn in Hy; clear -Hy; fsetdec)) as [[Bq Cq] Lq].
      pose proof (vcall_vc _ _ _ _ _ V) as VV. pose proof (vcall_rowrd _ _ _ _ _ VV) as RRq.
      destruct V as (Hlq & (Tq & _ & _) & Fxq & _ & Btq & _).
      refine (conj Bq (conj Cq (conj _ (conj _ (conj RRq (or_intror Lq)))))).
      + apply Fxq; [ exact Oa1 | intros E; subst q; exact (Na Oq) | cbn; fsetdec ].
      + intros y Oy E. destruct (Atom.eq_dec y q) as [->|Hyq].
        * assert (Hi : ea n `in` imgT sp (AtomSetImpl.remove q (ftv_typ typ_Bool)) (frv_typ typ_Bool)) by (apply Btq; rewrite E; cbn; fsetdec).
          apply imgT_iff in Hi. destruct Hi as [(x & Hx & _)|(x & Hx & _)]; cbn in Hx; clear -Hx; fsetdec.
        * destruct (Tq y (fun E' => Hyq (eq_sym E'))) as [(z & Ez & Hz)|[Ez|Ez]]; rewrite E in Ez; try discriminate Ez.
          injection Ez as <-. destruct Hz as [Ez|(m & Hm & _ & Ez)]; [ subst y; exact (Na Oy) | apply ea_inj in Ez; lia ]. }
  destruct PS as (Bp & Cp & Fa & Nva & RRp & Case).
  (* the field call *)
  change (apT sp (typ_Var (ea n))) with (sT sp (ea n)) in E2. rewrite Fa in E2.
  destruct (Base_apT _ _ _ _ _ T B0 G3 G4) as (_ & ST1 & ST2).
  destruct (Base_apT _ _ _ _ _ (apT s0 T) Bp ST1 ST2) as (AX' & SX1 & SX2).
  assert (HX' : apT sp (apT s0 T) <> typ_Var (ea n)).
  { destruct T as [ | | | | | A B | R | y | i | B | w A ]; try (apply apT_nonvar; intros z; rewrite E0'; apply apT_nonvar; intros z' E'; discriminate E').
    rewrite E0', apT_sbR_var. change (apT sp (typ_Var y)) with (sT sp y). apply Nva. apply OT. apply G3. cbn. fsetdec. }
  assert (Hl2' : n + 2 <= n2) by exact (proj1 Bp).
  assert (Oa2 : old n2 (ea n)) by (apply old_ea; lia).
  pose proof (vcall_nf _ _ _ _ _ _ _ _ E2 HX' Oa2 AX') as V1.
  pose proof (vcall_rowrd _ _ _ _ _ V1) as RR1.
  destruct V1 as (Hl1 & _ & _ & _ & _ & VC1).
  assert (Ha2 : ea n `in` imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                  (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))).
  { apply imgT_iff. left. exists (ea n). split; [ exact Ha0 | rewrite Fa; cbn; fsetdec ]. }
  destruct (OldS_img _ _ _ _ _ Bp) as [O2T O2Q].
  destruct (VC1 _ _ O2T O2Q Ha2 SX1 SX2) as (B1 & C1 & C1e).
  pose proof (AtomSetProperties.remove_cardinal_1 Ha2) as R1c.
  destruct (seq_count _ _ _ _ _ _ _ _ _ B0 Bp (fun y H => H) (fun y H => H) (fun y H => or_introl H) (fun y H => or_introl H))
    as (B01 & _ & I01 & I01' & _).
  destruct (img_comp sp s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) as [Q1 Q2].
  destruct (seq_count _ _ _ _ _ _ _ _ _ B01 B1 I01 I01' ltac:(intros y Hy; left; apply Q1; exact Hy) ltac:(intros y Hy; left; apply Q2; exact Hy))
    as (B012 & _ & I012 & I012' & _).
  destruct (sound_t_nf _ _ _ _ _ _ _ _ E2 Hd1 (EvT_ap _ _ Okp (EvT_ap _ _ Ok0 ET)) (EvT_ea n)) as (Ok1 & Hd2 & K12).
  destruct (Base_apR3 _ _ _ _ _ _ _ _ _ (apR s0 R1') B0 Bp B1 ltac:(destruct (Base_apR _ _ _ _ _ R1' B0 G5 G6) as (_ & H & _); exact H)
              ltac:(destruct (Base_apR _ _ _ _ _ R1' B0 G5 G6) as (_ & _ & H); exact H)) as (AX1 & X11 & X12).
  assert (HR21 : ftv_row R2' [<=] imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros y Hy. apply HR1 in Hy. apply (proj1 (img_apR s0 R2)) in Hy. exact (proj1 (img_mono s0 _ _ _ _ G7 G8) y Hy). }
  assert (HR22 : frv_row R2' [<=] imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros y Hy. apply HR2 in Hy. apply (proj2 (img_apR s0 R2)) in Hy. exact (proj2 (img_mono s0 _ _ _ _ G7 G8) y Hy). }
  destruct (Base_apR3 _ _ _ _ _ _ _ _ _ R2' B0 Bp B1 HR21 HR22) as (AX2 & X21 & X22).
  pose proof (proj2 (nf_ftv_sub D2)) as N1. pose proof (proj2 (nf_frv_sub D2)) as N2.
  assert (EX1 : EvR (nfR D2 (apR s1 (apR sp (apR s0 R1'))))) by exact (EvR_nfR _ _ (EvR_ap _ _ Ok1 (EvR_ap _ _ Okp (EvR_ap _ _ Ok0 ER1')))).
  assert (EX2 : EvR (nfR D2 (apR s1 (apR sp R2')))) by exact (EvR_nfR _ _ (EvR_ap _ _ Ok1 (EvR_ap _ _ Okp ER2'))).
  pose proof (IR _ _ _ _ _ _ _ E3 Hd2 EX1 EX2 (proj2 (at_nf n3 D2) _ AX1) (proj2 (at_nf n3 D2) _ AX2)) as P2.
  destruct (OldS_img _ _ _ _ _ B1) as [O3T O3Q].
  assert (W1 : ftv_row (nfR D2 (apR s1 (apR sp (apR s0 R1')))) `union` ftv_row (nfR D2 (apR s1 (apR sp R2'))) [<=]
               imgT s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
    by (intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X11; apply N1; exact Hy | apply X21; apply N1; exact Hy ]).
  assert (W2 : frv_row (nfR D2 (apR s1 (apR sp (apR s0 R1')))) `union` frv_row (nfR D2 (apR s1 (apR sp R2'))) [<=]
               imgR s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
    by (intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X12; apply N2; exact Hy | apply X22; apply N2; exact Hy ]).
  pose proof (Base_widen _ _ _ _ _ _ _ (proj1 P2) W1 W2 O3T O3Q) as B2.
  destruct (Cnt_widen _ _ _ _ _ _ _ (proj1 P2) (proj2 P2) W1 W2 O3T O3Q) as [C2 C2e].
  destruct (img_comp3 s1 sp s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) as [Z1 Z2].
  destruct (seq_count _ _ _ _ _ _ _ _ _ B012 B2 I012 I012' ltac:(intros y Hy; left; apply Z1; exact Hy) ltac:(intros y Hy; left; apply Z2; exact Hy))
    as (B & N & _ & _ & _).
  destruct Cp as [Cp _].
  assert (Lt : nu (imgT (scomp s2 (scomp s1 (scomp sp s0))) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                  (imgR (scomp s2 (scomp s1 (scomp sp s0))) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) <
               nu (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { destruct (Nat.lt_ge_cases (nu (imgT (scomp s2 (scomp s1 (scomp sp s0))) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                  (imgR (scomp s2 (scomp s1 (scomp sp s0))) (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                  (nu (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))) as [L|Ge]; [ exact L | exfalso ].
    destruct Case as [(EPb & Esp & ED1 & En2)|Lp]; [ | unfold nu in *; clear -N0 K1 K2 Lp C1 R1c C2 N Ge; lia ].
    assert (Eq2 : nu (imgT s2 (imgT s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
                    (imgR s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))))
                    (imgR s2 (imgT s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
                    (imgR s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))) =
                  nu (imgT s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
                    (imgR s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))))
      by (unfold nu in *; clear -N0 K1 K2 Cp C1 R1c C2 N Ge; lia).
    assert (Eq1 : nu (imgT s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
                    (imgR s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))) =
                  nu (AtomSetImpl.remove (ea n) (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
                     (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
      by (unfold nu in *; clear -N0 K1 K2 Cp C1 R1c C2 N Ge; lia).
    pose proof (C2e Eq2) as Rs2. pose proof (C1e Eq1) as Rs1.
    pose proof (RenInj_sub _ _ _ _ _ Rs2 W1 W2) as Rs2'.
    subst sp D1 n2. repeat rewrite apR_id in E3. repeat rewrite apR_id in EX1. repeat rewrite apR_id in EX2. repeat rewrite apR_id in Rs2'.
    destruct (row_tail R1) as [t|] eqn:EtR1; [ destruct (Atom.eq_dec t r) as [->|Htr] | ].
    + (* the first row ends in the tail: its rest keeps an entry for [l] that the second rest lacks *)
      subst P. destruct Fsh as [(_ & E')|ER]; [ discriminate E' | ]. subst R1.
      unfold absent_front in Haf. cbn [is_abs] in Haf.
      destruct (rlacksD (lack_tail D n l R1') l R1') eqn:HL; [ discriminate Haf | ].
      assert (Lk' : rk_lacks (drk (lack_tail D n l R1') r) l = true) by exact (lack_tail_lacks D n l R1' r l Lk).
      destruct (nbW_of_rlacks _ _ _ HL ltac:(intros t Ht; assert (Ht2 : Some t = Some r) by (rewrite <- Ht, Ftl; reflexivity); injection Ht2 as ->; exact Lk'))
        as (Pw & W0).
      assert (W1' : nbW l (apR s0 R1') (apT s0 Pw)).
      { apply nbW_ap; [ exact W0 | apply is_abs_ap; [ exact (nbW_abs _ _ _ W0) | intros z Ez; rewrite E0'; reflexivity ] ]. }
      assert (W2' : nbW l (apR s1 (apR s0 R1')) (apT s1 (apT s0 Pw))).
      { apply nbW_ap; [ exact W1' | apply is_abs_ap; [ exact (nbW_abs _ _ _ W1') | intros z Ez ] ].
        rewrite E0' in Ez. pose proof (proj2 (apT_sbR_shape _ _ Pw) z Ez) as ->. rewrite <- E0' in Ez.
        assert (Hz : z `in` ftv_row R1') by exact (nbW_ftv _ _ _ W0).
        assert (Hzr : z `in` AtomSetImpl.remove (ea n) (imgT sid (imgT s0 (ftv_row (row_Maybe l typ_Bool T R1') `union` ftv_row R2)
                               (frv_row (row_Maybe l typ_Bool T R1') `union` frv_row R2))
                               (imgR s0 (ftv_row (row_Maybe l typ_Bool T R1') `union` ftv_row R2) (frv_row (row_Maybe l typ_Bool T R1') `union` frv_row R2)))).
        { apply AtomSetFacts.remove_iff. split.
          - apply (proj1 (img_sid _ _)). apply InJ1. apply G5. exact Hz.
          - intros E'. subst z. exact (Na (OT _ (G5 _ Hz))). }
        destruct (proj1 Rs1 z Hzr) as (y & Ey). rewrite Ey. reflexivity. }
      pose proof (nbW_nf D2 _ _ _ W2') as W3.
      assert (W4 : nbW l (apR s2 (nfR D2 (apR s1 (apR s0 R1')))) (apT s2 (nfT D2 (apT s1 (apT s0 Pw))))).
      { apply nbW_ap; [ exact W3 | apply is_abs_ap; [ rewrite is_abs_nfT; exact (nbW_abs _ _ _ W2') | intros z Ez ] ].
        rewrite Ez in W3. pose proof (nbW_ftv _ _ _ W3) as Hz.
        destruct (proj1 Rs2' z ltac:(clear -Hz; fsetdec)) as (y & Ey). rewrite Ey. reflexivity. }
      pose proof (nbW_rlacks D3 _ _ _ W4) as F1.
      destruct (sound_r _ _ _ _ _ _ _ _ E3 Hd2 EX1 EX2) as (_ & _ & K23 & Hq).
      unfold reqD in Hq. pose proof (req_rlacksD _ _ Hq D3 l) as Hrq. rewrite !nf_rlacksD in Hrq.
      assert (F2 : rlacksD D3 l (apR s2 (nfR D2 (apR s1 R2'))) = true).
      { apply (rlacksD_ap D2 D3 (sT s2) (sR s2) l _ (proj2 K23)). rewrite nf_rlacksD.
        exact (rlacksD_ap D0 D2 (sT s1) (sR s1) l R2' (proj2 K12) Hl2). }
      rewrite F1, F2 in Hrq. discriminate Hrq.
    + pose proof (ren_tails _ _ _ _ _ _ _ _ E3 Hd2 EX1 EX2 Rs2') as Teq. rewrite !nfR_tail in Teq.
      apply (ne_tail (n + 2) n3 s1 (apR s0 R1') R2' (ea (S n)) RR1 Et' ltac:(apply old_ea; lia)); [ | exact Teq ].
      intros t' Ht0. rewrite E0', tail_sbR_ne in Ht0.
      * assert (Ot : old n t') by (apply OQ; apply G6; exact (row_tail_frv R1' t' Ht0)).
        split; [ intros ->; exact (old_fresh n (S n) ltac:(lia) Ot) | exact (old_le n (n + 2) t' ltac:(lia) Ot) ].
      * intros t'' Et1 ->. rewrite Ftl in Et1. injection Et1 as Et1. exact (Htr Et1).
    + pose proof (ren_tails _ _ _ _ _ _ _ _ E3 Hd2 EX1 EX2 Rs2') as Teq. rewrite !nfR_tail in Teq.
      apply (ne_tail (n + 2) n3 s1 (apR s0 R1') R2' (ea (S n)) RR1 Et' ltac:(apply old_ea; lia)); [ | exact Teq ].
      intros t' Ht0. rewrite E0', tail_sbR_ne in Ht0.
      * rewrite Ftl in Ht0. discriminate Ht0.
      * intros t'' Et1. rewrite Ftl in Et1. discriminate Et1. }
  unfold Prog, Cnt. split; [ exact B | split; [ clear -Lt; lia | intros E; exfalso; clear -Lt E; lia ] ].
Qed.

(* ---- the general arm of the row unifier ---- *)

Lemma OldS_union : forall n A B, OldS n A -> OldS n B -> OldS n (A `union` B).
Proof. intros n A B HA HB y Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ exact (HA y Hy) | exact (HB y Hy) ]. Qed.

Lemma arm_gen : forall f, PT f -> PR f -> forall D R1 R2 n s D' n',
  (match absent_front D n R1 with
   | Some (D1, R1') => unify_rD f D1 R1' R2 n
   | None =>
   match row_head R1 with
   | None => None
   | Some (l, P, T, R1') =>
       match rewrite_rowD l (side_av R1) D R1' R2 n with
       | None =>
           match absent_forced D n P l R1' with
           | None => None
           | Some (p, D1) =>
               match unify_rD f D1 (nfR D1 (apR (bool_sub (p :: nil)) R1'))
                       (nfR D1 (apR (bool_sub (p :: nil)) R2)) n with
               | None => None
               | Some (s2, D3, n4) => Some (scomp s2 (bool_sub (p :: nil)), D3, n4)
               end
           end
       | Some (P', T', R2', s0, D0, n1) =>
           match unify_tD f D0 (apT s0 P) P' n1 with
           | None => None
           | Some (sp, D1, n2) =>
               match unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp T')) n2 with
               | None =>
                   match absent_clash D1 n2 l (apT sp (apT s0 P)) (apT sp (apT s0 T)) (apT sp T')
                           (apR sp (apR s0 R1')) (apR sp R2') with
                   | None => None
                   | Some (ps, D1') =>
                       match unify_rD f D1' (nfR D1' (apR (bool_sub ps) (apR sp (apR s0 R1'))))
                               (nfR D1' (apR (bool_sub ps) (apR sp R2'))) n2 with
                       | None => None
                       | Some (s2, D3, n4) =>
                           Some (scomp s2 (scomp (bool_sub ps) (scomp sp s0)), D3, n4)
                       end
                   end
               | Some (s1, D2, n3) =>
                   match unify_rD f D2 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3 with
                   | None => None
                   | Some (s2, D3, n4) => Some (scomp s2 (scomp s1 (scomp sp s0)), D3, n4)
                   end
               end
           end
       end
   end
   end) = Some (s, D', n') ->
  DOk D n -> EvR R1 -> EvR R2 -> atR n R1 -> atR n R2 ->
  Prog n n' s (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2).
Proof.
  intros f IT IR D R1 R2 n s D' n' E Hd ER1 ER2 AR1 AR2.
  assert (OT : OldS n (ftv_row R1 `union` ftv_row R2)) by exact (OldS_union n _ _ (proj1 AR1) (proj1 AR2)).
  assert (OQ : OldS n (frv_row R1 `union` frv_row R2)) by exact (OldS_union n _ _ (proj2 AR1) (proj2 AR2)).
  destruct (absent_front D n R1) as [[D1 R1']|] eqn:Eaf.
  - destruct (absent_front_inv D n R1 D1 R1' Eaf) as (l & P & T & R0 & -> & _ & -> & <- & _).
    destruct (EvR_maybe_inv _ _ _ _ ER1) as (_ & _ & ER1').
    assert (AR1' : atR n R1') by (apply (atR_sub n R1' _ _ (proj1 AR1) (proj2 AR1)); intros y Hy; cbn; clear -Hy; fsetdec).
    destruct (lack_tail_good D n l R1' Hd) as (_ & _ & Hd1 & _).
    apply (Prog_widen _ _ _ _ _ _ _ (IR _ _ _ _ _ _ _ E Hd1 ER1' ER2 AR1' AR2)); [ intros y Hy; cbn; clear -Hy; fsetdec | intros y Hy; cbn; clear -Hy; fsetdec | exact OT | exact OQ ].
  - destruct (row_head R1) as [[[[l P] T] R1']|] eqn:Eh; [ | discriminate E ].
    destruct (row_head_facts _ _ _ _ _ Eh) as (F1 & F2 & F3 & F4 & F5 & F6 & Ftl & Fsh).
    destruct (rewrite_rowD l (side_av R1) D R1' R2 n) as [[[[[[P' T'] R2'] s0] D0] n1]|] eqn:E0.
    + destruct (unify_tD f D0 (apT s0 P) P' n1) as [[[sp D1] n2]|] eqn:E1; [ | discriminate E ].
      assert (Cx : Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2)
        by exact (conj IT (conj IR (conj Eh (conj Hd (conj ER1 (conj ER2 (conj AR1 (conj AR2 (conj E0 E1))))))))).
      destruct (rewrite_rowD_cases _ _ _ _ _ _ _ _ _ _ _ _ E0) as (HR1 & HR2 & Cs).
      destruct (unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp T')) n2) as [[[s1 D2] n3]|] eqn:E2.
      * destruct (unify_rD f D2 (nfR D2 (apR s1 (apR sp (apR s0 R1')))) (nfR D2 (apR s1 (apR sp R2'))) n3)
          as [[[s2 D3] n4]|] eqn:E3; [ | discriminate E ].
        injection E as <- <- <-.
        destruct Cs as [(Es & _ & En & P1 & P2 & T1 & T2)|[(Es & _ & En & EP & ET)|[(r & Et & Lk & Es & EP & ET & Et' & Hl & En)|(r & Et & Hav & Es & EP & ET & Et' & En)]]].
        -- exact (ok_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx Es En P1 P2 T1 T2 HR1 HR2 E2 E3).
        -- exact (ok_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx Es En EP ET HR1 HR2 E2 E3).
        -- exact (ok_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx Eaf Et Lk Es EP ET Et' Hl En HR1 HR2 E2 E3).
        -- exact (ok_N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx Et Hav Es EP ET Et' En HR1 HR2 E2 E3).
      * destruct (absent_clash D1 n2 l (apT sp (apT s0 P)) (apT sp (apT s0 T)) (apT sp T') (apR sp (apR s0 R1')) (apR sp R2'))
          as [[ps D1']|] eqn:Eac; [ | discriminate E ].
        destruct (unify_rD f D1' (nfR D1' (apR (bool_sub ps) (apR sp (apR s0 R1'))))
                    (nfR D1' (apR (bool_sub ps) (apR sp R2'))) n2) as [[[s2 D3] n4]|] eqn:E3; [ | discriminate E ].
        injection E as <- <- <-.
        destruct Cs as [(Es & _ & En & P1 & P2 & T1 & T2)|[(Es & ED & En & EP & ET)|[(r & Et & Lk & Es & EP & ET & Et' & Hl & En)|(r & Et & Hav & Es & EP & ET & Et' & En)]]].
        -- exact (ac_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx Es En P1 P2 HR1 HR2 Eac E3).
        -- exfalso. exact (ac_E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx Es ED EP ET Eac).
        -- exfalso. subst P' T'. refine (ac_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1 _ _ Eac).
           ++ destruct (rewrite_rowD_env _ _ _ _ _ _ _ _ _ _ _ _ E0) as (Ens & _).
              rewrite (Ens (ea n) ltac:(intros C; apply ea_inj in C; lia)). exact (fresh_any D n Hd).
           ++ intros q Eq ->. rewrite Es in Eq. pose proof (proj2 (apT_sbR_shape _ _ P) _ Eq) as ->.
              exact (old_fresh n n (le_n n) (proj1 AR1 _ (F1 (ea n) ltac:(cbn; clear; fsetdec)))).
        -- destruct (absent_clash_inv _ _ _ _ _ _ _ _ _ _ Eac) as ([(p & _ & -> & _)|(Ep & ->)] & ED1' & Hl1 & _).
           ++ exact (ac_N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx Et Hav Es EP ET Et' En HR1 HR2 Eac E3).
           ++ exfalso. exact (ac_N_bool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx Eaf Et Hav Es EP Et' En Ep ED1' Hl1).
    + destruct (absent_forced D n P l R1') as [[p D1]|] eqn:Ef; [ | discriminate E ].
      destruct (absent_forced_inv D n P l R1' p D1 Ef) as (-> & _ & -> & _).
      destruct (unify_rD f (lack_tail D n l R1') (nfR (lack_tail D n l R1') (apR (bool_sub (p :: nil)) R1'))
                  (nfR (lack_tail D n l R1') (apR (bool_sub (p :: nil)) R2)) n) as [[[s2 D3] n4]|] eqn:E3; [ | discriminate E ].
      injection E as <- <- <-.
      assert (Hp : p `in` ftv_row R1 `union` ftv_row R2) by (pose proof (F1 p ltac:(cbn; clear; fsetdec)) as Hp1; clear -Hp1; fsetdec).
      pose proof (Prog_bs n (p :: nil) _ _ (fun x Hx => match Hx with or_introl E => eq_ind p (fun z => z `in` _) Hp x E | or_intror F => False_ind _ F end) OT OQ) as Pb.
      destruct (lack_tail_good D n l R1' Hd) as (_ & _ & Hd1 & _).
      assert (Hev : ev p) by (apply (proj1 ER1); apply F1; cbn; clear; fsetdec).
      assert (Okb : OkS (bool_sub (p :: nil))) by exact (OkS_comp _ _ OkS_id (OkS_sbT p typ_Bool Hev EvT_Bool I)).
      assert (ER1' : EvR R1') by exact (EvR_sub R1' _ _ (proj1 ER1) (proj2 ER1) F5 F6).
      destruct (Base_apR _ _ _ _ _ R1' (proj1 Pb) ltac:(intros y Hy; apply F5 in Hy; clear -Hy; fsetdec) ltac:(intros y Hy; apply F6 in Hy; clear -Hy; fsetdec)) as (A1 & X11 & X12).
      destruct (Base_apR _ _ _ _ _ R2 (proj1 Pb) ltac:(intros y Hy; clear -Hy; fsetdec) ltac:(intros y Hy; clear -Hy; fsetdec)) as (A2 & X21 & X22).
      pose proof (IR _ _ _ _ _ _ _ E3 Hd1 (EvR_nfR _ _ (EvR_ap _ _ Okb ER1')) (EvR_nfR _ _ (EvR_ap _ _ Okb ER2))
                    (proj2 (at_nf n _) _ A1) (proj2 (at_nf n _) _ A2)) as P2.
      pose proof (proj2 (nf_ftv_sub (lack_tail D n l R1'))) as N1. pose proof (proj2 (nf_frv_sub (lack_tail D n l R1'))) as N2.
      exact (Prog_chain _ _ _ _ _ _ _ _ _ Pb P2
        ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X11; apply N1; exact Hy | apply X21; apply N1; exact Hy ])
        ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X12; apply N2; exact Hy | apply X22; apply N2; exact Hy ])).
Qed.

(* ---- the type arms ---- *)

Lemma step_t : forall f, PT f -> PR f -> PT (S f).
Proof.
  intros f IT IR D T1 T2 n s D' n' E Hd E1 E2 A1 A2.
  assert (OT : OldS n (ftv_typ T1 `union` ftv_typ T2)) by exact (OldS_union n _ _ (proj1 A1) (proj1 A2)).
  assert (OQ : OldS n (frv_typ T1 `union` frv_typ T2)) by exact (OldS_union n _ _ (proj2 A1) (proj2 A2)).
  assert (Vl : forall a X, bind_propD D a X n = Some (s, D', n') -> T1 = typ_Var a -> T2 = X ->
                 Prog n n' s (ftv_typ T1 `union` ftv_typ T2) (frv_typ T1 `union` frv_typ T2)).
  { intros a X Eb -> ->. pose proof (proj1 A1 a ltac:(cbn [ftv_typ frv_typ ftv_row frv_row]; clear; fsetdec)) as Oa.
    exact (proj1 (vc_prog _ _ _ _ _ _ _ (bind_propD_vc _ _ _ _ _ _ _ Eb Oa A2) OT OQ ltac:(cbn [ftv_typ frv_typ ftv_row frv_row]; clear; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec))). }
  assert (Vr : forall b X, bind_propD D b X n = Some (s, D', n') -> T2 = typ_Var b -> T1 = X ->
                 Prog n n' s (ftv_typ T1 `union` ftv_typ T2) (frv_typ T1 `union` frv_typ T2)).
  { intros b X Eb -> ->. pose proof (proj1 A2 b ltac:(cbn [ftv_typ frv_typ ftv_row frv_row]; clear; fsetdec)) as Ob.
    exact (proj1 (vc_prog _ _ _ _ _ _ _ (bind_propD_vc _ _ _ _ _ _ _ Eb Ob A1) OT OQ ltac:(cbn [ftv_typ frv_typ ftv_row frv_row]; clear; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec))). }
  cbn [unify_tD] in E.
  destruct T1 as [ | | | | | A B | R | a | i | B | w A ]; destruct T2 as [ | | | | | A' B' | R' | b | j | B' | w' A' ];
    try discriminate E;
    try (injection E as <- <- <-; exact (Prog_sid n _ _ OT OQ));
    try exact (Vl _ _ E eq_refl eq_refl);
    try exact (Vr _ _ E eq_refl eq_refl).
  - (* arrows *)
    destruct (unify_tD f D A A' n) as [[[s1 D1] n1]|] eqn:F1; [ | discriminate E ].
    destruct (unify_tD f D1 (apT s1 B) (apT s1 B') n1) as [[[s2 D2] n2]|] eqn:F2; [ | discriminate E ].
    injection E as <- <- <-.
    destruct (EvT_arrow_inv _ _ E1) as [EA EB]. destruct (EvT_arrow_inv _ _ E2) as [EA' EB'].
    assert (AA : atT n A) by exact (atT_sub n A _ _ OT OQ ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec)).
    assert (AA' : atT n A') by exact (atT_sub n A' _ _ OT OQ ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec)).
    pose proof (IT _ _ _ _ _ _ _ F1 Hd EA EA' AA AA') as P0.
    assert (P1 : Prog n n1 s1 (ftv_typ (typ_Arrow A B) `union` ftv_typ (typ_Arrow A' B')) (frv_typ (typ_Arrow A B) `union` frv_typ (typ_Arrow A' B')))
      by (apply (Prog_widen _ _ _ _ _ _ _ P0); [ intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec | intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec | exact OT | exact OQ ]).
    destruct (sound_t _ _ _ _ _ _ _ _ F1 Hd EA EA') as (Ok1 & Hd1 & _).
    destruct (Base_apT _ _ _ _ _ B (proj1 P1) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec)) as (AB & SB1 & SB2).
    destruct (Base_apT _ _ _ _ _ B' (proj1 P1) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec)) as (AB' & SB1' & SB2').
    pose proof (IT _ _ _ _ _ _ _ F2 Hd1 (EvT_ap _ _ Ok1 EB) (EvT_ap _ _ Ok1 EB') AB AB') as P2.
    exact (Prog_chain _ _ _ _ _ _ _ _ _ P1 P2
      ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply SB1 | apply SB1' ]; exact Hy)
      ltac:(intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply SB2 | apply SB2' ]; exact Hy)).
  - (* records *)
    assert (ER : EvR R) by exact (proj1 (EvT_Record R) E1).
    assert (ER' : EvR R') by exact (proj1 (EvT_Record R') E2).
    assert (AR : atR n R) by exact A1.
    assert (AR' : atR n R') by exact A2.
    pose proof (IR _ _ _ _ _ _ _ E Hd (EvR_nfR D _ ER) (EvR_nfR D _ ER') (proj2 (at_nf n D) _ AR) (proj2 (at_nf n D) _ AR')) as P0.
    apply (Prog_widen _ _ _ _ _ _ _ P0); [ | | exact OT | exact OQ ].
    + pose proof (proj2 (nf_ftv_sub D) R) as N1. pose proof (proj2 (nf_ftv_sub D) R') as N2. intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy N1 N2; fsetdec.
    + pose proof (proj2 (nf_frv_sub D) R) as N1. pose proof (proj2 (nf_frv_sub D) R') as N2. intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy N1 N2; fsetdec.
  - (* two variables *)
    destruct (Atom.eq_dec a b) as [->|Hab]; [ injection E as <- <- <-; exact (Prog_sid n _ _ OT OQ) | ].
    assert (Hs : exists s', (s' = sbT a (typ_Var b) \/ s' = sbT b (typ_Var a) \/ s' = meet_float a b) /\ s = s' /\ n' = n).
    { destruct (finer_b (D b) (D a)); [ injection E as <- _ <-; eexists; split; [ left; reflexivity | split; reflexivity ] | ].
      destruct (finer_b (D a) (D b)); [ injection E as <- _ <-; eexists; split; [ right; left; reflexivity | split; reflexivity ] | ].
      injection E as <- _ <-; eexists; split; [ right; right; reflexivity | split; reflexivity ]. }
    destruct Hs as (s' & Hs' & -> & ->).
    destruct (vvar_shape a b s' Hab Hs') as (Hr & Hx & Hab').
    cbn [ftv_typ frv_typ] in *.
    assert (Oa : old n a) by (apply OT; fsetdec). assert (Ob : old n b) by (apply OT; fsetdec).
    apply (rd_prog n n s' _ _ (le_n n)).
    + intros x Ox Hn. apply Hx; intros ->; apply Hn; fsetdec.
    + intros q _ _. apply Hr.
    + intros x Hxa. destruct (Atom.eq_dec x a) as [->|Hne1]; [ | destruct (Atom.eq_dec x b) as [->|Hne2] ].
      * destruct Hab' as [(E' & _)|[(E' & _)|(E' & _)]]; rewrite E';
          [ left; exists b; split; [ reflexivity | split; [ left; clear; fsetdec | exact Ob ] ]
          | left; exists a; split; [ reflexivity | split; [ left; clear; fsetdec | exact Oa ] ]
          | right; right; reflexivity ].
      * destruct Hab' as [(_ & E')|[(_ & E')|(_ & E')]]; rewrite E';
          [ left; exists b; split; [ reflexivity | split; [ left; clear; fsetdec | exact Ob ] ]
          | left; exists a; split; [ reflexivity | split; [ left; clear; fsetdec | exact Oa ] ]
          | right; right; reflexivity ].
      * rewrite (Hx x Hne1 Hne2). left. exists x. exact (conj eq_refl (conj (or_introl Hxa) (OT x Hxa))).
    + intros q Hq. fsetdec.
  - (* groups *)
    destruct (gdecl_eq_dec w w'); [ | discriminate E ].
    exact (IT _ _ _ _ _ _ _ E Hd E1 E2 A1 A2).
Qed.

Lemma step_r : forall f, PT f -> PR f -> PR (S f).
Proof.
  intros f IT IR D R1 R2 n s D' n' E Hd E1 E2 A1 A2.
  assert (OT : OldS n (ftv_row R1 `union` ftv_row R2)) by exact (OldS_union n _ _ (proj1 A1) (proj1 A2)).
  assert (OQ : OldS n (frv_row R1 `union` frv_row R2)) by exact (OldS_union n _ _ (proj2 A1) (proj2 A2)).
  assert (Vb : forall r R, bind_rowD D r R n = Some (s, D', n') -> r `in` frv_row R1 `union` frv_row R2 ->
                 ftv_row R [<=] ftv_row R1 `union` ftv_row R2 -> frv_row R [<=] frv_row R1 `union` frv_row R2 ->
                 Prog n n' s (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros r R Eb Hr H1 H2.
    exact (vcr_prog _ _ _ _ _ _ _ (bind_rowD_vcr _ _ _ _ _ _ _ Eb (OQ r Hr) (atR_sub n R _ _ OT OQ H1 H2)) OT OQ Hr H1 H2). }
  cbn [unify_rD] in E.
  destruct R1 as [ | r | l1 T1 R1' | l1 P1 T1 R1' ]; destruct R2 as [ | q | l2 T2 R2' | l2 P2 T2 R2' ];
    try (injection E as <- <- <-; exact (Prog_sid n _ _ OT OQ));
    try (exact (Vb _ _ E ltac:(cbn [ftv_typ frv_typ ftv_row frv_row]; clear; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec)));
    try (refine (arm_gen f IT IR D _ _ n s D' n' _ Hd E1 E2 A1 A2); exact E).
  - apply (Prog_widen _ _ _ _ _ _ _ (IR _ _ _ _ _ _ _ E Hd E2 E1 A2 A1)); [ intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec | intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec | exact OT | exact OQ ].
  - destruct (Atom.eq_dec r q) as [->|_]; [ injection E as <- <- <-; exact (Prog_sid n _ _ OT OQ) | ].
    exact (Vb _ _ E ltac:(cbn [ftv_typ frv_typ ftv_row frv_row]; clear; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec) ltac:(intros y Hy; cbn [ftv_typ frv_typ ftv_row frv_row] in Hy |- *; clear -Hy; fsetdec)).
Qed.

Theorem unify_progress_aux : forall f, PT f /\ PR f.
Proof.
  induction f as [|f [IT IR]].
  - split; intros D T1 T2 n s D' n' E; discriminate E.
  - exact (conj (step_t f IT IR) (step_r f IT IR)).
Qed.

(* The statement 7.8br item (1) asks for: a successful call does not raise the number of
   atoms of its inputs together with any frame of other atoms below the supply, and it lowers
   that number unless it renames the inputs' atoms one to one to atoms. *)
Theorem unify_atoms_progress : forall f D T1 T2 n s D' n',
  unify_tD f D T1 T2 n = Some (s, D', n') -> DOk D n -> EvT T1 -> EvT T2 -> atT n T1 -> atT n T2 ->
  forall A Q, ftv_typ T1 `union` ftv_typ T2 [<=] A -> frv_typ T1 `union` frv_typ T2 [<=] Q -> OldS n A -> OldS n Q ->
  Prog n n' s A Q.
Proof.
  intros f D T1 T2 n s D' n' E Hd E1 E2 A1 A2 A Q HA HQ OA OQ.
  exact (Prog_widen _ _ _ _ _ _ _ (proj1 (unify_progress_aux f) D T1 T2 n s D' n' E Hd E1 E2 A1 A2) HA HQ OA OQ).
Qed.

Lemma unify_atoms_progress_nf : forall f D T1 T2 n s D' n',
  unify_tD f D (nfT D T1) (nfT D T2) n = Some (s, D', n') -> DOk D n -> EvT T1 -> EvT T2 -> atT n T1 -> atT n T2 ->
  forall A Q, ftv_typ T1 `union` ftv_typ T2 [<=] A -> frv_typ T1 `union` frv_typ T2 [<=] Q -> OldS n A -> OldS n Q ->
  Prog n n' s A Q.
Proof.
  intros f D T1 T2 n s D' n' E Hd E1 E2 A1 A2 A Q HA HQ OA OQ.
  pose proof (proj1 (nf_ftv_sub D) T1) as N1. pose proof (proj1 (nf_ftv_sub D) T2) as N1'.
  pose proof (proj1 (nf_frv_sub D) T1) as N2. pose proof (proj1 (nf_frv_sub D) T2) as N2'.
  apply (unify_atoms_progress f D _ _ n s D' n' E Hd (EvT_nfT _ _ E1) (EvT_nfT _ _ E2)
           (proj1 (at_nf n D) _ A1) (proj1 (at_nf n D) _ A2));
    [ clear -HA N1 N1'; fsetdec | clear -HQ N2 N2'; fsetdec | exact OA | exact OQ ].
Qed.

Theorem unify_atoms_progress_r : forall f D R1 R2 n s D' n',
  unify_rD f D R1 R2 n = Some (s, D', n') -> DOk D n -> EvR R1 -> EvR R2 -> atR n R1 -> atR n R2 ->
  forall A Q, ftv_row R1 `union` ftv_row R2 [<=] A -> frv_row R1 `union` frv_row R2 [<=] Q -> OldS n A -> OldS n Q ->
  Prog n n' s A Q.
Proof.
  intros f D R1 R2 n s D' n' E Hd E1 E2 A1 A2 A Q HA HQ OA OQ.
  exact (Prog_widen _ _ _ _ _ _ _ (proj2 (unify_progress_aux f) D R1 R2 n s D' n' E Hd E1 E2 A1 A2) HA HQ OA OQ).
Qed.

(* ---- the atom count of a pair of rows, for the induction's order (7.8br item (2)) ---- *)

Definition nuR (R1 R2 : row) : nat := nu (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2).
Definition nuT (T1 T2 : typ) : nat := nu (ftv_typ T1 `union` ftv_typ T2) (frv_typ T1 `union` frv_typ T2).

Lemma nu_sub : forall A Q A' Q', A [<=] A' -> Q [<=] Q' -> nu A Q <= nu A' Q'.
Proof.
  intros A Q A' Q' H1 H2. unfold nu.
  pose proof (AtomSetProperties.subset_cardinal H1). pose proof (AtomSetProperties.subset_cardinal H2). lia.
Qed.

Lemma nuR_sub : forall X1 X2 Y1 Y2,
  ftv_row X1 `union` ftv_row X2 [<=] ftv_row Y1 `union` ftv_row Y2 ->
  frv_row X1 `union` frv_row X2 [<=] frv_row Y1 `union` frv_row Y2 -> nuR X1 X2 <= nuR Y1 Y2.
Proof. intros X1 X2 Y1 Y2 H1 H2. exact (nu_sub _ _ _ _ H1 H2). Qed.

Lemma nuR_nf : forall D X1 X2, nuR (nfR D X1) (nfR D X2) <= nuR X1 X2.
Proof.
  intros D X1 X2. pose proof (proj2 (nf_ftv_sub D) X1) as A1. pose proof (proj2 (nf_ftv_sub D) X2) as A2.
  pose proof (proj2 (nf_frv_sub D) X1) as B1. pose proof (proj2 (nf_frv_sub D) X2) as B2.
  apply nuR_sub; intros y Hy; [ clear -Hy A1 A2 | clear -Hy B1 B2 ]; fsetdec.
Qed.

Lemma nuT_nf : forall D X1 X2, nuT (nfT D X1) (nfT D X2) <= nuT X1 X2.
Proof.
  intros D X1 X2. pose proof (proj1 (nf_ftv_sub D) X1) as A1. pose proof (proj1 (nf_ftv_sub D) X2) as A2.
  pose proof (proj1 (nf_frv_sub D) X1) as B1. pose proof (proj1 (nf_frv_sub D) X2) as B2.
  apply nu_sub; intros y Hy; [ clear -Hy A1 A2 | clear -Hy B1 B2 ]; fsetdec.
Qed.

(* The images under a result of the unifier of rows whose atoms the frame holds count no
   more atoms than the frame. *)
Lemma nuR_prog : forall n n' s Y1 Y2 X1 X2,
  Prog n n' s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2) ->
  ftv_row X1 `union` ftv_row X2 [<=] ftv_row Y1 `union` ftv_row Y2 ->
  frv_row X1 `union` frv_row X2 [<=] frv_row Y1 `union` frv_row Y2 ->
  nuR (apR s X1) (apR s X2) <= nuR Y1 Y2.
Proof.
  intros n n' s Y1 Y2 X1 X2 [B [C _]] H1 H2.
  destruct (Base_apR _ _ _ _ _ X1 B ltac:(intros y Hy; apply H1; clear -Hy; fsetdec) ltac:(intros y Hy; apply H2; clear -Hy; fsetdec))
    as (_ & P1 & Q1).
  destruct (Base_apR _ _ _ _ _ X2 B ltac:(intros y Hy; apply H1; clear -Hy; fsetdec) ltac:(intros y Hy; apply H2; clear -Hy; fsetdec))
    as (_ & P2 & Q2).
  assert (K : nuR (apR s X1) (apR s X2) <=
              nu (imgT s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))
                 (imgR s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))).
  { apply nu_sub; intros y Hy; [ clear -Hy P1 P2 | clear -Hy Q1 Q2 ]; fsetdec. }
  unfold nuR at 2. lia.
Qed.

Lemma nuT_prog : forall n n' s Y1 Y2 X1 X2,
  Prog n n' s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2) ->
  ftv_typ X1 `union` ftv_typ X2 [<=] ftv_row Y1 `union` ftv_row Y2 ->
  frv_typ X1 `union` frv_typ X2 [<=] frv_row Y1 `union` frv_row Y2 ->
  nuT (apT s X1) (apT s X2) <= nuR Y1 Y2.
Proof.
  intros n n' s Y1 Y2 X1 X2 [B [C _]] H1 H2.
  destruct (Base_apT _ _ _ _ _ X1 B ltac:(intros y Hy; apply H1; clear -Hy; fsetdec) ltac:(intros y Hy; apply H2; clear -Hy; fsetdec))
    as (_ & P1 & Q1).
  destruct (Base_apT _ _ _ _ _ X2 B ltac:(intros y Hy; apply H1; clear -Hy; fsetdec) ltac:(intros y Hy; apply H2; clear -Hy; fsetdec))
    as (_ & P2 & Q2).
  assert (K : nuT (apT s X1) (apT s X2) <=
              nu (imgT s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))
                 (imgR s (ftv_row Y1 `union` ftv_row Y2) (frv_row Y1 `union` frv_row Y2))).
  { apply nu_sub; intros y Hy; [ clear -Hy P1 P2 | clear -Hy Q1 Q2 ]; fsetdec. }
  unfold nuR. lia.
Qed.

(* ---- the prefix of the rewrite arm: the presence and field calls do not add atoms ---- *)

(* The label found: the field call and the rest call are on images, under the presence
   call and then the field call, of atoms of the two rows. *)
Lemma atoms_F : forall f D R1 R2 n l P T R1' P' T' R2' sp D1 n2,
  row_head R1 = Some (l, P, T, R1') -> DOk D n -> EvR R1 -> EvR R2 -> atR n R1 -> atR n R2 ->
  ftv_typ P' [<=] ftv_row R2 -> frv_typ P' [<=] frv_row R2 -> ftv_typ T' [<=] ftv_row R2 -> frv_typ T' [<=] frv_row R2 ->
  ftv_row R2' [<=] ftv_row R2 -> frv_row R2' [<=] frv_row R2 ->
  unify_tD f D P P' n = Some (sp, D1, n2) ->
  nuT (apT sp T) (apT sp T') <= nuR R1 R2 /\
  (forall s1 D2 n3, unify_tD f D1 (nfT D1 (apT sp T)) (nfT D1 (apT sp T')) n2 = Some (s1, D2, n3) ->
   forall Dx, nuR (nfR Dx (apR s1 (apR sp R1'))) (nfR Dx (apR s1 (apR sp R2'))) <= nuR R1 R2).
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' sp D1 n2 Hh Hd ER1 ER2 AR1 AR2 HP1 HP2 HT1 HT2 HR1 HR2 E1.
  destruct (row_head_facts _ _ _ _ _ Hh) as (G1 & G2 & G3 & G4 & G5 & G6 & _ & _).
  pose proof (OldS_union n _ _ (proj1 AR1) (proj1 AR2)) as OT.
  pose proof (OldS_union n _ _ (proj2 AR1) (proj2 AR2)) as OQ.
  assert (VT : EvS (ftv_row R1 `union` ftv_row R2)).
  { intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ exact (proj1 ER1 y Hy) | exact (proj1 ER2 y Hy) ]. }
  assert (VQ : EvS (frv_row R1 `union` frv_row R2)).
  { intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ exact (proj2 ER1 y Hy) | exact (proj2 ER2 y Hy) ]. }
  assert (I1 : ftv_typ P [<=] ftv_row R1 `union` ftv_row R2) by (clear -G1; fsetdec).
  assert (I2 : frv_typ P [<=] frv_row R1 `union` frv_row R2) by (clear -G2; fsetdec).
  assert (I3 : ftv_typ P' [<=] ftv_row R1 `union` ftv_row R2) by (clear -HP1; fsetdec).
  assert (I4 : frv_typ P' [<=] frv_row R1 `union` frv_row R2) by (clear -HP2; fsetdec).
  assert (I5 : ftv_typ T `union` ftv_typ T' [<=] ftv_row R1 `union` ftv_row R2) by (clear -G3 HT1; fsetdec).
  assert (I6 : frv_typ T `union` frv_typ T' [<=] frv_row R1 `union` frv_row R2) by (clear -G4 HT2; fsetdec).
  pose proof (EvT_sub P _ _ VT VQ I1 I2) as EP. pose proof (EvT_sub P' _ _ VT VQ I3 I4) as EP'.
  assert (Pp : Prog n n2 sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { apply (unify_atoms_progress f D P P' n sp D1 n2 E1 Hd EP EP' (atT_sub n P _ _ OT OQ I1 I2) (atT_sub n P' _ _ OT OQ I3 I4));
      [ clear -I1 I3; fsetdec | clear -I2 I4; fsetdec | exact OT | exact OQ ]. }
  split; [ exact (nuT_prog _ _ _ _ _ _ _ Pp I5 I6) | ].
  intros s1 D2 n3 E2 Dx.
  destruct (sound_t _ _ _ _ _ _ _ _ E1 Hd EP EP') as (Okp & Hd1 & _).
  destruct (Base_apT _ _ _ _ _ T (proj1 Pp) ltac:(clear -I5; fsetdec) ltac:(clear -I6; fsetdec)) as (AX1 & S1 & S2).
  destruct (Base_apT _ _ _ _ _ T' (proj1 Pp) ltac:(clear -I5; fsetdec) ltac:(clear -I6; fsetdec)) as (AX2 & S1' & S2').
  assert (ET : EvT T) by (apply (EvT_sub T _ _ VT VQ); clear -I5 I6; fsetdec).
  assert (ET' : EvT T') by (apply (EvT_sub T' _ _ VT VQ); clear -I5 I6; fsetdec).
  destruct (OldS_img _ _ _ _ _ (proj1 Pp)) as (O1 & O2).
  assert (P1 : Prog n2 n3 s1 (imgT sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                             (imgR sp (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))).
  { pose proof (proj1 (nf_ftv_sub D1) (apT sp T)) as N1. pose proof (proj1 (nf_ftv_sub D1) (apT sp T')) as N1'.
    pose proof (proj1 (nf_frv_sub D1) (apT sp T)) as N2. pose proof (proj1 (nf_frv_sub D1) (apT sp T')) as N2'.
    apply (unify_atoms_progress f D1 _ _ n2 s1 D2 n3 E2 Hd1 (EvT_nfT _ _ (EvT_ap _ _ Okp ET)) (EvT_nfT _ _ (EvT_ap _ _ Okp ET'))
             (proj1 (at_nf n2 D1) _ AX1) (proj1 (at_nf n2 D1) _ AX2));
      [ clear -S1 S1' N1 N1'; fsetdec | clear -S2 S2' N2 N2'; fsetdec | exact O1 | exact O2 ]. }
  pose proof (Prog_chain _ _ _ _ _ _ _ _ _ Pp P1 (fun y H => H) (fun y H => H)) as P01.
  eapply Nat.le_trans; [ apply nuR_nf | ]. rewrite !apR_comp.
  apply (nuR_prog _ _ _ _ _ _ _ P01); [ clear -G5 HR1; fsetdec | clear -G6 HR2; fsetdec ].
Qed.

(* The tail extended with fresh atoms: the rewrite adds three atoms and removes the tail,
   and the presence and field calls each remove one of the fresh ones. *)
Lemma atoms_N : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 r,
  row_head R1 = Some (l, P, T, R1') -> DOk D n -> EvR R1 -> EvR R2 -> atR n R1 -> atR n R2 ->
  rewrite_rowD l (side_av R1) D R1' R2 n = Some (P', T', R2', s0, D0, n1) ->
  unify_tD f D0 (apT s0 P) P' n1 = Some (sp, D1, n2) ->
  row_tail R2 = Some r ->
  s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
  P' = typ_Var (ea n) -> T' = typ_Var (ea (S n)) -> n1 = n + 3 ->
  ftv_row R2' [<=] ftv_row (apR s0 R2) -> frv_row R2' [<=] frv_row (apR s0 R2) ->
  unify_tD f D1 (nfT D1 (apT sp (apT s0 T))) (nfT D1 (apT sp T')) n2 = Some (s1, D2, n3) ->
  forall Dx, nuR (nfR Dx (apR s1 (apR sp (apR s0 R1')))) (nfR Dx (apR s1 (apR sp R2'))) <= nuR R1 R2.
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 s1 D2 n3 r Hh Hd ER1 ER2 AR1 AR2 E0 E1 Et E0' EP'' ET'' En HR1 HR2 E2.
  assert (Cx : Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2)
    by exact (conj (proj1 (unify_progress_aux f)) (conj (proj2 (unify_progress_aux f))
               (conj Hh (conj Hd (conj ER1 (conj ER2 (conj AR1 (conj AR2 (conj E0 E1))))))))).
  pose proof (ctx_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx) as Fs. cbv zeta in Fs.
  destruct Fs as (OT & OQ & VT & VQ & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & EP & ET & ER1' & AP & AT & AR1' &
                  Ok0 & EP' & ET' & ER2' & Hd0 & Hl0 & Okp & Hd1 & Kp & Ftl & _).
  clear Cx. subst P' T' n1.
  assert (Hr : r `in` frv_row R1 `union` frv_row R2) by (apply G8; exact (row_tail_frv R2 r Et)).
  assert (Fr1 : forall y, y `in` ftv_row (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
                 ~ old n y /\ old (n + 3) y).
  { intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
      try (apply AtomSetFacts.singleton_iff in Hy; subst y); try fsetdec;
      (split; [ apply old_fresh | apply old_ea ]; lia). }
  assert (Fr2 : forall y, y `in` frv_row (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
                 ~ old n y /\ old (n + 3) y).
  { intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
      try fsetdec. apply AtomSetFacts.singleton_iff in Hy; subst y. split; [ apply old_fresh | apply old_ea ]; lia. }
  destruct (Base_sbR n (n + 3) r _ _ _ ltac:(lia) OT OQ Hr Fr1 Fr2) as (B0 & S01 & S02 & S03 & S04).
  rewrite <- E0' in B0, S01, S02, S03, S04.
  pose proof (nu_sbR r _ _ _ Hr ltac:(rewrite <- E0'; exact S01) ltac:(rewrite <- E0'; exact S02)) as N0.
  rewrite <- E0' in N0. pose proof (card_le2 (ea n) (ea (S n))) as K2. pose proof (card_le1 (ea (n + 2))) as K1.
  cbn [ftv_row frv_row ftv_typ frv_typ] in N0.
  assert (Hp0 : ea n `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) by (apply S03; cbn; fsetdec).
  assert (Ha0 : ea (S n) `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) by (apply S03; cbn; fsetdec).
  assert (Op1 : old (n + 3) (ea n)) by (apply old_ea; lia).
  assert (Oa1 : old (n + 3) (ea (S n))) by (apply old_ea; lia).
  assert (Na1 : ~ old n (ea (S n))) by (apply old_fresh; lia).
  assert (HXp : apT s0 P <> typ_Var (ea n)).
  { intros E. rewrite E0' in E. apply (proj2 (apT_sbR_shape _ _ P)) in E. subst P.
    exact (old_fresh n n (le_n n) (OT (ea n) (G1 (ea n) ltac:(cbn; fsetdec)))). }
  destruct (Base_apT _ _ _ _ _ P B0 G1 G2) as (AXp & SXp1 & SXp2).
  pose proof (vcall _ _ _ _ _ _ _ _ E1 HXp Op1 AXp) as Vp.
  pose proof (vcall_rowrd _ _ _ _ _ Vp) as RRp.
  destruct Vp as (Hlp & _ & _ & Typ & _ & VCp).
  destruct (OldS_img _ _ _ _ _ B0) as [O1T O1Q].
  destruct (VCp _ _ O1T O1Q Hp0 SXp1 SXp2) as (Bp & Cp & _).
  pose proof (AtomSetProperties.remove_cardinal_1 Hp0) as Rp.
  assert (Gp : Gd l (ea n) (ea (S n)) (ea (n + 2)) (apT s0 P)).
  { rewrite E0'. apply (proj1 (Gd_s0 l (ea n) (ea (S n)) (ea (n + 2)) r)).
    - intros Hi. exact (Na1 (OT _ (G1 _ Hi))).
    - intros Hi. exact (old_fresh n (n + 2) ltac:(lia) (OQ _ (G2 _ Hi))). }
  assert (Hne : ea n <> ea (S n)) by (intros E; apply ea_inj in E; lia).
  pose proof (pcall_fix l (ea n) (ea (S n)) (ea (n + 2)) f D0 (apT s0 P) (n + 3) sp D1 n2 E1 Gp Hne Oa1 Op1 AXp) as Fa.
  change (apT sp (typ_Var (ea (S n)))) with (sT sp (ea (S n))) in E2. rewrite Fa in E2.
  destruct (Base_apT _ _ _ _ _ T B0 G3 G4) as (_ & ST1 & ST2).
  destruct (Base_apT _ _ _ _ _ (apT s0 T) Bp ST1 ST2) as (AX' & SX1 & SX2).
  assert (HX' : apT sp (apT s0 T) <> typ_Var (ea (S n))).
  { destruct T as [ | | | | | A B | R | y | i | B | w A ]; try (apply apT_nonvar; intros z; rewrite E0'; apply apT_nonvar; intros z' E'; discriminate E').
    rewrite E0', apT_sbR_var. change (apT sp (typ_Var y)) with (sT sp y). intros E.
    assert (Oy : old n y) by (apply OT; apply G3; cbn; fsetdec).
    assert (Hyp : y <> ea n) by (intros ->; exact (old_fresh n n (le_n n) Oy)).
    destruct (Typ y (ea (S n)) Hyp E) as [E'|[E'|(m & Hm1 & _ & E')]].
    - subst y. exact (Na1 Oy).
    - apply ea_inj in E'. lia.
    - apply ea_inj in E'. lia. }
  assert (Oa2 : old n2 (ea (S n))) by (apply old_ea; lia).
  pose proof (vcall_nf _ _ _ _ _ _ _ _ E2 HX' Oa2 AX') as V1.
  pose proof (vcall_rowrd _ _ _ _ _ V1) as RR1.
  destruct V1 as (Hl1 & _ & _ & _ & _ & VC1).
  assert (Ha2 : ea (S n) `in` imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                      (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))).
  { apply imgT_iff. left. exists (ea (S n)). split; [ exact Ha0 | rewrite Fa; cbn; fsetdec ]. }
  destruct (OldS_img _ _ _ _ _ Bp) as [O2T O2Q].
  destruct (VC1 _ _ O2T O2Q Ha2 SX1 SX2) as (B1 & C1 & _).
  pose proof (AtomSetProperties.remove_cardinal_1 Ha2) as R1c.
  destruct (seq_count _ _ _ _ _ _ _ _ _ B0 Bp (fun y H => H) (fun y H => H) (fun y H => or_introl H) (fun y H => or_introl H))
    as (B01 & N01 & I01 & I01' & _).
  destruct (img_comp sp s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) as [Q1 Q2].
  destruct (seq_count _ _ _ _ _ _ _ _ _ B01 B1 I01 I01' ltac:(intros y Hy; left; apply Q1; exact Hy) ltac:(intros y Hy; left; apply Q2; exact Hy))
    as (B012 & N012 & I012 & I012' & _).
  destruct (sound_t_nf _ _ _ _ _ _ _ _ E2 Hd1 (EvT_ap _ _ Okp (EvT_ap _ _ Ok0 ET)) (EvT_ea (S n))) as (Ok1 & Hd2 & _).
  destruct (Base_apR3 _ _ _ _ _ _ _ _ _ (apR s0 R1') B0 Bp B1 ltac:(destruct (Base_apR _ _ _ _ _ R1' B0 G5 G6) as (_ & H & _); exact H)
              ltac:(destruct (Base_apR _ _ _ _ _ R1' B0 G5 G6) as (_ & _ & H); exact H)) as (AX1 & X11 & X12).
  assert (HR21 : ftv_row R2' [<=] imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros y Hy. apply HR1 in Hy. apply (proj1 (img_apR s0 R2)) in Hy. exact (proj1 (img_mono s0 _ _ _ _ G7 G8) y Hy). }
  assert (HR22 : frv_row R2' [<=] imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros y Hy. apply HR2 in Hy. apply (proj2 (img_apR s0 R2)) in Hy. exact (proj2 (img_mono s0 _ _ _ _ G7 G8) y Hy). }
  destruct (Base_apR3 _ _ _ _ _ _ _ _ _ R2' B0 Bp B1 HR21 HR22) as (AX2 & X21 & X22).
  unfold nu in *.
  assert (a1 : card (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) +
               card (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) <=
               card (ftv_row R1 `union` ftv_row R2) + card (frv_row R1 `union` frv_row R2) + 2) by lia.
  clear N0 K1 K2.
  assert (a2 : card (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))) +
               card (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))) + 1 <=
               card (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) +
               card (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))) by lia.
  clear Cp Rp.
  assert (a3 : card (imgT s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                              (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))) +
               card (imgR s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                              (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))) + 1 <=
               card (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))) +
               card (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))) by lia.
  clear C1 R1c.
  intros Dx.
  pose proof (proj2 (nf_ftv_sub Dx)) as N1. pose proof (proj2 (nf_frv_sub Dx)) as N2.
  assert (W1 : ftv_row (nfR Dx (apR s1 (apR sp (apR s0 R1')))) `union` ftv_row (nfR Dx (apR s1 (apR sp R2'))) [<=]
               imgT s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
    by (intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X11; apply N1; exact Hy | apply X21; apply N1; exact Hy ]).
  assert (W2 : frv_row (nfR Dx (apR s1 (apR sp (apR s0 R1')))) `union` frv_row (nfR Dx (apR s1 (apR sp R2'))) [<=]
               imgR s1 (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
    by (intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X12; apply N2; exact Hy | apply X22; apply N2; exact Hy ]).
  pose proof (AtomSetProperties.subset_cardinal W1) as c1. pose proof (AtomSetProperties.subset_cardinal W2) as c2.
  unfold nuR, nu. clear -a1 a2 a3 c1 c2. lia.
Qed.

(* A tail extended with fresh atoms, then an absence decision: the rewrite adds three atoms
   and removes the tail, the presence call removes one fresh atom and [bool_sub] the
   presence it decides absent. *)
Lemma atoms_AN : forall f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 p D1' r,
  row_head R1 = Some (l, P, T, R1') -> DOk D n -> EvR R1 -> EvR R2 -> atR n R1 -> atR n R2 ->
  rewrite_rowD l (side_av R1) D R1' R2 n = Some (P', T', R2', s0, D0, n1) ->
  unify_tD f D0 (apT s0 P) P' n1 = Some (sp, D1, n2) ->
  row_tail R2 = Some r ->
  s0 = sbR r (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
  P' = typ_Var (ea n) -> T' = typ_Var (ea (S n)) -> n1 = n + 3 ->
  ftv_row R2' [<=] ftv_row (apR s0 R2) -> frv_row R2' [<=] frv_row (apR s0 R2) ->
  absent_clash D1 n2 l (apT sp (apT s0 P)) (apT sp (apT s0 T)) (apT sp T') (apR sp (apR s0 R1')) (apR sp R2') = Some (p :: nil, D1') ->
  forall Dx, nuR (nfR Dx (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1')))) (nfR Dx (apR (bool_sub (p :: nil)) (apR sp R2'))) <= nuR R1 R2.
Proof.
  intros f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2 p D1' r Hh Hd ER1 ER2 AR1 AR2 E0 E1 Et E0' EP'' ET'' En HR1 HR2 Eac.
  assert (Cx : Ctx f D R1 R2 n l P T R1' P' T' R2' s0 D0 n1 sp D1 n2)
    by exact (conj (proj1 (unify_progress_aux f)) (conj (proj2 (unify_progress_aux f))
               (conj Hh (conj Hd (conj ER1 (conj ER2 (conj AR1 (conj AR2 (conj E0 E1))))))))).
  pose proof (ctx_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cx) as Fs. cbv zeta in Fs.
  destruct Fs as (OT & OQ & VT & VQ & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & EP & ET & ER1' & AP & AT & AR1' &
                  Ok0 & EP' & ET' & ER2' & Hd0 & Hl0 & Okp & Hd1 & Kp & Ftl & _).
  clear Cx. subst P' T' n1.
  assert (Hr : r `in` frv_row R1 `union` frv_row R2) by (apply G8; exact (row_tail_frv R2 r Et)).
  assert (Fr1 : forall y, y `in` ftv_row (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
                 ~ old n y /\ old (n + 3) y).
  { intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
      try (apply AtomSetFacts.singleton_iff in Hy; subst y); try fsetdec;
      (split; [ apply old_fresh | apply old_ea ]; lia). }
  assert (Fr2 : forall y, y `in` frv_row (row_Maybe l (typ_Var (ea n)) (typ_Var (ea (S n))) (row_Var (ea (n + 2)))) ->
                 ~ old n y /\ old (n + 3) y).
  { intros y Hy. cbn in Hy. apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ fsetdec | apply AtomSetFacts.union_iff in Hy as [Hy|Hy] ];
      try fsetdec. apply AtomSetFacts.singleton_iff in Hy; subst y. split; [ apply old_fresh | apply old_ea ]; lia. }
  destruct (Base_sbR n (n + 3) r _ _ _ ltac:(lia) OT OQ Hr Fr1 Fr2) as (B0 & S01 & S02 & S03 & S04).
  rewrite <- E0' in B0, S01, S02, S03, S04.
  pose proof (nu_sbR r _ _ _ Hr ltac:(rewrite <- E0'; exact S01) ltac:(rewrite <- E0'; exact S02)) as N0.
  rewrite <- E0' in N0. pose proof (card_le2 (ea n) (ea (S n))) as K2. pose proof (card_le1 (ea (n + 2))) as K1.
  cbn [ftv_row frv_row ftv_typ frv_typ] in N0.
  assert (Hp0 : ea n `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) by (apply S03; cbn; fsetdec).
  assert (Ha0 : ea (S n) `in` imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) by (apply S03; cbn; fsetdec).
  assert (Op1 : old (n + 3) (ea n)) by (apply old_ea; lia).
  assert (Oa1 : old (n + 3) (ea (S n))) by (apply old_ea; lia).
  assert (Na1 : ~ old n (ea (S n))) by (apply old_fresh; lia).
  assert (HXp : apT s0 P <> typ_Var (ea n)).
  { intros E. rewrite E0' in E. apply (proj2 (apT_sbR_shape _ _ P)) in E. subst P.
    exact (old_fresh n n (le_n n) (OT (ea n) (G1 (ea n) ltac:(cbn; fsetdec)))). }
  destruct (Base_apT _ _ _ _ _ P B0 G1 G2) as (AXp & SXp1 & SXp2).
  pose proof (vcall _ _ _ _ _ _ _ _ E1 HXp Op1 AXp) as Vp.
  pose proof (vcall_rowrd _ _ _ _ _ Vp) as RRp.
  destruct Vp as (Hlp & _ & _ & Typ & _ & VCp).
  destruct (OldS_img _ _ _ _ _ B0) as [O1T O1Q].
  destruct (VCp _ _ O1T O1Q Hp0 SXp1 SXp2) as (Bp & Cp & _).
  pose proof (AtomSetProperties.remove_cardinal_1 Hp0) as Rp.
  assert (Gp : Gd l (ea n) (ea (S n)) (ea (n + 2)) (apT s0 P)).
  { rewrite E0'. apply (proj1 (Gd_s0 l (ea n) (ea (S n)) (ea (n + 2)) r)).
    - intros Hi. exact (Na1 (OT _ (G1 _ Hi))).
    - intros Hi. exact (old_fresh n (n + 2) ltac:(lia) (OQ _ (G2 _ Hi))). }
  assert (Hne : ea n <> ea (S n)) by (intros E; apply ea_inj in E; lia).
  pose proof (pcall_fix l (ea n) (ea (S n)) (ea (n + 2)) f D0 (apT s0 P) (n + 3) sp D1 n2 E1 Gp Hne Oa1 Op1 AXp) as Fa.
  pose proof (absent_clash_var _ _ _ _ _ _ _ _ _ _ Eac) as Hp.
  destruct (absent_clash_inv _ _ _ _ _ _ _ _ _ _ Eac) as (_ & ED1' & _).
  destruct (Base_apT _ _ _ _ _ (apT s0 P) Bp SXp1 SXp2) as (_ & SP1 & _).
  assert (Hpi : p `in` imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
    by (apply SP1; rewrite Hp; cbn; fsetdec).
  destruct (OldS_img _ _ _ _ _ Bp) as [O2T O2Q].
  pose proof (Prog_bs n2 (p :: nil) _ _ (fun x Hx => match Hx with or_introl E => eq_ind p (fun z => z `in` _) Hpi x E | or_intror F => False_ind _ F end) O2T O2Q) as Pb.
  destruct Pb as [B1 [Cb Cbe]].
  assert (Lb : nu (imgT (bool_sub (p :: nil)) (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                         (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
                  (imgR (bool_sub (p :: nil)) (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                         (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))) <
             nu (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                                (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))).
  { match goal with |- ?a < ?b => destruct (Nat.eq_dec a b) as [Eq|Ne] end; [ exfalso | clear -Cb Ne; lia ].
    destruct (Cbe Eq) as (Rv & _). destruct (Rv p Hpi) as (y & Ey). rewrite (bool_sub_in (p :: nil) p (or_introl eq_refl)) in Ey. discriminate Ey. }
  assert (Hev : ev p) by (destruct (EvT_ap _ _ Okp (EvT_ap _ _ Ok0 EP)) as [H _]; rewrite Hp in H; apply H; cbn; fsetdec).
  assert (Okb : OkS (bool_sub (p :: nil))) by exact (OkS_comp _ _ OkS_id (OkS_sbT p typ_Bool Hev EvT_Bool I)).
  destruct (seq_count _ _ _ _ _ _ _ _ _ B0 Bp (fun y H => H) (fun y H => H) (fun y H => or_introl H) (fun y H => or_introl H))
    as (B01 & N01 & I01 & I01' & _).
  destruct (img_comp sp s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)) as [Q1 Q2].
  destruct (seq_count _ _ _ _ _ _ _ _ _ B01 B1 I01 I01' ltac:(intros y Hy; left; apply Q1; exact Hy) ltac:(intros y Hy; left; apply Q2; exact Hy))
    as (B012 & N012 & I012 & I012' & _).
  destruct (Base_apR3 _ _ _ _ _ _ _ _ _ (apR s0 R1') B0 Bp B1 ltac:(destruct (Base_apR _ _ _ _ _ R1' B0 G5 G6) as (_ & H & _); exact H)
              ltac:(destruct (Base_apR _ _ _ _ _ R1' B0 G5 G6) as (_ & _ & H); exact H)) as (AX1 & X11 & X12).
  assert (HR21 : ftv_row R2' [<=] imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros y Hy. apply HR1 in Hy. apply (proj1 (img_apR s0 R2)) in Hy. exact (proj1 (img_mono s0 _ _ _ _ G7 G8) y Hy). }
  assert (HR22 : frv_row R2' [<=] imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)).
  { intros y Hy. apply HR2 in Hy. apply (proj2 (img_apR s0 R2)) in Hy. exact (proj2 (img_mono s0 _ _ _ _ G7 G8) y Hy). }
  destruct (Base_apR3 _ _ _ _ _ _ _ _ _ R2' B0 Bp B1 HR21 HR22) as (AX2 & X21 & X22).
  intros Dx.
  pose proof (proj2 (nf_ftv_sub Dx)) as N1. pose proof (proj2 (nf_frv_sub Dx)) as N2.
  assert (W1 : ftv_row (nfR Dx (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1')))) `union` ftv_row (nfR Dx (apR (bool_sub (p :: nil)) (apR sp R2'))) [<=]
               imgT (bool_sub (p :: nil)) (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
    by (intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X11; apply N1; exact Hy | apply X21; apply N1; exact Hy ]).
  assert (W2 : frv_row (nfR Dx (apR (bool_sub (p :: nil)) (apR sp (apR s0 R1')))) `union` frv_row (nfR Dx (apR (bool_sub (p :: nil)) (apR sp R2'))) [<=]
               imgR (bool_sub (p :: nil)) (imgT sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2)))
                       (imgR sp (imgT s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))
                               (imgR s0 (ftv_row R1 `union` ftv_row R2) (frv_row R1 `union` frv_row R2))))
    by (intros y Hy; apply AtomSetFacts.union_iff in Hy as [Hy|Hy]; [ apply X12; apply N2; exact Hy | apply X22; apply N2; exact Hy ]).
  pose proof (AtomSetProperties.subset_cardinal W1) as c1. pose proof (AtomSetProperties.subset_cardinal W2) as c2.
  unfold nuR, nu in *. clear -N0 K1 K2 Cp Rp Lb c1 c2. lia.
Qed.

