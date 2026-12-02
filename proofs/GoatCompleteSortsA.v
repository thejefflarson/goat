(* The narrow sort conditions of the absent-entry line (GoatCompleteBindA.v,
   GoatCompleteArmA.v).  The statement-A chain asks only [DrowW] of the environment
   (GoatCompleteRfRows.v): an atom of sort [Numeric] or [Quot] may be sent to a record.
   The absent-entry predicates [af] and [OccT] read the field condition at [Eq] at most,
   so that line keeps the earlier conditions under their own names: every row sort is
   [Any] or [Eq] ([DrowA]), no row variable has an [NQ] sort ([NRA]), and no [NQ] atom is
   sent to a record ([NNA]).

   Axiom- and admit-free. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatInferSort.
Require Import Goat.GoatInferUnify.
Require Import Goat.GoatCompleteSorts.
Require Import Goat.GoatCompleteBind.
Require Import Goat.GoatCompleteRfRows.
Require Import Stdlib.Arith.Arith.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.Lists.List.
Import ListNotations.

(* The row kinds keep their lacks sets and their sorts are [Any] or [Eq]: a row
   variable's sort is pushed onto the presence variables of the rows it is bound to,
   and a presence variable's image [Unit] satisfies exactly these two sorts.  This is
   the Numeric presence hypothesis, on the rows: a row of sort [Numeric] or [Literal]
   is not in the fragment. *)
Definition DrowA (D : denv) : Prop :=
  forall r, rk_sort (drk D r) = k_Any \/ rk_sort (drk D r) = k_Eq.

(* The sorts whose variables [NNA] keeps off records. *)

(* A type variable of sort [Numeric] or [Quot] is not sent to a record.  A record is
   [Numeric] or [Quot] only through its fields, and the presence variables of its
   entries would be pushed to that sort by [bind_prop], where [Unit] does not satisfy
   it.  Record division, which [/] allows on records, is outside the fragment: a
   [Quot] atom is never sent to a record. *)
Definition NNA (D : denv) (S : sub) : Prop :=
  forall y, NQ (D y) -> forall R, sT S y <> typ_Record R.

(* What the sorts of the environment ask of a substitution, beyond [KR]. *)
Definition DsrtA (D : denv) (S : sub) : Prop := DrowA D /\ NNA D S.

Lemma DrowA_rupd : forall D a K, DrowA D -> (rk_sort K = k_Any \/ rk_sort K = k_Eq) -> DrowA (rupd D a K).
Proof.
  intros D a K Hr Hk q. cbn [rupd drk]. destruct (Atom.eq_dec q a); [ exact Hk | apply Hr ].
Qed.

Lemma DrowA_join : forall D r q, DrowA D ->
  rk_sort (rk_join (drk D r) (drk D q)) = k_Any \/ rk_sort (rk_join (drk D r) (drk D q)) = k_Eq.
Proof.
  intros D r q Hr. unfold rk_join. cbn [rk_sort].
  destruct (finer_b (rk_sort (drk D r)) (rk_sort (drk D q))); apply Hr.
Qed.


Definition NRA (D : denv) : Prop := forall r, ~ NQ (rk_sort (drk D r)).


Lemma DrowA_split : forall D, DrowA D <-> DrowW D /\ NRA D.
Proof.
  intros D. split.
  - intros H. split; intros r; specialize (H r).
    + destruct H as [E|E]; rewrite E; [ left | right; left ]; reflexivity.
    + destruct H as [E|E]; rewrite E; intros [F|F]; discriminate F.
  - intros [Hw Hn] r. destruct (Hw r) as [E|[E|E]]; [ left; exact E | right; exact E | ].
    exfalso. exact (Hn r E).
Qed.


Lemma NRA_rupd : forall D a K, NRA D -> ~ NQ (rk_sort K) -> NRA (rupd D a K).
Proof.
  intros D a K Hr Hk q. cbn [rupd drk]. destruct (Atom.eq_dec q a); [ exact Hk | apply Hr ].
Qed.


Lemma NRA_join : forall D r q, NRA D -> ~ NQ (rk_sort (rk_join (drk D r) (drk D q))).
Proof.
  intros D r q Hr. unfold rk_join. cbn [rk_sort].
  destruct (finer_b (rk_sort (drk D r)) (rk_sort (drk D q))); apply Hr.
Qed.


Lemma push_sort_sortsA : forall l D k n sp D' n',
  push_sort D k l n = (sp, D', n') -> forall y, D' y = D y \/ D' y = k.
Proof.
  induction l as [|b l IH]; intros D k n sp D' n' H y; cbn [push_sort] in H.
  - inversion H; subst. left. reflexivity.
  - destruct (finer_b (D b) k).
    + exact (IH _ _ _ _ _ _ H y).
    + destruct (finer_b k (D b));
        [ | destruct (push_sort D k l n) as [[s1 D1] n1] eqn:E1; inversion H; subst; exact (IH _ _ _ _ _ _ E1 y) ].
      destruct (push_sort (upd D (ea n) k) k l (S n)) as [[s1 D1] n1] eqn:E.
      inversion H; subst.
      destruct (IH _ _ _ _ _ _ E y) as [Hy|Hy]; [ | right; exact Hy ].
      rewrite Hy. cbn [upd dsort]. destruct (Atom.eq_dec y (ea n)); [ right; reflexivity | left; reflexivity ].
Qed.

Lemma push_sort_drowA : forall l D k n sp D' n',
  push_sort D k l n = (sp, D', n') -> DrowA D -> (k = k_Any \/ k = k_Eq) -> DrowA D'.
Proof.
  intros l D k n sp D' n' H Hd Hk r. rewrite (push_sort_drk _ _ _ _ _ _ _ H). exact (Hd r).
Qed.

Lemma push_sort_r_drowA : forall l D k n sr D' n',
  push_sort_r D k l n = (sr, D', n') -> DrowA D -> (k = k_Any \/ k = k_Eq) -> DrowA D'.
Proof.
  induction l as [|b l IH]; intros D k n sr D' n' H Hd Hk; cbn [push_sort_r] in H.
  - inversion H; subst. exact Hd.
  - destruct (finer_b (rk_sort (drk D b)) k).
    + exact (IH _ _ _ _ _ _ H Hd Hk).
    + destruct (finer_b k (rk_sort (drk D b))); [ | exact (IH _ _ _ _ _ _ H Hd Hk) ].
      destruct (push_sort_r (rupd D (ea n) (RK k (rk_lacks (drk D b)))) k l (S n))
        as [[s1 D1] n1] eqn:E.
      inversion H; subst. exact (IH _ _ _ _ _ _ E (DrowA_rupd D (ea n) (RK k (rk_lacks (drk D b))) Hd Hk) Hk).
Qed.


Lemma push_sort_r_NRA : forall l D k n sr D' n',
  push_sort_r D k l n = (sr, D', n') -> NRA D -> ~ NQ k -> NRA D'.
Proof.
  induction l as [|b l IH]; intros D k n sr D' n' H Hd Hk; cbn [push_sort_r] in H.
  - inversion H; subst. exact Hd.
  - destruct (finer_b (rk_sort (drk D b)) k).
    + exact (IH _ _ _ _ _ _ H Hd Hk).
    + destruct (finer_b k (rk_sort (drk D b))); [ | exact (IH _ _ _ _ _ _ H Hd Hk) ].
      destruct (push_sort_r (rupd D (ea n) (RK k (rk_lacks (drk D b)))) k l (S n))
        as [[s1 D1] n1] eqn:E.
      inversion H; subst.
      exact (IH _ _ _ _ _ _ E (NRA_rupd D (ea n) (RK k (rk_lacks (drk D b))) Hd Hk) Hk).
Qed.


(* [push_sort] leaves a variable whose sort is already as fine as [k] where it is, and
   changes a sort only to [k]. *)
Lemma push_sort_keepsA : forall l D k n sp D' n',
  push_sort D k l n = (sp, D', n') -> forall x, finer_b (D x) k = true -> old n x -> sT sp x = typ_Var x.
Proof.
  induction l as [|b l IH]; intros D k n sp D' n' H x Hf Hx; cbn [push_sort] in H.
  - inversion H; subst. reflexivity.
  - destruct (finer_b (D b) k) eqn:Efb.
    + exact (IH _ _ _ _ _ _ H x Hf Hx).
    + destruct (finer_b k (D b));
        [ | destruct (push_sort D k l n) as [[s1 D1] n1] eqn:E1; inversion H; subst;
            change (apT s1 (sT (sbT b typ_Float) x) = typ_Var x); cbn [sT sbT];
            destruct (Atom.eq_dec x b) as [->|Hne];
            [ rewrite Efb in Hf; discriminate Hf | exact (IH _ _ _ _ _ _ E1 x Hf Hx) ] ].
      destruct (push_sort (upd D (ea n) k) k l (S n)) as [[s1 D1] n1] eqn:E.
      inversion H; subst.
      change (apT s1 (sT (sbT b (typ_Var (ea n))) x) = typ_Var x).
      cbn [sT sbT]. destruct (Atom.eq_dec x b) as [->|Hne].
      * rewrite Efb in Hf. discriminate Hf.
      * change (sT s1 x = typ_Var x). apply (IH _ _ _ _ _ _ E x).
        -- cbn [upd dsort]. destruct (Atom.eq_dec x (ea n)) as [E2|_]; [ exfalso; exact (Hx n (le_n n) E2) | exact Hf ].
        -- intros m Hm. apply Hx. lia.
Qed.

Lemma nq_oldA : forall D n y, DOk D n -> NQ (D y) -> old n y.
Proof.
  intros D n y Hd Hy m Hm E. subst y. rewrite (DOk_ea D n m Hd Hm) in Hy.
  destruct Hy as [Hy|Hy]; discriminate Hy.
Qed.

(* A record stays a record up to conversion, so a substitution that sends no variable
   of a sort to a record keeps to it across [teq]. *)
Lemma teq_not_recordA : forall X Y, teq X Y -> (forall R, X <> typ_Record R) -> forall R, Y <> typ_Record R.
Proof.
  intros X Y H HX R EY. pose proof (teq_thead _ _ H) as Hh. subst Y.
  destruct X; simpl in Hh; try discriminate Hh. exact (HX _ eq_refl).
Qed.


Lemma DsrtA_DrowW : forall D S, DsrtA D S -> DrowW D.
Proof. intros D S [H _]. exact (proj1 (proj1 (DrowA_split D) H)). Qed.
