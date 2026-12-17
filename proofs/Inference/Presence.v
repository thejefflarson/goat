(* A sort reaches the fields of a record and never its presences.

   A [Numeric] variable bound to a record with the entry [l ^ p : T] pushes its
   sort onto the variables of [T] and leaves the presence variable [p] as it is,
   so [p] can still be bound to [Unit] later.  The calculus asks the same:
   [rsat] of an entry reads its field and never its presence.  In goat source,
   the case is a function that adds a record to itself and also reads a field:
   [program(p) do p + p; p.x; ... done].  Evaluating [bind_prop0] on it is not
   possible here (atoms are opaque), so the statements are about the list of
   variables [bind_prop0] pushes the sort onto. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Defs.
Require Import Goat.Inference.Infer.
Require Import Goat.Inference.Substitutions.
Require Import Goat.Inference.UnifySound.
Require Import Goat.Completeness.Unifier.BindProp.
Require Import Stdlib.Lists.List.

Lemma presence_not_live : forall l P T R,
  is_abs P = false ->
  ftv_live (typ_Record (row_Maybe l P T R)) = ftv_live T `union` ftv_live_row R.
Proof. intros l P T R H. cbn [ftv_live ftv_live_row]. rewrite H. reflexivity. Qed.

Lemma push_sort_leaves_presence : forall l v T R D k n s D' n',
  (forall b, b `in` ftv_typ (typ_Record (row_Maybe l (typ_Var v) T R)) -> ev b) ->
  v `notin` ftv_live T -> v `notin` ftv_live_row R ->
  push_sort D k (AtomSetImpl.elements (ftv_live (typ_Record (row_Maybe l (typ_Var v) T R)))) n
    = (s, D', n') ->
  sT s v = typ_Var v.
Proof.
  intros l v T R D k n s D' n' Hev Hvt Hvr E.
  rewrite (presence_not_live l (typ_Var v) T R eq_refl) in E.
  assert (Hev' : forall b, In b (AtomSetImpl.elements (ftv_live T `union` ftv_live_row R)) -> ev b).
  { intros b Hb. apply Hev. apply in_elts in Hb.
    cbn [ftv_typ ftv_row]. apply AtomSetFacts.union_iff in Hb as [Hb|Hb].
    - apply AtomSetFacts.union_iff. right. apply AtomSetFacts.union_iff. left.
      exact (ftv_live_sub T b Hb).
    - apply AtomSetFacts.union_iff. right. apply AtomSetFacts.union_iff. right.
      exact (ftv_live_row_sub R b Hb). }
  destruct (push_sort_good _ _ _ _ _ _ _ E Hev') as (_ & _ & Hfix & _).
  apply Hfix. intros Hin. apply in_elts in Hin. apply AtomSetFacts.union_iff in Hin as [Hin|Hin];
    [ exact (Hvt Hin) | exact (Hvr Hin) ].
Qed.
