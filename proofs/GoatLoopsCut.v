(* Walks through the program's equality, and the occurrences a walk can
   follow (docs/design/phase7-proof-plan.md, 7.8bf, slice S4).  The cut
   premise of a bind is read off them in GoatLoopsSim.v.

   [occ_g]/[rocc_g] are the occurrences of a variable that a walk can reach:
   through arrows, a group's arguments, and entries not already absent.
   [occ_any]/[rocc_any] agree with them except inside a recursive type, where
   the bound variable must not occur ([gok]/[rgokT]). *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatRows.
Require Import Goat.GoatDefs.
Require Import Goat.GoatConv.
Require Import Goat.GoatInfer.
Require Import Goat.GoatLoops.
Require Import Goat.GoatLoopFree.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Relations.Relation_Operators.

Section Walk.

Variable E : geqs.

Local Notation sim := (gsimT (ax_live E)).
Local Notation simR := (gsimR (ax_live E)).
Local Notation step := (gstep (ax_live E)).

Lemma step_l : forall T T' S, step T S -> sim T T' -> step T' S.
Proof.
  intros T T' S H Ht. apply sT_sym in Ht. destruct H.
  - eapply st_arrow_l; [ eapply sT_trans; eassumption | eassumption ].
  - eapply st_arrow_r; [ eapply sT_trans; eassumption | eassumption ].
  - eapply st_grp; [ eapply sT_trans; eassumption | eassumption ].
  - eapply st_fld; [ eapply sT_trans; eassumption | eassumption | eassumption ].
Qed.

Lemma step_r : forall T S S', step T S -> sim S S' -> step T S'.
Proof.
  intros T S S' H Hs. apply sT_sym in Hs. destruct H.
  - eapply st_arrow_l; [ eassumption | eapply sT_trans; eassumption ].
  - eapply st_arrow_r; [ eassumption | eapply sT_trans; eassumption ].
  - eapply st_grp; [ eassumption | eapply sT_trans; eassumption ].
  - eapply st_fld; [ eassumption | eapply sT_trans; eassumption | eassumption ].
Qed.

Lemma walk_l : forall T S, clos_trans _ step T S -> forall T', sim T T' -> clos_trans _ step T' S.
Proof.
  intros T S H. induction H as [x y Hs | x y z _ IH1 H2 _]; intros T' Ht.
  - apply t_step. exact (step_l _ _ _ Hs Ht).
  - eapply t_trans; [ exact (IH1 T' Ht) | eassumption ].
Qed.

Lemma walk_r : forall T S, clos_trans _ step T S -> forall S', sim S S' -> clos_trans _ step T S'.
Proof.
  intros T S H. induction H as [x y Hs | x y z H1 _ _ IH2]; intros S' Hs'.
  - apply t_step. exact (step_r _ _ _ Hs Hs').
  - eapply t_trans; [ eassumption | exact (IH2 S' Hs') ].
Qed.

Lemma rt_t : forall A B C, clos_refl_trans _ step A B -> clos_trans _ step B C -> clos_trans _ step A C.
Proof.
  intros A B C H. induction H as [x y Hs | x | x y z _ IH1 _ IH2]; intros Hbc.
  - eapply t_trans; [ apply t_step; exact Hs | exact Hbc ].
  - exact Hbc.
  - exact (IH1 (IH2 Hbc)).
Qed.

Lemma t_rt : forall A B C, clos_trans _ step A B -> clos_refl_trans _ step B C -> clos_trans _ step A C.
Proof.
  intros A B C Hab H. revert A Hab. induction H as [x y Hs | x | x y z _ IH1 _ IH2]; intros A Hab.
  - eapply t_trans; [ exact Hab | apply t_step; exact Hs ].
  - exact Hab.
  - exact (IH2 _ (IH1 _ Hab)).
Qed.

Lemma t_rt0 : forall A B, clos_trans _ step A B -> clos_refl_trans _ step A B.
Proof.
  intros A B H. induction H as [x y Hs | x y z _ IH1 _ IH2].
  - apply rt_step. exact Hs.
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

(* An occurrence the walk can follow: [occ_any] that also enters a group's
   arguments the same way. *)
Fixpoint occ_g (a : atom) (T : typ) : bool :=
  match T with
  | typ_Arrow A B => occ_g a A || occ_g a B
  | typ_Record R => occ_g_row a R
  | typ_Var b => if Atom.eq_dec a b then true else false
  | typ_Grp _ A => occ_g a A
  | _ => false
  end
with occ_g_row (a : atom) (R : row) : bool :=
  match R with
  | row_Ext _ T R' => occ_g a T || occ_g_row a R'
  | row_Maybe _ P T R' => (negb (is_abs P) && occ_g a T) || occ_g_row a R'
  | _ => false
  end.

(* [occ_any] stops at [Mu] (any free occurrence counts); there the bound
   variable must not occur. *)
Fixpoint gok (a : atom) (T : typ) : Prop :=
  match T with
  | typ_Arrow A B => gok a A /\ gok a B
  | typ_Record R => rgok a R
  | typ_Grp _ A => gok a A
  | typ_Mu _ => AtomSetImpl.mem a (ftv_typ T) = false
  | _ => True
  end
with rgok (a : atom) (R : row) : Prop :=
  match R with
  | row_Ext _ T R' => gok a T /\ rgok a R'
  | row_Maybe _ _ T R' => gok a T /\ rgok a R'
  | _ => True
  end.

Lemma occ_any_g : forall a,
  (forall T, occ_any a T = true -> gok a T -> occ_g a T = true) /\
  (forall R, occ_any_row a R = true -> rgok a R -> occ_g_row a R = true).
Proof.
  intros a. apply typ_row_mutind; cbn [occ_any occ_any_row occ_g occ_g_row gok rgok];
    try (intros; exfalso; match goal with H : AtomSetImpl.mem _ _ = true |- _ =>
                            apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec end).
  - intros A IHA B IHB H [GA GB]. apply Bool.orb_true_iff in H as [H|H].
    + rewrite (IHA H GA). reflexivity.
    + rewrite (IHB H GB). apply Bool.orb_true_r.
  - intros R IH H G. exact (IH H G).
  - intros x H _. apply AtomSetFacts.mem_iff in H. cbn in H. apply AtomSetFacts.singleton_iff in H.
    subst x. destruct (Atom.eq_dec a a) as [_|n]; [ reflexivity | contradiction ].
  - intros B _ H G. rewrite H in G. discriminate G.
  - intros w A IH H G. exact (IH H G).
  - intros H _. discriminate H.
  - intros r H _. discriminate H.
  - intros l T IHT R IHR H [GT GR]. apply Bool.orb_true_iff in H as [H|H].
    + rewrite (IHT H GT). reflexivity.
    + rewrite (IHR H GR). apply Bool.orb_true_r.
  - intros l P _ T IHT R IHR H [GT GR]. apply Bool.orb_true_iff in H as [H|H].
    + apply Bool.andb_true_iff in H as [Hn H]. rewrite Hn, (IHT H GT). reflexivity.
    + rewrite (IHR H GR). apply Bool.orb_true_r.
Qed.

Fixpoint rocc_g (r : atom) (T : typ) : bool :=
  match T with
  | typ_Arrow A B => rocc_g r A || rocc_g r B
  | typ_Record R => rocc_g_row r R
  | typ_Grp _ A => rocc_g r A
  | _ => false
  end
with rocc_g_row (r : atom) (R : row) : bool :=
  match R with
  | row_Var q => if Atom.eq_dec r q then true else false
  | row_Ext _ T R' => rocc_g r T || rocc_g_row r R'
  | row_Maybe _ P T R' => (negb (is_abs P) && rocc_g r T) || rocc_g_row r R'
  | _ => false
  end.

Fixpoint rgokT (r : atom) (T : typ) : Prop :=
  match T with
  | typ_Arrow A B => rgokT r A /\ rgokT r B
  | typ_Record R => rgokR r R
  | typ_Grp _ A => AtomSetImpl.mem r (frv_typ A) = true -> rocc_g r A = true
  | typ_Mu _ => AtomSetImpl.mem r (frv_typ T) = false
  | _ => True
  end
with rgokR (r : atom) (R : row) : Prop :=
  match R with
  | row_Ext _ T R' => rgokT r T /\ rgokR r R'
  | row_Maybe _ _ T R' => rgokT r T /\ rgokR r R'
  | _ => True
  end.

Lemma rocc_any_g : forall r,
  (forall T, rocc_any r T = true -> rgokT r T -> rocc_g r T = true) /\
  (forall R, rocc_any_row r R = true -> rgokR r R -> rocc_g_row r R = true).
Proof.
  intros r. apply typ_row_mutind; cbn [rocc_any rocc_any_row rocc_g rocc_g_row rgokT rgokR];
    try (intros; exfalso; match goal with H : AtomSetImpl.mem _ _ = true |- _ =>
                            apply AtomSetFacts.mem_iff in H; cbn in H; fsetdec end).
  - intros A IHA B IHB H [GA GB]. apply Bool.orb_true_iff in H as [H|H].
    + rewrite (IHA H GA). reflexivity.
    + rewrite (IHB H GB). apply Bool.orb_true_r.
  - intros R IH H G. exact (IH H G).
  - intros B _ H G. rewrite H in G. discriminate G.
  - intros w A _ H G. exact (G H).
  - intros H _. discriminate H.
  - intros q H _. apply AtomSetFacts.mem_iff in H. cbn in H. apply AtomSetFacts.singleton_iff in H.
    subst q. destruct (Atom.eq_dec r r) as [_|n]; [ reflexivity | contradiction ].
  - intros l T IHT R IHR H [GT GR]. apply Bool.orb_true_iff in H as [H|H].
    + rewrite (IHT H GT). reflexivity.
    + rewrite (IHR H GR). apply Bool.orb_true_r.
  - intros l P _ T IHT R IHR H [GT GR]. apply Bool.orb_true_iff in H as [H|H].
    + apply Bool.andb_true_iff in H as [Hn H]. rewrite Hn, (IHT H GT). reflexivity.
    + rewrite (IHR H GR). apply Bool.orb_true_r.
Qed.

End Walk.
