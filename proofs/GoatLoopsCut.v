(* The cut premise of a bind read off the program's loops
   (docs/design/phase7-proof-plan.md, 7.8bf (2) "Strong enough", slice S4).

   A provenance map sends W's type atoms to generator terms ([ht]) and its row
   atoms to generator rows ([hr]); [hT]/[hR] read a whole type through it.  At
   a bind [a := T] whose two sides the program's equations make equal
   ([gsim E (ht a) (hT T)], invariant (H1)), each presence [p] that the bind
   cuts ([occ_pres a T]) sits on an entry whose field reaches [a] again, so
   under the map the entry's field returns to itself through [gstep]s: a
   loop.  If the entry's presence and field are those of a live held triple
   and W's choice for [p] is the derivation's at that triple ([EntProv],
   invariant (H2) with the entry's provenance), [CutLoops] makes [p] [Bool],
   which is the premise of [pkg_bind_propE2].

   The walk needs four facts about the bound type that are invariants of the
   types W holds, not consequences of (H1)/(H2): no presence on the way is
   [Bool] in the program's equality ([pok]), required entries are not
   ([Hub]), no label repeats in a row ([ndT], so the entry is the one the row
   reading [gfld R l] finds), and the bound atom does not occur inside a
   recursive type ([gok]). *)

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

Section Prov.

Variable E : geqs.
Variable ht : atom -> gty.
Variable hr : atom -> grow.

Local Notation sim := (gsimT (ax_live E)).
Local Notation simR := (gsimR (ax_live E)).
Local Notation step := (gstep (ax_live E)).

Fixpoint hT (T : typ) : gty :=
  match T with
  | typ_Int => gt_Int
  | typ_Float => gt_Float
  | typ_Bool => gt_Bool
  | typ_Unit => gt_Unit
  | typ_String => gt_String
  | typ_Arrow A B => gt_Arrow (hT A) (hT B)
  | typ_Record R => gt_Record (hR R)
  | typ_Var a => ht a
  | typ_Grp w A => gt_Grp w (hT A)
  | typ_Bvar _ | typ_Mu _ => gt_Unit
  end
with hR (R : row) : grow :=
  match R with
  | row_Empty => gw_Empty
  | row_Var r => hr r
  | row_Ext l T R' => gw_Ext l (hT T) (hR R')
  | row_Maybe l P T R' => gw_Maybe l (hT P) (hT T) (hR R')
  end.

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

(* The first entry of [R] for label [l] has presence [P] and field [F]; a
   required entry reads presence [Unit]. *)
Inductive rent (l : label) : typ -> typ -> row -> Prop :=
  | re_ext : forall T R, rent l typ_Unit T (row_Ext l T R)
  | re_maybe : forall P T R, rent l P T (row_Maybe l P T R)
  | re_ext_o : forall l' P F T R, l <> l' -> rent l P F R -> rent l P F (row_Ext l' T R)
  | re_maybe_o : forall l' P F P' T R, l <> l' -> rent l P F R -> rent l P F (row_Maybe l' P' T R).

Lemma rent_sim : forall l P F R, rent l P F R -> sim (gfld (hR R) l) (hT F) /\ sim (gpres (hR R) l) (hT P).
Proof.
  intros l P F R H. induction H as [T R | P T R | l' P F T R Hne _ [IH1 IH2] | l' P F P' T R Hne _ [IH1 IH2]];
    cbn [hR hT].
  - exact (conj (sT_fld_ext _ l (hT T) (hR R)) (sT_pres_ext _ l (hT T) (hR R))).
  - exact (conj (sT_fld_maybe _ l (hT P) (hT T) (hR R)) (sT_pres_maybe _ l (hT P) (hT T) (hR R))).
  - exact (conj (sT_trans _ _ _ _ (sT_fld_ext_o _ l l' (hT T) (hR R) Hne) IH1)
                (sT_trans _ _ _ _ (sT_pres_ext_o _ l l' (hT T) (hR R) Hne) IH2)).
  - exact (conj (sT_trans _ _ _ _ (sT_fld_maybe_o _ l l' (hT P') (hT T) (hR R) Hne) IH1)
                (sT_trans _ _ _ _ (sT_pres_maybe_o _ l l' (hT P') (hT T) (hR R) Hne) IH2)).
Qed.

Lemma rent_step : forall l P F R, rent l P F R -> ~ sim (hT P) gt_Bool ->
  step (gt_Record (hR R)) (hT F).
Proof.
  intros l P F R H Hp. destruct (rent_sim l P F R H) as [Hf Hpr].
  refine (st_fld _ _ _ (hR R) l (sT_refl _ _) (sT_sym _ _ _ Hf) _).
  intros Hb. exact (Hp (sT_trans _ _ _ _ (sT_sym _ _ _ Hpr) Hb)).
Qed.

Fixpoint rshows (l : label) (R : row) : bool :=
  match R with
  | row_Ext l' _ R' | row_Maybe l' _ _ R' => Nat.eqb l l' || rshows l R'
  | _ => false
  end.

Lemma rent_shows : forall l P F R, rent l P F R -> rshows l R = true.
Proof.
  intros l P F R H. induction H; cbn [rshows]; rewrite ?Nat.eqb_refl, ?IHrent;
    first [ reflexivity | apply Bool.orb_true_r ].
Qed.

Lemma rent_ne : forall l l' P F R, rent l P F R -> rshows l' R = false -> l <> l'.
Proof.
  intros l l' P F R H Hs Heq. subst l'. rewrite (rent_shows _ _ _ _ H) in Hs. discriminate Hs.
Qed.

(* No label repeats in a row. *)
Fixpoint ndT (T : typ) : Prop :=
  match T with
  | typ_Arrow A B => ndT A /\ ndT B
  | typ_Record R => ndR R
  | typ_Grp _ A => ndT A
  | _ => True
  end
with ndR (R : row) : Prop :=
  match R with
  | row_Ext l T R' => rshows l R' = false /\ ndT T /\ ndR R'
  | row_Maybe l _ T R' => rshows l R' = false /\ ndT T /\ ndR R'
  | _ => True
  end.

(* No presence of an entry that is not already [Bool] is [Bool] in the
   program's equality. *)
Fixpoint pok (T : typ) : Prop :=
  match T with
  | typ_Arrow A B => pok A /\ pok B
  | typ_Record R => rpok R
  | typ_Grp _ A => pok A
  | _ => True
  end
with rpok (R : row) : Prop :=
  match R with
  | row_Ext _ T R' => pok T /\ rpok R'
  | row_Maybe _ P T R' => (is_abs P = false -> ~ sim (hT P) gt_Bool) /\ pok T /\ rpok R'
  | _ => True
  end.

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

Hypothesis Hub : ~ sim gt_Unit gt_Bool.

Lemma occ_g_walk : forall a,
  (forall T, occ_g a T = true -> pok T -> ndT T -> clos_refl_trans _ step (hT T) (ht a)) /\
  (forall R, occ_g_row a R = true -> rpok R -> ndR R ->
     exists l P F, rent l P F R /\ ~ sim (hT P) gt_Bool /\ clos_refl_trans _ step (hT F) (ht a)).
Proof.
  intros a. apply typ_row_mutind; cbn [occ_g occ_g_row pok rpok ndT ndR hT hR];
    try (intros; discriminate).
  - intros A IHA B IHB H [PA PB] [NA NB]. apply Bool.orb_true_iff in H as [H|H].
    + eapply rt_trans; [ apply rt_step | exact (IHA H PA NA) ].
      exact (st_arrow_l _ _ _ (hT A) (hT B) (sT_refl _ _) (sT_refl _ _)).
    + eapply rt_trans; [ apply rt_step | exact (IHB H PB NB) ].
      exact (st_arrow_r _ _ _ (hT A) (hT B) (sT_refl _ _) (sT_refl _ _)).
  - intros R IH H P N. destruct (IH H P N) as (l & Pr & F & Re & Hp & W).
    eapply rt_trans; [ apply rt_step; exact (rent_step l Pr F R Re Hp) | exact W ].
  - intros x H _ _. destruct (Atom.eq_dec a x) as [<-|_]; [ apply rt_refl | discriminate H ].
  - intros w A IH H P N.
    eapply rt_trans; [ apply rt_step | exact (IH H P N) ].
    exact (st_grp _ _ _ w (hT A) (sT_refl _ _) (sT_refl _ _)).
  - intros l T IHT R IHR H [PT PR] [Sh [NT NR]]. apply Bool.orb_true_iff in H as [H|H].
    + exists l, typ_Unit, T. exact (conj (re_ext l T R) (conj Hub (IHT H PT NT))).
    + destruct (IHR H PR NR) as (l2 & P2 & F2 & Re & Hp & W).
      exists l2, P2, F2. refine (conj (re_ext_o l2 l P2 F2 T R (rent_ne _ _ _ _ _ Re Sh) Re) (conj Hp W)).
  - intros l P _ T IHT R IHR H [PP [PT PR]] [Sh [NT NR]]. apply Bool.orb_true_iff in H as [H|H].
    + apply Bool.andb_true_iff in H as [Hn H]. apply Bool.negb_true_iff in Hn.
      exists l, P, T. exact (conj (re_maybe l P T R) (conj (PP Hn) (IHT H PT NT))).
    + destruct (IHR H PR NR) as (l2 & P2 & F2 & Re & Hp & W).
      exists l2, P2, F2. refine (conj (re_maybe_o l2 l P2 F2 P T R (rent_ne _ _ _ _ _ Re Sh) Re) (conj Hp W)).
Qed.

(* The row twin: a row variable [r] bound to a row [R] that holds it in a
   field.  The walk ends at a record whose row ends in [r]; that record reads
   the entry of [R] through [r] when it shows none of [R]'s labels ([tlT]). *)
Fixpoint rtail (R : row) : row :=
  match R with
  | row_Ext _ _ R' | row_Maybe _ _ _ R' => rtail R'
  | _ => R
  end.

Lemma rtail_read : forall r l R2, rtail R2 = row_Var r -> rshows l R2 = false ->
  sim (gfld (hR R2) l) (gfld (hr r) l) /\ sim (gpres (hR R2) l) (gpres (hr r) l).
Proof.
  intros r l R2. induction R2 as [ | q | l' T R IH | l' P T R IH ]; cbn [rtail rshows hR]; intros Ht Hs.
  - discriminate Ht.
  - injection Ht as <-. exact (conj (sT_refl _ _) (sT_refl _ _)).
  - apply Bool.orb_false_iff in Hs as [Hne Hs]. apply Nat.eqb_neq in Hne.
    destruct (IH Ht Hs) as [I1 I2].
    exact (conj (sT_trans _ _ _ _ (sT_fld_ext_o _ l l' (hT T) (hR R) Hne) I1)
                (sT_trans _ _ _ _ (sT_pres_ext_o _ l l' (hT T) (hR R) Hne) I2)).
  - apply Bool.orb_false_iff in Hs as [Hne Hs]. apply Nat.eqb_neq in Hne.
    destruct (IH Ht Hs) as [I1 I2].
    exact (conj (sT_trans _ _ _ _ (sT_fld_maybe_o _ l l' (hT P) (hT T) (hR R) Hne) I1)
                (sT_trans _ _ _ _ (sT_pres_maybe_o _ l l' (hT P) (hT T) (hR R) Hne) I2)).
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

Section RowTwin.

Variable r : atom.
Variable R0 : row.

Definition Lacks0 (R2 : row) : Prop := forall l, rshows l R0 = true -> rshows l R2 = false.

Fixpoint tlT (T : typ) : Prop :=
  match T with
  | typ_Arrow A B => tlT A /\ tlT B
  | typ_Record R => (rtail R = row_Var r -> Lacks0 R) /\ tlR R
  | typ_Grp _ A => tlT A
  | _ => True
  end
with tlR (R : row) : Prop :=
  match R with
  | row_Ext _ T R' => tlT T /\ tlR R'
  | row_Maybe _ _ T R' => tlT T /\ tlR R'
  | _ => True
  end.

Lemma rocc_g_walk :
  (forall T, rocc_g r T = true -> pok T -> ndT T -> tlT T ->
     exists R2, clos_refl_trans _ step (hT T) (gt_Record (hR R2)) /\ rtail R2 = row_Var r /\ Lacks0 R2) /\
  (forall R, rocc_g_row r R = true -> rpok R -> ndR R -> tlR R ->
     rtail R = row_Var r \/
     exists l P F R2, rent l P F R /\ ~ sim (hT P) gt_Bool /\
       clos_refl_trans _ step (hT F) (gt_Record (hR R2)) /\ rtail R2 = row_Var r /\ Lacks0 R2).
Proof.
  apply typ_row_mutind; cbn [rocc_g rocc_g_row pok rpok ndT ndR tlT tlR hT hR rtail];
    try (intros; discriminate).
  - intros A IHA B IHB H [PA PB] [NA NB] [TA TB]. apply Bool.orb_true_iff in H as [H|H].
    + destruct (IHA H PA NA TA) as (R2 & W & Ht & Hl). exists R2. refine (conj _ (conj Ht Hl)).
      eapply rt_trans; [ apply rt_step | exact W ].
      exact (st_arrow_l _ _ _ (hT A) (hT B) (sT_refl _ _) (sT_refl _ _)).
    + destruct (IHB H PB NB TB) as (R2 & W & Ht & Hl). exists R2. refine (conj _ (conj Ht Hl)).
      eapply rt_trans; [ apply rt_step | exact W ].
      exact (st_arrow_r _ _ _ (hT A) (hT B) (sT_refl _ _) (sT_refl _ _)).
  - intros R IH H P N [Tl T]. destruct (IH H P N T) as [Ht | (l & Pr & F & R2 & Re & Hp & W & Ht & Hl)].
    + exists R. exact (conj (rt_refl _ _ _) (conj Ht (Tl Ht))).
    + exists R2. refine (conj _ (conj Ht Hl)).
      eapply rt_trans; [ apply rt_step; exact (rent_step l Pr F R Re Hp) | exact W ].
  - intros w A IH H P N T. destruct (IH H P N T) as (R2 & W & Ht & Hl). exists R2. refine (conj _ (conj Ht Hl)).
    eapply rt_trans; [ apply rt_step | exact W ].
    exact (st_grp _ _ _ w (hT A) (sT_refl _ _) (sT_refl _ _)).
  - intros q H _ _ _. left. destruct (Atom.eq_dec r q) as [<-|_]; [ reflexivity | discriminate H ].
  - intros l T IHT R IHR H [PT PR] [Sh [NT NR]] [TT TR]. apply Bool.orb_true_iff in H as [H|H].
    + right. destruct (IHT H PT NT TT) as (R2 & W & Ht & Hl).
      exists l, typ_Unit, T, R2. exact (conj (re_ext l T R) (conj Hub (conj W (conj Ht Hl)))).
    + destruct (IHR H PR NR TR) as [Ht | (l2 & P2 & F2 & R2 & Re & Hp & W & Ht & Hl)]; [ left; exact Ht | right ].
      exists l2, P2, F2, R2.
      exact (conj (re_ext_o l2 l P2 F2 T R (rent_ne _ _ _ _ _ Re Sh) Re) (conj Hp (conj W (conj Ht Hl)))).
  - intros l P _ T IHT R IHR H [PP [PT PR]] [Sh [NT NR]] [TT TR]. apply Bool.orb_true_iff in H as [H|H].
    + right. apply Bool.andb_true_iff in H as [Hn H]. apply Bool.negb_true_iff in Hn.
      destruct (IHT H PT NT TT) as (R2 & W & Ht & Hl).
      exists l, P, T, R2. exact (conj (re_maybe l P T R) (conj (PP Hn) (conj W (conj Ht Hl)))).
    + destruct (IHR H PR NR TR) as [Ht | (l2 & P2 & F2 & R2 & Re & Hp & W & Ht & Hl)]; [ left; exact Ht | right ].
      exists l2, P2, F2, R2.
      exact (conj (re_maybe_o l2 l P2 F2 P T R (rent_ne _ _ _ _ _ Re Sh) Re) (conj Hp (conj W (conj Ht Hl)))).
Qed.

End RowTwin.

(* The derivation's types at every position, and the environment [teqD]
   reads them in. *)
Variable DT : denv.
Variable Sd : gpos -> typ.
Variable Sr : gpos -> row.
Variable Sg : sub.

(* The entry [l^p: F] W holds is a live held triple's under the map, and W's
   choice for [p] is the derivation's at that triple. *)
Definition EntProv (p : atom) (F : typ) : Prop :=
  exists pi phi nu, In (pi, phi, nu) (held E) /\ live E pi /\ sim (ht p) pi /\ sim (hT F) phi /\
    teqD DT (sT Sg p) (gevT Sd Sr pi).

Fixpoint eok (T : typ) : Prop :=
  match T with
  | typ_Arrow A B => eok A /\ eok B
  | typ_Record R => reok R
  | typ_Grp _ A => eok A
  | _ => True
  end
with reok (R : row) : Prop :=
  match R with
  | row_Ext _ T R' => eok T /\ reok R'
  | row_Maybe _ (typ_Var p) T R' => EntProv p T /\ eok T /\ reok R'
  | row_Maybe _ _ T R' => eok T /\ reok R'
  | _ => True
  end.

Definition Atp (a p : atom) (F : typ) : Prop :=
  occ_any a F = true /\ pok F /\ ndT F /\ gok a F /\ EntProv p F.

Lemma occ_pres_entry : forall a p,
  (forall T, In p (occ_pres a T) -> pok T -> ndT T -> eok T -> gok a T ->
     exists F, clos_trans _ step (hT T) (hT F) /\ Atp a p F) /\
  (forall R, In p (occ_pres_row a R) -> rpok R -> ndR R -> reok R -> rgok a R ->
     exists l P F0 F, rent l P F0 R /\ ~ sim (hT P) gt_Bool /\
       clos_refl_trans _ step (hT F0) (hT F) /\ Atp a p F).
Proof.
  intros a p. apply typ_row_mutind; cbn [occ_pres occ_pres_row pok rpok ndT ndR eok reok gok rgok hT hR];
    try (intros; contradiction).
  - intros A IHA B IHB H [PA PB] [NA NB] [EA EB] [GA GB]. apply in_app_or in H as [H|H].
    + destruct (IHA H PA NA EA GA) as (F & W & At). exists F. refine (conj _ At).
      eapply t_trans; [ apply t_step | exact W ].
      exact (st_arrow_l _ _ _ (hT A) (hT B) (sT_refl _ _) (sT_refl _ _)).
    + destruct (IHB H PB NB EB GB) as (F & W & At). exists F. refine (conj _ At).
      eapply t_trans; [ apply t_step | exact W ].
      exact (st_arrow_r _ _ _ (hT A) (hT B) (sT_refl _ _) (sT_refl _ _)).
  - intros R IH H P N Ee G. destruct (IH H P N Ee G) as (l & Pr & F0 & F & Re & Hp & W & At).
    exists F. refine (conj _ At). eapply t_rt; [ apply t_step; exact (rent_step l Pr F0 R Re Hp) | exact W ].
  - intros w A IH H P N Ee G. destruct (IH H P N Ee G) as (F & W & At).
    exists F. refine (conj _ At). eapply t_trans; [ apply t_step | exact W ].
    exact (st_grp _ _ _ w (hT A) (sT_refl _ _) (sT_refl _ _)).
  - intros l T IHT R IHR H [PT PR] [Sh [NT NR]] [ET ER] [GT GR]. apply in_app_or in H as [H|H].
    + destruct (IHT H PT NT ET GT) as (F & W & At).
      exists l, typ_Unit, T, F. refine (conj (re_ext l T R) (conj Hub (conj _ At))).
      exact (t_rt0 _ _ W).
    + destruct (IHR H PR NR ER GR) as (l2 & P2 & F0 & F & Re & Hp & W & At).
      exists l2, P2, F0, F. exact (conj (re_ext_o l2 l P2 F0 T R (rent_ne _ _ _ _ _ Re Sh) Re) (conj Hp (conj W At))).
  - intros l P _ T IHT R IHR H [PP [PT PR]] [Sh [NT NR]] HE [GT GR].
    assert (Rest : In p (occ_pres_row a R) -> reok R ->
      exists l2 P2 F0 F, rent l2 P2 F0 (row_Maybe l P T R) /\ ~ sim (hT P2) gt_Bool /\
        clos_refl_trans _ step (hT F0) (hT F) /\ Atp a p F).
    { intros H' ER. destruct (IHR H' PR NR ER GR) as (l2 & P2 & F0 & F & Re & Hp & W & At).
      exists l2, P2, F0, F. exact (conj (re_maybe_o l2 l P2 F0 P T R (rent_ne _ _ _ _ _ Re Sh) Re) (conj Hp (conj W At))). }
    assert (Inner : In p (occ_pres a T) -> is_abs P = false -> eok T ->
      exists l2 P2 F0 F, rent l2 P2 F0 (row_Maybe l P T R) /\ ~ sim (hT P2) gt_Bool /\
        clos_refl_trans _ step (hT F0) (hT F) /\ Atp a p F).
    { intros H' Hn ET. destruct (IHT H' PT NT ET GT) as (F & W & At).
      exists l, P, T, F. exact (conj (re_maybe l P T R) (conj (PP Hn) (conj (t_rt0 _ _ W) At))). }
    destruct P as [ | | | | | A B | R0 | x | i | B | w A ]; simpl in H, HE;
      try (destruct HE as [ET ER]; apply in_app_or in H as [H|H];
           [ exact (Inner H eq_refl ET) | exact (Rest H ER) ]).
    + destruct HE as [ET ER]. exact (Rest H ER).
    + destruct HE as (EP & ET & ER). apply in_app_or in H as [H|H].
      * destruct (occ_any a T) eqn:Eo; [ | destruct H ].
        destruct H as [<-|[]].
        exists l, (typ_Var x), T, T. refine (conj (re_maybe l _ T R) (conj (PP eq_refl) (conj (rt_refl _ _ _) _))).
        exact (conj Eo (conj PT (conj NT (conj GT EP)))).
      * apply in_app_or in H as [H|H]; [ exact (Inner H eq_refl ET) | exact (Rest H ER) ].
Qed.

(* Statement A's hypothesis gives the cut premise at a bind (H1). *)
Theorem cut_of_loops : forall a T,
  (forall P, loop_pres E P -> gevT Sd Sr P = typ_Bool) ->
  sim (ht a) (hT T) -> pok T -> ndT T -> eok T -> gok a T ->
  forall p, In p (occ_pres a T) -> sT Sg p = typ_Bool.
Proof.
  intros a T Hcut H1 PT NT ET GT p Hp.
  destruct (proj1 (occ_pres_entry a p) T Hp PT NT ET GT) as (F & W & Eo & PF & NF & GF & Ep).
  destruct Ep as (pi & phi & nu & Hh & Hl & Hpi & Hphi & Hd).
  pose proof (proj1 (occ_g_walk a) F (proj1 (occ_any_g a) F Eo GF) PF NF) as Back.
  assert (Loop : clos_trans _ step (hT F) (hT F))
    by exact (rt_t _ _ _ Back (walk_l _ _ W _ (sT_sym _ _ _ H1))).
  assert (Lp : loop_pres E pi).
  { exists phi, nu. refine (conj Hh (conj Hl _)).
    exact (walk_r _ _ (walk_l _ _ Loop _ Hphi) _ Hphi). }
  rewrite (Hcut pi Lp) in Hd. exact (teqD_Bool_inv _ _ (teqD_sym _ _ _ Hd)).
Qed.

Definition RAtp (r p : atom) (R0 : row) (F : typ) : Prop :=
  rocc_any r F = true /\ pok F /\ ndT F /\ rgokT r F /\ tlT r R0 F /\ EntProv p F.

Lemma rocc_pres_entry : forall r R0 p,
  (forall T, In p (rocc_pres r T) -> pok T -> ndT T -> eok T -> rgokT r T -> tlT r R0 T ->
     exists F, clos_trans _ step (hT T) (hT F) /\ RAtp r p R0 F) /\
  (forall R, In p (rocc_pres_row r R) -> rpok R -> ndR R -> reok R -> rgokR r R -> tlR r R0 R ->
     exists l P F0 F, rent l P F0 R /\ ~ sim (hT P) gt_Bool /\
       clos_refl_trans _ step (hT F0) (hT F) /\ RAtp r p R0 F).
Proof.
  intros r R0 p. apply typ_row_mutind;
    cbn [rocc_pres rocc_pres_row pok rpok ndT ndR eok reok rgokT rgokR tlT tlR hT hR];
    try (intros; contradiction).
  - intros A IHA B IHB H [PA PB] [NA NB] [EA EB] [GA GB] [TA TB]. apply in_app_or in H as [H|H].
    + destruct (IHA H PA NA EA GA TA) as (F & W & At). exists F. refine (conj _ At).
      eapply t_trans; [ apply t_step | exact W ].
      exact (st_arrow_l _ _ _ (hT A) (hT B) (sT_refl _ _) (sT_refl _ _)).
    + destruct (IHB H PB NB EB GB TB) as (F & W & At). exists F. refine (conj _ At).
      eapply t_trans; [ apply t_step | exact W ].
      exact (st_arrow_r _ _ _ (hT A) (hT B) (sT_refl _ _) (sT_refl _ _)).
  - intros R IH H P N Ee G [_ Tl]. destruct (IH H P N Ee G Tl) as (l & Pr & F0 & F & Re & Hp & W & At).
    exists F. refine (conj _ At). eapply t_rt; [ apply t_step; exact (rent_step l Pr F0 R Re Hp) | exact W ].
  - intros l T IHT R IHR H [PT PR] [Sh [NT NR]] [ET ER] [GT GR] [TT TR]. apply in_app_or in H as [H|H].
    + destruct (IHT H PT NT ET GT TT) as (F & W & At).
      exists l, typ_Unit, T, F. exact (conj (re_ext l T R) (conj Hub (conj (t_rt0 _ _ W) At))).
    + destruct (IHR H PR NR ER GR TR) as (l2 & P2 & F0 & F & Re & Hp & W & At).
      exists l2, P2, F0, F. exact (conj (re_ext_o l2 l P2 F0 T R (rent_ne _ _ _ _ _ Re Sh) Re) (conj Hp (conj W At))).
  - intros l P _ T IHT R IHR H [PP [PT PR]] [Sh [NT NR]] HE [GT GR] [TT TR].
    assert (Rest : In p (rocc_pres_row r R) -> reok R ->
      exists l2 P2 F0 F, rent l2 P2 F0 (row_Maybe l P T R) /\ ~ sim (hT P2) gt_Bool /\
        clos_refl_trans _ step (hT F0) (hT F) /\ RAtp r p R0 F).
    { intros H' ER. destruct (IHR H' PR NR ER GR TR) as (l2 & P2 & F0 & F & Re & Hp & W & At).
      exists l2, P2, F0, F. exact (conj (re_maybe_o l2 l P2 F0 P T R (rent_ne _ _ _ _ _ Re Sh) Re) (conj Hp (conj W At))). }
    assert (Inner : In p (rocc_pres r T) -> is_abs P = false -> eok T ->
      exists l2 P2 F0 F, rent l2 P2 F0 (row_Maybe l P T R) /\ ~ sim (hT P2) gt_Bool /\
        clos_refl_trans _ step (hT F0) (hT F) /\ RAtp r p R0 F).
    { intros H' Hn ET. destruct (IHT H' PT NT ET GT TT) as (F & W & At).
      exists l, P, T, F. exact (conj (re_maybe l P T R) (conj (PP Hn) (conj (t_rt0 _ _ W) At))). }
    destruct P as [ | | | | | A B | R1 | x | i | B | w A ]; simpl in H, HE;
      try (destruct HE as [ET ER]; apply in_app_or in H as [H|H];
           [ exact (Inner H eq_refl ET) | exact (Rest H ER) ]).
    + destruct HE as [ET ER]. exact (Rest H ER).
    + destruct HE as (EP & ET & ER). apply in_app_or in H as [H|H].
      * destruct (rocc_any r T) eqn:Eo; [ | destruct H ].
        destruct H as [<-|[]].
        exists l, (typ_Var x), T, T. refine (conj (re_maybe l _ T R) (conj (PP eq_refl) (conj (rt_refl _ _ _) _))).
        exact (conj Eo (conj PT (conj NT (conj GT (conj TT EP))))).
      * apply in_app_or in H as [H|H]; [ exact (Inner H eq_refl ET) | exact (Rest H ER) ].
Qed.

(* The row twin of [cut_of_loops]: the premise of [pkg_bind_rowE3]. *)
Theorem rcut_of_loops : forall r R,
  (forall P, loop_pres E P -> gevT Sd Sr P = typ_Bool) ->
  simR (hr r) (hR R) -> rpok R -> ndR R -> reok R -> rgokR r R -> tlR r R R ->
  forall p, In p (rocc_pres_row r R) -> sT Sg p = typ_Bool.
Proof.
  intros r R Hcut H1 PR NR ER GR TR p Hp.
  destruct (proj2 (rocc_pres_entry r R p) R Hp PR NR ER GR TR)
    as (l & Pr & F0 & F & Re & Hpr & W0 & Eo & PF & NF & GF & TF & Ep).
  destruct Ep as (pi & phi & nu & Hh & Hl & Hpi & Hphi & Hd).
  destruct (proj1 (rocc_g_walk r R) F (proj1 (rocc_any_g r) F Eo GF) PF NF TF) as (R2 & Back & Ht & Hlk).
  destruct (rent_sim l Pr F0 R Re) as [Sf Sp].
  destruct (rtail_read r l R2 Ht (Hlk l (rent_shows _ _ _ _ Re))) as [Rf Rp].
  assert (Close : step (gt_Record (hR R2)) (hT F0)).
  { refine (st_fld _ _ _ (hR R2) l (sT_refl _ _) _ _).
    - exact (sT_sym _ _ _ (sT_trans _ _ _ _ Rf (sT_trans _ _ _ _ (sT_fld _ _ _ l H1) Sf))).
    - intros Hb. apply Hpr.
      exact (sT_trans _ _ _ _ (sT_sym _ _ _ (sT_trans _ _ _ _ Rp (sT_trans _ _ _ _ (sT_pres _ _ _ l H1) Sp))) Hb). }
  assert (Loop : clos_trans _ step (hT F) (hT F))
    by exact (rt_t _ _ _ Back (t_rt _ _ _ (t_step _ _ _ _ Close) W0)).
  assert (Lp : loop_pres E pi).
  { exists phi, nu. refine (conj Hh (conj Hl _)).
    exact (walk_r _ _ (walk_l _ _ Loop _ Hphi) _ Hphi). }
  rewrite (Hcut pi Lp) in Hd. exact (teqD_Bool_inv _ _ (teqD_sym _ _ _ Hd)).
Qed.

End Prov.
