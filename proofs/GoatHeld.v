(* Held equations (ADR 0033 amendment, issue 667).

   A spread onto a record whose row may or may not have the label gives the
   entry [l ^ p : y] its own field variable [y] and holds the equation
   [p => y = T], where [T] is the type of the spread's value.  The algorithm
   returns the equations it holds, [heq]s, with each result; a substitution
   applies to them ([apH]).  A substitution [S] solves one when [S p] is
   [Bool] (the entry is absent) or when [S y] and [S T] are the same type.

   [dis] decides a list of equations once the context that could settle their
   presences is no longer open: each equation whose presence is not already
   [Bool] is unified, and an equation whose two sides can never be the same
   makes its presence [Bool] when the rest of its row lacks the label. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatDefs.
Require Import Goat.GoatSubst.
Require Import Goat.GoatInfer.
Require Import Stdlib.Lists.List.
Import ListNotations.

Record heq : Type := Heq { h_lbl : label; h_pres : typ; h_fld : typ; h_val : typ; h_rest : row }.

Definition apE (s : sub) (h : heq) : heq :=
  Heq (h_lbl h) (apT s (h_pres h)) (apT s (h_fld h)) (apT s (h_val h)) (apR s (h_rest h)).

Definition apH (s : sub) (H : list heq) : list heq := map (apE s) H.

Definition solves1 (D : denv) (h : heq) : Prop :=
  h_pres h = typ_Bool \/ teqD D (h_fld h) (h_val h).

(* [S] solves [H] at [D]: the equations of [H] hold of what [S] makes of them. *)
Definition Sol (D : denv) (S : sub) (H : list heq) : Prop :=
  Forall (fun h => solves1 D (apE S h)) H.

Definition is_bool (T : typ) : bool := match T with typ_Bool => true | _ => false end.

(* A variable against a type with another head, or a sort the type cannot
   meet: a scalar or a function against a variable whose sort it does not
   satisfy, or two types of different heads. *)
Definition is_fn_typ (T : typ) : bool := match T with typ_Arrow _ _ => true | _ => false end.

Definition clash_d (D : denv) (A B : typ) : bool :=
  match A, B with
  | typ_Var a, typ_Var b => false
  | typ_Var a, _ => (is_scalar_typ B || is_fn_typ B) && negb (sat_b D (D a) B)
  | _, typ_Var b => (is_scalar_typ A || is_fn_typ A) && negb (sat_b D (D b) A)
  | _, _ => clash D A B
  end.

(* The requirement a [let] holds in place of an equation on a presence its
   context owns ([absent_req], below): the presence must end [Bool].
   Its rest names the label, which no equation the algorithm builds does. *)
Definition is_absent_req (h : heq) : bool :=
  match h_fld h, h_val h, h_rest h with
  | typ_Bool, typ_Unit, row_Ext l typ_Unit row_Empty => Nat.eqb l (h_lbl h)
  | _, _, _ => false
  end.

(* An equation's presence variable is decided [Bool] when its two sides can
   never be the same, or when the equation is a requirement that it end so. *)
Definition decides_bool (D : denv) (h : heq) (p : atom) : bool :=
  (clash_d D (h_fld h) (h_val h) && sat_b D (D p) typ_Bool && rlacksD D (h_lbl h) (h_rest h))
  || (is_absent_req h && sat_b D (D p) typ_Bool).

Lemma decides_bool_sat : forall D h p, decides_bool D h p = true -> sat_b D (D p) typ_Bool = true.
Proof.
  intros D h p H. unfold decides_bool in H. apply Bool.orb_true_iff in H as [H | H];
    apply Bool.andb_true_iff in H as [H1 H2].
  - apply Bool.andb_true_iff in H1 as [_ H1]. exact H1.
  - exact H2.
Qed.

Fixpoint dis_core (k f : nat) (D : denv) (H : list heq) (n : nat) {struct k}
  : option (sub * denv * nat) :=
  match k with
  | O => match H with nil => Some (sid, D, n) | _ => None end
  | S k' =>
  match H with
  | nil => Some (sid, D, n)
  | h :: H' =>
      if is_bool (h_pres h) then dis_core k' f D H' n
      else
      match unify_tD f D (h_fld h) (h_val h) n with
      | Some (s1, D1, n1) =>
          match dis_core k' f D1 (apH s1 H') n1 with
          | Some (s2, D2, n2) => Some (scomp s2 s1, D2, n2)
          | None => None
          end
      | None =>
          match h_pres h with
          | typ_Var p =>
              if decides_bool D h p then
                match dis_core k' f D (apH (bool_sub (p :: nil)) H') n with
                | Some (s2, D2, n2) => Some (scomp s2 (bool_sub (p :: nil)), D2, n2)
                | None => None
                end
              else None
          | _ => None
          end
      end
  end
  end.

(* The cycles of the equations discharged together (the owner's ruling of 2026-12-05,
   docs/design/phase7-proof-plan.md, stages 7.8ac and 7.8ad).  An equation
   [p => y = T] whose presence and field are variables points at every such
   equation whose field variable [T] has outside the entries already absent
   ([occ_any]).  The presences of the equations that can reach themselves, which
   are every entry on a cycle, are decided [Bool] before any equation is unified,
   when [D] lets them be [Bool] and their rests lack their labels.  The set is a
   function of the equations alone: it does not depend on the order they were
   held, or on which unification would have closed a cycle. *)
Definition cyc_node (h : heq) : bool :=
  match h_pres h, h_fld h with typ_Var _, typ_Var _ => true | _, _ => false end.

Definition cyc_edge (hi hk : heq) : bool :=
  match h_fld hk with typ_Var y => occ_any y (h_val hi) | _ => false end.

Definition cyc_edge_at (N : list heq) (i j : nat) : bool :=
  match nth_error N i, nth_error N j with
  | Some a, Some b => cyc_edge a b
  | _, _ => false
  end.

Definition cyc_grow (N : list heq) (S : list nat) : list nat :=
  filter (fun j => existsb (fun i => cyc_edge_at N i j) S) (seq 0 (length N)).

Fixpoint cyc_iter (N : list heq) (k : nat) (S : list nat) {struct k} : list nat :=
  match k with
  | O => S
  | S k' => cyc_iter N k' (S ++ filter (fun j => negb (existsb (Nat.eqb j) S)) (cyc_grow N S))
  end.

Definition on_cycle (N : list heq) (i : nat) : bool :=
  existsb (Nat.eqb i) (cyc_iter N (length N) (cyc_grow N (i :: nil))).

Definition cut_pres (D : denv) (h : heq) : list atom :=
  match h_pres h with
  | typ_Var p =>
      if sat_b D (D p) typ_Bool && rlacksD D (h_lbl h) (h_rest h) then p :: nil else nil
  | _ => nil
  end.

Definition joint_cut (D : denv) (H : list heq) : list atom :=
  let N := filter cyc_node H in
  flat_map (fun i => match nth_error N i with
                     | Some h => if on_cycle N i then cut_pres D h else nil
                     | None => nil
                     end) (seq 0 (length N)).

(* The discharge cuts the cycles first, then goes down the equations. *)
Definition dis (k f : nat) (D : denv) (H : list heq) (n : nat) : option (sub * denv * nat) :=
  match joint_cut D H with
  | nil => dis_core k f D H n
  | ps =>
      match dis_core k f D (apH (bool_sub ps) H) n with
      | Some (s2, D2, n2) => Some (scomp s2 (bool_sub ps), D2, n2)
      | None => None
      end
  end.


Lemma cut_pres_in : forall D h p, In p (cut_pres D h) ->
  h_pres h = typ_Var p /\ sat_b D (D p) typ_Bool = true.
Proof.
  intros D h p H. unfold cut_pres in H.
  destruct (h_pres h) as [| | | | | | | q | | | ] eqn:Ep; try contradiction.
  destruct (sat_b D (D q) typ_Bool && rlacksD D (h_lbl h) (h_rest h)) eqn:Ec; [ | contradiction ].
  destruct H as [<-|[]]. apply Bool.andb_true_iff in Ec as [Ec _]. exact (conj eq_refl Ec).
Qed.

Lemma joint_cut_in : forall D H p, In p (joint_cut D H) ->
  exists h, In h H /\ h_pres h = typ_Var p /\ sat_b D (D p) typ_Bool = true.
Proof.
  intros D H p Hp. unfold joint_cut in Hp. apply in_flat_map in Hp as (i & _ & Hi).
  destruct (nth_error (filter cyc_node H) i) as [h|] eqn:En; [ | contradiction ].
  destruct (on_cycle (filter cyc_node H) i); [ | contradiction ].
  destruct (cut_pres_in D h p Hi) as [E1 E2].
  pose proof (nth_error_In _ _ En) as Hin. apply filter_In in Hin as [Hin _].
  exact (ex_intro _ h (conj Hin (conj E1 E2))).
Qed.

Lemma joint_cut_sat : forall D H, forallb (fun p => sat_b D (D p) typ_Bool) (joint_cut D H) = true.
Proof.
  intros D H. apply forallb_forall. intros p Hp.
  destruct (joint_cut_in D H p Hp) as (h & _ & _ & Hs). exact Hs.
Qed.

(* An equation whose presence is a variable of the context: a later statement
   of the enclosing function can still settle it. *)
Definition owned_h (G : ctx) (h : heq) : bool :=
  match h_pres h with
  | typ_Var p => AtomSetImpl.mem p (ftv_ctx G)
  | _ => false
  end.

(* A binding that holds an equation on a presence of the context can neither
   discharge nor decide it.  The algorithm generalizes the bound term as if
   every such presence were absent ([own_sub] makes them [Bool], in the type
   only) and holds [absent_req] in place of the equation: a requirement that
   is satisfied exactly when the presence ends up [Bool].  [dis] decides the
   presence [Bool] for it once the context that owns the presence is closed. *)
Definition own_atoms (H : list heq) : list atom :=
  flat_map (fun h => match h_pres h with typ_Var p => p :: nil | _ => nil end) H.

Definition own_sub (d : sub) (Ho : list heq) : sub := bool_sub (own_atoms (apH d Ho)).

Definition absent_req (h : heq) : heq :=
  Heq (h_lbl h) (h_pres h) typ_Bool typ_Unit (row_Ext (h_lbl h) typ_Unit row_Empty).

(* A use of a scheme re-holds what its entries held.  The presences [ps] are the
   fresh atoms the use gave the scheme's quantified presences; each open entry
   of the instance whose presence is one of them gets a field of its own, a
   fresh variable, and the equation that it is the field it had when the
   presence is present.  A recursive type is left as it is. *)
Definition fresh_pres (ps : list atom) (P : typ) : bool :=
  match P with
  | typ_Var a => if in_dec Atom.eq_dec a ps then true else false
  | _ => false
  end.

Fixpoint rh_t (ps : list atom) (T : typ) (m : nat) {struct T} : typ * list heq * nat :=
  match T with
  | typ_Arrow A B =>
      let '(A', H1, m1) := rh_t ps A m in
      let '(B', H2, m2) := rh_t ps B m1 in
      (typ_Arrow A' B', H1 ++ H2, m2)
  | typ_Record R =>
      let '(R', H, m1) := rh_r ps R m in
      (typ_Record R', H, m1)
  | _ => (T, nil, m)
  end
with rh_r (ps : list atom) (R : row) (m : nat) {struct R} : row * list heq * nat :=
  match R with
  | row_Empty | row_Var _ => (R, nil, m)
  | row_Ext l T R0 =>
      let '(T', H1, m1) := rh_t ps T m in
      let '(R', H2, m2) := rh_r ps R0 m1 in
      (row_Ext l T' R', H1 ++ H2, m2)
  | row_Maybe l P F R0 =>
      let '(F', H1, m1) := rh_t ps F m in
      let '(R', H2, m2) := rh_r ps R0 m1 in
      if fresh_pres ps P then
        (row_Maybe l P (typ_Var (ea m2)) R',
         H1 ++ H2 ++ Heq l P (typ_Var (ea m2)) F' R' :: nil, S m2)
      else (row_Maybe l P F' R', H1 ++ H2, m2)
  end.

(* The discharge of a program's equations at the top: nothing to do for none. *)
Definition dis_top (f : nat) (D : denv) (H : list heq) (n : nat)
  : option (sub * denv * nat) :=
  dis (S (length H)) f D H n.
