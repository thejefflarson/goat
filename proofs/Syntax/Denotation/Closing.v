(* Closing variables: a binder over one name, a curried function over several,
   and a recursive group of functions around a body (ADR 0003). *)

From Stdlib Require Import String List Lia Compare_dec.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Soundness.Meta.

(* ---- closing a variable, and the n-ary forms curried ---- *)

Fixpoint close_exp_rec (k : nat) (x : termvar) (e : exp) {struct e} : exp :=
  match e with
  | e_fvar_b i => e_fvar_b i
  | e_fvar_f y => if y == x then e_fvar_b k else e_fvar_f y
  | e_num n => e_num n
  | e_dec d => e_dec d
  | e_true => e_true
  | e_false => e_false
  | e_abs b => e_abs (close_exp_rec (S k) x b)
  | e_app a b => e_app (close_exp_rec k x a) (close_exp_rec k x b)
  | e_let a b => e_let (close_exp_rec k x a) (close_exp_rec (S k) x b)
  | e_letrec fs b => e_letrec (close_fields_rec (S k) x fs) (close_exp_rec (S k) x b)
  | e_rec fs => e_rec (close_fields_rec k x fs)
  | e_proj a l => e_proj (close_exp_rec k x a) l
  | e_unit => e_unit
  | e_str q => e_str q
  | e_ite a b c => e_ite (close_exp_rec k x a) (close_exp_rec k x b) (close_exp_rec k x c)
  | e_bin a o b => e_bin (close_exp_rec k x a) o (close_exp_rec k x b)
  | e_tofloat a => e_tofloat (close_exp_rec k x a)
  | e_con w tg a => e_con w tg (close_exp_rec k x a)
  | e_match w a ars => e_match w (close_exp_rec k x a) (close_arms_rec k x ars)
  | e_spread a l b => e_spread (close_exp_rec k x a) l (close_exp_rec k x b)
  | e_restrict a l => e_restrict (close_exp_rec k x a) l
  | e_fold a => e_fold (close_exp_rec k x a)
  | e_unfold a => e_unfold (close_exp_rec k x a)
  end
with close_fields_rec (k : nat) (x : termvar) (fs : fields) {struct fs} : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l e fs' => fs_cons l (close_exp_rec k x e) (close_fields_rec k x fs')
  | fs_meth l e fs' => fs_meth l (close_exp_rec k x e) (close_fields_rec k x fs')
  end
with close_arms_rec (k : nat) (x : termvar) (ars : arms) {struct ars} : arms :=
  match ars with
  | arms_nil => arms_nil
  | arms_else e => arms_else (close_exp_rec k x e)
  | arms_cons tg e ars' => arms_cons tg (close_exp_rec (S k) x e) (close_arms_rec k x ars')
  end.

Definition close_exp (x : termvar) (e : exp) : exp := close_exp_rec 0 x e.

Lemma close_fresh_mut :
  (forall e k x, x `notin` fv_exp e -> close_exp_rec k x e = e) /\
  (forall fs k x, x `notin` fv_fields fs -> close_fields_rec k x fs = fs) /\
  (forall ars k x, x `notin` fv_arms ars -> close_arms_rec k x ars = ars).
Proof.
  apply exp_fields_mutind; intros;
    cbn [close_exp_rec close_fields_rec close_arms_rec fv_exp fv_fields fv_arms] in *;
    try reflexivity;
    try (match goal with |- context [?a == ?b] => destruct (a == b) end;
         [ subst; exfalso; fsetdec | reflexivity ]);
    f_equal; match goal with IH : forall k x, _ -> _ = _ |- _ => apply IH; fsetdec end.
Qed.

(* program(x1, ..., xk) do b done *)
Definition curry (xs : list termvar) (b : exp) : exp :=
  fold_right (fun x acc => e_abs (close_exp x acc)) b xs.

(* f(a1, ..., ak) *)
Definition apps (f : exp) (args : list exp) : exp := fold_left e_app args f.

(* A recursive group's name is one binder over its members and its body: each
   free occurrence of a member's name becomes the projection of that member
   from the group (ADR 0003). A member's label is its position in the group. *)
Fixpoint index_in (y : termvar) (names : list termvar) : option nat :=
  match names with
  | [] => None
  | n :: rest => if y == n then Some 0 else option_map S (index_in y rest)
  end.

Fixpoint bind_group_rec (k : nat) (names : list termvar) (e : exp) {struct e} : exp :=
  match e with
  | e_fvar_b i => e_fvar_b i
  | e_fvar_f y =>
      match index_in y names with
      | Some i => e_proj (e_fvar_b k) i
      | None => e_fvar_f y
      end
  | e_num n => e_num n
  | e_dec d => e_dec d
  | e_true => e_true
  | e_false => e_false
  | e_abs b => e_abs (bind_group_rec (S k) names b)
  | e_app a b => e_app (bind_group_rec k names a) (bind_group_rec k names b)
  | e_let a b => e_let (bind_group_rec k names a) (bind_group_rec (S k) names b)
  | e_letrec fs b => e_letrec (bind_group_fields (S k) names fs) (bind_group_rec (S k) names b)
  | e_rec fs => e_rec (bind_group_fields k names fs)
  | e_proj a l => e_proj (bind_group_rec k names a) l
  | e_unit => e_unit
  | e_str q => e_str q
  | e_ite a b c =>
      e_ite (bind_group_rec k names a) (bind_group_rec k names b) (bind_group_rec k names c)
  | e_bin a o b => e_bin (bind_group_rec k names a) o (bind_group_rec k names b)
  | e_tofloat a => e_tofloat (bind_group_rec k names a)
  | e_con w tg a => e_con w tg (bind_group_rec k names a)
  | e_match w a ars => e_match w (bind_group_rec k names a) (bind_group_arms k names ars)
  | e_spread a l b => e_spread (bind_group_rec k names a) l (bind_group_rec k names b)
  | e_restrict a l => e_restrict (bind_group_rec k names a) l
  | e_fold a => e_fold (bind_group_rec k names a)
  | e_unfold a => e_unfold (bind_group_rec k names a)
  end
with bind_group_fields (k : nat) (names : list termvar) (fs : fields) {struct fs} : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l e fs' => fs_cons l (bind_group_rec k names e) (bind_group_fields k names fs')
  | fs_meth l e fs' => fs_meth l (bind_group_rec k names e) (bind_group_fields k names fs')
  end
with bind_group_arms (k : nat) (names : list termvar) (ars : arms) {struct ars} : arms :=
  match ars with
  | arms_nil => arms_nil
  | arms_else e => arms_else (bind_group_rec k names e)
  | arms_cons tg e ars' => arms_cons tg (bind_group_rec (S k) names e) (bind_group_arms k names ars')
  end.

Definition bind_group (names : list termvar) (e : exp) : exp := bind_group_rec 0 names e.

(* The record of a group's members, labelled by position. *)
Fixpoint group_fields_from (names : list termvar) (i : nat) (vs : list exp) : fields :=
  match vs with
  | [] => fs_nil
  | v :: rest => fs_cons i (bind_group names v) (group_fields_from names (S i) rest)
  end.

Definition group_fields (names : list termvar) (vs : list exp) : fields :=
  group_fields_from names 0 vs.

(* ---- closing preserves local closure ---- *)

Lemma lc_close_mut :
  (forall e k x, lc_at k e -> lc_at (S k) (close_exp_rec k x e)) /\
  (forall fs k x, lcf_at k fs -> lcf_at (S k) (close_fields_rec k x fs)) /\
  (forall ars k x, lca_at k ars -> lca_at (S k) (close_arms_rec k x ars)).
Proof.
  apply exp_fields_mutind.
  - (* bound index: below k, so below S k *)
    intros i k x Hi. simpl in *. lia.
  - (* free variable: x becomes index k, below S k; any other stays *)
    intros y k x _. simpl. destruct (y == x); simpl; [ lia | exact I ].
  - intros n k x _. exact I.
  - intros d k x _. exact I.
  - intros k x _. exact I.
  - intros k x _. exact I.
  - (* abs: the body is one level deeper *)
    intros b IH k x Hb. simpl in *. exact (IH (S k) x Hb).
  - (* app *)
    intros a IHa b IHb k x [Ha Hb]. simpl.
    split; [ exact (IHa k x Ha) | exact (IHb k x Hb) ].
  - (* let: the body is one level deeper, the value is not *)
    intros a IHa b IHb k x [Ha Hb]. simpl.
    split; [ exact (IHa k x Ha) | exact (IHb (S k) x Hb) ].
  - (* letrec: the group and the body are one level deeper *)
    intros fs IHfs b IHb k x [Hfs Hb]. simpl.
    split; [ exact (IHfs (S k) x Hfs) | exact (IHb (S k) x Hb) ].
  - (* record *)
    intros fs IH k x Hfs. simpl in *. exact (IH k x Hfs).
  - (* projection *)
    intros a IH l k x Ha. simpl in *. exact (IH k x Ha).
  - intros k x _. exact I.
  - intros q k x _. exact I.
  - (* conditional *)
    intros a IHa b IHb c IHc k x [Ha [Hb Hc]]. simpl.
    split; [ exact (IHa k x Ha) | split; [ exact (IHb k x Hb) | exact (IHc k x Hc) ] ].
  - (* binary operation *)
    intros a IHa o b IHb k x [Ha Hb]. simpl.
    split; [ exact (IHa k x Ha) | exact (IHb k x Hb) ].
  - (* coercion *)
    intros a IH k x Ha. simpl in *. exact (IH k x Ha).
  - (* tag construction *)
    intros w tg a IH k x Ha. simpl in *. exact (IH k x Ha).
  - (* match: each arm is one level deeper *)
    intros w a IHa ars IHars k x [Ha Hars]. simpl.
    split; [ exact (IHa k x Ha) | exact (IHars k x Hars) ].
  - (* spread *)
    intros a IHa l b IHb k x [Ha Hb]. simpl.
    split; [ exact (IHa k x Ha) | exact (IHb k x Hb) ].
  - (* restrict *)
    intros a IH l k x Ha. simpl in *. exact (IH k x Ha).
  - intros a IH k x Ha. simpl in *. exact (IH k x Ha).
  - intros a IH k x Ha. simpl in *. exact (IH k x Ha).
  - intros k x _. exact I.
  - (* field list *)
    intros l e IHe fs IHfs k x [He Hfs]. simpl.
    split; [ exact (IHe k x He) | exact (IHfs k x Hfs) ].
  - (* method field *)
    intros l e IHe fs IHfs k x [He Hfs]. simpl.
    split; [ exact (IHe k x He) | exact (IHfs k x Hfs) ].
  - intros k x _. exact I.
  - (* else *)
    intros e IH k x He. simpl in *. exact (IH k x He).
  - (* arm *)
    intros tg e IHe ars IHars k x [He Hars]. simpl.
    split; [ exact (IHe (S k) x He) | exact (IHars k x Hars) ].
Qed.

Lemma lc_bind_group_mut :
  (forall e k names, lc_at k e -> lc_at (S k) (bind_group_rec k names e)) /\
  (forall fs k names, lcf_at k fs -> lcf_at (S k) (bind_group_fields k names fs)) /\
  (forall ars k names, lca_at k ars -> lca_at (S k) (bind_group_arms k names ars)).
Proof.
  apply exp_fields_mutind.
  - intros i k names Hi. simpl in *. lia.
  - intros y k names _. simpl. destruct (index_in y names); simpl; [ lia | exact I ].
  - intros n k names _. exact I.
  - intros d k names _. exact I.
  - intros k names _. exact I.
  - intros k names _. exact I.
  - intros b IH k names Hb. simpl in *. exact (IH (S k) names Hb).
  - intros a IHa b IHb k names [Ha Hb]. simpl.
    split; [ exact (IHa k names Ha) | exact (IHb k names Hb) ].
  - intros a IHa b IHb k names [Ha Hb]. simpl.
    split; [ exact (IHa k names Ha) | exact (IHb (S k) names Hb) ].
  - intros fs IHfs b IHb k names [Hfs Hb]. simpl.
    split; [ exact (IHfs (S k) names Hfs) | exact (IHb (S k) names Hb) ].
  - intros fs IH k names Hfs. simpl in *. exact (IH k names Hfs).
  - intros a IH l k names Ha. simpl in *. exact (IH k names Ha).
  - intros k names _. exact I.
  - intros q k names _. exact I.
  - intros a IHa b IHb c IHc k names [Ha [Hb Hc]]. simpl.
    split; [ exact (IHa k names Ha) | split; [ exact (IHb k names Hb) | exact (IHc k names Hc) ] ].
  - intros a IHa o b IHb k names [Ha Hb]. simpl.
    split; [ exact (IHa k names Ha) | exact (IHb k names Hb) ].
  - intros a IH k names Ha. simpl in *. exact (IH k names Ha).
  - intros w tg a IH k names Ha. simpl in *. exact (IH k names Ha).
  - intros w a IHa ars IHars k names [Ha Hars]. simpl.
    split; [ exact (IHa k names Ha) | exact (IHars k names Hars) ].
  - intros a IHa l b IHb k names [Ha Hb]. simpl.
    split; [ exact (IHa k names Ha) | exact (IHb k names Hb) ].
  - intros a IH l k names Ha. simpl in *. exact (IH k names Ha).
  - intros a IH k names Ha. simpl in *. exact (IH k names Ha).
  - intros a IH k names Ha. simpl in *. exact (IH k names Ha).
  - intros k names _. exact I.
  - intros l e IHe fs IHfs k names [He Hfs]. simpl.
    split; [ exact (IHe k names He) | exact (IHfs k names Hfs) ].
  - intros l e IHe fs IHfs k names [He Hfs]. simpl.
    split; [ exact (IHe k names He) | exact (IHfs k names Hfs) ].
  - intros k names _. exact I.
  - intros e IH k names He. simpl in *. exact (IH k names He).
  - intros tg e IHe ars IHars k names [He Hars]. simpl.
    split; [ exact (IHe (S k) names He) | exact (IHars k names Hars) ].
Qed.

Lemma lcf_group_fields_from : forall names vs i,
  Forall lc vs -> lcf_at 1 (group_fields_from names i vs).
Proof.
  intros names vs i Hvs. revert i.
  induction Hvs as [| v vs Hv Hvs IH]; intros i; simpl; [ exact I | ].
  split.
  - exact (proj1 lc_bind_group_mut v 0 names Hv).
  - exact (IH (S i)).
Qed.

Lemma lcf_group_fields : forall names vs,
  Forall lc vs -> lcf_at 1 (group_fields names vs).
Proof. intros names vs Hvs. exact (lcf_group_fields_from names vs 0 Hvs). Qed.

Lemma lc_curry : forall xs b, lc b -> lc (curry xs b).
Proof.
  intros xs b Hb. induction xs as [| x xs IH]; simpl.
  - exact Hb.
  - assert (Hclose : lc_at 1 (close_exp x (curry xs b)))
      by (apply (proj1 lc_close_mut); exact IH).
    exact Hclose.
Qed.

(* A group of functions is one [letrec] around what follows it (ADR 0003);
   with no functions there is no group. *)
Definition wrap_group (xs : list termvar) (gs : list exp) (b : exp) : exp :=
  match xs with
  | [] => b
  | _ => e_letrec (group_fields xs gs) (bind_group xs b)
  end.

Lemma lc_wrap_group : forall xs gs b,
  lc b -> Forall lc gs -> lc (wrap_group xs gs b).
Proof.
  intros xs gs b Hb Hgs. unfold wrap_group. destruct xs as [| x xs']; [ exact Hb | ].
  split.
  - exact (lcf_group_fields _ _ Hgs).
  - exact (proj1 lc_bind_group_mut b 0 _ Hb).
Qed.

Definition mentions (x : termvar) (e : exp) : bool := AtomSetImpl.mem x (fv_exp e).


Lemma open_lc_at_mut :
  (forall e n x, lc_at (S n) e -> lc_at n (open_exp_wrt_exp_rec n (e_fvar_f x) e)) /\
  (forall fs n x, lcf_at (S n) fs -> lcf_at n (open_fields_wrt_exp_rec n (e_fvar_f x) fs)) /\
  (forall ars n x, lca_at (S n) ars -> lca_at n (open_arms_wrt_exp_rec n (e_fvar_f x) ars)).
Proof.
  apply exp_fields_mutind; simpl; intros.
  - (* bound index *)
    destruct (lt_eq_lt_dec n n0) as [[Hlt | Heq] | Hgt]; simpl; [ exact Hlt | exact I | lia ].
  - exact I.
  - exact I.
  - exact I.
  - exact I.
  - exact I.
  - (* abs *) apply H. assumption.
  - (* app *) destruct H1 as [Ha Hb]. split; [ apply H | apply H0 ]; assumption.
  - (* let *) destruct H1 as [Ha Hb]. split; [ apply H | apply H0 ]; assumption.
  - (* letrec *) destruct H1 as [Ha Hb]. split; [ apply H | apply H0 ]; assumption.
  - (* rec *) apply H. assumption.
  - (* proj *) apply H. assumption.
  - exact I.
  - exact I.
  - (* ite *) destruct H2 as [Ha [Hb Hc]]. split; [ apply H | split; [ apply H0 | apply H1 ] ]; assumption.
  - (* bin *) destruct H1 as [Ha Hb]. split; [ apply H | apply H0 ]; assumption.
  - (* tofloat *) apply H. assumption.
  - (* con *) apply H. assumption.
  - (* match *) destruct H1 as [Ha Hb]. split; [ apply H | apply H0 ]; assumption.
  - (* spread *) destruct H1 as [Ha Hb]. split; [ apply H | apply H0 ]; assumption.
  - (* restrict *) apply H. assumption.
  - (* fold *) apply H. assumption.
  - (* unfold *) apply H. assumption.
  - exact I.
  - (* cons *) destruct H1 as [He Hfs]. split; [ apply H | apply H0 ]; assumption.
  - (* cons *) destruct H1 as [He Hfs]. split; [ apply H | apply H0 ]; assumption.
  - exact I.
  - (* else *) apply H. assumption.
  - (* arm *) destruct H1 as [He Hars]. split; [ apply H | apply H0 ]; assumption.
Qed.

Definition atoms_of (ns : list termvar) : atoms :=
  fold_right (fun n acc => singleton n `union` acc) empty ns.

Lemma in_atoms_of : forall ns n, List.In n ns -> AtomSetImpl.In n (atoms_of ns).
Proof.
  intros ns n. induction ns as [| m ns IH]; intros Hn; [ destruct Hn | ].
  simpl. destruct Hn as [<- | Hn].
  - fsetdec.
  - specialize (IH Hn). fsetdec.
Qed.
