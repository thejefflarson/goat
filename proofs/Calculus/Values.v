(* Values. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.Compare_dec.
Require Import Goat.Calculus.Num.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Rows.
Require Import Goat.Calculus.Types.

(* ================================================================== *)
(* Values (section 2).                                                   *)
(* ================================================================== *)

(* The types a host function takes and returns (the boundary types of ADR
   0024): [Float] (Number), [Int], [Bool], [Unit] and [String], and a foreign
   type.  A foreign type is nominal and opaque: the host owns its values, a
   program can neither build nor inspect one.  It is modelled as a tag group of
   one tag with no slots, [foreign_group w], at no parameters: nothing else
   unifies with it, and the one value of it is the tag the host hands back,
   which no program names.  A foreign name is a context entry at a curried
   arrow over them, with no body and no free variables. *)
Definition foreign_group (w : gdecl) : Prop := gtags w = [nil].

Definition base_boundary (T : typ) : Prop :=
  match T with
  | typ_Int | typ_Float | typ_Bool | typ_Unit | typ_String => True
  | _ => False
  end.

Definition boundary (T : typ) : Prop :=
  match T with
  | typ_Int | typ_Float | typ_Bool | typ_Unit | typ_String => True
  | typ_Grp w typ_Unit => foreign_group w
  | _ => False
  end.

Inductive host_ty : typ -> Prop :=
 | ht_last : forall P R, boundary P -> boundary R -> host_ty (typ_Arrow P R)
 | ht_more : forall P R, boundary P -> host_ty R -> host_ty (typ_Arrow P R).

#[export] Hint Constructors host_ty : core.

(* The signatures over the base types alone, which have names in the source
   the printer and the parser round-trip. *)
Inductive base_host_ty : typ -> Prop :=
 | bht_last : forall P R, base_boundary P -> base_boundary R -> base_host_ty (typ_Arrow P R)
 | bht_more : forall P R, base_boundary P -> base_host_ty R -> base_host_ty (typ_Arrow P R).

#[export] Hint Constructors base_host_ty : core.

Lemma base_boundary_boundary : forall T, base_boundary T -> boundary T.
Proof. intros T H. destruct T; simpl in H; try contradiction; exact I. Qed.

Lemma base_host_ty_host_ty : forall T, base_host_ty T -> host_ty T.
Proof.
  intros T H. induction H; [ apply ht_last | apply ht_more ];
    auto using base_boundary_boundary.
Qed.

(* What the host may hand back at a type: a literal of a boundary type, the
   tag of a foreign type, and at an arrow the constant function that returns
   one. *)
Inductive host_val : typ -> exp -> Prop :=
 | hr_int : forall n, host_val typ_Int (e_num n)
 | hr_float : forall d, host_val typ_Float (e_dec d)
 | hr_true : host_val typ_Bool e_true
 | hr_false : host_val typ_Bool e_false
 | hr_unit : host_val typ_Unit e_unit
 | hr_str : forall q, host_val typ_String (e_str q)
 | hr_foreign : forall w, foreign_group w -> host_val (typ_Grp w typ_Unit) (e_con w 0 e_unit)
 | hr_fun : forall P R w, host_val R w -> host_val (typ_Arrow P R) (e_abs w).

#[export] Hint Constructors host_val : core.

(* The built-in names with no goat body (ADR 0048): [channel] and
   [bounded_channel], which make a channel, and [spawn], which runs a function
   on a new thread.  Each is let-polymorphic in the message type [a].  [send],
   [receive] and [try_receive] are not names: they are fields of the records
   these return, and each takes that record first (the dot rule, ADR 0031),
   though the runtime's functions need nothing from it.  The calculus types the
   record's type as a second quantified variable [h], so a handle's type, which
   the checker infers recursive, is the instance [h := the handle type]; the
   unrolling is an equality of [typing_eq].  The labels are free but distinct.
   A channel's [receive] gives the message; a task's gives [Result(a, String)],
   and each [try_receive] an [Option] of what [receive] gives.  [option_group]
   and [result_group] are any groups of those shapes, as the prelude's
   [tag Option = None | Some(_)] and [tag Result = Ok(_) | Err(_)] are. *)
Definition option_group (w : gdecl) : Prop := gtags w = nil :: (6 :: nil) :: nil.
Definition result_group (w : gdecl) : Prop := gtags w = (6 :: nil) :: (7 :: nil) :: nil.

Definition poly_scheme (a h : atom) (T : typ) : scheme :=
  Sch ({{a}} `union` {{h}}) {} T (fun _ => k_Any) (fun _ => rk_any).

Definition send_ty (a h : atom) : typ :=
  typ_Arrow (typ_Var h) (typ_Arrow (typ_Var a) typ_Unit).
Definition receive_ty (a h : atom) : typ := typ_Arrow (typ_Var h) (typ_Var a).
Definition try_receive_ty (w : gdecl) (a h : atom) : typ :=
  typ_Arrow (typ_Var h) (typ_Grp w (typ_Arrow (typ_Var a) typ_Unit)).

Definition outcome_ty (r : gdecl) (a : atom) : typ :=
  typ_Grp r (typ_Arrow (typ_Var a) (typ_Arrow typ_String typ_Unit)).
Definition task_receive_ty (r : gdecl) (a h : atom) : typ :=
  typ_Arrow (typ_Var h) (outcome_ty r a).
Definition task_try_receive_ty (w r : gdecl) (a h : atom) : typ :=
  typ_Arrow (typ_Var h) (typ_Grp w (typ_Arrow (outcome_ty r a) typ_Unit)).

Definition channel_handle (ls lr lt : label) (w : gdecl) (a h : atom) : typ :=
  typ_Record (row_Ext ls (send_ty a h)
    (row_Ext lr (receive_ty a h)
      (row_Ext lt (try_receive_ty w a h) row_Empty))).

Definition task_handle (lr lt : label) (w r : gdecl) (a h : atom) : typ :=
  typ_Record (row_Ext lr (task_receive_ty r a h)
    (row_Ext lt (task_try_receive_ty w r a h) row_Empty)).

Inductive host_poly : scheme -> Prop :=
 | hp_channel : forall a h ls lr lt w,
     a <> h -> NoDup (ls :: lr :: lt :: nil) -> option_group w ->
     host_poly (poly_scheme a h (typ_Arrow typ_Unit (channel_handle ls lr lt w a h)))
 | hp_bounded_channel : forall a h ls lr lt w,
     a <> h -> NoDup (ls :: lr :: lt :: nil) -> option_group w ->
     host_poly (poly_scheme a h (typ_Arrow typ_Int (channel_handle ls lr lt w a h)))
 | hp_spawn : forall a h lr lt w r,
     a <> h -> lr <> lt -> option_group w -> result_group r ->
     host_poly (poly_scheme a h
       (typ_Arrow (typ_Arrow typ_Unit (typ_Var a)) (task_handle lr lt w r a h))).

#[export] Hint Constructors host_poly : core.

(* A term with no [fold] and no [unfold]: the terms [typing_eq] types. *)
Fixpoint fold_free (e : exp) {struct e} : Prop :=
  match e with
  | e_fvar_b _ | e_fvar_f _ | e_num _ | e_dec _ | e_true | e_false | e_unit | e_str _ => True
  | e_abs e => fold_free e
  | e_app a b => fold_free a /\ fold_free b
  | e_let a b => fold_free a /\ fold_free b
  | e_letrec fs e2 => fold_free_f fs /\ fold_free e2
  | e_rec fs => fold_free_f fs
  | e_proj e _ => fold_free e
  | e_ite a b c => fold_free a /\ fold_free b /\ fold_free c
  | e_bin a _ b => fold_free a /\ fold_free b
  | e_tofloat a => fold_free a
  | e_con _ _ a => fold_free a
  | e_match _ a ars => fold_free a /\ fold_free_a ars
  | e_spread a _ b => fold_free a /\ fold_free b
  | e_restrict a _ => fold_free a
  | e_fold _ => False
  | e_unfold _ => False
  end
with fold_free_f (fs : fields) {struct fs} : Prop :=
  match fs with
  | fs_nil => True
  | fs_cons _ e fs' => fold_free e /\ fold_free_f fs'
  | fs_meth _ e fs' => fold_free e /\ fold_free_f fs'
  end
with fold_free_a (ars : arms) {struct ars} : Prop :=
  match ars with
  | arms_nil => True
  | arms_else e => fold_free e
  | arms_cons _ e ars' => fold_free e /\ fold_free_a ars'
  end.

Inductive value : exp -> Prop :=
 | v_num : forall n, value (e_num n)
 | v_dec : forall d, value (e_dec d)
 | v_true : value e_true
 | v_false : value e_false
 | v_unit : value e_unit
 | v_str : forall q, value (e_str q)
 | v_abs : forall e, value (e_abs e)
 | v_fold : forall v, value v -> value (e_fold v)
 | v_con : forall w tg v, value v -> value (e_con w tg v)
 | v_rec : forall fs, rec_value fs -> value (e_rec fs)
with rec_value : fields -> Prop :=
 | rv_nil : rec_value fs_nil
 | rv_cons : forall l v fs,
     value v -> rec_value fs -> rec_value (fs_cons l v fs)
 | rv_meth : forall l v fs,
     value v -> rec_value fs -> rec_value (fs_meth l v fs).

#[export] Hint Constructors value rec_value : core.

(* First field labeled [l] (matches rewrite_row / ST-ProjRec's side cond). *)
Fixpoint lookup_first (l : label) (fs : fields) : option exp :=
  match fs with
  | fs_nil => None
  | fs_cons l' e fs' => if Nat.eqb l l' then Some e else lookup_first l fs'
  | fs_meth l' e fs' => if Nat.eqb l l' then Some e else lookup_first l fs'
  end.

(* A record's method markers only steer typing (T_Obj); running a record, and
   a spread or restrict of it, ignore them, and the record they build is plain. *)
Fixpoint fs_plain (fs : fields) : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l e fs' => fs_cons l e (fs_plain fs')
  | fs_meth l e fs' => fs_cons l e (fs_plain fs')
  end.

Fixpoint no_meth (fs : fields) : bool :=
  match fs with
  | fs_nil => true
  | fs_cons _ _ fs' => no_meth fs'
  | fs_meth _ _ _ => false
  end.

(* A spread sets the first field labeled [l] to [v] when there is one, and puts
   [l: v] in front otherwise; a restrict takes the first [l] out.  Both look
   at the record, not its type: the types make the two cases agree. *)
Fixpoint fs_replace (l : label) (v : exp) (fs : fields) {struct fs} : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l' e fs' =>
      if Nat.eqb l l' then fs_cons l' v fs' else fs_cons l' e (fs_replace l v fs')
  | fs_meth l' e fs' =>
      if Nat.eqb l l' then fs_cons l' v fs' else fs_meth l' e (fs_replace l v fs')
  end.

Definition fs_set (l : label) (v : exp) (fs : fields) : fields :=
  match lookup_first l fs with
  | Some _ => fs_replace l v fs
  | None => fs_cons l v fs
  end.

Fixpoint fs_drop (l : label) (fs : fields) {struct fs} : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l' e fs' =>
      if Nat.eqb l l' then fs' else fs_cons l' e (fs_drop l fs')
  | fs_meth l' e fs' =>
      if Nat.eqb l l' then fs' else fs_meth l' e (fs_drop l fs')
  end.

(* The first [l] of a row: its type and the row without it.  Entries of other
   labels are skipped, and a [Maybe] entry is a present [l] only when its
   presence is [Unit]. *)
Fixpoint rmf (l : label) (R : row) {struct R} : option (typ * row) :=
  match R with
  | row_Empty | row_Var _ => None
  | row_Ext l' T R' =>
      if Nat.eqb l l' then Some (T, R')
      else match rmf l R' with
           | Some (T0, R0) => Some (T0, row_Ext l' T R0)
           | None => None
           end
  | row_Maybe l' P T R' =>
      if Nat.eqb l l' then (if is_unit P then Some (T, R') else None)
      else match rmf l R' with
           | Some (T0, R0) => Some (T0, row_Maybe l' P T R0)
           | None => None
           end
  end.

Definition rm (l : label) (R : row) (T : typ) (R' : row) : Prop :=
  rmf l R = Some (T, R').

(* The value restriction (ADR 0027): a [let] generalizes its binding only when
   the bound term is a syntactic value, one whose evaluation does no work: unit,
   a literal, a name, a function, or a record of those.  (The checker's
   builtins are names here; variants and spreads join with their phases.)  A
   recursive group of functions around a value is one too, as in ML's
   nonexpansive terms: unrolling the group only rewrites it.  That case is what
   lets a name bound to the unrolled group stay generalizable after
   substitution.  So is the coercion of a value, the [float(n)] elaboration
   writes where the checker widens a literal, the [fold] of a value, and a
   spread of a value onto a value, as in the checker's [is_syntactic_value]. *)
Fixpoint is_gen_value (e : exp) {struct e} : bool :=
  match e with
  | e_fvar_b _ | e_fvar_f _ | e_num _ | e_dec _ | e_true | e_false
  | e_unit | e_str _ | e_abs _ => true
  | e_rec fs => is_gen_fields fs
  | e_letrec fs e2 => is_gen_fields fs && is_gen_value e2
  | e_tofloat e1 => is_gen_value e1
  | e_fold e1 => is_gen_value e1
  | e_unfold e1 => is_gen_value e1
  | e_con _ _ e1 => is_gen_value e1
  | e_spread e1 _ e2 => is_gen_value e1 && is_gen_value e2
  | _ => false
  end
with is_gen_fields (fs : fields) {struct fs} : bool :=
  match fs with
  | fs_nil => true
  | fs_cons _ e fs' => is_gen_value e && is_gen_fields fs'
  | fs_meth _ e fs' => is_gen_value e && is_gen_fields fs'
  end.

(* A [let] of a function or a bare numeral generalizes the variables of its
   type whatever their sort.  Any other value leaves its
   [Literal] variables shared, still open to [Float], as the checker does
   (ADR 0038, the numeral-let addendum): [lit_pinned] says that no variable
   the [let] quantifies, the set [V], has the sort [Literal] in [k]. *)
Definition let_open (e : exp) : bool :=
  match e with
  | e_abs _ | e_num _ => true
  | _ => false
  end.

Lemma let_open_subst : forall u x e, let_open (subst_exp u x e) = false -> let_open e = false.
Proof. intros u x e. destruct e; simpl; auto. Qed.

Definition lit_pinned (e : exp) (V : atoms) (k : sort_fn) : Prop :=
  let_open e = false -> forall a, a `in` V -> k a <> k_Literal.

(* The members of a recursive group are functions, as in the checker, where a
   binding is recursive exactly when its value is a [program(..)] literal
   (ADR 0003). *)
Fixpoint fs_labels (fs : fields) : list label :=
  match fs with
  | fs_nil => nil
  | fs_cons l _ fs' | fs_meth l _ fs' => l :: fs_labels fs'
  end.

(* A recursive group is a run of functions under distinct labels: unrolled, it
   becomes a record literal, whose labels T_Record asks to be distinct. *)
Inductive fn_group : fields -> Prop :=
 | fg_nil : fn_group fs_nil
 | fg_cons : forall l e fs, fn_group fs -> ~ In l (fs_labels fs) -> fn_group (fs_cons l (e_abs e) fs).

#[export] Hint Constructors fn_group : core.
