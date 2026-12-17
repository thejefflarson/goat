(* Types and their substitution, free variables, sorts, schemes, contexts, generalization and tag groups. *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Stdlib.Lists.List.
Require Import Stdlib.Arith.Compare_dec.
Require Import Goat.Calculus.Num.
Require Import Goat.Calculus.Literals.
Require Import Goat.Calculus.Rows.

(* ================================================================== *)
(* Type / row variable substitution (section 5).                       *)
(* A substitution is a pair of total maps; applied homomorphically.    *)
(* ================================================================== *)

Definition tsub := typvar -> typ.
Definition rsub := rowvar -> row.

Fixpoint ap_typ (st : tsub) (sr : rsub) (T : typ) {struct T} : typ :=
  match T with
  | typ_Int => typ_Int
  | typ_Float => typ_Float
  | typ_Bool => typ_Bool
  | typ_Unit => typ_Unit
  | typ_String => typ_String
  | typ_Arrow A B => typ_Arrow (ap_typ st sr A) (ap_typ st sr B)
  | typ_Record R => typ_Record (ap_row st sr R)
  | typ_Var a => st a
  | typ_Bvar i => typ_Bvar i
  | typ_Mu B => typ_Mu (ap_typ st sr B)
  | typ_Grp w A => typ_Grp w (ap_typ st sr A)
  end
with ap_row (st : tsub) (sr : rsub) (R : row) {struct R} : row :=
  match R with
  | row_Empty => row_Empty
  | row_Var r => sr r
  | row_Ext l T R' => row_Ext l (ap_typ st sr T) (ap_row st sr R')
  | row_Maybe l P T R' =>
      row_Maybe l (ap_typ st sr P) (ap_typ st sr T) (ap_row st sr R')
  end.

Definition idt : tsub := fun a => typ_Var a.
Definition idr : rsub := fun r => row_Var r.

(* ================================================================== *)
(* Recursive types (ADR 0037, decision 3).  [typ_Mu B] binds the index    *)
(* 0 of its body [B] with a de Bruijn index; type and row variables stay    *)
(* atoms.  [open_typ k U T] replaces the index [k] of [T] by [U] and         *)
(* lowers the indices above it, so [open_typ 0 (typ_Mu B) B] is the          *)
(* unrolling of [typ_Mu B].  [lct k T] says every index of [T] is bound by   *)
(* one of [k] enclosing mus.                                                  *)
(* ================================================================== *)

Fixpoint open_typ (k : nat) (U : typ) (T : typ) {struct T} : typ :=
  match T with
  | typ_Int => typ_Int
  | typ_Float => typ_Float
  | typ_Bool => typ_Bool
  | typ_Unit => typ_Unit
  | typ_String => typ_String
  | typ_Arrow A B => typ_Arrow (open_typ k U A) (open_typ k U B)
  | typ_Record R => typ_Record (open_row k U R)
  | typ_Var a => typ_Var a
  | typ_Bvar n =>
      match lt_eq_lt_dec n k with
      | inleft (left _) => typ_Bvar n
      | inleft (right _) => U
      | inright _ => typ_Bvar (n - 1)
      end
  | typ_Mu B => typ_Mu (open_typ (S k) U B)
  | typ_Grp w A => typ_Grp w (open_typ k U A)
  end
with open_row (k : nat) (U : typ) (R : row) {struct R} : row :=
  match R with
  | row_Empty => row_Empty
  | row_Var r => row_Var r
  | row_Ext l T R' => row_Ext l (open_typ k U T) (open_row k U R')
  | row_Maybe l P T R' =>
      row_Maybe l (open_typ k U P) (open_typ k U T) (open_row k U R')
  end.

Fixpoint lct (k : nat) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Int | typ_Float | typ_Bool | typ_Unit | typ_String | typ_Var _ => True
  | typ_Arrow A B => lct k A /\ lct k B
  | typ_Record R => lcr k R
  | typ_Bvar n => n < k
  | typ_Mu B => lct (S k) B
  | typ_Grp _ A => lct k A
  end
with lcr (k : nat) (R : row) {struct R} : Prop :=
  match R with
  | row_Empty | row_Var _ => True
  | row_Ext _ T R' => lct k T /\ lcr k R'
  | row_Maybe _ P T R' => lct k P /\ lct k T /\ lcr k R'
  end.

(* A substitution is locally closed when no image has a free index; only
   then does it commute with unrolling ([ap_open_mut], Calculus/Rows.v). *)
Definition lc_sub (st : tsub) (sr : rsub) : Prop :=
  (forall a, lct 0 (st a)) /\ (forall r, lcr 0 (sr r)).

(* Guarded recursion, mirroring ADR 0032: every mention of the index [k] sits
   under a record field and under a function type.  [r] and [f] record whether
   the traversal has passed one of each.  (A variant payload will guard on its
   own once variants join the calculus.) *)
Fixpoint gd (r f : bool) (k : nat) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Int | typ_Float | typ_Bool | typ_Unit | typ_String | typ_Var _ => True
  | typ_Arrow A B => gd r true k A /\ gd r true k B
  | typ_Record R => gdr true f k R
  | typ_Bvar n => n = k -> r = true /\ f = true
  | typ_Mu B => gd r f (S k) B
  | typ_Grp _ A => gd true true k A
  end
with gdr (r f : bool) (k : nat) (R : row) {struct R} : Prop :=
  match R with
  | row_Empty | row_Var _ => True
  | row_Ext _ T R' => gd r f k T /\ gdr r f k R'
  | row_Maybe _ P T R' =>
      gd r f k P /\ (is_abs P = true \/ gd r f k T) /\ gdr r f k R'
  end.

Definition guarded (B : typ) : Prop := gd false false 0 B.

(* ================================================================== *)
(* Free type / row variables, as computable finite [atoms] sets        *)
(* (section 5).  Type variables live at [typ_Var]; row variables at     *)
(* [row_Var]; the recursions cross because a record carries a row and a  *)
(* row field carries a type.                                             *)
(* ================================================================== *)

Fixpoint ftv_typ (T : typ) {struct T} : atoms :=
  match T with
  | typ_Int => {}
  | typ_Float => {}
  | typ_Bool => {}
  | typ_Unit => {}
  | typ_String => {}
  | typ_Arrow A B => ftv_typ A `union` ftv_typ B
  | typ_Record R => ftv_row R
  | typ_Var a => {{a}}
  | typ_Bvar _ => {}
  | typ_Mu B => ftv_typ B
  | typ_Grp _ A => ftv_typ A
  end
with ftv_row (R : row) {struct R} : atoms :=
  match R with
  | row_Empty => {}
  | row_Var _ => {}
  | row_Ext _ T R' => ftv_typ T `union` ftv_row R'
  | row_Maybe _ P T R' => ftv_typ P `union` (ftv_typ T `union` ftv_row R')
  end.

Fixpoint frv_typ (T : typ) {struct T} : atoms :=
  match T with
  | typ_Int => {}
  | typ_Float => {}
  | typ_Bool => {}
  | typ_Unit => {}
  | typ_String => {}
  | typ_Arrow A B => frv_typ A `union` frv_typ B
  | typ_Record R => frv_row R
  | typ_Var _ => {}
  | typ_Bvar _ => {}
  | typ_Mu B => frv_typ B
  | typ_Grp _ A => frv_typ A
  end
with frv_row (R : row) {struct R} : atoms :=
  match R with
  | row_Empty => {}
  | row_Var s => {{s}}
  | row_Ext _ T R' => frv_typ T `union` frv_row R'
  | row_Maybe _ P T R' => frv_typ P `union` (frv_typ T `union` frv_row R')
  end.

(* Membership wrappers: the metatheory is phrased with these predicates, and
   their proofs [unfold] to a finite-set membership that [fsetdec] discharges. *)
Definition Ftv_typ (T : typ) (a : typvar) : Prop := a `in` ftv_typ T.
Definition Frv_typ (T : typ) (r : rowvar) : Prop := r `in` frv_typ T.

(* ================================================================== *)
(* Sorts (ADR 0037, phases 2 and 6).  A type variable has a sort: [Any]   *)
(* stands for any type, [Eq] for a type with no function inside it,        *)
(* [Numeric] and [Literal] for [Int] or [Float].  A [Literal] variable is   *)
(* also [Numeric] and a [Numeric] one also [Eq], so one sort is finer than  *)
(* another when its variables may stand wherever the other is asked.  The sort of  *)
(* a free variable comes from a kinding environment [denv], a total map    *)
(* that is [Any] outside a finite support; a quantified variable's sort    *)
(* is recorded in its scheme.                                              *)
(* ================================================================== *)

Inductive sort : Set := k_Any | k_Eq | k_Numeric | k_Literal | k_Quot.

Inductive finer : sort -> sort -> Prop :=
 | finer_refl : forall k, finer k k
 | finer_any : forall k, finer k k_Any
 | finer_lit : forall k, k <> k_Quot -> finer k_Literal k
 | finer_numeric_eq : finer k_Numeric k_Eq
 | finer_quot_numeric : finer k_Quot k_Numeric
 | finer_quot_eq : finer k_Quot k_Eq.

#[export] Hint Resolve finer_refl finer_any finer_numeric_eq finer_quot_numeric finer_quot_eq : core.
#[export] Hint Extern 2 (finer k_Literal _) => apply finer_lit; discriminate : core.

Definition sort_fn := typvar -> sort.

(* A row variable has a kind too (ADR 0038, the row-variable amendment): a
   sort, which says what its fields must satisfy ([Eq] or [Numeric] when the
   record it tails is compared or does arithmetic), and the set of labels it
   lacks, which a spread that adds a field needs.  Like a type variable's sort
   it comes from the kinding environment, and a quantified row variable's kind
   is recorded in its scheme. *)
Record rkind : Type := RK { rk_sort : sort; rk_lacks : label -> bool }.

Definition rk_any : rkind := RK k_Any (fun _ => false).

Definition rkind_fn := rowvar -> rkind.

Definition rk_triv : rkind_fn := fun _ => rk_any.

Record denv : Type := DEnv { dsort : typvar -> sort; drk : rowvar -> rkind }.

Coercion dsort : denv >-> Funclass.

Definition gtags (w : gdecl) : list (list nat) := snd w.

Definition gdecl_eq_dec (w w' : gdecl) : {w = w'} + {w <> w'}.
Proof.
  decide equality;
    repeat (apply list_eq_dec; try apply Nat.eq_dec).
Defined.

(* [sat D k T]: T may stand where a variable of sort [k] stands.  A concrete
   [Int] or [Float] satisfies every sort; a variable satisfies the sorts its
   own (in [D]) is finer than.  A closed record whose fields all satisfy [k]
   satisfies [k], for [Numeric] (ADR 0012) and for [Eq] (ADR 0036), and is
   never [Literal]: a numeral is a number.  [String], [Bool] and [Unit] are
   [Eq] and [Any].  A function is neither.  A recursive type and a tag group
   are [Eq] when their parts are: inside a [mu] body a bound index counts as
   [Eq] (the recursion is the body itself), and a group is [Eq] when every
   parameter its declaration uses is ([spine_sat]); the group's own recursion
   and its concrete slots are [Eq] by themselves. *)
Fixpoint sat (D : denv) (k : sort) (T : typ) {struct T} : Prop :=
  match T with
  | typ_Int => match k with k_Quot => False | _ => True end
  | typ_Float => True
  | typ_Var a => finer (D a) k
  | typ_Record R =>
      match k with k_Any => True | k_Eq | k_Numeric | k_Quot => rsat D k R | k_Literal => False end
  | typ_String | typ_Bool | typ_Unit | typ_Bvar _ => k = k_Any \/ k = k_Eq
  | typ_Mu B => match k with k_Any => True | k_Eq => sat D k_Eq B | _ => False end
  | typ_Grp w A => match k with k_Any => True | k_Eq => spine_sat D w 0 A | _ => False end
  | typ_Arrow _ _ => k = k_Any
  end
with rsat (D : denv) (k : sort) (R : row) {struct R} : Prop :=
  match R with
  | row_Empty => True
  | row_Ext _ T R' => sat D k T /\ rsat D k R'
  | row_Var r => finer (rk_sort (drk D r)) k
  | row_Maybe _ P T R' => (P = typ_Bool \/ sat D k T) /\ rsat D k R'
  end
with spine_sat (D : denv) (w : gdecl) (j : nat) (A : typ) {struct A} : Prop :=
  match A with
  | typ_Arrow T A' =>
      ((exists cs, In cs (gtags w) /\ In (6 + j) cs) -> sat D k_Eq T) /\ spine_sat D w (S j) A'
  | typ_Unit => True
  | _ => False
  end.

(* [fsat T]: [T] is [Float], or a closed record of such, which is what [/]
   takes on records (ADR 0012): a quotient is a [Float]. *)
Fixpoint fsat (T : typ) {struct T} : Prop :=
  match T with
  | typ_Float => True
  | typ_Record R => rfsat R
  | _ => False
  end
with rfsat (R : row) {struct R} : Prop :=
  match R with
  | row_Empty => True
  | row_Ext _ T R' => fsat T /\ rfsat R'
  | _ => False
  end.

(* [rlacksD D l R]: the row [R] has no field labeled [l]; a row variable lacks
   what its kind in [D] says.  An absent entry ([Bool] presence) for [l] is no
   field, so it does not break the lack: a row variable that lacks [l] can be
   refined to [l^Bool : a | r'] and still lack it. *)
Fixpoint rlacksD (D : denv) (l : label) (R : row) {struct R} : bool :=
  match R with
  | row_Empty => true
  | row_Var r => rk_lacks (drk D r) l
  | row_Ext l' _ R' => negb (Nat.eqb l l') && rlacksD D l R'
  | row_Maybe l' P _ R' =>
      if Nat.eqb l l' then is_abs P && rlacksD D l R' else rlacksD D l R'
  end.

(* Conversion at a row environment.  [nfT D T] drops, from every row of [T]
   outside a [mu] (the contents of a tag group are normalized too), each entry whose presence is [Bool] and whose
   rest [D] says lacks its label: such an entry is no field ([req_abs] with the
   lack read from [D]).  [teqD D] is [teq] of the two normal forms, so it holds
   of every [teq] pair and also of an absent entry against its own tail when
   that tail is a row variable [D] gives the label to. *)
Fixpoint nfT (D : denv) (T : typ) {struct T} : typ :=
  match T with
  | typ_Arrow A B => typ_Arrow (nfT D A) (nfT D B)
  | typ_Record R => typ_Record (nfR D R)
  | typ_Grp w A => typ_Grp w (nfT D A)
  | _ => T
  end
with nfR (D : denv) (R : row) {struct R} : row :=
  match R with
  | row_Empty | row_Var _ => R
  | row_Ext l T R' => row_Ext l (nfT D T) (nfR D R')
  | row_Maybe l P T R' =>
      let R'' := nfR D R' in
      if is_abs P && rlacksD D l R'' then R'' else row_Maybe l (nfT D P) (nfT D T) R''
  end.

Definition teqD (D : denv) (T T' : typ) : Prop := teq (nfT D T) (nfT D T').

(* A row has a kind in [D]: it satisfies the sort and lacks the labels. *)
Definition rkok (D : denv) (K : rkind) (R : row) : Prop :=
  rsat D (rk_sort K) R /\ forall l, rk_lacks K l = true -> rlacksD D l R = true.

(* A substitution from one environment to another gives each variable a type
   of its sort, and each row variable a row of its kind. *)
Definition kres (D D' : denv) (st : tsub) : Prop := forall a, sat D' (D a) (st a).

Definition rkres (D D' : denv) (sr : rsub) : Prop := forall r, rkok D' (drk D r) (sr r).

(* The environment D, extended on V by the sorts k, and on Vr by the kinds rk. *)
Definition ext (D : denv) (V : atoms) (k : sort_fn) : denv :=
  DEnv (fun a => if AtomSetImpl.mem a V then k a else D a) (drk D).

Definition extr (D : denv) (Vr : atoms) (rk : rkind_fn) : denv :=
  DEnv (dsort D) (fun r => if AtomSetImpl.mem r Vr then rk r else drk D r).

(* Outside [S], every atom, as a type variable and as a row variable, is
   unconstrained. *)
Definition supp_ok (D : denv) (S : atoms) : Prop :=
  forall a, a `notin` S -> D a = k_Any /\ drk D a = rk_any.

Definition d_any : denv := DEnv (fun _ => k_Any) (fun _ => rk_any).

(* ================================================================== *)
(* Type schemes (section 5): a quantified set of type and row variables  *)
(* over a monotype body.  Quantified sets are finite [atoms]; a monotype  *)
(* scheme quantifies nothing.                                            *)
(* ================================================================== *)

Record scheme : Type := Sch {
  s_tq : atoms;
  s_rq : atoms;
  s_body : typ;
  s_sk : sort_fn;
  s_rk : rkind_fn
}.

Definition sch_mono (T : typ) : scheme := Sch {} {} T (fun _ => k_Any) (fun _ => rk_any).

(* Free variables of a scheme: free in the body and not quantified. *)
Definition ftv_sch (s : scheme) : atoms := AtomSetImpl.diff (ftv_typ (s_body s)) (s_tq s).
Definition frv_sch (s : scheme) : atoms := AtomSetImpl.diff (frv_typ (s_body s)) (s_rq s).

Definition Ftv_sch (s : scheme) (a : typvar) : Prop := a `in` ftv_sch s.
Definition Frv_sch (s : scheme) (r : rowvar) : Prop := r `in` frv_sch s.

(* ================================================================== *)
(* Contexts and their free variables (computable finite sets).          *)
(* ================================================================== *)

Definition ctx := list (var * scheme).

Fixpoint ftv_ctx (G : ctx) : atoms :=
  match G with
  | nil => {}
  | (_, s) :: G' => ftv_sch s `union` ftv_ctx G'
  end.

Fixpoint frv_ctx (G : ctx) : atoms :=
  match G with
  | nil => {}
  | (_, s) :: G' => frv_sch s `union` frv_ctx G'
  end.

Definition Ftv_ctx (G : ctx) (a : typvar) : Prop := a `in` ftv_ctx G.
Definition Frv_ctx (G : ctx) (r : rowvar) : Prop := r `in` frv_ctx G.

(* ================================================================== *)
(* Generic instance (section 5): [inst T s] says T is a generic instance   *)
(* of s -- T is the body with the quantified variables replaced by          *)
(* arbitrary monotypes/rows, the non-quantified (free) variables fixed.     *)
(* A monotype scheme has only itself as an instance.                        *)
(* ================================================================== *)

Definition inst (D : denv) (T : typ) (s : scheme) : Prop :=
  exists (st : tsub) (sr : rsub),
    (forall a, a `notin` s_tq s -> st a = typ_Var a) /\
    (forall r, r `notin` s_rq s -> sr r = row_Var r) /\
    T = ap_typ st sr (s_body s) /\
    (forall a, a `in` s_tq s -> sat D (s_sk s a) (st a)) /\
    (forall r, r `in` s_rq s -> rkok D (s_rk s r) (sr r)) /\
    lc_sub st sr.

(* ================================================================== *)
(* Generalization (section 5): quantify exactly the variables free in     *)
(* the type but not in the context.                                        *)
(* ================================================================== *)

Definition gen (G : ctx) (T : typ) (k : sort_fn) (rk : rkind_fn) : scheme :=
  Sch (AtomSetImpl.diff (ftv_typ T) (ftv_ctx G))
      (AtomSetImpl.diff (frv_typ T) (frv_ctx G))
      T k rk.

(* A [let] may keep some variables of its binding monomorphic by generalizing
   over the context extended with a binding of a type [Tm] that mentions them
   (ADR 0038, the numeral-let addendum).  Only the free variables of the
   extended context matter to [gen], never its names, so one fixed name serves
   every extension. *)
Definition pin_name : var := proj1_sig (atom_fresh empty).

Definition pin_ctx (Tm : typ) (G : ctx) : ctx := (pin_name ~ sch_mono Tm) ++ G.

Lemma ftv_pin_ctx : forall Tm G, ftv_ctx (pin_ctx Tm G) [=] ftv_typ Tm `union` ftv_ctx G.
Proof.
  intros Tm G. unfold pin_ctx. simpl. unfold ftv_sch. simpl. fsetdec.
Qed.

Lemma frv_pin_ctx : forall Tm G, frv_ctx (pin_ctx Tm G) [=] frv_typ Tm `union` frv_ctx G.
Proof.
  intros Tm G. unfold pin_ctx. simpl. unfold frv_sch. simpl. fsetdec.
Qed.

(* ================================================================== *)
(* Tag groups (docs/archive/closed-tags-plan.md).  A group is declared  *)
(* by [w : gdecl], a list of its tags in declaration order, each a list of *)
(* slot codes: 0 is the group itself (the recursion), 1 to 5 are the       *)
(* concrete types Int, Float, Bool, Unit, String, and [6 + j] is the       *)
(* group's implicit parameter [j] (a [_] in the declaration).  The type of *)
(* a value of the group is [typ_Grp w A], where [A] spells the parameters  *)
(* as the spine [spine Ts] = [(T0) -> (T1) -> ... -> Unit]: that reuses    *)
(* the arrow's congruence for the arguments, with no new list in [typ].    *)
(* A tag with no slots carries [Unit]; one with slots carries the closed   *)
(* record of them, labeled by position.                                     *)
(* ================================================================== *)

Fixpoint spine (Ts : list typ) : typ :=
  match Ts with
  | nil => typ_Unit
  | T :: Ts' => typ_Arrow T (spine Ts')
  end.

Definition slot_ty (w : gdecl) (Ts : list typ) (c : nat) : typ :=
  match c with
  | 0 => typ_Grp w (spine Ts)
  | 1 => typ_Int
  | 2 => typ_Float
  | 3 => typ_Bool
  | 4 => typ_Unit
  | 5 => typ_String
  | _ => nth (c - 6) Ts typ_Unit
  end.

Fixpoint slots_row (w : gdecl) (Ts : list typ) (i : label) (cs : list nat) : row :=
  match cs with
  | nil => row_Empty
  | c :: cs' => row_Ext i (slot_ty w Ts c) (slots_row w Ts (S i) cs')
  end.

Definition payload_ty (w : gdecl) (Ts : list typ) (cs : list nat) : typ :=
  match cs with
  | nil => typ_Unit
  | _ :: _ => typ_Record (slots_row w Ts 0 cs)
  end.

(* The payload type of tag [tg] of [w] at the parameters [Ts]; a tag outside
   the group has none (no construction of one types, see [T_Con]). *)
Definition tag_payload (w : gdecl) (Ts : list typ) (tg : nat) : typ :=
  match nth_error (gtags w) tg with
  | Some cs => payload_ty w Ts cs
  | None => typ_Unit
  end.

(* The arms of a match: the first arm for a tag, the else, and the tags the
   arms name.  A well-formed match names each tag at most once, names only
   tags of its group, and either has an else or names them all. *)
Fixpoint arms_find (tg : tagidx) (ars : arms) {struct ars} : option exp :=
  match ars with
  | arms_nil | arms_else _ => None
  | arms_cons tg' e ars' => if Nat.eqb tg tg' then Some e else arms_find tg ars'
  end.

Fixpoint arms_default (ars : arms) {struct ars} : option exp :=
  match ars with
  | arms_nil => None
  | arms_else e => Some e
  | arms_cons _ _ ars' => arms_default ars'
  end.

Fixpoint arms_idx (ars : arms) {struct ars} : list nat :=
  match ars with
  | arms_nil | arms_else _ => nil
  | arms_cons tg _ ars' => tg :: arms_idx ars'
  end.

Definition arms_wf (w : gdecl) (ars : arms) : Prop :=
  NoDup (arms_idx ars) /\
  (forall tg, In tg (arms_idx ars) -> tg < length (gtags w)) /\
  (arms_default ars <> None \/ forall tg, tg < length (gtags w) -> In tg (arms_idx ars)).
