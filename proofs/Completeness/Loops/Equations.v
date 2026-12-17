(* The program's own type equations, generated from its text
   (docs/archive/phase7-proof-plan.md, stage 7.8bf, slice S1).

   Statement A's one named hypothesis speaks of loops among these equations,
   so this file is the program side of it and must stay free of algorithm W:
   it imports the syntax and the typing rules' helpers only, never the
   inference algorithm, its unifiers or its substitutions.

   There is one unknown per position of the let-expanded program.  A position
   is a path to a node and a role at that node.  A path lists child indices
   from the node up to the root, so the [i]th child of [u] is [i :: u].  A use
   of a generalized [let]'s name regenerates the bound value's equations under
   the use's own path, so each instance of a scheme holds its own copy; a
   monomorphic binder (a parameter, a non-value [let], a match payload, a
   recursive group inside itself) stands for one shared type.

   [cgen] returns the equations the typing rules impose ([hard]) and, for
   every spread node of the expansion, its held triple [(pi, phi, nu)]: the
   base's entry presence and field, and the value's type ([held]). *)

Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Stdlib.Lists.List.
Import ListNotations.

Inductive grole : Set :=
  | ro_ty
  | ro_arg
  | ro_res
  | ro_pres
  | ro_fld
  | ro_rest
  | ro_opnd
  | ro_par (j : nat)
  | ro_tail.

Definition gpath : Set := list nat.
Definition gpos : Set := (gpath * grole)%type.

(* [gfld R l], [gpres R l] and [grest R l] are the field, the presence and
   the rest of label [l] in the row [R], the parts a row splits into at [l].
   There is no [Mu]: a program names no recursive type, and the knot of a
   recursive value is a loop of these equations. *)
Inductive gty : Set :=
  | gt_Int
  | gt_Float
  | gt_Bool
  | gt_Unit
  | gt_String
  | gt_Arrow (A B : gty)
  | gt_Record (R : grow)
  | gt_Var (p : gpos)
  | gt_Grp (w : gdecl) (A : gty)
  | gfld (R : grow) (l : label)
  | gpres (R : grow) (l : label)
with grow : Set :=
  | gw_Empty
  | gw_Var (p : gpos)
  | gw_Ext (l : label) (T : gty) (R : grow)
  | gw_Maybe (l : label) (P T : gty) (R : grow)
  | grest (R : grow) (l : label).

Definition geq : Set := (gty * gty)%type.
Definition gheld : Set := (gty * gty * gty)%type.

Record geqs : Set := mkG { hard : list geq ; held : list gheld }.

Definition gnil : geqs := mkG nil nil.
Definition gapp (a b : geqs) : geqs := mkG (hard a ++ hard b) (held a ++ held b).
Definition ghard (es : list geq) : geqs := mkG es nil.

Definition tv (u : gpath) : gty := gt_Var (u, ro_ty).
Definition pv (u : gpath) (r : grole) : gty := gt_Var (u, r).
Definition rv (u : gpath) (r : grole) : grow := gw_Var (u, r).

(* Tag groups, as Calculus/Defs.v spells them over [typ]. *)
Fixpoint gspine (As : list gty) : gty :=
  match As with
  | nil => gt_Unit
  | A :: As' => gt_Arrow A (gspine As')
  end.

Definition gslot_ty (w : gdecl) (As : list gty) (c : nat) : gty :=
  match c with
  | 0 => gt_Grp w (gspine As)
  | 1 => gt_Int
  | 2 => gt_Float
  | 3 => gt_Bool
  | 4 => gt_Unit
  | 5 => gt_String
  | _ => nth (c - 6) As gt_Unit
  end.

Fixpoint gslots_row (w : gdecl) (As : list gty) (i : label) (cs : list nat) : grow :=
  match cs with
  | nil => gw_Empty
  | c :: cs' => gw_Ext i (gslot_ty w As c) (gslots_row w As (S i) cs')
  end.

Definition gtag_payload (w : gdecl) (As : list gty) (tg : nat) : gty :=
  match nth_error (gtags w) tg with
  | Some nil | None => gt_Unit
  | Some cs => gt_Record (gslots_row w As 0 cs)
  end.

Definition gnparams (w : gdecl) : nat :=
  fold_right (fun cs a => fold_right (fun c b => Nat.max (c - 5) b) a cs) 0 (gtags w).

Definition gpars (u : gpath) (k : nat) : list gty :=
  map (fun j => pv u (ro_par j)) (seq 0 k).

(* The row of a literal's fields, each at its own node's type, ending in [tl]. *)
Fixpoint fs_grow (fs : fields) (u : gpath) (i : nat) (tl : grow) : grow :=
  match fs with
  | fs_nil => tl
  | fs_cons l _ fs' | fs_meth l _ fs' => gw_Ext l (tv (i :: u)) (fs_grow fs' u (S i) tl)
  end.

Inductive gbind : Set :=
  | gb_mono (T : gty)
  | gb_poly (copy : gpath -> geqs).

Definition gsel (o : bop) (A : gty) : gty :=
  match kind o with k_cmp => gt_Bool | _ => A end.

(* [env] maps de Bruijn index [k] to its binder.  The equations of node [u]:
   - a generalized [let] keeps its definition's copy at [0 :: u] and binds
     the name to the function that makes a copy at any path;
   - a recursive group is one record of its members' types, monomorphic
     inside, copied per use in the body_equations;
   - a spread [{...e1, l: e2}] reads the base as [{l^pi: phi | rho}] and holds
     [(pi, phi, nu)]; a base that lacks [l] (T_SpreadL) is the case where the
     row forces [pi] to [Bool];
   - a method field's type is a function of the literal's receiver, its
     fields followed by the row [ro_tail] a use adds (T_Obj);
   - [fold] and [unfold] relate a type to its unrolling, one infinite tree;
   - sorts (literals, operators' Numeric/Quot/Eq) are not equations. *)
Fixpoint cgen (env : list gbind) (u : gpath) (e : exp) {struct e} : geqs :=
  match e with
  | e_fvar_b k =>
      match nth_error env k with
      | Some (gb_mono T) => ghard [(tv u, T)]
      | Some (gb_poly copy) => copy u
      | None => gnil
      end
  | e_fvar_f _ | e_num _ => gnil
  | e_dec _ => ghard [(tv u, gt_Float)]
  | e_true | e_false => ghard [(tv u, gt_Bool)]
  | e_unit => ghard [(tv u, gt_Unit)]
  | e_str _ => ghard [(tv u, gt_String)]
  | e_abs b =>
      gapp (ghard [(tv u, gt_Arrow (pv u ro_arg) (tv (0 :: u)))])
           (cgen (gb_mono (pv u ro_arg) :: env) (0 :: u) b)
  | e_app e1 e2 =>
      gapp (ghard [(tv (0 :: u), gt_Arrow (tv (1 :: u)) (tv u))])
           (gapp (cgen env (0 :: u) e1) (cgen env (1 :: u) e2))
  | e_let e1 e2 =>
      let b := if is_gen_value e1 then gb_poly (fun v => cgen env v e1)
               else gb_mono (tv (0 :: u)) in
      gapp (ghard [(tv u, tv (1 :: u))])
           (gapp (cgen env (0 :: u) e1) (cgen (b :: env) (1 :: u) e2))
  | e_letrec fs e2 =>
      let grp := fun v =>
        gapp (ghard [(tv v, gt_Record (fs_grow fs v 0 gw_Empty))])
             (cgen_fields (gb_mono (tv v) :: env) v (fs_grow fs v 0 gw_Empty) 0 fs) in
      gapp (ghard [(tv u, tv (1 :: u))])
           (gapp (grp (0 :: u)) (cgen (gb_poly grp :: env) (1 :: u) e2))
  | e_rec fs =>
      gapp (ghard [(tv u, gt_Record (fs_grow fs u 0 gw_Empty))])
           (cgen_fields env u (fs_grow fs u 0 (rv u ro_tail)) 0 fs)
  | e_proj e1 l =>
      gapp (ghard [(tv (0 :: u), gt_Record (gw_Ext l (tv u) (rv u ro_rest)))])
           (cgen env (0 :: u) e1)
  | e_restrict e1 l =>
      gapp (ghard [(tv (0 :: u), gt_Record (gw_Ext l (pv u ro_fld) (rv u ro_rest)));
                   (tv u, gt_Record (rv u ro_rest))])
           (cgen env (0 :: u) e1)
  | e_ite e1 e2 e3 =>
      gapp (ghard [(tv (0 :: u), gt_Bool); (tv (1 :: u), tv u); (tv (2 :: u), tv u)])
           (gapp (cgen env (0 :: u) e1) (gapp (cgen env (1 :: u) e2) (cgen env (2 :: u) e3)))
  | e_bin e1 o e2 =>
      gapp (ghard [(tv (0 :: u), pv u ro_opnd); (tv (1 :: u), pv u ro_opnd);
                   (tv u, gsel o (pv u ro_opnd))])
           (gapp (cgen env (0 :: u) e1) (cgen env (1 :: u) e2))
  | e_tofloat e1 => gapp (ghard [(tv u, gt_Float)]) (cgen env (0 :: u) e1)
  | e_con w tg e1 =>
      let As := gpars u (gnparams w) in
      gapp (ghard [(tv (0 :: u), gtag_payload w As tg); (tv u, gt_Grp w (gspine As))])
           (cgen env (0 :: u) e1)
  | e_match w e1 ars =>
      let As := gpars u (gnparams w) in
      gapp (ghard [(tv (0 :: u), gt_Grp w (gspine As))])
           (gapp (cgen env (0 :: u) e1) (cgen_arms env u w As 1 ars))
  | e_spread e1 l e2 =>
      gapp (mkG [(tv (0 :: u), gt_Record (gw_Maybe l (pv u ro_pres) (pv u ro_fld) (rv u ro_rest)));
                 (tv u, gt_Record (gw_Ext l (tv (1 :: u)) (rv u ro_rest)))]
                [(pv u ro_pres, pv u ro_fld, tv (1 :: u))])
           (gapp (cgen env (0 :: u) e1) (cgen env (1 :: u) e2))
  | e_fold e1 | e_unfold e1 => gapp (ghard [(tv u, tv (0 :: u))]) (cgen env (0 :: u) e1)
  end
with cgen_fields (env : list gbind) (u : gpath) (rs : grow) (i : nat) (fs : fields) {struct fs}
  : geqs :=
  match fs with
  | fs_nil => gnil
  | fs_cons _ e fs' => gapp (cgen env (i :: u) e) (cgen_fields env u rs (S i) fs')
  | fs_meth _ e fs' =>
      gapp (ghard [(tv (i :: u), gt_Arrow (gt_Record rs) (pv (i :: u) ro_res))])
           (gapp (cgen env (i :: u) e) (cgen_fields env u rs (S i) fs'))
  end
with cgen_arms (env : list gbind) (u : gpath) (w : gdecl) (As : list gty) (i : nat) (ars : arms)
  {struct ars} : geqs :=
  match ars with
  | arms_nil => gnil
  | arms_else e => gapp (ghard [(tv (i :: u), tv u)]) (cgen env (i :: u) e)
  | arms_cons tg e ars' =>
      gapp (ghard [(tv (i :: u), tv u)])
           (gapp (cgen (gb_mono (gtag_payload w As tg) :: env) (i :: u) e)
                 (cgen_arms env u w As (S i) ars'))
  end.

Definition cgen_prog (e : exp) : geqs := cgen nil nil e.

(* Examples.  [two_spreads] is 7.8v's program: a function of [s1 s2 x y]
   that spreads [next: y] onto [s1] and [next: x] onto [s2], then joins [y]
   with [s2] and [x] with [{w: s1}] through two [if]s.  Its two held triples
   reference each other: the first's field [phi1] is held equal to [y], which
   is [s2] = [{next^pi2: phi2 | ..}]; the second's [phi2] is held equal to
   [x] = [{w: s1}], and [s1] = [{next^pi1: phi1 | ..}]. *)
Module LoopExamples.

Definition bv (k : nat) : exp := e_fvar_b k.
Definition one : exp := e_num (BinNums.Zpos BinNums.xH).

Definition l_next : label := 0.
Definition l_w : label := 5.

Definition two_spreads : exp :=
  e_abs (e_abs (e_abs (e_abs
    (e_rec (fs_cons 1 (e_spread (bv 3) l_next (bv 0))
           (fs_cons 2 (e_spread (bv 2) l_next (bv 1))
           (fs_cons 3 (e_ite e_true (bv 0) (bv 2))
           (fs_cons 4 (e_ite e_true (bv 1) (e_rec (fs_cons l_w (bv 3) fs_nil)))
            fs_nil)))))))).

Definition body_equations : gpath := [0; 0; 0; 0].
Definition s1 : gty := pv [] ro_arg.
Definition s2 : gty := pv [0] ro_arg.
Definition x : gty := pv [0; 0] ro_arg.
Definition y : gty := pv [0; 0; 0] ro_arg.
Definition sp1 : gpath := 0 :: body_equations.
Definition sp2 : gpath := 1 :: body_equations.

Example two_spreads_held :
  held (cgen_prog two_spreads) =
    [(pv sp1 ro_pres, pv sp1 ro_fld, tv (1 :: sp1));
     (pv sp2 ro_pres, pv sp2 ro_fld, tv (1 :: sp2))].
Proof. reflexivity. Qed.

Ltac in_list_equations := cbn; repeat (first [ left; reflexivity | right ]).

Example two_spreads_links :
  Forall (fun q => In q (hard (cgen_prog two_spreads)))
    [(tv (0 :: sp1), s1);
     (tv (0 :: sp1), gt_Record (gw_Maybe l_next (pv sp1 ro_pres) (pv sp1 ro_fld) (rv sp1 ro_rest)));
     (tv (1 :: sp1), y);
     (tv (0 :: sp2), s2);
     (tv (0 :: sp2), gt_Record (gw_Maybe l_next (pv sp2 ro_pres) (pv sp2 ro_fld) (rv sp2 ro_rest)));
     (tv (1 :: sp2), x);
     (tv (1 :: 2 :: body_equations), y); (tv (1 :: 2 :: body_equations), tv (2 :: body_equations));
     (tv (2 :: 2 :: body_equations), s2); (tv (2 :: 2 :: body_equations), tv (2 :: body_equations));
     (tv (1 :: 3 :: body_equations), x); (tv (1 :: 3 :: body_equations), tv (3 :: body_equations));
     (tv (2 :: 3 :: body_equations), gt_Record (gw_Ext l_w (tv (0 :: 2 :: 3 :: body_equations)) gw_Empty));
     (tv (2 :: 3 :: body_equations), tv (3 :: body_equations));
     (tv (0 :: 2 :: 3 :: body_equations), s1)].
Proof. repeat (apply Forall_cons; [ in_list_equations | ]). apply Forall_nil. Qed.

Definition presences (E : geqs) : list gty := map (fun '(p, _, _) => p) (held E).

(* A generalized [let] of a spreading function: the definition and each of
   the two uses get their own copy of the held triple. *)
Definition poly_let : exp :=
  e_let (e_abs (e_spread (bv 0) l_next one))
        (e_rec (fs_cons 1 (e_app (bv 0) (e_rec fs_nil))
               (fs_cons 2 (e_app (bv 0) (e_rec (fs_cons l_next one fs_nil))) fs_nil))).

Example poly_let_copies :
  presences (cgen_prog poly_let) =
    [pv [0; 0] ro_pres; pv [0; 0; 0; 1] ro_pres; pv [0; 0; 1; 1] ro_pres].
Proof. reflexivity. Qed.

(* A [let] of an application is not a value (T_LetMono): its one triple is
   shared by both uses. *)
Definition mono_let : exp :=
  e_let (e_app (e_abs (e_spread (bv 0) l_next one)) (e_rec fs_nil))
        (e_rec (fs_cons 1 (bv 0) (fs_cons 2 (bv 0) fs_nil))).

Example mono_let_shared : presences (cgen_prog mono_let) = [pv [0; 0; 0] ro_pres].
Proof. reflexivity. Qed.

(* A recursive group whose member spreads and calls itself: the group is
   monomorphic inside (the self call reads the copy's own root) and copied
   per use in the body_equations. *)
Definition group : exp :=
  e_letrec (fs_cons 0 (e_abs (e_spread (bv 0) 1 (e_app (e_proj (bv 1) 0) (bv 0)))) fs_nil)
    (e_rec (fs_cons 2 (e_app (e_proj (bv 0) 0) (e_rec fs_nil))
           (fs_cons 3 (e_app (e_proj (bv 0) 0) (e_rec fs_nil)) fs_nil))).

Example group_copies :
  presences (cgen_prog group) =
    [pv [0; 0; 0] ro_pres; pv [0; 0; 0; 0; 0; 1] ro_pres; pv [0; 0; 0; 0; 1; 1] ro_pres].
Proof. reflexivity. Qed.

Example group_self_mono :
  In (tv [0; 0; 1; 0; 0; 0; 0; 0; 1], tv [0; 0; 0; 1]) (hard (cgen_prog group)).
Proof. in_list_equations. Qed.

(* A literal with a method (T_Obj): the method's type is a function of the
   receiver, the literal's fields followed by the row a use adds. *)
Definition obj : exp := e_rec (fs_meth 0 (e_abs (e_proj (bv 0) 1)) (fs_cons 1 one fs_nil)).

Example obj_receiver :
  In (tv [0], gt_Arrow (gt_Record (gw_Ext 0 (tv [0]) (gw_Ext 1 (tv [1]) (rv [] ro_tail))))
                       (pv [0] ro_res))
     (hard (cgen_prog obj)).
Proof. in_list_equations. Qed.

End LoopExamples.
