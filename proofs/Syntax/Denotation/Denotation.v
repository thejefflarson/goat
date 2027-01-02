(* The denotation of a core-fragment parse tree as an Ott term, and its local
   closure (the denotation half of T1, ADR 0030). *)

From Stdlib Require Import String List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.IsoRecursive.
Require Import Goat.Calculus.Subst.
From Stdlib Require Import Lia.
Require Export Goat.Calculus.Literals.
Require Import Goat.Calculus.Num.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Precedence.Precedence.
Require Export Goat.Syntax.Denotation.Closing.
Require Export Goat.Syntax.Denotation.Blocks.
Open Scope string_scope.

(* A function with no parameters takes one hidden parameter, pinned to the unit
   value by comparing it with it, so its type is [Unit -> t], as the checker's
   function of no parameters is, and a call passes the unit value. *)
Definition unit_arg (s : termvar) (body : exp) : exp :=
  curry [s] (e_let (e_bin (e_fvar_f s) bop_eq e_unit) body).

Lemma lc_unit_arg : forall s body, lc body -> lc (unit_arg s body).
Proof.
  intros s body Hbody. unfold unit_arg. apply lc_curry.
  exact (conj (conj I I) (lc_at_mono body 0 1 (Nat.le_0_l 1) Hbody)).
Qed.

Lemma lc_apps : forall args f, lc f -> Forall lc args -> lc (apps f args).
Proof.
  intros args. induction args as [| a args IH]; intros f Hf Hargs; simpl.
  - exact Hf.
  - inversion Hargs as [| ? ? Ha Hrest]; subst.
    apply IH; [ split; assumption | assumption ].
Qed.

(* ---- the denotation ---- *)

(* [e?], whose kind types decide: [Tries.paint] gives it one and [Tries.untry]
   rewrites it (ADR 0051). No rule builds [e_unfold] otherwise. *)
Definition try_mark (e : exp) : exp := e_unfold e.

Definition starts_call (ts : list tree) : Prop :=
  match ts with Node R_call _ :: _ => True | _ => False end.

(* A receiver that is a name or a path of field accesses is repeated by a dot
   call; any other receiver is bound once to a hidden name (ADR 0031). *)
Fixpoint is_path (e : exp) : bool :=
  match e with
  | e_fvar_f _ => true
  | e_proj a _ => is_path a
  | _ => false
  end.

Fixpoint index_of (l : string) (tbl : list string) : nat :=
  match tbl with
  | [] => 0
  | l' :: tbl' => if String.eqb l l' then 0 else S (index_of l tbl')
  end.

Definition op_rule (o : bop) : rule :=
  match o with
  | bop_add => R_plus
  | bop_sub => R_minus
  | bop_mul => R_multiply
  | bop_div => R_divide
  | bop_fdiv => R_floor_divide
  | bop_rem => R_remainder
  | bop_lt => R_lt
  | bop_lte => R_lte
  | bop_gt => R_gt
  | bop_gte => R_gte
  | bop_eq => R_equal
  | bop_ne => R_not_equal
  end.

Definition op_text (o : bop) : string :=
  match o with
  | bop_add => "+"
  | bop_sub => "-"
  | bop_mul => "*"
  | bop_div => "/"
  | bop_fdiv => "//"
  | bop_rem => "%"
  | bop_lt => "<"
  | bop_lte => "<="
  | bop_gt => ">"
  | bop_gte => ">="
  | bop_eq => "=="
  | bop_ne => "!="
  end.

Definition op_tree (o : bop) : tree := Node (op_rule o) [Leaf (TSym (op_text o))].

Definition not_tree : tree := Node R_not_op [Leaf (TSym "not")].

(* The tree an operator of a run_precedence makes. *)
Definition lop_tree (o : lop) : tree :=
  match o with
  | L_or => Node R_or_op [Leaf (TSym "or")]
  | L_and => Node R_and_op [Leaf (TSym "and")]
  | L_bin o' => op_tree o'
  | L_not => not_tree
  end.

(* [-3] is one literal, as in lowering; any other [-x] is [0 - x]. *)
Definition bare_number (cs : list tree) : Prop :=
  exists c, cs = [Node R_number c].

(* A declaration whose value is exactly a function literal is a member of the
   block's recursive group (ADR 0003); a parenthesised function is a value. *)
Definition fn_value (cs : list tree) : bool :=
  match cs with Node R_function _ :: [] => true | _ => false end.

Definition is_fn_decl (d : tree) : bool :=
  match d with
  | Node R_declaration (_ :: _ :: Node R_value v :: _) => fn_value v
  | _ => false
  end.

Definition is_host_decl (d : tree) : bool :=
  match d with
  | Node R_declaration (_ :: _ :: Node R_foreign_decl _ :: _) => true
  | _ => false
  end.

Definition link_of (d : tree) (x : termvar) (v : exp) : blk_link :=
  if is_host_decl d then L_host x v else decl_link (is_fn_decl d) x v.

(* A multi-field spread is the nest of single ones, and a rest pattern with k
   labels is k restricts (ADR 0033). *)
Fixpoint spread_nest (b : exp) (fs : fields) {struct fs} : exp :=
  match fs with
  | fs_nil => b
  | fs_cons l e rest => spread_nest (e_spread b l e) rest
  | fs_meth l e rest => spread_nest (e_spread b l e) rest
  end.

Definition restricts (b : exp) (ls : list label) : exp := fold_left e_restrict ls b.

Lemma lc_spread_nest : forall fs b, lc b -> lcf fs -> lc (spread_nest b fs).
Proof.
  induction fs as [| l e rest IH | l e rest IH]; intros b Hb Hfs; simpl.
  - exact Hb.
  - destruct Hfs as [He Hrest].
    apply IH; [ exact (conj Hb He) | exact Hrest ].
  - destruct Hfs as [He Hrest].
    apply IH; [ exact (conj Hb He) | exact Hrest ].
Qed.

Lemma lc_restricts : forall ls b, lc b -> lc (restricts b ls).
Proof.
  induction ls as [| l ls IH]; intros b Hb; unfold restricts in *; simpl.
  - exact Hb.
  - apply IH. exact Hb.
Qed.

(* ---- the tag table: declarations read first, tags resolved by name ---- *)

(* A tag name to the group it belongs to (its slot codes, Calculus/Defs.v) and its
   position there. The first entry for a name wins. *)
Definition tagtab := list (string * (gdecl * nat)).

Fixpoint tag_lookup (tt : tagtab) (x : string) : option (gdecl * nat) :=
  match tt with
  | [] => None
  | (y, v) :: rest => if String.eqb x y then Some v else tag_lookup rest x
  end.

(* The names a program declares as foreign types (`image = foreign type "m"
   "n"`), which a foreign signature may then name. A foreign type is identified
   by its host name, the module and the name together: [fcanon] sends each
   declared name to the first name that declares the same host name, so two
   declarations of one host name are one type.

   The tags come from two tables: [own], the program's declarations, and [base],
   the prelude's. *)
Class TagTable := { own : tagtab; base : tagtab; ftys : list string; fcanon : string -> string }.

(* A program resolves a tag it writes with its own declarations first (ADR 0016). *)
Definition tags `{TagTable} : tagtab := (own ++ base)%list.

(* List syntax resolves with the prelude's first, so a program's own [Empty] or
   [Link] leaves [[a]] meaning the prelude's list. *)
Definition ltags `{TagTable} : tagtab := (base ++ own)%list.

Lemma tag_lookup_app_known : forall a b x,
  tag_lookup (a ++ b)%list x <> None <-> tag_lookup a x <> None \/ tag_lookup b x <> None.
Proof.
  induction a as [| [y v] a IH]; intros b x; simpl.
  - split; [ intros H; right; exact H | intros [H | H]; [ destruct (H eq_refl) | exact H ] ].
  - destruct (String.eqb x y).
    + split; intros _; [ left | ]; discriminate.
    + apply IH.
Qed.

(* Both orders declare the same names. *)
Lemma same_names : forall `{TagTable} x, tag_lookup ltags x <> None -> tag_lookup tags x <> None.
Proof.
  intros TT x. unfold tags, ltags. rewrite !tag_lookup_app_known. apply or_comm.
Qed.

#[global] Instance no_tags : TagTable :=
  {| own := []; base := []; ftys := []; fcanon := fun n => n |}.

Definition mk_tables_p (ptbl decls : tagtab) (ft : list string) (canon : string -> string)
  : TagTable :=
  {| own := decls; base := ptbl; ftys := ft; fcanon := canon |}.

(* One table, with no prelude for a program's tags to replace. *)
Definition mk_tables_c (tt : tagtab) (ft : list string) (canon : string -> string) : TagTable :=
  mk_tables_p [] tt ft canon.

Definition mk_tables (tt : tagtab) (ft : list string) : TagTable := mk_tables_c tt ft (fun n => n).

Definition mk_tags (tt : tagtab) : TagTable := mk_tables tt [].

Lemma tags_one : forall tt ft canon, @tags (mk_tables_c tt ft canon) = tt.
Proof. intros tt ft canon. apply List.app_nil_r. Qed.

(* The foreign type names [ft] the table lists, each its own type. *)
Definition FtsOk `{TT : TagTable} (ft : list string) : Prop :=
  incl ft ftys /\ forall n, In n ft -> fcanon n = n.

(* The group of the foreign type declared as [n]: one tag with no slots, named
   apart from every other foreign type by the codes of [n]. *)
Definition host_group (n : string) : gdecl :=
  (List.map Ascii.nat_of_ascii (String.list_ascii_of_string n), [nil]).

Lemma host_group_foreign : forall n, foreign_group (host_group n).
Proof. intros n. reflexivity. Qed.

Lemma host_group_inj : forall m n, host_group m = host_group n -> m = n.
Proof.
  intros m n H. unfold host_group in H. injection H as H.
  assert (Hl : String.list_ascii_of_string m = String.list_ascii_of_string n).
  { revert H. generalize (String.list_ascii_of_string m) (String.list_ascii_of_string n).
    intros a b. revert b. induction a as [| x a IH]; intros [| y b] H; try discriminate H.
    - reflexivity.
    - simpl in H. injection H as Hxy H. f_equal.
      + rewrite <- (Ascii.ascii_nat_embedding x), <- (Ascii.ascii_nat_embedding y). f_equal. exact Hxy.
      + exact (IH b H). }
  rewrite <- (String.string_of_list_ascii_of_string m), <- (String.string_of_list_ascii_of_string n).
  f_equal. exact Hl.
Qed.

(* The slot code of a payload type: 0 the group, 1 to 5 Int, Float (`Number`),
   Bool, Unit, String, and 6 + j the j-th `_` of the declaration. *)
Definition slot_of (g : option string) (name : string) : nat :=
  if match g with Some n => String.eqb n name | None => false end then 0
  else if String.eqb name "Int" then 1
  else if String.eqb name "Number" then 2
  else if String.eqb name "Bool" then 3
  else if String.eqb name "Unit" then 4
  else if String.eqb name "String" then 5
  else 0.

Definition type_slot (g : option string) (j : nat) (t : tree) : nat * nat :=
  match t with
  | Node R_infer_type _ => (6 + j, S j)
  | Node R_type_name [Leaf (TName n)] => (slot_of g n, j)
  | _ => (0, j)
  end.

Definition is_type_node (t : tree) : bool :=
  match t with
  | Node R_infer_type _ | Node R_type_name _ => true
  | _ => false
  end.

Fixpoint type_slots (g : option string) (j : nat) (ts : list tree) {struct ts} : list nat * nat :=
  match ts with
  | [] => ([], j)
  | t :: rest =>
      let (c, j1) := type_slot g j t in
      let (cs, j2) := type_slots g j1 rest in
      (c :: cs, j2)
  end.

Definition case_name (cs : list tree) : string :=
  match cs with Node R_name [Leaf (TName n)] :: _ => n | _ => "" end.

Fixpoint decl_cases (cs : list tree) : list (list tree) :=
  match cs with
  | [] => []
  | Node R_tag_case c :: rest => c :: decl_cases rest
  | _ :: rest => decl_cases rest
  end.

Definition decl_group (cs : list tree) : option string :=
  match cs with
  | _ :: Node R_group_name [Node R_name [Leaf (TName g)]] :: _ => Some g
  | _ => None
  end.

Fixpoint cases_slots (g : option string) (j : nat) (cases : list (list tree)) {struct cases}
  : list (string * list nat) :=
  match cases with
  | [] => []
  | c :: rest =>
      let (cs, j1) := type_slots g j (List.filter is_type_node c) in
      (case_name c, cs) :: cases_slots g j1 rest
  end.

(* A group's name as bytes: the declared group name, else the first case's name,
   so each declaration is its own group (a tag belongs to exactly one). *)
Definition decl_name (cs : list tree) (cases : list (string * list nat)) : list nat :=
  let n := match decl_group cs with
           | Some g => g
           | None => match cases with (c, _) :: _ => c | [] => ""%string end
           end in
  List.map Ascii.nat_of_ascii (String.list_ascii_of_string n).

(* What one `tag` declaration adds to the table. *)
Definition decl_entries (d : tree) : tagtab :=
  match d with
  | Node R_tag_decl cs =>
      let cases := cases_slots (decl_group cs) 0 (decl_cases cs) in
      let w : gdecl := (decl_name cs cases, List.map snd cases) in
      List.map (fun ic => (fst (snd ic), (w, fst ic)))
               (List.combine (List.seq 0 (List.length cases)) cases)
  | _ => []
  end.

Definition is_tag_decl (t : tree) : bool :=
  match t with Node R_tag_decl _ => true | _ => false end.

(* A tag's payload is the record of its slots, labelled by position. *)
Fixpoint slot_fields (i : nat) (es : list exp) : fields :=
  match es with
  | [] => fs_nil
  | e :: rest => fs_cons i e (slot_fields (S i) rest)
  end.

Definition payload (es : list exp) : exp := e_rec (slot_fields 0 es).

(* `[a, b]` is `Link(a, Link(b, Empty))`. *)
Fixpoint list_of (we : gdecl) (tge : nat) (wl : gdecl) (tgl : nat) (es : list exp) : exp :=
  match es with
  | [] => e_con we tge e_unit
  | e :: rest =>
      e_con wl tgl (e_rec (fs_cons 0 e (fs_cons 1 (list_of we tge wl tgl rest) fs_nil)))
  end.

(* An arm `Tag(a, b) then body` binds the payload to one variable and each name
   to its slot. *)
Fixpoint slot_lets (var_of : string -> termvar) (s : termvar) (i : nat) (xs : list string)
  (body : exp) {struct xs} : exp :=
  match xs with
  | [] => body
  | x :: rest =>
      e_let (e_proj (e_fvar_f s) i)
            (close_exp (var_of x) (slot_lets var_of s (S i) rest body))
  end.

(* An arm whose pattern is the boolean literal [b]. *)
Definition bool_arm (b : bool) (t : tree) : bool :=
  match t with
  | Node R_arm (Node R_literal_pattern
                  [Node R_boolean [Node R_true_lit [Leaf (TSym s)]]] :: _) =>
      b && String.eqb s "true"
  | Node R_arm (Node R_literal_pattern
                  [Node R_boolean [Node R_false_lit [Leaf (TSym s)]]] :: _) =>
      negb b && String.eqb s "false"
  | _ => false
  end.

(* Literal arms that name both `true` and `false` need no `else`: the last arm
   stands in for it (lowering's `covers_bool`). *)
Definition bool_cover (cs : list tree) : bool :=
  existsb (bool_arm true) cs && existsb (bool_arm false) cs.

(* A match on literals is a chain of equality tests on the scrutinee. *)
Definition lit_chain (subject : exp) (rows : list (exp * exp)) (els : exp) : exp :=
  fold_right (fun r tail => e_ite (e_bin subject bop_eq (fst r)) (snd r) tail) els rows.

Fixpoint fv_rows (rows : list (exp * exp)) : atoms :=
  match rows with
  | [] => AtomSetImpl.empty
  | r :: rest => fv_exp (fst r) `union` fv_exp (snd r) `union` fv_rows rest
  end.

Lemma lc_slot_fields : forall es i, Forall lc es -> lcf (slot_fields i es).
Proof.
  intros es i H. revert i.
  induction H as [| e es He Hes IH]; intros i; simpl; [ exact I | ].
  exact (conj He (IH (S i))).
Qed.

Lemma lc_payload : forall es, Forall lc es -> lc (payload es).
Proof. intros es H. exact (lc_slot_fields es 0 H). Qed.

Lemma lc_list_of : forall we tge wl tgl es,
  Forall lc es -> lc (list_of we tge wl tgl es).
Proof.
  intros we tge wl tgl es H.
  induction H as [| e es He Hes IH]; simpl; [ exact I | ].
  exact (conj He (conj IH I)).
Qed.

Lemma lc_slot_lets : forall var_of xs s i body,
  lc body -> lc (slot_lets var_of s i xs body).
Proof.
  intros var_of xs. induction xs as [| x xs IH]; intros s i body Hbody; simpl.
  - exact Hbody.
  - assert (Hclose : lc_at 1 (close_exp (var_of x) (slot_lets var_of s (S i) xs body)))
      by (apply (proj1 lc_close_mut); exact (IH s (S i) body Hbody)).
    exact (conj I Hclose).
Qed.

Lemma lc_lit_chain : forall subject rows els,
  lc subject -> Forall (fun r => lc (fst r) /\ lc (snd r)) rows -> lc els ->
  lc (lit_chain subject rows els).
Proof.
  intros subject rows els Hs Hrows Hels.
  induction Hrows as [| r rows [Hl Hb] Hrows IH]; simpl; [ exact Hels | ].
  exact (conj (conj Hs Hl) (conj Hb IH)).
Qed.

(* ---- loops: the fresh-name tail-recursive terms lowering builds ---- *)

(* The words the lexer reads as names: a rule that spells one out takes the name
   token, and the generated grammar also takes the keyword token of that spelling. *)
Definition word_tok (w : string) (k : tok) : Prop := k = TName w \/ k = TSym w.

(* The names a loop makes up are distinct, avoid the atoms [a] (the free
   variables of the parts the loop wraps) and the counter or item [i]. Lowering
   draws them from symbols no source name can spell. *)
Definition apart (a : atoms) (i : termvar) (ns : list termvar) : Prop :=
  NoDup ns /\ forall n, List.In n ns -> ~ AtomSetImpl.In n a /\ n <> i.

Lemma exists_apart : forall (a : atoms) (i : termvar) (k : nat),
  exists ns, length ns = k /\ apart a i ns.
Proof.
  intros a i k. induction k as [| k (ns & Hlen & Hnodup & Hns)].
  - exists []. split; [ reflexivity | split; [ apply NoDup_nil | intros n [] ] ].
  - destruct (atom_fresh (a `union` singleton i `union` atoms_of ns)) as [n Hn].
    exists (n :: ns). split; [ simpl; rewrite Hlen; reflexivity | ].
    split.
    + apply NoDup_cons; [ | exact Hnodup ].
      intros Hin. apply Hn. apply in_atoms_of in Hin. fsetdec.
    + intros m [<- | Hm].
      * split.
        -- intros Hin. apply Hn. fsetdec.
        -- intros Heq. apply Hn. subst. fsetdec.
      * exact (Hns m Hm).
Qed.

Lemma exists_apart3 : forall a i, exists s t g, apart a i [s; t; g].
Proof.
  intros a i. destruct (exists_apart a i 3) as (ns & Hlen & Happ).
  destruct ns as [| s [| t [| g [| x l]]]]; simpl in Hlen; try (exfalso; lia).
  exists s, t, g. exact Happ.
Qed.

Lemma exists_apart4 : forall a i, exists g r sp tp, apart a i [g; r; sp; tp].
Proof.
  intros a i. destruct (exists_apart a i 4) as (ns & Hlen & Happ).
  destruct ns as [| g [| r [| sp [| tp [| x l]]]]]; simpl in Hlen; try (exfalso; lia).
  exists g, r, sp, tp. exact Happ.
Qed.

Definition loop_atoms (start stop body : exp) : atoms :=
  fv_exp start `union` fv_exp stop `union` fv_exp body.

(* `go(i + 1)`, run_precedence after the body. *)
Definition loop_call (g i : termvar) : exp :=
  e_app (e_fvar_f g) (e_bin (e_fvar_f i) bop_add (e_num 1)).

(* A counted loop (`repeat n times`, with start 0 and `<`, and `for i from a to
   b`, with `<=`): the start and the stop are each bound once, then the group
   of one function `go(i)` tests, runs the body and calls itself with the next
   counter, and the loop enters it at the start. The body's value is bound to
   a name nothing mentions. *)
Definition counted_fun (g t i : termvar) (op : bop) (body : exp) : exp :=
  curry [i] (e_ite (e_bin (e_fvar_f i) op (e_fvar_f t))
                   (e_let body (loop_call g i))
                   e_unit).

Definition counted (s t g i : termvar) (start stop : exp) (op : bop) (body : exp) : exp :=
  e_let start (close_exp s
    (e_let stop (close_exp t
      (e_letrec
        (group_fields [g] [counted_fun g t i op body])
        (bind_group [g] (e_app (e_fvar_f g) (e_fvar_f s))))))).

(* The arm of a list walk for `Link`: the item and the rest are the payload's
   slots, the body runs, and the walk goes on with the rest. *)
Definition link_arm (sp i tp g : termvar) (body : exp) : exp :=
  close_exp sp
    (e_let (e_proj (e_fvar_f sp) 0)
       (close_exp i
          (e_let (e_proj (e_fvar_f sp) 1)
             (close_exp tp (e_let body (e_app (e_fvar_f g) (e_fvar_f tp))))))).

(* `for x in xs`: `go(r)` matches the list on `Empty` (done) and `Link` (the
   body, then `go` on the rest), entered at the list. *)
Definition each_fun (w : gdecl) (tge tgl : nat) (g r sp tp i : termvar) (body : exp) : exp :=
  curry [r] (e_match w (e_fvar_f r)
               (arms_cons tge e_unit
                  (arms_cons tgl (link_arm sp i tp g body) arms_nil))).

Definition each_term (w : gdecl) (tge tgl : nat) (g r sp tp i : termvar) (xs body : exp) : exp :=
  e_letrec
    (group_fields [g] [each_fun w tge tgl g r sp tp i body])
    (bind_group [g] (e_app (e_fvar_f g) xs)).

Lemma lc_counted : forall s t g i start stop op body,
  lc start -> lc stop -> lc body -> lc (counted s t g i start stop op body).
Proof.
  intros s t g i start stop op body Hstart Hstop Hbody. unfold counted.
  set (run_precedence := e_letrec (group_fields [g] [counted_fun g t i op body])
                       (bind_group [g] (e_app (e_fvar_f g) (e_fvar_f s)))).
  assert (Hstep : lc (e_ite (e_bin (e_fvar_f i) op (e_fvar_f t))
                            (e_let body (loop_call g i)) e_unit))
    by exact (conj (conj I I) (conj (conj Hbody (conj I (conj I I))) I)).
  assert (Hfun : Forall lc [counted_fun g t i op body]).
  { apply Forall_cons; [ | apply Forall_nil ].
    exact (lc_curry [i] _ Hstep). }
  assert (Hrun : lc run_precedence).
  { split.
    - exact (lcf_group_fields [g] _ Hfun).
    - exact (proj1 lc_bind_group_mut (e_app (e_fvar_f g) (e_fvar_f s)) 0 [g] (conj I I)). }
  assert (Hin : lc_at 1 (close_exp t run_precedence))
    by (apply (proj1 lc_close_mut); exact Hrun).
  assert (Hmid : lc (e_let stop (close_exp t run_precedence))) by exact (conj Hstop Hin).
  assert (Hout : lc_at 1 (close_exp s (e_let stop (close_exp t run_precedence))))
    by (apply (proj1 lc_close_mut); exact Hmid).
  exact (conj Hstart Hout).
Qed.

Lemma lc_link_arm : forall sp i tp g body, lc body -> lc_at 1 (link_arm sp i tp g body).
Proof.
  intros sp i tp g body Hbody. unfold link_arm.
  set (z := e_let body (e_app (e_fvar_f g) (e_fvar_f tp))).
  assert (Hz : lc z) by exact (conj Hbody (conj I I)).
  assert (H1 : lc_at 1 (close_exp tp z)) by (apply (proj1 lc_close_mut); exact Hz).
  assert (Hy : lc (e_let (e_proj (e_fvar_f sp) 1) (close_exp tp z))) by exact (conj I H1).
  assert (H2 : lc_at 1 (close_exp i (e_let (e_proj (e_fvar_f sp) 1) (close_exp tp z))))
    by (apply (proj1 lc_close_mut); exact Hy).
  assert (Hx : lc (e_let (e_proj (e_fvar_f sp) 0)
                     (close_exp i (e_let (e_proj (e_fvar_f sp) 1) (close_exp tp z)))))
    by exact (conj I H2).
  apply (proj1 lc_close_mut). exact Hx.
Qed.

Lemma lc_each_term : forall w tge tgl g r sp tp i xs body,
  lc xs -> lc body -> lc (each_term w tge tgl g r sp tp i xs body).
Proof.
  intros w tge tgl g r sp tp i xs body Hxs Hbody. unfold each_term.
  assert (Hmatch : lc (e_match w (e_fvar_f r)
            (arms_cons tge e_unit (arms_cons tgl (link_arm sp i tp g body) arms_nil))))
    by exact (conj I (conj I (conj (lc_link_arm sp i tp g body Hbody) I))).
  assert (Hfun : Forall lc [each_fun w tge tgl g r sp tp i body]).
  { apply Forall_cons; [ | apply Forall_nil ]. exact (lc_curry [r] _ Hmatch). }
  split.
  - exact (lcf_group_fields [g] _ Hfun).
  - exact (proj1 lc_bind_group_mut (e_app (e_fvar_f g) xs) 0 [g] (conj I Hxs)).
Qed.

(* A destructuring binding with nothing after it is the value of the last name
   it binds: the rest binding if there is one. *)
Definition last_name (xs : list string) (ro : option string) : string :=
  match ro with
  | Some r => r
  | None => List.last xs ""
  end.

(* ---- list patterns: the decision tree of [Empty] and [Link] matches ---- *)

(* One arm of a list match: the names it takes from the front, the name for
   what follows them if there is one, and what runs once it has matched. *)
Record lrow := { lr_items : list string; lr_rest : option string; lr_body : exp }.

(* How far an arm has matched on the way down the tree: which arm it is, the
   variables its leading items were read from, and the variable the list after
   them is. *)
Record lprog := { lp_index : nat; lp_row : lrow; lp_bound : list termvar; lp_from : termvar }.

(* A parameter of a function: a name, or a list or record pattern unpacked from a
   fresh variable. *)
Inductive lp : Set :=
  | LP_name : string -> lp
  | LP_list : termvar -> list string -> option string -> lp
  | LP_rec : termvar -> list string -> option string -> lp.

(* What lowering's trap is to the calculus: a term of every type that never
   returns. *)
Definition diverge : exp :=
  e_letrec (fs_cons 0 (e_abs (e_app (e_proj (e_fvar_b 1) 0) (e_fvar_b 0))) fs_nil)
           (e_app (e_proj (e_fvar_b 0) 0) e_unit).

Lemma lc_diverge : lc diverge.
Proof. unfold lc, diverge. simpl. repeat split; lia. Qed.

(* [diverge] has every type, in every context and kinding environment: the
   group's one function takes a [Unit] and returns the result type, and the
   body calls it. *)
Lemma typing_diverge : forall D G T, uniq G -> typing D G diverge T.
Proof.
  intros D G T HG. unfold diverge.
  set (R := row_Ext 0 (typ_Arrow typ_Unit T) row_Empty).
  apply T_Letrec with (L := dom G) (R := R) (k := fun _ => k_Any) (rk := rk_triv).
  - repeat constructor. intros H. simpl in H. contradiction.
  - intros p Hp.
    unfold open_fields_wrt_exp. cbn [open_fields_wrt_exp_rec open_exp_wrt_exp_rec].
    eapply FT_cons; [ | apply FT_nil; solve_uniq ].
    apply T_Abs with (L := dom G `union` {{p}}). intros x Hx.
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
    eapply T_App.
    + eapply T_Proj.
      apply T_Var with (s := sch_mono (typ_Record R));
        [ solve_uniq | apply binds_cons_3; apply binds_cons_2; reflexivity
        | apply inst_mono_self ].
    + apply T_Var with (s := sch_mono typ_Unit);
        [ solve_uniq | apply binds_cons_2; reflexivity | apply inst_mono_self ].
  - intros p Hp.
    cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
    eapply T_App.
    + eapply T_Proj.
      apply T_Var with (s := gen G (typ_Record R) (fun _ => k_Any) rk_triv);
        [ solve_uniq | apply binds_cons_2; reflexivity | ].
      exists idt, idr. split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
      * intros a Ha. reflexivity.
      * intros r Hr. reflexivity.
      * symmetry. apply ap_typ_pointwise_id; reflexivity.
      * intros a Ha. apply sat_any.
      * intros r Hr. split; [ apply finer_any | intros l Hl; discriminate Hl ].
      * apply lc_sub_id.
    + apply T_Unit. solve_uniq.
Qed.

Definition lr_fv (rows : list lrow) : atoms :=
  fold_right (fun r acc => fv_exp (lr_body r) `union` acc) empty rows.

Definition lr_names (rows : list lrow) : list string :=
  flat_map (fun r => (lr_items r ++ match lr_rest r with Some n => [n] | None => [] end)%list) rows.

Definition lr_longest (rows : list lrow) : nat :=
  fold_right (fun r acc => Nat.max (length (lr_items r)) acc) 0 rows.

Definition opt_fv (o : option exp) : atoms :=
  match o with Some e => fv_exp e | None => empty end.

(* Fresh names a tree draws on: distinct, and none among the atoms [a] the
   parts it wraps already use. *)
Definition fresh_apart (a : atoms) (ns : list termvar) : Prop :=
  NoDup ns /\ forall n, List.In n ns -> ~ AtomSetImpl.In n a.

Lemma exists_fresh : forall (a : atoms) (k : nat),
  exists ns, length ns = k /\ fresh_apart a ns.
Proof.
  intros a k. induction k as [| k (ns & Hlen & Hnodup & Hns)].
  - exists []. split; [ reflexivity | split; [ apply NoDup_nil | intros n [] ] ].
  - destruct (atom_fresh (a `union` atoms_of ns)) as [n Hn].
    exists (n :: ns). split; [ simpl; rewrite Hlen; reflexivity | ].
    split.
    + apply NoDup_cons; [ | exact Hnodup ].
      intros Hin. apply Hn. apply in_atoms_of in Hin. fsetdec.
    + intros m [<- | Hm].
      * intros Hin. apply Hn. fsetdec.
      * exact (Hns m Hm).
Qed.

Definition grp_eqb (a b : gdecl) : bool :=
  if list_eq_dec Nat.eq_dec (fst a) (fst b) then
    if list_eq_dec (list_eq_dec Nat.eq_dec) (snd a) (snd b) then true else false
  else false.

(* A list literal [a, b] is [Link(a, Link(b, Empty))] (or the same tags written
   out): its items, when the term is one. *)
Fixpoint lit_items (w : gdecl) (tge tgl : nat) (e : exp) {struct e} : option (list exp) :=
  match e with
  | e_con w' tg e0 =>
      if grp_eqb w w' then
        if Nat.eqb tg tge then match e0 with e_unit => Some [] | _ => None end
        else if Nat.eqb tg tgl then
          match e0 with
          | e_rec (fs_cons 0 x (fs_cons 1 tl fs_nil)) =>
              match lit_items w tge tgl tl with Some es => Some (x :: es) | None => None end
          | _ => None
          end
        else None
      else None
  | _ => None
  end.

Lemma lc_lit_items : forall w tge tgl e es,
  lit_items w tge tgl e = Some es -> lc e -> Forall lc es.
Proof.
  intros w tge tgl. fix IH 1. intros e es H Hlc.
  destruct e; simpl in H; try discriminate H.
  destruct (grp_eqb w w0); [ | discriminate H ].
  destruct (Nat.eqb tg tge).
  - destruct e; try discriminate H. injection H as <-. apply Forall_nil.
  - destruct (Nat.eqb tg tgl); [ | discriminate H ].
    destruct e; try discriminate H.
    destruct fs as [| l x fs1 | l x fs1]; try discriminate H.
    destruct l as [| [| l]]; try discriminate H.
    destruct fs1 as [| l1 tl fs2 | l1 tl fs2]; try discriminate H.
    destruct l1 as [| [| l1]]; try discriminate H.
    destruct fs2; try discriminate H.
    destruct (lit_items w tge tgl tl) as [es1 | ] eqn:Htl; [ | discriminate H ].
    injection H as <-. destruct Hlc as [Hx [Htl' _]].
    apply Forall_cons; [ exact Hx | exact (IH tl es1 Htl Htl') ].
Qed.

(* The items of a literal fit a pattern that takes [k] of them, and for a
   pattern with a rest name, any more. *)
Definition fits_b (n k : nat) (has_rest : bool) : bool :=
  Nat.eqb n k || (has_rest && Nat.leb k n).

Definition has_rest (ro : option string) : bool :=
  match ro with Some _ => true | None => false end.

Section ListTree.

  Variable var_of : string -> termvar.

  Definition lp_done (p : lprog) : bool :=
    Nat.eqb (length (lp_bound p)) (length (lr_items (lp_row p))).

  Definition lp_catch_all (p : lprog) : bool :=
    lp_done p && has_rest (lr_rest (lp_row p)).

  (* An arm's body, with the names its pattern bound read off the list nodes
     the tree took apart to reach it. *)
  Definition lp_leaf (p : lprog) : exp :=
    let r := lp_row p in
    fold_right
      (fun nf acc => e_let (e_fvar_f (snd nf)) (close_exp (var_of (fst nf)) acc))
      (lr_body r)
      (List.combine (lr_items r) (lp_bound p)
         ++ match lr_rest r with Some n => [(n, lp_from p)] | None => [] end)%list.

  (* A [Link] arm binds its payload to [sp], and the item and the rest to the
     payload's two slots. *)
  Definition link_bind (sp h t : termvar) (body : exp) : exp :=
    close_exp sp
      (e_let (e_proj (e_fvar_f sp) 0)
         (close_exp h (e_let (e_proj (e_fvar_f sp) 1) (close_exp t body)))).

  (* What an arm that has matched its items goes on with below a [Link]. *)
  Definition lp_deeper (h t : termvar) (p : lprog) : list lprog :=
    if lp_done p then
      (if has_rest (lr_rest (lp_row p)) then [p] else [])
    else [{| lp_index := lp_index p; lp_row := lp_row p;
           lp_bound := (lp_bound p ++ [h])%list; lp_from := t |}].

  Definition tail_arms (other : option exp) : arms :=
    match other with Some o => arms_else o | None => arms_nil end.

  (* The match on [scr] for the arms in [live], tried in order, as nested
     matches on [Empty] and [Link]; [fs] holds three fresh names for each [Link]
     level (the payload, the item, the rest). A match with fewer than two arms
     takes [other] as its [else]. [leaf] is what runs where an arm fits, and
     [stop] counts the levels above the one that [here] writes instead. *)
  Fixpoint gtree (leaf : lprog -> exp) (here : list termvar -> exp -> list lprog -> option exp)
    (w : gdecl) (tge tgl : nat) (other : option exp) (fs : list termvar) (stop : option nat)
    (scr : exp) (live : list lprog) {struct fs} : option exp :=
    match stop with
    | Some 0 => here fs scr live
    | _ =>
        match live with
        | [] => None
        | first :: _ =>
            if lp_catch_all first then Some (leaf first)
            else
              let empty := match find lp_done live with Some p => Some (leaf p) | None => None end in
              let link :=
                match fs with
                | sp :: h :: t :: fs' =>
                    match gtree leaf here w tge tgl other fs' (option_map pred stop) (e_fvar_f t)
                            (flat_map (lp_deeper h t) live) with
                    | Some body => Some (link_bind sp h t body)
                    | None => None
                    end
                | _ => None
                end in
              match empty, link with
              | Some eb, Some lb =>
                  Some (e_match w scr (arms_cons tge eb (arms_cons tgl lb arms_nil)))
              | Some eb, None => Some (e_match w scr (arms_cons tge eb (tail_arms other)))
              | None, Some lb => Some (e_match w scr (arms_cons tgl lb (tail_arms other)))
              | None, None => None
              end
        end
    end.

  Definition nowhere (_ : list termvar) (_ : exp) (_ : list lprog) : option exp := None.

  (* The tree with each arm where the tree reaches it. *)
  Definition ltree (w : gdecl) (tge tgl : nat) (other : option exp) (fs : list termvar)
    (scr : exp) (live : list lprog) : option exp :=
    gtree lp_leaf nowhere w tge tgl other fs None scr live.

  Definition lstart (rows : list lrow) (src : termvar) : list lprog :=
    List.map (fun ir => {| lp_index := fst ir; lp_row := snd ir; lp_bound := []; lp_from := src |})
      (List.combine (List.seq 0 (length rows)) rows).

  Definition ltree_or_unit (w : gdecl) (tge tgl : nat) (other : option exp) (fs : list termvar)
    (scr : exp) (rows : list lrow) (src : termvar) : exp :=
    match ltree w tge tgl other fs scr (lstart rows src) with
    | Some e => e
    | None => e_unit
    end.

  (* ---- an arm the tree reaches twice ---- *)

  (* A leaf is an arm by its index, or [None] for the [else]; a place is a leaf
     with the number of items matched where the tree runs it. *)
  Definition lplace : Type := (option nat * nat)%type.

  Definition same_leaf (a b : option nat) : bool :=
    match a, b with
    | Some i, Some j => Nat.eqb i j
    | None, None => true
    | _, _ => false
    end.

  Definition nonempty {A : Type} (l : list A) : bool :=
    match l with [] => false | _ => true end.

  (* The places [gtree] runs a leaf: the arms from the top down, then the
     [else]s from the bottom up. *)
  Fixpoint lplaces (other : bool) (fs : list termvar) (depth : nat) (live : list lprog)
    {struct fs} : list lplace * list lplace :=
    match live with
    | [] => ([], [])
    | first :: _ =>
        if lp_catch_all first then ([(Some (lp_index first), depth)], [])
        else
          let empty := match find lp_done live with
                       | Some p => [(Some (lp_index p), depth)]
                       | None => []
                       end in
          match fs with
          | _ :: h :: t :: fs' =>
              let deeper := flat_map (lp_deeper h t) live in
              let (arms, elses) := lplaces other fs' (S depth) deeper in
              let one_arm := xorb (nonempty empty) (nonempty deeper) in
              ((empty ++ arms)%list,
               (elses ++ if other && one_arm then [(None, depth)] else [])%list)
          | _ => (empty, [])
          end
    end.

  Definition times (x : option nat) (places : list lplace) : nat :=
    length (filter (fun p => same_leaf x (fst p)) places).

  (* The first depth at which the tree runs a leaf it runs more than once. *)
  Definition choice_depth (places : list lplace) : option nat :=
    match List.map snd (filter (fun p => Nat.ltb 1 (times (fst p) places)) places) with
    | [] => None
    | d :: ds => Some (fold_right Nat.min d ds)
    end.

  (* What can run after a tree that has chosen: [Some] leaf, one the tree
     reaches more than once, or [None], the tree again with every other leaf in
     place. *)
  Definition litem : Type := option (option nat).

  Definition same_item (a b : litem) : bool :=
    match a, b with
    | Some x, Some y => same_leaf x y
    | None, None => true
    | _, _ => false
    end.

  (* Each item once, where it comes last. *)
  Fixpoint last_of (items : list litem) : list litem :=
    match items with
    | [] => []
    | x :: rest => if existsb (same_item x) rest then last_of rest else x :: last_of rest
    end.

  Fixpoint item_number (x : litem) (order : list litem) : nat :=
    match order with
    | [] => 0
    | y :: rest => if same_item x y then 0 else S (item_number x rest)
    end.

  (* Where the tree stops running leaves to choose, which leaves run apart, and
     the items numbered. *)
  Record lchosen_at :=
    { ch_depth : nat; ch_shared : option nat -> bool; ch_order : list litem }.

  Definition item_of (shared : option nat -> bool) (x : option nat) : litem :=
    if shared x then Some x else None.

  Definition lchoice (other : option exp) (fs : list termvar) (rows : list lrow) (src : termvar)
    : option lchosen_at :=
    let (arms, elses) :=
      lplaces (match other with Some _ => true | None => false end) fs 0 (lstart rows src) in
    let places := (arms ++ elses)%list in
    let shared x := Nat.ltb 1 (times x places) in
    match choice_depth places with
    | Some depth =>
        Some {| ch_depth := depth;
                ch_shared := shared;
                ch_order :=
                  last_of (List.map (fun p => item_of shared (fst p))
                             (filter (fun p => Nat.leb depth (snd p)) places)) |}
    | None => None
    end.

  (* The names each [Link] level binds: the payload, the item, the rest. *)
  Fixpoint level_names (fs : list termvar) : list (termvar * termvar * termvar) :=
    match fs with
    | sp :: h :: t :: fs' => (sp, h, t) :: level_names fs'
    | _ => []
    end.

  (* How many of [names], in order, [body] has to have bound to read every one
     it mentions. *)
  Fixpoint names_read (body : exp) (names : list string) : nat :=
    match names with
    | [] => 0
    | name :: rest =>
        match names_read body rest with
        | 0 => if AtomSetImpl.mem (var_of name) (fv_exp body) then 1 else 0
        | S n => S (S n)
        end
    end.

  (* The body of the arm [r] run after the tree: the first [depth] cells are
     still bound above, and those its names read further down are taken apart
     again from where they end. *)
  Definition reread (w : gdecl) (tgl : nat) (cells : list (termvar * termvar * termvar))
    (depth : nat) (src : termvar) (i : nat) (r : lrow) : exp :=
    let takes := length (lr_items r) in
    let names :=
      (lr_items r ++ match lr_rest r with Some name => [name] | None => [] end)%list in
    let read :=
      if Nat.ltb (Nat.min takes depth) takes
      then Nat.max (Nat.min takes depth) (names_read (lr_body r) names)
      else takes in
    let taken := firstn (Nat.min read takes) cells in
    let tails := List.map snd taken in
    let kept :=
      {| lr_items := firstn read (lr_items r);
         lr_rest := if Nat.leb takes read then lr_rest r else None;
         lr_body := lr_body r |} in
    fold_right
      (fun from_cell body =>
         let '(from, (sp, h, t)) := from_cell in
         e_match w (e_fvar_f from)
           (arms_cons tgl (link_bind sp h t body) (arms_else diverge)))
      (lp_leaf {| lp_index := i; lp_row := kept;
                  lp_bound := List.map (fun c => snd (fst c)) taken;
                  lp_from := List.last tails src |})
      (skipn depth (List.combine (src :: tails) taken)).

  Definition leaf_term (w : gdecl) (tgl : nat) (cells : list (termvar * termvar * termvar))
    (depth : nat) (src : termvar) (rows : list lrow) (other : option exp) (x : option nat) : exp :=
    match x with
    | Some i =>
        match nth_error rows i with
        | Some r => reread w tgl cells depth src i r
        | None => e_unit
        end
    | None => match other with Some o => o | None => e_unit end
    end.

  (* The body numbered [subject], counting from [n]; the last needs no test. *)
  Fixpoint number_chain (subject : exp) (n : nat) (bodies : list exp) {struct bodies} : exp :=
    match bodies with
    | [] => e_unit
    | b :: rest =>
        match rest with
        | [] => b
        | _ => e_ite (e_bin subject bop_eq (e_num (z_of_nat n))) b (number_chain subject (S n) rest)
        end
    end.

  (* The body numbered [subject]. An [else] that runs apart is numbered last
     and is joined with all the others together, as the tree joins it. *)
  Definition dispatch (subject : exp) (order : list litem) (bodies : list exp) : exp :=
    match List.last order None, List.removelast bodies with
    | Some None, body :: rest =>
        e_ite (e_bin subject bop_lt (e_num (z_of_nat (length (body :: rest)))))
          (number_chain subject 0 (body :: rest)) (List.last bodies e_unit)
    | _, _ => number_chain subject 0 bodies
    end.

  (* A leaf of the tree walked again: the arm where the tree reaches it once,
     and a trap where it runs apart. *)
  Definition direct_leaf (shared : option nat -> bool) (p : lprog) : exp :=
    if shared (Some (lp_index p)) then diverge else lp_leaf p.

  Definition direct_else (shared : option nat -> bool) (other : option exp) : option exp :=
    match other with
    | Some o => Some (if shared None then diverge else o)
    | None => None
    end.

  (* From [ch_depth] down the tree answers the number of what to run, which
     runs after it, bound to [g]. *)
  Definition lchosen (w : gdecl) (tge tgl : nat) (other : option exp) (rows : list lrow)
    (cells : list (termvar * termvar * termvar)) (src g : termvar) (at_ : lchosen_at)
    (fs : list termvar) (scr : exp) (live : list lprog) : option exp :=
    let shared := ch_shared at_ in
    let order := ch_order at_ in
    let number x := e_num (z_of_nat (item_number (item_of shared x) order)) in
    let direct :=
      match gtree (direct_leaf shared) nowhere w tge tgl (direct_else shared other)
              fs None scr live with
      | Some e => e
      | None => e_unit
      end in
    let body item :=
      match item with
      | Some x => leaf_term w tgl cells (ch_depth at_) src rows other x
      | None => direct
      end in
    match gtree (fun p => number (Some (lp_index p))) nowhere w tge tgl
            (match other with Some _ => Some (number None) | None => None end)
            fs None scr live with
    | Some tree =>
        Some (e_let tree (close_exp g (dispatch (e_fvar_f g) order (List.map body order))))
    | None => None
    end.

  Definition lbody (w : gdecl) (tge tgl : nat) (other : option exp) (fs : list termvar)
    (rows : list lrow) (scr : exp) (src g : termvar) : exp :=
    match lchoice other fs rows src with
    | None => ltree_or_unit w tge tgl other fs scr rows src
    | Some at_ =>
        match gtree lp_leaf
                (lchosen w tge tgl other rows (level_names fs) src g at_)
                w tge tgl other fs (Some (ch_depth at_)) scr (lstart rows src) with
        | Some e => e
        | None => e_unit
        end
    end.

  (* A [...rest] with no items before it names the scrutinee itself, so a
     scrutinee that is not a variable is bound first. *)
  Definition needs_name (rows : list lrow) : bool :=
    existsb (fun r => match lr_items r, lr_rest r with [], Some _ => true | _, _ => false end) rows.

  (* An arm that runs before any item is matched reads the list by its name. *)
  Definition chooses_first (other : option exp) (fs : list termvar) (rows : list lrow)
    (src : termvar) : bool :=
    match lchoice other fs rows src with
    | Some {| ch_depth := 0 |} => true
    | _ => false
    end.

  Definition lmatch (w : gdecl) (tge tgl : nat) (other : option exp) (fs : list termvar)
    (rows : list lrow) (scr : exp) (s g : termvar) : exp :=
    match scr with
    | e_fvar_f x => lbody w tge tgl other fs rows scr x g
    | _ =>
        if needs_name rows || chooses_first other fs rows s
        then e_let scr (close_exp s (lbody w tge tgl other fs rows (e_fvar_f s) s g))
        else lbody w tge tgl other fs rows scr s g
    end.

  Lemma lc_lp_leaf : forall p, lc (lr_body (lp_row p)) -> lc (lp_leaf p).
  Proof.
    intros p Hb. unfold lp_leaf.
    generalize (List.combine (lr_items (lp_row p)) (lp_bound p)
                  ++ match lr_rest (lp_row p) with Some n => [(n, lp_from p)] | None => [] end)%list as l.
    intros l. induction l as [| [n f] l IH]; simpl; [ exact Hb | ].
    assert (Hclose : lc_at 1 (close_exp (var_of n)
              (fold_right (fun nf acc => e_let (e_fvar_f (snd nf)) (close_exp (var_of (fst nf)) acc))
                          (lr_body (lp_row p)) l)))
      by (apply (proj1 lc_close_mut); exact IH).
    exact (conj I Hclose).
  Qed.

  Lemma lc_link_bind : forall sp h t body, lc body -> lc_at 1 (link_bind sp h t body).
  Proof.
    intros sp h t body Hbody. unfold link_bind.
    assert (H1 : lc_at 1 (close_exp t body)) by (apply (proj1 lc_close_mut); exact Hbody).
    assert (Hy : lc (e_let (e_proj (e_fvar_f sp) 1) (close_exp t body))) by exact (conj I H1).
    assert (H2 : lc_at 1 (close_exp h (e_let (e_proj (e_fvar_f sp) 1) (close_exp t body))))
      by (apply (proj1 lc_close_mut); exact Hy).
    assert (Hx : lc (e_let (e_proj (e_fvar_f sp) 0)
                       (close_exp h (e_let (e_proj (e_fvar_f sp) 1) (close_exp t body)))))
      by exact (conj I H2).
    apply (proj1 lc_close_mut). exact Hx.
  Qed.

  Lemma lc_tail_arms : forall other, (forall o, other = Some o -> lc o) -> lca (tail_arms other).
  Proof.
    intros other H. destruct other as [o | ]; simpl; [ exact (H o eq_refl) | exact I ].
  Qed.

  Lemma ltree_eq : forall w tge tgl other fs scr live,
    ltree w tge tgl other fs scr live =
    match live with
    | [] => None
    | first :: _ =>
        if lp_catch_all first then Some (lp_leaf first)
        else
          let empty := match find lp_done live with Some p => Some (lp_leaf p) | None => None end in
          let link :=
            match fs with
            | sp :: h :: t :: fs' =>
                match ltree w tge tgl other fs' (e_fvar_f t) (flat_map (lp_deeper h t) live) with
                | Some body => Some (link_bind sp h t body)
                | None => None
                end
            | _ => None
            end in
          match empty, link with
          | Some eb, Some lb =>
              Some (e_match w scr (arms_cons tge eb (arms_cons tgl lb arms_nil)))
          | Some eb, None => Some (e_match w scr (arms_cons tge eb (tail_arms other)))
          | None, Some lb => Some (e_match w scr (arms_cons tgl lb (tail_arms other)))
          | None, None => None
          end
    end.
  Proof. intros. destruct fs as [| a [| b [| c fs']]]; reflexivity. Qed.

  Lemma gtree_eq : forall leaf here w tge tgl other fs stop scr live,
    gtree leaf here w tge tgl other fs stop scr live =
    match stop with
    | Some 0 => here fs scr live
    | _ =>
        match live with
        | [] => None
        | first :: _ =>
            if lp_catch_all first then Some (leaf first)
            else
              let empty := match find lp_done live with Some p => Some (leaf p) | None => None end in
              let link :=
                match fs with
                | sp :: h :: t :: fs' =>
                    match gtree leaf here w tge tgl other fs' (option_map pred stop) (e_fvar_f t)
                            (flat_map (lp_deeper h t) live) with
                    | Some body => Some (link_bind sp h t body)
                    | None => None
                    end
                | _ => None
                end in
              match empty, link with
              | Some eb, Some lb =>
                  Some (e_match w scr (arms_cons tge eb (arms_cons tgl lb arms_nil)))
              | Some eb, None => Some (e_match w scr (arms_cons tge eb (tail_arms other)))
              | None, Some lb => Some (e_match w scr (arms_cons tgl lb (tail_arms other)))
              | None, None => None
              end
        end
    end.
  Proof. intros. destruct fs as [| a [| b [| c fs']]]; reflexivity. Qed.

  Definition lc_prog (p : lprog) : Prop := lc (lr_body (lp_row p)).

  Lemma lc_deeper : forall h t live,
    Forall lc_prog live -> Forall lc_prog (flat_map (lp_deeper h t) live).
  Proof.
    intros h t live Hlive. rewrite Forall_forall in *. intros q Hq.
    apply in_flat_map in Hq as (p & Hp & Hq). specialize (Hlive p Hp).
    unfold lp_deeper in Hq. destruct (lp_done p).
    - destruct (has_rest (lr_rest (lp_row p))); simpl in Hq;
        [ destruct Hq as [<- | []]; exact Hlive | destruct Hq ].
    - simpl in Hq. destruct Hq as [<- | []]. exact Hlive.
  Qed.

  Lemma lc_gtree : forall (leaf : lprog -> exp) here w tge tgl other,
    (forall p, lc_prog p -> lc (leaf p)) ->
    (forall fs scr live e, lc scr -> Forall lc_prog live -> here fs scr live = Some e -> lc e) ->
    (forall o, other = Some o -> lc o) ->
    forall n fs stop scr live e,
    length fs <= n ->
    lc scr -> Forall lc_prog live ->
    gtree leaf here w tge tgl other fs stop scr live = Some e -> lc e.
  Proof.
    intros leaf here w tge tgl other Hleaf Hhere Hother.
    induction n as [n IH] using lt_wf_ind.
    intros fs stop scr live e Hlen Hscr Hlive H.
    rewrite gtree_eq in H.
    destruct stop as [[| k] |]; [ exact (Hhere _ _ _ _ Hscr Hlive H) | | ].
    all: destruct live as [| first rest]; [ discriminate H | ].
    all: destruct (lp_catch_all first);
      [ injection H as <-; inversion Hlive; subst; apply Hleaf; assumption | ].
    all: set (live := first :: rest) in *.
    all: assert (Hempty : forall eb,
                   match find lp_done live with Some p => Some (leaf p) | None => None end = Some eb ->
                   lc_at 1 eb)
      by (intros eb He; destruct (find lp_done live) as [p | ] eqn:Hfind; [ | discriminate He ];
          injection He as <-; apply find_some in Hfind as [Hin _];
          rewrite Forall_forall in Hlive;
          exact (lc_at_mono _ 0 1 (Nat.le_0_l 1) (Hleaf p (Hlive p Hin)))).
    all: match type of H with
         | context [option_map pred ?st] => set (below := option_map pred st) in *
         end.
    all: assert (Hlink : forall lb,
                   match fs with
                   | sp :: h :: t :: fs' =>
                       match gtree leaf here w tge tgl other fs' below (e_fvar_f t)
                               (flat_map (lp_deeper h t) live) with
                       | Some body => Some (link_bind sp h t body)
                       | None => None
                       end
                   | _ => None
                   end = Some lb -> lc_at 1 lb).
    1, 3: intros lb Hl; destruct fs as [| sp [| h [| t fs']]]; try discriminate Hl;
      destruct (gtree leaf here w tge tgl other fs' below (e_fvar_f t)
                  (flat_map (lp_deeper h t) live)) as [body | ] eqn:Hbody; [ | discriminate Hl ];
      assert (Elb : lb = link_bind sp h t body) by congruence;
      rewrite Elb; apply lc_link_bind; cbn [length] in Hlen;
      refine (IH (length fs') _ fs' below (e_fvar_f t) _ body (le_n _) I
                (lc_deeper h t live Hlive) Hbody); lia.
    all: revert H.
    all: destruct (match find lp_done live with Some p => Some (leaf p) | None => None end)
      as [eb | ] eqn:He.
    all: destruct (match fs with
                   | sp :: h :: t :: fs' =>
                       match gtree leaf here w tge tgl other fs' below (e_fvar_f t)
                               (flat_map (lp_deeper h t) live) with
                       | Some body => Some (link_bind sp h t body)
                       | None => None
                       end
                   | _ => None
                   end) as [lb | ] eqn:Hl; intros H; try discriminate H;
      injection H as <-; pose proof (lc_tail_arms other Hother) as Hta.
    all: first
      [ exact (conj Hscr (conj (Hempty _ eq_refl) (conj (Hlink _ eq_refl) I)))
      | exact (conj Hscr (conj (Hempty _ eq_refl) Hta))
      | exact (conj Hscr (conj (Hlink _ eq_refl) Hta)) ].
  Qed.

  Lemma lc_nowhere : forall fs scr live e,
    lc scr -> Forall lc_prog live -> nowhere fs scr live = Some e -> lc e.
  Proof. intros fs scr live e _ _ H. discriminate H. Qed.

  Lemma lc_lstart : forall rows src,
    Forall (fun r => lc (lr_body r)) rows -> Forall lc_prog (lstart rows src).
  Proof.
    intros rows src Hrows. rewrite Forall_forall in *. intros p Hp.
    apply in_map_iff in Hp as ([i r] & <- & Hr). exact (Hrows r (in_combine_r _ _ _ _ Hr)).
  Qed.

  Lemma lc_ltree_or_unit : forall w tge tgl other fs scr rows src,
    lc scr -> Forall (fun r => lc (lr_body r)) rows ->
    (forall o, other = Some o -> lc o) ->
    lc (ltree_or_unit w tge tgl other fs scr rows src).
  Proof.
    intros w tge tgl other fs scr rows src Hscr Hrows Hother. unfold ltree_or_unit, ltree.
    destruct (gtree _ _ w tge tgl other fs None scr _) as [e | ] eqn:H; [ | exact I ].
    exact (lc_gtree lp_leaf nowhere w tge tgl other lc_lp_leaf lc_nowhere Hother
             (length fs) fs None scr _ e (le_n _) Hscr (lc_lstart rows src Hrows) H).
  Qed.

  Lemma lc_reread : forall w tgl cells depth src i r,
    lc (lr_body r) -> lc (reread w tgl cells depth src i r).
  Proof.
    intros w tgl cells depth src i r Hr. unfold reread. cbv zeta.
    match goal with
    | |- lc (fold_right _ (lp_leaf ?p) ?l) =>
        assert (Hleaf : lc (lp_leaf p)) by (apply lc_lp_leaf; exact Hr);
        generalize dependent (lp_leaf p); intros leaf Hleaf; generalize l
    end.
    intros l. induction l as [| [from [[sp h] t]] l IH]; simpl; [ exact Hleaf | ].
    exact (conj I (conj (lc_link_bind sp h t _ IH) lc_diverge)).
  Qed.

  Lemma lc_number_chain : forall subject bodies n,
    lc subject -> Forall lc bodies -> lc (number_chain subject n bodies).
  Proof.
    intros subject bodies n Hs Hbodies. revert n.
    induction Hbodies as [| b rest Hb Hrest IH]; intros n; [ exact I | ].
    destruct rest as [| c rest]; [ exact Hb | ].
    exact (conj (conj Hs I) (conj Hb (IH (S n)))).
  Qed.

  Lemma Forall_removelast : forall (P : exp -> Prop) l, Forall P l -> Forall P (List.removelast l).
  Proof.
    intros P l H. induction H as [| x l Hx Hl IH]; [ constructor | ].
    destruct l as [| y l]; [ constructor | exact (Forall_cons x Hx IH) ].
  Qed.

  Lemma lc_last : forall l, Forall lc l -> lc (List.last l e_unit).
  Proof.
    intros l H. induction H as [| x l Hx Hl IH]; [ exact I | ].
    destruct l as [| y l]; [ exact Hx | exact IH ].
  Qed.

  Lemma lc_dispatch : forall subject order bodies,
    lc subject -> Forall lc bodies -> lc (dispatch subject order bodies).
  Proof.
    intros subject order bodies Hs Hbodies. unfold dispatch.
    pose proof (lc_number_chain subject bodies 0 Hs Hbodies) as Hall.
    destruct (List.last order None) as [[i |] |]; try exact Hall.
    destruct (List.removelast bodies) as [| body rest] eqn:Hrest; [ exact Hall | ].
    assert (H : Forall lc (body :: rest)) by (rewrite <- Hrest; apply Forall_removelast; exact Hbodies).
    exact (conj (conj Hs I) (conj (lc_number_chain subject _ 0 Hs H) (lc_last _ Hbodies))).
  Qed.

  Lemma lc_direct_leaf : forall shared p, lc_prog p -> lc (direct_leaf shared p).
  Proof.
    intros shared p Hp. unfold direct_leaf.
    destruct (shared (Some (lp_index p))); [ exact lc_diverge | exact (lc_lp_leaf p Hp) ].
  Qed.

  Lemma lc_direct_else : forall shared other,
    (forall o, other = Some o -> lc o) ->
    forall o, direct_else shared other = Some o -> lc o.
  Proof.
    intros shared other Hother o Ho. destruct other as [o' |]; [ | discriminate Ho ].
    injection Ho as <-. destruct (shared None); [ exact lc_diverge | exact (Hother o' eq_refl) ].
  Qed.

  Lemma lc_lchosen : forall w tge tgl other rows cells src g at_ fs scr live e,
    Forall (fun r => lc (lr_body r)) rows -> (forall o, other = Some o -> lc o) ->
    lc scr -> Forall lc_prog live ->
    lchosen w tge tgl other rows cells src g at_ fs scr live = Some e -> lc e.
  Proof.
    intros w tge tgl other rows cells src g at_ fs scr live e Hrows Hother Hscr Hlive H.
    unfold lchosen in H.
    match type of H with
    | context [gtree (direct_leaf ?shared) nowhere w tge tgl ?els fs None scr live] =>
        assert (Hdirect : lc match gtree (direct_leaf shared) nowhere w tge tgl els
                                     fs None scr live with
                             | Some e => e
                             | None => e_unit
                             end)
          by (destruct (gtree (direct_leaf shared) nowhere w tge tgl els fs None scr live)
                as [direct |] eqn:Hd; [ | exact I ];
              exact (lc_gtree (direct_leaf shared) nowhere w tge tgl els
                       (lc_direct_leaf shared) lc_nowhere (lc_direct_else shared other Hother)
                       (length fs) fs None scr live direct (le_n _) Hscr Hlive Hd))
    end.
    match type of H with
    | context [gtree ?leaf nowhere w tge tgl ?els fs None scr live] =>
        match leaf with
        | direct_leaf _ => fail 1
        | _ =>
            destruct (gtree leaf nowhere w tge tgl els fs None scr live) as [tree | ] eqn:Htree;
              [ | discriminate H ];
            assert (Hlc : lc tree)
              by (refine (lc_gtree leaf nowhere w tge tgl els _ lc_nowhere _
                            (length fs) fs None scr live tree (le_n _) Hscr Hlive Htree);
                  [ intros p _; exact I
                  | intros o Ho; destruct other; [ injection Ho as <-; exact I | discriminate Ho ] ])
        end
    end.
    injection H as <-. split; [ exact Hlc | ].
    apply (proj1 lc_close_mut). apply lc_dispatch; [ exact I | ].
    rewrite Forall_forall. intros b Hb. apply in_map_iff in Hb as (item & <- & _).
    destruct item as [[i |] |]; [ | | exact Hdirect ]; simpl.
    - destruct (nth_error rows i) as [r |] eqn:Hnth; [ | exact I ].
      apply lc_reread. rewrite Forall_forall in Hrows. exact (Hrows r (nth_error_In _ _ Hnth)).
    - destruct other as [o |]; [ exact (Hother o eq_refl) | exact I ].
  Qed.

  Lemma lc_lbody : forall w tge tgl other fs rows scr src g,
    lc scr -> Forall (fun r => lc (lr_body r)) rows ->
    (forall o, other = Some o -> lc o) ->
    lc (lbody w tge tgl other fs rows scr src g).
  Proof.
    intros w tge tgl other fs rows scr src g Hscr Hrows Hother. unfold lbody.
    destruct (lchoice other fs rows src) as [at_ |];
      [ | apply lc_ltree_or_unit; assumption ].
    match goal with
    | |- lc (match gtree ?leaf ?here w tge tgl other fs ?stop scr ?live with _ => _ end) =>
        destruct (gtree leaf here w tge tgl other fs stop scr live) as [e |] eqn:H;
          [ | exact I ];
        refine (lc_gtree leaf here w tge tgl other lc_lp_leaf _ Hother
                  (length fs) fs stop scr live e (le_n _) Hscr (lc_lstart rows src Hrows) H)
    end.
    intros fs' scr' live' e' Hscr' Hlive' H'.
    exact (lc_lchosen _ _ _ _ _ _ _ _ _ _ _ _ _ Hrows Hother Hscr' Hlive' H').
  Qed.

  Lemma lc_lmatch : forall w tge tgl other fs rows scr s g,
    lc scr -> Forall (fun r => lc (lr_body r)) rows ->
    (forall o, other = Some o -> lc o) ->
    lc (lmatch w tge tgl other fs rows scr s g).
  Proof.
    intros w tge tgl other fs rows scr s g Hscr Hrows Hother. unfold lmatch.
    assert (Hdir : forall src, lc (lbody w tge tgl other fs rows scr src g))
      by (intros src; apply lc_lbody; assumption).
    assert (Hlet : lc (e_let scr (close_exp s (lbody w tge tgl other fs rows (e_fvar_f s) s g)))).
    { assert (Hin : lc_at 1 (close_exp s (lbody w tge tgl other fs rows (e_fvar_f s) s g)))
        by (apply (proj1 lc_close_mut); apply lc_lbody; [ exact I | assumption | assumption ]).
      exact (conj Hscr Hin). }
    destruct scr;
      try (destruct (needs_name rows || chooses_first other fs rows s);
           [ exact Hlet | exact (Hdir s) ]).
    exact (Hdir _).
  Qed.

  (* [[a, b] = [x, y]]: the items are bound first, in order, to fresh names;
     each pattern name takes one, and a rest name takes the list of the spare. *)
  Definition lit_named (w : gdecl) (tge tgl : nat) (ss : list termvar) (xs : list string)
    (ro : option string) (body : exp) : exp :=
    fold_right
      (fun nf acc => e_let (e_fvar_f (snd nf)) (close_exp (var_of (fst nf)) acc))
      (match ro with
       | None => body
       | Some r =>
           e_let (list_of w tge w tgl (List.map e_fvar_f (skipn (length xs) ss)))
                 (close_exp (var_of r) body)
       end)
      (List.combine xs (firstn (length xs) ss)).

  Definition lit_bind (w : gdecl) (tge tgl : nat) (ss : list termvar) (es : list exp)
    (xs : list string) (ro : option string) (body : exp) : exp :=
    fold_right (fun se acc => e_let (snd se) (close_exp (fst se) acc))
      (lit_named w tge tgl ss xs ro body) (List.combine ss es).

  Lemma lc_lit_bind : forall w tge tgl ss es xs ro body,
    lc body -> Forall lc es -> lc (lit_bind w tge tgl ss es xs ro body).
  Proof.
    intros w tge tgl ss es xs ro body Hbody Hes. unfold lit_bind.
    assert (Hbase : lc (match ro with
                        | None => body
                        | Some r => e_let (list_of w tge w tgl (List.map e_fvar_f (skipn (length xs) ss)))
                                          (close_exp (var_of r) body)
                        end)).
    { destruct ro as [r | ]; [ | exact Hbody ].
      assert (Hc : lc_at 1 (close_exp (var_of r) body))
        by (apply (proj1 lc_close_mut); exact Hbody).
      refine (conj _ Hc).
      apply lc_list_of. rewrite Forall_forall. intros e He.
      apply in_map_iff in He as (x & <- & _). exact I. }
    assert (Hnamed : lc (lit_named w tge tgl ss xs ro body)).
    { unfold lit_named.
      generalize (List.combine xs (firstn (length xs) ss)) as l.
      intros l. induction l as [| [n f] l IH]; simpl; [ exact Hbase | ].
      assert (Hclose : lc_at 1 (close_exp (var_of n)
                (fold_right (fun nf acc => e_let (e_fvar_f (snd nf)) (close_exp (var_of (fst nf)) acc))
                            (match ro with
                             | None => body
                             | Some r => e_let (list_of w tge w tgl (List.map e_fvar_f (skipn (length xs) ss)))
                                               (close_exp (var_of r) body)
                             end) l)))
        by (apply (proj1 lc_close_mut); exact IH).
      exact (conj I Hclose). }
    clear Hbase. revert Hnamed. generalize (lit_named w tge tgl ss xs ro body) as base.
    revert ss. induction Hes as [| e es He Hes IH]; intros ss base Hbase.
    - destruct ss; exact Hbase.
    - destruct ss as [| s ss]; [ exact Hbase | ]. simpl.
      assert (Hclose : lc_at 1 (close_exp s
                (fold_right (fun se acc => e_let (snd se) (close_exp (fst se) acc)) base (List.combine ss es))))
        by (apply (proj1 lc_close_mut); exact (IH ss base Hbase)).
      exact (conj He Hclose).
  Qed.

  Definition lp_var (p : lp) : termvar :=
    match p with LP_name x => var_of x | LP_list s _ _ | LP_rec s _ _ => s end.

  (* A function's list-pattern parameters, unpacked in order around its body,
     each from its own fresh variable by the match of a pattern with one arm
     (what falls through is the trap). *)
  Definition lps_wrap (w : gdecl) (tge tgl : nat) (fs : list termvar) (prms : list lp)
    (body : exp) : exp :=
    fold_right
      (fun p acc =>
         match p with
         | LP_name _ | LP_rec _ _ _ => acc
         | LP_list s xs ro =>
             ltree_or_unit w tge tgl (Some diverge) fs (e_fvar_f s)
               [{| lr_items := xs; lr_rest := ro; lr_body := acc |}] s
         end)
      body prms.

  Lemma lc_lps_wrap : forall w tge tgl fs prms body,
    lc body -> lc (lps_wrap w tge tgl fs prms body).
  Proof.
    intros w tge tgl fs prms body Hbody. unfold lps_wrap.
    induction prms as [| [x | s xs ro | s xs ro] prms IH]; simpl;
      [ exact Hbody | exact IH | | exact IH ].
    apply lc_ltree_or_unit; [ exact I | | ].
    - apply Forall_cons; [ exact IH | apply Forall_nil ].
    - intros o Ho. injection Ho as <-. exact lc_diverge.
  Qed.

End ListTree.

(* ---- a list destructuring as links of its block ---- *)

(* The other term lowering builds for [[a, b] = xs] (ADR 0003): no [match] holds
   what follows. Each cell is checked and read in turn by a binding of the
   block's own, so the bindings and functions below are the block's too. The
   names an arm binds are never free, so they are written as indices. *)

(* The head and tail of [list] as the record [{0, 1}], or the trap. *)
Definition cell_term (w : gdecl) (tgl : nat) (scr : exp) : exp :=
  e_match w scr
    (arms_cons tgl
       (e_let (e_proj (e_fvar_b 0) 0)
          (e_let (e_proj (e_fvar_b 1) 1)
             (e_rec (fs_cons 0 (e_fvar_b 1) (fs_cons 1 (e_fvar_b 0) fs_nil)))))
       (arms_else diverge)).

(* The unit value where [list] is empty, or the trap. *)
Definition end_term (w : gdecl) (tge : nat) (scr : exp) : exp :=
  e_match w scr (arms_cons tge e_unit (arms_else diverge)).

(* What the pattern binds, in order: for each name a cell and its head, then the
   rest name, or else a value nothing reads that checks the list has ended. [cs]
   holds a fresh name for each cell and [d] one for that last check. *)
Fixpoint chain_binds (w : gdecl) (tge tgl : nat) (xs : list termvar) (ro : option termvar)
  (cs : list termvar) (d : termvar) (scr : exp) {struct xs} : list (termvar * exp) :=
  match xs, cs with
  | x :: xs', c :: cs' =>
      (c, cell_term w tgl scr) :: (x, e_proj (e_fvar_f c) 0)
        :: chain_binds w tge tgl xs' ro cs' d (e_proj (e_fvar_f c) 1)
  | _, _ =>
      match ro with
      | Some r => [(r, scr)]
      | None => [(d, end_term w tge scr)]
      end
  end.

Definition val_link (p : termvar * exp) : blk_link := L_val (fst p) (snd p).

(* The whole destructuring of [v]: the value bound once to [s], then the above. *)
Definition chain_links (var_of : string -> termvar) (w : gdecl) (tge tgl : nat) (s : termvar)
  (cs : list termvar) (d : termvar) (xs : list string) (ro : option string) (v : exp)
  : list blk_link :=
  List.map val_link
    ((s, v) :: chain_binds w tge tgl (List.map var_of xs) (option_map var_of ro) cs d
                 (e_fvar_f s)).

Definition links_fv (ls : list blk_link) : atoms :=
  fold_right (fun l acc => fv_exp (term l) `union` acc) empty ls.

Lemma lc_cell_term : forall w tgl list, lc list -> lc (cell_term w tgl list).
Proof.
  intros w tgl list H. unfold lc, cell_term in *. simpl. repeat split; try exact H; lia.
Qed.

Lemma lc_end_term : forall w tge list, lc list -> lc (end_term w tge list).
Proof.
  intros w tge list H. unfold lc, end_term in *. simpl. repeat split; try exact H; lia.
Qed.

Lemma lc_chain_binds : forall w tge tgl ro d xs cs list,
  lc list -> Forall (fun p => lc (snd p)) (chain_binds w tge tgl xs ro cs d list).
Proof.
  intros w tge tgl ro d xs. induction xs as [| x xs IH]; intros cs list H;
    [ | destruct cs as [| c cs] ];
    cbn [chain_binds];
    try (destruct ro as [r | ];
         [ constructor; [ exact H | constructor ]
         | constructor; [ apply lc_end_term; exact H | constructor ] ]).
  constructor; [ apply lc_cell_term; exact H | ].
  constructor; [ exact I | apply IH; exact I ].
Qed.

Lemma lc_chain_links : forall var_of w tge tgl s cs d xs ro v,
  lc v -> Forall (fun l => lc (term l)) (chain_links var_of w tge tgl s cs d xs ro v).
Proof.
  intros var_of w tge tgl s cs d xs ro v H. unfold chain_links.
  apply Forall_map. constructor; [ exact H | ]. apply lc_chain_binds. exact I.
Qed.

(* The sources of a function's list-pattern parameters, and every name its
   parameters and patterns spell. *)
Definition lp_sources (prms : list lp) : list termvar :=
  flat_map (fun p => match p with LP_list s _ _ | LP_rec s _ _ => [s] | LP_name _ => [] end) prms.

Definition lp_names (prms : list lp) : list string :=
  flat_map (fun p => match p with
                     | LP_name x => [x]
                     | LP_list _ xs ro | LP_rec _ xs ro =>
                         (xs ++ match ro with Some r => [r] | None => [] end)%list
                     end) prms.

Definition has_list (prms : list lp) : bool :=
  existsb (fun p => match p with LP_list _ _ _ => true | _ => false end) prms.

Definition has_rec (prms : list lp) : bool :=
  existsb (fun p => match p with LP_rec _ _ _ => true | _ => false end) prms.

Definition lp_longest (prms : list lp) : nat :=
  fold_right (fun p acc => match p with
                           | LP_list _ xs _ => Nat.max (length xs) acc
                           | LP_name _ | LP_rec _ _ _ => acc
                           end) 0 prms.


(* ---- foreign declarations ---- *)

(* The types a foreign function takes and returns (`Number` is the Float of this
   target), by the name the source writes. *)
Definition boundary_typ (n : string) : option typ :=
  if String.eqb n "Number" then Some typ_Float
  else if String.eqb n "Int" then Some typ_Int
  else if String.eqb n "Bool" then Some typ_Bool
  else if String.eqb n "Unit" then Some typ_Unit
  else if String.eqb n "String" then Some typ_String
  else None.

(* The context entry of a foreign function declared as [x] is the variable
   [var_of (host_name x)]: the `#` is no part of any name, so the entry
   shares no variable with a binding of the program. *)
Definition host_name (x : string) : string := x ++ "#".

Definition arrows (Ps : list typ) (R : typ) : typ := fold_right typ_Arrow R Ps.

Definition is_sym (s : string) (t : tree) : bool :=
  match t with Leaf (TSym y) => String.eqb s y | _ => false end.

(* A signature writes each type as a name. The name is a boundary type, or a
   foreign type declared in the program; resolving it is [KnownTy]'s business,
   as for the other names a program resolves. *)
Definition boundary_name (t : tree) : bool :=
  match t with
  | Node R_type_name [Leaf (TName _)] => true
  | _ => false
  end.

(* What follows the first parameter of a foreign signature: more parameters
   after commas, an optional trailing comma, then `) -> R`, with every type one
   that crosses the boundary. *)
Fixpoint fn_tail_ok (ts : list tree) : bool :=
  match ts with
  | [c; a; r] => is_sym ")" c && is_sym "->" a && boundary_name r
  | [c; c2; a; r] => is_sym "," c && is_sym ")" c2 && is_sym "->" a && boundary_name r
  | c :: p :: rest => is_sym "," c && boundary_name p && fn_tail_ok rest
  | _ => false
  end.

Definition fn_ok (fcs : list tree) : bool :=
  match fcs with
  | [c; c1; a; r] => is_sym "(" c && is_sym ")" c1 && is_sym "->" a && boundary_name r
  | c :: p :: rest => is_sym "(" c && boundary_name p && fn_tail_ok rest
  | _ => false
  end.

Definition string_name (t : tree) : bool :=
  match t with Node R_foreign_name [Node R_string [Leaf (TStr _)]] => true | _ => false end.

(* A foreign declaration lowering accepts: a module and a name written as
   strings, and either a signature written over type names, or the word `type`
   in place of a signature, which declares a foreign type. *)
Definition kw_ok (t : tree) : bool :=
  match t with Node R_foreign_kw [Leaf _] => true | _ => false end.

Definition type_word (t : tree) : bool :=
  match t with Leaf (TName w) => String.eqb w "type" | _ => false end.

Definition fn_type_ok (t : tree) : bool :=
  match t with Node R_fn_type fcs => fn_ok fcs | _ => false end.

Definition foreign_ok (cs : list tree) : bool :=
  match cs with
  | [k; m; n; f] =>
      kw_ok k && ((string_name m && string_name n && fn_type_ok f)
                  || (type_word m && string_name n && string_name f))
  | _ => false
  end.

(* The foreign declaration that declares a type, and the name it may not take:
   a boundary type's own. *)
Definition is_type_decl (cs : list tree) : bool :=
  match cs with [_; m; _; _] => type_word m | _ => false end.

Definition type_decl_name_ok (x : string) (cs : list tree) : bool :=
  match boundary_typ x with
  | Some _ => negb (is_type_decl cs)
  | None => true
  end.

Definition decl_type_ok (cs : list tree) : bool :=
  match cs with
  | Node R_name [Leaf (TName x)] :: _ :: Node R_foreign_decl c :: _ => type_decl_name_ok x c
  | _ => true
  end.

(* The type a signature names resolves: a boundary type, or a declared foreign
   type. *)
Definition KnownTy (ft : list string) (t : tree) : Prop :=
  match t with
  | Node R_type_name [Leaf (TName n)] =>
      match boundary_typ n with Some _ => True | None => In n ft end
  | _ => True
  end.


Section Denotation.

  Context {TT : TagTable}.

  Variable var_of : string -> termvar.
  Variable tbl : list string.

  Definition lab (l : string) : label := index_of l tbl.

  Definition sym (s : string) : tree := Leaf (TSym s).
  Definition ident (x : string) : tree := Node R_name [Leaf (TName x)].

  Definition rest_node (r : string) : tree := Node R_rest_binding [sym "..."; ident r].

  (* The children of a record pattern after its brace: the names, then an
     optional rest binding, then an optional trailing comma. *)
  Inductive Den_pat_start : list tree -> list string -> option string -> Prop :=
    | DPS_rest : forall r fin,
        (fin = [] \/ fin = [sym ","]) ->
        Den_pat_start (rest_node r :: fin ++ [sym "}"]) [] (Some r)
    | DPS_name : forall x ts xs ro,
        Den_pat_more ts xs ro ->
        Den_pat_start (ident x :: ts) (x :: xs) ro
  with Den_pat_more : list tree -> list string -> option string -> Prop :=
    | DPM_end :
        Den_pat_more [sym "}"] [] None
    | DPM_trail :
        Den_pat_more [sym ","; sym "}"] [] None
    | DPM_rest : forall r fin,
        (fin = [] \/ fin = [sym ","]) ->
        Den_pat_more (sym "," :: rest_node r :: fin ++ [sym "}"]) [] (Some r)
    | DPM_name : forall x ts xs ro,
        Den_pat_more ts xs ro ->
        Den_pat_more (sym "," :: ident x :: ts) (x :: xs) ro.

  (* [{x, y, ...r} = v body] reads [v] once, as the variable [s], then binds each
     name to its field and the rest to [s] without those fields. *)
  Definition rest_let (s : termvar) (xs : list string) (ro : option string) (body : exp) : exp :=
    match ro with
    | None => body
    | Some r =>
        e_let (restricts (e_fvar_f s) (List.map lab xs)) (close_exp (var_of r) body)
    end.

  Definition unpack (s : termvar) (xs : list string) (ro : option string) (body : exp) : exp :=
    fold_right
      (fun x acc => e_let (e_proj (e_fvar_f s) (lab x)) (close_exp (var_of x) acc))
      (rest_let s xs ro body) xs.

  Lemma lc_unpack : forall s xs ro body, lc body -> lc (unpack s xs ro body).
  Proof.
    intros s xs ro body Hbody. unfold unpack.
    assert (Hrest : lc (rest_let s xs ro body)).
    { unfold rest_let. destruct ro as [r | ]; [ | exact Hbody ].
      assert (Hclose : lc_at 1 (close_exp (var_of r) body))
        by (apply (proj1 lc_close_mut); exact Hbody).
      exact (conj (lc_restricts (List.map lab xs) (e_fvar_f s) I) Hclose). }
    revert Hrest. generalize (rest_let s xs ro body) as tl. clear Hbody.
    induction xs as [| x ys IH]; intros tl Hrest; simpl.
    - exact Hrest.
    - assert (Hclose : lc_at 1 (close_exp (var_of x)
                (fold_right (fun x acc => e_let (e_proj (e_fvar_f s) (lab x))
                                             (close_exp (var_of x) acc)) tl ys)))
        by (apply (proj1 lc_close_mut); exact (IH tl Hrest)).
      exact (conj I Hclose).
  Qed.

  Inductive Den_labels : list tree -> list string -> Prop :=
    | DLb_one : forall x, Den_labels [ident x] [x]
    | DLb_more : forall x rest xs,
        Den_labels rest xs ->
        Den_labels (ident x :: sym "," :: rest) (x :: xs).

  (* The children of a tag pattern: the tag, then the names it binds. *)
  Inductive Den_tpat : list tree -> string -> list string -> Prop :=
    | DTP_bare : forall t, Den_tpat [ident t] t []
    | DTP_empty : forall t, Den_tpat [ident t; sym "("; sym ")"] t []
    | DTP_labels : forall t ls xs,
        Den_labels ls xs ->
        Den_tpat [ident t; sym "("; Node R_labels ls; sym ")"] t xs.

  (* The children of a list pattern: the brackets around the names, an optional
     rest binding and an optional trailing comma, or nothing at all. *)
  Inductive Den_lpat_start : list tree -> list string -> option string -> Prop :=
    | DLS_rest : forall r fin,
        (fin = [] \/ fin = [sym ","]) ->
        Den_lpat_start (rest_node r :: fin ++ [sym "]"]) [] (Some r)
    | DLS_name : forall x ts xs ro,
        Den_lpat_more ts xs ro ->
        Den_lpat_start (ident x :: ts) (x :: xs) ro
  with Den_lpat_more : list tree -> list string -> option string -> Prop :=
    | DLM_end :
        Den_lpat_more [sym "]"] [] None
    | DLM_trail :
        Den_lpat_more [sym ","; sym "]"] [] None
    | DLM_rest : forall r fin,
        (fin = [] \/ fin = [sym ","]) ->
        Den_lpat_more (sym "," :: rest_node r :: fin ++ [sym "]"]) [] (Some r)
    | DLM_name : forall x ts xs ro,
        Den_lpat_more ts xs ro ->
        Den_lpat_more (sym "," :: ident x :: ts) (x :: xs) ro.

  Inductive Den_lpat : list tree -> list string -> option string -> Prop :=
    | DLP_empty : Den_lpat [sym "["; sym "]"] [] None
    | DLP_start : forall ps xs ro,
        Den_lpat_start ps xs ro -> Den_lpat (sym "[" :: ps) xs ro.

  (* A function's parameters: names, list patterns and record patterns, each
     pattern unpacked from its own fresh variable. *)
  Inductive Den_prms : list tree -> list lp -> Prop :=
    | DPm_name_last : forall x,
        Den_prms [ident x] [LP_name x]
    | DPm_list_last : forall s ps xs ro,
        Den_lpat ps xs ro ->
        Den_prms [Node R_list_pattern ps] [LP_list s xs ro]
    | DPm_rec_last : forall s ps xs ro,
        Den_pat_start ps xs ro ->
        Den_prms [Node R_record_pattern (sym "{" :: ps)] [LP_rec s xs ro]
    | DPm_name_more : forall x rest prms,
        Den_prms rest prms ->
        Den_prms (ident x :: sym "," :: rest) (LP_name x :: prms)
    | DPm_list_more : forall s ps xs ro rest prms,
        Den_lpat ps xs ro ->
        Den_prms rest prms ->
        Den_prms (Node R_list_pattern ps :: sym "," :: rest) (LP_list s xs ro :: prms)
    | DPm_rec_more : forall s ps xs ro rest prms,
        Den_pat_start ps xs ro ->
        Den_prms rest prms ->
        Den_prms (Node R_record_pattern (sym "{" :: ps) :: sym "," :: rest)
                 (LP_rec s xs ro :: prms).

  (* The record-pattern parameters, unpacked in order around the body of the
     function (outside the list patterns). *)
  Definition rps_wrap (prms : list lp) (body : exp) : exp :=
    fold_right
      (fun p acc => match p with LP_rec s xs ro => unpack s xs ro acc | _ => acc end)
      body prms.

  Lemma lc_rps_wrap : forall prms body, lc body -> lc (rps_wrap prms body).
  Proof.
    intros prms body Hbody. unfold rps_wrap.
    induction prms as [| [x | s xs ro | s xs ro] prms IH]; simpl;
      [ exact Hbody | exact IH | exact IH | ].
    exact (lc_unpack s xs ro _ IH).
  Qed.

  (* The calculus type a piece of type syntax writes. A list is the prelude's
     list group at its item type. *)
  Inductive Den_ty : tree -> typ -> Prop :=
    | DT_name : forall n T,
        boundary_typ n = Some T ->
        Den_ty (Node R_type_name [Leaf (TName n)]) T
    | DT_foreign : forall n,
        boundary_typ n = None ->
        In n ftys ->
        Den_ty (Node R_type_name [Leaf (TName n)]) (typ_Grp (host_group (fcanon n)) typ_Unit)
    | DT_fn : forall fcs T,
        Den_fn fcs T ->
        Den_ty (Node R_fn_type fcs) T
    | DT_list : forall t T w tge tgl,
        tag_lookup ltags "Empty" = Some (w, tge) ->
        tag_lookup ltags "Link" = Some (w, tgl) ->
        Den_ty t T ->
        Den_ty (Node R_list_type [sym "["; t; sym "]"]) (typ_Grp w (spine [T]))
    | DT_record : forall fs R,
        Den_rowfs fs R ->
        Den_ty (Node R_record_type (sym "{" :: fs)) (typ_Record R)
  with Den_fn : list tree -> typ -> Prop :=
    | DFn_nil : forall r R,
        Den_ty r R ->
        Den_fn [sym "("; sym ")"; sym "->"; r] (typ_Arrow typ_Unit R)
    | DFn_params : forall p P rest Ps R,
        Den_ty p P ->
        Den_fn_tail rest Ps R ->
        Den_fn (sym "(" :: p :: rest) (arrows (P :: Ps) R)
  with Den_fn_tail : list tree -> list typ -> typ -> Prop :=
    | DFt_end : forall r R,
        Den_ty r R ->
        Den_fn_tail [sym ")"; sym "->"; r] [] R
    | DFt_trail : forall r R,
        Den_ty r R ->
        Den_fn_tail [sym ","; sym ")"; sym "->"; r] [] R
    | DFt_more : forall p P rest Ps R,
        Den_ty p P ->
        Den_fn_tail rest Ps R ->
        Den_fn_tail (sym "," :: p :: rest) (P :: Ps) R
  with Den_rowfs : list tree -> row -> Prop :=
    | DRf_nil :
        Den_rowfs [sym "}"] row_Empty
    | DRf_one : forall l t T,
        Den_ty t T ->
        Den_rowfs [Node R_field_type [ident l; sym ":"; t]; sym "}"]
                  (row_Ext (lab l) T row_Empty)
    | DRf_more : forall l t T rest R,
        Den_ty t T ->
        Den_rowfs rest R ->
        Den_rowfs (Node R_field_type [ident l; sym ":"; t] :: sym "," :: rest)
                  (row_Ext (lab l) T R).

  (* A foreign declaration is a context entry: the function's curried arrow
     type, which is a type the host can implement. *)
  Inductive Den_foreign : list tree -> typ -> Prop :=
    | DFo : forall kw m n fcs T,
        Den_fn fcs T ->
        host_ty T ->
        Den_foreign [Node R_foreign_kw [Leaf kw];
                     Node R_foreign_name [Node R_string [Leaf (TStr m)]];
                     Node R_foreign_name [Node R_string [Leaf (TStr n)]];
                     Node R_fn_type fcs] T.

  (* A foreign type is no entry: the declaration binds its name to the unit
     value, and the name is one the program's signatures may use. *)
  Inductive Den_foreign_type : list tree -> Prop :=
    | DFy : forall kw m n,
        Den_foreign_type
          [Node R_foreign_kw [Leaf kw]; Leaf (TName "type");
           Node R_foreign_name [Node R_string [Leaf (TStr m)]];
           Node R_foreign_name [Node R_string [Leaf (TStr n)]]].


  Inductive Den : tree -> exp -> Prop :=
    | D_num : forall n,
        Den (Node R_number [Leaf (TNum n)]) (e_num (z_of_nat n))
    | D_dec : forall d,
        Den (Node R_number [Leaf (TDec d)]) (e_dec d)
    | D_true :
        Den (Node R_boolean [Node R_true_lit [sym "true"]]) e_true
    | D_false :
        Den (Node R_boolean [Node R_false_lit [sym "false"]]) e_false
    | D_name : forall x,
        tag_lookup tags x = None ->
        Den (ident x) (e_fvar_f (var_of x))
    | D_expr : forall cs e,
        Den_block cs e ->
        Den (Node R_expr cs) e
    | D_value : forall cs e,
        Den_math cs e ->
        Den (Node R_value cs) e
    | D_function : forall kw ps xs cs body,
        Den_params ps xs ->
        Den (Node R_expr cs) body ->
        Den (Node R_function [Leaf kw; sym "("; Node R_params ps; sym ")";
                              sym "do"; Node R_expr cs; sym "done"])
            (curry (List.map var_of xs) body)
    | D_function_unit : forall kw bs body s,
        Den_body bs body ->
        ~ AtomSetImpl.In s (fv_exp body) ->
        Den (Node R_function ([Leaf kw; sym "("; sym ")"; sym "do"] ++ bs ++ [sym "done"]))
            (unit_arg s body)
    | D_function_empty : forall kw ps xs,
        Den_params ps xs ->
        Den (Node R_function [Leaf kw; sym "("; Node R_params ps; sym ")"; sym "do"; sym "done"])
            (curry (List.map var_of xs) e_unit)
    | D_record : forall items fs,
        Den_items items fs ->
        Den (Node R_record (sym "{" :: items)) (e_rec fs)
    | D_spread_record : forall cs base rest fs,
        Den (Node R_expr cs) base ->
        Den_sep rest fs ->
        Den (Node R_record
               (sym "{" :: Node R_spread [sym "..."; Node R_expr cs] :: rest))
            (spread_nest base fs)
    | D_destructure : forall ps xs ro vs semi cs v body s,
        Den_pat_start ps xs ro ->
        (semi = [] \/ semi = [sym ";"]) ->
        Den (Node R_value vs) v ->
        Den (Node R_expr cs) body ->
        ~ AtomSetImpl.In s (fv_exp body) ->
        (forall x, List.In x (xs ++ match ro with Some r => [r] | None => [] end) ->
                   s <> var_of x) ->
        Den (Node R_destructure
               ([Node R_record_pattern (sym "{" :: ps); sym "="; Node R_value vs]
                  ++ semi ++ [Node R_expr cs]))
            (e_let v (close_exp s (unpack s xs ro body)))
    | D_destructure_end : forall ps xs ro vs semi v s,
        Den_pat_start ps xs ro ->
        (semi = [] \/ semi = [sym ";"]) ->
        Den (Node R_value vs) v ->
        (forall x, List.In x (xs ++ match ro with Some r => [r] | None => [] end) ->
                   s <> var_of x) ->
        Den (Node R_destructure
               ([Node R_record_pattern (sym "{" :: ps); sym "="; Node R_value vs] ++ semi))
            (e_let v (close_exp s (unpack s xs ro (e_fvar_f (var_of (last_name xs ro))))))
    | D_local : forall d x v cs ls t,
        Den_decl d x v ->
        Den_blk e_unit cs ls t ->
        Den (Node R_local [d; Node R_expr cs])
            (assemble (link_of d (var_of x) v :: ls) t)
    | D_local_end : forall d x v,
        Den_decl d x v ->
        Den (Node R_local [d])
            (assemble [link_of d (var_of x) v] (e_fvar_f (var_of x)))
    | D_str : forall q s,
        Den (Node R_string [Leaf (TStr s)]) (e_str q)
    | D_cond : forall cs1 cs2 cs3 e1 e2 e3,
        Den (Node R_expr cs1) e1 ->
        Den (Node R_expr cs2) e2 ->
        Den (Node R_expr cs3) e3 ->
        Den (Node R_conditional [sym "if"; Node R_expr cs1; sym "then";
                                 Node R_expr cs2; sym "else"; Node R_expr cs3; sym "done"])
            (e_ite e1 e2 e3)
    | D_cond_noelse : forall cs1 cs2 e1 e2,
        Den (Node R_expr cs1) e1 ->
        Den (Node R_expr cs2) e2 ->
        Den (Node R_conditional [sym "if"; Node R_expr cs1; sym "then";
                                 Node R_expr cs2; sym "done"])
            (e_ite e1 e2 e_unit)
    | D_neg_int : forall n,
        Den (Node R_negation [op_tree bop_sub; Node R_number [Leaf (TNum n)]])
            (e_num (Stdlib.ZArith.BinInt.Z.opp (z_of_nat n)))
    | D_neg_dec : forall d,
        Den (Node R_negation [op_tree bop_sub; Node R_number [Leaf (TDec d)]])
            (e_dec d)
    | D_neg_chain : forall cs e,
        Den_chain cs e ->
        ~ bare_number cs ->
        Den (Node R_negation (op_tree bop_sub :: cs)) (e_bin (e_num 0) bop_sub e)
    | D_neg_neg : forall cs e,
        Den (Node R_negation cs) e ->
        Den (Node R_negation [op_tree bop_sub; Node R_negation cs])
            (e_bin (e_num 0) bop_sub e)
    | D_list_nil : forall we tge,
        tag_lookup ltags "Empty" = Some (we, tge) ->
        Den (Node R_list [sym "["; sym "]"]) (e_con we tge e_unit)
    | D_list : forall args es we tge wl tgl,
        tag_lookup ltags "Empty" = Some (we, tge) ->
        tag_lookup ltags "Link" = Some (wl, tgl) ->
        Den_args args es ->
        Den (Node R_list [sym "["; Node R_arguments args; sym "]"])
            (list_of we tge wl tgl es)
    | D_match_tags : forall cs1 a rest e w tg b ars,
        Den (Node R_expr cs1) e ->
        Den_arm a w tg b ->
        Den_arms rest ars ->
        Den (Node R_match_expr
               ([sym "match"; Node R_expr cs1; sym "do"] ++ a :: rest ++ [sym "done"]))
            (e_match w e (arms_cons tg b ars))
    | D_match_lit_var : forall cs1 x a rest rows els,
        Den (Node R_expr cs1) (e_fvar_f x) ->
        Den_lit_arms (a :: rest) rows els ->
        Den (Node R_match_expr
               ([sym "match"; Node R_expr cs1; sym "do"] ++ a :: rest ++ [sym "done"]))
            (lit_chain (e_fvar_f x) rows els)
    | D_match_lit_let : forall cs1 e s a rest rows els,
        Den (Node R_expr cs1) e ->
        (forall x, e <> e_fvar_f x) ->
        Den_lit_arms (a :: rest) rows els ->
        ~ AtomSetImpl.In s (fv_rows rows `union` fv_exp els) ->
        Den (Node R_match_expr
               ([sym "match"; Node R_expr cs1; sym "do"] ++ a :: rest ++ [sym "done"]))
            (e_let e (close_exp s (lit_chain (e_fvar_f s) rows els)))
    | D_match_bool_var : forall cs1 x init c cs2 rows els l,
        Den (Node R_expr cs1) (e_fvar_f x) ->
        Den_lit_arms (init ++ [sym "else"; Node R_expr cs2]) rows els ->
        Den c l ->
        bool_cover (init ++ [Node R_arm [Node R_literal_pattern [c]; sym "then"; Node R_expr cs2]])
          = true ->
        Den (Node R_match_expr
               ([sym "match"; Node R_expr cs1; sym "do"] ++ init
                  ++ [Node R_arm [Node R_literal_pattern [c]; sym "then"; Node R_expr cs2]]
                  ++ [sym "done"]))
            (lit_chain (e_fvar_f x) rows els)
    | D_match_bool_let : forall cs1 e s init c cs2 rows els l,
        Den (Node R_expr cs1) e ->
        (forall x, e <> e_fvar_f x) ->
        Den_lit_arms (init ++ [sym "else"; Node R_expr cs2]) rows els ->
        Den c l ->
        bool_cover (init ++ [Node R_arm [Node R_literal_pattern [c]; sym "then"; Node R_expr cs2]])
          = true ->
        ~ AtomSetImpl.In s (fv_rows rows `union` fv_exp els) ->
        Den (Node R_match_expr
               ([sym "match"; Node R_expr cs1; sym "do"] ++ init
                  ++ [Node R_arm [Node R_literal_pattern [c]; sym "then"; Node R_expr cs2]]
                  ++ [sym "done"]))
            (e_let e (close_exp s (lit_chain (e_fvar_f s) rows els)))
    | D_repeat : forall cn n bs b s t g c,
        Den (Node R_expr cn) n ->
        Den_body bs b ->
        ~ AtomSetImpl.In c (loop_atoms (e_num 0) n b) ->
        apart (loop_atoms (e_num 0) n b) c [s; t; g] ->
        Den (Node R_repeat_loop
               ([sym "repeat"; Node R_expr cn; sym "times"; sym "do"] ++ bs ++ [sym "done"]))
            (counted s t g c (e_num 0) n bop_lt b)
    | D_count : forall x kf kt ca cz a z bs b s t g,
        word_tok "from" kf ->
        word_tok "to" kt ->
        Den (Node R_expr ca) a ->
        Den (Node R_expr cz) z ->
        Den_body bs b ->
        apart (loop_atoms a z b) (var_of x) [s; t; g] ->
        Den (Node R_count_loop
               ([Node R_for_kw [sym "for"]; ident x; Node R_from_kw [Leaf kf];
                 Node R_expr ca; Node R_to_kw [Leaf kt]; Node R_expr cz; sym "do"]
                  ++ bs ++ [sym "done"]))
            (counted s t g (var_of x) a z bop_lte b)
    | D_each : forall x ki cl xs bs b w tge tgl g r sp tp,
        word_tok "in" ki ->
        tag_lookup ltags "Empty" = Some (w, tge) ->
        tag_lookup ltags "Link" = Some (w, tgl) ->
        Den (Node R_expr cl) xs ->
        Den_body bs b ->
        apart (fv_exp xs `union` fv_exp b) (var_of x) [g; r; sp; tp] ->
        Den (Node R_each_loop
               ([Node R_for_kw [sym "for"]; ident x; Node R_in_kw [Leaf ki];
                 Node R_expr cl; sym "do"] ++ bs ++ [sym "done"]))
            (each_term w tge tgl g r sp tp (var_of x) xs b)
    | D_match_list : forall cs1 e a rest rows other w tge tgl fs s g,
        Den (Node R_expr cs1) e ->
        Den_larms (a :: rest) rows other ->
        tag_lookup ltags "Empty" = Some (w, tge) ->
        tag_lookup ltags "Link" = Some (w, tgl) ->
        fresh_apart (fv_exp e `union` lr_fv rows `union` opt_fv other
                       `union` atoms_of (List.map var_of (lr_names rows))) (s :: g :: fs) ->
        length fs = 3 * S (lr_longest rows) ->
        Den (Node R_match_expr
               ([sym "match"; Node R_expr cs1; sym "do"] ++ a :: rest ++ [sym "done"]))
            (lmatch var_of w tge tgl other fs rows e s g)
    | D_destr_list : forall ps xs ro vs semi bs v body w tge tgl s fs,
        Den_lpat ps xs ro ->
        (semi = [] \/ semi = [sym ";"]) ->
        Den (Node R_value vs) v ->
        Den_body bs body ->
        tag_lookup ltags "Empty" = Some (w, tge) ->
        tag_lookup ltags "Link" = Some (w, tgl) ->
        (forall es, lit_items w tge tgl v = Some es ->
                    fits_b (List.length es) (List.length xs) (has_rest ro) = false) ->
        fresh_apart (fv_exp body `union` atoms_of (List.map var_of (xs ++ match ro with Some r => [r] | None => [] end)))
                    (s :: fs) ->
        length fs = 3 * S (List.length xs) ->
        Den (Node R_destructure
               ([Node R_list_pattern ps; sym "="; Node R_value vs] ++ semi ++ bs))
            (e_let v (close_exp s
               (ltree_or_unit var_of w tge tgl (Some diverge) fs (e_fvar_f s)
                  [{| lr_items := xs; lr_rest := ro; lr_body := body |}] s)))
    | D_destr_lit : forall ps xs ro vs semi bs v body w tge tgl es ss,
        Den_lpat ps xs ro ->
        (semi = [] \/ semi = [sym ";"]) ->
        Den (Node R_value vs) v ->
        Den_body bs body ->
        tag_lookup ltags "Empty" = Some (w, tge) ->
        tag_lookup ltags "Link" = Some (w, tgl) ->
        lit_items w tge tgl v = Some es ->
        fits_b (List.length es) (List.length xs) (has_rest ro) = true ->
        fresh_apart (fv_exp v `union` fv_exp body
                       `union` atoms_of (List.map var_of (xs ++ match ro with Some r => [r] | None => [] end)))
                    ss ->
        List.length ss = List.length es ->
        Den (Node R_destructure
               ([Node R_list_pattern ps; sym "="; Node R_value vs] ++ semi ++ bs))
            (lit_bind var_of w tge tgl ss es xs ro body)
    | D_function_lp : forall kw ps prms bs body w tge tgl fs,
        Den_prms ps prms ->
        has_list prms = true ->
        Den_body bs body ->
        tag_lookup ltags "Empty" = Some (w, tge) ->
        tag_lookup ltags "Link" = Some (w, tgl) ->
        fresh_apart (fv_exp body `union` atoms_of (List.map var_of (lp_names prms)))
                    (lp_sources prms ++ fs) ->
        length fs = 3 * S (lp_longest prms) ->
        Den (Node R_function ([Leaf kw; sym "("; Node R_params ps; sym ")"; sym "do"]
                                ++ bs ++ [sym "done"]))
            (curry (List.map (lp_var var_of) prms)
               (rps_wrap prms (lps_wrap var_of w tge tgl fs prms body)))
    | D_function_rp : forall kw ps prms bs body,
        Den_prms ps prms ->
        has_list prms = false ->
        has_rec prms = true ->
        Den_body bs body ->
        fresh_apart (fv_exp body `union` atoms_of (List.map var_of (lp_names prms)))
                    (lp_sources prms) ->
        Den (Node R_function ([Leaf kw; sym "("; Node R_params ps; sym ")"; sym "do"]
                                ++ bs ++ [sym "done"]))
            (curry (List.map (lp_var var_of) prms) (rps_wrap prms body))
  with Den_decl : tree -> string -> exp -> Prop :=
    | DD_plain : forall x cs v,
        Den (Node R_value cs) v ->
        Den_decl (Node R_declaration [ident x; sym "="; Node R_value cs]) x v
    | DD_semi : forall x cs v,
        Den (Node R_value cs) v ->
        Den_decl (Node R_declaration [ident x; sym "="; Node R_value cs; sym ";"]) x v
    | DD_foreign : forall x fc T,
        Den_foreign fc T ->
        Den_decl (Node R_declaration [ident x; sym "="; Node R_foreign_decl fc]) x
                 (e_fvar_f (var_of (host_name x)))
    | DD_foreign_semi : forall x fc T,
        Den_foreign fc T ->
        Den_decl (Node R_declaration [ident x; sym "="; Node R_foreign_decl fc; sym ";"]) x
                 (e_fvar_f (var_of (host_name x)))
    | DD_foreign_type : forall x fc,
        boundary_typ x = None ->
        In x ftys ->
        Den_foreign_type fc ->
        Den_decl (Node R_declaration [ident x; sym "="; Node R_foreign_decl fc]) x e_unit
    | DD_foreign_type_semi : forall x fc,
        boundary_typ x = None ->
        In x ftys ->
        Den_foreign_type fc ->
        Den_decl (Node R_declaration [ident x; sym "="; Node R_foreign_decl fc; sym ";"]) x e_unit
  (* A block is read into its links and its result; [assemble] says what they
     mean together (Blocks.v). *)
  with Den_block : list tree -> exp -> Prop :=
    | DB_top : forall cs ls t,
        Den_blk e_unit cs ls t ->
        Den_block cs (assemble ls t)
  (* [Den_blk fin cs ls t]: [cs] has the links [ls] and the result [t], where
     [fin] is the result if [cs] ends without an expression. A list
     destructuring that ends [cs] has two readings: an expression, which
     [DK_chain] takes to the [match] of [D_destr_list] or the bindings of
     [D_destr_lit], and links of this block, which [DK_chain_list] takes
     (ListChain.v). *)
  with Den_blk : exp -> list tree -> list blk_link -> exp -> Prop :=
    | DK_chain : forall fin cs e,
        Den_math cs e ->
        Den_blk fin cs [] e
    | DK_end : forall fin,
        Den_blk fin [] [] fin
    | DK_skip : forall fin rest ls t,
        Den_blk fin rest ls t ->
        Den_blk fin (Node R_sequel [sym ";"] :: rest) ls t
    | DK_seq : forall fin c1 e1 rest ls t,
        Den_math c1 e1 ->
        Den_blk e_unit rest ls t ->
        Den_blk fin (c1 ++ Node R_sequel [sym ";"] :: rest) (L_run e1 :: ls) t
    | DK_decl : forall fin d rest x v ls t,
        Den_decl d x v ->
        Den_blk (e_fvar_f (var_of x)) rest ls t ->
        Den_blk fin (d :: rest) (link_of d (var_of x) v :: ls) t
    | DK_chain_list : forall fin ps xs ro vs semi cb v ls t w tge tgl s d cs,
        Den_lpat ps xs ro ->
        (semi = [] \/ semi = [sym ";"]) ->
        Den (Node R_value vs) v ->
        Den_blk e_unit cb ls t ->
        tag_lookup ltags "Empty" = Some (w, tge) ->
        tag_lookup ltags "Link" = Some (w, tgl) ->
        (forall es, lit_items w tge tgl v = Some es ->
                    fits_b (List.length es) (List.length xs) (has_rest ro) = false) ->
        fresh_apart (fv_exp v `union` links_fv ls `union` fv_exp t `union` atoms_of (names ls)
                       `union` atoms_of (List.map var_of (xs ++ match ro with Some r => [r] | None => [] end)))
                    (s :: d :: cs) ->
        length cs = length xs ->
        Den_blk fin
          [Node R_destructure
             ([Node R_list_pattern ps; sym "="; Node R_value vs] ++ semi ++ [Node R_expr cb])]
          (chain_links var_of w tge tgl s cs d xs ro v ++ ls) t
    | DK_chain_list_end : forall fin ps xs ro vs semi v w tge tgl s d cs,
        Den_lpat ps xs ro ->
        (semi = [] \/ semi = [sym ";"]) ->
        Den (Node R_value vs) v ->
        tag_lookup ltags "Empty" = Some (w, tge) ->
        tag_lookup ltags "Link" = Some (w, tgl) ->
        (forall es, lit_items w tge tgl v = Some es ->
                    fits_b (List.length es) (List.length xs) (has_rest ro) = false) ->
        fresh_apart (fv_exp v `union` atoms_of (List.map var_of (xs ++ match ro with Some r => [r] | None => [] end)))
                    (s :: d :: cs) ->
        length cs = length xs ->
        Den_blk fin
          [Node R_destructure ([Node R_list_pattern ps; sym "="; Node R_value vs] ++ semi)]
          (chain_links var_of w tge tgl s cs d xs ro v) e_unit
  with Den_math : list tree -> exp -> Prop :=
    | DM_run : forall cs items e,
        Den_run cs items ->
        resolve items = Some e ->
        Den_math cs e
  with Den_opd : list tree -> list item -> Prop :=
    | DO_val : forall cs e,
        Den_chain cs e ->
        Den_opd cs [I_val e]
    | DO_not : forall cs items,
        Den_opd cs items ->
        Den_opd (not_tree :: cs) (I_not :: items)
  with Den_run : list tree -> list item -> Prop :=
    | DR_one : forall cs items,
        Den_opd cs items ->
        Den_run cs items
    | DR_more : forall c1 is1 o c2 is2,
        Den_opd c1 is1 ->
        o <> L_not ->
        Den_run c2 is2 ->
        Den_run (c1 ++ lop_tree o :: c2) (is1 ++ I_op o :: is2)
  with Den_chain : list tree -> exp -> Prop :=
    | DC_head : forall t rest e0 e,
        Den t e0 ->
        Den_posts e0 rest e ->
        Den_chain (t :: rest) e
    | DC_paren : forall cs rest e0 e,
        Den (Node R_expr cs) e0 ->
        Den_posts e0 rest e ->
        Den_chain (sym "(" :: Node R_expr cs :: sym ")" :: rest) e
    | DC_tag : forall x w tg rest e,
        tag_lookup tags x = Some (w, tg) ->
        ~ starts_call rest ->
        Den_posts (e_con w tg e_unit) rest e ->
        Den_chain (ident x :: rest) e
    | DC_tag_call : forall x w tg args es rest e,
        tag_lookup tags x = Some (w, tg) ->
        Den_args args es ->
        Den_posts (e_con w tg (payload es)) rest e ->
        Den_chain (ident x :: Node R_call [sym "("; Node R_arguments args; sym ")"] :: rest) e
    | DC_tag_unit : forall x w tg rest e,
        tag_lookup tags x = Some (w, tg) ->
        Den_posts (e_con w tg e_unit) rest e ->
        Den_chain (ident x :: Node R_call [sym "("; sym ")"] :: rest) e
  with Den_posts : exp -> list tree -> exp -> Prop :=
    | DP_nil : forall e,
        Den_posts e [] e
    | DP_access : forall e l rest e',
        ~ starts_call rest ->
        Den_posts (e_proj e (lab l)) rest e' ->
        Den_posts e (Node R_access [sym "."; ident l] :: rest) e'
    | DP_take : forall e l rest e',
        Den_posts (e_proj e (lab l)) rest e' ->
        Den_posts e (Node R_take [sym "::"; ident l] :: rest) e'
    | DP_try : forall e rest e',
        Den_posts (try_mark e) rest e' ->
        Den_posts e (Node R_try_op [sym "?"] :: rest) e'
    | DP_dot_path : forall e l args es rest e',
        is_path e = true ->
        Den_args args es ->
        Den_posts (apps (e_proj e (lab l)) (e :: es)) rest e' ->
        Den_posts e
          (Node R_access [sym "."; ident l]
             :: Node R_call [sym "("; Node R_arguments args; sym ")"] :: rest) e'
    | DP_dot_bind : forall e s l args es rest e',
        is_path e = false ->
        Forall (fun a => ~ AtomSetImpl.In s (fv_exp a)) es ->
        Den_args args es ->
        Den_posts (e_let e (close_exp s (apps (e_proj (e_fvar_f s) (lab l))
                                             (e_fvar_f s :: es)))) rest e' ->
        Den_posts e
          (Node R_access [sym "."; ident l]
             :: Node R_call [sym "("; Node R_arguments args; sym ")"] :: rest) e'
    | DP_call : forall e args es rest e',
        Den_args args es ->
        Den_posts (apps e es) rest e' ->
        Den_posts e (Node R_call [sym "("; Node R_arguments args; sym ")"] :: rest) e'
    | DP_call_unit : forall e rest e',
        Den_posts (e_app e e_unit) rest e' ->
        Den_posts e (Node R_call [sym "("; sym ")"] :: rest) e'
    | DP_dot_path_unit : forall e l rest e',
        is_path e = true ->
        Den_posts (apps (e_proj e (lab l)) [e]) rest e' ->
        Den_posts e
          (Node R_access [sym "."; ident l]
             :: Node R_call [sym "("; sym ")"] :: rest) e'
    | DP_dot_bind_unit : forall e s l rest e',
        is_path e = false ->
        Den_posts (e_let e (close_exp s (apps (e_proj (e_fvar_f s) (lab l)) [e_fvar_f s])))
                  rest e' ->
        Den_posts e
          (Node R_access [sym "."; ident l]
             :: Node R_call [sym "("; sym ")"] :: rest) e'
  with Den_args : list tree -> list exp -> Prop :=
    | DA_last : forall t e,
        Den t e ->
        Den_args [t] [e]
    | DA_trailing : forall t e,
        Den t e ->
        Den_args [t; sym ","] [e]
    | DA_more : forall t e rest es,
        Den t e ->
        Den_args rest es ->
        Den_args (t :: sym "," :: rest) (e :: es)
  with Den_params : list tree -> list string -> Prop :=
    | DPa_one : forall x,
        Den_params [ident x] [x]
    | DPa_more : forall x rest xs,
        Den_params rest xs ->
        Den_params (ident x :: sym "," :: rest) (x :: xs)
  with Den_items : list tree -> fields -> Prop :=
    | DI_end :
        Den_items [sym "}"] fs_nil
    | DI_field : forall f l e rest fs,
        Den_field f l e ->
        Den_sep rest fs ->
        Den_items (f :: rest) (fs_cons (lab l) e fs)
  with Den_sep : list tree -> fields -> Prop :=
    | DS_end :
        Den_sep [sym "}"] fs_nil
    | DS_more : forall rest fs,
        Den_items rest fs ->
        Den_sep (sym "," :: rest) fs
  with Den_field : tree -> string -> exp -> Prop :=
    | DF : forall l cs e,
        Den (Node R_expr cs) e ->
        Den_field (Node R_field [ident l; sym ":"; Node R_expr cs]) l e
  with Den_arm : tree -> gdecl -> nat -> exp -> Prop :=
    | DArm : forall pcs t xs cs body w tg s,
        Den_tpat pcs t xs ->
        tag_lookup tags t = Some (w, tg) ->
        Den (Node R_expr cs) body ->
        ~ AtomSetImpl.In s (fv_exp body) ->
        (forall x, List.In x xs -> s <> var_of x) ->
        Den_arm (Node R_arm [Node R_pattern pcs; sym "then"; Node R_expr cs])
                w tg (close_exp s (slot_lets var_of s 0 xs body))
  with Den_arms : list tree -> arms -> Prop :=
    | DAr_nil : Den_arms [] arms_nil
    | DAr_else : forall cs e,
        Den (Node R_expr cs) e ->
        Den_arms [sym "else"; Node R_expr cs] (arms_else e)
    | DAr_cons : forall a w tg b rest ars,
        Den_arm a w tg b ->
        Den_arms rest ars ->
        Den_arms (a :: rest) (arms_cons tg b ars)
  with Den_lit_arm : tree -> exp -> exp -> Prop :=
    | DLA : forall c cs l b,
        Den c l ->
        Den (Node R_expr cs) b ->
        Den_lit_arm (Node R_arm [Node R_literal_pattern [c]; sym "then"; Node R_expr cs]) l b
  with Den_lit_arms : list tree -> list (exp * exp) -> exp -> Prop :=
    | DLs_else : forall cs e,
        Den (Node R_expr cs) e ->
        Den_lit_arms [sym "else"; Node R_expr cs] [] e
    | DLs_cons : forall a l b rest rows els,
        Den_lit_arm a l b ->
        Den_lit_arms rest rows els ->
        Den_lit_arms (a :: rest) ((l, b) :: rows) els
  with Den_body : list tree -> exp -> Prop :=
    | DBo_none :
        Den_body [] e_unit
    | DBo_some : forall cs e,
        Den (Node R_expr cs) e ->
        Den_body [Node R_expr cs] e
  with Den_larm : tree -> lrow -> Prop :=
    | DLA_arm : forall ps xs ro cs body,
        Den_lpat ps xs ro ->
        Den (Node R_expr cs) body ->
        Den_larm (Node R_arm [Node R_list_pattern ps; sym "then"; Node R_expr cs])
                 {| lr_items := xs; lr_rest := ro; lr_body := body |}
  with Den_larms : list tree -> list lrow -> option exp -> Prop :=
    | DLRs_end : Den_larms [] [] None
    | DLRs_else : forall cs e,
        Den (Node R_expr cs) e ->
        Den_larms [sym "else"; Node R_expr cs] [] (Some e)
    | DLRs_cons : forall a row rest rows o,
        Den_larm a row ->
        Den_larms rest rows o ->
        Den_larms (a :: rest) (row :: rows) o.

End Denotation.

(* A block that binds nothing, whatever the bindings before it. *)
Definition BlkG `{TT : TagTable} var_of tbl cs e : Prop :=
  forall fin, Den_blk var_of tbl fin cs [] e.

Lemma D_expr_g : forall `{TT : TagTable} var_of tbl cs e,
  BlkG var_of tbl cs e -> Den var_of tbl (Node R_expr cs) e.
Proof.
  intros TT var_of tbl cs e H.
  exact (D_expr var_of tbl cs e (DB_top var_of tbl cs [] e (H e_unit))).
Qed.

Lemma DB_chain : forall `{TT : TagTable} var_of tbl cs e,
  Den_math var_of tbl cs e -> Den_block var_of tbl cs e.
Proof.
  intros TT var_of tbl cs e H.
  exact (DB_top var_of tbl cs [] e (DK_chain var_of tbl e_unit cs e H)).
Qed.

(* A block that names nothing ahead of a value and nothing twice denotes its
   links read top to bottom. *)
Lemma DB_in_order : forall `{TT : TagTable} var_of tbl cs ls t e,
  Den_blk var_of tbl e_unit cs ls t -> InOrder ls -> straight ls t = e ->
  Den_block var_of tbl cs e.
Proof.
  intros TT var_of tbl cs ls t e H Hord <-. rewrite <- (assemble_in_order ls t Hord).
  exact (DB_top var_of tbl cs ls t H).
Qed.

(* A chain, and one infix operator between two chains, read as before. *)
Lemma DM_chain : forall `{TT : TagTable} var_of tbl cs e,
  Den_chain var_of tbl cs e -> Den_math var_of tbl cs e.
Proof.
  intros TT var_of tbl cs e H.
  apply (DM_run var_of tbl cs [I_val e] e); [ | reflexivity ].
  apply DR_one. apply DO_val. exact H.
Qed.

Lemma DM_bin : forall `{TT : TagTable} var_of tbl c1 c2 o e1 e2,
  Den_chain var_of tbl c1 e1 ->
  Den_chain var_of tbl c2 e2 ->
  Den_math var_of tbl (c1 ++ op_tree o :: c2) (e_bin e1 o e2).
Proof.
  intros TT var_of tbl c1 c2 o e1 e2 H1 H2.
  apply (DM_run var_of tbl _ [I_val e1; I_op (L_bin o); I_val e2]);
    [ | reflexivity ].
  change (op_tree o) with (lop_tree (L_bin o)).
  apply (DR_more var_of tbl c1 [I_val e1] (L_bin o) c2 [I_val e2]);
    [ apply DO_val; exact H1 | discriminate | apply DR_one; apply DO_val; exact H2 ].
Qed.

Scheme Den_ind' := Induction for Den Sort Prop
with Den_decl_ind' := Induction for Den_decl Sort Prop
with Den_block_ind' := Induction for Den_block Sort Prop
with Den_blk_ind' := Induction for Den_blk Sort Prop
with Den_math_ind' := Induction for Den_math Sort Prop
with Den_opd_ind' := Induction for Den_opd Sort Prop
with Den_run_ind' := Induction for Den_run Sort Prop
with Den_chain_ind' := Induction for Den_chain Sort Prop
with Den_posts_ind' := Induction for Den_posts Sort Prop
with Den_args_ind' := Induction for Den_args Sort Prop
with Den_params_ind' := Induction for Den_params Sort Prop
with Den_items_ind' := Induction for Den_items Sort Prop
with Den_sep_ind' := Induction for Den_sep Sort Prop
with Den_field_ind' := Induction for Den_field Sort Prop
with Den_arm_ind' := Induction for Den_arm Sort Prop
with Den_arms_ind' := Induction for Den_arms Sort Prop
with Den_lit_arm_ind' := Induction for Den_lit_arm Sort Prop
with Den_lit_arms_ind' := Induction for Den_lit_arms Sort Prop
with Den_body_ind' := Induction for Den_body Sort Prop
with Den_larm_ind' := Induction for Den_larm Sort Prop
with Den_larms_ind' := Induction for Den_larms Sort Prop.
Combined Scheme Den_mutind from Den_ind', Den_decl_ind', Den_block_ind',
  Den_blk_ind', Den_math_ind', Den_opd_ind', Den_run_ind', Den_chain_ind', Den_posts_ind', Den_args_ind', Den_params_ind',
  Den_items_ind', Den_sep_ind', Den_field_ind', Den_arm_ind', Den_arms_ind',
  Den_lit_arm_ind', Den_lit_arms_ind', Den_body_ind', Den_larm_ind', Den_larms_ind'.

(* ---- T1, the denotation half: whatever a derivation denotes is locally closed ---- *)

Lemma den_lc : forall `{TT : TagTable} var_of tbl,
  (forall t e, Den var_of tbl t e -> lc e) /\
  (forall d x v, Den_decl var_of tbl d x v -> lc v) /\
  (forall cs e, Den_block var_of tbl cs e -> lc e) /\
  (forall fin cs ls t, Den_blk var_of tbl fin cs ls t -> lc fin ->
     Forall (fun l => lc (term l)) ls /\ lc t) /\
  (forall cs e, Den_math var_of tbl cs e -> lc e) /\
  (forall cs items, Den_opd var_of tbl cs items -> Forall item_lc items) /\
  (forall cs items, Den_run var_of tbl cs items -> Forall item_lc items) /\
  (forall cs e, Den_chain var_of tbl cs e -> lc e) /\
  (forall e0 cs e, Den_posts var_of tbl e0 cs e -> lc e0 -> lc e) /\
  (forall cs es, Den_args var_of tbl cs es -> Forall lc es) /\
  (forall ps xs, Den_params var_of tbl ps xs -> True) /\
  (forall cs fs, Den_items var_of tbl cs fs -> lcf fs) /\
  (forall cs fs, Den_sep var_of tbl cs fs -> lcf fs) /\
  (forall f l e, Den_field var_of tbl f l e -> lc e) /\
  (forall a w tg b, Den_arm var_of tbl a w tg b -> lc_at 1 b) /\
  (forall cs ars, Den_arms var_of tbl cs ars -> lca ars) /\
  (forall a l b, Den_lit_arm var_of tbl a l b -> lc l /\ lc b) /\
  (forall cs rows els, Den_lit_arms var_of tbl cs rows els ->
     Forall (fun r => lc (fst r) /\ lc (snd r)) rows /\ lc els) /\
  (forall cs e, Den_body var_of tbl cs e -> lc e) /\
  (forall a row, Den_larm var_of tbl a row -> lc (lr_body row)) /\
  (forall cs rows o, Den_larms var_of tbl cs rows o ->
     Forall (fun r => lc (lr_body r)) rows /\ (forall e, o = Some e -> lc e)).
Proof.
  intros TT var_of tbl.
  apply Den_mutind.
  - (* num *) intros n. exact I.
  - (* dec *) intros d. exact I.
  - (* true *) exact I.
  - (* false *) exact I.
  - (* name *) intros x _. exact I.
  - (* expr *) intros cs e Hblock IH. exact IH.
  - (* value *) intros cs e Hchain IH. exact IH.
  - (* function *)
    intros kw ps xs cs body Hps _ Hbody IHbody.
    assert (Hcurry : lc (curry (List.map var_of xs) body))
      by (apply lc_curry; exact IHbody).
    exact Hcurry.
  - (* function, no parameters: one hidden parameter *)
    intros kw bs body s Hbody IHbody Hfresh.
    exact (lc_unit_arg s body IHbody).
  - (* function, empty body *)
    intros kw ps xs Hps _. exact (lc_curry (List.map var_of xs) e_unit I).
  - (* record *) intros items fs Hitems IH. exact IH.
  - (* record with a spread: the nest of single spreads *)
    intros cs base rest fs Hbase IHbase Hsep IHsep.
    exact (lc_spread_nest fs base IHbase IHsep).
  - (* destructuring *)
    intros ps xs ro vs semi cs v body s Hpat Hsemi Hv IHv Hbody IHbody Hfresh Hdistinct.
    assert (Hclose : lc_at 1 (close_exp s (unpack var_of tbl s xs ro body)))
      by (apply (proj1 lc_close_mut); exact (lc_unpack var_of tbl s xs ro body IHbody)).
    exact (conj IHv Hclose).
  - (* destructuring, no body *)
    intros ps xs ro vs semi v s Hpat Hsemi Hv IHv Hdistinct.
    assert (Hclose : lc_at 1 (close_exp s (unpack var_of tbl s xs ro (e_fvar_f (var_of (last_name xs ro))))))
      by (apply (proj1 lc_close_mut); exact (lc_unpack var_of tbl s xs ro (e_fvar_f (var_of (last_name xs ro))) I)).
    exact (conj IHv Hclose).
  - (* local *)
    intros d x v cs ls t Hd IHd Hblk IHblk. destruct (IHblk I) as [IHls IHt].
    apply lc_assemble; [ constructor; [ unfold link_of; destruct (is_host_decl d), (is_fn_decl d); exact IHd | exact IHls ] | exact IHt ].
  - (* local, no body: its value *)
    intros d x v Hd IHd. apply lc_assemble; [ | exact I ].
    constructor; [ unfold link_of; destruct (is_host_decl d), (is_fn_decl d); exact IHd | constructor ].
  - (* string *) intros q s. exact I.
  - (* conditional *)
    intros cs1 cs2 cs3 e1 e2 e3 H1 IH1 H2 IH2 H3 IH3. exact (conj IH1 (conj IH2 IH3)).
  - (* conditional, no else: the missing branch is the unit value *)
    intros cs1 cs2 e1 e2 H1 IH1 H2 IH2. exact (conj IH1 (conj IH2 I)).
  - (* negation of a whole number *) intros n. exact I.
  - (* negation of a decimal *) intros d. exact I.
  - (* negation: 0 - x *)
    intros cs e Hchain IH Hbare. exact (conj I IH).
  - (* negation of a negation *)
    intros cs e Hneg IH. exact (conj I IH).
  - (* empty list *) intros we tge _. exact I.
  - (* list literal *)
    intros args es we tge wl tgl _ _ Hargs IH. exact (lc_list_of we tge wl tgl es IH).
  - (* match on tags *)
    intros cs1 a rest e w tg b ars He IHe Ha IHa Hrest IHrest.
    exact (conj IHe (conj IHa IHrest)).
  - (* match on literals, scrutinee a variable *)
    intros cs1 x a rest rows els Hs IHs Harms [IHrows IHels].
    exact (lc_lit_chain (e_fvar_f x) rows els I IHrows IHels).
  - (* match on literals, scrutinee bound once *)
    intros cs1 e s a rest rows els He IHe Hnotvar Harms [IHrows IHels] Hfresh.
    assert (Hchain : lc (lit_chain (e_fvar_f s) rows els))
      by exact (lc_lit_chain (e_fvar_f s) rows els I IHrows IHels).
    assert (Hclose : lc_at 1 (close_exp s (lit_chain (e_fvar_f s) rows els)))
      by (apply (proj1 lc_close_mut); exact Hchain).
    exact (conj IHe Hclose).
  - (* match on literals, the last arm in place of the else, scrutinee a variable *)
    intros cs1 x init c cs2 rows els l Hs IHs Harms [IHrows IHels] Hc IHc Hcover.
    exact (lc_lit_chain (e_fvar_f x) rows els I IHrows IHels).
  - (* match on literals, the last arm in place of the else, scrutinee bound once *)
    intros cs1 e s init c cs2 rows els l He IHe Hnotvar Harms [IHrows IHels] Hc IHc Hcover Hfresh.
    assert (Hchain : lc (lit_chain (e_fvar_f s) rows els))
      by exact (lc_lit_chain (e_fvar_f s) rows els I IHrows IHels).
    assert (Hclose : lc_at 1 (close_exp s (lit_chain (e_fvar_f s) rows els)))
      by (apply (proj1 lc_close_mut); exact Hchain).
    exact (conj IHe Hclose).
  - (* repeat *)
    intros cn n bs b s t g c Hn IHn Hb IHb Hc Happ.
    exact (lc_counted s t g c (e_num 0) n bop_lt b I IHn IHb).
  - (* for i from a to b *)
    intros x kf kt ca cz a z bs b s t g Hf Ht Ha IHa Hz IHz Hb IHb Happ.
    exact (lc_counted s t g (var_of x) a z bop_lte b IHa IHz IHb).
  - (* for x in xs *)
    intros x ki cl xs bs b w tge tgl g r sp tp Hi He Hl Hx IHx Hb IHb Happ.
    exact (lc_each_term w tge tgl g r sp tp (var_of x) xs b IHx IHb).
  - (* a match on list patterns: the decision tree *)
    intros cs1 e a rest rows other w tge tgl fs s g He IHe Harms IHarms Hl1 Hl2 Hfresh Hlen.
    destruct IHarms as [IHrows IHother].
    exact (lc_lmatch var_of w tge tgl other fs rows e s g IHe IHrows IHother).
  - (* a list pattern destructured from a value that is not a literal that fits *)
    intros ps xs ro vs semi bs v body w tge tgl s fs Hpat Hsemi Hv IHv Hb IHb Hl1 Hl2 Hlit Hfresh Hlen.
    assert (Htree : lc_at 1 (close_exp s
              (ltree_or_unit var_of w tge tgl (Some diverge) fs (e_fvar_f s)
                 [{| lr_items := xs; lr_rest := ro; lr_body := body |}] s)))
      by (apply (proj1 lc_close_mut);
          apply lc_ltree_or_unit; [ exact I | | ];
          [ apply Forall_cons; [ exact IHb | apply Forall_nil ]
          | intros o Ho; injection Ho as <-; exact lc_diverge ]).
    exact (conj IHv Htree).
  - (* a list pattern destructured from a literal that fits *)
    intros ps xs ro vs semi bs v body w tge tgl es ss Hpat Hsemi Hv IHv Hb IHb Hl1 Hl2 Hlit Hfits Hfresh Hlen.
    exact (lc_lit_bind var_of w tge tgl ss es xs ro body IHb (lc_lit_items w tge tgl v es Hlit IHv)).
  - (* a function with list-pattern parameters *)
    intros kw ps prms bs body w tge tgl fs Hps Hlist Hb IHb Hl1 Hl2 Hfresh Hlen.
    exact (lc_curry _ _ (lc_rps_wrap var_of tbl prms _
                           (lc_lps_wrap var_of w tge tgl fs prms body IHb))).
  - (* a function with record-pattern parameters *)
    intros kw ps prms bs body Hps Hlist Hrec Hb IHb Hfresh.
    exact (lc_curry _ _ (lc_rps_wrap var_of tbl prms body IHb)).
  - (* decl, plain *) intros x cs v Hv IH. exact IH.
  - (* decl, with semicolon *) intros x cs v Hv IH. exact IH.
  - (* decl, a foreign function *) intros x fc T Hf. exact I.
  - (* decl, a foreign function with semicolon *) intros x fc T Hf. exact I.
  - (* decl, a foreign type *) intros x fc Hb Hi Hf. exact I.
  - (* decl, a foreign type with semicolon *) intros x fc Hb Hi Hf. exact I.
  - (* block, its links put together *)
    intros cs ls t Hblk IH. destruct (IH I) as [IHls IHt]. exact (lc_assemble ls t IHls IHt).
  - (* block, a chain *) intros fin cs e Hmath IH Hfin. split; [ constructor | exact IH ].
  - (* block, nothing left *) intros fin Hfin. split; [ constructor | exact Hfin ].
  - (* block, a stray semicolon *)
    intros fin rest ls t Hrest IH Hfin. exact (IH Hfin).
  - (* block, a statement *)
    intros fin c1 e1 rest ls t Hmath IHmath Hrest IHrest Hfin.
    destruct (IHrest I) as [IHls IHt]. split; [ constructor; assumption | exact IHt ].
  - (* block, a binding *)
    intros fin d rest x v ls t Hd IHd Hrest IHrest Hfin.
    destruct (IHrest I) as [IHls IHt]. split; [ | exact IHt ].
    constructor; [ unfold link_of; destruct (is_host_decl d), (is_fn_decl d); exact IHd | exact IHls ].
  - (* block, a list destructuring as links *)
    intros fin ps xs ro vs semi cb v ls t w tge tgl s d cs Hpat Hsemi Hv IHv Hrest IHrest
      Hl1 Hl2 Hlit Hfresh Hlen Hfin.
    destruct (IHrest I) as [IHls IHt]. split; [ | exact IHt ].
    apply Forall_app. split; [ apply lc_chain_links; exact IHv | exact IHls ].
  - (* block, a list destructuring as links, nothing after it *)
    intros fin ps xs ro vs semi v w tge tgl s d cs Hpat Hsemi Hv IHv Hl1 Hl2 Hlit Hfresh Hlen Hfin.
    split; [ apply lc_chain_links; exact IHv | exact I ].
  - (* math: the run_precedence resolved *)
    intros cs items e Hrun IH Hres. exact (resolve_lc items e IH Hres).
  - (* operand, a chain *)
    intros cs e Hchain IH. exact (Forall_cons (I_val e) IH (Forall_nil _)).
  - (* operand, behind a not *)
    intros cs items Hopd IH. exact (Forall_cons I_not I IH).
  - (* run_precedence, one operand *)
    intros cs items Hopd IH. exact IH.
  - (* run_precedence, an operator and more *)
    intros c1 is1 o c2 is2 Hopd IH1 Hne Hrun IH2.
    apply Forall_app. split; [ exact IH1 | exact (Forall_cons (I_op o) I IH2) ].
  - (* chain, head *)
    intros t rest e0 e Ht IHt Hposts IHposts. exact (IHposts IHt).
  - (* chain, parenthesised *)
    intros cs rest e0 e Hexpr IHexpr Hposts IHposts. exact (IHposts IHexpr).
  - (* chain, a tag with no payload *)
    intros x w tg rest e Hlookup Hnocall Hposts IHposts. exact (IHposts I).
  - (* chain, a tag with a payload *)
    intros x w tg args es rest e Hlookup Hargs IHargs Hposts IHposts.
    exact (IHposts (lc_payload es IHargs)).
  - (* chain, a tag called with no arguments *)
    intros x w tg rest e Hlookup Hposts IHposts. exact (IHposts I).
  - (* posts, none *) intros e Hlc. exact Hlc.
  - (* posts, access *)
    intros e l rest e' Hnocall Hrest IHrest Hlc.
    assert (Hproj : lc (e_proj e (lab tbl l))) by exact Hlc.
    exact (IHrest Hproj).
  - (* posts, take *)
    intros e l rest e' Hrest IHrest Hlc.
    assert (Hproj : lc (e_proj e (lab tbl l))) by exact Hlc.
    exact (IHrest Hproj).
  - (* posts, try *)
    intros e rest e' Hrest IHrest Hlc.
    assert (Hmark : lc (try_mark e)) by exact Hlc.
    exact (IHrest Hmark).
  - (* posts, dot call on a path: the receiver is repeated and passed first *)
    intros e l args es rest e' Hpath Hargs IHargs Hrest IHrest Hlc.
    assert (Hrecv : Forall lc (e :: es)) by (apply Forall_cons; assumption).
    assert (Happs : lc (apps (e_proj e (lab tbl l)) (e :: es)))
      by (apply lc_apps; [ exact Hlc | exact Hrecv ]).
    exact (IHrest Happs).
  - (* posts, dot call on another receiver: bound once to a hidden name *)
    intros e s l args es rest e' Hnotpath Hfresh Hargs IHargs Hrest IHrest Hlc.
    assert (Hrecv : Forall lc (e_fvar_f s :: es))
      by (apply Forall_cons; [ exact I | exact IHargs ]).
    assert (Happs : lc (apps (e_proj (e_fvar_f s) (lab tbl l)) (e_fvar_f s :: es)))
      by (apply lc_apps; [ exact I | exact Hrecv ]).
    assert (Hclose : lc_at 1 (close_exp s (apps (e_proj (e_fvar_f s) (lab tbl l))
                                              (e_fvar_f s :: es))))
      by (apply (proj1 lc_close_mut); exact Happs).
    exact (IHrest (conj Hlc Hclose)).
  - (* posts, call *)
    intros e args es rest e' Hargs IHargs Hrest IHrest Hlc.
    assert (Happs : lc (apps e es)) by (apply lc_apps; assumption).
    exact (IHrest Happs).
  - (* posts, a call with no arguments: applied to the unit value *)
    intros e rest e' Hrest IHrest Hlc. exact (IHrest (conj Hlc I)).
  - (* posts, dot call on a path with no other arguments *)
    intros e l rest e' Hpath Hrest IHrest Hlc.
    assert (Happs : lc (apps (e_proj e (lab tbl l)) [e]))
      by (apply lc_apps; [ exact Hlc | apply Forall_cons; [ exact Hlc | apply Forall_nil ] ]).
    exact (IHrest Happs).
  - (* posts, dot call on another receiver with no other arguments *)
    intros e s l rest e' Hnotpath Hrest IHrest Hlc.
    assert (Happs : lc (apps (e_proj (e_fvar_f s) (lab tbl l)) [e_fvar_f s]))
      by (apply lc_apps; [ exact I | apply Forall_cons; [ exact I | apply Forall_nil ] ]).
    assert (Hclose : lc_at 1 (close_exp s (apps (e_proj (e_fvar_f s) (lab tbl l)) [e_fvar_f s])))
      by (apply (proj1 lc_close_mut); exact Happs).
    exact (IHrest (conj Hlc Hclose)).
  - (* args, last *) intros t e Ht IH. exact (Forall_cons e IH (Forall_nil lc)).
  - (* args, trailing comma *) intros t e Ht IH. exact (Forall_cons e IH (Forall_nil lc)).
  - (* args, more *)
    intros t e rest es Ht IHt Hrest IHrest. exact (Forall_cons e IHt IHrest).
  - (* params, one *) intros x. exact I.
  - (* params, more *) intros x rest xs Hrest IH. exact I.
  - (* items, end *) exact I.
  - (* items, field *)
    intros f l e rest fs Hf IHf Hsep IHsep. exact (conj IHf IHsep).
  - (* sep, end *) exact I.
  - (* sep, more *) intros rest fs Hitems IH. exact IH.
  - (* field *) intros l cs e Hexpr IH. exact IH.
  - (* arm: the payload variable is closed over the slot bindings *)
    intros pcs t xs cs body w tg s Hpat Hlookup Hbody IHbody Hfresh Hdistinct.
    exact (proj1 lc_close_mut _ 0 s (lc_slot_lets var_of xs s 0 body IHbody)).
  - (* arms, none *) exact I.
  - (* arms, else *) intros cs e He IH. exact IH.
  - (* arms, one more *)
    intros a w tg b rest ars Ha IHa Hrest IHrest. exact (conj IHa IHrest).
  - (* literal arm *) intros c cs l b Hc IHc Hb IHb. exact (conj IHc IHb).
  - (* literal arms, else *)
    intros cs e He IH. exact (conj (Forall_nil _) IH).
  - (* literal arms, one more *)
    intros a l b rest rows els Ha [IHl IHb] Hrest [IHrows IHels].
    exact (conj (Forall_cons (l, b) (conj IHl IHb) IHrows) IHels).
  - (* loop body, none *) exact I.
  - (* loop body, one *) intros cs e He IH. exact IH.
  - (* list arm *) intros ps xs ro cs body Hpat Hb IH. exact IH.
  - (* list arms, none *) split; [ apply Forall_nil | intros e H; discriminate H ].
  - (* list arms, else *)
    intros cs e He IH. split; [ apply Forall_nil | intros e' H; injection H as <-; exact IH ].
  - (* list arms, one more *)
    intros a row rest rows o Ha IHa Hrest [IHrows IHo].
    exact (conj (Forall_cons row IHa IHrows) IHo).
Qed.

(* ---- the generated local-closure predicate ---- *)

(* The soundness development reads local closure off [lc_at]; the generated
   [lc_exp] (universal binder clause) is the one ADR 0030 names. They agree on
   locally closed terms. *)

Fixpoint size (e : exp) : nat :=
  match e with
  | e_fvar_b _ | e_fvar_f _ | e_num _ | e_dec _ | e_true | e_false | e_unit | e_str _ => 1
  | e_abs b => S (size b)
  | e_app a b | e_let a b => S (size a + size b)
  | e_letrec fs b => S (size_fields fs + size b)
  | e_rec fs => S (size_fields fs)
  | e_proj a _ => S (size a)
  | e_ite a b c => S (size a + size b + size c)
  | e_bin a _ b => S (size a + size b)
  | e_tofloat a => S (size a)
  | e_con _ _ a => S (size a)
  | e_match _ a ars => S (size a + size_arms ars)
  | e_spread a _ b => S (size a + size b)
  | e_restrict a _ => S (size a)
  | e_fold a => S (size a)
  | e_unfold a => S (size a)
  end
with size_fields (fs : fields) : nat :=
  match fs with
  | fs_nil => 1
  | fs_cons _ e fs' => S (size e + size_fields fs')
  | fs_meth _ e fs' => S (size e + size_fields fs')
  end
with size_arms (ars : arms) : nat :=
  match ars with
  | arms_nil => 1
  | arms_else e => S (size e)
  | arms_cons _ e ars' => S (size e + size_arms ars')
  end.

Lemma open_size_mut :
  (forall e k x, size (open_exp_wrt_exp_rec k (e_fvar_f x) e) = size e) /\
  (forall fs k x, size_fields (open_fields_wrt_exp_rec k (e_fvar_f x) fs) = size_fields fs) /\
  (forall ars k x, size_arms (open_arms_wrt_exp_rec k (e_fvar_f x) ars) = size_arms ars).
Proof.
  apply exp_fields_mutind; simpl; intros.
  - (* bound index *)
    destruct (lt_eq_lt_dec n k) as [[Hlt | Heq] | Hgt]; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - (* abs *) rewrite H. reflexivity.
  - (* app *) rewrite H, H0. reflexivity.
  - (* let *) rewrite H, H0. reflexivity.
  - (* letrec *) rewrite H, H0. reflexivity.
  - (* rec *) rewrite H. reflexivity.
  - (* proj *) rewrite H. reflexivity.
  - reflexivity.
  - reflexivity.
  - (* ite *) rewrite H, H0, H1. reflexivity.
  - (* bin *) rewrite H, H0. reflexivity.
  - (* tofloat *) rewrite H. reflexivity.
  - (* con *) rewrite H. reflexivity.
  - (* match *) rewrite H, H0. reflexivity.
  - (* spread *) rewrite H, H0. reflexivity.
  - (* restrict *) rewrite H. reflexivity.
  - (* fold *) rewrite H. reflexivity.
  - (* unfold *) rewrite H. reflexivity.
  - reflexivity.
  - (* cons *) rewrite H, H0. reflexivity.
  - (* cons *) rewrite H, H0. reflexivity.
  - reflexivity.
  - (* else *) rewrite H. reflexivity.
  - (* arm *) rewrite H, H0. reflexivity.
Qed.

Lemma lc_lc_exp_bounded : forall m,
  (forall e, size e <= m -> lc e -> lc_exp e) /\
  (forall fs, size_fields fs <= m -> lcf fs -> lc_fields fs) /\
  (forall ars, size_arms ars <= m -> lca ars -> lc_arms ars).
Proof.
  induction m as [| m IH]; split; [ | split | | split ]; intros t Hsize Hlc.
  - destruct t; simpl in Hsize; lia.
  - destruct t; simpl in Hsize; lia.
  - destruct t; simpl in Hsize; lia.
  - destruct IH as [IHe [IHfs IHars]].
    destruct t as [i | x | n | d | | | b | a b | a b | fs0 b0 | fs | a l | | q | a b c | a o b | a | w tg a0 | w a0 ars | a3 l3 a4 | a5 l5 | a1 | a2];
      unfold lc, lcf in Hlc; simpl in Hsize, Hlc.
    + lia.
    + apply lc_e_fvar_f.
    + apply lc_e_num.
    + apply lc_e_dec.
    + apply lc_e_true.
    + apply lc_e_false.
    + (* abs *)
      apply lc_e_abs. intros x.
      assert (Hopen : lc (open_exp_wrt_exp b (e_fvar_f x)))
        by (apply (proj1 open_lc_at_mut); exact Hlc).
      assert (Hsmaller : size (open_exp_wrt_exp b (e_fvar_f x)) <= m)
        by (unfold open_exp_wrt_exp; rewrite (proj1 open_size_mut); lia).
      exact (IHe _ Hsmaller Hopen).
    + (* app *)
      destruct Hlc as [Ha Hb].
      apply lc_e_app; [ apply IHe | apply IHe ]; try assumption; lia.
    + (* let *)
      destruct Hlc as [Ha Hb].
      apply lc_e_let.
      * apply IHe; [ lia | exact Ha ].
      * intros x.
        assert (Hopen : lc (open_exp_wrt_exp b (e_fvar_f x)))
          by (apply (proj1 open_lc_at_mut); exact Hb).
        assert (Hsmaller : size (open_exp_wrt_exp b (e_fvar_f x)) <= m)
          by (unfold open_exp_wrt_exp; rewrite (proj1 open_size_mut); lia).
        exact (IHe _ Hsmaller Hopen).
    + (* letrec *)
      destruct Hlc as [Hfs Hb].
      apply lc_e_letrec.
      * intros x.
        assert (Hopen : lcf (open_fields_wrt_exp fs0 (e_fvar_f x)))
          by (apply (proj1 (proj2 open_lc_at_mut)); exact Hfs).
        assert (Hsmaller : size_fields (open_fields_wrt_exp fs0 (e_fvar_f x)) <= m)
          by (unfold open_fields_wrt_exp; rewrite (proj1 (proj2 open_size_mut)); lia).
        exact (IHfs _ Hsmaller Hopen).
      * intros x.
        assert (Hopen : lc (open_exp_wrt_exp b0 (e_fvar_f x)))
          by (apply (proj1 open_lc_at_mut); exact Hb).
        assert (Hsmaller : size (open_exp_wrt_exp b0 (e_fvar_f x)) <= m)
          by (unfold open_exp_wrt_exp; rewrite (proj1 open_size_mut); lia).
        exact (IHe _ Hsmaller Hopen).
    + (* rec *)
      apply lc_e_rec. apply IHfs; [ lia | exact Hlc ].
    + (* proj *)
      apply lc_e_proj. apply IHe; [ lia | exact Hlc ].
    + apply lc_e_unit.
    + apply lc_e_str.
    + (* ite *)
      destruct Hlc as [Ha [Hb Hc]].
      apply lc_e_ite; apply IHe; try assumption; lia.
    + (* bin *)
      destruct Hlc as [Ha Hb].
      apply lc_e_bin; apply IHe; try assumption; lia.
    + (* tofloat *)
      apply lc_e_tofloat. apply IHe; [ lia | exact Hlc ].
    + (* tag construction *)
      apply lc_e_con. apply IHe; [ lia | exact Hlc ].
    + (* match *)
      destruct Hlc as [Ha Hars].
      apply lc_e_match.
      * apply IHe; [ lia | exact Ha ].
      * apply IHars; [ lia | exact Hars ].
    + (* spread *)
      destruct Hlc as [Ha Hb].
      apply lc_e_spread; apply IHe; try assumption; lia.
    + (* restrict *)
      apply lc_e_restrict. apply IHe; [ lia | exact Hlc ].
    + (* fold *)
      apply lc_e_fold. apply IHe; [ lia | exact Hlc ].
    + (* unfold *)
      apply lc_e_unfold. apply IHe; [ lia | exact Hlc ].
  - destruct IH as [IHe [IHfs IHars]].
    destruct t as [| l e fs | l e fs]; unfold lc, lcf in Hlc; simpl in Hsize, Hlc.
    + apply lc_fs_nil.
    + destruct Hlc as [He Hfs].
      apply lc_fs_cons; [ apply IHe | apply IHfs ]; try assumption; lia.
    + destruct Hlc as [He Hfs].
      apply lc_fs_meth; [ apply IHe | apply IHfs ]; try assumption; lia.
  - destruct IH as [IHe [IHfs IHars]].
    destruct t as [| e | tg e ars]; unfold lca in Hlc; simpl in Hsize, Hlc.
    + apply lc_arms_nil.
    + apply lc_arms_else. apply IHe; [ lia | exact Hlc ].
    + destruct Hlc as [He Hars].
      apply lc_arms_cons.
      * intros x.
        assert (Hopen : lc (open_exp_wrt_exp e (e_fvar_f x)))
          by (apply (proj1 open_lc_at_mut); exact He).
        assert (Hsmaller : size (open_exp_wrt_exp e (e_fvar_f x)) <= m)
          by (unfold open_exp_wrt_exp; rewrite (proj1 open_size_mut); lia).
        exact (IHe _ Hsmaller Hopen).
      * apply IHars; [ lia | exact Hars ].
Qed.

Lemma lc_lc_exp : forall e, lc e -> lc_exp e.
Proof.
  intros e Hlc.
  exact (proj1 (lc_lc_exp_bounded (size e)) e (le_n _) Hlc).
Qed.
