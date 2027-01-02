(* T1 (ADR 0030): every parse of a core-fragment token stream denotes a locally
   closed term.

   Scope: the core fragment only, over a trusted token stream. The lexer, the
   rules outside the fragment (rule_map.rs lists them), and the Rust lowering
   are not covered. *)

From Stdlib Require Import String List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Soundness.Meta.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Denotation.Denotation.
Require Export Goat.Syntax.Denotation.Tries.
Require Import Goat.Syntax.Shape.
Require Import Goat.Syntax.Denotation.Marks.
Open Scope string_scope.
Open Scope list_scope.

(* Field and access labels in source order, repeats included. *)
Fixpoint label_occurrences (t : tree) : list string :=
  match t with
  | Leaf _ => []
  | Node r cs =>
      match r, cs with
      | R_access, [_; Node _ [Leaf (TName l)]] => [l]
      | R_take, [_; Node _ [Leaf (TName l)]] => [l]
      | R_field, Node _ [Leaf (TName l)] :: _ => [l]
      | _, _ => []
      end
      ++ (fix go (l : list tree) : list string :=
            match l with
            | [] => []
            | c :: l' => label_occurrences c ++ go l'
            end) cs
  end.

Fixpoint nub_from (seen l : list string) : list string :=
  match l with
  | [] => []
  | x :: l' =>
      if existsb (String.eqb x) seen
      then nub_from seen l'
      else x :: nub_from (seen ++ [x]) l'
  end.

(* The label table: each distinct label once, in order of first occurrence, so
   a label's index is the number lowering gives it. *)
Definition labels (t : tree) : list string := nub_from [] (label_occurrences t).

(* The host name `module.name` a foreign type declaration spells, joined as
   lowering joins them. The strings are the decoded text of the two literals;
   a literal that is no string leaves the declaration `Reject`ed, and gets the
   empty name here. *)
Definition string_of_name (t : tree) : string :=
  match t with Node R_foreign_name [Node R_string [Leaf (TStr s)]] => s | _ => "" end.

Definition decl_host_name (c : list tree) : string :=
  match c with
  | [_; _; m; n] => (string_of_name m ++ "." ++ string_of_name n)%string
  | _ => ""
  end.

(* The foreign types a program declares, in source order, each with its host
   name: a declaration whose value is `foreign type`, at any depth. *)
Fixpoint type_decls (t : tree) : list (string * string) :=
  match t with
  | Leaf _ => []
  | Node r cs =>
      match r, cs with
      | R_declaration, Node R_name [Leaf (TName x)] :: _ :: Node R_foreign_decl c :: _ =>
          if is_type_decl c then [(x, decl_host_name c)] else []
      | _, _ => []
      end
      ++ (fix go (l : list tree) : list (string * string) :=
            match l with
            | [] => []
            | c :: l' => type_decls c ++ go l'
            end) cs
  end.

Definition type_declarations (t : tree) : list string := List.map fst (type_decls t).

(* A declared name stands for the first name that declares the same host name:
   two declarations of one host name are one type. *)
Definition canon_of (ds : list (string * string)) (x : string) : string :=
  match List.find (fun d => String.eqb (fst d) x) ds with
  | Some (_, k) =>
      match List.find (fun d => String.eqb (snd d) k) ds with
      | Some (c, _) => c
      | None => x
      end
  | None => x
  end.

(* The groups [?] takes apart are the prelude's, whatever tags the program
   declares. The fallback is for a table with no prelude, which lowering never
   has. *)
Definition wrapper_of (ptbl : tagtab) : wrappers := fun result =>
  match tag_lookup ptbl (if result then "Err" else "None"),
        tag_lookup ptbl (if result then "Ok" else "Some") with
  | Some (w, fail), Some (_, ok) => (w, (fail, ok))
  | _, _ => (([], [[]]), (0, 1))
  end.

(* The term of a program: [kinds] says which of an option and a result each [?]
   takes, and the rewrite then removes them (ADR 0051). *)
Definition program_term (ptbl : tagtab) (kinds : list nat -> bool) (marked : exp) : exp :=
  untry (wrapper_of ptbl) (paint kinds [] marked).

(* The program is its tag declarations, read first into the tables beside the
   prelude's, and its expression if it has one, read with those tables: a program
   with none is the unit value. *)
Definition Den_goat_canon (var_of : string -> termvar) (ptbl : tagtab) (ft : list string)
  (canon : string -> string) (kinds : list nat -> bool) (t : tree) (e : exp) : Prop :=
  exists decls bs m,
    t = Node R_goat (decls ++ bs)
    /\ Forall (fun d => exists c, d = Node R_tag_decl c) decls
    /\ @Den_body (mk_tables_p ptbl (flat_map decl_entries decls) ft canon) var_of (labels t) bs m
    /\ e = program_term ptbl kinds m.

(* The foreign types the program declares, each its own type. *)
Definition Den_goat_with (var_of : string -> termvar) (ptbl : tagtab) (ft : list string)
  (kinds : list nat -> bool) (t : tree) (e : exp) : Prop :=
  Den_goat_canon var_of ptbl ft (fun n => n) kinds t e.

(* The foreign types a signature may name are the ones the program declares,
   and two declarations of one host name are one type. *)
Definition Den_goat (var_of : string -> termvar) (ptbl : tagtab) (kinds : list nat -> bool)
  (t : tree) (e : exp) : Prop :=
  Den_goat_canon var_of ptbl (type_declarations t) (canon_of (type_decls t)) kinds t e.

Lemma lc_program_term : forall ptbl kinds m, lc m -> lc (program_term ptbl kinds m).
Proof. intros ptbl kinds m H. apply lc_untry, (proj1 (lc_paint kinds)), H. Qed.

Lemma program_term_unmarked : forall ptbl kinds e,
  has_try e = false -> program_term ptbl kinds e = e.
Proof.
  intros ptbl kinds e H. unfold program_term.
  rewrite (proj1 (paint_unmarked kinds) e [] H). apply untry_unmarked, H.
Qed.

Lemma program_term_answered : forall ptbl kinds m,
  bare m = false -> has_try (program_term ptbl kinds m) = false.
Proof.
  intros ptbl kinds m H. unfold program_term.
  destruct (has_try (paint kinds [] m)) eqn:Hmarked.
  - rewrite has_try_untry by exact Hmarked. rewrite (proj1 (bare_paint_mut kinds)). exact H.
  - rewrite untry_unmarked; exact Hmarked.
Qed.

(* The names the program resolves are in that table. *)
Definition goat_known (ptbl : tagtab) (t : tree) : Prop :=
  match t with
  | Node R_goat cs => Forall (Known (ptbl ++ flat_map decl_entries cs) (type_declarations t)) cs
  | _ => True
  end.

(* T1, for a tree lowering accepts: no [?] of it is left in the term. *)
Theorem parse_denotes_accepted : forall var_of ptbl kinds s ts s',
  peg (E_rule R_goat) s (Ok ts s') ->
  Forall core_tree ts ->
  Forall Complete ts ->
  Forall (goat_known ptbl) ts ->
  Forall Accepted ts ->
  exists t e, ts = [t] /\ Den_goat var_of ptbl kinds t e /\ lc_exp e /\ lc e /\ has_try e = false.
Proof.
  intros var_of ptbl kinds s ts s' Hparse Hcore Hcomplete Hknown Haccepted.
  assert (Hgen : gen_shape (E_rule R_goat) ts)
    by exact (peg_gen _ _ _ Hparse ts s' eq_refl Hcore).
  destruct (gen_node_of Hgen eq_refl) as (cs & Hts & Hbody). subst ts.
  assert (Hroot : Complete (Node R_goat cs)) by (inversion Hcomplete; assumption).
  inversion Hroot as [| ? ? _ Hkids_complete]; subst.
  destruct (shape_goat cs Hbody) as (decls & bs & -> & Hdecls & Hbs).
  assert (Hvalid_kids : Forall valid (decls ++ bs))
    by exact (gen_valid _ _ Hbody).
  apply Forall_app in Hvalid_kids as [_ Hvalid_bs].
  apply Forall_app in Hkids_complete as [_ Hcomplete_bs].
  set (t := Node R_goat (decls ++ bs)).
  set (tt := ptbl ++ flat_map decl_entries decls).
  set (TT := mk_tables_p ptbl (flat_map decl_entries decls) (type_declarations t) (canon_of (type_decls t))).
  assert (Hknown_goat : goat_known ptbl t) by (inversion Hknown; assumption).
  unfold goat_known, t in Hknown_goat.
  assert (Haccepted_goat : Accepted t) by (inversion Haccepted; assumption).
  inversion Haccepted_goat as [| ? ? Haccepted_root Haccepted_kids]; subst.
  apply Forall_app in Haccepted_kids as [_ Haccepted_bs].
  assert (Htried : existsb bare_try bs = false).
  { unfold accepted_node, tries_placed, top_try, loop_try in Haccepted_root.
    cbn [loop_rule andb bare_try] in Haccepted_root. rewrite orb_false_r, existsb_app in Haccepted_root.
    destruct (existsb bare_try bs); [ | reflexivity ].
    rewrite orb_true_r in Haccepted_root. destruct Haccepted_root. }
  assert (Htt : ptbl ++ flat_map decl_entries (decls ++ bs) = tt).
  { unfold tt. rewrite flat_map_app.
    destruct Hbs as [-> | (cb & ->)]; simpl; rewrite ?app_nil_r; reflexivity. }
  rewrite Htt in Hknown_goat.
  apply Forall_app in Hknown_goat as [_ Hknown_bs].
  assert (Hden : exists e, @Den_body TT var_of (labels t) bs e /\ lc e).
  { destruct Hbs as [-> | (cb & ->)].
    - exists e_unit. split; [ apply DBo_none | exact I ].
    - inversion Hvalid_bs as [| ? ? Hvalid_expr _]; subst.
      inversion Hcomplete_bs as [| ? ? Hcomplete_expr _]; subst.
      inversion Hknown_bs as [| ? ? Hknown_expr _]; subst.
      inversion Haccepted_bs as [| ? ? Haccepted_expr _]; subst.
      assert (Hkind : TotKind (TT := TT) var_of (labels t) (Node R_expr cb))
        by exact (@tot TT var_of (labels t) _ Hvalid_expr Hcomplete_expr
                    Hknown_expr Haccepted_expr).
      simpl in Hkind. destruct Hkind as (e & Hd).
      exists e. split; [ apply DBo_some; exact Hd | ].
      exact (proj1 (@den_lc TT var_of (labels t)) _ _ Hd). }
  destruct Hden as (m & Hbody_den & Hlcm).
  assert (Hbare : bare m = false).
  { destruct (@den_bare TT var_of (labels t))
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hunmarked & _).
    exact (Hunmarked bs m Hbody_den Htried). }
  set (e := program_term ptbl kinds m).
  assert (Htry : has_try e = false) by exact (program_term_answered ptbl kinds m Hbare).
  assert (Hlc : lc e) by exact (lc_program_term ptbl kinds m Hlcm).
  assert (Hlc_exp : lc_exp e) by exact (lc_lc_exp e Hlc).
  exists t, e. repeat split; try assumption.
  unfold Den_goat, Den_goat_canon. exists decls, bs, m. repeat split; assumption.
Qed.

(* T1: a parse tree is one lowering reports, or denotes a locally closed term
   with no [?] left in it. *)
Theorem parse_denotes_lc : forall var_of ptbl kinds s ts s',
  peg (E_rule R_goat) s (Ok ts s') ->
  Forall core_tree ts ->
  Forall Complete ts ->
  Forall (goat_known ptbl) ts ->
  exists t, ts = [t]
    /\ (Reject t \/ exists e, Den_goat var_of ptbl kinds t e /\ lc_exp e /\ lc e /\ has_try e = false).
Proof.
  intros var_of ptbl kinds s ts s' Hparse Hcore Hcomplete Hknown.
  assert (Hgen : gen_shape (E_rule R_goat) ts)
    by exact (peg_gen _ _ _ Hparse ts s' eq_refl Hcore).
  destruct (gen_node_of Hgen eq_refl) as (cs & Hts & Hbody). subst ts.
  exists (Node R_goat cs). split; [ reflexivity | ].
  destruct (reject_or_accepted (Node R_goat cs)) as [Hrej | Hacc]; [ left; exact Hrej | right ].
  destruct (parse_denotes_accepted var_of ptbl kinds s _ s' Hparse Hcore Hcomplete Hknown
              (Forall_cons _ Hacc (Forall_nil _))) as (t & e & Heq & Hden & Hrest).
  injection Heq as <-. exists e. split; [ exact Hden | exact Hrest ].
Qed.
