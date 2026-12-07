(* The printer's clause for a foreign declaration (phase 8, close-out). The
   context entry [T] of a foreign name [x], a type the host can implement, is
   written `x = foreign "m" "n" (P0, P1) -> R`: one parameter for each arrow of
   [T], each over the boundary types, the base types by their names and a
   foreign type by the name that declares it. The text parses as that
   declaration, and the declaration denotes the entry [T] and binds [x] to the
   host constant the context types. A foreign type is declared by
   `x = foreign type "m" "n"`, which parses and binds [x] to the unit value.

   The module and the name are strings the context does not record, so they are
   the bare string token; a program's own text supplies them. A whole program
   that calls its foreign names is printed and read back in GoatRoundtripHost.v. *)

From Stdlib Require Import String List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatDefs.
Require Import Goat.GoatGrammar.
Require Import Goat.GoatPeg.
Require Import Goat.GoatPegTac.
Require Import Goat.GoatDen.
Require Import Goat.GoatPrint.
Require Import Goat.GoatPrintChain.
Open Scope string_scope.
Open Scope list_scope.

(* ---- the types a signature names ---- *)

(* A base boundary type, or a foreign type the program declares in [ft]. *)
Definition named_boundary (ft : list string) (T : typ) : Prop :=
  base_boundary T \/
  exists n, T = typ_Grp (host_group n) typ_Unit /\ boundary_typ n = None /\ In n ft.

Inductive named_host_ty (ft : list string) : typ -> Prop :=
  | nht_last : forall P R, named_boundary ft P -> named_boundary ft R ->
      named_host_ty ft (typ_Arrow P R)
  | nht_more : forall P R, named_boundary ft P -> named_host_ty ft R ->
      named_host_ty ft (typ_Arrow P R).

Lemma base_named_boundary : forall ft T, base_boundary T -> named_boundary ft T.
Proof. intros ft T H. left. exact H. Qed.

Lemma base_named_host_ty : forall ft T, base_host_ty T -> named_host_ty ft T.
Proof.
  intros ft T H. induction H.
  - apply nht_last; left; assumption.
  - apply nht_more; [ left; assumption | exact IHbase_host_ty ].
Qed.

Lemma named_boundary_boundary : forall ft T, named_boundary ft T -> boundary T.
Proof.
  intros ft T [H | (n & -> & _ & _)].
  - exact (base_boundary_boundary T H).
  - exact (host_group_foreign n).
Qed.

Lemma named_host_ty_host_ty : forall ft T, named_host_ty ft T -> host_ty T.
Proof.
  intros ft T H. induction H as [P R HP HR | P R HP H IH].
  - apply ht_last; [ exact (named_boundary_boundary _ _ HP) | exact (named_boundary_boundary _ _ HR) ].
  - apply ht_more; [ exact (named_boundary_boundary _ _ HP) | exact IH ].
Qed.

Lemma foreign_word_host_group : forall n, foreign_word (host_group n) = n.
Proof.
  intros n. unfold foreign_word, host_group. cbn [fst].
  rewrite List.map_map.
  assert (Hm : List.map (fun a => Ascii.ascii_of_nat (Ascii.nat_of_ascii a))
                        (String.list_ascii_of_string n) = String.list_ascii_of_string n).
  { induction (String.list_ascii_of_string n) as [| a l IH]; [ reflexivity | ].
    cbn [List.map]. rewrite Ascii.ascii_nat_embedding, IH. reflexivity. }
  rewrite Hm. apply String.string_of_list_ascii_of_string.
Qed.

(* ---- the clause ---- *)

Definition host_decl_tree (x : string) (T : typ) : tree :=
  Node R_declaration [ident x; sym "="; foreign_tree T].

(* ---- the signature of a host type ---- *)

Lemma host_ty_arrows_inv : forall ft T, named_host_ty ft T ->
  exists P Ps R, T = arrows (P :: Ps) R /\ named_boundary ft P /\ Forall (named_boundary ft) Ps
                 /\ named_boundary ft R.
Proof.
  intros ft T H. induction H as [P R HP HR | P R HP H IH].
  - exists P, [], R. exact (conj eq_refl (conj HP (conj (Forall_nil _) HR))).
  - destruct IH as (P2 & Ps & R2 & E & HP2 & HPs & HR2). subst R.
    exists P, (P2 :: Ps), R2.
    exact (conj eq_refl (conj HP (conj (Forall_cons _ HP2 HPs) HR2))).
Qed.

Lemma boundary_not_arrow : forall ft R, named_boundary ft R -> sig_params R = [] /\ sig_result R = R.
Proof.
  intros ft R [H | (n & -> & _ & _)].
  - destruct R; try contradiction; split; reflexivity.
  - split; reflexivity.
Qed.

Lemma sig_arrows : forall ft Ps R, named_boundary ft R ->
  sig_params (arrows Ps R) = Ps /\ sig_result (arrows Ps R) = R.
Proof.
  intros ft Ps R HR. unfold arrows. induction Ps as [| P Ps IH]; simpl.
  - exact (boundary_not_arrow ft R HR).
  - destruct IH as [H1 H2]. rewrite H1, H2. split; reflexivity.
Qed.

Lemma boundary_word_typ : forall T, base_boundary T -> boundary_typ (boundary_word T) = Some T.
Proof. intros T H. destruct T; try contradiction; reflexivity. Qed.

(* ---- the text parses ---- *)

Definition NotSemi (r : list tok) : Prop :=
  match r with TSym x :: _ => x <> ";" | _ => True end.

Lemma notsemi_fail : forall r, NotSemi r -> peg (E_term (T_text ";")) r Fail.
Proof.
  intros r H. destruct r as [| [x | n | d | | y] r]; try (pfail nope; fail).
  exact (text_fail ";" y r H).
Qed.

Lemma ty_parse : forall ft T r, named_boundary ft T ->
  peg (E_rule R__type_expr) (TName (boundary_word T) :: r) (Ok [ty_tree T] r).
Proof.
  intros ft T r [H | (n & -> & _ & _)].
  - destruct T; try contradiction; unfold ty_tree; simpl; pok nope.
  - unfold ty_tree. cbn [boundary_word]. rewrite foreign_word_host_group. pok nope.
Qed.

Lemma comma_fail_rparen : forall r, peg (E_term (T_text ",")) (TSym ")" :: r) Fail.
Proof. intros r. apply peg_term_fail. reflexivity. Qed.

Lemma star_params : forall ft Ps r, Forall (named_boundary ft) Ps ->
  peg (E_star (E_seq (E_term (T_text ",")) (E_rule R__type_expr)))
      (flats (more_params Ps) ++ TSym ")" :: r)
      (Ok (more_params Ps) (TSym ")" :: r)).
Proof.
  intros ft. induction Ps as [| P Ps IH]; intros r H.
  - cbn [more_params]. unfold flats. cbn [flat_map app]. apply P_star_stop.
    apply P_seq_fail. apply comma_fail_rparen.
  - inversion H as [| ? ? HP HPs]; subst.
    cbn [more_params]. rewrite flats_cons. flat_simp. rewrite <- ?app_assoc.
    eapply peg_star_cons.
    + eapply peg_seq_ok; [ apply peg_term_ok; reflexivity | exact (ty_parse ft P _ HP) | reflexivity ].
    + exact (IH _ HPs).
    + reflexivity.
Qed.

Lemma fn_tree_arrows : forall ft P Ps R, named_boundary ft R ->
  fn_tree (arrows (P :: Ps) R) =
  Node R_fn_type (sym "(" :: ty_tree P :: more_params Ps ++ [sym ")"; sym "->"; ty_tree R]).
Proof.
  intros ft P Ps R HR. unfold fn_tree.
  destruct (sig_arrows ft (P :: Ps) R HR) as [E1 E2]. rewrite E1, E2. reflexivity.
Qed.

Lemma fn_parse : forall ft T r, named_host_ty ft T ->
  peg (E_rule R_fn_type) (flat (fn_tree T) ++ r) (Ok [fn_tree T] r).
Proof.
  intros ft T r H.
  destruct (host_ty_arrows_inv ft T H) as (P & Ps & R & -> & HP & HPs & HR).
  rewrite (fn_tree_arrows ft P Ps R HR).
  assert (Hs : flat (Node R_fn_type (sym "(" :: ty_tree P :: more_params Ps
                                      ++ [sym ")"; sym "->"; ty_tree R])) ++ r
               = TSym "(" :: TName (boundary_word P) ::
                 (flats (more_params Ps) ++ TSym ")" :: TSym "->" :: TName (boundary_word R) :: r)).
  { rewrite flat_node. unfold ty_tree. flat_simp. reflexivity. }
  rewrite Hs.
  eapply peg_node; [ reflexivity | | pcat ].
  cbn [body].
  eapply peg_seq_ok; [ apply peg_term_ok; reflexivity | | pcat ].
  eapply peg_seq_ok.
  - eapply P_opt_some. eapply peg_seq_ok.
    + exact (ty_parse ft P _ HP).
    + eapply peg_seq_ok.
      * exact (star_params ft Ps _ HPs).
      * eapply P_opt_none. apply comma_fail_rparen.
      * pcat.
    + pcat.
  - eapply peg_seq_ok; [ apply peg_term_ok; reflexivity | | pcat ].
    eapply peg_seq_ok; [ apply peg_term_ok; reflexivity | | pcat ].
    exact (ty_parse ft R _ HR).
  - pcat.
Qed.

Lemma decl_foreign_parse : forall ft x T r, named_host_ty ft T -> NotSemi r ->
  peg (E_rule R_declaration) (flat (host_decl_tree x T) ++ r) (Ok [host_decl_tree x T] r).
Proof.
  intros ft x T r H Hr. unfold host_decl_tree, foreign_tree, string_name_tree.
  rewrite flat_node. flat_simp.
  pok ltac:(first [ exact (fn_parse ft T _ H) | exact (notsemi_fail _ Hr) ]).
Qed.

Lemma decl_foreign_semi_parse : forall ft x T r, named_host_ty ft T ->
  peg (E_rule R_declaration) (flat (host_decl_semi x T) ++ r) (Ok [host_decl_semi x T] r).
Proof.
  intros ft x T r H. unfold host_decl_semi, foreign_tree, string_name_tree.
  rewrite flat_node. flat_simp.
  pok ltac:(first [ exact (fn_parse ft T _ H) ]).
Qed.

(* `x = foreign type "m" "n"` parses as the declaration of a type. *)
Lemma decl_type_parse : forall x r, NotSemi r ->
  peg (E_rule R_declaration) (flat (host_type_decl x) ++ r) (Ok [host_type_decl x] r).
Proof.
  intros x r Hr. unfold host_type_decl, foreign_type_tree, string_name_tree.
  rewrite flat_node. flat_simp.
  pok ltac:(first [ exact (notsemi_fail _ Hr) ]).
Qed.

Lemma decl_type_semi_parse : forall x r,
  peg (E_rule R_declaration) (flat (host_type_decl_semi x) ++ r) (Ok [host_type_decl_semi x] r).
Proof.
  intros x r. unfold host_type_decl_semi, foreign_type_tree, string_name_tree.
  rewrite flat_node. flat_simp.
  pok nope.
Qed.

(* ---- the declaration denotes the entry ---- *)

Lemma ty_den : forall `{TT : TagTable} tbl ft T, incl ft ftys -> named_boundary ft T ->
  Den_ty tbl (ty_tree T) T.
Proof.
  intros TT tbl ft T Hincl [H | (n & -> & Hn & Hin)].
  - unfold ty_tree. apply DT_name. exact (boundary_word_typ T H).
  - unfold ty_tree. cbn [boundary_word]. rewrite foreign_word_host_group.
    apply DT_foreign; [ exact Hn | exact (Hincl n Hin) ].
Qed.

Lemma tail_den : forall `{TT : TagTable} tbl ft Ps R, incl ft ftys ->
  Forall (named_boundary ft) Ps -> named_boundary ft R ->
  Den_fn_tail tbl (more_params Ps ++ [sym ")"; sym "->"; ty_tree R]) Ps R.
Proof.
  intros TT tbl ft Ps R Hincl HPs HR. induction Ps as [| P Ps IH]; cbn [more_params app].
  - apply DFt_end. exact (ty_den tbl ft R Hincl HR).
  - inversion HPs as [| ? ? H1 H2]; subst.
    apply DFt_more; [ exact (ty_den tbl ft P Hincl H1) | exact (IH H2) ].
Qed.

Lemma foreign_den : forall `{TT : TagTable} tbl ft T, incl ft ftys -> named_host_ty ft T ->
  exists fc, foreign_tree T = Node R_foreign_decl fc /\ Den_foreign tbl fc T.
Proof.
  intros TT tbl ft T Hincl H.
  destruct (host_ty_arrows_inv ft T H) as (P & Ps & R & -> & HP & HPs & HR).
  eexists. split; [ reflexivity | ].
  rewrite (fn_tree_arrows ft P Ps R HR).
  apply DFo.
  - eapply DFn_params; [ exact (ty_den tbl ft P Hincl HP) | exact (tail_den tbl ft Ps R Hincl HPs HR) ].
  - exact (named_host_ty_host_ty _ _ H).
Qed.

(* T3 for a foreign declaration: the entry [T] is written as a declaration that
   parses back, and denotes [T] and the host constant that [T] types. *)
Theorem print_foreign_roundtrip : forall `{TT : TagTable} var_of tbl ft x T r,
  incl ft ftys -> named_host_ty ft T -> NotSemi r ->
  peg (E_rule R_declaration) (flat (host_decl_tree x T) ++ r) (Ok [host_decl_tree x T] r)
  /\ Den_decl var_of tbl (host_decl_tree x T) x (e_fvar_f (var_of (host_name x)))
  /\ exists fc, foreign_tree T = Node R_foreign_decl fc /\ Den_foreign tbl fc T.
Proof.
  intros TT var_of tbl ft x T r Hincl H Hr.
  split; [ exact (decl_foreign_parse ft x T r H Hr) | ].
  destruct (foreign_den tbl ft T Hincl H) as (fc & Hf & Hden). split.
  - unfold host_decl_tree. rewrite Hf. apply (DD_foreign var_of tbl x fc T). exact Hden.
  - exists fc. split; assumption.
Qed.

(* T3 for a foreign type: `x = foreign type "m" "n"` parses back, and denotes
   the unit value, with [x] among the program's foreign types, so that a
   signature naming [x] denotes the host type with that group. *)
Theorem print_foreign_type_roundtrip : forall `{TT : TagTable} var_of tbl x r,
  boundary_typ x = None -> In x ftys -> NotSemi r ->
  peg (E_rule R_declaration) (flat (host_type_decl x) ++ r) (Ok [host_type_decl x] r)
  /\ Den_decl var_of tbl (host_type_decl x) x e_unit
  /\ Den_ty tbl (Node R_type_name [Leaf (TName x)]) (typ_Grp (host_group x) typ_Unit).
Proof.
  intros TT var_of tbl x r Hb Hi Hr. split; [ exact (decl_type_parse x r Hr) | split ].
  - unfold host_type_decl, foreign_type_tree. apply DD_foreign_type; [ exact Hb | exact Hi | ].
    apply DFy.
  - apply DT_foreign; assumption.
Qed.

(* A signature that names a declared type is the entry the context holds: the
   declaration `f = foreign "m" "n" (x) -> x` for the type [x] declared in the
   program parses back and denotes the arrow at the group of [x]. *)
Example foreign_signature_names_a_type : forall `{TT : TagTable} var_of tbl x r,
  boundary_typ x = None -> In x ftys -> NotSemi r ->
  let T := typ_Arrow (typ_Grp (host_group x) typ_Unit) (typ_Grp (host_group x) typ_Unit) in
  peg (E_rule R_declaration) (flat (host_decl_tree "f" T) ++ r) (Ok [host_decl_tree "f" T] r)
  /\ Den_decl var_of tbl (host_decl_tree "f" T) "f" (e_fvar_f (var_of (host_name "f"))).
Proof.
  intros TT var_of tbl x r Hb Hi Hr T.
  assert (HT : named_host_ty [x] T).
  { assert (Hx : named_boundary [x] (typ_Grp (host_group x) typ_Unit)).
    { right. exists x. exact (conj eq_refl (conj Hb (or_introl eq_refl))). }
    exact (nht_last _ _ _ Hx Hx). }
  destruct (print_foreign_roundtrip var_of tbl [x] "f" T r
              ltac:(intros y [<- | []]; exact Hi) HT Hr) as (Hp & Hd & _).
  split; assumption.
Qed.
