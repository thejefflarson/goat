(* The printer's clause for a foreign declaration (phase 8, close-out). The
   context entry [T] of a foreign name [x], a type the host can implement, is
   written `x = foreign "m" "n" (P0, P1) -> R`: one parameter for each arrow of
   [T], each over the boundary types. The text parses as that declaration, and
   the declaration denotes the entry [T] and binds [x] to the host constant the
   context types.

   The module and the name are strings the context does not record, so they are
   the bare string token; a program's own text supplies them. A whole program
   that calls its foreign names is not printed here: T3's [print] is over closed
   terms, and a call to a foreign name has a free variable. *)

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

(* ---- the clause ---- *)

Definition boundary_word (T : typ) : string :=
  match T with
  | typ_Float => "Number"
  | typ_Int => "Int"
  | typ_Bool => "Bool"
  | typ_Unit => "Unit"
  | typ_String => "String"
  | _ => ""
  end.

Definition ty_tree (T : typ) : tree := Node R_type_name [Leaf (TName (boundary_word T))].

(* The parameters of a curried arrow, and its result. *)
Fixpoint sig_params (T : typ) : list typ :=
  match T with typ_Arrow P R => P :: sig_params R | _ => [] end.

Fixpoint sig_result (T : typ) : typ :=
  match T with typ_Arrow _ R => sig_result R | _ => T end.

Fixpoint more_params (Ps : list typ) : list tree :=
  match Ps with
  | [] => []
  | P :: rest => sym "," :: ty_tree P :: more_params rest
  end.

Definition fn_tree (T : typ) : tree :=
  Node R_fn_type
    match sig_params T with
    | P :: Ps => sym "(" :: ty_tree P :: more_params Ps ++ [sym ")"; sym "->"; ty_tree (sig_result T)]
    | [] => []
    end.

Definition string_name_tree : tree := Node R_foreign_name [Node R_string [Leaf TStr]].

Definition foreign_tree (T : typ) : tree :=
  Node R_foreign_decl
    [Node R_foreign_kw [Leaf (TName "foreign")]; string_name_tree; string_name_tree; fn_tree T].

Definition host_decl_tree (x : string) (T : typ) : tree :=
  Node R_declaration [ident x; sym "="; foreign_tree T].

(* ---- the signature of a host type ---- *)

Lemma host_ty_arrows_inv : forall T, host_ty T ->
  exists P Ps R, T = arrows (P :: Ps) R /\ boundary P /\ Forall boundary Ps /\ boundary R.
Proof.
  intros T H. induction H as [P R HP HR | P R HP H IH].
  - exists P, [], R. exact (conj eq_refl (conj HP (conj (Forall_nil _) HR))).
  - destruct IH as (P2 & Ps & R2 & E & HP2 & HPs & HR2). subst R.
    exists P, (P2 :: Ps), R2.
    exact (conj eq_refl (conj HP (conj (Forall_cons _ HP2 HPs) HR2))).
Qed.

Lemma boundary_not_arrow : forall R, boundary R -> sig_params R = [] /\ sig_result R = R.
Proof. intros R H. destruct R; try contradiction; split; reflexivity. Qed.

Lemma sig_arrows : forall Ps R, boundary R ->
  sig_params (arrows Ps R) = Ps /\ sig_result (arrows Ps R) = R.
Proof.
  intros Ps R HR. unfold arrows. induction Ps as [| P Ps IH]; simpl.
  - exact (boundary_not_arrow R HR).
  - destruct IH as [H1 H2]. rewrite H1, H2. split; reflexivity.
Qed.

Lemma boundary_word_typ : forall T, boundary T -> boundary_typ (boundary_word T) = Some T.
Proof. intros T H. destruct T; try contradiction; reflexivity. Qed.

(* ---- the text parses ---- *)

Definition NotSemi (r : list tok) : Prop :=
  match r with TSym x :: _ => x <> ";" | _ => True end.

Lemma notsemi_fail : forall r, NotSemi r -> peg (E_term (T_text ";")) r Fail.
Proof.
  intros r H. destruct r as [| [x | n | d | | y] r]; try (pfail nope; fail).
  exact (text_fail ";" y r H).
Qed.

Lemma ty_parse : forall T r, boundary T ->
  peg (E_rule R__type_expr) (TName (boundary_word T) :: r) (Ok [ty_tree T] r).
Proof.
  intros T r H. destruct T; try contradiction; unfold ty_tree; simpl; pok nope.
Qed.

Lemma comma_fail_rparen : forall r, peg (E_term (T_text ",")) (TSym ")" :: r) Fail.
Proof. intros r. apply peg_term_fail. reflexivity. Qed.

Lemma star_params : forall Ps r, Forall boundary Ps ->
  peg (E_star (E_seq (E_term (T_text ",")) (E_rule R__type_expr)))
      (flats (more_params Ps) ++ TSym ")" :: r)
      (Ok (more_params Ps) (TSym ")" :: r)).
Proof.
  induction Ps as [| P Ps IH]; intros r H.
  - cbn [more_params]. unfold flats. cbn [flat_map app]. apply P_star_stop.
    apply P_seq_fail. apply comma_fail_rparen.
  - inversion H as [| ? ? HP HPs]; subst.
    cbn [more_params]. rewrite flats_cons. flat_simp. rewrite <- ?app_assoc.
    eapply peg_star_cons.
    + eapply peg_seq_ok; [ apply peg_term_ok; reflexivity | exact (ty_parse P _ HP) | reflexivity ].
    + exact (IH _ HPs).
    + reflexivity.
Qed.

Lemma fn_tree_arrows : forall P Ps R, boundary R ->
  fn_tree (arrows (P :: Ps) R) =
  Node R_fn_type (sym "(" :: ty_tree P :: more_params Ps ++ [sym ")"; sym "->"; ty_tree R]).
Proof.
  intros P Ps R HR. unfold fn_tree.
  destruct (sig_arrows (P :: Ps) R HR) as [E1 E2]. rewrite E1, E2. reflexivity.
Qed.

Lemma fn_parse : forall T r, host_ty T ->
  peg (E_rule R_fn_type) (flat (fn_tree T) ++ r) (Ok [fn_tree T] r).
Proof.
  intros T r H.
  destruct (host_ty_arrows_inv T H) as (P & Ps & R & -> & HP & HPs & HR).
  rewrite (fn_tree_arrows P Ps R HR).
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
    + exact (ty_parse P _ HP).
    + eapply peg_seq_ok.
      * exact (star_params Ps _ HPs).
      * eapply P_opt_none. apply comma_fail_rparen.
      * pcat.
    + pcat.
  - eapply peg_seq_ok; [ apply peg_term_ok; reflexivity | | pcat ].
    eapply peg_seq_ok; [ apply peg_term_ok; reflexivity | | pcat ].
    exact (ty_parse R _ HR).
  - pcat.
Qed.

Lemma decl_foreign_parse : forall x T r, host_ty T -> NotSemi r ->
  peg (E_rule R_declaration) (flat (host_decl_tree x T) ++ r) (Ok [host_decl_tree x T] r).
Proof.
  intros x T r H Hr. unfold host_decl_tree, foreign_tree, string_name_tree.
  rewrite flat_node. flat_simp.
  pok ltac:(first [ exact (fn_parse T _ H) | exact (notsemi_fail _ Hr) ]).
Qed.

(* ---- the declaration denotes the entry ---- *)

Lemma ty_den : forall `{TT : TagTable} tbl T, boundary T -> Den_ty tbl (ty_tree T) T.
Proof. intros TT tbl T H. unfold ty_tree. apply DT_name. exact (boundary_word_typ T H). Qed.

Lemma tail_den : forall `{TT : TagTable} tbl Ps R, Forall boundary Ps -> boundary R ->
  Den_fn_tail tbl (more_params Ps ++ [sym ")"; sym "->"; ty_tree R]) Ps R.
Proof.
  intros TT tbl Ps R HPs HR. induction Ps as [| P Ps IH]; cbn [more_params app].
  - apply DFt_end. exact (ty_den tbl R HR).
  - inversion HPs as [| ? ? H1 H2]; subst.
    apply DFt_more; [ exact (ty_den tbl P H1) | exact (IH H2) ].
Qed.

Lemma foreign_den : forall `{TT : TagTable} tbl T, host_ty T ->
  exists fc, foreign_tree T = Node R_foreign_decl fc /\ Den_foreign tbl fc T.
Proof.
  intros TT tbl T H.
  destruct (host_ty_arrows_inv T H) as (P & Ps & R & -> & HP & HPs & HR).
  eexists. split; [ reflexivity | ].
  rewrite (fn_tree_arrows P Ps R HR).
  apply DFo.
  - eapply DFn_params; [ exact (ty_den tbl P HP) | exact (tail_den tbl Ps R HPs HR) ].
  - exact H.
Qed.

(* T3 for a foreign declaration: the entry [T] is written as a declaration that
   parses back, and denotes [T] and the host constant that [T] types. *)
Theorem print_foreign_roundtrip : forall `{TT : TagTable} var_of tbl x T r,
  host_ty T -> NotSemi r ->
  peg (E_rule R_declaration) (flat (host_decl_tree x T) ++ r) (Ok [host_decl_tree x T] r)
  /\ Den_decl var_of tbl (host_decl_tree x T) x (e_fvar_f (var_of (host_name x)))
  /\ exists fc, foreign_tree T = Node R_foreign_decl fc /\ Den_foreign tbl fc T.
Proof.
  intros TT var_of tbl x T r H Hr. split; [ exact (decl_foreign_parse x T r H Hr) | ].
  destruct (foreign_den tbl T H) as (fc & Hf & Hden). split.
  - unfold host_decl_tree. rewrite Hf. apply (DD_foreign var_of tbl x fc T). exact Hden.
  - exists fc. split; assumption.
Qed.
