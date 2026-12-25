(* T3 for a program that declares and calls `foreign` names (ADR 0030, #857).
   The general form is [print_parse_roundtrip] at a host-signature oracle; the
   theorem here is the head-of-program form, and the examples at the end put a
   declaration between bindings and inside a function body.


   A program opens with the foreign declarations of [Ts], then runs the term [e]
   under them. The printer gives the [i]th declaration the binder name [nm i]
   and writes it `v_i = foreign "m" "n" (P0, P1) -> R;`; the term [e] reaches
   the declared name by the bound index the printer already reads as [nm]: [e]
   is scoped at depth [length Ts], so its indices below [length Ts] are the
   foreign names. The program denotes
   [hwrap var_of 0 Ts e = let h_0 = h_0 in ... let h_n = h_n in e],
   each [h_i] the host constant [var_of (host_name (nm i))] that `Den_decl`
   binds a foreign declaration to. The closed theorem is the case [Ts = []].

   The host constants are free variables of the denoted term, and no binder of
   the program names one: [host_apart] says `var_of` keeps them apart from the
   names the printer gives binders, as the `#` of [host_name] does (Syntax/Denotation/Denotation.v).
   As for a binding in T3, the term under a foreign declaration is not a
   recursive group. *)

From Stdlib Require Import String List Arith Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Defs.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Peg.Tactics.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Parse.
Require Import Goat.Syntax.Printer.Printer.
Require Import Goat.Syntax.Printer.Chain.
Require Import Goat.Syntax.Printer.Primary.
Require Import Goat.Syntax.Printer.Decl.
Require Import Goat.Syntax.Printer.Labels.
Require Import Goat.Syntax.Printer.Parses.
Require Import Goat.Syntax.Printer.Instantiate.
Require Import Goat.Syntax.Printer.Reads.
Require Import Goat.Syntax.Printer.Denotes.
Require Import Goat.Syntax.Printer.Top.
Require Import Goat.Syntax.Printer.Recover.
Require Import Goat.Syntax.Printer.Lookup.
Require Import Goat.Syntax.Printer.Foreign.
Require Import Goat.Syntax.Roundtrip.Roundtrip.
Open Scope string_scope.
Open Scope list_scope.

(* ---- the text and the term ---- *)

Definition host_apart (var_of : string -> termvar) : Prop :=
  forall i k, var_of (host_name (nm i)) <> var_of (nm k).

(* An entry of [Ts] at depth [P] is a foreign function at the arrow [T], or,
   when [T] is a foreign type's group, the declaration of that type under the
   name [nm P]: `v_P = foreign type "m" "n";`, which binds the unit value. *)
Definition is_type_item (T : typ) : bool :=
  match T with typ_Grp _ _ => true | _ => false end.

Definition hdecl (P : nat) (T : typ) : tree :=
  if is_type_item T then host_type_decl_semi (nm P) else host_decl_semi (nm P) T.

Definition hval (var_of : string -> termvar) (P : nat) (T : typ) : exp :=
  if is_type_item T then e_unit else e_fvar_f (var_of (host_name (nm P))).

(* The foreign types the entries declare, by name. *)
Fixpoint tynames (P : nat) (Ts : list typ) : list string :=
  match Ts with
  | [] => []
  | T :: Ts => (if is_type_item T then [nm P] else []) ++ tynames (S P) Ts
  end.

(* A type entry is the group of the name it takes; a function's signature
   names the base types and the foreign types the entries declare. *)
Fixpoint host_items (ft : list string) (P : nat) (Ts : list typ) : Prop :=
  match Ts with
  | [] => True
  | T :: Ts =>
      (if is_type_item T then T = typ_Grp (host_group (nm P)) typ_Unit else named_host_ty ft T)
      /\ host_items ft (S P) Ts
  end.

Definition HostItems (Ts : list typ) : Prop := host_items (tynames 0 Ts) 0 Ts.

Fixpoint hdecls (P : nat) (Ts : list typ) : list tree :=
  match Ts with
  | [] => []
  | T :: Ts => hdecl P T :: hdecls (S P) Ts
  end.

Fixpoint hwrap (var_of : string -> termvar) (P : nat) (Ts : list typ) (e : exp) : exp :=
  match Ts with
  | [] => e
  | T :: Ts => e_let (hval var_of P T) (hwrap var_of (S P) Ts e)
  end.

Lemma inst_rec_hval : forall var_of G k D P T,
  inst_rec var_of G k D (hval var_of P T) = hval var_of P T.
Proof. intros. unfold hval. destruct (is_type_item T); reflexivity. Qed.

Lemma close_hval : forall var_of, host_apart var_of -> forall k D P T,
  close_exp_rec k (var_of (nm D)) (hval var_of P T) = hval var_of P T.
Proof.
  intros var_of Hap k D P T. unfold hval. destruct (is_type_item T); [ reflexivity | ].
  cbn [close_exp_rec].
  destruct (var_of (host_name (nm P)) == var_of (nm D)) as [Heq | _];
    [ exfalso; exact (Hap P D Heq) | reflexivity ].
Qed.

Definition host_block (Ts : list typ) (e : exp) : list tree :=
  hdecls 0 Ts ++ block [] (length Ts) e.

Definition print_host_tree (D : list gdecl) (Ts : list typ) (e : exp) : tree :=
  Node R_goat (print_decls D ++ [Node R_expr (host_block Ts e)]).

Definition print_host (D : list gdecl) (Ts : list typ) (e : exp) : list tok :=
  flats (print_decls D) ++ flats (host_block Ts e).

Lemma print_host_nil : forall D e, print_host D [] e = print D e.
Proof. reflexivity. Qed.

Lemma print_host_tree_nil : forall D e, print_host_tree D [] e = print_tree D e.
Proof. reflexivity. Qed.

(* After the declarations the expression does not open with a parenthesis. *)
Definition StartsApartH (D : list gdecl) (Ts : list typ) (e : exp) : Prop :=
  D = [] \/ NotParen (flats (host_block Ts e)).

(* The labels, numbered by first occurrence in the text under [length Ts]. *)
Definition InternedH (n : nat) (e : exp) : Prop :=
  forall m, List.In m (lbls [] n e) ->
    index_of (lname m) (nub_from [] (List.map lname (lbls [] n e))) = m.

(* A term that follows a foreign declaration is not a recursive group. *)
Definition HostBody (Ts : list typ) (e : exp) : Prop := Ts = [] \/ NonRec e.

(* ---- the text parses ---- *)

Lemma star_hdecls : forall ft Ts P ds r, host_items ft P Ts ->
  peg (E_star (E_rule R_declaration)) (flats ds ++ r) (Ok ds r) ->
  peg (E_star (E_rule R_declaration)) (flats (hdecls P Ts ++ ds) ++ r)
      (Ok (hdecls P Ts ++ ds) r).
Proof.
  intros ft. induction Ts as [| T Ts IH]; intros P ds r H Hstar.
  - exact Hstar.
  - destruct H as [HT HTs]. cbn [hdecls app]. rewrite flats_cons, <- List.app_assoc.
    unfold hdecl. destruct (is_type_item T) eqn:Ety; try rewrite Ety in HT.
    + eapply peg_star_cons;
        [ apply decl_type_semi_parse | exact (IH _ _ _ HTs Hstar) | reflexivity ].
    + eapply peg_star_cons;
        [ apply (decl_foreign_semi_parse ft); exact HT
        | exact (IH _ _ _ HTs Hstar) | reflexivity ].
Qed.

Lemma expr_parses_ds : forall ds fin_parses,
  Fin fin_parses ->
  (forall r, StopE r ->
     peg (E_star (E_rule R_declaration)) (flats ds ++ flats fin_parses ++ r) (Ok ds (flats fin_parses ++ r))) ->
  ExprParses (ds ++ fin_parses).
Proof.
  intros ds fin_parses Hfin Hstar r Hr.
  rewrite flats_app, <- List.app_assoc.
  specialize (Hstar r Hr).
  assert (Hstop : Stop r) by (apply stop_of_stopE; exact Hr).
  destruct ds as [| d ds'].
  - inversion Hr; subst; 
      pok ltac:(first
        [ exact (fin_statement _ _ Hfin Hstop)
        | (eapply notdecl_fail; exact (fin_notdecl _ _ Hfin Hstop)) ]).
  - inversion Hr; subst;
      pok ltac:(first
        [ exact (fin_statement _ _ Hfin Hstop)
        | exact (plus_of_star _ _ _ _ _ Hstar) ]).
Qed.

Lemma host_expr_parses : forall Ts e n, HostItems Ts -> BlkAt [] n e ->
  ExprParses (hdecls 0 Ts ++ block [] n e).
Proof.
  intros Ts e n Hts [Hfin [_ Hstar]].
  rewrite (block_split e [] n), List.app_assoc.
  apply expr_parses_ds; [ exact Hfin | ].
  intros r Hr.
  exact (star_hdecls _ Ts 0 _ _ Hts (Hstar r Hr)).
Qed.

Lemma host_plain : forall Ts e n r, scoped [] n e -> BlkAt [] n e -> Stop r ->
  Plain (flats (hdecls 0 Ts ++ block [] n e) ++ r).
Proof.
  intros Ts e n r Hs HB Hr. destruct Ts as [| T Ts].
  - exact (block_plain [] n e r Hs HB Hr).
  - cbn [hdecls app]. rewrite flats_cons. unfold hdecl.
    destruct (is_type_item T); [ unfold host_type_decl_semi | unfold host_decl_semi ];
      flat_simp; exact (nm_not_foreign _).
Qed.

(* The program parses: the group declarations, then the expression. *)
Lemma goat_parses_gen : forall D B,
  Forall WfGroup D -> (D = [] \/ NotParen (flats B)) ->
  ExprParses B -> Plain (flats B) ->
  peg (E_rule R_goat) (flats (print_decls D) ++ flats B)
      (Ok [Node R_goat (print_decls D ++ [Node R_expr B])] []).
Proof.
  intros D B Hwf Hstart Hexpr Hplain.
  assert (Hbar : NotBar (flats B)) by exact (plain_notbar _ Hplain).
  assert (Hparen : D <> [] -> NotParen (flats B))
    by (intros Hd; destruct Hstart as [-> | H]; [ exfalso; exact (Hd eq_refl) | exact H ]).
  assert (Hdecls : peg (E_star (E_rule R_tag_decl))
                     (flats (print_decls D) ++ flats B ++ [])
                     (Ok (print_decls D) (flats B ++ []))).
  { rewrite List.app_nil_r.
    destruct D as [| w D'].
    - cbn [print_decls List.map flats flat_map app]. pok ltac:(first [ (eapply plain_tag; exact Hplain) ]).
    - apply decls_parse; [ exact Hwf | exact Hbar | | exact Hplain ].
      apply Hparen. intros H. discriminate H. }
  rewrite <- (List.app_nil_r (flats B)).
  pok ltac:(first
    [ exact Hdecls
    | (eapply Hexpr; constructor) ]).
Qed.

Lemma goat_parses_host : forall D Ts e,
  Forall WfGroup D -> HostItems Ts -> StartsApartH D Ts e ->
  scoped [] (length Ts) e ->
  peg (E_rule R_goat) (print_host D Ts e) (Ok [print_host_tree D Ts e] []).
Proof.
  intros D Ts e Hwf Hts Hstart Hs.
  assert (HB : BlkAt [] (length Ts) e) by exact (proj1 blk_all e [] _ Hs).
  unfold print_host, print_host_tree, host_block in *.
  apply goat_parses_gen; [ exact Hwf | exact Hstart | exact (host_expr_parses Ts e _ Hts HB) | ].
  pose proof (host_plain Ts e (length Ts) [] Hs HB Stop_nil) as H.
  rewrite List.app_nil_r in H. exact H.
Qed.

(* ---- the label table ---- *)

Lemma occs_hdecls : forall Ts P, occs (hdecls P Ts) = [].
Proof.
  induction Ts as [| T Ts IH]; intros P; [ reflexivity | ].
  cbn [hdecls]. rewrite occs_cons, IH. unfold hdecl.
  destruct (is_type_item T).
  - unfold host_type_decl_semi, foreign_type_tree, string_name_tree. occ_simp. reflexivity.
  - rewrite occs_host_decl. reflexivity.
Qed.

Lemma labels_print_host : forall D Ts e,
  labels (print_host_tree D Ts e) = nub_from [] (List.map lname (lbls [] (length Ts) e)).
Proof.
  intros D Ts e. unfold labels, print_host_tree, host_block. f_equal.
  occ_simp. rewrite occs_print_decls, occs_hdecls, (proj1 occs_block e [] _).
  reflexivity.
Qed.

(* ---- the term the text denotes ---- *)

Lemma inst_hwrap : forall var_of G Ts P k D e,
  inst_rec var_of G k D (hwrap var_of P Ts e)
  = hwrap var_of P Ts (inst_rec var_of G (k + length Ts) D e).
Proof.
  intros var_of G Ts. induction Ts as [| T Ts IH]; intros P k D e.
  - cbn [hwrap length]. rewrite Nat.add_0_r. reflexivity.
  - cbn [hwrap length inst_rec]. rewrite inst_rec_hval, IH.
    replace (S k + length Ts) with (k + S (length Ts)) by lia. reflexivity.
Qed.

Lemma close_hwrap : forall var_of, host_apart var_of -> forall Ts P k D e,
  close_exp_rec k (var_of (nm D)) (hwrap var_of P Ts e)
  = hwrap var_of P Ts (close_exp_rec (k + length Ts) (var_of (nm D)) e).
Proof.
  intros var_of Hap Ts. induction Ts as [| T Ts IH]; intros P k D e.
  - cbn [hwrap length]. rewrite Nat.add_0_r. reflexivity.
  - cbn [hwrap length close_exp_rec].
    rewrite (close_hval var_of Hap), IH. replace (S k + length Ts) with (k + S (length Ts)) by lia. reflexivity.
Qed.

(* What the declarations denote, one binding after another. *)
Fixpoint hden (var_of : string -> termvar) (P : nat) (Ts : list typ) (X : exp) : exp :=
  match Ts with
  | [] => X
  | T :: Ts =>
      e_let (hval var_of P T)
            (close_exp (var_of (nm P)) (hden var_of (S P) Ts X))
  end.

Lemma hden_inst : forall var_of, names_distinct var_of -> host_apart var_of ->
  forall Ts e P n, n = P + length Ts -> scoped [] n e ->
  hden var_of P Ts (inst_instantiate var_of [] n e) = inst_instantiate var_of [] P (hwrap var_of P Ts e).
Proof.
  intros var_of Hdist Hap Ts. induction Ts as [| T Ts IH]; intros e P n Hn Hs.
  - cbn [hden hwrap length] in *. subst n. rewrite Nat.add_0_r. reflexivity.
  - cbn [length] in Hn.
    assert (Hn' : n = S P + length Ts) by lia. clear Hn. subst n.
    cbn [hden hwrap]. unfold inst_instantiate at 2. cbn [inst_rec]. rewrite inst_rec_hval. f_equal.
    rewrite (IH e (S P) _ eq_refl Hs).
    unfold inst_instantiate. rewrite inst_hwrap. cbn [Nat.add].
    unfold close_exp. rewrite (close_hwrap var_of Hap).
    rewrite Nat.add_0_l.
    assert (Hcl : close_exp_rec (length Ts) (var_of (nm P)) (inst_rec var_of [] (length Ts) (S P) e)
                  = inst_rec var_of [] (S (length Ts)) P e).
    { exact (proj1 (close_inst var_of Hdist P) e [] (length Ts) eq_refl
               ltac:(replace (length Ts + S P) with (S P + length Ts) by lia; exact Hs)). }
    rewrite Hcl. rewrite inst_hwrap. cbn [Nat.add]. reflexivity.
Qed.

Lemma inst_hwrap_closed : forall var_of Ts e,
  scoped [] (length Ts) e -> inst_instantiate var_of [] 0 (hwrap var_of 0 Ts e) = hwrap var_of 0 Ts e.
Proof.
  intros var_of Ts e Hs. unfold inst_instantiate. rewrite inst_hwrap. cbn [Nat.add].
  rewrite (proj1 (inst_closed var_of) e [] (length Ts) Hs). reflexivity.
Qed.

Section HostDen.
Context {TT : TagTable}.

Lemma host_reads : forall var_of tbl (Hdist : names_distinct var_of) e ft, FtsOk ft -> forall Ts P n,
  n = P + length Ts -> host_items ft P Ts -> incl (tynames P Ts) ft -> scoped [] n e ->
  ReadsOutside var_of tbl n (block [] n e) (inst_instantiate var_of [] n e) ->
  ReadsOutside var_of tbl P (hdecls P Ts ++ block [] n e)
    (hden var_of P Ts (inst_instantiate var_of [] n e)).
Proof.
  intros var_of tbl Hdist e ft Hft Ts.
  induction Ts as [| T Ts IH]; intros P n Hn Hts Hnames Hs Hbody.
  - cbn [hdecls hden app length] in *. subst n. rewrite Nat.add_0_r in *. exact Hbody.
  - cbn [length] in Hn. assert (Hn' : n = S P + length Ts) by lia. clear Hn. subst n.
    destruct Hts as [HT HTs]. cbn [hdecls hden app].
    assert (Hrest : incl (tynames (S P) Ts) ft).
    { intros y Hy. apply Hnames. cbn [tynames]. apply List.in_or_app. right. exact Hy. }
    pose proof (IH (S P) _ eq_refl HTs Hrest Hs Hbody) as Hr.
    unfold hdecl, hval. destruct (is_type_item T) eqn:Ety.
    + apply (reads_outside_let var_of tbl Hdist P _ _ _ _ Hr).
      * unfold host_type_decl_semi, foreign_type_tree.
        apply DD_foreign_type_semi; [ apply nm_not_boundary | | apply DFy ].
        apply (proj1 Hft). apply Hnames. cbn [tynames]. rewrite Ety. left. reflexivity.
      * reflexivity.
    + try rewrite Ety in HT.
      destruct (foreign_den tbl ft T Hft HT) as (fc & Hf & Hfc).
      apply (reads_outside_let var_of tbl Hdist P _ _ _ _ Hr).
      * unfold host_decl_semi. rewrite Hf. apply (DD_foreign_semi var_of tbl (nm P) fc T). exact Hfc.
      * reflexivity.
Qed.

End HostDen.

Lemma declared_print_host : forall D Ts e,
  Forall WfGroup D -> declared_groups (print_host_tree D Ts e) = D.
Proof.
  intros D Ts e Hwf. unfold declared_groups, print_host_tree, print_decls.
  rewrite List.flat_map_app. cbn [List.flat_map group_of decl_entries app]. rewrite List.app_nil_r.
  induction Hwf as [| w D Hw Hrest IH]; [ reflexivity | ].
  cbn [List.map List.flat_map]. rewrite (group_of_print w Hw). cbn [app]. f_equal. exact IH.
Qed.

(* ---- T3 for programs that call foreign names ---- *)

Theorem print_parse_roundtrip_host : forall var_of D Ts e,
  names_distinct var_of ->
  host_apart var_of ->
  WfTable D ->
  tags_in D e ->
  HostItems Ts ->
  HostBody Ts e ->
  StartsApartH D Ts e ->
  scoped [] (length Ts) e ->
  InternedH (length Ts) e ->
  exists t,
    peg (E_rule R_goat) (print_host D Ts e) (Ok [t] []) /\
    (forall kinds, Den_goat_with var_of [] (tynames 0 Ts) kinds t (hwrap var_of 0 Ts e)) /\
    declared_groups t = D.
Proof.
  intros var_of D Ts e Hdistinct Hap Hwft Htags Hts Hbody Hstart Hscoped Hinterned.
  destruct Hwft as [Hwf Hnd]. assert (Hwft : WfTable D) by exact (conj Hwf Hnd).
  set (t := print_host_tree D Ts e).
  assert (Hparse : peg (E_rule R_goat) (print_host D Ts e) (Ok [t] []))
    by exact (goat_parses_host D Ts e Hwf Hts Hstart Hscoped).
  assert (Htable : labels t = nub_from [] (List.map lname (lbls [] (length Ts) e)))
    by exact (labels_print_host D Ts e).
  assert (Hlabels : LabelsOK (labels t) (lbls [] (length Ts) e))
    by (rewrite Htable; exact Hinterned).
  pose proof (clean_tab D Hwf) as CL0.
  assert (CL : @CleanTags (mk_tables (tab D) (tynames 0 Ts))).
  { constructor.
    - intros d. exact (@clean_nm _ CL0 d).
    - intros d i. exact (@clean_gm _ CL0 d i). }
  assert (HT : @TableOf (mk_tables (tab D) (tynames 0 Ts)) D)
    by (intros w tg Hin Htg; unfold mk_tables; rewrite tags_one;
        exact (lookup_cn D w tg Hwft Hin Htg)).
  pose proof (proj1 (@print_den (mk_tables (tab D) (tynames 0 Ts)) CL no_host var_of (labels t) Hdistinct (conj (incl_nil_l _) (fun n H => False_ind _ H)) D HT)
                e [] (length Ts) (fun L m H => ltac:(discriminate H)) Hscoped Htags Hlabels)
    as Hbase.
  assert (Hexpr : @Den (mk_tables (tab D) (tynames 0 Ts)) var_of (labels t) (Node R_expr (host_block Ts e))
                    (hwrap var_of 0 Ts e)).
  { destruct Hbody as [-> | Hnr].
    - assert (Hi : inst_instantiate var_of [] 0 e = e) by exact (proj1 (inst_closed var_of) e [] 0 Hscoped).
      unfold host_block. cbn [hdecls app length hwrap]. rewrite <- Hi at 2. exact (proj1 Hbase).
    - rewrite <- (inst_hwrap_closed var_of Ts e Hscoped).
      rewrite <- (hden_inst var_of Hdistinct Hap Ts e 0 (length Ts) eq_refl Hscoped).
      apply (reads_outside_den var_of (labels t) 0).
      unfold host_block.
      apply (@host_reads (mk_tables (tab D) (tynames 0 Ts)) var_of (labels t) Hdistinct e
               (tynames 0 Ts) (conj (fun y Hy => Hy) (fun n _ => eq_refl)) Ts 0 (length Ts)
               eq_refl Hts (fun y Hy => Hy) Hscoped).
      apply reads_outside. exact (proj1 (proj2 Hbase)). }
  assert (Hmarks : has_try (hwrap var_of 0 Ts e) = false).
  { assert (Hwrap : forall Us P, has_try (hwrap var_of P Us e) = has_try e).
    { induction Us as [| T Us IH]; intros P; [ reflexivity | ].
      cbn [hwrap has_try]. rewrite IH. unfold hval. destruct (is_type_item T); reflexivity. }
    rewrite Hwrap. exact (scoped_unmarked _ _ _ Hscoped). }
  assert (Hden : forall kinds, Den_goat_with var_of [] (tynames 0 Ts) kinds t (hwrap var_of 0 Ts e)).
  { intros kinds. exists (print_decls D), [Node R_expr (host_block Ts e)], (hwrap var_of 0 Ts e).
    split; [ reflexivity | split; [ | split;
      [ | symmetry; exact (program_term_unmarked [] kinds _ Hmarks) ] ] ].
    - unfold print_decls. apply Forall_forall. intros d Hd. apply List.in_map_iff in Hd.
      destruct Hd as (w & <- & _). exists (match tag_decl_tree w with Node _ c => c | _ => [] end).
      reflexivity.
    - change (@Den_body (mk_tables (tab D) (tynames 0 Ts)) var_of (labels t) [Node R_expr (host_block Ts e)]
                (hwrap var_of 0 Ts e)).
      apply DBo_some. exact Hexpr. }
  exists t. split; [ exact Hparse | split; [ exact Hden | ] ].
  exact (declared_print_host D Ts e Hwf).
Qed.

(* The closed theorem is the program with no foreign declaration. *)
Corollary print_parse_roundtrip_of_host : forall var_of D e,
  names_distinct var_of -> host_apart var_of -> WfTable D -> tags_in D e ->
  StartsApart D e -> scoped [] 0 e -> Interned e ->
  exists t,
    peg (E_rule R_goat) (print D e) (Ok [t] []) /\
    (forall kinds, Den_goat_with var_of [] [] kinds t e) /\
    declared_groups t = D.
Proof.
  intros var_of D e Hd Hap Hw Ht Hs Hsc Hi.
  exact (print_parse_roundtrip_host var_of D [] e Hd Hap Hw Ht I
           (or_introl eq_refl) Hs Hsc Hi).
Qed.

(* ---- the hypotheses are satisfiable ---- *)

(* forward = foreign "m" "n" (Number) -> Unit; forward(10) *)
Definition forward_sig : list typ := [typ_Arrow typ_Float typ_Unit].

Definition call_forward : exp := e_app (e_fvar_b 0) (e_num (z_of_nat 10)).

Example call_forward_text :
  print_host [] forward_sig call_forward
  = [TName "v0"; TSym "="; TName "foreign"; TStr ""; TStr ""; TSym "("; TName "Number"; TSym ")";
     TSym "->"; TName "Unit"; TSym ";"; TName "v0"; TSym "("; TNum 10; TSym ")"].
Proof. vm_compute. reflexivity. Qed.

Example call_forward_roundtrip : forall var_of,
  names_distinct var_of -> host_apart var_of ->
  exists t,
    peg (E_rule R_goat) (print_host [] forward_sig call_forward) (Ok [t] []) /\
    (forall kinds, Den_goat_with var_of [] [] kinds t (hwrap var_of 0 forward_sig call_forward)) /\
    declared_groups t = [].
Proof.
  intros var_of Hd Hap.
  refine (print_parse_roundtrip_host var_of [] forward_sig call_forward Hd Hap
            (conj (Forall_nil _) (NoDup_nil _)) _ _ (or_intror I) (or_introl eq_refl) _ _).
  - simpl. tauto.
  - unfold HostItems, forward_sig. simpl. split; [ apply nht_last; left; exact I | exact I ].
  - unfold call_forward, forward_sig. simpl. repeat split; first [ lia | exact I | (right; reflexivity) | reflexivity ].
  - intros m Hm. unfold call_forward, forward_sig in Hm. destruct Hm.
Qed.

(* A foreign type, and a function over it:
   v0 = foreign type "m" "n"; v1 = foreign "m" "n" (v0) -> v0; v1 *)
Definition image_group : typ := typ_Grp (host_group (nm 0)) typ_Unit.

Definition load_sig : list typ := [image_group; typ_Arrow image_group image_group].

Definition load : exp := e_fvar_b 0.

Example load_text :
  print_host [] load_sig load
  = [TName "v0"; TSym "="; TName "foreign"; TName "type"; TStr ""; TStr "v0"; TSym ";";
     TName "v1"; TSym "="; TName "foreign"; TStr ""; TStr ""; TSym "("; TName "v0"; TSym ")";
     TSym "->"; TName "v0"; TSym ";"; TName "v1"].
Proof. vm_compute. reflexivity. Qed.

Example load_roundtrip : forall var_of,
  names_distinct var_of -> host_apart var_of ->
  exists t,
    peg (E_rule R_goat) (print_host [] load_sig load) (Ok [t] []) /\
    (forall kinds, Den_goat_with var_of [] ["v0"] kinds t (hwrap var_of 0 load_sig load)) /\
    declared_groups t = [].
Proof.
  intros var_of Hd Hap.
  refine (print_parse_roundtrip_host var_of [] load_sig load Hd Hap
            (conj (Forall_nil _) (NoDup_nil _)) _ _ (or_intror I) (or_introl eq_refl) _ _).
  - simpl. tauto.
  - unfold HostItems, load_sig, image_group. simpl.
    assert (Hn : named_boundary ["v0"] (typ_Grp (host_group (nm 0)) typ_Unit)).
    { right. exists (nm 0). exact (conj eq_refl (conj eq_refl (or_introl eq_refl))). }
    exact (conj eq_refl (conj (nht_last _ _ _ Hn Hn) I)).
  - unfold load, load_sig. simpl. repeat split; first [ lia | exact I | (right; reflexivity) | reflexivity ].
  - intros m Hm. unfold load, load_sig in Hm. destruct Hm.
Qed.

(* ---- a foreign declaration anywhere a binding goes ---- *)

(* The oracle that declares the binding at depth [P0] foreign, at the type
   (Number) -> Unit. *)
Definition host_sig_at (var_of : string -> termvar) (P0 : nat) : HostSig :=
  {| host_at := fun P =>
       if Nat.eqb P P0
       then Some (var_of (host_name (nm P)), typ_Arrow typ_Float typ_Unit) else None;
     host_types := fun _ => false;
     host_ft := [];
     host_at_ty := fun P y T H =>
       ltac:(cbv beta in H; destruct (Nat.eqb P P0);
             [ injection H as _ HT; subst T; apply base_named_host_ty; apply bht_last; exact I
             | discriminate H ]);
     host_types_ft := fun P H => ltac:(discriminate H) |}.

(* x = 1; f = foreign "m" "n" (Number) -> Unit; f(x) *)
Definition between (var_of : string -> termvar) : exp :=
  e_let (e_num (z_of_nat 1))
    (e_let (e_fvar_f (var_of (host_name (nm 1)))) (e_app (e_fvar_b 0) (e_fvar_b 1))).

Example between_text : forall var_of,
  @print (host_sig_at var_of 1) [] (between var_of)
  = [TName "v0"; TSym "="; TNum 1; TSym ";";
     TName "v1"; TSym "="; TName "foreign"; TStr ""; TStr ""; TSym "("; TName "Number"; TSym ")";
     TSym "->"; TName "Unit"; TSym ";"; TName "v1"; TSym "("; TName "v0"; TSym ")"].
Proof. intros var_of. vm_compute. reflexivity. Qed.

Example between_roundtrip : forall var_of,
  @names_distinct (host_sig_at var_of 1) var_of ->
  exists t,
    peg (E_rule R_goat) (@print (host_sig_at var_of 1) [] (between var_of)) (Ok [t] []) /\
    (forall kinds, Den_goat_with var_of [] [] kinds t (between var_of)).
Proof.
  intros var_of Hd.
  assert (Hs : @scoped (host_sig_at var_of 1) [] 0 (between var_of)).
  { unfold between. cbn. repeat split; try (exists (typ_Arrow typ_Float typ_Unit); reflexivity);
      first [ lia | exact I | (right; reflexivity) | (right; split; [ lia | reflexivity ]) | reflexivity ]. }
  assert (Ht : tags_in [] (between var_of)) by (unfold between; cbn; tauto).
  assert (Hi : Interned (between var_of)) by (intros m Hm; destruct Hm).
  destruct (@print_parse_roundtrip (host_sig_at var_of 1) var_of [] (between var_of) Hd
              (conj (Forall_nil _) (NoDup_nil _)) Ht (or_introl eq_refl) Hs Hi)
    as (t & H1 & H2 & _).
  exists t. split; assumption.
Qed.

(* program(a) do f = foreign "m" "n" (Number) -> Unit; f(10) done: the
   declaration is inside a function body. *)
Definition inside (var_of : string -> termvar) : exp :=
  e_abs (e_let (e_fvar_f (var_of (host_name (nm 1)))) (e_app (e_fvar_b 0) (e_num (z_of_nat 10)))).

Example inside_roundtrip : forall var_of,
  @names_distinct (host_sig_at var_of 1) var_of ->
  exists t,
    peg (E_rule R_goat) (@print (host_sig_at var_of 1) [] (inside var_of)) (Ok [t] []) /\
    (forall kinds, Den_goat_with var_of [] [] kinds t (inside var_of)).
Proof.
  intros var_of Hd.
  assert (Hs : @scoped (host_sig_at var_of 1) [] 0 (inside var_of)).
  { unfold inside. cbn. right. repeat split;
      try (exists (typ_Arrow typ_Float typ_Unit); reflexivity);
      first [ lia | exact I | (right; reflexivity) | (right; split; [ lia | reflexivity ]) | reflexivity ]. }
  assert (Ht : tags_in [] (inside var_of)) by (unfold inside; cbn; tauto).
  assert (Hi : Interned (inside var_of)) by (intros m Hm; destruct Hm).
  destruct (@print_parse_roundtrip (host_sig_at var_of 1) var_of [] (inside var_of) Hd
              (conj (Forall_nil _) (NoDup_nil _)) Ht (or_introl eq_refl) Hs Hi)
    as (t & H1 & H2 & _).
  exists t. split; assumption.
Qed.

(* ---- a foreign type declared at a binding, and a function that names it ---- *)

Definition type_group (P0 : nat) : typ := typ_Grp (host_group (nm P0)) typ_Unit.

(* The oracle that declares the foreign type `nm P0` at depth [P0] and, at the
   next depth, a function from that type to itself. *)
Definition host_sig_img (var_of : string -> termvar) (P0 : nat) : HostSig :=
  {| host_at := fun P =>
       if Nat.eqb P (S P0)
       then Some (var_of (host_name (nm P)), typ_Arrow (type_group P0) (type_group P0))
       else None;
     host_types := fun P => Nat.eqb P P0;
     host_ft := [nm P0];
     host_at_ty := fun P y T H =>
       ltac:(cbv beta in H; destruct (Nat.eqb P (S P0));
             [ injection H as _ HT; subst T; apply nht_last;
               (right; exists (nm P0); split; [ reflexivity | split; [ apply nm_not_boundary | left; reflexivity ] ])
             | discriminate H ]);
     host_types_ft := fun P H =>
       ltac:(cbv beta in H; apply Nat.eqb_eq in H; subst P; left; reflexivity) |}.

(* v0 = foreign type "m" "n"; v1 = foreign "m" "n" (v0) -> v0; v1 *)
Definition image_head (var_of : string -> termvar) : exp :=
  e_let e_unit (e_let (e_fvar_f (var_of (host_name (nm 1)))) (e_fvar_b 0)).

Example image_head_text : forall var_of,
  @print (host_sig_img var_of 0) [] (image_head var_of)
  = [TName "v0"; TSym "="; TName "foreign"; TName "type"; TStr ""; TStr "v0"; TSym ";";
     TName "v1"; TSym "="; TName "foreign"; TStr ""; TStr ""; TSym "("; TName "v0"; TSym ")";
     TSym "->"; TName "v0"; TSym ";"; TName "v1"].
Proof. intros var_of. vm_compute. reflexivity. Qed.

(* program(a) do v1 = foreign type "m" "n"; v2 = foreign "m" "n" (v1) -> v1; v2(v1) done:
   both declarations are inside a function body. *)
Definition image_inside (var_of : string -> termvar) : exp :=
  e_abs (e_let e_unit (e_let (e_fvar_f (var_of (host_name (nm 2))))
                         (e_app (e_fvar_b 0) (e_fvar_b 1)))).

Example image_inside_roundtrip : forall var_of,
  @names_distinct (host_sig_img var_of 1) var_of ->
  exists t,
    peg (E_rule R_goat) (@print (host_sig_img var_of 1) [] (image_inside var_of)) (Ok [t] []) /\
    (forall kinds, Den_goat_with var_of [] [nm 1] kinds t (image_inside var_of)).
Proof.
  intros var_of Hd.
  assert (Hs : @scoped (host_sig_img var_of 1) [] 0 (image_inside var_of)).
  { unfold image_inside. cbn. right. repeat split;
      try (exists (typ_Arrow (type_group 1) (type_group 1)); reflexivity);
      first [ lia | exact I | (right; reflexivity) | (right; split; [ lia | reflexivity ]) | reflexivity ]. }
  assert (Ht : tags_in [] (image_inside var_of)) by (unfold image_inside; cbn; tauto).
  assert (Hi : Interned (image_inside var_of)) by (intros m Hm; destruct Hm).
  destruct (@print_parse_roundtrip (host_sig_img var_of 1) var_of [] (image_inside var_of) Hd
              (conj (Forall_nil _) (NoDup_nil _)) Ht (or_introl eq_refl) Hs Hi)
    as (t & H1 & H2 & _).
  exists t. split; assumption.
Qed.
