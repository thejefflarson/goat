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
   names the printer gives binders, as the `#` of [host_name] does (GoatDen.v).
   As for a binding in T3, the term under a foreign declaration is not a
   recursive group. *)

From Stdlib Require Import String List Arith Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.GoatProofs.
Require Import Goat.GoatDefs.
Require Import Goat.GoatGrammar.
Require Import Goat.GoatPeg.
Require Import Goat.GoatPegTac.
Require Import Goat.GoatDen.
Require Import Goat.GoatParse.
Require Import Goat.GoatPrint.
Require Import Goat.GoatPrintChain.
Require Import Goat.GoatPrintPrim.
Require Import Goat.GoatPrintDecl.
Require Import Goat.GoatPrintLabels.
Require Import Goat.GoatPrintParse.
Require Import Goat.GoatPrintInst.
Require Import Goat.GoatPrintDen.
Require Import Goat.GoatPrintTop.
Require Import Goat.GoatPrintRecover.
Require Import Goat.GoatPrintLookup.
Require Import Goat.GoatPrintForeign.
Require Import Goat.GoatRoundtrip.
Open Scope string_scope.
Open Scope list_scope.

(* ---- the text and the term ---- *)

Definition host_apart (var_of : string -> termvar) : Prop :=
  forall i k, var_of (host_name (nm i)) <> var_of (nm k).

Fixpoint hdecls (P : nat) (Ts : list typ) : list tree :=
  match Ts with
  | [] => []
  | T :: Ts => host_decl_semi (nm P) T :: hdecls (S P) Ts
  end.

Fixpoint hwrap (var_of : string -> termvar) (P : nat) (Ts : list typ) (e : exp) : exp :=
  match Ts with
  | [] => e
  | _ :: Ts => e_let (e_fvar_f (var_of (host_name (nm P)))) (hwrap var_of (S P) Ts e)
  end.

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

Lemma star_hdecls : forall Ts P ds r, Forall base_host_ty Ts ->
  peg (E_star (E_rule R_declaration)) (flats ds ++ r) (Ok ds r) ->
  peg (E_star (E_rule R_declaration)) (flats (hdecls P Ts ++ ds) ++ r)
      (Ok (hdecls P Ts ++ ds) r).
Proof.
  induction Ts as [| T Ts IH]; intros P ds r H Hstar.
  - exact Hstar.
  - inversion H as [| ? ? HT HTs]; subst. cbn [hdecls app]. rewrite flats_cons, <- List.app_assoc.
    eapply peg_star_cons;
      [ apply decl_foreign_semi_parse; exact HT
      | exact (IH _ _ _ HTs Hstar) | reflexivity ].
Qed.

Lemma expr_parses_ds : forall ds fin,
  Fin fin ->
  (forall r, StopE r ->
     peg (E_star (E_rule R_declaration)) (flats ds ++ flats fin ++ r) (Ok ds (flats fin ++ r))) ->
  ExprParses (ds ++ fin).
Proof.
  intros ds fin Hfin Hstar r Hr.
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

Lemma host_expr_parses : forall Ts e n, Forall base_host_ty Ts -> BlkAt [] n e ->
  ExprParses (hdecls 0 Ts ++ block [] n e).
Proof.
  intros Ts e n Hts [Hfin [_ Hstar]].
  rewrite (block_split e [] n), List.app_assoc.
  apply expr_parses_ds; [ exact Hfin | ].
  intros r Hr.
  exact (star_hdecls Ts 0 _ _ Hts (Hstar r Hr)).
Qed.

Lemma host_plain : forall Ts e n r, scoped [] n e -> BlkAt [] n e -> Stop r ->
  Plain (flats (hdecls 0 Ts ++ block [] n e) ++ r).
Proof.
  intros Ts e n r Hs HB Hr. destruct Ts as [| T Ts].
  - exact (block_plain [] n e r Hs HB Hr).
  - cbn [hdecls app]. rewrite flats_cons. unfold host_decl_semi. flat_simp.
    exact (nm_not_foreign _).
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
  Forall WfGroup D -> Forall base_host_ty Ts -> StartsApartH D Ts e ->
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
  cbn [hdecls]. rewrite occs_cons, IH.
  unfold host_decl_semi, foreign_tree, string_name_tree, fn_tree, ty_tree.
  occ_simp. cbn [lo_head].
  destruct (sig_params T) as [| Q Qs]; occ_simp; try reflexivity.
  exact (occs_params Qs).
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
  - cbn [hwrap length inst_rec]. rewrite IH.
    replace (S k + length Ts) with (k + S (length Ts)) by lia. reflexivity.
Qed.

Lemma close_hwrap : forall var_of, host_apart var_of -> forall Ts P k D e,
  close_exp_rec k (var_of (nm D)) (hwrap var_of P Ts e)
  = hwrap var_of P Ts (close_exp_rec (k + length Ts) (var_of (nm D)) e).
Proof.
  intros var_of Hap Ts. induction Ts as [| T Ts IH]; intros P k D e.
  - cbn [hwrap length]. rewrite Nat.add_0_r. reflexivity.
  - cbn [hwrap length close_exp_rec].
    destruct (var_of (host_name (nm P)) == var_of (nm D)) as [Heq | _];
      [ exfalso; exact (Hap P D Heq) | ].
    rewrite IH. replace (S k + length Ts) with (k + S (length Ts)) by lia. reflexivity.
Qed.

(* What the declarations denote, one binding after another. *)
Fixpoint hden (var_of : string -> termvar) (P : nat) (Ts : list typ) (X : exp) : exp :=
  match Ts with
  | [] => X
  | _ :: Ts =>
      e_let (e_fvar_f (var_of (host_name (nm P))))
            (close_exp (var_of (nm P)) (hden var_of (S P) Ts X))
  end.

Lemma hden_inst : forall var_of, names_distinct var_of -> host_apart var_of ->
  forall Ts e P n, n = P + length Ts -> scoped [] n e ->
  hden var_of P Ts (inst var_of [] n e) = inst var_of [] P (hwrap var_of P Ts e).
Proof.
  intros var_of Hdist Hap Ts. induction Ts as [| T Ts IH]; intros e P n Hn Hs.
  - cbn [hden hwrap length] in *. subst n. rewrite Nat.add_0_r. reflexivity.
  - cbn [length] in Hn.
    assert (Hn' : n = S P + length Ts) by lia. clear Hn. subst n.
    cbn [hden hwrap]. unfold inst at 2. cbn [inst_rec]. f_equal.
    rewrite (IH e (S P) _ eq_refl Hs).
    unfold inst. rewrite inst_hwrap. cbn [Nat.add].
    unfold close_exp. rewrite (close_hwrap var_of Hap).
    rewrite Nat.add_0_l.
    assert (Hcl : close_exp_rec (length Ts) (var_of (nm P)) (inst_rec var_of [] (length Ts) (S P) e)
                  = inst_rec var_of [] (S (length Ts)) P e).
    { exact (proj1 (close_inst var_of Hdist P) e [] (length Ts) eq_refl
               ltac:(replace (length Ts + S P) with (S P + length Ts) by lia; exact Hs)). }
    rewrite Hcl. rewrite inst_hwrap. cbn [Nat.add]. reflexivity.
Qed.

Lemma inst_hwrap_closed : forall var_of Ts e,
  scoped [] (length Ts) e -> inst var_of [] 0 (hwrap var_of 0 Ts e) = hwrap var_of 0 Ts e.
Proof.
  intros var_of Ts e Hs. unfold inst. rewrite inst_hwrap. cbn [Nat.add].
  rewrite (proj1 (inst_closed var_of) e [] (length Ts) Hs). reflexivity.
Qed.

Section HostDen.
Context {TT : TagTable}.

Lemma host_blkg : forall var_of tbl e, forall Ts P n,
  n = P + length Ts -> Forall base_host_ty Ts -> scoped [] n e ->
  BlkG var_of tbl (block [] n e) (inst var_of [] n e) ->
  BlkG var_of tbl (hdecls P Ts ++ block [] n e) (hden var_of P Ts (inst var_of [] n e)).
Proof.
  intros var_of tbl e Ts. induction Ts as [| T Ts IH]; intros P n Hn Hts Hs Hbody.
  - cbn [hdecls hden app length] in *. subst n. rewrite Nat.add_0_r in *. exact Hbody.
  - cbn [length] in Hn. assert (Hn' : n = S P + length Ts) by lia. clear Hn. subst n.
    inversion Hts as [| ? ? HT HTs]; subst. cbn [hdecls hden app].
    intros ctx fin.
    destruct (foreign_den tbl T HT) as (fc & Hf & Hfc).
    eapply DK_value.
    + unfold host_decl_semi. rewrite Hf. apply (DD_foreign_semi var_of tbl (nm P) fc T). exact Hfc.
    + reflexivity.
    + exact (IH (S P) _ eq_refl HTs Hs Hbody _ _).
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
  Forall base_host_ty Ts ->
  HostBody Ts e ->
  StartsApartH D Ts e ->
  scoped [] (length Ts) e ->
  InternedH (length Ts) e ->
  exists t,
    peg (E_rule R_goat) (print_host D Ts e) (Ok [t] []) /\
    Den_goat var_of [] t (hwrap var_of 0 Ts e) /\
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
  pose proof (clean_tab D Hwf) as CL.
  assert (HT : @TableOf (mk_tags (tab D)) D)
    by (intros w tg Hin Htg; exact (lookup_cn D w tg Hwft Hin Htg)).
  pose proof (proj1 (@print_den (mk_tags (tab D)) CL no_host var_of (labels t) Hdistinct D HT)
                e [] (length Ts) (fun L m H => ltac:(discriminate H)) Hscoped Htags Hlabels)
    as Hbase.
  assert (Hexpr : @Den (mk_tags (tab D)) var_of (labels t) (Node R_expr (host_block Ts e))
                    (hwrap var_of 0 Ts e)).
  { destruct Hbody as [-> | Hnr].
    - assert (Hi : inst var_of [] 0 e = e) by exact (proj1 (inst_closed var_of) e [] 0 Hscoped).
      unfold host_block. cbn [hdecls app length hwrap]. rewrite <- Hi at 2. exact (proj1 Hbase).
    - rewrite <- (inst_hwrap_closed var_of Ts e Hscoped).
      rewrite <- (hden_inst var_of Hdistinct Hap Ts e 0 (length Ts) eq_refl Hscoped).
      apply D_expr_g. unfold host_block.
      apply (@host_blkg (mk_tags (tab D)) var_of (labels t) e Ts 0 (length Ts)
               eq_refl Hts Hscoped).
      exact (proj1 (proj2 Hbase) Hnr). }
  assert (Hden : Den_goat var_of [] t (hwrap var_of 0 Ts e)).
  { exists (print_decls D), [Node R_expr (host_block Ts e)].
    split; [ reflexivity | split ].
    - unfold print_decls. apply Forall_forall. intros d Hd. apply List.in_map_iff in Hd.
      destruct Hd as (w & <- & _). exists (match tag_decl_tree w with Node _ c => c | _ => [] end).
      reflexivity.
    - change (@Den_body (mk_tags (tab D)) var_of (labels t) [Node R_expr (host_block Ts e)]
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
    Den_goat var_of [] t e /\
    declared_groups t = D.
Proof.
  intros var_of D e Hd Hap Hw Ht Hs Hsc Hi.
  exact (print_parse_roundtrip_host var_of D [] e Hd Hap Hw Ht (Forall_nil _)
           (or_introl eq_refl) Hs Hsc Hi).
Qed.

(* ---- the hypotheses are satisfiable ---- *)

(* forward = foreign "m" "n" (Number) -> Unit; forward(10) *)
Definition forward_sig : list typ := [typ_Arrow typ_Float typ_Unit].

Definition call_forward : exp := e_app (e_fvar_b 0) (e_num (z_of_nat 10)).

Example call_forward_text :
  print_host [] forward_sig call_forward
  = [TName "v0"; TSym "="; TName "foreign"; TStr; TStr; TSym "("; TName "Number"; TSym ")";
     TSym "->"; TName "Unit"; TSym ";"; TName "v0"; TSym "("; TNum 10; TSym ")"].
Proof. vm_compute. reflexivity. Qed.

Example call_forward_roundtrip : forall var_of,
  names_distinct var_of -> host_apart var_of ->
  exists t,
    peg (E_rule R_goat) (print_host [] forward_sig call_forward) (Ok [t] []) /\
    Den_goat var_of [] t (hwrap var_of 0 forward_sig call_forward) /\
    declared_groups t = [].
Proof.
  intros var_of Hd Hap.
  refine (print_parse_roundtrip_host var_of [] forward_sig call_forward Hd Hap
            (conj (Forall_nil _) (NoDup_nil _)) _ _ (or_intror I) (or_introl eq_refl) _ _).
  - simpl. tauto.
  - apply Forall_cons; [ apply bht_last; exact I | apply Forall_nil ].
  - unfold call_forward, forward_sig. simpl. repeat split; first [ lia | exact I | (right; reflexivity) | reflexivity ].
  - intros m Hm. unfold call_forward, forward_sig in Hm. destruct Hm.
Qed.

(* ---- a foreign declaration anywhere a binding goes ---- *)

(* The oracle that declares the binding at depth [P0] foreign, at the type
   (Number) -> Unit. *)
Definition host_sig_at (var_of : string -> termvar) (P0 : nat) : HostSig :=
  {| host_at := fun P =>
       if Nat.eqb P P0
       then Some (var_of (host_name (nm P)), typ_Arrow typ_Float typ_Unit) else None;
     host_at_ty := fun P y T H =>
       ltac:(cbv beta in H; destruct (Nat.eqb P P0);
             [ injection H as _ HT; subst T; apply bht_last; exact I | discriminate H ]) |}.

(* x = 1; f = foreign "m" "n" (Number) -> Unit; f(x) *)
Definition between (var_of : string -> termvar) : exp :=
  e_let (e_num (z_of_nat 1))
    (e_let (e_fvar_f (var_of (host_name (nm 1)))) (e_app (e_fvar_b 0) (e_fvar_b 1))).

Example between_text : forall var_of,
  @print (host_sig_at var_of 1) [] (between var_of)
  = [TName "v0"; TSym "="; TNum 1; TSym ";";
     TName "v1"; TSym "="; TName "foreign"; TStr; TStr; TSym "("; TName "Number"; TSym ")";
     TSym "->"; TName "Unit"; TSym ";"; TName "v1"; TSym "("; TName "v0"; TSym ")"].
Proof. intros var_of. vm_compute. reflexivity. Qed.

Example between_roundtrip : forall var_of,
  @names_distinct (host_sig_at var_of 1) var_of ->
  exists t,
    peg (E_rule R_goat) (@print (host_sig_at var_of 1) [] (between var_of)) (Ok [t] []) /\
    Den_goat var_of [] t (between var_of).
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
    Den_goat var_of [] t (inside var_of).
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
