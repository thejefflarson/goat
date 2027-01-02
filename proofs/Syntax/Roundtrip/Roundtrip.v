(* T3 (ADR 0030): the core, with the tags it builds and matches, parses back to
   itself.

   Scope: the core fragment, over a trusted token stream, printed in the curried
   style of checker/tests/core_roundtrip.rs. A program is the declarations of the
   tag groups [D] and then the expression [e]; the printer writes each group as
   [tag G = K0(...) | K1 | ...] with its tags named by position, a tag built from
   its payload as [K(a, b)] and a match as [match e do K(x, y) then ... done].
   The hypotheses:
   - [WfTable D]: each group is one the declaration can spell (its name bytes,
     its slot codes, parameters in the order written), and the names are
     distinct;
   - [tags_in D e]: every tag [e] builds or matches is a group of [D];
   - [scoped [] 0 e]: [e] is closed (no free variable but the value of a foreign
     binding, which the host-signature oracle of Syntax/Printer/Printer.v names and the
     default oracle does not, every bound index has a
     binder), a tag it builds has a payload of slots labelled by position, and
     each arm of a match binds the slots of its payload and does not use the
     payload otherwise;
   - [Interned e]: its labels are numbered as parsing numbers them, by first
     occurrence in the printed text;
   - [StartsApart D e]: after declarations the expression does not open with a
     parenthesis, which a case with no slots would read as its slots;
   - [names_distinct var_of]: the names the printer gives binders stand for
     distinct variables.
   The side conditions of ADR 0030 (recursive function bindings, groups of
   functions, duplicate labels, repeated parameters) are conditions on how the
   Rust front end reads the text. They are not needed here: the printer names
   each binder by its depth, so no name repeats, and the model reads a binding
   as the non-recursive [let] of the Ott source.

   The result: the printed text parses, the tree denotes [e] over the table its
   declarations build, and the groups the declarations declare are [D]. *)

From Stdlib Require Import String List Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.Defs.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Parse.
Require Import Goat.Syntax.Printer.Printer.
Require Import Goat.Syntax.Printer.Labels.
Require Import Goat.Syntax.Printer.Parses.
Require Import Goat.Syntax.Printer.Instantiate.
Require Import Goat.Syntax.Printer.Denotes.
Require Import Goat.Syntax.Printer.Top.
Require Import Goat.Syntax.Printer.Recover.
Require Import Goat.Syntax.Printer.Lookup.
Open Scope string_scope.
Open Scope list_scope.

(* The group a declaration declares. *)
Definition group_of (d : tree) : list gdecl :=
  match decl_entries d with
  | (_, (w, _)) :: _ => [w]
  | [] => []
  end.

Definition declared_groups (t : tree) : list gdecl :=
  match t with
  | Node R_goat cs => List.flat_map group_of cs
  | _ => []
  end.

Lemma group_of_print : forall w, WfGroup w -> group_of (tag_decl_tree w) = [w].
Proof.
  intros w Hw. unfold group_of. rewrite (decl_entries_print w Hw).
  destruct Hw as (_ & _ & Hne & _). destruct (snd w) as [| cs rest]; [ exfalso; exact (Hne eq_refl) | ].
  reflexivity.
Qed.

Lemma declared_print : forall `{HS : HostSig} D e,
  Forall WfGroup D -> declared_groups (print_tree D e) = D.
Proof.
  intros HS D e Hwf. unfold declared_groups, print_tree, print_decls.
  rewrite List.flat_map_app. cbn [List.flat_map group_of decl_entries app]. rewrite List.app_nil_r.
  induction Hwf as [| w D Hw Hrest IH]; [ reflexivity | ].
  cbn [List.map List.flat_map]. rewrite (group_of_print w Hw). cbn [app]. f_equal. exact IH.
Qed.

Lemma clean_tab : forall D,
  Forall WfGroup D -> @CleanTags (mk_tags (tab D)).
Proof.
  intros D Hwf. rewrite (tab_eq D Hwf) in *.
  assert (Hkeys : forall k v, List.In (k, v) (List.flat_map entries_of D) ->
                    exists w tg, k = cn w tg).
  { intros k v Hin. apply List.in_flat_map in Hin. destruct Hin as (w & _ & Hin).
    unfold entries_of in Hin. apply List.in_map_iff in Hin. destruct Hin as (tg & Hv & _).
    injection Hv as <- _. exists w, tg. reflexivity. }
  constructor.
  - intros d. unfold mk_tags, mk_tables. rewrite tags_one. apply tag_lookup_none. intros k v Hin Heq.
    destruct (Hkeys k v Hin) as (w & tg & ->). unfold cn, nm in Heq. cbn in Heq.
    injection Heq as H1 _. discriminate H1.
  - intros d i. unfold mk_tags, mk_tables. rewrite tags_one. apply tag_lookup_none. intros k v Hin Heq.
    destruct (Hkeys k v Hin) as (w & tg & ->). unfold cn, gm in Heq. cbn in Heq.
    injection Heq as H1 _. discriminate H1.
Qed.

(* The printer writes no [?]: a term it prints holds no mark, so its program
   term is the term itself, whatever the kinds. *)
Lemma scoped_unmarked_bounded : forall `{HS : HostSig} m,
  (forall e, Denotation.size e <= m -> forall G n, scoped G n e -> has_try e = false) /\
  (forall fs, Denotation.size_fields fs <= m ->
     (forall G n, scoped_fields G n fs -> has_try_fields fs = false) /\
     (forall G n i, scoped_group G n i fs -> has_try_fields fs = false) /\
     (forall G n i, scoped_slots G n i fs -> has_try_fields fs = false)) /\
  (forall ars, Denotation.size_arms ars <= m -> forall G n w, scoped_arms G n w ars -> has_try_arms ars = false).
Proof.
  intros HS m. induction m as [| m (IHe & IHf & IHa)].
  { split; [ | split ]; intros t Hsize; destruct t; cbn in Hsize; try lia;
      repeat split; intros; cbn in *; try reflexivity; contradiction. }
  assert (Hex : forall G n e, scoped G n e -> Denotation.size e <= m -> has_try e = false).
  { intros G n e H Hsize. exact (IHe e Hsize G n H). }
  split; [ | split ].
  - intros e Hsize G n H. destruct e; cbn [Denotation.size] in Hsize; cbn [scoped has_try] in H |- *;
      try reflexivity; try contradiction.
    + destruct H as [-> | H]; [ reflexivity | exact (Hex _ _ _ H ltac:(lia)) ].
    + destruct H as [Hf Ha]. rewrite (Hex _ _ _ Hf ltac:(lia)).
      destruct Ha as [-> | Ha]; [ reflexivity | exact (Hex _ _ _ Ha ltac:(lia)) ].
    + destruct H as (Hv & Hb & _). rewrite (Hex _ _ _ Hb ltac:(lia)), orb_false_r.
      destruct e1; try reflexivity; exact (Hex _ _ _ Hv ltac:(lia)).
    + destruct H as (_ & Hf & Hb & _). rewrite (Hex _ _ _ Hb ltac:(lia)), orb_false_r.
      exact (proj1 (proj2 (IHf fs ltac:(lia))) _ _ _ Hf).
    + exact (proj1 (IHf fs ltac:(lia)) _ _ H).
    + destruct e; try (exact (Hex _ _ _ H ltac:(lia))). reflexivity.
    + destruct H as (Ha & Hb & Hc). rewrite (Hex _ _ _ Ha ltac:(lia)), (Hex _ _ _ Hb ltac:(lia)).
      destruct Hc as [-> | Hc]; [ reflexivity | exact (Hex _ _ _ Hc ltac:(lia)) ].
    + destruct H as [Ha Hb]. rewrite (Hex _ _ _ Ha ltac:(lia)). exact (Hex _ _ _ Hb ltac:(lia)).
    + destruct H as [_ H]. destruct e; try contradiction; try reflexivity.
      destruct fs as [| l x rest | l x rest]; try contradiction.
      destruct H as (_ & Hx & Hrest). cbn [Denotation.size Denotation.size_fields] in Hsize.
      cbn [has_try has_try_fields]. rewrite (Hex _ _ _ Hx ltac:(lia)).
      exact (proj2 (proj2 (IHf rest ltac:(lia))) _ _ _ Hrest).
    + destruct H as [Ha Hars]. rewrite (Hex _ _ _ Ha ltac:(lia)).
      destruct ars as [| x | tg x rest]; try contradiction.
      refine (IHa _ _ _ _ _ Hars); lia.
    + destruct H as [Ha Hb]. rewrite (Hex _ _ _ Ha ltac:(lia)). exact (Hex _ _ _ Hb ltac:(lia)).
  - intros fs Hsize. destruct fs as [| l e fs | l e fs]; cbn [Denotation.size_fields] in Hsize;
      repeat split; intros; cbn [has_try_fields]; try reflexivity;
      cbn [scoped_fields scoped_group scoped_slots] in H; try contradiction.
    + destruct H as [He Hfs]. rewrite (Hex _ _ _ He ltac:(lia)).
      exact (proj1 (IHf fs ltac:(lia)) _ _ Hfs).
    + destruct H as (_ & _ & He & Hfs). rewrite (Hex _ _ _ He ltac:(lia)).
      exact (proj1 (proj2 (IHf fs ltac:(lia))) _ _ _ Hfs).
    + destruct H as (_ & He & Hfs). rewrite (Hex _ _ _ He ltac:(lia)).
      exact (proj2 (proj2 (IHf fs ltac:(lia))) _ _ _ Hfs).
  - intros ars Hsize G n w H. destruct ars as [| e | tg e ars]; cbn [Denotation.size_arms] in Hsize;
      cbn [has_try_arms]; cbn [scoped_arms] in H; [ reflexivity | exact (Hex _ _ _ H ltac:(lia)) | ].
    destruct H as (_ & He & _ & _ & Hars). rewrite (Hex _ _ _ He ltac:(lia)).
    refine (IHa ars _ _ _ _ Hars); lia.
Qed.

Lemma scoped_unmarked : forall `{HS : HostSig} G n e, scoped G n e -> has_try e = false.
Proof. intros HS G n e. exact (proj1 (scoped_unmarked_bounded (Denotation.size e)) e (le_n _) G n). Qed.

(* T3 *)
Theorem print_parse_roundtrip : forall `{HS : HostSig} var_of D e,
  names_distinct var_of ->
  WfTable D ->
  tags_in D e ->
  StartsApart D e ->
  scoped [] 0 e ->
  Interned e ->
  exists t,
    peg (E_rule R_goat) (print D e) (Ok [t] []) /\
    (forall kinds, Den_goat_with var_of [] host_ft kinds t e) /\
    declared_groups t = D.
Proof.
  intros HS var_of D e Hdistinct Hwft Htags Hstart Hscoped Hinterned.
  destruct Hwft as [Hwf Hnd]. assert (Hwft : WfTable D) by exact (conj Hwf Hnd).
  set (t := print_tree D e).
  assert (Hparse : peg (E_rule R_goat) (print D e) (Ok [t] []))
    by exact (goat_parses D e Hwf Hstart Hscoped).
  assert (Htable : labels t = nub_from [] (List.map lname (lbls [] 0 e)))
    by exact (labels_print D e).
  assert (Hlabels : LabelsOK (labels t) (lbls [] 0 e))
    by (rewrite Htable; exact Hinterned).
  pose proof (clean_tab D Hwf) as CL0.
  assert (CL : @CleanTags (mk_tables (tab D) host_ft)).
  { constructor.
    - intros d. exact (@clean_nm _ CL0 d).
    - intros d i. exact (@clean_gm _ CL0 d i). }
  assert (HT : @TableOf (mk_tables (tab D) host_ft) D)
    by (intros w tg Hin Htg; unfold mk_tables; rewrite tags_one;
        exact (lookup_cn D w tg Hwft Hin Htg)).
  assert (Hexpr0 : @Den (mk_tables (tab D) host_ft) var_of (labels t)
                     (Node R_expr (block [] 0 e)) (inst_instantiate var_of [] 0 e))
    by exact (proj1 (proj1 (@print_den (mk_tables (tab D) host_ft) CL HS var_of (labels t) Hdistinct (conj (fun y Hy => Hy) (fun n _ => eq_refl)) D HT)
                       e [] 0 (fun L m H => ltac:(discriminate H)) Hscoped Htags Hlabels)).
  assert (Hinst : inst_instantiate var_of [] 0 e = e)
    by exact (proj1 (inst_closed var_of) e [] 0 Hscoped).
  assert (Hexpr : @Den (mk_tables (tab D) host_ft) var_of (labels t) (Node R_expr (block [] 0 e)) e)
    by (rewrite <- Hinst at 2; exact Hexpr0).
  assert (Hden : forall kinds, Den_goat_with var_of [] host_ft kinds t e).
  { intros kinds. exists (print_decls D), [Node R_expr (block [] 0 e)], e.
    split; [ reflexivity | split; [ | split;
      [ | symmetry; exact (program_term_unmarked [] kinds e (scoped_unmarked _ _ _ Hscoped)) ] ] ].
    - unfold print_decls. apply Forall_forall. intros d Hd. apply List.in_map_iff in Hd.
      destruct Hd as (w & <- & _). exists (match tag_decl_tree w with Node _ c => c | _ => [] end).
      reflexivity.
    - change (@Den_body (mk_tables (tab D) host_ft) var_of (labels t) [Node R_expr (block [] 0 e)] e).
      apply DBo_some. exact Hexpr. }
  exists t. split; [ exact Hparse | split; [ exact Hden | exact (declared_print D e Hwf) ] ].
Qed.
