(* Programs whose functions reach each other across a block, worked from their
   tokens (ADR 0003): the parser reads the tokens, the program denotes a term,
   and the term evaluates to what the source program prints.

   The calculus has no [print]. Each program here ends in a record of the values
   the source program would print, and a [print] that stands between functions
   is written as a statement. *)

From Stdlib Require Import String List.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Soundness.Meta.
Require Import Goat.Calculus.Num.
Require Import Goat.Calculus.Values.
Require Import Goat.Calculus.Operators.
Require Import Goat.Calculus.Step.
Require Import Goat.Calculus.Multistep.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Peg.Exec.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Parse.
Require Import Goat.Calculus.OttLemmas.
Open Scope string_scope.
Open Scope list_scope.

(* Atoms are abstract, so the examples hold for any way of naming variables that
   keeps distinct names apart. *)
Definition injective (var_of : string -> termvar) : Prop :=
  forall a b, var_of a = var_of b -> a = b.

(* ---- an evaluator for the fragment the examples use ---- *)

Fixpoint is_value (e : exp) : bool :=
  match e with
  | e_num _ | e_true | e_false | e_unit | e_abs _ => true
  | e_rec fs => is_rec_value fs
  | _ => false
  end
with is_rec_value (fs : fields) : bool :=
  match fs with
  | fs_nil => true
  | fs_cons _ v r => is_value v && is_rec_value r
  | fs_meth _ _ _ => false
  end.

Fixpoint is_fn_group (fs : fields) : bool :=
  match fs with
  | fs_nil => true
  | fs_cons l (e_abs _) r =>
      is_fn_group r && negb (existsb (Nat.eqb l) (fs_labels r))
  | _ => false
  end.

Definition operate (o : bop) (a b : exp) : option exp :=
  match o, a, b with
  | bop_add, e_num x, e_num y =>
      if in_int (ring_Z bop_add x y) then Some (e_num (ring_Z bop_add x y)) else None
  | bop_eq, e_unit, e_unit => Some e_true
  | _, _, _ => None
  end.

Fixpoint step1 (e : exp) : option exp :=
  match e with
  | e_app f a =>
      if negb (is_value f) then option_map (fun f' => e_app f' a) (step1 f)
      else if negb (is_value a) then option_map (e_app f) (step1 a)
      else match f with e_abs b => Some (open_exp_wrt_exp b a) | _ => None end
  | e_let v b =>
      if is_value v then Some (open_exp_wrt_exp b v)
      else option_map (fun v' => e_let v' b) (step1 v)
  | e_letrec fs b =>
      if is_fn_group fs
      then Some (open_exp_wrt_exp b (e_rec (open_fields_wrt_exp fs (e_letrec fs (e_fvar_b 0)))))
      else None
  | e_proj r l =>
      if negb (is_value r) then option_map (fun r' => e_proj r' l) (step1 r)
      else match r with e_rec fs => lookup_first l fs | _ => None end
  | e_rec fs => option_map e_rec (step1_fields fs)
  | e_bin a o b =>
      if negb (is_value a) then option_map (fun a' => e_bin a' o b) (step1 a)
      else if negb (is_value b) then option_map (e_bin a o) (step1 b)
      else operate o a b
  | _ => None
  end
with step1_fields (fs : fields) : option fields :=
  match fs with
  | fs_cons l e r =>
      if is_value e then option_map (fs_cons l e) (step1_fields r)
      else option_map (fun e' => fs_cons l e' r) (step1 e)
  | _ => None
  end.

Lemma is_value_sound :
  (forall e, is_value e = true -> value e) /\
  (forall fs, is_rec_value fs = true -> rec_value fs).
Proof.
  assert (H : forall e, (is_value e = true -> value e)).
  { fix IH 1 with (IHf (fs : fields) : is_rec_value fs = true -> rec_value fs).
    - intros e H. destruct e; try discriminate H; constructor. exact (IHf _ H).
    - intros [| l v r | l v r] H; try discriminate H; [ constructor | ].
      cbn in H. apply andb_prop in H as [Hv Hr].
      constructor; [ exact (IH _ Hv) | exact (IHf _ Hr) ]. }
  split; [ exact H | ].
  induction fs as [| l v r IHr | l v r IHr]; intros Hv; try discriminate Hv; [ constructor | ].
  cbn in Hv. apply andb_prop in Hv as [Hv Hr]. constructor; auto.
Qed.

Lemma is_fn_group_sound : forall fs, is_fn_group fs = true -> fn_group fs.
Proof.
  induction fs as [| l v r IH | l v r IH]; intros H; try discriminate H; [ constructor | ].
  destruct v; try discriminate H. cbn in H. apply andb_prop in H as [Hr Hl].
  constructor; [ exact (IH Hr) | ]. intros Hin.
  apply negb_true_iff in Hl.
  assert (Hx : existsb (Nat.eqb l) (fs_labels r) = true).
  { apply existsb_exists. exists l. split; [ exact Hin | apply Nat.eqb_refl ]. }
  rewrite Hx in Hl. discriminate Hl.
Qed.

Lemma operate_sound : forall o a b v, operate o a b = Some v -> bin_step o a b v.
Proof.
  intros o a b v H. destruct o, a, b; try discriminate H; cbn [operate] in H.
  - destruct (in_int _) eqn:E; [ | discriminate H ]. injection H as <-.
    apply bs_ring_int; [ reflexivity | exact E ].
  - injection H as <-. exact (bs_cmp bop_eq _ _ Eq eq_refl cr_unit).
Qed.

Lemma step1_sound : forall e e', step1 e = Some e' -> step e e'.
Proof.
  fix IH 1 with
    (IHf (fs : fields) : forall fs', step1_fields fs = Some fs' -> step_fields fs fs').
  - intros e e' H. destruct e; try discriminate H; cbn [step1] in H.
    + destruct (is_value e1) eqn:V1; cbn [negb] in H.
      * destruct (is_value e2) eqn:V2; cbn [negb] in H.
        -- destruct e1; try discriminate H. injection H as <-.
           apply st_beta. exact (proj1 is_value_sound _ V2).
        -- destruct (step1 e2) eqn:E; [ | discriminate H ]. injection H as <-.
           apply st_app2; [ exact (proj1 is_value_sound _ V1) | exact (IH _ _ E) ].
      * destruct (step1 e1) eqn:E; [ | discriminate H ]. injection H as <-.
        apply st_app1. exact (IH _ _ E).
    + destruct (is_value e1) eqn:V1.
      * injection H as <-. apply st_letv. exact (proj1 is_value_sound _ V1).
      * destruct (step1 e1) eqn:E; [ | discriminate H ]. injection H as <-.
        apply st_let1. exact (IH _ _ E).
    + destruct (is_fn_group fs) eqn:G; [ | discriminate H ]. injection H as <-.
      apply st_letrec. exact (is_fn_group_sound _ G).
    + destruct (step1_fields fs) eqn:E; [ | discriminate H ]. injection H as <-.
      apply st_rec. exact (IHf _ _ E).
    + destruct (is_value e) eqn:V; cbn [negb] in H.
      * destruct e; try discriminate H.
        apply st_projrec; [ | exact H ]. exact (proj2 is_value_sound _ V).
      * destruct (step1 e) eqn:E; [ | discriminate H ]. injection H as <-.
        apply st_proj. exact (IH _ _ E).
    + destruct (is_value e1) eqn:V1; cbn [negb] in H.
      * destruct (is_value e2) eqn:V2; cbn [negb] in H.
        -- apply st_bin; [ exact (proj1 is_value_sound _ V1)
                         | exact (proj1 is_value_sound _ V2) | exact (operate_sound _ _ _ _ H) ].
        -- destruct (step1 e2) eqn:E; [ | discriminate H ]. injection H as <-.
           apply st_bin2; [ exact (proj1 is_value_sound _ V1) | exact (IH _ _ E) ].
      * destruct (step1 e1) eqn:E; [ | discriminate H ]. injection H as <-.
        apply st_bin1. exact (IH _ _ E).
  - intros [| l v r | l v r] fs' H; try discriminate H. cbn [step1_fields] in H.
    destruct (is_value v) eqn:V.
    + destruct (step1_fields r) eqn:E; [ | discriminate H ]. injection H as <-.
      apply stf_cons; [ exact (proj1 is_value_sound _ V) | exact (IHf _ _ E) ].
    + destruct (step1 v) eqn:E; [ | discriminate H ]. injection H as <-.
      apply stf_here. exact (IH _ _ E).
Qed.

Fixpoint iterate (fuel : nat) (e : exp) : exp :=
  match fuel with
  | O => e
  | S f => match step1 e with Some e' => iterate f e' | None => e end
  end.

Lemma iterate_sound : forall fuel e, multistep e (iterate fuel e).
Proof.
  induction fuel as [| f IH]; intros e; cbn [iterate]; [ apply ms_refl | ].
  destruct (step1 e) as [e' |] eqn:E; [ | apply ms_refl ].
  exact (ms_step _ _ _ (step1_sound _ _ E) (IH e')).
Qed.

(* ---- reading a program ---- *)

Lemma D_thunk : forall `{TT : TagTable} var_of tbl kw bs body,
  Den_body var_of tbl bs body ->
  Den var_of tbl (Node R_function ([Leaf kw; sym "("; sym ")"; sym "do"] ++ bs ++ [sym "done"]))
      (e_abs (e_let (e_bin (e_fvar_b 0) bop_eq e_unit) body)).
Proof.
  intros TT var_of tbl kw bs body H.
  destruct (atom_fresh (fv_exp body)) as [s Hs].
  replace (e_abs (e_let (e_bin (e_fvar_b 0) bop_eq e_unit) body)) with (unit_arg s body).
  - exact (D_function_unit var_of tbl kw bs body s H Hs).
  - unfold unit_arg, curry, close_exp. cbn [fold_right close_exp_rec].
    cbn [close_exp_rec]. match goal with |- context [if ?c then _ else _] => destruct c; [ | contradiction ] end.
    rewrite (proj1 close_fresh_mut body 1 s Hs). reflexivity.
Qed.

(* One denotation rule for the tree at the head of the goal. *)
Ltac den :=
  lazymatch goal with
  | |- Den_body _ _ _ _ => apply DBo_some; den
  | |- Den _ _ (Node R_expr _) _ => apply D_expr; apply DB_top; den
  | |- Den_blk _ _ _ [] _ _ => apply DK_end
  | |- Den_blk _ _ _ (Node R_declaration ?d :: ?rest) _ _ => eapply DK_decl; den
  | |- Den_blk _ _ _ (?c :: Node R_sequel [_] :: ?rest) _ _ => eapply (DK_seq _ _ _ [c]); den
  | |- Den_blk _ _ _ (?c :: ?d :: Node R_sequel [_] :: ?rest) _ _ =>
      eapply (DK_seq _ _ _ [c; d]); den
  | |- Den_blk _ _ _ _ _ _ => apply DK_chain; den
  | |- Den_decl _ _ _ _ _ => apply DD_plain; den
  | |- Den _ _ (Node R_value _) _ => apply D_value; den
  | |- Den_math _ _ [?a; Node R_plus _; ?b; ?c] _ => eapply (DM_bin _ _ [a] [b; c] bop_add); den
  | |- Den_math _ _ [?a; Node R_plus _; ?b] _ => eapply (DM_bin _ _ [a] [b] bop_add); den
  | |- Den_math _ _ _ _ => apply DM_chain; den
  | |- Den_chain _ _ _ _ => eapply DC_head; den
  | |- Den_posts _ _ _ [] _ => apply DP_nil
  | |- Den_posts _ _ _ (Node R_call [_; _] :: _) _ => apply DP_call_unit; den
  | |- Den_posts _ _ _ (Node R_call [_; Node R_arguments _; _] :: _) _ =>
      eapply DP_call; [ apply DA_last; den | den ]
  | |- Den _ _ (Node R_number _) _ => apply D_num
  | |- Den _ _ (Node R_name _) _ => apply D_name; reflexivity
  | |- Den _ _ (Node R_function [_; _; Node R_params _; _; _; _; _]) _ =>
      eapply D_function; [ apply DPa_one | den ]
  | |- Den _ _ (Node R_function _) _ =>
      eapply (D_thunk _ _ _ [Node R_expr _]); den
  | |- Den _ _ (Node R_record _) _ => apply D_record; den
  | |- Den_items _ _ (_ :: _ :: _) _ => eapply DI_field; den
  | |- Den_items _ _ _ _ => apply DI_end
  | |- Den_field _ _ _ _ _ => apply DF; den
  | |- Den_sep _ _ [_] _ => apply DS_end
  | |- Den_sep _ _ _ _ => apply DS_more; den
  end.

(* A denoted block holds no [?]. *)
Ltac unmarked :=
  repeat progress (cbn [has_try has_try_fields has_try_arms orb];
                   rewrite ?has_try_close);
  reflexivity.

Ltac unmark := rewrite program_term_unmarked by unmarked.

Ltac read_program :=
  eexists _, _; split; [ lazy; reflexivity | split;
    [ eexists [], _, _; split; [ reflexivity | split; [ apply Forall_nil | split;
      [ den | reflexivity ] ] ] | ] ].

(* ---- computing the term ---- *)

Lemma mem_yes : forall x s, x `in` s -> AtomSetImpl.mem x s = true.
Proof. intros x s H. exact (AtomSetImpl.mem_1 H). Qed.

Lemma mem_no : forall x s, x `notin` s -> AtomSetImpl.mem x s = false.
Proof.
  intros x s H. destruct (AtomSetImpl.mem x s) eqn:E; [ | reflexivity ].
  apply AtomSetImpl.mem_2 in E. contradiction.
Qed.

Lemma iterate_to : forall fuel e v, iterate fuel e = v -> multistep e v.
Proof. intros fuel e v <-. apply iterate_sound. Qed.

Lemma mem_union : forall x s t,
  AtomSetImpl.mem x (s `union` t) = AtomSetImpl.mem x s || AtomSetImpl.mem x t.
Proof.
  intros x s t. destruct (AtomSetImpl.mem x s) eqn:Es; cbn [orb].
  - apply mem_yes. apply AtomSetImpl.mem_2 in Es. fsetdec.
  - destruct (AtomSetImpl.mem x t) eqn:Et.
    + apply mem_yes. apply AtomSetImpl.mem_2 in Et. fsetdec.
    + apply mem_no. intros H. apply AtomSetImpl.union_1 in H as [H | H];
        apply AtomSetImpl.mem_1 in H; congruence.
Qed.

Lemma mem_single : forall x y,
  AtomSetImpl.mem x (singleton y) = if x == y then true else false.
Proof. intros x y. destruct (x == y); [ apply mem_yes | apply mem_no ]; fsetdec. Qed.

Lemma mem_empty : forall x, AtomSetImpl.mem x empty = false.
Proof. intros x. apply mem_no. fsetdec. Qed.

Lemma used_names : forall ls t n, List.In n (names ls) -> n `in` used ls t.
Proof.
  intros ls t n H. unfold used.
  induction (seq 0 (S (List.length ls))) as [| i items IH]; cbn [fold_right].
  - apply in_atoms_of. exact H.
  - fsetdec.
Qed.

Lemma fresh_vars_ok : forall n a,
  List.length (fresh_vars a n) = n /\ NoDup (fresh_vars a n) /\
  (forall s, List.In s (fresh_vars a n) -> s `notin` a).
Proof.
  induction n as [| n IH]; intros a; cbn [fresh_vars].
  - repeat split; [ constructor | intros s [] ].
  - destruct (atom_fresh a) as [x Hx]. destruct (IH (add x a)) as (Hlen & Hnd & Hout).
    repeat split.
    + cbn. rewrite Hlen. reflexivity.
    + constructor; [ | exact Hnd ]. intros Hin. apply Hout in Hin. fsetdec.
    + intros s [<- | Hin]; [ exact Hx | apply Hout in Hin; fsetdec ].
Qed.

(* A count as a sum. Reducing [filter] over an undecided test copies the rest of
   the list into both cases, which doubles the term at every element. *)
Lemma count_filter : forall (A : Type) (f : A -> bool) l,
  List.length (List.filter f l) = fold_right (fun a n => (if f a then 1 else 0) + n)%nat O l.
Proof.
  intros A f l. induction l as [| a l IH]; [ reflexivity | ]. cbn [List.filter fold_right].
  destruct (f a); cbn [List.length Nat.add]; rewrite IH; reflexivity.
Qed.

Ltac apart Hinj a b :=
  match type of Hinj with
  | injective ?var_of =>
      assert (var_of a <> var_of b) by (let E := fresh in intros E; apply Hinj in E; discriminate E)
  end.

Ltac apart_all Hinj names :=
  lazymatch names with
  | ?a :: ?rest =>
      let rec each l :=
        lazymatch l with
        | ?b :: ?r => apart Hinj a b; each r
        | [] => idtac
        end in
      each rest; apart_all Hinj rest
  | [] => idtac
  end.

(* Atoms are abstract, so each test of two of them is decided from what is known
   to be distinct, one part of [assemble] at a time. The tests are matched with
   their [EqDec] instance, which [a == b] alone does not fix. *)
Ltac reduce :=
  cbn - [assemble definition_at group_level symbol used fresh_vars
         AtomSetImpl.mem AtomSetImpl.union AtomSetImpl.singleton AtomSetImpl.empty].

(* A case of a test that the known distinctness rules out. *)
Ltac refuted :=
  match goal with
  | N : ?a <> ?a |- _ => destruct (N eq_refl)
  | E : ?a = ?b, N : ?a <> ?b |- _ => destruct (N E)
  | E : ?a = ?b, N : ?b <> ?a |- _ => destruct (N (eq_sym E))
  end.

Ltac atom_tests :=
  repeat (rewrite ?mem_union, ?mem_single, ?mem_empty; reduce;
          match goal with
          | |- context [@eq_dec ?A ?p ?a ?b] => destruct (@eq_dec A p a b); try refuted; reduce
          end);
  rewrite ?mem_union, ?mem_single, ?mem_empty; reduce.

Ltac definitions :=
  repeat match goal with
  | |- context [definition_at ?ls ?i ?x] =>
      let H := fresh in
      eassert (H : definition_at ls i x = _)
        by (unfold definition_at, binds, fn_at; reduce; atom_tests; reflexivity);
      rewrite !H; clear H; reduce
  end.

(* [group_level] reads the block's terms only through [calls]. So each position's calls
   are decided once, and the levels are computed from that table. *)
Section Table.
  Variables (ls : list blk_link) (t : exp) (tab : list (list nat)).
  Hypothesis tabulated :
    Forall2 (fun i c => calls ls t i = c) (seq 0 (List.length ls)) tab.

  Definition entry (i : nat) : list nat :=
    if Nat.ltb i (List.length tab) then nth i tab [] else calls ls t i.

  Fixpoint closure_of (fuel : nat) (found : list nat) : list nat :=
    match fuel with
    | O => found
    | S n => closure_of n (nodup Nat.eq_dec (found ++ flat_map entry found))
    end.

  Definition level_of (d : nat) : nat :=
    fold_right Nat.min
      (fold_right Nat.max O
         (List.map (vals_before ls) (closure_of (List.length ls) [d])))
      (List.map (vals_before ls)
         (filter (fun i => negb (fn_at ls i)
                           && existsb (Nat.eqb d) (closure_of (List.length ls) (entry i)))
                 (seq 0 (List.length ls)))).

  Lemma entry_calls : forall i, calls ls t i = entry i.
  Proof.
    assert (H : forall xs cs k, xs = seq k (List.length xs) ->
              Forall2 (fun i c => calls ls t i = c) xs cs ->
              forall n, (n < List.length cs)%nat -> calls ls t (k + n) = nth n cs []).
    { intros xs cs k Hxs H. revert k Hxs.
      induction H as [| x c xs cs Hc _ IH]; intros k Hxs n Hn; [ inversion Hn | ].
      cbn in Hxs. injection Hxs as -> Hxs. destruct n as [| n].
      - rewrite Nat.add_0_r. exact Hc.
      - rewrite Nat.add_succ_r. apply (IH (S k) Hxs). exact (proj2 (Nat.succ_lt_mono _ _) Hn). }
    intros i. unfold entry. destruct (Nat.ltb i (List.length tab)) eqn:E; [ | reflexivity ].
    apply Nat.ltb_lt in E. refine (H _ _ O _ tabulated i E). rewrite length_seq. reflexivity.
  Qed.

  Lemma level_computed : forall d, group_level ls t d = level_of d.
  Proof.
    assert (H : forall n found, closure ls t n found = closure_of n found).
    { induction n as [| n IH]; intros found; [ reflexivity | ]. cbn [closure closure_of].
      rewrite (flat_map_ext _ _ entry_calls). apply IH. }
    intros d. unfold group_level, level_of, users, reach. rewrite H. f_equal. f_equal.
    apply List.filter_ext. intros i. rewrite H, entry_calls. reflexivity.
  Qed.

End Table.

Ltac levels :=
  match goal with
  | |- context [assemble ?ls ?t] =>
      let tab := fresh "Htab" in
      eassert (tab : Forall2 (fun i c => calls ls t i = c) (seq 0 (List.length ls)) _);
      [ cbn [seq List.length];
        repeat first [ apply Forall2_cons | apply Forall2_nil ];
        unfold calls, names, mentions; reduce; definitions; atom_tests; definitions;
        reflexivity
      | unfold assemble, place; cbn - [group_level symbol renamed used];
        repeat match goal with
        | |- context [group_level ls t ?d] =>
            rewrite !(level_computed ls t _ tab d);
            match goal with
            | |- context [level_of ?a ?b ?c d] =>
                let v := eval vm_compute in (level_of a b c d) in
                change (level_of a b c d) with v
            end
        end;
        clear tab ]
  end.

Ltac symbols :=
  repeat match goal with
  | |- context [symbol ?ls ?t ?j ?x] =>
      let H := fresh "Hsym" in
      eassert (H : symbol ls t j x = _);
      [ unfold symbol, plain_name; rewrite count_filter; unfold unbound, leading, binds, mentions; reduce; atom_tests;
        definitions; atom_tests;
        repeat match goal with F : fresh_vars _ _ = _ |- _ => rewrite F end; reduce; reflexivity
      | rewrite !H ]
  end.

(* The symbols of a block, once each, for every position to use. *)
Ltac known_symbols :=
  repeat match goal with H : symbol _ _ _ _ = _ |- _ => progress rewrite !H end.

(* The variables a block's redefined names take, and what keeps them apart. *)
Ltac apart_from_names s :=
  repeat match goal with
  | N : (forall n, List.In n ?ns -> s <> n) |- _ =>
      let ns' := eval cbn in ns in
      let rec each l :=
        match l with
        | ?n :: ?r => try (assert (s <> n) by (apply N; cbn; tauto)); each r
        | [] => idtac
        end in
      each ns'; clear N
  end.

Ltac fresh_symbols ls t :=
  let F := fresh "F" in
  let Hl := fresh in let Hn := fresh in let Ho := fresh in
  destruct (fresh_vars_ok (List.length ls) (used ls t)) as (Hl & Hn & Ho);
  destruct (fresh_vars (used ls t) (List.length ls)) as [| ? [| ? [| ? [| ? [| ? [| ? ?]]]]]] eqn:F;
  cbn in Hl; try discriminate Hl; clear Hl;
  cbn [List.length] in F;
  repeat match goal with H : NoDup (_ :: _) |- _ => inversion H; clear H; subst end;
  repeat match goal with H : ~ List.In _ (_ :: _) |- _ => cbn [List.In] in H end;
  repeat match goal with H : ~ (_ \/ _) |- _ => apply Decidable.not_or in H as [? ?] end;
  repeat match goal with
  | O : (forall s, List.In s (?x :: ?xs) -> _) |- _ =>
      let N := fresh "N" in
      assert (N : forall n, List.In n (names ls) -> x <> n)
        by (intros n I E; apply (O x (or_introl eq_refl)); rewrite E; exact (used_names _ _ _ I));
      apart_from_names x;
      let O' := fresh "O" in
      assert (O' : forall s, List.In s xs -> s `notin` used ls t)
        by (intros s I; exact (O s (or_intror I)));
      clear O
  end.

(* The links are put in normal form first, so that each part of [assemble] is
   found in the goal by the same terms. *)
Ltac compute_block :=
  match goal with
  | |- context [assemble ?ls ?t] =>
      let ls' := eval cbn in ls in let t' := eval cbn in t in
      change (assemble ls t) with (assemble ls' t')
  end;
  match goal with
  | |- context [assemble ?ls ?t] =>
      fresh_symbols ls t; levels; symbols;
      repeat match goal with
      | |- context [renamed ls t ?i] =>
          let H := fresh in
          eassert (H : renamed ls t i = _);
          [ unfold renamed, names; reduce; definitions; known_symbols;
            unfold rename, close_exp; reduce; atom_tests; reflexivity
          | rewrite !H; clear H ]
      end;
      unfold open_group, wrap_group, group_fields, bind_group, close_exp; reduce; atom_tests
  end.

(* A function's body is a block of its own, computed before the one around
   it. *)
Ltac compute_blocks :=
  repeat match goal with
  | |- context [assemble ?ls ?t] =>
      lazymatch constr:((ls, t)) with
      | context [assemble] => fail
      | _ =>
          let H := fresh in
          eassert (H : assemble ls t = _) by (compute_block; reflexivity);
          rewrite H; clear H
      end
  end.

Ltac evaluates Hinj names :=
  read_program; apart_all Hinj names; compute_blocks; unmark;
  apply (iterate_to 100); vm_compute; reflexivity.

(* ---- the programs ---- *)

(* [program() do body done] *)
Definition thunk (body : list tok) : list tok :=
  [TSym "program"; TSym "("; TSym ")"; TSym "do"] ++ body ++ [TSym "done"].

(* [program(x) do body done] *)
Definition program1 (x : string) (body : list tok) : list tok :=
  [TSym "program"; TSym "("; TName x; TSym ")"; TSym "do"] ++ body ++ [TSym "done"].

Definition bind (x : string) (v : list tok) : list tok := [TName x; TSym "="] ++ v.
Definition call (f : string) : list tok := [TName f; TSym "("; TSym ")"].
Definition call1 (f : string) (a : list tok) : list tok :=
  [TName f; TSym "("] ++ a ++ [TSym ")"].
Definition stmt (e : list tok) : list tok := e ++ [TSym ";"].
Definition pair (x : string) (a : list tok) (y : string) (b : list tok) : list tok :=
  [TSym "{"; TName x; TSym ":"] ++ a ++ [TSym ","; TName y; TSym ":"] ++ b ++ [TSym "}"].

(* The record a program ends in, its two labels in order. *)
Definition two (m n : nat) : exp :=
  e_rec (fs_cons 0 (e_num (z_of_nat m)) (fs_cons 1 (e_num (z_of_nat n)) fs_nil)).

Definition gives (toks : list tok) (v : exp) : Prop :=
  forall var_of, injective var_of ->
  exists t e,
    parse_fuel 200 toks = Some (Ok [t] []) /\
    Den_goat var_of [] (fun _ => false) t e /\ multistep e v.

(* A value shadows a later function of its name from where it is written, so [a]
   reads the value.
   `x = 1  a = program() do x done  y = 0  x = program() do 2 done
    {a: a(), b: x()}` *)
Example value_over_later_function :
  gives (bind "x" [TNum 1] ++ bind "a" (thunk [TName "x"]) ++ bind "y" [TNum 0] ++
         bind "x" (thunk [TNum 2]) ++ pair "a" (call "a") "b" (call "x"))
        (two 1 2).
Proof. intros var_of Hinj. evaluates Hinj ["x"; "a"; "y"]. Qed.

(* A value calls a function written below it, with no function above.
   `x = b()  b = program() do 2 done  x` *)
Example value_calls_a_later_function :
  gives (bind "x" (call "b") ++ bind "b" (thunk [TNum 2]) ++ [TName "x"])
        (e_num (z_of_nat 2)).
Proof. intros var_of Hinj. evaluates Hinj ["x"; "b"]. Qed.

(* An unrelated function above changes nothing.
   `a = program() do 9 done  x = b()  b = program() do 2 done  x` *)
Example value_calls_a_later_function_below_another :
  gives (bind "a" (thunk [TNum 9]) ++ bind "x" (call "b") ++
         bind "b" (thunk [TNum 2]) ++ [TName "x"])
        (e_num (z_of_nat 2)).
Proof. intros var_of Hinj. evaluates Hinj ["a"; "x"; "b"]. Qed.

(* A statement calls a function written below it, which reads a value above the
   call.
   `k = 1  b();  y = b()  b = program() do k done  y` *)
Example statement_calls_a_later_function :
  gives (bind "k" [TNum 1] ++ stmt (call "b") ++ bind "y" (call "b") ++
         bind "b" (thunk [TName "k"]) ++ [TName "y"])
        (e_num (z_of_nat 1)).
Proof. intros var_of Hinj. evaluates Hinj ["k"; "b"; "y"]. Qed.

(* A function of the block wins over one of an enclosing block above its first
   function too.
   `b = program() do 1 done
    outer = program() do x = b()  b = program() do 2 done  x done
    outer()` *)
Example later_function_over_outer_from_the_top :
  gives (bind "b" (thunk [TNum 1]) ++
         bind "outer" (thunk (bind "x" (call "b") ++ bind "b" (thunk [TNum 2]) ++
                              [TName "x"])) ++
         call "outer")
        (e_num (z_of_nat 2)).
Proof. intros var_of Hinj. evaluates Hinj ["b"; "outer"; "x"]. Qed.

(* A value above a function of its name is read until then, and the function
   above the value.
   `p = x()  x = 1  q = x  x = program() do 2 done  {a: p + q, b: x()}` *)
Example value_between_uses_of_a_function :
  gives (bind "p" (call "x") ++ bind "x" [TNum 1] ++ bind "q" [TName "x"] ++
         bind "x" (thunk [TNum 2]) ++
         pair "a" [TName "p"; TSym "+"; TName "q"] "b" (call "x"))
        (two 3 2).
Proof. intros var_of Hinj. evaluates Hinj ["p"; "x"; "q"]. Qed.

(* A name two functions take: each use reads the latest definition above it.
   `f = program() do 1 done  p = f()  f = program() do 2 done  {a: p, b: f()}` *)
Example redefined_function :
  gives (bind "f" (thunk [TNum 1]) ++ bind "p" (call "f") ++
         bind "f" (thunk [TNum 2]) ++ pair "a" [TName "p"] "b" (call "f"))
        (two 1 2).
Proof. intros var_of Hinj. evaluates Hinj ["f"; "p"]. Qed.

(* A call to a function written below a value, both functions reading an
   earlier one.
   `x = 1  a = program() do x + b() done  y = 0  b = program() do x done  a()` *)
Example forward_call_across_a_value :
  gives (bind "x" [TNum 1] ++
         bind "a" (thunk ([TName "x"; TSym "+"] ++ call "b")) ++
         bind "y" [TNum 0] ++ bind "b" (thunk [TName "x"]) ++ call "a")
        (e_num (z_of_nat 2)).
Proof. intros var_of Hinj. evaluates Hinj ["x"; "a"; "y"; "b"]. Qed.

(* `ping = program() do pong() done  1;  pong = program() do 2 done  ping()` *)
Example statement_between_functions :
  gives (bind "ping" (thunk (call "pong")) ++ stmt [TNum 1] ++
         bind "pong" (thunk [TNum 2]) ++ call "ping")
        (e_num (z_of_nat 2)).
Proof. intros var_of Hinj. evaluates Hinj ["ping"; "pong"]. Qed.

(* A later function of the block wins over one of an enclosing block.
   `pong = program() do 1 done
    outer = program() do
      ping = program() do pong() done  0;  pong = program() do 2 done  ping()
    done
    outer()` *)
Example later_function_over_outer :
  gives (bind "pong" (thunk [TNum 1]) ++
         bind "outer" (thunk (bind "ping" (thunk (call "pong")) ++ stmt [TNum 0] ++
                              bind "pong" (thunk [TNum 2]) ++ call "ping")) ++
         call "outer")
        (e_num (z_of_nat 2)).
Proof. intros var_of Hinj. evaluates Hinj ["pong"; "outer"; "ping"]. Qed.

(* A function of the block wins over the prelude's of its name. The source
   passes lists, which the calculus lacks; the numbers here stand for them.
   `show = program(xs) do sum(xs) done  0;  sum = program(xs) do 100 done
    {a: show(1), b: sum(1)}` *)
Example later_function_over_prelude :
  gives (bind "show" (program1 "xs" (call1 "sum" [TName "xs"])) ++ stmt [TNum 0] ++
         bind "sum" (program1 "xs" [TNum 100]) ++
         pair "a" (call1 "show" [TNum 1]) "b" (call1 "sum" [TNum 1]))
        (two 100 100).
Proof. intros var_of Hinj. evaluates Hinj ["show"; "xs"; "sum"]. Qed.

(* A caller after a statement reads the definition above it.
   `g = program() do 1 done  0;  h = program() do g() done
    g = program() do 2 done  h()` *)
Example caller_between_definitions :
  gives (bind "g" (thunk [TNum 1]) ++ stmt [TNum 0] ++ bind "h" (thunk (call "g")) ++
         bind "g" (thunk [TNum 2]) ++ call "h")
        (e_num (z_of_nat 1)).
Proof. intros var_of Hinj. evaluates Hinj ["g"; "h"]. Qed.

(* ---- programs the checker refuses ---- *)

Lemma stuck_adding_to_a_function : forall b n c,
  stuck (e_let (e_bin (e_abs b) bop_add (e_num n)) c).
Proof.
  intros b n c.
  assert (Hop : forall e', ~ step (e_bin (e_abs b) bop_add (e_num n)) e').
  { intros e' S. inversion S; subst;
      repeat match goal with
      | S : @hstep _ (e_abs _) _ |- _ => inversion S
      | S : @hstep _ (e_num _) _ |- _ => inversion S
      | B : bin_step _ _ _ _ |- _ => inversion B; subst; clear B
      | F : fl_pair _ _ |- _ => inversion F; clear F
      end; discriminate. }
  split; [ | split ].
  - intros H. inversion H.
  - intros e' H. inversion H; subst.
    + match goal with V : value _ |- _ => inversion V end.
    + match goal with S : hstep (e_bin _ _ _) _ |- _ => exact (Hop _ S) end.
  - intros k H. inversion H; subst.
    match goal with T : htraps (e_bin _ _ _) _ |- _ => inversion T; subst end;
      repeat match goal with
      | T : htraps (e_abs _) _ |- _ => inversion T
      | T : htraps (e_num _) _ |- _ => inversion T
      | B : bin_trap _ _ _ _ |- _ => inversion B; subst; clear B
      end; discriminate.
Qed.

(* Above every definition of [x] in its block, [x] is the block's function, which
   the checker refuses to add to. The term adds 1 to a function and is stuck.
   `a = program() do x + 1 done  r = a()  x = program() do 2 done
    {p: r, q: x()}` *)
Example adding_to_a_later_function : forall var_of, injective var_of ->
  exists t e e',
    parse_fuel 200
      (bind "a" (thunk [TName "x"; TSym "+"; TNum 1]) ++
       bind "r" (call "a") ++ bind "x" (thunk [TNum 2]) ++
       pair "p" [TName "r"] "q" (call "x")) = Some (Ok [t] []) /\
    Den_goat var_of [] (fun _ => false) t e /\ multistep e e' /\ stuck e'.
Proof.
  intros var_of Hinj.
  eexists _, _, _. split; [ lazy; reflexivity | split;
    [ eexists [], _, _; split; [ reflexivity | split; [ apply Forall_nil | split;
      [ den | reflexivity ] ] ] | ] ].
  apart_all Hinj ["x"; "a"; "r"]. compute_blocks. unmark.
  split; [ apply (iterate_to 100); vm_compute; reflexivity | ].
  apply stuck_adding_to_a_function.
Qed.

(* [f] is called before [m], which the function it calls reads, is bound. The
   checker refuses the call; the term is left with [m] free.
   `f = program() do g() done  x = f()  m = 5  g = program() do m done  x` *)
Example call_before_a_read_value : forall var_of, injective var_of ->
  exists t e,
    parse_fuel 200
      (bind "f" (thunk (call "g")) ++ bind "x" (call "f") ++ bind "m" [TNum 5] ++
       bind "g" (thunk [TName "m"]) ++ [TName "x"]) = Some (Ok [t] []) /\
    Den_goat var_of [] (fun _ => false) t e /\ var_of "m" `in` fv_exp e.
Proof.
  intros var_of Hinj.
  eexists _, _. split; [ lazy; reflexivity | split;
    [ eexists [], _, _; split; [ reflexivity | split; [ apply Forall_nil | split;
      [ den | reflexivity ] ] ] | ] ].
  apart_all Hinj ["f"; "x"; "m"; "g"]. compute_blocks. unmark. simpl. fsetdec.
Qed.
