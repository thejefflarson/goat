(* What a block's links mean together (ADR 0003): which definition each name is,
   and where each group of functions opens. [assemble] answers both for any
   block; [assemble_in_order] says that when nothing is named ahead of a value or
   defined twice, the answer is the block read top to bottom. *)

From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Soundness.Meta.
Require Import Goat.Syntax.Denotation.Closing.

(* A link of a block: a value binding, a function binding, or a statement. *)
Inductive blk_link : Set :=
  | L_val (x : termvar) (v : exp)
  | L_fn (x : termvar) (v : exp)
  | L_run (e : exp).

Definition decl_link (fn : bool) (x : termvar) (v : exp) : blk_link :=
  if fn then L_fn x v else L_val x v.

Definition term (l : blk_link) : exp :=
  match l with L_val _ v | L_fn _ v => v | L_run e => e end.

Definition defs (l : blk_link) : list termvar :=
  match l with L_val x _ | L_fn x _ => [x] | L_run _ => [] end.

Definition names (ls : list blk_link) : list termvar := flat_map defs ls.

Definition is_fn (l : blk_link) : bool := match l with L_fn _ _ => true | _ => false end.
Definition is_val (l : blk_link) : bool := match l with L_val _ _ => true | _ => false end.

Definition binds (x : termvar) (l : blk_link) : bool :=
  existsb (fun y => if y == x then true else false) (defs l).

Fixpoint find_first (f : blk_link -> bool) (ls : list blk_link) : option nat :=
  match ls with
  | [] => None
  | l :: r => if f l then Some 0 else option_map S (find_first f r)
  end.

Fixpoint find_last (f : blk_link -> bool) (ls : list blk_link) : option nat :=
  match ls with
  | [] => None
  | l :: r => match find_last f r with
              | Some j => Some (S j)
              | None => if f l then Some 0 else None
              end
  end.

(* A function's group, as the denotation of one block: the names and values. *)
Definition open_group (fs : list (termvar * exp)) (b : exp) : exp :=
  wrap_group (List.map fst fs) (List.map snd fs) b.

Fixpoint fresh_vars (a : atoms) (n : nat) : list termvar :=
  match n with
  | 0 => []
  | S n' => let (x, _) := atom_fresh a in x :: fresh_vars (add x a) n'
  end.

(* ---- which definition a name is, and where each group opens ---- *)

(* A position is an index into the links; [length ls] is the block's result. *)
Section Resolve.

  Variable ls : list blk_link.
  Variable t : exp.

  Definition fn_at (i : nat) : bool :=
    match nth_error ls i with Some l => is_fn l | None => false end.

  Definition term_at (i : nat) : exp :=
    match nth_error ls i with Some l => term l | None => t end.

  (* The definition [x] names at position [i]: the last one above it, or its own
     for a function. From the block's first function on, the first function
     named [x] also reaches back over any value above that first function. *)
  Definition definition_at (i : nat) (x : termvar) : option nat :=
    let here := find_last (binds x) (firstn (if fn_at i then S i else i) ls) in
    match find_first (fun l => is_fn l && binds x l) ls, find_first is_fn ls with
    | Some m, Some p =>
        if (p <=? i) && match here with Some j => j <? p | None => true end
        then Some m else here
    | _, _ => here
    end.

  (* The functions position [i] names. *)
  Definition calls (i : nat) : list nat :=
    filter fn_at
      (flat_map (fun x => if mentions x (term_at i)
                          then match definition_at i x with Some j => [j] | None => [] end
                          else [])
                (names ls)).

  Fixpoint closure (fuel : nat) (found : list nat) : list nat :=
    match fuel with
    | 0 => found
    | S fuel' => closure fuel' (nodup Nat.eq_dec (found ++ flat_map calls found))
    end.

  (* The functions position [i] may run, through calls. *)
  Definition reach (i : nat) : list nat := closure (length ls) (calls i).

  Definition vals_before (i : nat) : nat := length (filter is_val (firstn i ls)).

  (* The statements and values that may run function [d]. *)
  Definition users (d : nat) : list nat :=
    filter (fun i => negb (fn_at i) && existsb (Nat.eqb d) (reach i))
           (seq 0 (length ls)).

  (* The number of values above the group of function [d]: enough to be below
     every value written above [d] or above a function [d] calls, but no more
     than are above the first statement or value that may run [d]. *)
  Definition group_level (d : nat) : nat :=
    fold_right Nat.min
      (fold_right Nat.max 0 (List.map vals_before (closure (length ls) [d])))
      (List.map vals_before (users d)).

  (* ---- one variable for each definition ---- *)

  (* A value above the block's functions. No group opens around it, so a name
     it takes from outside the block cannot be captured. *)
  Definition leading (i : nat) : bool :=
    match nth_error ls i with
    | Some l => is_val l && negb (existsb is_fn (firstn i ls))
    | None => false
    end.

  (* [x] is named where no definition in the block reaches and a group or a
     value of that name could capture it: it means something outside there. *)
  Definition unbound (x : termvar) : bool :=
    existsb (fun i => mentions x (term_at i)
                      && match definition_at i x with None => true | Some _ => false end
                      && negb (leading i))
            (seq 0 (S (length ls))).

  Definition plain_name (x : termvar) : bool :=
    (length (filter (binds x) ls) <=? 1) && negb (unbound x).

  Definition used : atoms :=
    fold_right (fun i a => fv_exp (term_at i) `union` a)
      (atoms_of (names ls)) (seq 0 (S (length ls))).

  (* A definition keeps its name's variable when the name has one meaning in the
     whole block, and otherwise takes a fresh one. *)
  Definition symbol (j : nat) (x : termvar) : termvar :=
    if plain_name x then x else nth j (fresh_vars used (length ls)) x.

  Definition rename (x s : termvar) (e : exp) : exp :=
    if x == s then e else open_exp_wrt_exp (close_exp x e) (e_fvar_f s).

  (* The term at position [i], with each name replaced by the variable of the
     definition it names. *)
  Definition renamed (i : nat) : exp :=
    fold_left (fun e x => match definition_at i x with
                          | Some j => rename x (symbol j x) e
                          | None => e
                          end)
      (names ls) (term_at i).

  (* ---- placing the groups ---- *)

  Inductive brow : Set :=
    | B_val (s : termvar) (v : exp)
    | B_fn (lvl : nat) (s : termvar) (v : exp)
    | B_run (e : exp).

  Definition brow_at (i : nat) (l : blk_link) : brow :=
    match l with
    | L_val x _ => B_val (symbol i x) (renamed i)
    | L_fn x _ => B_fn (group_level i) (symbol i x) (renamed i)
    | L_run _ => B_run (renamed i)
    end.

  Fixpoint rows_from (i : nat) (suffix : list blk_link) : list brow :=
    match suffix with
    | [] => []
    | l :: r => brow_at i l :: rows_from (S i) r
    end.

End Resolve.

Definition group (k : nat) (rows : list brow) : list (termvar * exp) :=
  flat_map (fun r => match r with
                     | B_fn j s v => if j =? k then [(s, v)] else []
                     | _ => []
                     end) rows.

(* The statements and values in order, each value followed by the group of the
   functions whose level it completes. [k] counts the values passed. *)
Fixpoint walk (all : list brow) (k : nat) (rows : list brow) (t : exp) : exp :=
  match rows with
  | [] => t
  | B_fn _ _ _ :: r => walk all k r t
  | B_run e :: r => e_let e (walk all k r t)
  | B_val s v :: r =>
      e_let v (close_exp s (open_group (group (S k) all) (walk all (S k) r t)))
  end.

Definition place (rows : list brow) (t : exp) : exp :=
  open_group (group 0 rows) (walk rows 0 rows t).

Definition assemble (ls : list blk_link) (t : exp) : exp :=
  place (rows_from ls t 0 ls) (renamed ls t (length ls)).

(* ---- local closure ---- *)

Lemma lc_rename : forall x s e, lc e -> lc (rename x s e).
Proof.
  intros x s e H. unfold rename. destruct (x == s); [ exact H | ].
  exact (proj1 open_lc_at_mut _ 0 s (proj1 lc_close_mut e 0 x H)).
Qed.

Lemma lc_renamed : forall ls t i,
  Forall (fun l => lc (term l)) ls -> lc t -> lc (renamed ls t i).
Proof.
  intros ls t i Hls Ht. unfold renamed.
  assert (H : lc (term_at ls t i)).
  { unfold term_at. destruct (nth_error ls i) as [l | ] eqn:E; [ | exact Ht ].
    rewrite Forall_forall in Hls. exact (Hls l (nth_error_In _ _ E)). }
  revert H. generalize (term_at ls t i). induction (names ls) as [| x xs IH]; intros e He.
  - exact He.
  - simpl. apply IH. destruct (definition_at ls i x); [ apply lc_rename; exact He | exact He ].
Qed.

Definition brow_lc (r : brow) : Prop :=
  match r with B_val _ v | B_fn _ _ v => lc v | B_run e => lc e end.

Lemma lc_open_group : forall fs b,
  lc b -> Forall (fun p => lc (snd p)) fs -> lc (open_group fs b).
Proof.
  intros fs b Hb Hfs. apply lc_wrap_group; [ exact Hb | ].
  induction Hfs; simpl; constructor; assumption.
Qed.

Lemma lc_group : forall k rows,
  Forall brow_lc rows -> Forall (fun p => lc (snd p)) (group k rows).
Proof.
  intros k rows H. induction H as [| r rows Hr _ IH]; [ constructor | ].
  unfold group. cbn [flat_map]. apply Forall_app. split; [ | exact IH ].
  destruct r as [s v | j s v | e]; try constructor.
  destruct (j =? k); constructor; [ exact Hr | constructor ].
Qed.

Lemma lc_walk : forall all, Forall brow_lc all ->
  forall rows k t, Forall brow_lc rows -> lc t -> lc (walk all k rows t).
Proof.
  intros all Hall rows k t Hrows Ht. revert k.
  induction Hrows as [| r rows Hr _ IH]; intros k; [ exact Ht | ].
  destruct r as [s v | j s v | e]; cbn [walk brow_lc] in *.
  - split; [ exact Hr | ].
    apply (proj1 lc_close_mut). apply lc_open_group; [ apply IH | apply lc_group; exact Hall ].
  - apply IH.
  - split; [ exact Hr | exact (lc_at_mono _ 0 1 (Nat.le_0_l 1) (IH k)) ].
Qed.

Lemma lc_assemble : forall ls t,
  Forall (fun l => lc (term l)) ls -> lc t -> lc (assemble ls t).
Proof.
  intros ls t Hls Ht. unfold assemble, place.
  assert (Hrows : forall suffix i, Forall brow_lc (rows_from ls t i suffix)).
  { induction suffix as [| l r IH]; intros i; constructor; [ | apply IH ].
    destruct l; exact (lc_renamed ls t i Hls Ht). }
  apply lc_open_group; [ | apply lc_group; apply Hrows ].
  apply lc_walk; [ apply Hrows | apply Hrows | exact (lc_renamed ls t _ Hls Ht) ].
Qed.

(* ---- a block read top to bottom ---- *)

(* The functions up to the next value. *)
Fixpoint segment (ls : list blk_link) : list (termvar * exp) :=
  match ls with
  | L_fn x v :: r => (x, v) :: segment r
  | L_run _ :: r => segment r
  | _ => []
  end.

Fixpoint let_chain (ls : list blk_link) (t : exp) : exp :=
  match ls with
  | [] => t
  | L_fn _ _ :: r => let_chain r t
  | L_run e :: r => e_let e (let_chain r t)
  | L_val x v :: r => e_let v (close_exp x (open_group (segment r) (let_chain r t)))
  end.

Definition straight (ls : list blk_link) (t : exp) : exp :=
  open_group (segment ls) (let_chain ls t).

(* The names bound from the next value on. *)
Fixpoint past_run (ls : list blk_link) : list termvar :=
  match ls with
  | [] => []
  | L_val x _ :: r => x :: names r
  | _ :: r => past_run r
  end.

Definition unnamed (v : exp) (ys : list termvar) : Prop :=
  forall y, List.In y ys -> y `notin` fv_exp v.

(* A function names nothing bound at or after the next value; a value or a
   statement names nothing bound from itself on. A value above every function
   ([fns] is false there) is exempt: nothing later can capture its names. *)
Fixpoint forward_free (fns : bool) (ls : list blk_link) : Prop :=
  match ls with
  | [] => True
  | l :: r =>
      (fns || negb (is_val l) = true ->
       unnamed (term l) (if is_fn l then past_run r else names (l :: r)))
      /\ forward_free (fns || is_fn l) r
  end.

Definition InOrder (ls : list blk_link) : Prop := NoDup (names ls) /\ forward_free false ls.

Lemma forward_free_weaken : forall ls b, forward_free true ls -> forward_free b ls.
Proof.
  induction ls as [| l r IH]; intros b H; [ exact I | ].
  destruct H as [H1 H2]. split; [ intros _; exact (H1 eq_refl) | exact (IH _ H2) ].
Qed.

Lemma mentions_in : forall x e, mentions x e = true -> x `in` fv_exp e.
Proof. intros x e H. exact (AtomSetImpl.mem_2 H). Qed.

Lemma binds_in : forall x l, binds x l = true <-> List.In x (defs l).
Proof.
  intros x l. unfold binds. rewrite existsb_exists. split.
  - intros (y & Hy & E). destruct (y == x) as [-> | ]; [ exact Hy | discriminate E ].
  - intros H. exists x. split; [ exact H | destruct (x == x); [ reflexivity | contradiction ] ].
Qed.

Lemma names_past_run : forall ls y, List.In y (past_run ls) -> List.In y (names ls).
Proof.
  induction ls as [| l r IH]; intros y H; [ exact H | ].
  destruct l; unfold names in *; cbn [past_run flat_map defs app] in *.
  - exact H.
  - right. exact (IH y H).
  - exact (IH y H).
Qed.

Lemma find_last_some : forall f ls j,
  find_last f ls = Some j -> exists l, nth_error ls j = Some l /\ f l = true.
Proof.
  intros f ls. induction ls as [| a r IH]; intros j H; [ discriminate H | ].
  cbn [find_last] in H. destruct (find_last f r) as [j' | ].
  - injection H as <-. exact (IH j' eq_refl).
  - destruct (f a) eqn:E; [ | discriminate H ]. injection H as <-. exists a. auto.
Qed.

Lemma find_first_some : forall f ls j,
  find_first f ls = Some j -> exists l, nth_error ls j = Some l /\ f l = true.
Proof.
  intros f ls. induction ls as [| a r IH]; intros j H; [ discriminate H | ].
  cbn [find_first] in H. destruct (f a) eqn:E.
  - injection H as <-. exists a. auto.
  - destruct (find_first f r) as [j' | ]; [ | discriminate H ].
    injection H as <-. exact (IH j' eq_refl).
Qed.

Lemma find_last_found : forall f ls j l,
  nth_error ls j = Some l -> f l = true -> find_last f ls <> None.
Proof.
  intros f ls. induction ls as [| a r IH]; intros [| j] l Hj Hf; try discriminate Hj;
    cbn [find_last]; destruct (find_last f r) eqn:E; try discriminate.
  - injection Hj as ->. rewrite Hf. discriminate.
  - exfalso. exact (IH j l Hj Hf eq_refl).
Qed.

Lemma find_first_found : forall f ls j l,
  nth_error ls j = Some l -> f l = true -> exists m, find_first f ls = Some m /\ m <= j.
Proof.
  intros f ls. induction ls as [| a r IH]; intros [| j] l Hj Hf; try discriminate Hj;
    cbn [find_first].
  - injection Hj as ->. rewrite Hf. exists 0. split; [ reflexivity | lia ].
  - destruct (f a); [ exists 0; split; [ reflexivity | lia ] | ].
    destruct (IH j l Hj Hf) as (m & -> & Hm). exists (S m). split; [ reflexivity | lia ].
Qed.

Lemma nth_error_firstn_some : forall (ls : list blk_link) n j l,
  nth_error (firstn n ls) j = Some l -> j < n /\ nth_error ls j = Some l.
Proof.
  intros ls n j l H. rewrite nth_error_firstn in H.
  destruct (j <? n) eqn:E; [ | discriminate H ]. apply Nat.ltb_lt in E. auto.
Qed.

Lemma nth_error_firstn_lt : forall (ls : list blk_link) n j l,
  j < n -> nth_error ls j = Some l -> nth_error (firstn n ls) j = Some l.
Proof.
  intros ls n j l H E. rewrite nth_error_firstn. apply Nat.ltb_lt in H. rewrite H. exact E.
Qed.

Section Straight.

  Variable ls : list blk_link.
  Variable t : exp.
  Hypothesis Hord : InOrder ls.

  Lemma one_definition : forall x i j l m,
    nth_error ls i = Some l -> nth_error ls j = Some m ->
    List.In x (defs l) -> List.In x (defs m) -> i = j.
  Proof.
    destruct Hord as [Hnd _]. clear Hord. revert Hnd. generalize ls as ks. clear ls.
    induction ks as [| a r IH]; intros Hnd x i j l m Hi Hj Hl Hm.
    { destruct i; discriminate Hi. }
    unfold names in Hnd. cbn [flat_map] in Hnd.
    assert (Hr : NoDup (names r)) by exact (NoDup_app_remove_l _ _ Hnd).
    assert (Hhead : forall n o, nth_error r n = Some o -> List.In x (defs o) ->
                      List.In x (defs a) -> False).
    { intros n o Hn Ho Ha.
      assert (Hin : List.In x (names r))
        by (apply in_flat_map; exists o; split; [ exact (nth_error_In _ _ Hn) | exact Ho ]).
      destruct a; cbn [defs app] in Ha, Hnd;
        [ destruct Ha as [<- | []] | destruct Ha as [<- | []] | destruct Ha ];
        inversion Hnd; contradiction. }
    destruct i as [| i], j as [| j]; cbn [nth_error] in Hi, Hj.
    - reflexivity.
    - injection Hi as <-. exfalso. exact (Hhead j m Hj Hm Hl).
    - injection Hj as <-. exfalso. exact (Hhead i l Hi Hl Hm).
    - f_equal. exact (IH Hr x i j l m Hi Hj Hl Hm).
  Qed.

  (* What position [i] names is bound above it, or is a function of its own run
     of functions, unless [i] is a value above every function. *)
  Lemma reaches_back : forall i j l d x,
    nth_error ls i = Some l -> nth_error ls j = Some d ->
    leading ls i = false ->
    List.In x (defs d) -> x `in` fv_exp (term l) ->
    j < i \/ (is_fn l = true /\ is_fn d = true /\ vals_before ls j = vals_before ls i).
  Proof.
    intros i j l d x Hi Hj Hlead.
    assert (Hflag : false || existsb is_fn (firstn i ls) || negb (is_val l) = true).
    { unfold leading in Hlead. rewrite Hi in Hlead.
      destruct (is_val l), (existsb is_fn (firstn i ls)); try reflexivity; discriminate Hlead. }
    clear Hlead. revert Hflag Hi Hj.
    destruct Hord as [_ Hf]. clear Hord. revert Hf. generalize false as b.
    generalize ls as ks. clear ls. revert i j l d x.
    intros i j l d x ks. revert i j.
    induction ks as [| a r IH]; intros i j b Hf Hflag Hi Hj Hd Hx.
    { destruct i; discriminate Hi. }
    destruct Hf as [Ha Hr]. destruct i as [| i]; cbn [nth_error] in Hi.
    - injection Hi as ->. cbn [firstn existsb] in Hflag. rewrite orb_false_r in Hflag.
      specialize (Ha Hflag). destruct (is_fn l) eqn:El.
      + right. destruct j as [| j]; cbn [nth_error] in Hj.
        { injection Hj as <-. auto. }
        assert (Hback : is_fn d = true /\ vals_before r j = 0).
        { assert (Hlater : ~ List.In x (past_run r)) by (intros Hin; exact (Ha x Hin Hx)).
          clear - Hj Hd Hlater. revert j Hj.
          induction r as [| b r IHr]; intros [| j] Hj; try discriminate Hj;
            cbn [nth_error] in Hj.
          - injection Hj as ->. destruct d; cbn [defs] in Hd.
            + exfalso. apply Hlater. destruct Hd as [<- | []]. left. reflexivity.
            + auto.
            + destruct Hd.
          - destruct b; cbn [past_run] in Hlater.
            + exfalso. apply Hlater. right. apply in_flat_map.
              exists d. split; [ exact (nth_error_In _ _ Hj) | exact Hd ].
            + exact (IHr Hlater j Hj).
            + exact (IHr Hlater j Hj). }
        destruct Hback as [Hfn Hv]. repeat split; [ exact Hfn | ].
        unfold vals_before in *. cbn [firstn filter].
        destruct l; try discriminate El. exact Hv.
      + exfalso. refine (Ha x _ Hx). apply in_flat_map. exists d.
        split; [ exact (nth_error_In _ _ Hj) | exact Hd ].
    - destruct j as [| j]; cbn [nth_error] in Hj; [ left; lia | ].
      assert (Hflag' : (b || is_fn a) || existsb is_fn (firstn i r) || negb (is_val l) = true).
      { cbn [firstn existsb] in Hflag. destruct b, (is_fn a); exact Hflag. }
      destruct (IH i j _ Hr Hflag' Hi Hj Hd Hx) as [H | (H1 & H2 & H3)]; [ left; lia | right ].
      repeat split; [ exact H1 | exact H2 | ].
      unfold vals_before in *. cbn [firstn filter].
      destruct (is_val a); cbn [length]; rewrite H3; reflexivity.
  Qed.

  (* A name the block binds resolves to its one definition wherever it occurs. *)
  Lemma definition_named : forall i j d x,
    i <= length ls -> nth_error ls j = Some d -> List.In x (defs d) ->
    leading ls i = false ->
    x `in` fv_exp (term_at ls t i) -> definition_at ls i x = Some j.
  Proof.
    intros i j d x Hi Hj Hd Hlead Hx.
    assert (Hjlen : j < length ls) by (apply nth_error_Some; rewrite Hj; discriminate).
    assert (Hbinds : binds x d = true) by (apply binds_in; exact Hd).
    assert (Honly : forall n o, nth_error ls n = Some o -> binds x o = true -> n = j).
    { intros n o Hn Ho. apply binds_in in Ho. exact (one_definition x n j o d Hn Hj Ho Hd). }
    assert (Hhere : find_last (binds x) (firstn (if fn_at ls i then S i else i) ls) = Some j
                    \/ (find_last (binds x) (firstn (if fn_at ls i then S i else i) ls) = None
                        /\ fn_at ls i = true /\ is_fn d = true)).
    { set (seen := if fn_at ls i then S i else i).
      destruct (find_last (binds x) (firstn seen ls)) as [n | ] eqn:E.
      - left. destruct (find_last_some _ _ _ E) as (o & Ho & Hb).
        destruct (nth_error_firstn_some _ _ _ _ Ho) as [_ Hn].
        rewrite (Honly n o Hn Hb). reflexivity.
      - right. split; [ reflexivity | ].
        assert (Hnot : ~ j < seen).
        { intros Hlt. exact (find_last_found (binds x) _ j d
            (nth_error_firstn_lt _ _ _ _ Hlt Hj) Hbinds E). }
        unfold seen, fn_at, term_at in *.
        destruct (nth_error ls i) as [l | ] eqn:El.
        + destruct (reaches_back i j l d x El Hj Hlead Hd Hx) as [H | (H1 & H2 & _)].
          * destruct (is_fn l); lia.
          * auto.
        + apply nth_error_None in El. lia. }
    unfold definition_at.
    destruct (find_first (fun l => is_fn l && binds x l) ls) as [m | ] eqn:Em.
    - destruct (find_first_some _ _ _ Em) as (o & Ho & Hb).
      apply andb_prop in Hb as [Hfn Hb].
      assert (m = j) by exact (Honly m o Ho Hb). subst m.
      destruct (find_first_found is_fn ls j o Ho Hfn) as (p & Ep & Hp). rewrite Ep.
      destruct Hhere as [-> | (-> & Hfni & _)].
      + destruct ((p <=? i) && (j <? p)); reflexivity.
      + assert (Hpi : p <= i).
        { unfold fn_at in Hfni. destruct (nth_error ls i) as [l | ] eqn:El; [ | discriminate ].
          destruct (find_first_found is_fn ls i l El Hfni) as (p' & Ep' & Hp').
          rewrite Ep in Ep'. injection Ep' as <-. exact Hp'. }
        apply Nat.leb_le in Hpi. rewrite Hpi. reflexivity.
    - destruct Hhere as [-> | (_ & _ & Hfnd)]; [ reflexivity | exfalso ].
      destruct (find_first_found (fun l => is_fn l && binds x l) ls j d Hj) as (m & E & _).
      { rewrite Hfnd, Hbinds. reflexivity. }
      rewrite Em in E. discriminate E.
  Qed.

  Lemma plain_names : forall x, List.In x (names ls) -> plain_name ls t x = true.
  Proof.
    intros x Hx. apply in_flat_map in Hx as (d & Hd & Hxd).
    apply In_nth_error in Hd as [j Hj].
    assert (Hcount : forall ks, NoDup (names ks) -> length (filter (binds x) ks) <= 1).
    { induction ks as [| a r IH]; intros Hnd; [ cbn; lia | ].
      unfold names in Hnd. cbn [flat_map] in Hnd. cbn [filter].
      pose proof (IH (NoDup_app_remove_l _ _ Hnd)) as Hr.
      destruct (binds x a) eqn:E; [ | exact Hr ].
      assert (Hnone : filter (binds x) r = []).
      { destruct (filter (binds x) r) as [| b bs] eqn:F; [ reflexivity | exfalso ].
        assert (Hb : List.In b (filter (binds x) r)) by (rewrite F; left; reflexivity).
        apply filter_In in Hb as [Hb Eb]. apply binds_in in E, Eb.
        assert (Hin : List.In x (names r)) by (apply in_flat_map; exists b; auto).
        destruct a; cbn [defs app] in E, Hnd;
          [ destruct E as [<- | []] | destruct E as [<- | []] | destruct E ];
          inversion Hnd; contradiction. }
      rewrite Hnone. cbn. lia. }
    unfold plain_name. apply andb_true_intro. split.
    - apply Nat.leb_le. exact (Hcount ls (proj1 Hord)).
    - apply negb_true_iff. apply not_true_is_false. intros H.
      apply existsb_exists in H as (i & Hi & H). apply in_seq in Hi.
      apply andb_prop in H as [H Hl]. apply andb_prop in H as [Hm Hr].
      apply negb_true_iff in Hl.
      rewrite (definition_named i j d x ltac:(lia) Hj Hxd Hl (mentions_in _ _ Hm)) in Hr.
      discriminate Hr.
  Qed.

  Lemma renamed_id : forall i, renamed ls t i = term_at ls t i.
  Proof.
    intros i. unfold renamed.
    assert (H : forall xs, incl xs (names ls) -> forall e,
              fold_left (fun e x => match definition_at ls i x with
                                    | Some j => rename x (symbol ls t j x) e
                                    | None => e
                                    end) xs e = e).
    { induction xs as [| x xs IH]; intros Hincl e; [ reflexivity | ].
      cbn [fold_left].
      replace (match definition_at ls i x with
               | Some j => rename x (symbol ls t j x) e
               | None => e
               end) with e.
      - apply IH. intros y Hy. apply Hincl. right. exact Hy.
      - destruct (definition_at ls i x) as [j | ]; [ | reflexivity ].
        unfold symbol. rewrite (plain_names x (Hincl x (or_introl eq_refl))).
        unfold rename. destruct (x == x); [ reflexivity | contradiction ]. }
    apply H. apply incl_refl.
  Qed.

  Lemma leading_back : forall i j x,
    leading ls i = true -> definition_at ls i x = Some j -> j < i.
  Proof.
    intros i j x Hlead H. unfold leading in Hlead.
    destruct (nth_error ls i) as [l | ] eqn:El; [ | discriminate ].
    apply andb_prop in Hlead as [Hval Hnone]. apply negb_true_iff in Hnone.
    assert (Hfn : fn_at ls i = false).
    { unfold fn_at. rewrite El. destruct l; try discriminate Hval. reflexivity. }
    unfold definition_at in H. rewrite Hfn in H.
    assert (Hlast : find_last (binds x) (firstn i ls) = Some j -> j < i).
    { intros E. destruct (find_last_some _ _ _ E) as (o & Ho & _).
      exact (proj1 (nth_error_firstn_some _ _ _ _ Ho)). }
    destruct (find_first (fun m => is_fn m && binds x m) ls) as [m | ]; [ | exact (Hlast H) ].
    destruct (find_first is_fn ls) as [p | ] eqn:Ep; [ | exact (Hlast H) ].
    assert (Hp : (p <=? i) = false).
    { apply Nat.leb_gt. destruct (find_first_some _ _ _ Ep) as (o & Ho & Hf).
      destruct (Nat.lt_ge_cases i p) as [Hlt | Hge]; [ exact Hlt | exfalso ].
      assert (p <> i).
      { intros ->. rewrite El in Ho. injection Ho as <-.
        destruct l; try discriminate Hval. discriminate Hf. }
      assert (Hin : existsb is_fn (firstn i ls) = true).
      { apply existsb_exists. exists o. split; [ | exact Hf ].
        apply (nth_error_In _ p). apply nth_error_firstn_lt; [ lia | exact Ho ]. }
      rewrite Hnone in Hin. discriminate Hin. }
    rewrite Hp in H. exact (Hlast H).
  Qed.

  Lemma calls_back : forall i d,
    i <= length ls -> List.In d (calls ls t i) -> vals_before ls d <= vals_before ls i.
  Proof.
    intros i d Hi H. unfold calls in H. apply filter_In in H as [H _].
    apply in_flat_map in H as (x & _ & H).
    destruct (mentions x (term_at ls t i)) eqn:Hm; [ | destruct H ].
    destruct (definition_at ls i x) as [j | ] eqn:Hr; [ | destruct H ].
    destruct H as [<- | []].
    assert (Hbind : exists o, nth_error ls j = Some o /\ binds x o = true).
    { unfold definition_at in Hr.
      assert (Hlast : forall n,
                find_last (binds x) (firstn (if fn_at ls i then S i else i) ls) = Some n ->
                exists o, nth_error ls n = Some o /\ binds x o = true).
      { intros n Hn. destruct (find_last_some _ _ _ Hn) as (o & Ho & Hb).
        destruct (nth_error_firstn_some _ _ _ _ Ho) as [_ Ho']. exists o. auto. }
      destruct (find_first (fun l => is_fn l && binds x l) ls) as [m | ] eqn:Em;
        [ | exact (Hlast j Hr) ].
      destruct (find_first is_fn ls) as [p | ]; [ | exact (Hlast j Hr) ].
      destruct ((p <=? i) && _); [ | exact (Hlast j Hr) ].
      injection Hr as <-. destruct (find_first_some _ _ _ Em) as (o & Ho & Hb).
      apply andb_prop in Hb as [_ Hb]. exists o. auto. }
    destruct Hbind as (o & Ho & Hb). apply binds_in in Hb.
    assert (Hmono : forall a b, a <= b -> vals_before ls a <= vals_before ls b).
    { intros a b Hab. unfold vals_before.
      replace (firstn a ls) with (firstn a (firstn b ls))
        by (rewrite firstn_firstn; replace (Nat.min a b) with a by lia; reflexivity).
      rewrite <- (firstn_skipn a (firstn b ls)) at 2.
      rewrite filter_app, length_app. lia. }
    pose proof (mentions_in _ _ Hm) as Hx. unfold term_at in Hx.
    destruct (nth_error ls i) as [l | ] eqn:El.
    - destruct (leading ls i) eqn:Hlead.
      + apply Hmono. apply Nat.lt_le_incl. exact (leading_back i j x Hlead Hr).
      + destruct (reaches_back i j l o x El Ho Hlead Hb Hx) as [H | (_ & _ & H)]; [ | lia ].
        apply Hmono. lia.
    - apply Hmono. apply nth_error_None in El.
      assert (j < length ls) by (apply nth_error_Some; rewrite Ho; discriminate). lia.
  Qed.

  Lemma calls_position : forall i d, List.In d (calls ls t i) -> d < length ls.
  Proof.
    intros i d H. apply filter_In in H as [_ H]. unfold fn_at in H.
    apply nth_error_Some. destruct (nth_error ls d); [ discriminate | discriminate H ].
  Qed.

  Lemma closure_back : forall b fuel found,
    (forall d, List.In d found -> d < length ls /\ vals_before ls d <= b) ->
    forall d, List.In d (closure ls t fuel found) -> d < length ls /\ vals_before ls d <= b.
  Proof.
    intros b fuel. induction fuel as [| fuel IH]; intros found Hfound d Hd;
      [ exact (Hfound d Hd) | ].
    cbn [closure] in Hd. refine (IH _ _ d Hd). intros e He.
    apply nodup_In, in_app_or in He as [He | He]; [ exact (Hfound e He) | ].
    apply in_flat_map in He as (c & Hc & He). destruct (Hfound c Hc) as [Hlen Hb].
    split; [ exact (calls_position c e He) | ].
    pose proof (calls_back c e (Nat.lt_le_incl _ _ Hlen) He). lia.
  Qed.

  Lemma closure_keeps : forall d fuel found,
    List.In d found -> List.In d (closure ls t fuel found).
  Proof.
    intros d fuel. induction fuel as [| fuel IH]; intros found H; [ exact H | ].
    apply IH. apply nodup_In, in_or_app. left. exact H.
  Qed.

  Lemma level_in_place : forall d, d < length ls -> group_level ls t d = vals_before ls d.
  Proof.
    intros d Hd. unfold group_level.
    assert (Hmax : fold_right Nat.max 0 (List.map (vals_before ls) (closure ls t (length ls) [d]))
                   = vals_before ls d).
    { apply Nat.le_antisymm.
      - apply list_max_le. apply Forall_forall. intros n Hn.
        apply in_map_iff in Hn as (e & <- & He).
        refine (proj2 (closure_back (vals_before ls d) _ [d] _ e He)).
        intros c [<- | []]. split; [ exact Hd | lia ].
      - assert (Hin : List.In (vals_before ls d)
                        (List.map (vals_before ls) (closure ls t (length ls) [d])))
          by (apply List.in_map; apply closure_keeps; left; reflexivity).
        revert Hin. generalize (vals_before ls d) as n.
        induction (List.map (vals_before ls) (closure ls t (length ls) [d])) as [| m ms IH];
          intros n []; cbn [fold_right]; [ lia | ].
        pose proof (IH n H). lia. }
    rewrite Hmax.
    assert (Husers : forall n, List.In n (List.map (vals_before ls) (users ls t d)) ->
                       vals_before ls d <= n).
    { intros n Hn. apply in_map_iff in Hn as (i & <- & Hi).
      apply filter_In in Hi as [Hi H]. apply in_seq in Hi.
      apply andb_prop in H as [_ H]. apply existsb_exists in H as (e & He & E).
      apply Nat.eqb_eq in E. subst e.
      refine (proj2 (closure_back (vals_before ls i) _ (calls ls t i) _ d He)).
      intros c Hc. split; [ exact (calls_position i c Hc) | ].
      exact (calls_back i c ltac:(lia) Hc). }
    revert Husers. generalize (List.map (vals_before ls) (users ls t d)) as ns.
    induction ns as [| n ns IH]; intros H; [ reflexivity | ].
    cbn [fold_right]. rewrite IH by (intros m Hm; apply H; right; exact Hm).
    pose proof (H n (or_introl eq_refl)). lia.
  Qed.

  (* The rows when every definition keeps its name and its place. *)
  Fixpoint placed (k : nat) (suffix : list blk_link) : list brow :=
    match suffix with
    | [] => []
    | L_val x v :: r => B_val x v :: placed (S k) r
    | L_fn x v :: r => B_fn k x v :: placed k r
    | L_run e :: r => B_run e :: placed k r
    end.

  Lemma rows_placed : forall suffix pre, ls = pre ++ suffix ->
    rows_from ls t (length pre) suffix = placed (vals_before ls (length pre)) suffix.
  Proof.
    induction suffix as [| l r IH]; intros pre E; [ reflexivity | ].
    assert (Hl : nth_error ls (length pre) = Some l).
    { rewrite E, nth_error_app2, Nat.sub_diag; [ reflexivity | lia ]. }
    assert (Hnext : vals_before ls (S (length pre))
                    = (if is_val l then 1 else 0) + vals_before ls (length pre)).
    { unfold vals_before. rewrite E.
      replace (S (length pre)) with (length pre + 1) by lia.
      rewrite firstn_app_2.
      rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r.
      rewrite filter_app, length_app. cbn. destruct (is_val l); cbn; lia. }
    assert (Hrest : rows_from ls t (S (length pre)) r
                    = placed (vals_before ls (S (length pre))) r).
    { specialize (IH (pre ++ [l])). rewrite length_app in IH. cbn [length] in IH.
      rewrite Nat.add_1_r in IH. apply IH. rewrite E.
      exact (List.app_assoc pre [l] r). }
    cbn [rows_from]. rewrite Hrest, Hnext.
    assert (Hdef : forall x, List.In x (defs l) -> symbol ls t (length pre) x = x).
    { intros x Hx. unfold symbol.
      assert (Hin : List.In x (names ls))
        by (apply in_flat_map; exists l; split; [ exact (nth_error_In _ _ Hl) | exact Hx ]).
      rewrite (plain_names x Hin). reflexivity. }
    assert (Hterm : renamed ls t (length pre) = term l).
    { rewrite renamed_id. unfold term_at. rewrite Hl. reflexivity. }
    destruct l as [x v | x v | e]; cbn [brow_at placed is_val Nat.add]; rewrite Hterm;
      cbn [term]; [ | | reflexivity ].
    - rewrite (Hdef x (or_introl eq_refl)). reflexivity.
    - rewrite (Hdef x (or_introl eq_refl)), level_in_place; [ reflexivity | ].
      apply nth_error_Some. rewrite Hl. discriminate.
  Qed.

  Lemma group_placed_below : forall suffix k j, j < k -> group j (placed k suffix) = [].
  Proof.
    induction suffix as [| l r IH]; intros k j H; [ reflexivity | ].
    destruct l; unfold group in *; cbn [placed flat_map app].
    - apply IH. lia.
    - assert (E : (k =? j) = false) by (apply Nat.eqb_neq; lia). rewrite E. apply IH. exact H.
    - apply IH. exact H.
  Qed.

  Lemma group_placed : forall suffix k, group k (placed k suffix) = segment suffix.
  Proof.
    induction suffix as [| l r IH]; intros k; [ reflexivity | ].
    destruct l; unfold group in *; cbn [placed flat_map app segment].
    - apply group_placed_below. lia.
    - rewrite Nat.eqb_refl. simpl. f_equal. apply IH.
    - apply IH.
  Qed.

  Lemma walk_placed : forall all suffix k,
    (forall j, k < j -> group j all = group j (placed k suffix)) ->
    walk all k (placed k suffix) t = let_chain suffix t.
  Proof.
    intros all. induction suffix as [| l r IH]; intros k H; [ reflexivity | ].
    destruct l as [x v | x v | e]; cbn [placed walk let_chain].
    - assert (Hr : forall j, k < j -> group j all = group j (placed (S k) r))
        by (intros j Hj; exact (H j Hj)).
      rewrite (IH (S k)) by (intros j Hj; apply Hr; lia).
      rewrite (Hr (S k) (Nat.lt_succ_diag_r k)), group_placed. reflexivity.
    - apply IH. intros j Hj. rewrite (H j Hj). unfold group. cbn [placed flat_map].
      assert (E : (k =? j) = false) by (apply Nat.eqb_neq; lia). rewrite E. reflexivity.
    - f_equal. apply IH. intros j Hj. exact (H j Hj).
  Qed.

  Theorem assemble_straight : assemble ls t = straight ls t.
  Proof.
    unfold assemble, place, straight.
    pose proof (rows_placed ls [] eq_refl) as Hrows. cbn [length] in Hrows.
    change (vals_before ls 0) with 0 in Hrows. rewrite Hrows.
    rewrite renamed_id.
    assert (Htail : term_at ls t (length ls) = t).
    { unfold term_at. rewrite (proj2 (nth_error_None ls (length ls)) (Nat.le_refl _)).
      reflexivity. }
    rewrite Htail, group_placed, walk_placed by reflexivity. reflexivity.
  Qed.

End Straight.

Theorem assemble_in_order : forall ls t, InOrder ls -> assemble ls t = straight ls t.
Proof. intros ls t H. exact (assemble_straight ls t H). Qed.
