(* How a printed block reads (Syntax/Denotation/Blocks.v). The printer names a
   binder for its depth and prints it before anything that uses it, so a printed
   block names nothing ahead and nothing twice, and reads top to bottom. A [let]
   and a recursive group each extend such a reading at the front. *)

From Stdlib Require Import String List Arith Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Printer.Printer.
Require Import Goat.Syntax.Printer.Instantiate.
Require Import Goat.Syntax.Printer.Arm.
Open Scope string_scope.
Open Scope list_scope.

Section Reads.

  Context {TT : TagTable} {HS : HostSig}.
  Variable var_of : string -> termvar.
  Variable tbl : list string.
  Hypothesis Hdist : names_distinct var_of.

  (* The variables of the binders at depth [D] and below. *)
  Definition Above (D : nat) (y : termvar) : Prop :=
    (exists m, D <= m /\ y = var_of (nm m)) \/
    (exists d i, D <= d /\ y = var_of (gm d i)).

  (* [cs] reads as the block [e], binding only names at depth [P] and below, and
     no function ahead of [e] unless [e] is a group. *)
  Definition Reads (P : nat) (cs : list tree) (e : exp) : Prop :=
    exists ls t,
      (forall fin, Den_blk var_of tbl fin cs ls t) /\
      NoDup (names ls) /\ forward_free ls /\
      (forall x, List.In x (names ls) -> Above P x) /\
      straight ls t = e /\
      (NonRec e -> segment ls = []).

  (* The weaker form a block has behind the host's declarations, which name
     nothing and so need no fresh names (Blocks.v, [seen]). *)
  Definition ReadsOutside (P : nat) (cs : list tree) (e : exp) : Prop :=
    exists ls t,
      (forall fin, Den_blk var_of tbl fin cs ls t) /\ InOrder ls /\
      (forall x, List.In x (names ls) -> Above P x) /\ straight ls t = e.

  Lemma reads_outside : forall P cs e, Reads P cs e -> ReadsOutside P cs e.
  Proof.
    intros P cs e (ls & t & Hblk & Hnd & Hff & Habove & Hs & _). exists ls, t.
    split; [ exact Hblk | ].
    split; [ split; [ exact Hnd | exact Hff ] | auto ].
  Qed.

  Lemma reads_outside_den : forall P cs e, ReadsOutside P cs e -> Den var_of tbl (Node R_expr cs) e.
  Proof.
    intros P cs e (ls & t & Hblk & Hord & _ & Hs).
    apply D_expr. exact (DB_in_order var_of tbl cs ls t e (Hblk e_unit) Hord Hs).
  Qed.

  Lemma reads_den : forall P cs e, Reads P cs e -> Den var_of tbl (Node R_expr cs) e.
  Proof. intros P cs e H. exact (reads_outside_den P cs e (reads_outside P cs e H)). Qed.

  Lemma reads_math : forall P cs e, Den_math var_of tbl cs e -> Reads P cs e.
  Proof.
    intros P cs e H. exists [], e. repeat split.
    - intros fin. apply DK_chain. exact H.
    - constructor.
    - intros x [].
  Qed.

  Lemma above_le : forall D E y, D <= E -> Above E y -> Above D y.
  Proof.
    intros D E y H [(m & Hm & ->) | (d & i & Hd & ->)].
    - left. exists m. split; [ lia | reflexivity ].
    - right. exists d, i. split; [ lia | reflexivity ].
  Qed.

  (* A term instantiated at depth [D] names only binders above depth [D], and
     the host's functions. *)
  Lemma unnamed_inst : forall D y, Above D y ->
    (forall e G k, scoped G (k + D) e -> y `notin` fv_exp (inst_rec var_of G k D e)) /\
    (forall fs G k, scoped_fields G (k + D) fs ->
       y `notin` fv_fields (inst_fields var_of G k D fs)) /\
    (forall ars : arms, forall (w : gdecl) G k, scoped_arms G (k + D) w ars ->
       y `notin` fv_arms (inst_arms var_of G k D ars)).
  Proof.
    intros D y Hy.
    assert (Hnm : forall N, N < D -> y <> var_of (nm N)).
    { intros N HN E. destruct Hdist as (Hn & _ & Hng & _).
      destruct Hy as [(m & Hm & ->) | (d & i & _ & ->)].
      - apply Hn in E. lia.
      - exact (Hng N d i (eq_sym E)). }
    assert (Hgm : forall N l, N < D -> y <> var_of (gm N l)).
    { intros N l HN E. destruct Hdist as (_ & Hg & Hng & _).
      destruct Hy as [(m & _ & ->) | (d & i & Hd & ->)].
      - exact (Hng m N l E).
      - apply Hg in E. lia. }
    apply exp_fields_mutind.
    - intros i G k Hs. destruct Hs as [Hi _]. cbn [inst_rec].
      destruct (Nat.ltb i k) eqn:E; [ cbn [fv_exp]; fsetdec | ].
      apply Nat.ltb_ge in E. cbn [fv_exp].
      pose proof (Hnm (k + D - 1 - i) ltac:(lia)). fsetdec.
    - intros x G k Hs. destruct Hs.
    - intros n G k _. cbn. fsetdec.
    - intros d G k _. cbn. fsetdec.
    - intros G k _. cbn. fsetdec.
    - intros G k _. cbn. fsetdec.
    - intros b IH G k [-> | Hs]; [ cbn; fsetdec | exact (IH G (S k) Hs) ].
    - intros a IHa b IHb G k [Ha [-> | Hb]]; cbn [inst_rec fv_exp];
        [ pose proof (IHa G k Ha); fsetdec
        | pose proof (IHa G k Ha); pose proof (IHb G k Hb); fsetdec ].
    - intros v IHv b IHb G k (Hv & Hb & _). cbn [inst_rec fv_exp].
      pose proof (IHb G (S k) Hb) as Hnb.
      assert (Hnv : y `notin` fv_exp (inst_rec var_of G k D v)).
      { destruct (fvarf_or_not v) as [[h ->] | Hnf].
        - destruct Hv as (T & Hh). destruct Hdist as (_ & _ & _ & Hhost).
          destruct (Hhost _ _ _ Hh) as (_ & Hnk & Hnd). cbn [inst_rec fv_exp].
          assert (y <> h).
          { destruct Hy as [(m & _ & ->) | (d & i & _ & ->)];
              intros E; symmetry in E; [ exact (Hnk _ E) | exact (Hnd _ _ E) ]. }
          fsetdec.
        - destruct v; try exact (IHv G k Hv).
          + exfalso. exact (Hnf _ eq_refl).
          + cbn. fsetdec. }
      fsetdec.
    - intros fs IHfs b IHb G k (_ & Hg & Hb & _). cbn [inst_rec fv_exp].
      pose proof (IHfs _ (S k) (scoped_group_fields _ _ _ _ Hg)).
      pose proof (IHb _ (S k) Hb). fsetdec.
    - intros fs IH G k Hs. exact (IH G k Hs).
    - intros a IH l G k Hs. destruct (bvar_or_not a) as [[i ->] | Hnb].
      + destruct Hs as [Hi _]. cbn [inst_rec].
        destruct (Nat.ltb i k) eqn:E; [ cbn [fv_exp]; fsetdec | ].
        apply Nat.ltb_ge in E.
        destruct (grp_size G (k + D - 1 - i)); cbn [fv_exp].
        * pose proof (Hgm (k + D - 1 - i) l ltac:(lia)). fsetdec.
        * pose proof (Hnm (k + D - 1 - i) ltac:(lia)). fsetdec.
      + rewrite (inst_proj_other var_of G k D a l Hnb). cbn [fv_exp].
        exact (IH G k (scoped_proj_other G (k + D) a l Hnb Hs)).
    - intros G k Hs. destruct Hs.
    - intros q G k _. cbn. fsetdec.
    - intros c IHc a IHa b IHb G k (Hc & Ha & [-> | Hb]); cbn [inst_rec fv_exp];
        pose proof (IHc G k Hc); pose proof (IHa G k Ha);
        [ fsetdec | pose proof (IHb G k Hb); fsetdec ].
    - intros a IHa o b IHb G k [Ha Hb]. cbn [inst_rec fv_exp].
      pose proof (IHa G k Ha). pose proof (IHb G k Hb). fsetdec.
    - intros a IH G k Hs. destruct Hs.
    - intros w tg a IH G k [_ Ha]. cbn [inst_rec fv_exp].
      destruct a; try (destruct Ha; fail).
      + destruct fs as [| i x rest | ]; try (destruct Ha; fail).
        destruct Ha as (_ & Hx & Hr).
        exact (IH G k (conj Hx (scoped_slots_fields _ _ _ _ Hr))).
      + cbn. fsetdec.
    - intros w a IHa ars IHars G k [Ha Hars]. cbn [inst_rec fv_exp].
      pose proof (IHa G k Ha).
      assert (Harms : scoped_arms G (k + D) w ars) by (destruct ars; [ destruct Hars | destruct Hars | exact Hars ]).
      pose proof (IHars w G k Harms). fsetdec.
    - intros a IHa l b IHb G k [Ha Hb]. cbn [inst_rec fv_exp].
      pose proof (IHa G k Ha). pose proof (IHb G k Hb). fsetdec.
    - intros a IH l G k Hs. destruct Hs.
    - intros a IH G k Hs. destruct Hs.
    - intros a IH G k Hs. destruct Hs.
    - intros G k _. cbn. fsetdec.
    - intros l e IHe rest IHr G k [He Hr]. cbn [inst_fields fv_fields].
      pose proof (IHe G k He). pose proof (IHr G k Hr). fsetdec.
    - intros l e IHe rest IHr G k Hs. destruct Hs.
    - intros w G k _. cbn. fsetdec.
    - intros e IH w G k Hs. exact (IH G k Hs).
    - intros tg b IHb ars IHars w G k (_ & Hb & _ & _ & Hr). cbn [inst_arms fv_arms].
      pose proof (IHb G (S k) Hb). pose proof (IHars w G k Hr). fsetdec.
  Qed.

  Lemma fresh_above : forall P ls,
    (forall x, List.In x (names ls) -> Above (S P) x) -> ~ List.In (var_of (nm P)) (names ls).
  Proof.
    intros P ls Habove Hin. destruct Hdist as (Hn & _ & Hng & _).
    destruct (Habove _ Hin) as [(m & Hm & E) | (k & i & _ & E)].
    - apply Hn in E. lia.
    - exact (Hng _ _ _ E).
  Qed.

  Lemma reads_let : forall P d v cs e,
    Reads (S P) cs e ->
    Den_decl var_of tbl d (nm P) v ->
    is_fn_decl d = false ->
    (forall y, Above P y -> y `notin` fv_exp v) ->
    Reads P (d :: cs) (e_let v (close_exp (var_of (nm P)) e)).
  Proof.
    intros P d v cs e (ls & t & Hblk & Hnd & Hff & Habove & Hs & _) Hd Hfn Hv.
    set (x := var_of (nm P)).
    assert (Hx : Above P x) by (left; exists P; split; [ lia | reflexivity ]).
    pose proof (fresh_above P ls Habove) as Hfresh. fold x in Hfresh.
    assert (Hl : link_of d x v = L_val x v \/ link_of d x v = L_host x v).
    { unfold link_of. rewrite Hfn. destruct (is_host_decl d); auto. }
    exists (link_of d x v :: ls), t.
    split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
    - intros fin. eapply DK_decl; [ exact Hd | exact (Hblk _) ].
    - destruct Hl as [-> | ->]; constructor; assumption.
    - split; [ | exact Hff ].
      intros y Hy.
      assert (Hy' : Above P y).
      { assert (List.In y (x :: names ls)) as [<- | Hin]
          by (destruct Hl as [E | E]; rewrite E in Hy; exact Hy);
          [ exact Hx | exact (above_le P (S P) y ltac:(lia) (Habove y Hin)) ]. }
      destruct Hl as [-> | ->]; [ exact (Hv y Hy') | cbn; fsetdec ].
    - intros y Hy.
      assert (List.In y (x :: names ls)) as [<- | Hin]
        by (destruct Hl as [E | E]; rewrite E in Hy; exact Hy);
        [ exact Hx | exact (above_le P (S P) y ltac:(lia) (Habove y Hin)) ].
    - rewrite <- Hs. destruct Hl as [-> | ->]; reflexivity.
    - destruct Hl as [-> | ->]; reflexivity.
  Qed.

  Lemma reads_outside_let : forall P d v cs e,
    ReadsOutside (S P) cs e ->
    Den_decl var_of tbl d (nm P) v ->
    is_host_decl d = true ->
    ReadsOutside P (d :: cs) (e_let v (close_exp (var_of (nm P)) e)).
  Proof.
    intros P d v cs e (ls & t & Hblk & [Hnd Hff] & Habove & Hs) Hd Hhost.
    set (x := var_of (nm P)).
    assert (Hx : Above P x) by (left; exists P; split; [ lia | reflexivity ]).
    exists (L_host x v :: ls), t. split; [ | split; [ split | split ] ].
    - intros fin. replace (L_host x v) with (link_of d x v)
        by (unfold link_of; rewrite Hhost; reflexivity).
      eapply DK_decl; [ exact Hd | exact (Hblk _) ].
    - constructor; [ exact (fresh_above P ls Habove) | exact Hnd ].
    - split; [ intros y _; cbn; fsetdec | exact Hff ].
    - intros y [<- | Hy]; [ exact Hx | exact (above_le P (S P) y ltac:(lia) (Habove y Hy)) ].
    - rewrite <- Hs. reflexivity.
  Qed.

  (* A group's printed members, from member [i], denote [vs]. *)
  Fixpoint Members (P i : nat) (ds : list tree) (vs : list exp) : Prop :=
    match ds, vs with
    | [], [] => True
    | d :: ds', v :: vs' =>
        Den_decl var_of tbl d (gm P i) v /\ is_fn_decl d = true /\ Members P (S i) ds' vs'
    | _, _ => False
    end.

  Fixpoint member_links (P i : nat) (vs : list exp) : list blk_link :=
    match vs with
    | [] => []
    | v :: vs' => L_fn (var_of (gm P i)) v :: member_links P (S i) vs'
    end.

  Lemma members_blk : forall P ds vs i cs ls t,
    Members P i ds vs -> (forall fin, Den_blk var_of tbl fin cs ls t) ->
    forall fin, Den_blk var_of tbl fin (ds ++ cs) (member_links P i vs ++ ls) t.
  Proof.
    intros P ds. induction ds as [| d ds IH]; intros [| v vs] i cs ls t Hm Hblk fin;
      try (destruct Hm; fail).
    - exact (Hblk fin).
    - destruct Hm as (Hd & Hfn & Hm). cbn [app member_links].
      replace (L_fn (var_of (gm P i)) v) with (link_of d (var_of (gm P i)) v).
      2: { unfold link_of. rewrite Hfn.
           destruct (is_host_decl d) eqn:Eh; [ exfalso | reflexivity ].
           destruct d as [ | [] [| a [| b [| [ | [] ?] ?]]]]; discriminate. }
      eapply DK_decl; [ exact Hd | exact (IH vs (S i) cs ls t Hm Hblk _) ].
  Qed.

  Lemma member_values : forall fs G k D y,
    y `notin` fv_fields (inst_fields var_of G k D fs) ->
    forall v, List.In v (List.map (inst_rec var_of G k D) (fvals fs)) -> y `notin` fv_exp v.
  Proof.
    induction fs as [| l e rest IH | l e rest IH]; intros G k D y H v Hv;
      cbn [inst_fields fv_fields fvals List.map] in *; [ destruct Hv | | ];
      (destruct Hv as [<- | Hv]; [ fsetdec | apply (IH G k D y); [ fsetdec | exact Hv ] ]).
  Qed.

  Lemma member_names : forall P vs i ls,
    names (member_links P i vs ++ ls)
    = List.map var_of (gnames P i (length vs)) ++ names ls.
  Proof.
    intros P vs. induction vs as [| v vs IH]; intros i ls; [ reflexivity | ].
    unfold names in *. cbn [member_links app flat_map defs length gnames List.map].
    rewrite IH. reflexivity.
  Qed.

  Lemma member_segment : forall P vs i ls,
    segment (member_links P i vs ++ ls)
    = List.combine (List.map var_of (gnames P i (length vs))) vs ++ segment ls.
  Proof.
    intros P vs. induction vs as [| v vs IH]; intros i ls; [ reflexivity | ].
    cbn [member_links app segment length gnames List.map List.combine].
    rewrite IH. reflexivity.
  Qed.

  Lemma member_chain : forall P vs i ls t,
    let_chain (member_links P i vs ++ ls) t = let_chain ls t.
  Proof.
    intros P vs. induction vs as [| v vs IH]; intros i ls t; [ reflexivity | exact (IH _ _ _) ].
  Qed.

  Lemma in_gnames : forall P n i x, List.In x (List.map var_of (gnames P i n)) ->
    exists j, i <= j /\ x = var_of (gm P j).
  Proof.
    intros P n. induction n as [| n IH]; intros i x H; [ destruct H | ].
    destruct H as [<- | H]; [ exists i; split; [ lia | reflexivity ] | ].
    destruct (IH _ _ H) as (j & Hj & E). exists j. split; [ lia | exact E ].
  Qed.

  Lemma member_in_order : forall P vs i ls,
    NoDup (names ls) -> forward_free ls ->
    (forall x, List.In x (names ls) -> Above (S P) x) ->
    (forall v, List.In v vs -> forall y, Above (S P) y -> y `notin` fv_exp v) ->
    NoDup (names (member_links P i vs ++ ls)) /\
    forward_free (member_links P i vs ++ ls).
  Proof.
    intros P vs. induction vs as [| v vs IH]; intros i ls Hn Hf Habove Hv; [ split; assumption | ].
    destruct (IH (S i) ls Hn Hf Habove (fun w Hw => Hv w (or_intror Hw))) as [Hnd Hff].
    cbn [member_links app]. split.
    - unfold names. cbn [flat_map defs app]. constructor; [ | exact Hnd ].
      fold (names (member_links P (S i) vs ++ ls)). rewrite member_names.
      intros Hin. destruct Hdist as (_ & Hg & Hng & _).
      apply in_app_or in Hin as [Hin | Hin].
      + destruct (in_gnames _ _ _ _ Hin) as (j & Hj & E). apply Hg in E as [_ E]. lia.
      + destruct (Habove _ Hin) as [(m & _ & E) | (d & j & Hd & E)].
        * exact (Hng _ _ _ (eq_sym E)).
        * apply Hg in E as [E _]. lia.
    - split; [ | exact Hff ]. intros y Hy. apply (Hv v (or_introl eq_refl)).
      cbn [is_fn] in Hy. apply Habove.
      clear - Hy. induction vs as [| w ws IH] in i, Hy |- *; [ exact (names_past_run _ _ Hy) | ].
      exact (IH (S i) Hy).
  Qed.

  Lemma open_group_combine : forall (xs : list termvar) (vs : list exp) b,
    length xs = length vs -> open_group (List.combine xs vs) b = wrap_group xs vs b.
  Proof.
    intros xs vs b H. unfold open_group.
    assert (E : List.map fst (List.combine xs vs) = xs /\
                List.map snd (List.combine xs vs) = vs).
    { revert vs H. induction xs as [| x xs IH]; intros [| v vs] H; try discriminate H;
        [ split; reflexivity | ].
      injection H as H. destruct (IH vs H) as [E1 E2]. cbn. rewrite E1, E2. auto. }
    destruct E as [-> ->]. reflexivity.
  Qed.

  Lemma reads_group : forall P ds vs cs e,
    Reads (S P) cs e -> NonRec e ->
    Members P 0 ds vs ->
    (forall v, List.In v vs -> forall y, Above (S P) y -> y `notin` fv_exp v) ->
    Reads P (ds ++ cs) (wrap_group (List.map var_of (gnames P 0 (length vs))) vs e).
  Proof.
    intros P ds vs cs e (ls & t & Hblk & Hnd & Hff & Habove & Hs & Hseg) Hnr Hm Hv.
    specialize (Hseg Hnr).
    destruct (member_in_order P vs 0 ls Hnd Hff Habove Hv) as [Hnd' Hff'].
    exists (member_links P 0 vs ++ ls), t.
    split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
    - exact (members_blk P ds vs 0 cs ls t Hm Hblk).
    - exact Hnd'.
    - exact Hff'.
    - intros x Hx. rewrite member_names in Hx. apply in_app_or in Hx as [Hx | Hx].
      + destruct (in_gnames _ _ _ _ Hx) as (j & _ & ->). right. exists P, j. auto.
      + exact (above_le P (S P) x ltac:(lia) (Habove x Hx)).
    - unfold straight in *. rewrite member_segment, member_chain, Hseg, app_nil_r.
      rewrite Hseg in Hs. change (let_chain ls t = e) in Hs. rewrite Hs.
      apply open_group_combine. rewrite length_map, gnames_length. reflexivity.
    - intros Hw. destruct vs as [| v vs]; [ | destruct Hw ].
      cbn. exact Hseg.
  Qed.

End Reads.
