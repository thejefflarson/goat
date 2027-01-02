(* Where a [?] can be left in a denoted term (ADR 0051). [bare e] says that a
   mark of [e] is outside every function, where [Tries.untry] has nothing to
   answer it; here such a mark comes only from a [?] that the tree has outside
   every function. The abstractions lowering makes up hide none that a program
   could have accepted: a loop's body holds no [?] outside a function. *)

From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Soundness.Meta.
Require Import Goat.Syntax.Grammar.
Require Import Goat.Syntax.Peg.Peg.
Require Import Goat.Syntax.Precedence.Precedence.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Denotation.Tries.
Require Import Goat.Syntax.Shape.
Open Scope string_scope.
Open Scope list_scope.

(* ---- painting and the term formers keep [bare] ---- *)

Lemma bare_paint_mut : forall kinds,
  (forall e p, bare (paint kinds p e) = bare e) /\
  (forall fs p, bare_fields (paint_fields kinds p fs) = bare_fields fs) /\
  (forall ars p, bare_arms (paint_arms kinds p ars) = bare_arms ars).
Proof.
  intros kinds. apply exp_fields_mutind; intros;
    cbn [paint paint_fields paint_arms bare bare_fields bare_arms];
    try (match goal with |- context [if kinds ?p then _ else _] => destruct (kinds p) end);
    try reflexivity;
    repeat match goal with H : _ |- _ => rewrite H; clear H end;
    reflexivity.
Qed.

Lemma bare_close : forall x e, bare (close_exp x e) = bare e.
Proof. intros x e. exact (proj2 (proj1 (marks_close_mut x) e 0)). Qed.

Lemma bare_bind_group_mut : forall names,
  (forall e k, bare (bind_group_rec k names e) = bare e) /\
  (forall fs k, bare_fields (bind_group_fields k names fs) = bare_fields fs) /\
  (forall ars k, bare_arms (bind_group_arms k names ars) = bare_arms ars).
Proof.
  intros names. apply exp_fields_mutind; intros;
    cbn [bind_group_rec bind_group_fields bind_group_arms bare bare_fields bare_arms];
    try (match goal with |- context [index_in ?y names] => destruct (index_in y names) end);
    try reflexivity;
    repeat match goal with H : _ |- _ => rewrite H; clear H end;
    reflexivity.
Qed.

Lemma bare_bind_group : forall names e, bare (bind_group names e) = bare e.
Proof. intros names e. exact (proj1 (bare_bind_group_mut names) e 0). Qed.

Lemma bare_wrap_group : forall xs gs b, bare (wrap_group xs gs b) = bare b.
Proof.
  intros [| x xs] gs b; [ reflexivity | ].
  cbn [wrap_group bare]. apply bare_bind_group.
Qed.

Lemma bare_curry : forall xs b, xs <> [] -> bare (curry xs b) = false.
Proof. intros [| x xs] b H; [ congruence | reflexivity ]. Qed.

Lemma bare_apps : forall args f,
  bare f = false -> Forall (fun a => bare a = false) args -> bare (apps f args) = false.
Proof.
  induction args as [| a args IH]; intros f Hf Hargs; [ exact Hf | ].
  inversion Hargs as [| ? ? Ha Hrest]; subst.
  apply (IH (e_app f a)); [ cbn [bare]; rewrite Hf, Ha; reflexivity | exact Hrest ].
Qed.

Lemma bare_slot_fields : forall es i,
  Forall (fun a => bare a = false) es -> bare_fields (slot_fields i es) = false.
Proof.
  intros es i H. revert i.
  induction H as [| e es He Hes IH]; intros i; [ reflexivity | ].
  cbn [slot_fields bare_fields]. rewrite He. apply IH.
Qed.

Lemma bare_list_of : forall we tge wl tgl es,
  Forall (fun a => bare a = false) es -> bare (list_of we tge wl tgl es) = false.
Proof.
  intros we tge wl tgl es H. induction H as [| e es He Hes IH]; [ reflexivity | ].
  cbn [list_of bare bare_fields]. rewrite He, IH. reflexivity.
Qed.

Lemma bare_spread_nest : forall fs b,
  bare b = false -> bare_fields fs = false -> bare (spread_nest b fs) = false.
Proof.
  induction fs as [| l e fs IH | l e fs IH]; intros b Hb Hfs; [ exact Hb | | ];
    cbn [bare_fields] in Hfs; apply orb_false_iff in Hfs as [He Hfs];
    cbn [spread_nest]; apply IH; try exact Hfs; cbn [bare]; rewrite Hb, He; reflexivity.
Qed.

Lemma bare_restricts : forall ls b, bare (restricts b ls) = bare b.
Proof.
  induction ls as [| l ls IH]; intros b; [ reflexivity | ].
  exact (IH (e_restrict b l)).
Qed.

Lemma bare_unpack : forall var_of tbl s xs ro body,
  bare (unpack var_of tbl s xs ro body) = bare body.
Proof.
  intros var_of tbl s xs ro body. unfold unpack.
  assert (Hrest : bare (rest_let var_of tbl s xs ro body) = bare body).
  { unfold rest_let. destruct ro as [r |]; [ | reflexivity ].
    cbn [bare]. rewrite bare_restricts, bare_close. reflexivity. }
  rewrite <- Hrest. generalize (rest_let var_of tbl s xs ro body) as tl.
  clear Hrest. intros tl. induction xs as [| x xs IH]; [ reflexivity | ].
  cbn [fold_right bare]. rewrite bare_close. exact IH.
Qed.

Lemma bare_slot_lets : forall var_of s xs i body,
  bare (slot_lets var_of s i xs body) = bare body.
Proof.
  intros var_of s xs. induction xs as [| x xs IH]; intros i body; [ reflexivity | ].
  cbn [slot_lets bare]. rewrite bare_close. apply IH.
Qed.

Definition clean_row (r : exp * exp) : Prop := bare (fst r) = false /\ bare (snd r) = false.

Lemma bare_lit_chain : forall subject rows els,
  bare subject = false -> Forall clean_row rows -> bare els = false ->
  bare (lit_chain subject rows els) = false.
Proof.
  intros subject rows els Hs Hrows Hels.
  induction Hrows as [| r rows [Hl Hb] Hrows IH]; [ exact Hels | ].
  unfold lit_chain in *. cbn [fold_right bare]. rewrite Hs, Hl, Hb. exact IH.
Qed.

Lemma bare_counted : forall s t g i start stop op body,
  bare start = false -> bare stop = false ->
  bare (counted s t g i start stop op body) = false.
Proof.
  intros s t g i start stop op body Hstart Hstop. unfold counted.
  cbn [bare]. rewrite bare_close. cbn [bare].
  rewrite bare_close. cbn [bare]. rewrite bare_bind_group. cbn [bare].
  rewrite Hstart, Hstop. reflexivity.
Qed.

Lemma bare_each_term : forall w tge tgl g r sp tp i xs body,
  bare xs = false -> bare (each_term w tge tgl g r sp tp i xs body) = false.
Proof.
  intros w tge tgl g r sp tp i xs body Hxs. unfold each_term.
  cbn [bare]. rewrite bare_bind_group. exact Hxs.
Qed.

(* ---- list patterns ---- *)

Section ListTree.

  Variable var_of : string -> termvar.

  Definition clean_prog (p : lprog) : Prop := bare (lr_body (lp_row p)) = false.

  Lemma bare_lp_leaf : forall p, clean_prog p -> bare (lp_leaf var_of p) = false.
  Proof.
    intros p Hb. unfold lp_leaf.
    generalize (List.combine (lr_items (lp_row p)) (lp_bound p)
                  ++ match lr_rest (lp_row p) with Some n => [(n, lp_from p)] | None => [] end) as l.
    intros l. induction l as [| [n f] l IH]; [ exact Hb | ].
    cbn [fold_right bare]. rewrite bare_close. exact IH.
  Qed.

  Lemma bare_link_bind : forall sp h t body, bare (link_bind sp h t body) = bare body.
  Proof.
    intros sp h t body. unfold link_bind. rewrite bare_close. cbn [bare].
    rewrite bare_close. cbn [bare]. apply bare_close.
  Qed.

  Lemma bare_tail_arms : forall other,
    (forall o, other = Some o -> bare o = false) -> bare_arms (tail_arms other) = false.
  Proof. intros [o |] H; [ exact (H o eq_refl) | reflexivity ]. Qed.

  Lemma bare_deeper : forall h t live,
    Forall clean_prog live -> Forall clean_prog (flat_map (lp_deeper h t) live).
  Proof.
    intros h t live Hlive. rewrite Forall_forall in *. intros q Hq.
    apply in_flat_map in Hq as (p & Hp & Hq). specialize (Hlive p Hp).
    unfold lp_deeper in Hq. destruct (lp_done p).
    - destruct (has_rest (lr_rest (lp_row p))); simpl in Hq;
        [ destruct Hq as [<- | []]; exact Hlive | destruct Hq ].
    - simpl in Hq. destruct Hq as [<- | []]. exact Hlive.
  Qed.

  Lemma bare_gtree : forall (leaf : lprog -> exp) here w tge tgl other,
    (forall p, clean_prog p -> bare (leaf p) = false) ->
    (forall fs scr live e,
       bare scr = false -> Forall clean_prog live -> here fs scr live = Some e -> bare e = false) ->
    (forall o, other = Some o -> bare o = false) ->
    forall n fs stop scr live e,
    length fs <= n ->
    bare scr = false -> Forall clean_prog live ->
    gtree leaf here w tge tgl other fs stop scr live = Some e -> bare e = false.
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
                   bare eb = false)
      by (intros eb He; destruct (find lp_done live) as [p |] eqn:Hfind; [ | discriminate He ];
          injection He as <-; apply find_some in Hfind as [Hin _];
          rewrite Forall_forall in Hlive; exact (Hleaf p (Hlive p Hin))).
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
                   end = Some lb -> bare lb = false).
    1, 3: intros lb Hl; destruct fs as [| sp [| h [| t fs']]]; try discriminate Hl;
      destruct (gtree leaf here w tge tgl other fs' below (e_fvar_f t)
                  (flat_map (lp_deeper h t) live)) as [body |] eqn:Hbody; [ | discriminate Hl ];
      assert (Elb : lb = link_bind sp h t body) by congruence;
      rewrite Elb, bare_link_bind; cbn [length] in Hlen;
      refine (IH (length fs') _ fs' below (e_fvar_f t) _ body (le_n _) eq_refl
                (bare_deeper h t live Hlive) Hbody); lia.
    all: revert H.
    all: destruct (match find lp_done live with Some p => Some (leaf p) | None => None end)
      as [eb |] eqn:He.
    all: destruct (match fs with
                   | sp :: h :: t :: fs' =>
                       match gtree leaf here w tge tgl other fs' below (e_fvar_f t)
                               (flat_map (lp_deeper h t) live) with
                       | Some body => Some (link_bind sp h t body)
                       | None => None
                       end
                   | _ => None
                   end) as [lb |] eqn:Hl; intros H; try discriminate H;
      injection H as <-; cbn [bare bare_arms]; rewrite ?Hscr;
      rewrite ?(Hempty _ eq_refl), ?(Hlink _ eq_refl), ?(bare_tail_arms other Hother);
      reflexivity.
  Qed.

  Lemma bare_nowhere : forall fs scr live e,
    bare scr = false -> Forall clean_prog live -> nowhere fs scr live = Some e -> bare e = false.
  Proof. intros fs scr live e _ _ H. discriminate H. Qed.

  Lemma bare_lstart : forall rows src,
    Forall (fun r => bare (lr_body r) = false) rows -> Forall clean_prog (lstart rows src).
  Proof.
    intros rows src Hrows. rewrite Forall_forall in *. intros p Hp.
    apply in_map_iff in Hp as ([i r] & <- & Hr). exact (Hrows r (in_combine_r _ _ _ _ Hr)).
  Qed.

  Lemma bare_ltree_or_unit : forall w tge tgl other fs scr rows src,
    bare scr = false -> Forall (fun r => bare (lr_body r) = false) rows ->
    (forall o, other = Some o -> bare o = false) ->
    bare (ltree_or_unit var_of w tge tgl other fs scr rows src) = false.
  Proof.
    intros w tge tgl other fs scr rows src Hscr Hrows Hother. unfold ltree_or_unit, ltree.
    match goal with
    | |- bare (match gtree ?leaf ?here w tge tgl other fs ?stop scr ?live with _ => _ end) = _ =>
        destruct (gtree leaf here w tge tgl other fs stop scr live) as [e |] eqn:H;
          [ | reflexivity ];
        exact (bare_gtree leaf here w tge tgl other bare_lp_leaf bare_nowhere Hother
                 (length fs) fs stop scr live e (le_n _) Hscr (bare_lstart rows src Hrows) H)
    end.
  Qed.

  Lemma bare_reread : forall w tgl cells depth src i r,
    bare (lr_body r) = false -> bare (reread var_of w tgl cells depth src i r) = false.
  Proof.
    intros w tgl cells depth src i r Hr. unfold reread. cbv zeta.
    match goal with
    | |- bare (fold_right _ (lp_leaf var_of ?p) ?l) = _ =>
        assert (Hleaf : bare (lp_leaf var_of p) = false) by (apply bare_lp_leaf; exact Hr);
        generalize dependent (lp_leaf var_of p); intros leaf Hleaf; generalize l
    end.
    intros l. induction l as [| [from [[sp h] t]] l IH]; [ exact Hleaf | ].
    cbn [fold_right bare bare_arms]. rewrite bare_link_bind, IH. reflexivity.
  Qed.

  Lemma bare_number_chain : forall subject bodies n,
    bare subject = false -> Forall (fun b => bare b = false) bodies ->
    bare (number_chain subject n bodies) = false.
  Proof.
    intros subject bodies n Hs Hbodies. revert n.
    induction Hbodies as [| b rest Hb Hrest IH]; intros n; [ reflexivity | ].
    destruct rest as [| c rest]; [ exact Hb | ].
    change (number_chain subject n (b :: c :: rest))
      with (e_ite (e_bin subject bop_eq (e_num (z_of_nat n))) b
              (number_chain subject (S n) (c :: rest))).
    cbn [bare]. rewrite Hs, Hb, IH. reflexivity.
  Qed.

  Lemma bare_dispatch : forall subject order bodies,
    bare subject = false -> Forall (fun b => bare b = false) bodies ->
    bare (dispatch subject order bodies) = false.
  Proof.
    intros subject order bodies Hs Hbodies. unfold dispatch.
    pose proof (bare_number_chain subject bodies 0 Hs Hbodies) as Hall.
    destruct (List.last order None) as [[i |] |]; try exact Hall.
    destruct (List.removelast bodies) as [| body rest] eqn:Hrest; [ exact Hall | ].
    assert (H : Forall (fun b => bare b = false) (body :: rest)).
    { rewrite <- Hrest. clear -Hbodies. induction Hbodies as [| x l Hx Hl IH]; [ constructor | ].
      destruct l as [| y l]; [ constructor | exact (Forall_cons x Hx IH) ]. }
    assert (Hlast : bare (List.last bodies e_unit) = false).
    { clear -Hbodies. induction Hbodies as [| x l Hx Hl IH]; [ reflexivity | ].
      destruct l as [| y l]; [ exact Hx | exact IH ]. }
    change (bare (e_bin subject bop_lt (e_num (z_of_nat (length (body :: rest))))) ||
            bare (number_chain subject 0 (body :: rest)) || bare (List.last bodies e_unit) = false)%bool.
    cbn [bare]. rewrite Hs, (bare_number_chain subject _ 0 Hs H), Hlast. reflexivity.
  Qed.

  Lemma bare_direct_leaf : forall shared p,
    clean_prog p -> bare (direct_leaf var_of shared p) = false.
  Proof.
    intros shared p Hp. unfold direct_leaf.
    destruct (shared (Some (lp_index p))); [ reflexivity | exact (bare_lp_leaf p Hp) ].
  Qed.

  Lemma bare_direct_else : forall shared other,
    (forall o, other = Some o -> bare o = false) ->
    forall o, direct_else shared other = Some o -> bare o = false.
  Proof.
    intros shared other Hother o Ho. destruct other as [o' |]; [ | discriminate Ho ].
    injection Ho as <-. destruct (shared None); [ reflexivity | exact (Hother o' eq_refl) ].
  Qed.

  Lemma bare_lchosen : forall w tge tgl other rows cells src g at_ fs scr live e,
    Forall (fun r => bare (lr_body r) = false) rows -> (forall o, other = Some o -> bare o = false) ->
    bare scr = false -> Forall clean_prog live ->
    lchosen var_of w tge tgl other rows cells src g at_ fs scr live = Some e ->
    bare e = false.
  Proof.
    intros w tge tgl other rows cells src g at_ fs scr live e Hrows Hother Hscr Hlive H.
    unfold lchosen in H.
    match type of H with
    | context [gtree (direct_leaf var_of ?shared) nowhere w tge tgl ?els fs None scr live] =>
        assert (Hdirect : bare match gtree (direct_leaf var_of shared) nowhere w tge tgl els
                                       fs None scr live with
                               | Some e => e
                               | None => e_unit
                               end = false)
          by (destruct (gtree (direct_leaf var_of shared) nowhere w tge tgl els fs None scr live)
                as [direct |] eqn:Hd; [ | reflexivity ];
              exact (bare_gtree (direct_leaf var_of shared) nowhere w tge tgl els
                       (bare_direct_leaf shared) bare_nowhere (bare_direct_else shared other Hother)
                       (length fs) fs None scr live direct (le_n _) Hscr Hlive Hd))
    end.
    match type of H with
    | context [gtree ?leaf nowhere w tge tgl ?els fs None scr live] =>
        match leaf with
        | direct_leaf _ _ => fail 1
        | _ =>
            destruct (gtree leaf nowhere w tge tgl els fs None scr live) as [tree |] eqn:Htree;
              [ | discriminate H ];
            assert (Hbare : bare tree = false)
              by (refine (bare_gtree leaf nowhere w tge tgl els _ bare_nowhere _
                            (length fs) fs None scr live tree (le_n _) Hscr Hlive Htree);
                  [ intros p _; reflexivity
                  | intros o Ho; destruct other; [ injection Ho as <-; reflexivity | discriminate Ho ] ])
        end
    end.
    injection H as <-. cbn [bare]. rewrite Hbare, bare_close. apply bare_dispatch; [ reflexivity | ].
    rewrite Forall_forall. intros b Hb. apply in_map_iff in Hb as (item & <- & _).
    destruct item as [[i |] |]; [ | | exact Hdirect ]; cbn [leaf_term].
    - destruct (nth_error rows i) as [r |] eqn:Hnth; [ | reflexivity ].
      apply bare_reread. rewrite Forall_forall in Hrows. exact (Hrows r (nth_error_In _ _ Hnth)).
    - destruct other as [o |]; [ exact (Hother o eq_refl) | reflexivity ].
  Qed.

  Lemma bare_lbody : forall w tge tgl other fs rows scr src g,
    bare scr = false -> Forall (fun r => bare (lr_body r) = false) rows ->
    (forall o, other = Some o -> bare o = false) ->
    bare (lbody var_of w tge tgl other fs rows scr src g) = false.
  Proof.
    intros w tge tgl other fs rows scr src g Hscr Hrows Hother. unfold lbody.
    destruct (lchoice other fs rows src) as [at_ |];
      [ | apply bare_ltree_or_unit; assumption ].
    match goal with
    | |- bare (match gtree ?leaf ?here w tge tgl other fs ?stop scr ?live with _ => _ end) = _ =>
        destruct (gtree leaf here w tge tgl other fs stop scr live) as [e |] eqn:H;
          [ | reflexivity ];
        refine (bare_gtree leaf here w tge tgl other bare_lp_leaf _ Hother
                  (length fs) fs stop scr live e (le_n _) Hscr (bare_lstart rows src Hrows) H)
    end.
    intros fs' scr' live' e' Hscr' Hlive' H'.
    exact (bare_lchosen _ _ _ _ _ _ _ _ _ _ _ _ _ Hrows Hother Hscr' Hlive' H').
  Qed.

  Lemma bare_lmatch : forall w tge tgl other fs rows scr s g,
    bare scr = false -> Forall (fun r => bare (lr_body r) = false) rows ->
    (forall o, other = Some o -> bare o = false) ->
    bare (lmatch var_of w tge tgl other fs rows scr s g) = false.
  Proof.
    intros w tge tgl other fs rows scr s g Hscr Hrows Hother. unfold lmatch.
    assert (Hdir : forall src, bare (lbody var_of w tge tgl other fs rows scr src g) = false)
      by (intros src; apply bare_lbody; assumption).
    assert (Hlet : bare (e_let scr (close_exp s
              (lbody var_of w tge tgl other fs rows (e_fvar_f s) s g))) = false).
    { cbn [bare]. rewrite Hscr, bare_close.
      apply bare_lbody; [ reflexivity | assumption | assumption ]. }
    destruct scr;
      try (destruct (needs_name rows || chooses_first other fs rows s);
           [ exact Hlet | exact (Hdir s) ]).
    exact (Hdir _).
  Qed.

  Lemma bare_lit_items : forall w tge tgl e es,
    lit_items w tge tgl e = Some es -> bare e = false ->
    Forall (fun a => bare a = false) es.
  Proof.
    intros w tge tgl. fix IH 1. intros e es H Hbare.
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
      destruct (lit_items w tge tgl tl) as [es1 |] eqn:Htl; [ | discriminate H ].
      injection H as <-. cbn [bare bare_fields] in Hbare.
      apply orb_false_iff in Hbare as [Hx Hrest]. apply orb_false_iff in Hrest as [Htail _].
      apply Forall_cons; [ exact Hx | exact (IH tl es1 Htl Htail) ].
  Qed.

  Lemma bare_lit_bind : forall w tge tgl ss es xs ro body,
    bare body = false -> Forall (fun a => bare a = false) es ->
    bare (lit_bind var_of w tge tgl ss es xs ro body) = false.
  Proof.
    intros w tge tgl ss es xs ro body Hbody Hes. unfold lit_bind.
    assert (Hbase : bare (match ro with
                          | None => body
                          | Some r => e_let (list_of w tge w tgl
                                               (List.map e_fvar_f (skipn (length xs) ss)))
                                            (close_exp (var_of r) body)
                          end) = false).
    { destruct ro as [r |]; [ | exact Hbody ].
      cbn [bare]. rewrite bare_close, Hbody, bare_list_of; [ reflexivity | ].
      rewrite Forall_forall. intros e He. apply in_map_iff in He as (x & <- & _). reflexivity. }
    assert (Hnamed : bare (lit_named var_of w tge tgl ss xs ro body) = false).
    { unfold lit_named.
      generalize (List.combine xs (firstn (length xs) ss)) as l.
      intros l. induction l as [| [n f] l IH]; [ exact Hbase | ].
      cbn [fold_right bare]. rewrite bare_close. exact IH. }
    assert (Hfold : forall ses tail,
              Forall (fun se => bare (snd se) = false) ses -> bare tail = false ->
              bare (fold_right (fun se acc => e_let (snd se) (close_exp (fst se) acc)) tail ses)
              = false).
    { intros ses tail Hses Htail.
      induction Hses as [| se ses Hse _ IH]; [ exact Htail | ].
      cbn [fold_right bare]. rewrite Hse, bare_close. exact IH. }
    apply Hfold; [ | exact Hnamed ].
    rewrite Forall_forall in *. intros [x e] Hin. exact (Hes e (in_combine_r _ _ _ _ Hin)).
  Qed.

End ListTree.

(* ---- blocks ---- *)

Definition clean_link (l : blk_link) : Prop := bare (term l) = false.

Definition clean_brow (r : brow) : Prop :=
  match r with B_val _ v | B_fn _ _ v => bare v = false | B_run e => bare e = false end.

Lemma bare_rename : forall x s e, bare (rename x s e) = bare e.
Proof.
  intros x s e. unfold rename. destruct (x == s); [ reflexivity | ].
  rewrite bare_open, bare_close. reflexivity.
Qed.

Lemma bare_resolved : forall ls t i e, bare (resolved ls t i e) = bare e.
Proof.
  intros ls t i. unfold resolved.
  induction (names ls) as [| x xs IH]; intros e; [ reflexivity | ].
  cbn [fold_left]. rewrite IH.
  destruct (definition_at ls i x); [ apply bare_rename | reflexivity ].
Qed.

Lemma bare_renamed : forall ls t i,
  Forall clean_link ls -> bare t = false -> bare (renamed ls t i) = false.
Proof.
  intros ls t i Hls Ht.
  assert (H : bare (term_at ls t i) = false).
  { unfold term_at. destruct (nth_error ls i) as [l |] eqn:E; [ | exact Ht ].
    rewrite Forall_forall in Hls. exact (Hls l (nth_error_In _ _ E)). }
  unfold renamed. unfold term_at in H |- *.
  destruct (nth_error ls i) as [[ | | | x v ] |]; rewrite ?bare_resolved; exact H.
Qed.

Lemma bare_walk : forall all rows k t,
  Forall clean_brow rows -> bare t = false -> bare (walk all k rows t) = false.
Proof.
  intros all rows k t Hrows Ht. revert k.
  induction Hrows as [| r rows Hr _ IH]; intros k; [ exact Ht | ].
  destruct r as [s v | j s v | e]; cbn [walk clean_brow] in *.
  - cbn [bare]. rewrite Hr, bare_close. unfold open_group. rewrite bare_wrap_group. apply IH.
  - apply IH.
  - cbn [bare]. rewrite Hr. apply IH.
Qed.

Lemma bare_assemble : forall ls t,
  Forall clean_link ls -> bare t = false -> bare (assemble ls t) = false.
Proof.
  intros ls t Hls Ht. unfold assemble, place, open_group. rewrite bare_wrap_group.
  assert (Hrows : forall suffix i, Forall clean_link suffix ->
                    Forall clean_brow (rows_from ls t i suffix)).
  { induction suffix as [| l r IH]; intros i Hs; [ constructor | ].
    inversion Hs; subst. constructor; [ | apply IH; assumption ].
    destruct l; try exact (bare_renamed ls t i Hls Ht). assumption. }
  apply bare_walk; [ apply Hrows; exact Hls | exact (bare_renamed ls t _ Hls Ht) ].
Qed.

(* ---- the denotation ---- *)

Definition clean_item (i : item) : Prop :=
  match i with I_val e => bare e = false | _ => True end.

Lemma clean_resolve : forall items e,
  Forall clean_item items -> resolve items = Some e -> bare e = false.
Proof.
  assert (Hcombine : forall o xs xs',
            Forall (fun a => bare a = false) xs -> combine o xs = Some xs' ->
            Forall (fun a => bare a = false) xs').
  { intros o xs xs' Hxs Hc.
    destruct o, xs as [| x [| y xs0]]; simpl in Hc; try discriminate;
      injection Hc as <-;
      inversion Hxs as [| ? ? Hx Hrest]; subst;
      try (inversion Hrest as [| ? ? Hy Hrest']; subst);
      constructor; try assumption;
      unfold bin, negate; cbn [bare]; rewrite ?Hx, ?Hy; reflexivity. }
  assert (Hpop : forall ops p xs xs' ops',
            Forall (fun a => bare a = false) xs -> pop_ge p xs ops = Some (xs', ops') ->
            Forall (fun a => bare a = false) xs').
  { induction ops as [| top ops IH]; intros p xs xs' ops' Hxs H; simpl in H.
    - injection H as <- <-. exact Hxs.
    - destruct (Nat.leb p (prec top)).
      + destruct (combine top xs) as [xs1 |] eqn:Hc; [ | discriminate ].
        exact (IH p xs1 xs' ops' (Hcombine _ _ _ Hxs Hc) H).
      + injection H as <- <-. exact Hxs. }
  assert (Hrun : forall items xs ops xs' ops',
            Forall clean_item items -> Forall (fun a => bare a = false) xs ->
            run_precedence (xs, ops) items = Some (xs', ops') ->
            Forall (fun a => bare a = false) xs').
  { induction items as [| it items IH]; intros xs ops xs' ops' His Hxs H; simpl in H.
    - injection H as <- <-. exact Hxs.
    - inversion His as [| ? ? Hit His']; subst.
      destruct it as [e | | o]; simpl in H.
      + exact (IH _ _ _ _ His' (Forall_cons e Hit Hxs) H).
      + exact (IH _ _ _ _ His' Hxs H).
      + destruct (pop_ge (prec o) xs ops) as [[xs1 ops1] |] eqn:Hp; [ | discriminate ].
        exact (IH _ _ _ _ His' (Hpop _ _ _ _ _ Hxs Hp) H). }
  intros items e His H. unfold resolve in H.
  destruct (run_precedence ([], []) items) as [[xs ops] |] eqn:Hr; [ | discriminate ].
  pose proof (Hrun items [] [] xs ops His (Forall_nil _) Hr) as Hxs.
  destruct (pop_ge 0 xs ops) as [[xs' ops'] |] eqn:Hp; [ | discriminate ].
  pose proof (Hpop ops 0 xs xs' ops' Hxs Hp) as Hxs'.
  destruct xs' as [| x [| y xs'']]; try discriminate.
  destruct ops'; try discriminate.
  injection H as <-. inversion Hxs'; subst. assumption.
Qed.

Lemma bare_chain_binds : forall w tge tgl ro d xs cs scr,
  bare scr = false ->
  Forall (fun p => bare (snd p) = false) (chain_binds w tge tgl xs ro cs d scr).
Proof.
  intros w tge tgl ro d xs.
  induction xs as [| x xs IH]; intros cs scr H; [ | destruct cs as [| c cs] ];
    cbn [chain_binds];
    try (destruct ro as [r | ];
         (constructor; [ cbn [snd end_term bare bare_arms]; rewrite H; reflexivity | constructor ])).
  constructor; [ cbn; rewrite H; reflexivity | ].
  constructor; [ reflexivity | apply IH; reflexivity ].
Qed.

Lemma clean_chain_links : forall var_of w tge tgl s cs d xs ro v,
  bare v = false -> Forall clean_link (chain_links var_of w tge tgl s cs d xs ro v).
Proof.
  intros var_of w tge tgl s cs d xs ro v H. unfold chain_links.
  apply Forall_map. constructor; [ exact H | ]. apply bare_chain_binds. reflexivity.
Qed.

Notation tried cs := (existsb bare_try cs).

(* Read "no [?] outside a function of the tree" out of a hypothesis. *)
Ltac untried :=
  repeat match goal with
  | H : existsb bare_try (_ ++ _) = false |- _ => rewrite existsb_app in H
  | H : existsb bare_try (_ :: _) = false |- _ => cbn [existsb] in H
  | H : bare_try (Node _ _) = false |- _ => cbn [bare_try] in H
  | H : (_ || _) = false |- _ => apply orb_false_iff in H as [? ?]
  end.

(* Feed each induction hypothesis the fact about its tree. *)
Ltac feed :=
  repeat match goal with
  | IH : bare_try _ = false -> _ |- _ => specialize (IH ltac:(first [ assumption | reflexivity ]))
  | IH : tried _ = false -> _ |- _ => specialize (IH ltac:(first [ assumption | reflexivity ]))
  end.

Ltac rewrite_clean :=
  repeat match goal with
  | H : bare _ = false |- _ => rewrite H; clear H
  | H : bare_fields _ = false |- _ => rewrite H; clear H
  | H : bare_arms _ = false |- _ => rewrite H; clear H
  end.

Ltac marks :=
  intros; untried; try discriminate; feed; cbn [bare bare_fields bare_arms] in *;
  rewrite ?bare_close; rewrite_clean; try reflexivity.

Lemma den_bare : forall `{TT : TagTable} var_of tbl,
  (forall t e, Den var_of tbl t e -> bare_try t = false -> bare e = false) /\
  (forall d x v, Den_decl var_of tbl d x v -> bare_try d = false -> bare v = false) /\
  (forall cs e, Den_block var_of tbl cs e -> tried cs = false -> bare e = false) /\
  (forall fin cs ls t, Den_blk var_of tbl fin cs ls t ->
     tried cs = false -> bare fin = false -> Forall clean_link ls /\ bare t = false) /\
  (forall cs e, Den_math var_of tbl cs e -> tried cs = false -> bare e = false) /\
  (forall cs items, Den_opd var_of tbl cs items -> tried cs = false -> Forall clean_item items) /\
  (forall cs items, Den_run var_of tbl cs items -> tried cs = false -> Forall clean_item items) /\
  (forall cs e, Den_chain var_of tbl cs e -> tried cs = false -> bare e = false) /\
  (forall e0 cs e, Den_posts var_of tbl e0 cs e ->
     tried cs = false -> bare e0 = false -> bare e = false) /\
  (forall cs es, Den_args var_of tbl cs es ->
     tried cs = false -> Forall (fun a => bare a = false) es) /\
  (forall ps xs, Den_params var_of tbl ps xs -> xs <> []) /\
  (forall cs fs, Den_items var_of tbl cs fs -> tried cs = false -> bare_fields fs = false) /\
  (forall cs fs, Den_sep var_of tbl cs fs -> tried cs = false -> bare_fields fs = false) /\
  (forall f l e, Den_field var_of tbl f l e -> bare_try f = false -> bare e = false) /\
  (forall a w tg b, Den_arm var_of tbl a w tg b -> bare_try a = false -> bare b = false) /\
  (forall cs ars, Den_arms var_of tbl cs ars -> tried cs = false -> bare_arms ars = false) /\
  (forall a l b, Den_lit_arm var_of tbl a l b ->
     bare_try a = false -> bare l = false /\ bare b = false) /\
  (forall cs rows els, Den_lit_arms var_of tbl cs rows els ->
     tried cs = false -> Forall clean_row rows /\ bare els = false) /\
  (forall cs e, Den_body var_of tbl cs e -> tried cs = false -> bare e = false) /\
  (forall a row, Den_larm var_of tbl a row -> bare_try a = false -> bare (lr_body row) = false) /\
  (forall cs rows o, Den_larms var_of tbl cs rows o ->
     tried cs = false ->
     Forall (fun r => bare (lr_body r) = false) rows /\ (forall e, o = Some e -> bare e = false)).
Proof.
  intros TT var_of tbl.
  apply Den_mutind.
  - (* num *) marks.
  - (* dec *) marks.
  - (* true *) marks.
  - (* false *) marks.
  - (* name *) marks.
  - (* expr *) marks; assumption.
  - (* value *) marks; assumption.
  - (* function *)
    intros kw ps xs cs body _ Hxs _ _ _.
    apply bare_curry. destruct xs; [ congruence | discriminate ].
  - (* function, no parameters *) intros. reflexivity.
  - (* function, empty body *)
    intros kw ps xs _ Hxs _. apply bare_curry. destruct xs; [ congruence | discriminate ].
  - (* record *) marks; assumption.
  - (* record with a spread *)
    marks; apply bare_spread_nest; assumption.
  - (* destructuring *)
    marks; rewrite bare_unpack. assumption.
  - (* destructuring, no body *)
    marks; rewrite bare_unpack. reflexivity.
  - (* local *)
    intros d x v cs ls t _ IHd _ IHblk H. untried. feed.
    try specialize (IHblk eq_refl); destruct IHblk as [Hls Ht].
    apply bare_assemble; [ constructor; [ | exact Hls ] | exact Ht ].
    unfold clean_link, link_of. destruct (is_host_decl d), (is_fn_decl d); exact IHd.
  - (* local, no body *)
    intros d x v _ IHd H. untried. feed.
    apply bare_assemble; [ | reflexivity ]. constructor; [ | constructor ].
    unfold clean_link, link_of. destruct (is_host_decl d), (is_fn_decl d); exact IHd.
  - (* string *) marks.
  - (* conditional *) marks.
  - (* conditional, no else *) marks.
  - (* negative whole number *) marks.
  - (* negative decimal *) marks.
  - (* negation *) marks.
  - (* negation of a negation *) marks.
  - (* empty list *) marks.
  - (* list literal *) marks; apply bare_list_of. assumption.
  - (* match on tags *) marks.
  - (* match on literals, variable *)
    intros cs1 x a rest rows els _ IHs _ IHarms H. untried.
    destruct IHarms as [Hrows Hels].
    { cbn [existsb]. apply orb_false_iff. auto. }
    apply bare_lit_chain; [ reflexivity | assumption | assumption ].
  - (* match on literals, bound once *)
    intros cs1 e s a rest rows els _ IHe _ _ IHarms _ H. untried. feed.
    destruct IHarms as [Hrows Hels].
    { cbn [existsb]. apply orb_false_iff. auto. }
    cbn [bare]. rewrite IHe, bare_close. apply bare_lit_chain; [ reflexivity | assumption | assumption ].
  - (* match on booleans, variable *)
    intros cs1 x init c cs2 rows els l _ IHs _ IHarms _ _ _ H. untried.
    destruct IHarms as [Hrows Hels].
    { rewrite existsb_app. cbn [existsb bare_try sym].
      repeat match goal with H : tried _ = false |- _ => rewrite H; clear H end.
      reflexivity. }
    apply bare_lit_chain; [ reflexivity | assumption | assumption ].
  - (* match on booleans, bound once *)
    intros cs1 e s init c cs2 rows els l _ IHe _ _ IHarms _ _ _ _ H. untried. feed.
    destruct IHarms as [Hrows Hels].
    { rewrite existsb_app. cbn [existsb bare_try sym].
      repeat match goal with H : tried _ = false |- _ => rewrite H; clear H end.
      reflexivity. }
    cbn [bare]. rewrite IHe, bare_close. apply bare_lit_chain; [ reflexivity | assumption | assumption ].
  - (* repeat *)
    marks; apply bare_counted; [ reflexivity | assumption ].
  - (* for from to *)
    marks; apply bare_counted; assumption.
  - (* for in *)
    marks; apply bare_each_term. assumption.
  - (* match on list patterns *)
    intros cs1 e a rest rows other w tge tgl fs s g _ IHe _ IHarms _ _ _ _ H. untried. feed.
    destruct IHarms as [Hrows Hother].
    { cbn [existsb]. apply orb_false_iff. auto. }
    apply bare_lmatch; assumption.
  - (* list pattern destructured *)
    intros ps xs ro vs semi bs v body w tge tgl s fs _ _ _ IHv _ IHb _ _ _ _ _ H.
    untried. feed. cbn [bare]. rewrite IHv, bare_close.
    apply bare_ltree_or_unit;
      [ reflexivity | constructor; [ exact IHb | constructor ]
      | intros o Ho; injection Ho as <-; reflexivity ].
  - (* list pattern destructured from a literal *)
    intros ps xs ro vs semi bs v body w tge tgl es ss _ _ _ IHv _ IHb _ _ Hlit _ _ _ H.
    untried. feed. apply bare_lit_bind; [ exact IHb | ].
    exact (bare_lit_items w tge tgl v es Hlit IHv).
  - (* list-pattern parameters *)
    intros kw ps prms bs body w tge tgl fs Hps Hlist _ _ _ _ _ _ _.
    apply bare_curry. destruct prms; [ discriminate Hlist | discriminate ].
  - (* record-pattern parameters *)
    intros kw ps prms bs body _ _ Hrec _ _ _ _.
    apply bare_curry. destruct prms; [ discriminate Hrec | discriminate ].
  - (* decl *) marks; assumption.
  - (* decl, semicolon *) marks; assumption.
  - (* decl, foreign function *) intros. reflexivity.
  - (* decl, foreign function, semicolon *) intros. reflexivity.
  - (* decl, foreign type *) intros. reflexivity.
  - (* decl, foreign type, semicolon *) intros. reflexivity.
  - (* block *)
    intros cs ls t _ IH H. destruct (IH H eq_refl) as [Hls Ht].
    exact (bare_assemble ls t Hls Ht).
  - (* block, a chain *)
    intros fin cs e _ IH H Hfin. split; [ constructor | exact (IH H) ].
  - (* block, nothing left *) intros fin H Hfin. split; [ constructor | exact Hfin ].
  - (* block, stray semicolon *)
    intros fin rest ls t _ IH H Hfin. untried. exact (IH ltac:(assumption) Hfin).
  - (* block, statement *)
    intros fin c1 e1 rest ls t _ IHmath _ IHrest H Hfin. untried. feed.
    try specialize (IHrest eq_refl); destruct IHrest as [Hls Ht].
    split; [ constructor; assumption | exact Ht ].
  - (* block, binding *)
    intros fin d rest x v ls t _ IHd _ IHrest H Hfin. untried. feed.
    try specialize (IHrest eq_refl); destruct IHrest as [Hls Ht].
    split; [ constructor; [ | exact Hls ] | exact Ht ].
    unfold clean_link, link_of. destruct (is_host_decl d), (is_fn_decl d); exact IHd.
  - (* block, a list destructuring as links *)
    intros fin ps xs ro vs semi cb v ls t w tge tgl s d cs _ _ _ IHv _ IHrest _ _ _ _ _ H _.
    untried. feed. try specialize (IHrest eq_refl); destruct IHrest as [Hls Ht].
    split; [ | exact Ht ].
    apply Forall_app. split; [ apply clean_chain_links; exact IHv | exact Hls ].
  - (* block, a list destructuring as links, nothing after it *)
    intros fin ps xs ro vs semi v w tge tgl s d cs _ _ _ IHv _ _ _ _ _ H _.
    untried. feed. split; [ apply clean_chain_links; exact IHv | reflexivity ].
  - (* math *)
    intros cs items e _ IH Hres H. exact (clean_resolve items e (IH H) Hres).
  - (* operand, chain *)
    intros cs e _ IH H. exact (Forall_cons (I_val e) (IH H) (Forall_nil _)).
  - (* operand, not *)
    intros cs items _ IH H. untried. exact (Forall_cons I_not I (IH ltac:(assumption))).
  - (* run, one *) intros cs items _ IH H. exact (IH H).
  - (* run, more *)
    intros c1 is1 o c2 is2 _ IH1 _ _ IH2 H. untried. feed.
    apply Forall_app. split; [ assumption | constructor; [ exact I | assumption ] ].
  - (* chain, head *)
    intros t rest e0 e _ IHt _ IHposts H. untried. feed. exact (IHposts IHt).
  - (* chain, parenthesised *)
    intros cs rest e0 e _ IHe _ IHposts H. untried. feed.
    exact (IHposts IHe).
  - (* chain, tag *)
    intros x w tg rest e _ _ _ IHposts H. untried. feed. apply IHposts. reflexivity.
  - (* chain, tag with payload *)
    intros x w tg args es rest e _ _ IHargs _ IHposts H. untried. feed.
    apply IHposts. cbn [bare payload]. apply bare_slot_fields. assumption.
  - (* chain, tag called with nothing *)
    intros x w tg rest e _ _ IHposts H. untried. feed. apply IHposts. reflexivity.
  - (* posts, none *) intros e _ He. exact He.
  - (* posts, access *) intros e l rest e' _ _ IH H He. untried. feed. exact (IH He).
  - (* posts, take *) intros e l rest e' _ IH H He. untried. feed. exact (IH He).
  - (* posts, try *) intros e rest e' _ _ H _. cbn [existsb bare_try orb] in H. discriminate H.
  - (* posts, dot call on a path *)
    intros e l args es rest e' _ _ IHargs _ IHposts H He. untried. feed.
    apply IHposts. apply bare_apps; [ exact He | constructor; assumption ].
  - (* posts, dot call on another receiver *)
    intros e s l args es rest e' _ _ _ IHargs _ IHposts H He. untried. feed.
    apply IHposts. cbn [bare]. rewrite He, bare_close.
    apply bare_apps; [ reflexivity | constructor; [ reflexivity | assumption ] ].
  - (* posts, call *)
    intros e args es rest e' _ IHargs _ IHposts H He. untried. feed.
    apply IHposts. apply bare_apps; assumption.
  - (* posts, call with nothing *)
    intros e rest e' _ IH H He. untried. feed. apply IH. cbn [bare]. rewrite He. reflexivity.
  - (* posts, dot call on a path, nothing passed *)
    intros e l rest e' _ _ IH H He. untried. feed. apply IH.
    apply bare_apps; [ exact He | constructor; [ exact He | constructor ] ].
  - (* posts, dot call on another receiver, nothing passed *)
    intros e s l rest e' _ _ IH H He. untried. feed. apply IH.
    cbn [bare]. rewrite He, bare_close. reflexivity.
  - (* args, last *) marks; constructor; [ assumption | constructor ].
  - (* args, trailing comma *) marks; constructor; [ assumption | constructor ].
  - (* args, more *) marks; constructor; assumption.
  - (* params, one *) intros x. discriminate.
  - (* params, more *) intros x rest xs _ _. discriminate.
  - (* items, end *) marks.
  - (* items, field *) marks.
  - (* sep, end *) marks.
  - (* sep, more *) marks; assumption.
  - (* field *) marks; assumption.
  - (* arm *)
    intros pcs t xs cs body w tg s _ _ _ IH _ _ H. untried. feed.
    rewrite bare_close, bare_slot_lets. assumption.
  - (* arms, none *) marks.
  - (* arms, else *) marks; assumption.
  - (* arms, one *) marks.
  - (* literal arm *) intros c cs l b _ IHc _ IHb H. untried. feed. split; assumption.
  - (* literal arms, else *) intros cs e _ IH H. untried. feed. split; [ constructor | assumption ].
  - (* literal arms, one *)
    intros a l b rest rows els _ IHa _ IHrest H. untried. feed.
    destruct IHrest as [Hrows Hels].
    split; [ constructor; assumption | assumption ].
  - (* body, none *) intros. reflexivity.
  - (* body *) intros cs e _ IH H. untried. feed. assumption.
  - (* list arm *) intros ps xs ro cs body _ _ IH H. untried. feed. assumption.
  - (* list arms, none *) intros _. split; [ constructor | discriminate ].
  - (* list arms, else *)
    intros cs e _ IH H. untried. feed.
    split; [ constructor | intros o Ho; injection Ho as <-; assumption ].
  - (* list arms, one *)
    intros a row rest rows o _ IHa _ IHrest H. untried. feed.
    destruct IHrest as [Hrows Ho].
    split; [ constructor; assumption | exact Ho ].
Qed.

(* A loop's body is inside the function lowering makes of the loop. In a tree
   lowering accepts, no mark of it is outside every function it wrote, so the
   rewrite has nothing to answer at the loop's. *)
Lemma loop_body_unmarked : forall `{TT : TagTable} var_of tbl r cs bs fin b,
  loop_rule r = true -> after_do cs = bs ++ fin -> accepted_node r cs ->
  Den_body var_of tbl bs b -> bare b = false.
Proof.
  intros TT var_of tbl r cs bs fin b Hr Hcs Haccepted Hbody.
  assert (Hloop : tried (after_do cs) = false).
  { assert (Hplaced : tries_placed r cs)
      by (destruct r; try discriminate Hr; exact Haccepted).
    unfold tries_placed, loop_try in Hplaced. rewrite Hr in Hplaced. cbn [andb] in Hplaced.
    rewrite orb_comm in Hplaced.
    destruct (tried (after_do cs)); [ destruct Hplaced | reflexivity ]. }
  rewrite Hcs, existsb_app in Hloop. apply orb_false_iff in Hloop as [Hbs _].
  destruct (@den_bare TT var_of tbl)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hden & _).
  exact (Hden bs b Hbody Hbs).
Qed.
