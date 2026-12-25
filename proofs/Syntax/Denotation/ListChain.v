(* The two terms of a list destructuring run alike (ADR 0003): the [match] of
   [D_destr_list] and the bindings of [DK_chain_list]. On a closed list of a
   length the pattern takes, both reach the body with each name replaced by its
   value; on any other length neither returns. The calculus has no message for
   a stopped program, so the two trap messages are not part of this. *)

From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Types.
Require Import Goat.Calculus.Values.
Require Import Goat.Calculus.Step.
Require Import Goat.Calculus.Multistep.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.LocallyNameless.
Require Import Goat.Syntax.Denotation.Closing.
Require Import Goat.Syntax.Denotation.Denotation.
Require Import Goat.Syntax.Denotation.Tries.
Require Import Goat.Syntax.Denotation.TryStep.

(* A closed value. *)
Definition closed_value (v : exp) : Prop := value v /\ lc v /\ fv_exp v [=] empty.

(* Each pair's value bound to its variable, the first outermost. *)
Definition lets (binds : list (termvar * exp)) (body : exp) : exp :=
  fold_right (fun p acc => e_let (snd p) (close_exp (fst p) acc)) body binds.

(* [body] with each pair's variable replaced by its value. *)
Definition bound (binds : list (termvar * exp)) (body : exp) : exp :=
  fold_left (fun b p => subst_exp (snd p) (fst p) b) binds body.

(* What each name of the pattern stands for, on a list of [vals]. *)
Definition taken (w : gdecl) (tge tgl : nat) (var_of : string -> termvar)
  (xs : list string) (ro : option string) (vals : list exp) : list (termvar * exp) :=
  (List.combine (List.map var_of xs) vals
     ++ match ro with
        | Some r => [(var_of r, list_of w tge w tgl (skipn (List.length xs) vals))]
        | None => []
        end)%list.

(* No term it reaches is a value or is unable to step. *)
Definition never_returns (e : exp) : Prop :=
  forall e', multistep e e' -> ~ value e' /\ exists e'', step e' e''.

(* ---- reduction under a context ---- *)

Lemma multistep_under : forall C : exp -> exp,
  (forall a b, step a b -> step (C a) (C b)) ->
  forall a b, multistep a b -> multistep (C a) (C b).
Proof.
  intros C HC a b H. induction H as [| e1 e2 e3 Hstep _ IH]; [ apply ms_refl | ].
  exact (ms_step _ _ _ (HC _ _ Hstep) IH).
Qed.

Lemma multistep_let : forall a b k, multistep a b -> multistep (e_let a k) (e_let b k).
Proof.
  intros a b k. apply (multistep_under (fun e => e_let e k)). intros. apply st_let1. assumption.
Qed.

Lemma multistep_match : forall w a b ars,
  multistep a b -> multistep (e_match w a ars) (e_match w b ars).
Proof.
  intros w a b ars. apply (multistep_under (fun e => e_match w e ars)).
  intros. apply st_match1. assumption.
Qed.

Lemma multistep_one : forall a b, step a b -> multistep a b.
Proof. intros a b H. exact (ms_step _ _ _ H (ms_refl _)). Qed.

(* ---- the trap never returns ---- *)

Lemma never_returns_from : forall P : exp -> Prop,
  (forall a, P a -> ~ value a /\ (exists b, step a b) /\ forall b, step a b -> P b) ->
  forall e, P e -> never_returns e.
Proof.
  intros P HP e He e' Hsteps.
  induction Hsteps as [e | a b c Hstep _ IH].
  - destruct (HP _ He) as (Hv & Hs & _). auto.
  - apply IH. exact (proj2 (proj2 (HP _ He)) _ Hstep).
Qed.

Definition spin_fields : fields :=
  fs_cons 0 (e_abs (e_app (e_proj (e_fvar_b 1) 0) (e_fvar_b 0))) fs_nil.

Definition spin_group : exp := e_letrec spin_fields (e_fvar_b 0).

Definition spin_record : fields :=
  fs_cons 0 (e_abs (e_app (e_proj spin_group 0) (e_fvar_b 0))) fs_nil.

(* The terms [diverge] goes round. *)
Definition spinning (e : exp) : Prop :=
  e = diverge
  \/ e = e_app (e_proj (e_rec spin_record) 0) e_unit
  \/ e = e_app (e_abs (e_app (e_proj spin_group 0) (e_fvar_b 0))) e_unit
  \/ e = e_app (e_proj spin_group 0) e_unit.

Lemma spin_record_value : rec_value spin_record.
Proof. repeat constructor. Qed.

Lemma spin_group_fn : fn_group spin_fields.
Proof. repeat constructor. intros H. exact H. Qed.

Ltac one_step :=
  repeat match goal with
  | H : hstep (e_app _ _) _ |- _ => inversion H; clear H; subst
  | H : hstep (e_proj _ _) _ |- _ => inversion H; clear H; subst
  | H : hstep (e_letrec _ _) _ |- _ => inversion H; clear H; subst
  | H : hstep (e_rec _) _ |- _ => inversion H; clear H; subst
  | H : hstep_fields _ _ |- _ => inversion H; clear H; subst
  | H : hstep (e_abs _) _ |- _ => inversion H
  | H : hstep e_unit _ |- _ => inversion H
  | H : value (e_app _ _) |- _ => inversion H
  | H : value (e_proj _ _) |- _ => inversion H
  | H : value (e_letrec _ _) |- _ => inversion H
  end.

Lemma spinning_step : forall a,
  spinning a -> ~ value a /\ (exists b, step a b) /\ forall b, step a b -> spinning b.
Proof.
  intros a [-> | [-> | [-> | ->]]].
  - split; [ intros H; inversion H | split ].
    + eexists. apply st_letrec. exact spin_group_fn.
    + intros b H. unfold diverge in H. one_step. right. left. reflexivity.
  - split; [ intros H; inversion H | split ].
    + eexists. apply st_app1. apply st_projrec; [ exact spin_record_value | reflexivity ].
    + intros b H. unfold spin_record in H. one_step.
      match goal with E : lookup_first _ _ = Some _ |- _ => injection E as <- end.
      right. right. left. reflexivity.
  - split; [ intros H; inversion H | split ].
    + eexists. apply st_beta. constructor.
    + intros b H. one_step. right. right. right. reflexivity.
  - split; [ intros H; inversion H | split ].
    + eexists. apply st_app1, st_proj, st_letrec. exact spin_group_fn.
    + intros b H. unfold spin_group in H. one_step. right. left. reflexivity.
Qed.

Lemma diverge_never_returns : never_returns diverge.
Proof. apply (never_returns_from spinning); [ exact spinning_step | left; reflexivity ]. Qed.

Lemma let_diverge_never_returns : forall k, never_returns (e_let diverge k).
Proof.
  intros k. apply (never_returns_from (fun e => exists a, spinning a /\ e = e_let a k)).
  - intros e (a & Ha & ->). destruct (spinning_step a Ha) as (Hv & (b & Hb) & Hnext).
    split; [ intros H; inversion H | split ].
    + exists (e_let b k). apply st_let1. exact Hb.
    + intros c Hc. inversion Hc; subst.
      * exfalso. apply Hv. assumption.
      * eexists. split; [ apply Hnext; eassumption | reflexivity ].
  - exists diverge. split; [ left; reflexivity | reflexivity ].
Qed.

(* ---- substituting through what the two terms are made of ---- *)

Lemma subst_closed : forall u y e, fv_exp e [=] empty -> subst_exp u y e = e.
Proof. intros u y e H. apply subst_exp_fresh_eq, notin_closed, H. Qed.

Lemma subst_close : forall x y u e,
  x <> y -> fv_exp u [=] empty -> lc u ->
  subst_exp u y (close_exp x e) = close_exp x (subst_exp u y e).
Proof.
  intros x y u e Hne Hu Hlc.
  exact (proj1 (subst_close_mut x y u Hne (notin_closed u x Hu) Hlc) e 0).
Qed.

Lemma subst_diverge : forall u y, subst_exp u y diverge = diverge.
Proof. reflexivity. Qed.

Lemma subst_lets : forall u y binds body,
  fv_exp u [=] empty -> lc u -> ~ List.In y (List.map fst binds) ->
  subst_exp u y (lets binds body)
  = lets (List.map (fun p => (fst p, subst_exp u y (snd p))) binds) (subst_exp u y body).
Proof.
  intros u y binds body Hu Hlc. induction binds as [| [x e] binds IH]; intros Hy;
    [ reflexivity | ].
  unfold lets in *. cbn [fold_right List.map fst snd subst_exp] in *.
  rewrite subst_close; [ | intros ->; apply Hy; left; reflexivity | exact Hu | exact Hlc ].
  rewrite IH; [ reflexivity | intros H; apply Hy; right; exact H ].
Qed.

Lemma lc_lets : forall binds body,
  Forall (fun p => lc (snd p)) binds -> lc body -> lc (lets binds body).
Proof.
  intros binds body H Hbody. induction H as [| [x e] binds He _ IH]; [ exact Hbody | ].
  split; [ exact He | apply (proj1 lc_close_mut); exact IH ].
Qed.

(* A [let] of a value goes on with the value in the variable's place. *)
Lemma step_named : forall x v e,
  value v -> lc e -> multistep (e_let v (close_exp x e)) (subst_exp v x e).
Proof.
  intros x v e Hv He. rewrite <- open_close_subst by exact He.
  apply multistep_one, st_letv. exact Hv.
Qed.

Lemma lets_runs : forall binds body,
  Forall (fun p => closed_value (snd p)) binds -> NoDup (List.map fst binds) -> lc body ->
  multistep (lets binds body) (bound binds body).
Proof.
  intros binds. remember (List.length binds) as n eqn:Hn. revert binds Hn.
  induction n as [| n IH]; intros [| [x v] binds] Hn body Hbinds Hnodup Hbody;
    try discriminate Hn; [ apply ms_refl | ].
  inversion Hbinds as [| ? ? (Hv & Hlc & Hfv) Hrest]; subst.
  inversion Hnodup as [| ? ? Hx Hnodup']; subst.
  cbn [lets fold_right fst snd] in *. fold (lets binds body).
  apply multistep_then with (subst_exp v x (lets binds body)).
  { apply step_named; [ exact Hv | ]. apply lc_lets; [ | exact Hbody ].
    eapply Forall_impl; [ | exact Hrest ]. intros p H. apply H. }
  rewrite subst_lets by assumption.
  replace (List.map (fun p => (fst p, subst_exp v x (snd p))) binds) with binds.
  - change (bound ((x, v) :: binds) body) with (bound binds (subst_exp v x body)).
    apply IH; [ cbn in Hn; congruence | exact Hrest | exact Hnodup' | ].
    exact (proj1 (lc_subst_mut v x Hlc) body 0 Hbody).
  - symmetry. rewrite <- (List.map_id binds) at 2. apply List.map_ext_in.
    intros [y u] Hin. rewrite Forall_forall in Hrest.
    cbn [fst snd]. rewrite subst_closed; [ reflexivity | exact (proj2 (proj2 (Hrest _ Hin))) ].
Qed.

(* ---- lists ---- *)

Lemma list_of_closed : forall w tge tgl vals,
  Forall closed_value vals -> closed_value (list_of w tge w tgl vals).
Proof.
  intros w tge tgl vals H. induction H as [| v vals (Hv & Hlc & Hfv) _ (IHv & IHlc & IHfv)];
    cbn [list_of]; (split; [ | split ]).
  - apply v_con, v_unit.
  - exact I.
  - reflexivity.
  - apply v_con, v_rec, rv_cons; [ exact Hv | apply rv_cons; [ exact IHv | apply rv_nil ] ].
  - exact (conj Hlc (conj IHlc I)).
  - cbn [fv_exp fv_fields]. rewrite Hfv, IHfv. fsetdec.
Qed.

(* The payload of a [Link]. *)
Definition link_payload (w : gdecl) (tge tgl : nat) (v : exp) (vals : list exp) : exp :=
  e_rec (fs_cons 0 v (fs_cons 1 (list_of w tge w tgl vals) fs_nil)).

Lemma link_payload_closed : forall w tge tgl v vals,
  closed_value v -> Forall closed_value vals -> closed_value (link_payload w tge tgl v vals).
Proof.
  intros w tge tgl v vals (Hv & Hlc & Hfv) Hvals.
  destruct (list_of_closed w tge tgl vals Hvals) as (Hl & Hllc & Hlfv).
  unfold link_payload. split; [ | split ].
  - apply v_rec, rv_cons; [ exact Hv | apply rv_cons; [ exact Hl | apply rv_nil ] ].
  - exact (conj Hlc (conj Hllc I)).
  - cbn [fv_exp fv_fields]. rewrite Hfv, Hlfv. fsetdec.
Qed.

Section Forms.

  Variables (w : gdecl) (tge tgl : nat) (var_of : string -> termvar).
  Hypothesis Htags : tge <> tgl.

  Notation list_value vals := (list_of w tge w tgl vals).

  (* ---- the [match] form ---- *)

  (* [ltree] for the one arm of a destructuring, over the terms read so far
     rather than their variables. *)
  Fixpoint mtree (ro : option string) (names : list termvar) (body : exp) (n : nat)
    (fs : list termvar) (scr : exp) (got : list exp) {struct n} : exp :=
    match n with
    | 0 =>
        match ro with
        | Some _ => lets (List.combine names (got ++ [scr])) body
        | None =>
            e_match w scr
              (arms_cons tge (lets (List.combine names got) body) (arms_else diverge))
        end
    | S n' =>
        match fs with
        | sp :: h :: t :: fs' =>
            e_match w scr
              (arms_cons tgl
                 (link_bind sp h t
                    (mtree ro names body n' fs' (e_fvar_f t) (got ++ [e_fvar_f h])%list))
                 (arms_else diverge))
        | _ => e_unit
        end
    end.

  Lemma leaf_lets : forall i xs ro body bnd from,
    List.length bnd = List.length xs ->
    lp_leaf var_of {| lp_index := i;
                      lp_row := {| lr_items := xs; lr_rest := ro; lr_body := body |};
                      lp_bound := bnd; lp_from := from |}
    = lets (List.combine (List.map var_of (xs ++ match ro with Some r => [r] | None => [] end))
              (List.map e_fvar_f bnd
                 ++ match ro with Some _ => [e_fvar_f from] | None => [] end)) body.
  Proof.
    intros i xs ro body bnd from. unfold lp_leaf. cbn [lp_row lp_bound lp_from lr_items lr_rest lr_body].
    revert bnd. induction xs as [| x xs IH]; intros [| b bnd] H; try discriminate H.
    - destruct ro; reflexivity.
    - cbn [List.combine app List.map fold_right fst snd lets].
      rewrite IH by (cbn in H; congruence). reflexivity.
  Qed.

  Lemma ltree_mtree : forall i xs ro body n fs f bnd,
    List.length bnd + n = List.length xs -> 3 * n <= List.length fs ->
    ltree var_of w tge tgl (Some diverge) fs (e_fvar_f f)
      [{| lp_index := i; lp_row := {| lr_items := xs; lr_rest := ro; lr_body := body |};
          lp_bound := bnd; lp_from := f |}]
    = Some (mtree ro (List.map var_of (xs ++ match ro with Some r => [r] | None => [] end))
              body n fs (e_fvar_f f) (List.map e_fvar_f bnd)).
  Proof.
    intros i xs ro body n. induction n as [| n IH]; intros fs f bnd Hlen Hfs.
    - rewrite ltree_eq. unfold lp_catch_all, lp_done.
      cbn [lp_row lp_bound lr_items lr_rest find].
      replace (Nat.eqb (List.length bnd) (List.length xs)) with true by (symmetry; apply Nat.eqb_eq; lia).
      unfold lp_done. cbn [lp_row lp_bound lr_items].
      replace (Nat.eqb (List.length bnd) (List.length xs)) with true by (symmetry; apply Nat.eqb_eq; lia).
      cbn [andb mtree]. destruct ro as [r | ]; cbn [has_rest].
      + rewrite leaf_lets by lia. reflexivity.
      + rewrite leaf_lets by lia. rewrite (app_nil_r (List.map e_fvar_f bnd)).
        destruct fs as [| sp [| h [| t fs']]]; try reflexivity.
        cbn [flat_map app]. unfold lp_deeper, lp_done. cbn [lp_row lp_bound lr_items lr_rest has_rest].
        replace (Nat.eqb (List.length bnd) (List.length xs)) with true by (symmetry; apply Nat.eqb_eq; lia).
        cbn [app]. rewrite ltree_eq. reflexivity.
    - destruct fs as [| sp [| h [| t fs']]]; cbn [Datatypes.length] in Hfs; try lia.
      rewrite ltree_eq. unfold lp_catch_all. cbn [find]. unfold lp_done.
      cbn [lp_row lp_bound lr_items].
      replace (Nat.eqb (List.length bnd) (List.length xs)) with false by (symmetry; apply Nat.eqb_neq; lia).
      cbn [andb flat_map app]. unfold lp_deeper, lp_done. cbn [lp_row lp_bound lr_items].
      replace (Nat.eqb (List.length bnd) (List.length xs)) with false by (symmetry; apply Nat.eqb_neq; lia).
      cbn [app]. rewrite IH by (rewrite ?length_app; cbn [Datatypes.length]; lia).
      cbn [mtree tail_arms]. rewrite (List.map_app e_fvar_f). reflexivity.
  Qed.

  Lemma subst_combine : forall u y names es body,
    fv_exp u [=] empty -> lc u -> ~ List.In y names -> y `notin` fv_exp body ->
    subst_exp u y (lets (List.combine names es) body)
    = lets (List.combine names (List.map (subst_exp u y) es)) body.
  Proof.
    intros u y names es body Hu Hlc Hy Hbody.
    rewrite subst_lets; [ | exact Hu | exact Hlc | ].
    - rewrite (subst_exp_fresh_eq body) by exact Hbody. f_equal.
      clear Hy. revert es. induction names as [| x names IH]; intros [| e es]; try reflexivity.
      cbn [List.combine List.map fst snd]. rewrite IH. reflexivity.
    - intros H. apply Hy. apply in_map_iff in H as ([x e] & <- & Hin).
      exact (in_combine_l _ _ _ _ Hin).
  Qed.

  Lemma subst_mtree : forall u y ro names body,
    fv_exp u [=] empty -> lc u -> ~ List.In y names -> y `notin` fv_exp body ->
    forall n fs scr got, ~ List.In y fs ->
    subst_exp u y (mtree ro names body n fs scr got)
    = mtree ro names body n fs (subst_exp u y scr) (List.map (subst_exp u y) got).
  Proof.
    intros u y ro names body Hu Hlc Hy Hbody n.
    induction n as [| n IH]; intros fs scr got Hfs; cbn [mtree].
    - destruct ro.
      + rewrite subst_combine by assumption. rewrite List.map_app. reflexivity.
      + cbn [subst_exp subst_arms]. rewrite subst_combine by assumption.
        rewrite subst_diverge. reflexivity.
    - destruct fs as [| sp [| h [| t fs']]]; try reflexivity.
      cbn [subst_exp subst_arms]. rewrite subst_diverge. unfold link_bind.
      assert (Hsp : sp <> y) by (intros ->; apply Hfs; left; reflexivity).
      assert (Hh : h <> y) by (intros ->; apply Hfs; right; left; reflexivity).
      assert (Ht : t <> y) by (intros ->; apply Hfs; right; right; left; reflexivity).
      assert (Hvar : forall z, z <> y -> subst_exp u y (e_fvar_f z) = e_fvar_f z).
      { intros z Hz. apply subst_exp_fresh_eq. cbn [fv_exp]. intros Hin.
        apply Hz. apply AtomSetImpl.singleton_1. exact Hin. }
      rewrite subst_close by assumption. cbn [subst_exp].
      rewrite subst_close by assumption. cbn [subst_exp].
      rewrite subst_close by assumption.
      rewrite IH by (intros H; apply Hfs; right; right; right; exact H).
      rewrite List.map_app. cbn [List.map]. rewrite !Hvar by assumption.
      repeat match goal with |- context [if ?c then _ else _] => destruct c; [ contradiction | ] end.
      reflexivity.
  Qed.

  Lemma lc_mtree : forall ro names body, lc body ->
    forall n fs scr got, lc scr -> Forall lc got -> lc (mtree ro names body n fs scr got).
  Proof.
    intros ro names body Hbody n.
    assert (Hlets : forall es, Forall lc es -> lc (lets (List.combine names es) body)).
    { intros es Hes. apply lc_lets; [ | exact Hbody ].
      rewrite Forall_forall in *. intros [x e] Hin. exact (Hes e (in_combine_r _ _ _ _ Hin)). }
    induction n as [| n IH]; intros fs scr got Hscr Hgot; cbn [mtree].
    - destruct ro.
      + apply Hlets, Forall_app. split; [ exact Hgot | constructor; [ exact Hscr | constructor ] ].
      + split; [ exact Hscr | split; [ | exact lc_diverge ] ].
        exact (lc_at_mono _ 0 1 (Nat.le_0_l 1) (Hlets got Hgot)).
    - destruct fs as [| sp [| h [| t fs']]]; try exact I.
      split; [ exact Hscr | split; [ | exact lc_diverge ] ].
      apply lc_link_bind, IH; [ exact I | ].
      apply Forall_app. split; [ exact Hgot | constructor; [ exact I | constructor ] ].
  Qed.

  Lemma notin_lets : forall y names es body,
    y `notin` fv_exp body -> Forall (fun e => y `notin` fv_exp e) es ->
    y `notin` fv_exp (lets (List.combine names es) body).
  Proof.
    intros y names es body Hbody Hes. revert names.
    induction Hes as [| e es He _ IH]; intros [| x names]; try exact Hbody.
    cbn [List.combine lets fold_right fst snd fv_exp].
    pose proof (notin_close x y _ (IH names)) as H. unfold lets in H. fsetdec.
  Qed.

  Lemma notin_mtree : forall y ro names body, y `notin` fv_exp body ->
    forall n fs scr got, ~ List.In y fs -> y `notin` fv_exp scr ->
    Forall (fun e => y `notin` fv_exp e) got ->
    y `notin` fv_exp (mtree ro names body n fs scr got).
  Proof.
    intros y ro names body Hbody n.
    assert (Hdiverge : y `notin` fv_exp diverge) by (cbn; fsetdec).
    induction n as [| n IH]; intros fs scr got Hfs Hscr Hgot; cbn [mtree].
    - destruct ro.
      + apply notin_lets; [ exact Hbody | ]. apply Forall_app.
        split; [ exact Hgot | constructor; [ exact Hscr | constructor ] ].
      + pose proof (notin_lets y names got body Hbody Hgot). cbn [fv_exp fv_arms]. fsetdec.
    - destruct fs as [| sp [| h [| t fs']]]; try (cbn; fsetdec).
      assert (Hvar : forall z, List.In z (sp :: h :: t :: fs') -> y `notin` fv_exp (e_fvar_f z)).
      { intros z Hz. cbn [fv_exp]. intros H. apply AtomSetImpl.singleton_1 in H.
        apply Hfs. rewrite <- H. exact Hz. }
      assert (Hinner : y `notin` fv_exp (mtree ro names body n fs' (e_fvar_f t) (got ++ [e_fvar_f h]))).
      { apply IH.
        - intros H. apply Hfs. right. right. right. exact H.
        - apply Hvar. right. right. left. reflexivity.
        - apply Forall_app. split; [ exact Hgot | ].
          constructor; [ apply Hvar; right; left; reflexivity | constructor ]. }
      pose proof (Hvar sp (or_introl eq_refl)) as Hsp.
      set (second := e_let (e_proj (e_fvar_f sp) 1) (close_exp t (mtree ro names body n fs' (e_fvar_f t) (got ++ [e_fvar_f h])))).
      assert (Hsecond : y `notin` fv_exp second).
      { pose proof (notin_close t y _ Hinner). unfold second. cbn [fv_exp] in *. fsetdec. }
      set (first := e_let (e_proj (e_fvar_f sp) 0) (close_exp h second)).
      assert (Hfirst : y `notin` fv_exp first).
      { pose proof (notin_close h y _ Hsecond). unfold first. cbn [fv_exp] in *. fsetdec. }
      pose proof (notin_close sp y _ Hfirst). unfold link_bind. fold second first.
      cbn [fv_exp fv_arms]. fsetdec.
  Qed.

  (* The [Link] arm of the tree on a list cell: the item and the rest take the
     places of [h] and [t] in what the arm goes on with. *)
  Lemma link_arm_runs : forall sp h t inner v vals,
    closed_value v -> Forall closed_value vals -> lc inner ->
    sp <> h -> sp <> t -> h <> t -> sp `notin` fv_exp inner ->
    multistep (open_exp_wrt_exp (link_bind sp h t inner) (link_payload w tge tgl v vals))
      (subst_exp (list_value vals) t (subst_exp v h inner)).
  Proof.
    intros sp h t inner v vals Hv Hvals Hinner Hsh Hst Hht Hsp.
    destruct (link_payload_closed w tge tgl v vals Hv Hvals) as (_ & Hplc & Hpfv).
    destruct (list_of_closed w tge tgl vals Hvals) as (Hl & Hllc & Hlfv).
    pose proof Hv as (Hvv & Hvlc & Hvfv).
    set (p := link_payload w tge tgl v vals) in *.
    assert (Hcloset : lc_at 1 (close_exp t inner)) by (apply (proj1 lc_close_mut); exact Hinner).
    set (second := e_let (e_proj (e_fvar_f sp) 1) (close_exp t inner)).
    assert (Hsecond : lc second) by exact (conj I Hcloset).
    set (first := e_let (e_proj (e_fvar_f sp) 0) (close_exp h second)).
    assert (Hfirst : lc first) by (split; [ exact I | apply (proj1 lc_close_mut); exact Hsecond ]).
    assert (Hsubst : subst_exp p sp first = e_let (e_proj p 0) (close_exp h (e_let (e_proj p 1) (close_exp t inner)))).
    { unfold first, second.
      change (subst_exp p sp (e_let (e_proj (e_fvar_f sp) 0) (close_exp h (e_let (e_proj (e_fvar_f sp) 1) (close_exp t inner)))))
        with (e_let (e_proj (subst_exp p sp (e_fvar_f sp)) 0)
                (subst_exp p sp (close_exp h (e_let (e_proj (e_fvar_f sp) 1) (close_exp t inner))))).
      rewrite subst_self, subst_close by auto.
      change (subst_exp p sp (e_let (e_proj (e_fvar_f sp) 1) (close_exp t inner)))
        with (e_let (e_proj (subst_exp p sp (e_fvar_f sp)) 1) (subst_exp p sp (close_exp t inner))).
      rewrite subst_self, subst_close by auto.
      rewrite (subst_exp_fresh_eq inner) by exact Hsp. reflexivity. }
    unfold link_bind. fold second first. rewrite open_close_subst by exact Hfirst.
    rewrite Hsubst.
    assert (Hrest : lc (e_let (e_proj p 1) (close_exp t inner)))
      by exact (conj Hplc Hcloset).
    eapply multistep_then.
    { apply multistep_let, multistep_one. unfold p, link_payload.
      apply st_projrec; [ repeat constructor; assumption | reflexivity ]. }
    eapply multistep_then; [ apply step_named; assumption | ].
    cbn [subst_exp]. rewrite (subst_closed v h p) by exact Hpfv.
    rewrite subst_close by auto.
    eapply multistep_then.
    { apply multistep_let, multistep_one. unfold p, link_payload.
      apply st_projrec; [ repeat constructor; assumption | reflexivity ]. }
    apply step_named; [ exact Hl | ].
    exact (proj1 (lc_subst_mut v h Hvlc) inner 0 Hinner).
  Qed.

  Lemma mtree_runs : forall ro names body,
    lc body ->
    forall n fs got vals,
    NoDup fs -> 3 * n <= List.length fs ->
    (forall y, List.In y fs -> ~ List.In y names /\ y `notin` fv_exp body) ->
    Forall closed_value got -> Forall closed_value vals ->
    let tree := mtree ro names body n fs (list_value vals) got in
    (fits_b (List.length vals) n (has_rest ro) = true ->
     multistep tree
       (lets (List.combine names
                (got ++ firstn n vals
                   ++ match ro with Some _ => [list_value (skipn n vals)] | None => [] end))
          body))
    /\ (fits_b (List.length vals) n (has_rest ro) = false ->
        exists stuck, multistep tree stuck /\ never_returns stuck).
  Proof.
    intros ro names body Hbody n.
    induction n as [| n IH]; intros fs got vals Hnodup Hlen Hfresh Hgot Hvals tree;
      pose proof (list_of_closed w tge tgl vals Hvals) as (Hl & Hllc & Hlfv);
      assert (Hgotlc : Forall lc got)
        by (eapply Forall_impl; [ | exact Hgot ]; intros a H; apply H);
      assert (Htrap : forall ars tg payload,
                value payload -> arms_find tg ars = None -> arms_default ars = Some diverge ->
                exists stuck,
                  multistep (e_match w (e_con w tg payload) ars) stuck /\ never_returns stuck)
        by (intros ars tg payload Hp Hf Hd; exists diverge;
            split; [ apply multistep_one; eapply st_match_else; eassumption
                   | exact diverge_never_returns ]).
    - unfold tree, fits_b. cbn [mtree firstn skipn]. destruct ro as [r | ]; cbn [has_rest andb].
      + rewrite orb_true_r. split; [ intros _; apply ms_refl | discriminate ].
      + rewrite orb_false_r. cbn [app]. rewrite app_nil_r.
        destruct vals as [| v vals]; cbn [Datatypes.length Nat.eqb].
        * split; [ intros _ | discriminate ].
          assert (Hleaf : lc (lets (List.combine names got) body)).
          { apply lc_lets; [ | exact Hbody ]. rewrite Forall_forall in *.
            intros [x e] Hin. exact (Hgotlc e (in_combine_r _ _ _ _ Hin)). }
          apply multistep_one. cbn [list_of].
          match goal with |- step _ ?leaf => rewrite <- (open_lc leaf e_unit Hleaf) end.
          eapply st_match_arm; [ constructor | ].
          cbn [arms_find]. rewrite Nat.eqb_refl. reflexivity.
        * split; [ discriminate | intros _ ]. cbn [list_of] in Hl |- *.
          inversion Hl; subst. apply Htrap; [ assumption | | reflexivity ].
          cbn [arms_find]. rewrite (proj2 (Nat.eqb_neq tgl tge)) by auto. reflexivity.
    - destruct fs as [| sp [| h [| t fs']]]; cbn [Datatypes.length] in Hlen; try lia.
      unfold tree. cbn [mtree].
      destruct vals as [| v vals].
      { split; [ unfold fits_b; cbn [Datatypes.length Nat.eqb Nat.leb orb];
                 rewrite andb_false_r; discriminate | intros _ ].
        cbn [list_of]. apply Htrap; [ constructor | | reflexivity ].
        cbn [arms_find]. rewrite (proj2 (Nat.eqb_neq tge tgl)) by exact Htags. reflexivity. }
      inversion Hvals as [| ? ? Hv Hvals']; subst.
      inversion Hnodup as [| ? ? Hsp Hnodup1]; subst.
      inversion Hnodup1 as [| ? ? Hh Hnodup2]; subst.
      inversion Hnodup2 as [| ? ? Ht Hnodup3]; subst.
      destruct (Hfresh sp (or_introl eq_refl)) as [Hspn Hspb].
      destruct (Hfresh h (or_intror (or_introl eq_refl))) as [Hhn Hhb].
      destruct (Hfresh t (or_intror (or_intror (or_introl eq_refl)))) as [Htn Htb].
      set (inner := mtree ro names body n fs' (e_fvar_f t) (got ++ [e_fvar_f h])%list).
      assert (Hinner : lc inner).
      { apply lc_mtree; [ exact Hbody | exact I | ].
        apply Forall_app. split; [ exact Hgotlc | constructor; [ exact I | constructor ] ]. }
      assert (Hneq : sp <> h /\ sp <> t /\ h <> t).
      { repeat split; intros ->.
        - apply Hsp. left. reflexivity.
        - apply Hsp. right. left. reflexivity.
        - apply Hh. left. reflexivity. }
      destruct Hneq as (Hsh & Hst & Hht).
      assert (Hspinner : sp `notin` fv_exp inner).
      { assert (Hvar : forall z, z <> sp -> sp `notin` fv_exp (e_fvar_f z)).
        { intros z Hz. cbn [fv_exp]. intros H. apply Hz. apply AtomSetImpl.singleton_1 in H. exact H. }
        apply notin_mtree; [ exact Hspb | intros H; apply Hsp; right; right; exact H | apply Hvar; auto | ].
        apply Forall_app. split; [ | constructor; [ apply Hvar; auto | constructor ] ].
        eapply Forall_impl; [ | exact Hgot ]. intros a (_ & _ & Ha). apply notin_closed, Ha. }
      pose proof (list_of_closed w tge tgl vals Hvals') as (Hl' & Hllc' & Hlfv').
      assert (Hstep : multistep
                (e_match w (list_value (v :: vals))
                   (arms_cons tgl (link_bind sp h t inner) (arms_else diverge)))
                (mtree ro names body n fs' (list_value vals) (got ++ [v])%list)).
      { eapply multistep_then.
        { apply multistep_one. cbn [list_of].
          eapply st_match_arm with (body := link_bind sp h t inner).
          - exact (proj1 (link_payload_closed w tge tgl v vals Hv Hvals')).
          - cbn [arms_find]. rewrite Nat.eqb_refl. reflexivity. }
        fold (link_payload w tge tgl v vals).
        eapply multistep_then; [ apply link_arm_runs; assumption | ].
        pose proof Hv as (Hvv & Hvlc & Hvfv).
        assert (Hfs' : ~ List.In h fs' /\ ~ List.In t fs').
        { split; [ intros H; apply Hh; right; exact H | exact Ht ]. }
        destruct Hfs' as [Hhfs Htfs].
        unfold inner. rewrite (subst_mtree v h) by assumption.
        rewrite (subst_mtree (list_value vals) t) by assumption.
        assert (Hvar : forall (u : exp) (y z : termvar), z <> y -> subst_exp u y (e_fvar_f z) = e_fvar_f z).
        { intros u y z Hz. apply subst_exp_fresh_eq. cbn [fv_exp]. intros H.
          apply Hz. apply AtomSetImpl.singleton_1 in H. exact H. }
        rewrite (Hvar v h t) by auto.
        rewrite (subst_self (list_value vals) t).
        replace (List.map (subst_exp (list_value vals) t)
                   (List.map (subst_exp v h) (got ++ [e_fvar_f h])))
          with (got ++ [v])%list; [ apply ms_refl | ].
        rewrite !List.map_app. cbn [List.map].
        rewrite (subst_self v h).
        rewrite (subst_closed (list_value vals) t v) by exact Hvfv. f_equal.
        rewrite List.map_map. rewrite <- (List.map_id got) at 1. apply List.map_ext_in.
        intros a Ha. rewrite Forall_forall in Hgot. destruct (Hgot a Ha) as (_ & _ & Hafv).
        rewrite (subst_closed v h a) by exact Hafv. symmetry. apply subst_closed, Hafv. }
      destruct (IH fs' (got ++ [v])%list vals) as [Hfit Hfail].
      + exact Hnodup3.
      + lia.
      + intros y Hy. apply Hfresh. right. right. right. exact Hy.
      + apply Forall_app. split; [ exact Hgot | constructor; [ exact Hv | constructor ] ].
      + exact Hvals'.
      + change (fits_b (List.length (v :: vals)) (S n) (has_rest ro))
          with (fits_b (List.length vals) n (has_rest ro)).
        split; intros H.
        * eapply multistep_then; [ exact Hstep | ].
          cbn [firstn skipn]. specialize (Hfit H). rewrite <- (List.app_assoc got [v]) in Hfit. exact Hfit.
        * destruct (Hfail H) as (stuck & Hs & Hn). exists stuck. split; [ | exact Hn ].
          exact (multistep_then _ _ _ Hstep Hs).
  Qed.

  (* ---- the bindings ---- *)

  Definition rest_given (ro : option termvar) : bool :=
    match ro with Some _ => true | None => false end.

  Lemma subst_chain_binds : forall u y ro d xs cs scr,
    fv_exp u [=] empty -> ~ List.In y cs ->
    List.map (fun p => (fst p, subst_exp u y (snd p))) (chain_binds w tge tgl xs ro cs d scr)
    = chain_binds w tge tgl xs ro cs d (subst_exp u y scr).
  Proof.
    intros u y ro d xs. induction xs as [| x xs IH]; intros cs scr Hu Hy;
      [ | destruct cs as [| c cs] ];
      cbn [chain_binds]; try (destruct ro; reflexivity).
    assert (Hc : subst_exp u y (e_fvar_f c) = e_fvar_f c).
    { apply subst_exp_fresh_eq. cbn [fv_exp]. intros H. apply Hy. left.
      apply AtomSetImpl.singleton_1 in H. exact H. }
    assert (Hcell : subst_exp u y (cell_term w tgl scr) = cell_term w tgl (subst_exp u y scr))
      by reflexivity.
    assert (Hhead : subst_exp u y (e_proj (e_fvar_f c) 0) = e_proj (e_fvar_f c) 0)
      by (change (e_proj (subst_exp u y (e_fvar_f c)) 0 = e_proj (e_fvar_f c) 0); rewrite Hc; reflexivity).
    assert (Htail : subst_exp u y (e_proj (e_fvar_f c) 1) = e_proj (e_fvar_f c) 1)
      by (change (e_proj (subst_exp u y (e_fvar_f c)) 1 = e_proj (e_fvar_f c) 1); rewrite Hc; reflexivity).
    cbn [List.map fst snd]. rewrite Hcell, Hhead.
    rewrite IH by (auto; intros H; apply Hy; right; exact H).
    rewrite Htail. reflexivity.
  Qed.

  Lemma chain_keys : forall ro d xs cs scr y,
    List.length cs = List.length xs ->
    List.In y (List.map fst (chain_binds w tge tgl xs ro cs d scr)) ->
    List.In y cs \/ List.In y xs \/ ro = Some y \/ (ro = None /\ y = d).
  Proof.
    intros ro d xs. induction xs as [| x xs IH]; intros cs scr y Hlen H.
    - cbn [chain_binds] in H. destruct ro; cbn [List.map fst] in H; destruct H as [<- | []]; auto.
    - destruct cs as [| c cs]; [ discriminate Hlen | ].
      cbn [chain_binds List.map fst] in H. destruct H as [<- | [<- | H]].
      + left. left. reflexivity.
      + right. left. left. reflexivity.
      + apply IH in H; [ | cbn in Hlen; congruence ].
        destruct H as [H | [H | H]]; [ left; right | right; left; right | right; right ]; exact H.
  Qed.

  Lemma open_head : forall p v, lc p ->
    open_exp_wrt_exp
      (e_let (e_proj p 1) (e_rec (fs_cons 0 (e_fvar_b 1) (fs_cons 1 (e_fvar_b 0) fs_nil)))) v
    = e_let (e_proj p 1) (e_rec (fs_cons 0 v (fs_cons 1 (e_fvar_b 0) fs_nil))).
  Proof.
    intros p v H. unfold open_exp_wrt_exp.
    cbn [open_exp_wrt_exp_rec open_fields_wrt_exp_rec lt_eq_lt_dec].
    rewrite !(proj1 lc_at_open_id_mut p 0 H 0 v (Nat.le_0_l 0)).
    reflexivity.
  Qed.

  Lemma open_tail : forall v tl, lc v ->
    open_exp_wrt_exp (e_rec (fs_cons 0 v (fs_cons 1 (e_fvar_b 0) fs_nil))) tl
    = e_rec (fs_cons 0 v (fs_cons 1 tl fs_nil)).
  Proof.
    intros v tl H. unfold open_exp_wrt_exp.
    cbn [open_exp_wrt_exp_rec open_fields_wrt_exp_rec lt_eq_lt_dec].
    rewrite !(proj1 lc_at_open_id_mut v 0 H 0 tl (Nat.le_0_l 0)). reflexivity.
  Qed.

  Lemma chain_runs : forall ro d body xs cs scr vals,
    List.length cs = List.length xs ->
    NoDup (xs ++ match ro with Some r => [r] | None => [] end) ->
    NoDup (d :: cs) ->
    (forall y, List.In y (d :: cs) ->
       ~ List.In y (xs ++ match ro with Some r => [r] | None => [] end) /\ y `notin` fv_exp body) ->
    lc body -> lc scr -> Forall closed_value vals -> multistep scr (list_value vals) ->
    let chain := lets (chain_binds w tge tgl xs ro cs d scr) body in
    (fits_b (List.length vals) (List.length xs) (rest_given ro) = true ->
     multistep chain
       (bound (List.combine xs vals
                 ++ match ro with Some r => [(r, list_value (skipn (List.length xs) vals))] | None => [] end)
          body))
    /\ (fits_b (List.length vals) (List.length xs) (rest_given ro) = false ->
        exists stuck, multistep chain stuck /\ never_returns stuck).
  Proof.
    intros ro d body xs. revert body.
    induction xs as [| x xs IH]; intros body cs scr vals Hlen Hxs Hcs Hfresh Hbody Hlist Hvals Hrun chain.
    - destruct (list_of_closed w tge tgl vals Hvals) as (Hl & Hllc & Hlfv).
      destruct (Hfresh d (or_introl eq_refl)) as [_ Hd].
      unfold chain, fits_b. cbn [chain_binds Datatypes.length]. destruct ro as [r | ]; cbn [rest_given andb].
      + rewrite orb_true_r. split; [ intros _ | discriminate ].
        cbn [lets fold_right fst snd List.combine app skipn bound fold_left].
        eapply multistep_then; [ apply multistep_let; exact Hrun | ].
        apply step_named; assumption.
      + rewrite orb_false_r. cbn [lets fold_right fst snd List.combine app bound fold_left].
        assert (Hend : multistep (end_term w tge scr)
                         (e_match w (list_value vals) (arms_cons tge e_unit (arms_else diverge))))
          by (apply multistep_match; exact Hrun).
        destruct vals as [| v vals]; cbn [Datatypes.length Nat.eqb].
        * split; [ intros _ | discriminate ].
          eapply multistep_then; [ apply multistep_let; exact Hend | ].
          eapply multistep_then.
          { apply multistep_let, multistep_one. cbn [list_of].
            eapply st_match_arm; [ constructor | cbn [arms_find]; rewrite Nat.eqb_refl; reflexivity ]. }
          cbn [open_exp_wrt_exp open_exp_wrt_exp_rec].
          rewrite <- (subst_exp_fresh_eq body d e_unit Hd) at 2.
          apply step_named; [ constructor | exact Hbody ].
        * split; [ discriminate | intros _ ].
          eexists. split; [ | apply let_diverge_never_returns ].
          eapply multistep_then; [ apply multistep_let; exact Hend | ].
          apply multistep_let, multistep_one. cbn [list_of] in Hl |- *. inversion Hl; subst.
          eapply st_match_else; [ assumption | | reflexivity ].
          cbn [arms_find]. rewrite (proj2 (Nat.eqb_neq tgl tge)) by auto. reflexivity.
    - destruct cs as [| c cs]; [ discriminate Hlen | ].
      assert (Hlen' : List.length cs = List.length xs) by (cbn in Hlen; congruence).
      cbn [app] in Hxs. inversion Hxs as [| ? ? Hx Hxs']; subst.
      inversion Hcs as [| ? ? Hdc Hcs']; subst. inversion Hcs' as [| ? ? Hc Hcs'']; subst.
      destruct (Hfresh c (or_intror (or_introl eq_refl))) as [Hcn Hcb].
      set (rest := fun l => chain_binds w tge tgl xs ro cs d l).
      assert (Hrestlc : forall l, lc l -> lc (lets (rest l) body)).
      { intros l Hll. apply lc_lets; [ apply lc_chain_binds; exact Hll | exact Hbody ]. }
      set (named := e_let (e_proj (e_fvar_f c) 0) (close_exp x (lets (rest (e_proj (e_fvar_f c) 1)) body))).
      assert (Hnamed : lc named)
        by (split; [ exact I | apply (proj1 lc_close_mut), Hrestlc; exact I ]).
      assert (Hchain : chain = e_let (cell_term w tgl scr) (close_exp c named)) by reflexivity.
      rewrite Hchain.
      assert (Hcell : multistep (cell_term w tgl scr)
                        (e_match w (list_value vals)
                           (match cell_term w tgl scr with e_match _ _ ars => ars | _ => arms_nil end)))
        by (apply multistep_match; exact Hrun).
      cbn [cell_term] in Hcell.
      destruct vals as [| v vals].
      { split; [ unfold fits_b; cbn [Datatypes.length Nat.eqb Nat.leb orb];
                 rewrite andb_false_r; discriminate | intros _ ].
        eexists. split; [ | apply let_diverge_never_returns ].
        eapply multistep_then; [ apply multistep_let; exact Hcell | ].
        apply multistep_let, multistep_one. cbn [list_of].
        eapply st_match_else; [ constructor | | reflexivity ].
        cbn [arms_find]. rewrite (proj2 (Nat.eqb_neq tge tgl)) by exact Htags. reflexivity. }
      inversion Hvals as [| ? ? Hv Hvals']; subst. pose proof Hv as (Hvv & Hvlc & Hvfv).
      destruct (link_payload_closed w tge tgl v vals Hv Hvals') as (Hpv & Hplc & Hpfv).
      destruct (list_of_closed w tge tgl vals Hvals') as (Hl' & Hllc' & Hlfv').
      set (p := link_payload w tge tgl v vals) in *.
      assert (Hcx : c <> x) by (intros ->; apply Hcn; left; reflexivity).
      assert (Hxp : multistep (e_proj p 1) (list_value vals)).
      { apply multistep_one. unfold p, link_payload.
        destruct Hv as (? & ? & ?).
        apply st_projrec; [ repeat constructor; assumption | reflexivity ]. }
      assert (Hopened : multistep (e_let (cell_term w tgl scr) (close_exp c named))
                          (lets (rest (e_proj p 1)) (subst_exp v x body))).
      { eapply multistep_then; [ apply multistep_let; exact Hcell | ].
        eapply multistep_then.
        { apply multistep_let, multistep_one. cbn [list_of].
          eapply st_match_arm; [ exact Hpv | cbn [arms_find]; rewrite Nat.eqb_refl; reflexivity ]. }
        fold (link_payload w tge tgl v vals). fold p.
        replace (open_exp_wrt_exp _ p)
          with (e_let (e_proj p 0) (e_let (e_proj p 1) (e_rec (fs_cons 0 (e_fvar_b 1) (fs_cons 1 (e_fvar_b 0) fs_nil))))) by reflexivity.
        eapply multistep_then.
        { apply multistep_let. eapply multistep_then.
          { apply multistep_let, multistep_one. unfold p, link_payload.
            apply st_projrec; [ repeat constructor; assumption | reflexivity ]. }
          eapply multistep_then; [ apply multistep_one, st_letv; exact Hvv | ].
          rewrite open_head by exact Hplc.
          eapply multistep_then; [ apply multistep_let; exact Hxp | ].
          apply multistep_one, st_letv. exact Hl'. }
        rewrite open_tail by exact Hvlc. fold (link_payload w tge tgl v vals). fold p.
        eapply multistep_then; [ apply step_named; assumption | ].
        change (subst_exp p c named)
          with (e_let (e_proj (subst_exp p c (e_fvar_f c)) 0)
                  (subst_exp p c (close_exp x (lets (rest (e_proj (e_fvar_f c) 1)) body)))).
        rewrite subst_self, subst_close by auto.
        rewrite subst_lets; [ | exact Hpfv | exact Hplc | ].
        2: { intros H. apply chain_keys in H; [ | exact Hlen' ].
             destruct H as [H | [H | [H | [_ H]]]].
             - exact (Hc H).
             - apply Hcn. right. apply in_or_app. left. exact H.
             - apply Hcn. right. apply in_or_app. right. rewrite H. left. reflexivity.
             - apply Hdc. left. exact H. }
        unfold rest. rewrite subst_chain_binds by assumption.
        rewrite (subst_exp_fresh_eq body c) by exact Hcb.
        change (subst_exp p c (e_proj (e_fvar_f c) 1))
          with (e_proj (subst_exp p c (e_fvar_f c)) 1).
        rewrite subst_self.
        eapply multistep_then.
        { apply multistep_let, multistep_one. unfold p, link_payload.
          apply st_projrec; [ repeat constructor; assumption | reflexivity ]. }
        eapply multistep_then.
        { apply step_named; [ exact Hvv | ]. apply Hrestlc. exact Hplc. }
        rewrite subst_lets; [ | exact Hvfv | exact Hvlc | ].
        2: { intros H. apply chain_keys in H; [ | exact Hlen' ].
             destruct H as [H | [H | [H | [E H]]]].
             - apply Hcn. left. exfalso. destruct (Hfresh x (or_intror (or_intror H))) as [Hn _].
               apply Hn. left. reflexivity.
             - apply Hx. apply in_or_app. left. exact H.
             - apply Hx. apply in_or_app. right. rewrite H. left. reflexivity.
             - destruct (Hfresh d (or_introl eq_refl)) as [Hn _]. apply Hn. left. exact H. }
        rewrite subst_chain_binds; [ | exact Hvfv | ].
        2: { intros H. destruct (Hfresh x (or_intror (or_intror H))) as [Hn _].
             apply Hn. left. reflexivity. }
        cbn [subst_exp]. rewrite (subst_closed v x p) by exact Hpfv. apply ms_refl. }
      destruct (IH (subst_exp v x body) cs (e_proj p 1) vals) as [Hfit Hfail].
      + exact Hlen'.
      + exact Hxs'.
      + constructor; [ intros H; apply Hdc; right; exact H | exact Hcs'' ].
      + intros y Hy.
        assert (Hy' : List.In y (d :: c :: cs))
          by (destruct Hy as [<- | Hy]; [ left; reflexivity | right; right; exact Hy ]).
        destruct (Hfresh y Hy') as [Hn Hb]. split.
        * intros H. apply Hn. right. exact H.
        * pose proof (proj1 (fv_subst_mut v x) body) as Hfv. rewrite Hvfv in Hfv. fsetdec.
      + exact (proj1 (lc_subst_mut v x Hvlc) body 0 Hbody).
      + exact Hplc.
      + exact Hvals'.
      + exact Hxp.
      + change (fits_b (List.length (v :: vals)) (List.length (x :: xs)) (rest_given ro))
          with (fits_b (List.length vals) (List.length xs) (rest_given ro)).
        split; intros H.
        * eapply multistep_then; [ exact Hopened | exact (Hfit H) ].
        * destruct (Hfail H) as (stuck & Hs & Hn). exists stuck. split; [ | exact Hn ].
          exact (multistep_then _ _ _ Hopened Hs).
  Qed.

  (* ---- the two forms ---- *)

  (* What [D_destructure]'s list counterpart, [D_destr_list], denotes. *)
  Definition match_form (xs : list string) (ro : option string) (body : exp) (s : termvar)
    (fs : list termvar) (e : exp) : exp :=
    e_let e (close_exp s
      (ltree_or_unit var_of w tge tgl (Some diverge) fs (e_fvar_f s)
         [{| lr_items := xs; lr_rest := ro; lr_body := body |}] s)).

  (* What the links of [chain_links] are once nothing else is in the block. *)
  Definition chain_form (xs : list string) (ro : option string) (body : exp) (s : termvar)
    (cs : list termvar) (d : termvar) (e : exp) : exp :=
    lets ((s, e) :: chain_binds w tge tgl (List.map var_of xs) (option_map var_of ro) cs d
                      (e_fvar_f s)) body.

  Definition pattern_vars (xs : list string) (ro : option string) : list termvar :=
    List.map var_of (xs ++ match ro with Some r => [r] | None => [] end).

  Lemma taken_split : forall xs ro vals,
    fits_b (List.length vals) (List.length xs) (has_rest ro) = true ->
    List.combine (pattern_vars xs ro)
      (firstn (List.length xs) vals
         ++ match ro with Some _ => [list_value (skipn (List.length xs) vals)] | None => [] end)
    = taken w tge tgl var_of xs ro vals
    /\ List.map fst (taken w tge tgl var_of xs ro vals) = pattern_vars xs ro.
  Proof.
    intros xs ro vals. unfold pattern_vars, taken. rewrite List.map_app. revert vals.
    induction xs as [| x xs IH]; intros vals Hfit.
    - cbn [List.length firstn skipn List.map List.combine app].
      destruct ro; split; reflexivity.
    - destruct vals as [| v vals].
      { unfold fits_b in Hfit. cbn [List.length Nat.eqb Nat.leb] in Hfit.
        rewrite andb_false_r in Hfit. discriminate Hfit. }
      destruct (IH vals Hfit) as [Hc Hk].
      cbn [List.length firstn skipn List.map List.combine app fst].
      split; f_equal; assumption.
  Qed.

  Lemma taken_closed : forall xs ro vals,
    Forall closed_value vals ->
    Forall (fun p => closed_value (snd p)) (taken w tge tgl var_of xs ro vals).
  Proof.
    intros xs ro vals H. unfold taken. apply Forall_app. split.
    - rewrite Forall_forall in *. intros [x v] Hin. exact (H v (in_combine_r _ _ _ _ Hin)).
    - destruct ro; constructor; [ | constructor ]. cbn [snd]. apply list_of_closed.
      rewrite Forall_forall in *. intros v Hin. apply H.
      rewrite <- (firstn_skipn (List.length xs) vals). apply in_or_app. right. exact Hin.
  Qed.

  Section Both.

    Variables (xs : list string) (ro : option string) (body e : exp) (vals : list exp).
    Variables (s : termvar) (fs cs : list termvar) (d : termvar).
    Hypothesis Hbody : lc body.
    Hypothesis Hvals : Forall closed_value vals.
    Hypothesis Hruns : multistep e (list_value vals).
    Hypothesis Hnames : NoDup (pattern_vars xs ro).
    (* The freshness [D_destr_list] asks of its names, and [DK_chain_list] of its. *)
    Hypothesis Hfs : fresh_apart (fv_exp body `union` atoms_of (pattern_vars xs ro)) (s :: fs).
    Hypothesis Hfs_len : List.length fs = 3 * S (List.length xs).
    Hypothesis Hcs : fresh_apart (fv_exp body `union` atoms_of (pattern_vars xs ro)) (s :: d :: cs).
    Hypothesis Hcs_len : List.length cs = List.length xs.

    Lemma unnamed_fresh : forall y ns,
      fresh_apart (fv_exp body `union` atoms_of (pattern_vars xs ro)) ns -> List.In y ns ->
      ~ List.In y (pattern_vars xs ro) /\ y `notin` fv_exp body.
    Proof.
      intros y ns [_ H] Hin. specialize (H y Hin). split.
      - intros Hy. apply H. apply AtomSetImpl.union_3, in_atoms_of. exact Hy.
      - intros Hy. apply H. apply AtomSetImpl.union_2. exact Hy.
    Qed.

    (* Each form first binds the list, after which one reads it with [mtree] and
       the other with [chain_binds]. *)
    Lemma match_opens :
      multistep (match_form xs ro body s fs e)
        (mtree ro (pattern_vars xs ro) body (List.length xs) fs (list_value vals) []).
    Proof.
      destruct (list_of_closed w tge tgl vals Hvals) as (Hl & Hllc & Hlfv).
      destruct (unnamed_fresh s _ Hfs (or_introl eq_refl)) as [Hsn Hsb].
      assert (Hsfs : ~ List.In s fs) by (destruct Hfs as [Hn _]; inversion Hn; assumption).
      unfold match_form, ltree_or_unit, lstart. cbn [Datatypes.length List.seq List.combine List.map fst snd].
      rewrite (ltree_mtree 0 xs ro body (List.length xs) fs s []) by (cbn; lia).
      fold (pattern_vars xs ro). cbn [List.map].
      set (tree := mtree ro (pattern_vars xs ro) body (List.length xs) fs (e_fvar_f s) []).
      assert (Htree : lc tree) by (apply lc_mtree; [ exact Hbody | exact I | constructor ]).
      eapply multistep_then; [ apply multistep_let; exact Hruns | ].
      eapply multistep_then; [ apply step_named; assumption | ].
      unfold tree. rewrite subst_mtree by assumption. rewrite subst_self. apply ms_refl.
    Qed.

    Lemma chain_opens :
      multistep (chain_form xs ro body s cs d e)
        (lets (chain_binds w tge tgl (List.map var_of xs) (option_map var_of ro) cs d
                 (list_value vals)) body).
    Proof.
      destruct (list_of_closed w tge tgl vals Hvals) as (Hl & Hllc & Hlfv).
      destruct (unnamed_fresh s _ Hcs (or_introl eq_refl)) as [Hsn Hsb].
      assert (Hlen : List.length cs = List.length (List.map var_of xs))
        by (rewrite List.length_map; exact Hcs_len).
      assert (Hscd : ~ List.In s (d :: cs)) by (destruct Hcs as [Hn _]; inversion Hn; assumption).
      assert (Hpat : pattern_vars xs ro
                     = (List.map var_of xs
                          ++ match option_map var_of ro with Some r => [r] | None => [] end)%list)
        by (unfold pattern_vars; rewrite List.map_app; destruct ro; reflexivity).
      unfold chain_form.
      set (binds := chain_binds w tge tgl (List.map var_of xs) (option_map var_of ro) cs d
                      (e_fvar_f s)).
      change (lets ((s, e) :: binds) body) with (e_let e (close_exp s (lets binds body))).
      assert (Hbinds : lc (lets binds body))
        by (apply lc_lets; [ apply lc_chain_binds; exact I | exact Hbody ]).
      eapply multistep_then; [ apply multistep_let; exact Hruns | ].
      eapply multistep_then; [ apply step_named; assumption | ].
      rewrite subst_lets; [ | exact Hlfv | exact Hllc | ].
      2: { intros H. apply chain_keys in H; [ | exact Hlen ].
           destruct H as [H | [H | [H | [_ H]]]].
           - apply Hscd. right. exact H.
           - apply Hsn. rewrite Hpat. apply in_or_app. left. exact H.
           - apply Hsn. rewrite Hpat, H. apply in_or_app. right. left. reflexivity.
           - apply Hscd. left. symmetry. exact H. }
      unfold binds. rewrite subst_chain_binds;
        [ | exact Hlfv | intros H; apply Hscd; right; exact H ].
      rewrite subst_self, (subst_exp_fresh_eq body) by exact Hsb.
      apply ms_refl.
    Qed.

    Lemma tree_reads :
      (fits_b (List.length vals) (List.length xs) (has_rest ro) = true ->
       multistep (mtree ro (pattern_vars xs ro) body (List.length xs) fs (list_value vals) [])
         (lets (taken w tge tgl var_of xs ro vals) body))
      /\ (fits_b (List.length vals) (List.length xs) (has_rest ro) = false ->
          exists c,
            multistep (mtree ro (pattern_vars xs ro) body (List.length xs) fs (list_value vals) []) c
            /\ never_returns c).
    Proof.
      assert (Hfsn : NoDup fs) by (destruct Hfs as [Hn _]; inversion Hn; assumption).
      assert (Hdepth : 3 * List.length xs <= List.length fs) by (rewrite Hfs_len; lia).
      destruct (mtree_runs ro (pattern_vars xs ro) body Hbody (List.length xs) fs [] vals
                  Hfsn Hdepth (fun y Hy => unnamed_fresh y _ Hfs (or_intror Hy))
                  (Forall_nil _) Hvals) as [Hfit Hfail].
      split; [ | exact Hfail ].
      intros H.
      refine (eq_ind _ (fun b => multistep _ (lets b body)) (Hfit H) _ _).
      exact (proj1 (taken_split xs ro vals H)).
    Qed.

    Lemma binds_read :
      let reads := lets (chain_binds w tge tgl (List.map var_of xs) (option_map var_of ro) cs d
                           (list_value vals)) body in
      (fits_b (List.length vals) (List.length xs) (has_rest ro) = true ->
       multistep reads (bound (taken w tge tgl var_of xs ro vals) body))
      /\ (fits_b (List.length vals) (List.length xs) (has_rest ro) = false ->
          exists c, multistep reads c /\ never_returns c).
    Proof.
      destruct (list_of_closed w tge tgl vals Hvals) as (_ & Hllc & _).
      assert (Hlen : List.length cs = List.length (List.map var_of xs))
        by (rewrite List.length_map; exact Hcs_len).
      assert (Hcd : NoDup (d :: cs)) by (destruct Hcs as [Hn _]; inversion Hn; assumption).
      assert (Hnames' : NoDup (List.map var_of xs
                                 ++ match option_map var_of ro with Some r => [r] | None => [] end))
        by (destruct ro; unfold pattern_vars in Hnames; rewrite List.map_app in Hnames; exact Hnames).
      assert (Hfresh : forall y, List.In y (d :: cs) ->
                ~ List.In y (List.map var_of xs
                               ++ match option_map var_of ro with Some r => [r] | None => [] end)
                /\ y `notin` fv_exp body).
      { intros y Hy. pose proof (unnamed_fresh y _ Hcs (or_intror Hy)) as H.
        unfold pattern_vars in H. rewrite List.map_app in H. destruct ro; exact H. }
      assert (Hgiven : rest_given (option_map var_of ro) = has_rest ro)
        by (destruct ro; reflexivity).
      assert (Htaken : (List.combine (List.map var_of xs) vals
                          ++ match option_map var_of ro with
                             | Some r => [(r, list_value (skipn (List.length (List.map var_of xs)) vals))]
                             | None => []
                             end)%list = taken w tge tgl var_of xs ro vals)
        by (unfold taken; rewrite List.length_map; destruct ro; reflexivity).
      pose proof (chain_runs (option_map var_of ro) d body (List.map var_of xs) cs
                    (list_value vals) vals Hlen Hnames' Hcd Hfresh Hbody Hllc Hvals
                    (ms_refl _)) as [Hfit Hfail].
      rewrite Hgiven, List.length_map in Hfail. split; [ | exact Hfail ].
      intros H. rewrite <- Htaken. apply Hfit. rewrite Hgiven, List.length_map. exact H.
    Qed.

    (* A length the pattern takes: both reach the body with each name replaced by
       what it stands for. *)
    Theorem list_forms_fit :
      fits_b (List.length vals) (List.length xs) (has_rest ro) = true ->
      multistep (match_form xs ro body s fs e)
        (bound (taken w tge tgl var_of xs ro vals) body)
      /\ multistep (chain_form xs ro body s cs d e)
        (bound (taken w tge tgl var_of xs ro vals) body).
    Proof.
      intros Hfit. split.
      - eapply multistep_then; [ exact match_opens | ].
        eapply multistep_then; [ exact (proj1 tree_reads Hfit) | ].
        apply lets_runs.
        + apply taken_closed. exact Hvals.
        + rewrite (proj2 (taken_split xs ro vals Hfit)). exact Hnames.
        + exact Hbody.
      - eapply multistep_then; [ exact chain_opens | exact (proj1 binds_read Hfit) ].
    Qed.

    (* Any other length: neither form ever returns. *)
    Theorem list_forms_fail :
      fits_b (List.length vals) (List.length xs) (has_rest ro) = false ->
      exists m c,
        multistep (match_form xs ro body s fs e) m /\ never_returns m
        /\ multistep (chain_form xs ro body s cs d e) c /\ never_returns c.
    Proof.
      intros Hfit.
      destruct (proj2 tree_reads Hfit) as (m & Hm & Hmn).
      destruct (proj2 binds_read Hfit) as (c & Hc & Hcn).
      exists m, c.
      split; [ exact (multistep_then _ _ _ match_opens Hm) | split; [ exact Hmn | ] ].
      split; [ exact (multistep_then _ _ _ chain_opens Hc) | exact Hcn ].
    Qed.

  End Both.

End Forms.

(* ---- the links of a block ---- *)

Lemma in_order_suffix : forall a b, InOrder (a ++ b) -> InOrder b.
Proof.
  intros a b [Hnodup Hfree]. split.
  - unfold names in *. rewrite flat_map_app in Hnodup. exact (NoDup_app_remove_l _ _ Hnodup).
  - induction a as [| l a IH]; [ exact Hfree | ].
    destruct Hfree as [_ Hfree]. apply IH; [ | exact Hfree ].
    unfold names in *. cbn [app flat_map] in Hnodup. exact (NoDup_app_remove_l _ _ Hnodup).
Qed.

Lemma straight_values : forall binds ls t,
  straight (List.map val_link binds ++ ls) t = lets binds (straight ls t).
Proof.
  intros binds ls t. induction binds as [| [x v] binds IH]; [ reflexivity | ].
  change (lets ((x, v) :: binds) (straight ls t))
    with (e_let v (close_exp x (lets binds (straight ls t)))).
  rewrite <- IH. reflexivity.
Qed.

(* A block that begins with a list destructuring and names nothing across it
   reads as [chain_form] around what follows it, the same [assemble ls t] that
   [D_destr_list] puts in its [match]. *)
Theorem chain_links_in_order : forall var_of w tge tgl s cs d xs ro v ls t,
  InOrder (chain_links var_of w tge tgl s cs d xs ro v ++ ls) ->
  assemble (chain_links var_of w tge tgl s cs d xs ro v ++ ls) t
  = chain_form w tge tgl var_of xs ro (assemble ls t) s cs d v.
Proof.
  intros var_of w tge tgl s cs d xs ro v ls t H.
  rewrite (assemble_in_order _ _ H), (assemble_in_order ls t (in_order_suffix _ _ H)).
  exact (straight_values _ ls t).
Qed.
