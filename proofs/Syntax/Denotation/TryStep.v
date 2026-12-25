(* What the rewritten term of a [?] does, in the calculus's own reduction
   (ADR 0051). [take] is the match [untry] writes wherever it finds a mark: on
   a success it goes on with the payload ([take_success]), and on a failure its
   value is that failure, whatever was to follow ([take_failure]).
   [try_at_head] is the rewrite of a whole function whose body begins
   [x = p?], applied to each. Nothing here says that a term reaches a match
   placed deeper, after other operands or a branch. *)

From Stdlib Require Import List Bool Arith Lia.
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

(* ---- names under opening and closing ---- *)

Lemma fv_close_mut : forall x,
  (forall e k, fv_exp (close_exp_rec k x e) [<=] remove x (fv_exp e)) /\
  (forall fs k, fv_fields (close_fields_rec k x fs) [<=] remove x (fv_fields fs)) /\
  (forall ars k, fv_arms (close_arms_rec k x ars) [<=] remove x (fv_arms ars)).
Proof.
  intros x. apply exp_fields_mutind; intros;
    cbn [close_exp_rec close_fields_rec close_arms_rec fv_exp fv_fields fv_arms];
    try (match goal with |- context [?a == ?b] => destruct (a == b) end);
    cbn [fv_exp];
    repeat match goal with
           | H : forall k, fv_exp (close_exp_rec k x ?e) [<=] _ |- context [close_exp_rec ?j x ?e] =>
               specialize (H j)
           | H : forall k, fv_fields (close_fields_rec k x ?e) [<=] _ |- context [close_fields_rec ?j x ?e] =>
               specialize (H j)
           | H : forall k, fv_arms (close_arms_rec k x ?e) [<=] _ |- context [close_arms_rec ?j x ?e] =>
               specialize (H j)
           end;
    fsetdec.
Qed.

Lemma fv_open_mut : forall x,
  (forall e k, fv_exp (open_exp_wrt_exp_rec k (e_fvar_f x) e) [<=] add x (fv_exp e)) /\
  (forall fs k, fv_fields (open_fields_wrt_exp_rec k (e_fvar_f x) fs) [<=] add x (fv_fields fs)) /\
  (forall ars k, fv_arms (open_arms_wrt_exp_rec k (e_fvar_f x) ars) [<=] add x (fv_arms ars)).
Proof.
  intros x. apply exp_fields_mutind; intros;
    cbn [open_exp_wrt_exp_rec open_fields_wrt_exp_rec open_arms_wrt_exp_rec
         fv_exp fv_fields fv_arms];
    try (match goal with |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[|]|] end);
    cbn [fv_exp];
    repeat match goal with
           | H : forall k, fv_exp (open_exp_wrt_exp_rec k (e_fvar_f x) ?e) [<=] _
               |- context [open_exp_wrt_exp_rec ?j _ ?e] => specialize (H j)
           | H : forall k, fv_fields (open_fields_wrt_exp_rec k (e_fvar_f x) ?e) [<=] _
               |- context [open_fields_wrt_exp_rec ?j _ ?e] => specialize (H j)
           | H : forall k, fv_arms (open_arms_wrt_exp_rec k (e_fvar_f x) ?e) [<=] _
               |- context [open_arms_wrt_exp_rec ?j _ ?e] => specialize (H j)
           end;
    fsetdec.
Qed.

Lemma close_open_mut : forall x,
  (forall e k, x `notin` fv_exp e -> lc_at (S k) e ->
     close_exp_rec k x (open_exp_wrt_exp_rec k (e_fvar_f x) e) = e) /\
  (forall fs k, x `notin` fv_fields fs -> lcf_at (S k) fs ->
     close_fields_rec k x (open_fields_wrt_exp_rec k (e_fvar_f x) fs) = fs) /\
  (forall ars k, x `notin` fv_arms ars -> lca_at (S k) ars ->
     close_arms_rec k x (open_arms_wrt_exp_rec k (e_fvar_f x) ars) = ars).
Proof.
  intros x. apply exp_fields_mutind; intros;
    cbn [open_exp_wrt_exp_rec open_fields_wrt_exp_rec open_arms_wrt_exp_rec
         fv_exp fv_fields fv_arms lc_at lcf_at lca_at] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try (match goal with |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[|]|] end);
    cbn [close_exp_rec close_fields_rec close_arms_rec];
    try (match goal with |- context [?a == ?b] => destruct (a == b) end);
    try reflexivity; try (exfalso; lia); try (exfalso; fsetdec);
    try (match goal with |- context [if ?c then _ else _] => destruct c end; [ subst; reflexivity | contradiction ]);
    try (f_equal; match goal with IH : forall k, _ -> _ -> _ = _ |- _ => apply IH; [ fsetdec | assumption ] end).
Qed.

(* Opening what was just closed is substitution. *)
Lemma open_close_mut : forall x u,
  (forall e k, lc_at k e -> open_exp_wrt_exp_rec k u (close_exp_rec k x e) = subst_exp u x e) /\
  (forall fs k, lcf_at k fs ->
     open_fields_wrt_exp_rec k u (close_fields_rec k x fs) = subst_fields u x fs) /\
  (forall ars k, lca_at k ars ->
     open_arms_wrt_exp_rec k u (close_arms_rec k x ars) = subst_arms u x ars).
Proof.
  intros x u. apply exp_fields_mutind; intros;
    cbn [close_exp_rec close_fields_rec close_arms_rec subst_exp subst_fields subst_arms
         lc_at lcf_at lca_at] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try (match goal with |- context [?a == ?b] => destruct (a == b) end);
    cbn [open_exp_wrt_exp_rec open_fields_wrt_exp_rec open_arms_wrt_exp_rec];
    try (match goal with |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[|]|] end);
    try reflexivity; try (exfalso; lia);
    f_equal; match goal with IH : forall k, _ -> _ = _ |- _ => apply IH; assumption end.
Qed.

Lemma subst_close_mut : forall x z u,
  x <> z -> x `notin` fv_exp u -> lc u ->
  (forall e k, subst_exp u z (close_exp_rec k x e) = close_exp_rec k x (subst_exp u z e)) /\
  (forall fs k,
     subst_fields u z (close_fields_rec k x fs) = close_fields_rec k x (subst_fields u z fs)) /\
  (forall ars k,
     subst_arms u z (close_arms_rec k x ars) = close_arms_rec k x (subst_arms u z ars)).
Proof.
  intros x z u Hxz Hx Hu. apply exp_fields_mutind; intros;
    cbn [close_exp_rec close_fields_rec close_arms_rec subst_exp subst_fields subst_arms];
    try reflexivity;
    try (f_equal; match goal with IH : forall k, _ = _ |- _ => apply IH end).
  match goal with |- context [?y == x] => destruct (y == x) as [-> | Hne] end.
  - change (subst_exp u z (e_fvar_b k)) with (e_fvar_b k).
    replace (if x == z then u else e_fvar_f x) with (e_fvar_f x)
      by (destruct (x == z); [ contradiction | reflexivity ]).
    cbn [close_exp_rec].
    match goal with |- context [if ?c then _ else _] => destruct c end;
      [ reflexivity | contradiction ].
  - cbn [subst_exp]. match goal with |- context [?a == z] => destruct (a == z) end.
    + rewrite (proj1 close_fresh_mut u k x Hx). reflexivity.
    + cbn [close_exp_rec].
      match goal with |- context [?a == x] => destruct (a == x); [ contradiction | reflexivity ] end.
Qed.

Lemma open_close_subst : forall x u e,
  lc e -> open_exp_wrt_exp (close_exp x e) u = subst_exp u x e.
Proof. intros x u e H. exact (proj1 (open_close_mut x u) e 0 H). Qed.

Lemma notin_close : forall x y e, y `notin` fv_exp e -> y `notin` fv_exp (close_exp x e).
Proof. intros x y e H. pose proof (proj1 (fv_close_mut x) e 0). unfold close_exp. fsetdec. Qed.

Lemma lc_subst_mut : forall u z, lc u ->
  (forall e k, lc_at k e -> lc_at k (subst_exp u z e)) /\
  (forall fs k, lcf_at k fs -> lcf_at k (subst_fields u z fs)) /\
  (forall ars k, lca_at k ars -> lca_at k (subst_arms u z ars)).
Proof.
  intros u z Hu. apply exp_fields_mutind; intros;
    cbn [subst_exp subst_fields subst_arms lc_at lcf_at lca_at] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try (match goal with |- context [?a == z] => destruct (a == z) end);
    cbn [lc_at]; repeat split; auto.
  exact (lc_at_mono u 0 k (Nat.le_0_l k) Hu).
Qed.

Lemma multistep_then : forall a b c, multistep a b -> multistep b c -> multistep a c.
Proof.
  intros a b c H. induction H as [| e1 e2 e3 Hstep _ IH]; intros Hbc; [ exact Hbc | ].
  exact (ms_step e1 e2 c Hstep (IH Hbc)).
Qed.

Lemma fv_subst_mut : forall u z,
  (forall e, fv_exp (subst_exp u z e) [<=] fv_exp e `union` fv_exp u) /\
  (forall fs, fv_fields (subst_fields u z fs) [<=] fv_fields fs `union` fv_exp u) /\
  (forall ars, fv_arms (subst_arms u z ars) [<=] fv_arms ars `union` fv_exp u).
Proof.
  intros u z. apply exp_fields_mutind; intros;
    cbn [subst_exp subst_fields subst_arms fv_exp fv_fields fv_arms];
    try (match goal with |- context [?a == z] => destruct (a == z) end);
    cbn [fv_exp]; fsetdec.
Qed.

Lemma bare_has_try_mut :
  (forall e, has_try e = false -> bare e = false) /\
  (forall fs, has_try_fields fs = false -> bare_fields fs = false) /\
  (forall ars, has_try_arms ars = false -> bare_arms ars = false).
Proof.
  apply exp_fields_mutind; intros;
    cbn [has_try has_try_fields has_try_arms bare bare_fields bare_arms] in *;
    repeat match goal with H : (_ || _) = false |- _ => apply orb_false_iff in H as [? ?] end;
    try discriminate; try reflexivity; auto;
    repeat match goal with
           | IH : ?P = false -> _, H : ?P = false |- _ => rewrite (IH H); clear IH
           end;
    reflexivity.
Qed.

Lemma notin_closed : forall u x, fv_exp u [=] empty -> x `notin` fv_exp u.
Proof. intros u x H. rewrite H. apply AtomSetImpl.empty_1. Qed.

(* ---- the rewrite names nothing its input does not ---- *)

Definition within (s : atoms) (e : exp) : Prop := fv_exp e [<=] s.

Definition within_next (s : atoms) (n : next) : Prop :=
  match n with
  | N_answer => True
  | N_join j => j `in` s
  | N_then k => forall t av v, s [<=] t -> within t v -> within t (k av v)
  end.

Lemma within_mono : forall s t e, s [<=] t -> within s e -> within t e.
Proof. unfold within. intros s t e H He. fsetdec. Qed.

Lemma within_next_mono : forall s t n, s [<=] t -> within_next s n -> within_next t n.
Proof.
  intros s t [| j | k] H Hn; cbn [within_next] in *; [ exact I | fsetdec | ].
  intros r av v Hr. apply Hn. fsetdec.
Qed.

Lemma within_resume : forall s n av v,
  within_next s n -> within s v -> within s (resume n av v).
Proof.
  intros s [| j | k] av v Hn Hv; cbn [resume within_next] in *; [ exact Hv | | ].
  - unfold within in *. cbn [fv_exp]. fsetdec.
  - apply Hn; [ fsetdec | exact Hv ].
Qed.

Lemma within_close : forall s x e, within (add x s) e -> within s (close_exp x e).
Proof.
  unfold within, close_exp. intros s x e H. pose proof (proj1 (fv_close_mut x) e 0). fsetdec.
Qed.

Lemma within_open : forall s x e,
  within s e -> within (add x s) (open_exp_wrt_exp e (e_fvar_f x)).
Proof.
  unfold within, open_exp_wrt_exp. intros s x e H. pose proof (proj1 (fv_open_mut x) e 0). fsetdec.
Qed.

Lemma within_under : forall (f : atoms -> exp -> exp) av s b,
  (forall t av b, within t b -> within t (f av b)) ->
  within s b -> within s (under f av b).
Proof.
  intros f av s b Hf Hb. unfold under. apply within_close, Hf, within_open, Hb.
Qed.

Definition within_fields (s : atoms) (fs : fields) : Prop := fv_fields fs [<=] s.
Definition within_arms (s : atoms) (ars : arms) : Prop := fv_arms ars [<=] s.

Lemma within_map_fields : forall f s fs,
  (forall e, within s e -> within s (f e)) ->
  within_fields s fs -> within_fields s (map_fields f fs).
Proof.
  unfold within, within_fields. intros f s fs Hf.
  induction fs as [| l e fs IH | l e fs IH]; intros H; [ exact H | | ];
    cbn [map_fields fv_fields] in *;
    (assert (He : fv_exp (f e) [<=] s) by (apply Hf; fsetdec));
    (assert (Hr : fv_fields (map_fields f fs) [<=] s) by (apply IH; fsetdec));
    fsetdec.
Qed.

Lemma within_map_arms : forall f g s ars,
  (forall e, within s e -> within s (f e)) -> (forall e, within s e -> within s (g e)) ->
  within_arms s ars -> within_arms s (map_arms f g ars).
Proof.
  unfold within, within_arms. intros f g s ars Hf Hg.
  induction ars as [| e | tg e ars IH]; intros H; cbn [map_arms fv_arms] in *;
    [ exact H | apply Hf, H | ].
  assert (He : fv_exp (g e) [<=] s) by (apply Hg; fsetdec).
  assert (Hr : fv_arms (map_arms f g ars) [<=] s) by (apply IH; fsetdec).
  fsetdec.
Qed.

Lemma within_field_values : forall s fs,
  within_fields s fs -> Forall (within s) (field_values fs).
Proof.
  unfold within, within_fields. intros s fs.
  induction fs as [| l e fs IH | l e fs IH]; intros H; cbn [field_values fv_fields] in *;
    constructor; try (apply IH); fsetdec.
Qed.

Lemma within_refill : forall s fs vs,
  within_fields s fs -> Forall (within s) vs -> within_fields s (refill fs vs).
Proof.
  unfold within, within_fields. intros s fs.
  induction fs as [| l e fs IH | l e fs IH]; intros [| v vs] Hfs Hvs; cbn [refill fv_fields] in *;
    try exact Hfs; inversion Hvs; subst;
    (assert (Hr : fv_fields (refill fs vs) [<=] s) by (apply IH; [ fsetdec | assumption ]));
    fsetdec.
Qed.

Lemma within_split_parts : forall e ps build s,
  split_parts e = Some (ps, build) -> within s e ->
  Forall (within s) ps /\
  (forall t vs, s [<=] t -> Forall (within t) vs -> within t (build vs)).
Proof.
  intros e ps build s H He. destruct e; cbn [split_parts one_part two_parts] in H; try discriminate H;
    unfold one_part, two_parts in H; injection H as <- <-; unfold within in He;
    cbn [fv_exp] in He.
  all: split;
    [ repeat constructor; try (apply within_field_values; assumption); unfold within; fsetdec
    | intros t vs Hst Hvs ].
  all: try (unfold within; cbn [fv_exp]; apply within_refill;
            [ unfold within_fields; fsetdec | assumption ]).
  all: destruct vs as [| x [| y [| z vs]]];
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H end;
    unfold within in *; cbn [fv_exp]; fsetdec.
Qed.

Lemma within_each_part : forall go,
  (forall s av e n, within s e -> within_next s n -> within s (go av e n)) ->
  forall ps s av done k,
  Forall (within s) ps -> Forall (within s) done ->
  (forall t av vs, s [<=] t -> Forall (within t) vs -> within t (k av vs)) ->
  within s (each_part go ps av done k).
Proof.
  intros go Hgo. induction ps as [| p rest IH]; intros s av done k Hps Hdone Hk;
    cbn [each_part]; [ apply Hk; [ fsetdec | exact Hdone ] | ].
  inversion Hps as [| ? ? Hp Hrest]; subst.
  apply Hgo; [ exact Hp | ]. intros t av' v Hst Hv.
  assert (Hrest' : Forall (within t) rest)
    by (eapply Forall_impl; [ | exact Hrest ]; intros a; apply within_mono, Hst).
  assert (Hdone' : Forall (within t) done)
    by (eapply Forall_impl; [ | exact Hdone ]; intros a; apply within_mono, Hst).
  destruct (negb (existsb bare rest) || inert v).
  - apply IH; [ exact Hrest' | apply Forall_app; auto | ].
    intros r av2 vs Hr. apply Hk. fsetdec.
  - set (x := fresh av'). unfold within. cbn [fv_exp].
    apply AtomSetProperties.union_subset_3; [ exact Hv | ].
    apply within_close. apply IH.
    + eapply Forall_impl; [ | exact Hrest' ]. intros a. apply within_mono. fsetdec.
    + apply Forall_app. split.
      * eapply Forall_impl; [ | exact Hdone' ]. intros a. apply within_mono. fsetdec.
      * repeat constructor. unfold within. cbn [fv_exp]. fsetdec.
    + intros r av2 vs Hr. apply Hk. fsetdec.
Qed.

Lemma within_branching : forall s av n build,
  within_next s n ->
  (forall t av n, s [<=] t -> within_next t n -> within t (build av n)) ->
  within s (branching av n build).
Proof.
  intros s av [| j | k] build Hn Hbuild; cbn [branching];
    try (apply Hbuild; [ fsetdec | exact Hn ]).
  set (x := fresh av). set (j := fresh (add x av)).
  unfold within. cbn [fv_exp]. apply AtomSetProperties.union_subset_3.
  - apply within_close. apply Hn; [ fsetdec | unfold within; cbn [fv_exp]; fsetdec ].
  - apply within_close. apply Hbuild; [ fsetdec | cbn [within_next]; fsetdec ].
Qed.

Section Rewritten.

  Variable W : wrappers.

  Lemma within_take : forall s result av v n,
    within s v -> within_next s n -> within s (take W result av v n).
  Proof.
    intros s result av v n Hv Hn. unfold take. destruct (W result) as [w [fail ok]].
    set (a := fresh av). set (y := fresh (add a av)).
    assert (Hslot : forall body, within (add y s) body ->
              within s (close_exp a (e_let (e_proj (e_fvar_f a) 0) (close_exp y body)))).
    { intros body Hbody. apply within_close. unfold within. cbn [fv_exp].
      apply AtomSetProperties.union_subset_3; [ fsetdec | ].
      apply within_close. eapply within_mono; [ | exact Hbody ]. fsetdec. }
    assert (Hok : within s (close_exp a (e_let (e_proj (e_fvar_f a) 0)
                    (close_exp y (resume n (add y (add a av)) (e_fvar_f y)))))).
    { apply Hslot. apply within_resume.
      - eapply within_next_mono; [ | exact Hn ]. fsetdec.
      - unfold within. cbn [fv_exp]. fsetdec. }
    assert (Hfail : within s
              (if result
               then close_exp a (e_let (e_proj (e_fvar_f a) 0)
                      (close_exp y (e_con w fail (e_rec (fs_cons 0 (e_fvar_f y) fs_nil)))))
               else close_exp a (e_con w fail e_unit))).
    { destruct result.
      - apply Hslot. unfold within. cbn [fv_exp fv_fields]. fsetdec.
      - apply within_close. unfold within. cbn [fv_exp]. fsetdec. }
    unfold within in *. cbn [fv_exp fv_arms]. fsetdec.
  Qed.

  Lemma within_rewrite : forall fuel,
    (forall s av e, within s e -> within s (visit W fuel av e)) /\
    (forall s av e n, within s e -> within_next s n -> within s (go W fuel av e n)).
  Proof.
    induction fuel as [| f [IHv IHg]].
    { split; [ intros s av e H; exact H | intros s av e n He Hn; apply within_resume; assumption ]. }
    assert (Hbody : forall s av b, within s b ->
              within s (if bare b then go W f av b N_answer else visit W f av b)).
    { intros s av b Hb. destruct (bare b); [ apply IHg; [ exact Hb | exact I ] | apply IHv, Hb ]. }
    assert (Hgroup : forall s x av fs, within_fields s fs ->
              within_fields s (close_fields_rec 0 x
                (map_fields
                   (fun m => if bare m then go W f av m N_answer else visit W f av m)
                   (open_fields_wrt_exp_rec 0 (e_fvar_f x) fs)))).
    { intros s x av fs Hfs.
      assert (Hm : within_fields (add x s)
                     (map_fields
                        (fun m => if bare m then go W f av m N_answer else visit W f av m)
                        (open_fields_wrt_exp_rec 0 (e_fvar_f x) fs))).
      { apply within_map_fields; [ intros e; apply Hbody | ].
        unfold within_fields in *. pose proof (proj1 (proj2 (fv_open_mut x)) fs 0). fsetdec. }
      unfold within_fields in *.
      match goal with |- fv_fields (close_fields_rec 0 x ?m) [<=] _ =>
        pose proof (proj1 (proj2 (fv_close_mut x)) m 0) end.
      fsetdec. }
    split.
    - intros s av e He.
      destruct e; cbn [visit]; try exact He; unfold within in He; cbn [fv_exp] in He.
      all: try (assert (H1 : within s e) by (unfold within; fsetdec)).
      all: try (assert (H2 : within s e1) by (unfold within; fsetdec)).
      all: try (assert (H3 : within s e2) by (unfold within; fsetdec)).
      all: try (assert (H4 : within s e3) by (unfold within; fsetdec)).
      all: unfold within; cbn [fv_exp].
      all: repeat apply AtomSetProperties.union_subset_3.
      all: try (apply IHv; assumption).
      all: try (apply within_under; [ intros t av0 b0; first [ apply Hbody | apply IHv ] | assumption ]).
      + apply Hgroup. unfold within_fields. fsetdec.
      + apply within_map_fields; [ intros m; apply IHv | unfold within_fields; fsetdec ].
      + apply within_map_arms;
          [ intros m; apply IHv
          | intros m; apply within_under; intros t av0 b0; apply IHv
          | unfold within_arms; fsetdec ].
    - intros s av e n He Hn. cbn [go].
      destruct (negb (bare e)); [ apply within_resume; [ exact Hn | apply IHv, He ] | ].
      assert (Hparts : within s (match split_parts e with
                                 | Some (ps, build) =>
                                     each_part (go W f) ps av [] (fun av vs => resume n av (build vs))
                                 | None => resume n av (visit W f av e)
                                 end)).
      { destruct (split_parts e) as [[ps build] |] eqn:E;
          [ | apply within_resume; [ exact Hn | apply IHv, He ] ].
        destruct (within_split_parts _ _ _ _ E He) as [Hps Hbuild].
        apply within_each_part; [ exact IHg | exact Hps | constructor | ].
        intros t av' vs Hst Hvs.
        apply within_resume; [ exact (within_next_mono s t n Hst Hn) | apply Hbuild; assumption ]. }
      destruct e; try exact Hparts; clear Hparts; unfold within in He; cbn [fv_exp] in He.
      + (* let *)
        apply IHg; [ unfold within; fsetdec | ]. intros t av' v Hst Hv.
        unfold within. cbn [fv_exp]. apply AtomSetProperties.union_subset_3; [ exact Hv | ].
        apply within_close, IHg.
        * apply within_open. unfold within. fsetdec.
        * eapply within_next_mono; [ | exact Hn ]. fsetdec.
      + (* letrec *)
        unfold within. cbn [fv_exp]. apply AtomSetProperties.union_subset_3.
        * apply Hgroup. unfold within_fields. fsetdec.
        * apply within_close, IHg.
          -- apply within_open. unfold within. fsetdec.
          -- eapply within_next_mono; [ | exact Hn ]. fsetdec.
      + (* if *)
        apply IHg; [ unfold within; fsetdec | ]. intros t av' v Hst Hv.
        assert (H2 : within t e2) by (unfold within; fsetdec).
        assert (H3 : within t e3) by (unfold within; fsetdec).
        assert (Hn' : within_next t n) by (exact (within_next_mono s t n Hst Hn)).
        destruct (bare e2 || bare e3).
        * apply within_branching; [ exact Hn' | ]. intros r av'' n' Hr Hnr.
          unfold within. cbn [fv_exp]. repeat apply AtomSetProperties.union_subset_3.
          -- unfold within in Hv. fsetdec.
          -- apply IHg; [ eapply within_mono; eassumption | exact Hnr ].
          -- apply IHg; [ eapply within_mono; eassumption | exact Hnr ].
        * apply within_resume; [ exact Hn' | ].
          unfold within. cbn [fv_exp]. repeat apply AtomSetProperties.union_subset_3;
            [ exact Hv | apply IHv, H2 | apply IHv, H3 ].
      + (* match *)
        apply IHg; [ unfold within; fsetdec | ]. intros t av' v Hst Hv.
        assert (Ha : within_arms t ars) by (unfold within_arms; fsetdec).
        assert (Hn' : within_next t n) by (exact (within_next_mono s t n Hst Hn)).
        destruct (bare_arms ars).
        * apply within_branching; [ exact Hn' | ]. intros r av'' n' Hr Hnr.
          unfold within. cbn [fv_exp]. apply AtomSetProperties.union_subset_3;
            [ unfold within in Hv; fsetdec | ].
          apply within_map_arms.
          -- intros m Hm. apply IHg; assumption.
          -- intros m Hm. unfold under. apply within_close, IHg;
               [ apply within_open, Hm | eapply within_next_mono; [ | exact Hnr ]; fsetdec ].
          -- unfold within_arms in *. fsetdec.
        * apply within_resume; [ exact Hn' | ].
          unfold within. cbn [fv_exp]. apply AtomSetProperties.union_subset_3; [ exact Hv | ].
          apply within_map_arms;
            [ intros m; apply IHv
            | intros m; apply within_under; intros r av0 b0; apply IHv
            | exact Ha ].
      + (* a result's mark *)
        apply IHg; [ exact He | ]. intros t av' v Hst Hv.
        apply within_take; [ exact Hv | exact (within_next_mono s t n Hst Hn) ].
      + (* an option's mark *)
        apply IHg; [ exact He | ]. intros t av' v Hst Hv.
        apply within_take; [ exact Hv | exact (within_next_mono s t n Hst Hn) ].
  Qed.

  (* A function body with no mark comes back as it was. *)
  Lemma visit_unmarked : forall fuel av e,
    has_try e = false -> within av e -> lc e -> visit W fuel av e = e.
  Proof.
    induction fuel as [| f IH]; [ reflexivity | ].
    pose proof (proj1 bare_has_try_mut) as Hmarks.
    assert (Hunder : forall av b, has_try b = false -> within av b -> lc_at 1 b ->
              under (visit W f) av b = b).
    { intros av b Hb Hw Hlc. unfold under. set (x := fresh av).
      rewrite IH; [ | rewrite has_try_open; exact Hb | apply within_open, Hw
                    | exact (lc_open_var b x Hlc) ].
      apply (proj1 (close_open_mut x)); [ | exact Hlc ].
      intros Hin. apply (proj2_sig (atom_fresh av)). apply Hw, Hin. }
    intros av e He Hw Hlc.
    destruct e; cbn [visit]; try reflexivity; cbn [has_try] in He; try discriminate He;
      repeat match goal with H : (_ || _) = false |- _ => apply orb_false_iff in H as [? ?] end;
      unfold within in Hw; cbn [fv_exp] in Hw; unfold lc, lcf, lca in Hlc; cbn [lc_at] in Hlc;
      repeat match goal with H : _ /\ _ |- _ => destruct H end.
    all: try (assert (W1 : within av e) by (unfold within; fsetdec)).
    all: try (assert (W2 : within av e1) by (unfold within; fsetdec)).
    all: try (assert (W3 : within av e2) by (unfold within; fsetdec)).
    all: try (assert (W4 : within av e3) by (unfold within; fsetdec)).
    all: repeat match goal with
                | |- context [visit _ _ ?c ?a] => rewrite (IH c a) by assumption
                | |- context [under _ ?c ?a] => rewrite (Hunder c a) by assumption
                end; try reflexivity.
    - (* abs *)
      f_equal. unfold under. set (x := fresh av).
      rewrite Hmarks by (rewrite has_try_open; exact He).
      rewrite IH; [ | rewrite has_try_open; exact He | apply within_open, W1
                    | apply lc_open_var; assumption ].
      apply (proj1 (close_open_mut x)); [ | assumption ].
      intros Hin. apply (proj2_sig (atom_fresh av)). apply W1, Hin.
    - (* letrec *)
      set (x := fresh av).
      assert (Hfields : forall gs, has_try_fields gs = false -> fv_fields gs [<=] add x av ->
                lcf_at 0 gs ->
                map_fields
                  (fun m => if bare m then go W f (add x av) m N_answer else visit W f (add x av) m)
                  gs = gs).
      { induction gs as [| l a gs IHgs | l a gs IHgs]; intros Hg Hfv Hcl; [ reflexivity | | ];
          cbn [has_try_fields fv_fields map_fields lcf_at] in *;
          apply orb_false_iff in Hg as [Ha Hg]; destruct Hcl as [Hcla Hcl];
          rewrite (Hmarks a Ha), (IH (add x av) a Ha)
            by first [ assumption | unfold within; fsetdec ];
          rewrite IHgs by first [ assumption | fsetdec ]; reflexivity. }
      rewrite Hfields.
      + f_equal. apply (proj1 (proj2 (close_open_mut x))); [ | assumption ].
        intros Hin. apply (proj2_sig (atom_fresh av)). apply Hw. fold (fresh av). fold x.
        apply AtomSetImpl.union_2. exact Hin.
      + rewrite (proj1 (proj1 (proj2 (marks_open_mut x)) fs 0)). assumption.
      + pose proof (proj1 (proj2 (fv_open_mut x)) fs 0). fsetdec.
      + apply (proj1 (proj2 open_lc_at_mut)). assumption.
    - (* record *)
      f_equal.
      assert (Hfields : forall gs, has_try_fields gs = false -> fv_fields gs [<=] av ->
                lcf_at 0 gs -> map_fields (visit W f av) gs = gs).
      { induction gs as [| l a gs IHgs | l a gs IHgs]; intros Hg Hfv Hcl; [ reflexivity | | ];
          cbn [has_try_fields fv_fields map_fields lcf_at] in *;
          apply orb_false_iff in Hg as [Ha Hg]; destruct Hcl as [Hcla Hcl];
          rewrite (IH av a Ha) by first [ assumption | unfold within; fsetdec ];
          rewrite IHgs by first [ assumption | fsetdec ]; reflexivity. }
      apply Hfields; assumption.
    - (* match *)
      f_equal.
      assert (Harms : forall bs, has_try_arms bs = false -> fv_arms bs [<=] av ->
                lca_at 0 bs -> map_arms (visit W f av) (under (visit W f) av) bs = bs).
      { induction bs as [| a | tg a bs IHbs]; intros Hb Hfv Hcl;
          cbn [has_try_arms fv_arms map_arms lca_at] in *;
          [ reflexivity | rewrite (IH av a Hb) by first [ assumption | exact Hfv ]; reflexivity | ].
        apply orb_false_iff in Hb as [Ha Hb]. destruct Hcl as [Hcla Hcl].
        rewrite (Hunder av a Ha) by first [ assumption | unfold within; fsetdec ].
        rewrite IHbs by first [ assumption | fsetdec ]. reflexivity. }
      apply Harms; [ assumption | fsetdec | assumption ].
  Qed.

End Rewritten.

(* ---- what the matches do ---- *)

(* The payload of a success, or of a result's failure. *)
Definition held (p : exp) : exp := e_rec (fs_cons 0 p fs_nil).

(* An arm that reads the one slot of its payload into [y] and runs [body]. *)
Definition slot_arm (s y : termvar) (body : exp) : exp :=
  close_exp s (e_let (e_proj (e_fvar_f s) 0) (close_exp y body)).

Lemma slot_arm_steps : forall w w' tg ars s y p body,
  arms_find tg ars = Some (slot_arm s y body) ->
  value p -> lc p -> lc body -> s `notin` fv_exp body ->
  multistep (e_match w (e_con w' tg (held p)) ars) (subst_exp p y body).
Proof.
  intros w w' tg ars s y p body Harm Hvalue Hp Hbody Hs.
  assert (Hheld : value (held p)) by (apply v_rec, rv_cons; [ exact Hvalue | apply rv_nil ]).
  assert (Hlet : lc (e_let (e_proj (e_fvar_f s) 0) (close_exp y body)))
    by exact (conj I (lc_close_var _ y Hbody)).
  eapply ms_step; [ eapply st_match_arm; [ exact Hheld | exact Harm ] | ].
  unfold slot_arm. rewrite open_close_subst by exact Hlet. cbn [subst_exp].
  destruct (s == s) as [_ | N]; [ | contradiction ].
  rewrite (subst_exp_fresh_eq (close_exp y body) s) by (apply notin_close, Hs).
  eapply ms_step.
  { apply st_let1. apply st_projrec; [ apply rv_cons; [ exact Hvalue | apply rv_nil ] | reflexivity ]. }
  eapply ms_step; [ apply st_letv, Hvalue | ].
  rewrite open_close_subst by exact Hbody. apply ms_refl.
Qed.

(* ---- a [?] at the head of a function ---- *)

Definition mark (result : bool) (e : exp) : exp := if result then e_fold e else e_unfold e.

(* What a failure holds: a result's error, or nothing. *)
Definition failure_holds (result : bool) (error : exp) : exp :=
  if result then held error else e_unit.

(* The match itself, wherever [untry] puts it and whatever [n] follows. *)

Lemma take_failure : forall W result w fail ok av error n,
  W result = (w, (fail, ok)) -> value error -> lc error ->
  let failed := e_con w fail (failure_holds result error) in
  multistep (take W result av failed n) failed.
Proof.
  intros W result w fail ok av error n HW Hvalue Hlc failed. unfold take. rewrite HW.
  set (s := fresh av). set (y := fresh (add s av)).
  assert (Hsy : s <> y).
  { intros E. apply (proj2_sig (atom_fresh (add s av))). fold (fresh (add s av)). fold y.
    rewrite <- E. apply AtomSetImpl.add_1. reflexivity. }
  assert (Hfind : forall a b, arms_find fail (arms_cons fail a (arms_cons ok b arms_nil)) = Some a)
    by (intros a b; cbn [arms_find]; rewrite Nat.eqb_refl; reflexivity).
  unfold failed, failure_holds. destruct result.
  - eapply multistep_then.
    { eapply slot_arm_steps; [ apply Hfind | exact Hvalue | exact Hlc | exact (conj I I) | ].
      cbn [fv_exp fv_fields]. intros Hin.
      apply AtomSetImpl.union_1 in Hin as [Hin | Hin]; [ | exact (AtomSetImpl.empty_1 Hin) ].
      exact (Hsy (eq_sym (AtomSetImpl.singleton_1 Hin))). }
    cbn [subst_exp subst_fields]. destruct (y == y); [ apply ms_refl | contradiction ].
  - eapply ms_step.
    { eapply st_match_arm; [ apply v_unit | apply Hfind ]. }
    unfold close_exp. cbn [close_exp_rec]. apply ms_refl.
Qed.

Lemma take_success : forall W result w fail ok av p n,
  W result = (w, (fail, ok)) -> fail <> ok -> value p -> lc p ->
  let s := fresh av in
  let y := fresh (add s av) in
  let follows := resume n (add y (add s av)) (e_fvar_f y) in
  lc follows -> s `notin` fv_exp follows ->
  multistep (take W result av (e_con w ok (held p)) n) (subst_exp p y follows).
Proof.
  intros W result w fail ok av p n HW Hne Hvalue Hp s y follows Hlc Hs.
  unfold take. rewrite HW. eapply slot_arm_steps; try eassumption.
  cbn [arms_find]. rewrite (proj2 (Nat.eqb_neq ok fail)) by congruence.
  rewrite Nat.eqb_refl. reflexivity.
Qed.

(* The rewrite's own equations, for the shapes a function's head takes. *)
Lemma visit_abs : forall W f av b,
  visit W (S f) av (e_abs b) =
  e_abs (under (fun av b => if bare b then go W f av b N_answer else visit W f av b) av b).
Proof. reflexivity. Qed.

Lemma go_let_mark : forall W result f av a b n,
  go W (S f) av (e_let (mark result a) b) n =
  go W f av (mark result a) (N_then (fun av v =>
    let x := fresh av in
    e_let v (close_exp x (go W f (add x av) (open_exp_wrt_exp b (e_fvar_f x)) n)))).
Proof. intros W [|]; reflexivity. Qed.

Lemma go_mark : forall W result f av a n,
  go W (S f) av (mark result a) n = go W f av a (N_then (fun av v => take W result av v n)).
Proof. intros W [|]; reflexivity. Qed.

Lemma go_unmarked : forall W f av e,
  bare e = false -> go W (S f) av e N_answer = visit W f av e.
Proof. intros W f av e H. cbn [go]. rewrite H. reflexivity. Qed.

Lemma go_var : forall W f av z n, go W f av (e_fvar_f z) n = resume n av (e_fvar_f z).
Proof. intros W [| [| f]] av z n; reflexivity. Qed.

(* The rewritten function, with the names [untry] chose for it: [x0] its
   parameter, [s] and [y] the match's payload and slot, [x] the binder of what
   follows the mark, and [R] that rest, rewritten. *)
Lemma untry_head : forall W result w fail ok b,
  W result = (w, (fail, ok)) -> lc_at 2 b ->
  exists x0 s y x R,
    untry W (e_abs (e_let (mark result (e_fvar_b 0)) b)) =
      e_abs (close_exp x0
        (e_match w (e_fvar_f x0)
           (arms_cons fail
              (if result then slot_arm s y (e_con w fail (e_rec (fs_cons 0 (e_fvar_f y) fs_nil)))
               else close_exp s (e_con w fail e_unit))
              (arms_cons ok (slot_arm s y (e_let (e_fvar_f y) (close_exp x R))) arms_nil))))
    /\ lc R
    /\ s `notin` fv_exp R /\ y `notin` fv_exp R
    /\ x0 <> s /\ x0 <> y /\ x <> x0 /\ s <> y
    /\ (has_try b = false -> close_exp_rec 1 x0 (close_exp x R) = b).
Proof.
  intros W result w fail ok b HW Hb.
  set (F := e_abs (e_let (mark result (e_fvar_b 0)) b)).
  assert (Hmarked : has_try F = true) by (unfold F; destruct result; reflexivity).
  assert (Hfuel : exists n, 2 * size F = S (S (S (S n)))).
  { assert (2 <= size F) by (unfold F; destruct result; cbn [size mark]; lia).
    exists (2 * size F - 4). lia. }
  destruct Hfuel as [n Hfuel].
  set (av := fv_exp F). set (x0 := fresh av). set (av1 := add x0 av).
  set (s := fresh av1). set (y := fresh (add s av1)). set (av2 := add y (add s av1)).
  set (x := fresh av2).
  set (b1 := open_exp_wrt_exp_rec 1 (e_fvar_f x0) b).
  set (b2 := open_exp_wrt_exp b1 (e_fvar_f x)).
  set (R := go W (S (S (S n))) (add x av2) b2 N_answer).
  set (handed_back :=
         if result then slot_arm s y (e_con w fail (e_rec (fs_cons 0 (e_fvar_f y) fs_nil)))
         else close_exp s (e_con w fail e_unit)).
  set (M := e_match w (e_fvar_f x0)
              (arms_cons fail handed_back
                 (arms_cons ok (slot_arm s y (e_let (e_fvar_f y) (close_exp x R))) arms_nil))).
  assert (Huntry : untry W F = e_abs (close_exp x0 M)).
  { unfold untry. rewrite Hmarked, Hfuel. fold av. unfold F.
    assert (Hopen : open_exp_wrt_exp (e_let (mark result (e_fvar_b 0)) b) (e_fvar_f x0)
                    = e_let (mark result (e_fvar_f x0)) b1) by (destruct result; reflexivity).
    rewrite visit_abs. unfold under. fold x0. fold av1. rewrite Hopen.
    replace (bare (e_let (mark result (e_fvar_f x0)) b1)) with true
      by (destruct result; reflexivity).
    rewrite go_let_mark, go_mark, go_var. cbn [resume].
    unfold M, handed_back, take, slot_arm. rewrite HW. reflexivity. }
  assert (Hlc_b1 : lc_at 1 b1) by exact (proj1 open_lc_at_mut b 1 x0 Hb).
  assert (Hlc_b2 : lc b2) by exact (lc_open_var b1 x Hlc_b1).
  assert (HlcR : lc R) by (apply (proj2 (lc_rewrite W (S (S (S n))))); [ exact Hlc_b2 | exact I ]).
  assert (Hb_av : fv_exp b [<=] av).
  { unfold av, F. destruct result; cbn [fv_exp mark]; clear; fsetdec. }
  assert (Hb2 : within (add x (add x0 (fv_exp b))) b2).
  { unfold b2. apply within_open. unfold b1, within.
    pose proof (proj1 (fv_open_mut x0) b 1) as Ho. clear - Ho. fsetdec. }
  assert (HR : within (add x (add x0 (fv_exp b))) R)
    by (apply (proj2 (within_rewrite W (S (S (S n))))); [ exact Hb2 | exact I ]).
  pose proof (proj2_sig (atom_fresh av)) as Hx0. fold (fresh av) in Hx0. fold x0 in Hx0.
  pose proof (proj2_sig (atom_fresh av1)) as Hs. fold (fresh av1) in Hs. fold s in Hs.
  pose proof (proj2_sig (atom_fresh (add s av1))) as Hy.
  fold (fresh (add s av1)) in Hy. fold y in Hy.
  pose proof (proj2_sig (atom_fresh av2)) as Hx. fold (fresh av2) in Hx. fold x in Hx.
  assert (Hnames : forall a, a `notin` av1 -> a <> x -> a `notin` fv_exp R).
  { intros a Ha Hax. unfold within in HR. unfold av1 in Ha.
    clear - Ha Hax HR Hb_av. fsetdec. }
  assert (Hsx : s <> x).
  { intros E. apply Hx. rewrite <- E. apply AtomSetImpl.add_2, AtomSetImpl.add_1. reflexivity. }
  assert (Hyx : y <> x).
  { intros E. apply Hx. rewrite <- E. apply AtomSetImpl.add_1. reflexivity. }
  assert (Hy1 : y `notin` av1) by (intros Hin; apply Hy, AtomSetImpl.add_2, Hin).
  assert (HsR : s `notin` fv_exp R) by exact (Hnames s Hs Hsx).
  assert (HyR : y `notin` fv_exp R) by exact (Hnames y Hy1 Hyx).
  exists x0, s, y, x, R.
  assert (Hxs : x0 <> s) by (intros E; apply Hs; rewrite <- E; apply AtomSetImpl.add_1; reflexivity).
  assert (Hxy : x0 <> y)
    by (intros E; apply Hy1; rewrite <- E; apply AtomSetImpl.add_1; reflexivity).
  assert (Hxx : x <> x0).
  { intros E. apply Hx. rewrite E.
    apply AtomSetImpl.add_2, AtomSetImpl.add_2, AtomSetImpl.add_1. reflexivity. }
  assert (Hsy : s <> y).
  { intros E. apply Hy. rewrite <- E. apply AtomSetImpl.add_1. reflexivity. }
  repeat (split; [ first [ exact Huntry | assumption ] | ]).
  intros Hclean.
  assert (HRb : R = b2).
  { unfold R.
    assert (Hb2clean : has_try b2 = false).
    { unfold b2, b1. rewrite has_try_open.
      rewrite (proj1 (proj1 (marks_open_mut x0) b 1)). exact Hclean. }
    rewrite go_unmarked by exact (proj1 bare_has_try_mut b2 Hb2clean).
    apply visit_unmarked; [ exact Hb2clean | | exact Hlc_b2 ].
    eapply within_mono; [ | exact Hb2 ]. unfold av2, av1. clear - Hb_av. fsetdec. }
  rewrite HRb. unfold b2, open_exp_wrt_exp, close_exp.
  rewrite (proj1 (close_open_mut x)).
  + unfold b1. apply (proj1 (close_open_mut x0)); [ | exact Hb ].
    intros Hin. apply Hx0, Hb_av, Hin.
  + unfold b1. intros Hin. apply (proj1 (fv_open_mut x0) b 1) in Hin.
    apply Hx. unfold av2, av1. clear - Hin Hb_av. fsetdec.
  + exact Hlc_b1.
Qed.

Theorem try_at_head : forall W result w fail ok b,
  W result = (w, (fail, ok)) -> fail <> ok -> lc_at 2 b ->
  exists rest,
    (has_try b = false -> rest = b)
    /\ (forall p, value p -> lc p -> fv_exp p [=] empty ->
          let operand := e_con w ok (held p) in
          multistep (e_app (untry W (e_abs (e_let (mark result (e_fvar_b 0)) b))) operand)
                    (open_exp_wrt_exp (open_exp_wrt_exp_rec 1 operand rest) p))
    /\ (forall error, value error -> lc error -> fv_exp error [=] empty ->
          let operand := e_con w fail (failure_holds result error) in
          multistep (e_app (untry W (e_abs (e_let (mark result (e_fvar_b 0)) b))) operand)
                    operand).
Proof.
  intros W result w fail ok b HW Hne Hb.
  destruct (untry_head W result w fail ok b HW Hb)
    as (x0 & s & y & x & R & Huntry & HlcR & HsR & HyR & Hxs & Hxy & Hxx & Hsy & Hclean).
  set (F := e_abs (e_let (mark result (e_fvar_b 0)) b)) in *.
  set (handed_back :=
         if result then slot_arm s y (e_con w fail (e_rec (fs_cons 0 (e_fvar_f y) fs_nil)))
         else close_exp s (e_con w fail e_unit)) in *.
  set (M := e_match w (e_fvar_f x0)
              (arms_cons fail handed_back
                 (arms_cons ok (slot_arm s y (e_let (e_fvar_f y) (close_exp x R))) arms_nil))).
  assert (Hrest : lc_at 1 (close_exp x R)) by exact (lc_close_var R x HlcR).
  assert (Hslot : forall body, lc body -> lc_at 1 (slot_arm s y body)).
  { intros body Hbody. apply lc_close_var. split; [ exact I | apply lc_close_var, Hbody ]. }
  assert (Hhanded : lc_at 1 handed_back).
  { unfold handed_back. destruct result.
    - apply Hslot. exact (conj I I).
    - apply lc_close_var. exact I. }
  assert (Hlc_M : lc M).
  { split; [ exact I | ]. cbn [lc_at lca_at]. split; [ exact Hhanded | split; [ | exact I ] ].
    apply Hslot. split; [ exact I | exact Hrest ]. }
  assert (Hsubst_slot : forall u body, lc u -> fv_exp u [=] empty ->
            subst_exp u x0 (slot_arm s y body) = slot_arm s y (subst_exp u x0 body)).
  { intros u body Hu Hfv. unfold slot_arm, close_exp.
    rewrite (proj1 (subst_close_mut s x0 u (not_eq_sym Hxs) (notin_closed u _ Hfv) Hu)).
    cbn [subst_exp]. destruct (s == x0); [ congruence | ].
    rewrite (proj1 (subst_close_mut y x0 u (not_eq_sym Hxy) (notin_closed u _ Hfv) Hu)).
    reflexivity. }
  assert (Hbeta : forall operand, value operand -> lc operand ->
            multistep (e_app (untry W F) operand)
              (e_match w operand (subst_arms operand x0
                 (arms_cons fail handed_back
                    (arms_cons ok (slot_arm s y (e_let (e_fvar_f y) (close_exp x R)))
                       arms_nil))))).
  { intros operand Hop Hlc. rewrite Huntry.
    eapply ms_step; [ apply st_beta, Hop | ].
    rewrite open_close_subst by exact Hlc_M. unfold M. cbn [subst_exp].
    destruct (x0 == x0); [ apply ms_refl | contradiction ]. }
  exists (close_exp_rec 1 x0 (close_exp x R)).
  split; [ exact Hclean | split ].
  - intros p Hvalue Hp Hclosed operand.
    assert (Hheld : value (held p)) by (apply v_rec, rv_cons; [ exact Hvalue | apply rv_nil ]).
    assert (Hop : value operand) by (apply v_con, Hheld).
    assert (Hlc : lc operand) by exact (conj Hp I).
    assert (Hfv : fv_exp operand [=] empty)
      by (unfold operand, held; cbn [fv_exp fv_fields]; clear - Hclosed; fsetdec).
    set (R' := subst_exp operand x0 R).
    assert (HlcR' : lc R') by exact (proj1 (lc_subst_mut operand x0 Hlc) R 0 HlcR).
    assert (HR' : forall a, a `notin` fv_exp R -> a `notin` fv_exp R').
    { intros a Ha Hin. apply (proj1 (fv_subst_mut operand x0) R) in Hin.
      apply AtomSetImpl.union_1 in Hin as [Hin | Hin];
        [ exact (Ha Hin) | exact (notin_closed operand a Hfv Hin) ]. }
    assert (Htarget : open_exp_wrt_exp
                        (open_exp_wrt_exp_rec 1 operand (close_exp_rec 1 x0 (close_exp x R))) p
                      = subst_exp p x R').
    { rewrite (proj1 (open_close_mut x0 operand) _ 1 Hrest). unfold close_exp.
      rewrite (proj1 (subst_close_mut x x0 operand Hxx (notin_closed operand x Hfv) Hlc)).
      exact (open_close_subst x p R' HlcR'). }
    change (e_abs (e_let (mark result (e_fvar_b 0)) b)) with F.
    rewrite Htarget. eapply multistep_then; [ exact (Hbeta operand Hop Hlc) | ].
    cbn [subst_arms]. rewrite (Hsubst_slot operand _ Hlc Hfv). cbn [subst_exp].
    destruct (y == x0); [ congruence | ].
    unfold close_exp at 1.
    rewrite (proj1 (subst_close_mut x x0 operand Hxx (notin_closed operand x Hfv) Hlc)).
    fold R'. fold (close_exp x R').
    eapply multistep_then.
    { unfold operand at 1. eapply slot_arm_steps; [ | exact Hvalue | exact Hp | | ].
      - cbn [arms_find]. rewrite (proj2 (Nat.eqb_neq ok fail)) by congruence.
        rewrite Nat.eqb_refl. reflexivity.
      - split; [ exact I | exact (lc_close_var R' x HlcR') ].
      - cbn [fv_exp]. intros Hin. apply AtomSetImpl.union_1 in Hin as [Hin | Hin].
        + exact (Hsy (eq_sym (AtomSetImpl.singleton_1 Hin))).
        + exact (notin_close x s R' (HR' s HsR) Hin). }
    cbn [subst_exp]. destruct (y == y); [ | contradiction ].
    rewrite (subst_exp_fresh_eq (close_exp x R') y) by (apply notin_close, HR', HyR).
    eapply ms_step; [ apply st_letv, Hvalue | ].
    rewrite open_close_subst by exact HlcR'. apply ms_refl.
  - intros error Hvalue Herror Hclosed operand.
    assert (Hheld : value (held error)) by (apply v_rec, rv_cons; [ exact Hvalue | apply rv_nil ]).
    assert (Hop : value operand)
      by (apply v_con; unfold failure_holds; destruct result; [ exact Hheld | apply v_unit ]).
    assert (Hlc : lc operand)
      by (unfold operand, failure_holds; destruct result; [ exact (conj Herror I) | exact I ]).
    assert (Hfv : fv_exp operand [=] empty)
      by (unfold operand, failure_holds, held; destruct result; cbn [fv_exp fv_fields];
          clear - Hclosed; fsetdec).
    change (e_abs (e_let (mark result (e_fvar_b 0)) b)) with F.
    eapply multistep_then; [ exact (Hbeta operand Hop Hlc) | ].
    cbn [subst_arms].
    assert (Hfind : forall a b', arms_find fail (arms_cons fail a (arms_cons ok b' arms_nil)) = Some a)
      by (intros a b'; cbn [arms_find]; rewrite Nat.eqb_refl; reflexivity).
    unfold operand, handed_back, failure_holds. destruct result.
    + rewrite (Hsubst_slot _ _ Hlc Hfv). cbn [subst_exp subst_fields].
      destruct (y == x0); [ congruence | ].
      eapply multistep_then.
      { eapply slot_arm_steps; [ apply Hfind | exact Hvalue | exact Herror | exact (conj I I) | ].
        cbn [fv_exp fv_fields]. intros Hin.
        apply AtomSetImpl.union_1 in Hin as [Hin | Hin]; [ | exact (AtomSetImpl.empty_1 Hin) ].
        exact (Hsy (eq_sym (AtomSetImpl.singleton_1 Hin))). }
      cbn [subst_exp subst_fields]. destruct (y == y); [ apply ms_refl | contradiction ].
    + eapply ms_step.
      { eapply st_match_arm; [ apply v_unit | apply Hfind ]. }
      unfold close_exp. cbn [close_exp_rec subst_exp].
      apply ms_refl.
Qed.
