(* What [?] means (ADR 0051): the rewrite of checker/src/tries.rs, on terms.

   The denotation of a parse tree (Denotation.v) reads each [e?] as a marked
   node, which no other rule builds. [paint] gives every mark its kind, an
   option's or a result's, which types decide and a parse does not. [untry]
   then removes the marks: inside the nearest function, [e?; rest] is
   [match e do None then None, Some(v) then rest done]. Evaluation order is
   left to right, so a part that runs before a mark is bound to a name first.
   Where paths join after an [if] or a [match], the rest is a local function
   that each path calls.

   A mark no function answers for is left in place; lowering refuses that
   program (Shape.v's [Reject]). *)

From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Soundness.Meta.
Require Import Goat.Syntax.Denotation.Closing.
Require Import Goat.Syntax.Denotation.Denotation.

(* ---- marks ---- *)

(* The denotation's [try_mark] is an option's until [paint] says otherwise. *)
Definition result_mark (e : exp) : exp := e_fold e.

(* A mark anywhere. *)
Fixpoint has_try (e : exp) : bool :=
  match e with
  | e_fvar_b _ | e_fvar_f _ | e_num _ | e_dec _ | e_true | e_false | e_unit | e_str _ => false
  | e_fold _ | e_unfold _ => true
  | e_abs a | e_proj a _ | e_tofloat a | e_con _ _ a | e_restrict a _ => has_try a
  | e_app a b | e_let a b | e_bin a _ b | e_spread a _ b => has_try a || has_try b
  | e_ite a b c => has_try a || has_try b || has_try c
  | e_rec fs => has_try_fields fs
  | e_letrec fs b => has_try_fields fs || has_try b
  | e_match _ a ars => has_try a || has_try_arms ars
  end
with has_try_fields (fs : fields) : bool :=
  match fs with
  | fs_nil => false
  | fs_cons _ e fs' | fs_meth _ e fs' => has_try e || has_try_fields fs'
  end
with has_try_arms (ars : arms) : bool :=
  match ars with
  | arms_nil => false
  | arms_else e => has_try e
  | arms_cons _ e ars' => has_try e || has_try_arms ars'
  end.

(* A mark that the function around the term answers for: one not inside a
   function of the term's own. A group's members are functions. *)
Fixpoint bare (e : exp) : bool :=
  match e with
  | e_fvar_b _ | e_fvar_f _ | e_num _ | e_dec _ | e_true | e_false | e_unit | e_str _ => false
  | e_abs _ => false
  | e_fold _ | e_unfold _ => true
  | e_proj a _ | e_tofloat a | e_con _ _ a | e_restrict a _ => bare a
  | e_app a b | e_let a b | e_bin a _ b | e_spread a _ b => bare a || bare b
  | e_ite a b c => bare a || bare b || bare c
  | e_rec fs => bare_fields fs
  | e_letrec _ b => bare b
  | e_match _ a ars => bare a || bare_arms ars
  end
with bare_fields (fs : fields) : bool :=
  match fs with
  | fs_nil => false
  | fs_cons _ e fs' | fs_meth _ e fs' => bare e || bare_fields fs'
  end
with bare_arms (ars : arms) : bool :=
  match ars with
  | arms_nil => false
  | arms_else e => bare e
  | arms_cons _ e ars' => bare e || bare_arms ars'
  end.

(* ---- which kind each mark is ---- *)

(* A mark's position in the term, innermost step first, names it. *)
Fixpoint paint (kinds : list nat -> bool) (p : list nat) (e : exp) {struct e} : exp :=
  match e with
  | e_fvar_b _ | e_fvar_f _ | e_num _ | e_dec _ | e_true | e_false | e_unit | e_str _ => e
  | e_unfold a =>
      let a' := paint kinds (0 :: p) a in
      if kinds p then result_mark a' else try_mark a'
  | e_fold a => e_fold (paint kinds (0 :: p) a)
  | e_abs a => e_abs (paint kinds (0 :: p) a)
  | e_proj a l => e_proj (paint kinds (0 :: p) a) l
  | e_tofloat a => e_tofloat (paint kinds (0 :: p) a)
  | e_con w tg a => e_con w tg (paint kinds (0 :: p) a)
  | e_restrict a l => e_restrict (paint kinds (0 :: p) a) l
  | e_app a b => e_app (paint kinds (0 :: p) a) (paint kinds (1 :: p) b)
  | e_let a b => e_let (paint kinds (0 :: p) a) (paint kinds (1 :: p) b)
  | e_bin a o b => e_bin (paint kinds (0 :: p) a) o (paint kinds (1 :: p) b)
  | e_spread a l b => e_spread (paint kinds (0 :: p) a) l (paint kinds (1 :: p) b)
  | e_ite a b c =>
      e_ite (paint kinds (0 :: p) a) (paint kinds (1 :: p) b) (paint kinds (2 :: p) c)
  | e_rec fs => e_rec (paint_fields kinds (0 :: p) fs)
  | e_letrec fs b => e_letrec (paint_fields kinds (0 :: p) fs) (paint kinds (1 :: p) b)
  | e_match w a ars => e_match w (paint kinds (0 :: p) a) (paint_arms kinds (1 :: p) ars)
  end
with paint_fields (kinds : list nat -> bool) (p : list nat) (fs : fields) {struct fs} : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l e fs' => fs_cons l (paint kinds (0 :: p) e) (paint_fields kinds (1 :: p) fs')
  | fs_meth l e fs' => fs_meth l (paint kinds (0 :: p) e) (paint_fields kinds (1 :: p) fs')
  end
with paint_arms (kinds : list nat -> bool) (p : list nat) (ars : arms) {struct ars} : arms :=
  match ars with
  | arms_nil => arms_nil
  | arms_else e => arms_else (paint kinds (0 :: p) e)
  | arms_cons tg e ars' =>
      arms_cons tg (paint kinds (0 :: p) e) (paint_arms kinds (1 :: p) ars')
  end.

(* ---- the rewrite ---- *)

(* The prelude's group of a kind, and its failure and success tags; [true] is
   the result. *)
Definition wrappers := bool -> gdecl * (tagidx * tagidx).

(* Evaluating the term does nothing and cannot stop the program. *)
Fixpoint inert (e : exp) : bool :=
  match e with
  | e_fvar_b _ | e_fvar_f _ | e_num _ | e_dec _ | e_true | e_false | e_unit | e_str _ => true
  | e_abs _ => true
  | e_proj a _ => inert a
  | _ => false
  end.

(* What to do with a value inside a function: answer it, hand it to the local
   function that holds the rest, or build the rest around it. [av] is every name
   in use. *)
Inductive next :=
  | N_answer
  | N_join (j : termvar)
  | N_then (k : atoms -> exp -> exp).

Definition resume (n : next) (av : atoms) (v : exp) : exp :=
  match n with
  | N_answer => v
  | N_join j => e_app (e_fvar_f j) v
  | N_then k => k av v
  end.

Definition fresh (av : atoms) : termvar := proj1_sig (atom_fresh av).

(* [f] applied under a binder, with the bound variable named apart. *)
Definition under (f : atoms -> exp -> exp) (av : atoms) (b : exp) : exp :=
  let x := fresh av in
  close_exp x (f (add x av) (open_exp_wrt_exp b (e_fvar_f x))).

Fixpoint map_fields (f : exp -> exp) (fs : fields) : fields :=
  match fs with
  | fs_nil => fs_nil
  | fs_cons l e fs' => fs_cons l (f e) (map_fields f fs')
  | fs_meth l e fs' => fs_meth l (f e) (map_fields f fs')
  end.

(* [f] on the [else], [g] on each arm, which binds its payload. *)
Fixpoint map_arms (f g : exp -> exp) (ars : arms) : arms :=
  match ars with
  | arms_nil => arms_nil
  | arms_else e => arms_else (f e)
  | arms_cons tg e ars' => arms_cons tg (g e) (map_arms f g ars')
  end.

Fixpoint field_values (fs : fields) : list exp :=
  match fs with
  | fs_nil => []
  | fs_cons _ e fs' | fs_meth _ e fs' => e :: field_values fs'
  end.

Fixpoint refill (fs : fields) (vs : list exp) : fields :=
  match fs, vs with
  | fs_cons l _ fs', v :: vs' => fs_cons l v (refill fs' vs')
  | fs_meth l _ fs', v :: vs' => fs_meth l v (refill fs' vs')
  | _, _ => fs
  end.

(* The parts a term evaluates before itself, left to right, and the term put
   back together. *)
Definition one_part (e a : exp) (c : exp -> exp) : option (list exp * (list exp -> exp)) :=
  Some (a :: nil, fun vs => match vs with x :: nil => c x | _ => e end).

Definition two_parts (e a b : exp) (c : exp -> exp -> exp)
  : option (list exp * (list exp -> exp)) :=
  Some (a :: b :: nil, fun vs => match vs with x :: y :: nil => c x y | _ => e end).

Definition split_parts (e : exp) : option (list exp * (list exp -> exp)) :=
  match e with
  | e_app a b => two_parts e a b e_app
  | e_bin a o b => two_parts e a b (fun x y => e_bin x o y)
  | e_spread a l b => two_parts e a b (fun x y => e_spread x l y)
  | e_proj a l => one_part e a (fun x => e_proj x l)
  | e_tofloat a => one_part e a e_tofloat
  | e_con w tg a => one_part e a (e_con w tg)
  | e_restrict a l => one_part e a (fun x => e_restrict x l)
  | e_rec fs => Some (field_values fs, fun vs => e_rec (refill fs vs))
  | _ => None
  end.

(* Evaluate [ps], then continue with their values. A part that runs before a
   mark is named, so it still runs when the mark hands a failure back. *)
Fixpoint each_part (go : atoms -> exp -> next -> exp) (ps : list exp) (av : atoms)
  (done : list exp) (k : atoms -> list exp -> exp) : exp :=
  match ps with
  | [] => k av done
  | p :: rest =>
      go av p (N_then (fun av v =>
        if negb (existsb bare rest) || inert v then each_part go rest av (done ++ v :: nil) k
        else let x := fresh av in
             e_let v (close_exp x (each_part go rest (add x av) (done ++ e_fvar_f x :: nil) k))))
  end.

(* [build] a choice whose branches each go on to [n], which is put in a local
   function of the choice's value unless it is nothing or already one. *)
Definition branching (av : atoms) (n : next) (build : atoms -> next -> exp) : exp :=
  match n with
  | N_then k =>
      let x := fresh av in
      let j := fresh (add x av) in
      e_let (e_abs (close_exp x (k (add x av) (e_fvar_f x))))
            (close_exp j (build (add j (add x av)) (N_join j)))
  | _ => build av n
  end.

Section Rewrite.

  Variable W : wrappers.

  (* [match v do None then None, Some(x) then next(x) done], or the same for a
     result, whose [Err] is handed back with what it holds. A tag's payload is
     the record of its slots. *)
  Definition take (result : bool) (av : atoms) (v : exp) (n : next) : exp :=
    let '(w, (fail, ok)) := W result in
    let s := fresh av in
    let y := fresh (add s av) in
    let av' := add y (add s av) in
    let slot body := close_exp s (e_let (e_proj (e_fvar_f s) 0) (close_exp y body)) in
    let handed_back :=
      if result
      then slot (e_con w fail (e_rec (fs_cons 0 (e_fvar_f y) fs_nil)))
      else close_exp s (e_con w fail e_unit) in
    e_match w v
      (arms_cons fail handed_back
         (arms_cons ok (slot (resume n av' (e_fvar_f y))) arms_nil)).

  (* [visit] rewrites every function inside a term; [go] rewrites the body of
     one, which has to be followed by [n]. [fuel] is at least twice the size for
     [visit], and one more for [go]. *)
  Fixpoint visit (fuel : nat) (av : atoms) (e : exp) {struct fuel} : exp :=
    match fuel with
    | 0 => e
    | S f =>
        match e with
        | e_fvar_b _ | e_fvar_f _ | e_num _ | e_dec _ | e_true | e_false | e_unit | e_str _ => e
        | e_abs b =>
            e_abs (under (fun av b => if bare b then go f av b N_answer else visit f av b) av b)
        | e_app a b => e_app (visit f av a) (visit f av b)
        | e_let a b => e_let (visit f av a) (under (visit f) av b)
        | e_letrec fs b =>
            let x := fresh av in
            e_letrec
              (close_fields_rec 0 x
                 (map_fields
                    (fun m => if bare m then go f (add x av) m N_answer else visit f (add x av) m)
                    (open_fields_wrt_exp_rec 0 (e_fvar_f x) fs)))
              (under (visit f) av b)
        | e_rec fs => e_rec (map_fields (visit f av) fs)
        | e_proj a l => e_proj (visit f av a) l
        | e_ite a b c => e_ite (visit f av a) (visit f av b) (visit f av c)
        | e_bin a o b => e_bin (visit f av a) o (visit f av b)
        | e_tofloat a => e_tofloat (visit f av a)
        | e_con w tg a => e_con w tg (visit f av a)
        | e_match w a ars =>
            e_match w (visit f av a) (map_arms (visit f av) (under (visit f) av) ars)
        | e_spread a l b => e_spread (visit f av a) l (visit f av b)
        | e_restrict a l => e_restrict (visit f av a) l
        | e_fold a => e_fold (visit f av a)
        | e_unfold a => e_unfold (visit f av a)
        end
    end
  with go (fuel : nat) (av : atoms) (e : exp) (n : next) {struct fuel} : exp :=
    match fuel with
    | 0 => resume n av e
    | S f =>
        if negb (bare e) then resume n av (visit f av e)
        else
          match e with
          | e_unfold a => go f av a (N_then (fun av v => take false av v n))
          | e_fold a => go f av a (N_then (fun av v => take true av v n))
          | e_let a b =>
              go f av a (N_then (fun av v =>
                let x := fresh av in
                e_let v (close_exp x
                  (go f (add x av) (open_exp_wrt_exp b (e_fvar_f x)) n))))
          | e_letrec fs b =>
              let x := fresh av in
              e_letrec
                (close_fields_rec 0 x
                   (map_fields
                      (fun m => if bare m then go f (add x av) m N_answer else visit f (add x av) m)
                      (open_fields_wrt_exp_rec 0 (e_fvar_f x) fs)))
                (close_exp x (go f (add x av) (open_exp_wrt_exp b (e_fvar_f x)) n))
          | e_ite a b c =>
              go f av a (N_then (fun av v =>
                if bare b || bare c
                then branching av n (fun av n' => e_ite v (go f av b n') (go f av c n'))
                else resume n av (e_ite v (visit f av b) (visit f av c))))
          | e_match w a ars =>
              go f av a (N_then (fun av v =>
                if bare_arms ars
                then branching av n (fun av n' =>
                       e_match w v
                         (map_arms (fun b => go f av b n')
                            (under (fun av b => go f av b n') av) ars))
                else resume n av (e_match w v (map_arms (visit f av) (under (visit f) av) ars))))
          | _ =>
              match split_parts e with
              | Some (ps, build) =>
                  each_part (go f) ps av [] (fun av vs => resume n av (build vs))
              | None => resume n av (visit f av e)
              end
          end
    end.

  (* A term with no mark is left as it is. *)
  Definition untry (e : exp) : exp :=
    if has_try e then visit (S (2 * size e)) (fv_exp e) e else e.

  Lemma untry_unmarked : forall e, has_try e = false -> untry e = e.
  Proof. intros e H. unfold untry. rewrite H. reflexivity. Qed.

End Rewrite.

(* ---- painting ---- *)

Lemma lc_paint : forall kinds,
  (forall e p k, lc_at k e -> lc_at k (paint kinds p e)) /\
  (forall fs p k, lcf_at k fs -> lcf_at k (paint_fields kinds p fs)) /\
  (forall ars p k, lca_at k ars -> lca_at k (paint_arms kinds p ars)).
Proof.
  intros kinds. apply exp_fields_mutind;
    intros; cbn [paint paint_fields paint_arms lc_at lcf_at lca_at] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try (destruct (kinds p); cbn [result_mark try_mark lc_at]);
    repeat split; auto.
Qed.

Lemma paint_unmarked : forall kinds,
  (forall e p, has_try e = false -> paint kinds p e = e) /\
  (forall fs p, has_try_fields fs = false -> paint_fields kinds p fs = fs) /\
  (forall ars p, has_try_arms ars = false -> paint_arms kinds p ars = ars).
Proof.
  intros kinds. apply exp_fields_mutind;
    intros; cbn [paint paint_fields paint_arms has_try has_try_fields has_try_arms] in *;
    try discriminate;
    repeat match goal with H : _ || _ = false |- _ => apply orb_false_iff in H; destruct H end;
    f_equal; auto.
Qed.

(* ---- the rewrite keeps local closure ---- *)

Definition lc_next (n : next) : Prop :=
  match n with N_then k => forall av v, lc v -> lc (k av v) | _ => True end.

Lemma lc_resume : forall n av v, lc_next n -> lc v -> lc (resume n av v).
Proof.
  intros [| j | k] av v Hn Hv; cbn [resume lc_next] in *; [ exact Hv | split; [ exact I | exact Hv ] | auto ].
Qed.

Lemma lc_open_var : forall b x, lc_at 1 b -> lc (open_exp_wrt_exp b (e_fvar_f x)).
Proof. intros b x H. exact (proj1 open_lc_at_mut b 0 x H). Qed.

Lemma lc_close_var : forall b x, lc b -> lc_at 1 (close_exp x b).
Proof. intros b x H. exact (proj1 lc_close_mut b 0 x H). Qed.

Lemma lc_under : forall (f : atoms -> exp -> exp) av b,
  (forall av b, lc b -> lc (f av b)) -> lc_at 1 b -> lc_at 1 (under f av b).
Proof. intros f av b Hf Hb. unfold under. apply lc_close_var, Hf, lc_open_var, Hb. Qed.

Lemma lc_map_fields : forall f fs,
  (forall e, lc e -> lc (f e)) -> lcf fs -> lcf (map_fields f fs).
Proof.
  intros f fs Hf. induction fs as [| l e fs IH | l e fs IH]; intros H;
    [ exact I | | ]; destruct H as [He Hfs]; split; [ apply Hf, He | apply IH, Hfs
    | apply Hf, He | apply IH, Hfs ].
Qed.

Lemma lc_map_arms : forall f g ars,
  (forall e, lc e -> lc (f e)) -> (forall e, lc_at 1 e -> lc_at 1 (g e)) ->
  lca ars -> lca (map_arms f g ars).
Proof.
  intros f g ars Hf Hg. induction ars as [| e | tg e ars IH]; intros H; [ exact I | apply Hf, H | ].
  destruct H as [He Hars]. split; [ apply Hg, He | apply IH, Hars ].
Qed.

Lemma lc_field_values : forall fs, lcf fs -> Forall lc (field_values fs).
Proof.
  induction fs as [| l e fs IH | l e fs IH]; intros H; [ constructor | | ];
    destruct H as [He Hfs]; constructor; auto.
Qed.

Lemma lc_refill : forall fs vs, lcf fs -> Forall lc vs -> lcf (refill fs vs).
Proof.
  induction fs as [| l e fs IH | l e fs IH]; intros [| v vs] Hfs Hvs; cbn [refill];
    try exact Hfs; inversion Hvs; subst; destruct Hfs as [He Hrest];
    (split; [ assumption | apply IH; assumption ]).
Qed.

Lemma lc_split_parts : forall e ps build,
  split_parts e = Some (ps, build) -> lc e ->
  Forall lc ps /\ (forall vs, Forall lc vs -> lc (build vs)).
Proof.
  intros e ps build H Hlc. destruct e; cbn [split_parts one_part two_parts] in H; try discriminate H;
    unfold one_part, two_parts in H; injection H as <- <-; unfold lc, lcf in Hlc; cbn [lc_at] in Hlc;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    (split;
     [ repeat constructor; try assumption; apply lc_field_values; assumption
     | intros vs Hvs ]).
  all: try (apply lc_refill; assumption).
  all: destruct vs as [| x [| y [| z vs]]];
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H end;
    unfold lc, lcf; cbn [lc_at]; repeat split; assumption.
Qed.

Lemma lc_each_part : forall go,
  (forall av e n, lc e -> lc_next n -> lc (go av e n)) ->
  forall ps av done k,
  Forall lc ps -> Forall lc done -> (forall av vs, Forall lc vs -> lc (k av vs)) ->
  lc (each_part go ps av done k).
Proof.
  intros go Hgo. induction ps as [| p rest IH]; intros av done k Hps Hdone Hk;
    cbn [each_part]; [ apply Hk; exact Hdone | ].
  inversion Hps as [| ? ? Hp Hrest]; subst.
  apply Hgo; [ exact Hp | ]. intros av' v Hv.
  destruct (negb (existsb bare rest) || inert v).
  - apply IH; [ exact Hrest | apply Forall_app; auto | exact Hk ].
  - split; [ exact Hv | ]. apply lc_close_var.
    apply IH; [ exact Hrest | apply Forall_app; split; [ exact Hdone | repeat constructor ] | exact Hk ].
Qed.

Lemma lc_branching : forall av n build,
  lc_next n -> (forall av n, lc_next n -> lc (build av n)) -> lc (branching av n build).
Proof.
  intros av [| j | k] build Hn Hbuild; cbn [branching]; try (apply Hbuild; exact Hn).
  split.
  - apply lc_close_var. apply Hn. exact I.
  - apply lc_close_var. apply Hbuild. exact I.
Qed.

Section RewriteClosed.

  Variable W : wrappers.

  Lemma lc_take : forall result av v n,
    lc v -> lc_next n -> lc (take W result av v n).
  Proof.
    intros result av v n Hv Hn. unfold take. destruct (W result) as [w [fail ok]].
    set (s := fresh av). set (y := fresh (add s av)).
    assert (Hslot : forall body, lc body ->
              lc_at 1 (close_exp s (e_let (e_proj (e_fvar_f s) 0) (close_exp y body)))).
    { intros body Hbody. apply lc_close_var. split; [ exact I | apply lc_close_var, Hbody ]. }
    split; [ exact Hv | ]. cbn [lc_at lca_at]. split; [ | split; [ | exact I ] ].
    - destruct result.
      + apply Hslot. exact (conj I I).
      + apply lc_close_var. exact I.
    - apply Hslot. apply lc_resume; [ exact Hn | exact I ].
  Qed.

  Lemma lc_rewrite : forall fuel,
    (forall av e, lc e -> lc (visit W fuel av e)) /\
    (forall av e n, lc e -> lc_next n -> lc (go W fuel av e n)).
  Proof.
    induction fuel as [| f [IHv IHg]].
    { split; [ intros av e H; exact H | intros av e n He Hn; apply lc_resume; assumption ]. }
    assert (Hbody : forall av b, lc b ->
              lc (if bare b then go W f av b N_answer else visit W f av b)).
    { intros av b Hb. destruct (bare b); [ apply IHg; [ exact Hb | exact I ] | apply IHv, Hb ]. }
    assert (Hgroup : forall x av fs, lcf_at 1 fs ->
              lcf_at 1 (close_fields_rec 0 x
                (map_fields
                   (fun m => if bare m then go W f av m N_answer else visit W f av m)
                   (open_fields_wrt_exp_rec 0 (e_fvar_f x) fs)))).
    { intros x av fs Hfs. apply (proj1 (proj2 lc_close_mut)). apply lc_map_fields; [ apply Hbody | ].
      exact (proj1 (proj2 open_lc_at_mut) fs 0 x Hfs). }
    split.
    - intros av e He.
      destruct e; cbn [visit]; try exact He;
        unfold lc, lcf, lca in He; cbn [lc_at] in He;
        repeat match goal with H : _ /\ _ |- _ => destruct H end;
        unfold lc, lcf, lca; cbn [lc_at]; repeat split;
        try (apply IHv; assumption);
        try (apply lc_under; [ first [ exact Hbody | exact IHv ] | assumption ]);
        try (apply Hgroup; assumption).
      + apply lc_map_fields; [ intros m; apply IHv | assumption ].
      + apply lc_map_arms; [ intros m; apply IHv | intros m; apply lc_under, IHv | assumption ].
    - intros av e n He Hn. cbn [go].
      destruct (negb (bare e)); [ apply lc_resume; [ exact Hn | apply IHv, He ] | ].
      assert (Hparts : lc (match split_parts e with
                           | Some (ps, build) =>
                               each_part (go W f) ps av [] (fun av vs => resume n av (build vs))
                           | None => resume n av (visit W f av e)
                           end)).
      { destruct (split_parts e) as [[ps build] | ] eqn:E;
          [ | apply lc_resume; [ exact Hn | apply IHv, He ] ].
        destruct (lc_split_parts _ _ _ E He) as [Hps Hbuild].
        apply lc_each_part; [ exact IHg | exact Hps | constructor | ].
        intros av' vs Hvs. apply lc_resume; [ exact Hn | apply Hbuild, Hvs ]. }
      destruct e; try exact Hparts; clear Hparts;
        unfold lc, lcf, lca in He; cbn [lc_at] in He;
        repeat match goal with H : _ /\ _ |- _ => destruct H end.
      + (* let *)
        apply IHg; [ assumption | ]. intros av' v Hv. split; [ exact Hv | ].
        apply lc_close_var, IHg; [ apply lc_open_var; assumption | exact Hn ].
      + (* letrec *)
        split; [ apply Hgroup; assumption | ].
        apply lc_close_var, IHg; [ apply lc_open_var; assumption | exact Hn ].
      + (* if *)
        apply IHg; [ assumption | ]. intros av' v Hv.
        destruct (bare e2 || bare e3).
        * apply lc_branching; [ exact Hn | ]. intros av'' n' Hn'.
          split; [ exact Hv | split; apply IHg; assumption ].
        * apply lc_resume; [ exact Hn | ]. split; [ exact Hv | split; apply IHv; assumption ].
      + (* match *)
        apply IHg; [ assumption | ]. intros av' v Hv.
        destruct (bare_arms ars).
        * apply lc_branching; [ exact Hn | ]. intros av'' n' Hn'.
          split; [ exact Hv | ].
          apply lc_map_arms; [ intros m Hm; apply IHg; assumption | | assumption ].
          intros m. apply lc_under. intros av3 b Hb. apply IHg; assumption.
        * apply lc_resume; [ exact Hn | ]. split; [ exact Hv | ].
          apply lc_map_arms; [ intros m; apply IHv | intros m; apply lc_under, IHv | assumption ].
      + (* a result's mark *)
        apply IHg; [ assumption | ]. intros av' v Hv. apply lc_take; assumption.
      + (* an option's mark *)
        apply IHg; [ assumption | ]. intros av' v Hv. apply lc_take; assumption.
  Qed.

  Lemma lc_untry : forall e, lc e -> lc (untry W e).
  Proof.
    intros e H. unfold untry. destruct (has_try e); [ apply lc_rewrite, H | exact H ].
  Qed.

End RewriteClosed.

(* ---- the rewrite removes every mark a function answers for ---- *)

Lemma marks_close_mut : forall x,
  (forall e k, has_try (close_exp_rec k x e) = has_try e /\ bare (close_exp_rec k x e) = bare e) /\
  (forall fs k, has_try_fields (close_fields_rec k x fs) = has_try_fields fs
                /\ bare_fields (close_fields_rec k x fs) = bare_fields fs) /\
  (forall ars k, has_try_arms (close_arms_rec k x ars) = has_try_arms ars
                 /\ bare_arms (close_arms_rec k x ars) = bare_arms ars).
Proof.
  intros x. apply exp_fields_mutind; intros;
    cbn [close_exp_rec close_fields_rec close_arms_rec has_try has_try_fields has_try_arms
         bare bare_fields bare_arms];
    try (match goal with |- context [?a == ?b] => destruct (a == b) end);
    repeat match goal with H : forall k, _ /\ _ |- _ => rewrite ?(proj1 (H _)), ?(proj2 (H _)); clear H end;
    auto.
Qed.

Lemma marks_open_mut : forall x,
  (forall e k, has_try (open_exp_wrt_exp_rec k (e_fvar_f x) e) = has_try e
               /\ bare (open_exp_wrt_exp_rec k (e_fvar_f x) e) = bare e) /\
  (forall fs k, has_try_fields (open_fields_wrt_exp_rec k (e_fvar_f x) fs) = has_try_fields fs
                /\ bare_fields (open_fields_wrt_exp_rec k (e_fvar_f x) fs) = bare_fields fs) /\
  (forall ars k, has_try_arms (open_arms_wrt_exp_rec k (e_fvar_f x) ars) = has_try_arms ars
                 /\ bare_arms (open_arms_wrt_exp_rec k (e_fvar_f x) ars) = bare_arms ars).
Proof.
  intros x. apply exp_fields_mutind; intros;
    cbn [open_exp_wrt_exp_rec open_fields_wrt_exp_rec open_arms_wrt_exp_rec
         has_try has_try_fields has_try_arms bare bare_fields bare_arms];
    try (match goal with |- context [lt_eq_lt_dec ?a ?b] => destruct (lt_eq_lt_dec a b) as [[|]|] end);
    repeat match goal with H : forall k, _ /\ _ |- _ => rewrite ?(proj1 (H _)), ?(proj2 (H _)); clear H end;
    auto.
Qed.

Lemma has_try_close : forall x e, has_try (close_exp x e) = has_try e.
Proof. intros x e. exact (proj1 (proj1 (marks_close_mut x) e 0)). Qed.

Lemma has_try_open : forall x e, has_try (open_exp_wrt_exp e (e_fvar_f x)) = has_try e.
Proof. intros x e. exact (proj1 (proj1 (marks_open_mut x) e 0)). Qed.

Lemma bare_open : forall x e, bare (open_exp_wrt_exp e (e_fvar_f x)) = bare e.
Proof. intros x e. exact (proj2 (proj1 (marks_open_mut x) e 0)). Qed.

Lemma size_open : forall x e, size (open_exp_wrt_exp e (e_fvar_f x)) = size e.
Proof. intros x e. exact (proj1 open_size_mut e 0 x). Qed.

Definition clean_next (n : next) : Prop :=
  match n with
  | N_then k => forall av v, has_try v = false -> has_try (k av v) = false
  | _ => True
  end.

Lemma clean_resume : forall n av v,
  clean_next n -> has_try v = false -> has_try (resume n av v) = false.
Proof. intros [| j | k] av v Hn Hv; cbn [resume clean_next has_try] in *; auto. Qed.

Lemma has_try_map_fields : forall f m fs,
  (forall e, size e <= m -> has_try (f e) = false) -> size_fields fs <= S m ->
  has_try_fields (map_fields f fs) = false.
Proof.
  intros f m fs Hf. induction fs as [| l e fs IH | l e fs IH]; intros Hsize; [ reflexivity | | ];
    cbn [size_fields] in Hsize; cbn [map_fields has_try_fields];
    rewrite Hf by lia; rewrite IH by lia; reflexivity.
Qed.

Lemma has_try_map_fields_bare : forall f m fs,
  (forall e, size e <= m -> has_try (f e) = bare e) -> size_fields fs <= S m ->
  has_try_fields (map_fields f fs) = bare_fields fs.
Proof.
  intros f m fs Hf. induction fs as [| l e fs IH | l e fs IH]; intros Hsize; [ reflexivity | | ];
    cbn [size_fields] in Hsize; cbn [map_fields has_try_fields bare_fields];
    rewrite Hf by lia; rewrite IH by lia; reflexivity.
Qed.

Lemma has_try_map_arms : forall f g m ars,
  (forall e, size e <= m -> has_try (f e) = bare e) ->
  (forall e, size e <= m -> has_try (g e) = bare e) -> size_arms ars <= S m ->
  has_try_arms (map_arms f g ars) = bare_arms ars.
Proof.
  intros f g m ars Hf Hg. induction ars as [| e | tg e ars IH]; intros Hsize;
    cbn [size_arms] in Hsize; cbn [map_arms has_try_arms bare_arms]; [ reflexivity | apply Hf; lia | ].
  rewrite Hg by lia. rewrite IH by lia. reflexivity.
Qed.

Lemma has_try_map_arms_false : forall f g m ars,
  (forall e, size e <= m -> has_try (f e) = false) ->
  (forall e, size e <= m -> has_try (g e) = false) -> size_arms ars <= S m ->
  has_try_arms (map_arms f g ars) = false.
Proof.
  intros f g m ars Hf Hg. induction ars as [| e | tg e ars IH]; intros Hsize;
    cbn [size_arms] in Hsize; cbn [map_arms has_try_arms]; [ reflexivity | apply Hf; lia | ].
  rewrite Hg by lia. rewrite IH by lia. reflexivity.
Qed.

Fixpoint total_size (es : list exp) : nat :=
  match es with [] => 0 | e :: r => size e + total_size r end.

Lemma size_field_values : forall fs, total_size (field_values fs) < size_fields fs.
Proof.
  induction fs as [| l e fs IH | l e fs IH]; cbn [field_values total_size size_fields]; lia.
Qed.

Lemma has_try_refill : forall fs vs,
  length vs = length (field_values fs) -> Forall (fun v => has_try v = false) vs ->
  has_try_fields (refill fs vs) = false.
Proof.
  induction fs as [| l e fs IH | l e fs IH]; intros [| v vs] Hlen H; cbn [field_values length] in Hlen;
    try discriminate Hlen; [ reflexivity | | ]; inversion H; subst;
    cbn [refill has_try_fields]; rewrite IH by (auto; lia); rewrite orb_false_r; assumption.
Qed.

Lemma clean_split_parts : forall e ps build,
  split_parts e = Some (ps, build) ->
  total_size ps < size e /\
  (forall vs, length vs = length ps -> Forall (fun v => has_try v = false) vs ->
              has_try (build vs) = false).
Proof.
  intros e ps build H. destruct e; cbn [split_parts one_part two_parts] in H; try discriminate H;
    unfold one_part, two_parts in H; injection H as <- <-; (split; [ | intros vs Hlen Hvs ]).
  all: lazymatch goal with
       | |- total_size (field_values ?f) < _ => exact (Nat.lt_lt_succ_r _ _ (size_field_values f))
       | |- total_size _ < _ => cbn [total_size size]; lia
       | _ => idtac
       end.
  all: try (cbn [has_try]; apply has_try_refill; assumption).
  all: destruct vs as [| x [| y [| z vs]]]; try discriminate Hlen;
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion H; subst; clear H end;
    cbn [has_try]; repeat match goal with H : has_try _ = false |- _ => rewrite H; clear H end;
    reflexivity.
Qed.

Lemma clean_each_part : forall go fuel,
  (forall av e n, 2 * size e < fuel -> clean_next n -> has_try (go av e n) = false) ->
  forall ps av done k len,
  2 * total_size ps < fuel -> Forall (fun v => has_try v = false) done ->
  length done + length ps = len ->
  (forall av vs, length vs = len -> Forall (fun v => has_try v = false) vs ->
                 has_try (k av vs) = false) ->
  has_try (each_part go ps av done k) = false.
Proof.
  intros go fuel Hgo. induction ps as [| p rest IH]; intros av done k len Hsize Hdone Hlen Hk;
    cbn [each_part].
  { apply Hk; [ cbn [length] in Hlen; lia | exact Hdone ]. }
  cbn [total_size length] in Hsize, Hlen.
  apply Hgo; [ lia | ]. intros av' v Hv.
  assert (Hnext : forall av w, has_try w = false ->
            has_try (each_part go rest av (done ++ w :: nil) k) = false).
  { intros av'' w Hw. apply (IH _ _ _ len); [ lia | apply Forall_app; auto | | exact Hk ].
    rewrite length_app. cbn [length]. lia. }
  destruct (negb (existsb bare rest) || inert v); [ apply Hnext, Hv | ].
  cbn [has_try]. rewrite Hv, has_try_close. cbn [orb]. apply Hnext. reflexivity.
Qed.

Lemma clean_branching : forall av n build,
  clean_next n -> (forall av n, clean_next n -> has_try (build av n) = false) ->
  has_try (branching av n build) = false.
Proof.
  intros av [| j | k] build Hn Hbuild; cbn [branching]; try (apply Hbuild; exact Hn).
  cbn [has_try]. rewrite !has_try_close.
  rewrite (Hn _ _ (eq_refl : has_try (e_fvar_f _) = false)). apply Hbuild. exact I.
Qed.

Section RewriteClean.

  Variable W : wrappers.

  Lemma clean_take : forall result av v n,
    has_try v = false -> clean_next n -> has_try (take W result av v n) = false.
  Proof.
    intros result av v n Hv Hn. unfold take. destruct (W result) as [w [fail ok]].
    cbn [has_try has_try_arms]. rewrite Hv. destruct result; rewrite ?has_try_close;
      cbn [has_try has_try_fields]; rewrite ?has_try_close; cbn [has_try has_try_fields orb];
      rewrite (clean_resume n _ _ Hn (eq_refl : has_try (e_fvar_f _) = false)); reflexivity.
  Qed.

  Lemma clean_rewrite : forall fuel,
    (forall av e, 2 * size e <= fuel -> has_try (visit W fuel av e) = bare e) /\
    (forall av e n, 2 * size e < fuel -> clean_next n -> has_try (go W fuel av e n) = false).
  Proof.
    induction fuel as [| f [IHv IHg]].
    { split; [ intros av e H | intros av e n H ]; destruct e; cbn [size] in H; lia. }
    assert (Hbody : forall av b, 2 * size b < f ->
              has_try (if bare b then go W f av b N_answer else visit W f av b) = false).
    { intros av b Hb. destruct (bare b) eqn:E.
      - apply IHg; [ exact Hb | exact I ].
      - rewrite IHv by lia. exact E. }
    split.
    - intros av e He.
      destruct e; cbn [size] in He; cbn [visit has_try bare]; try reflexivity; unfold under;
        try (rewrite has_try_close; apply Hbody; rewrite size_open; lia);
        rewrite ?has_try_close; rewrite ?IHv by (rewrite ?size_open; lia);
        rewrite ?has_try_open, ?bare_open; try reflexivity.
      + (* letrec *)
        rewrite (proj1 (proj1 (proj2 (marks_close_mut _)) _ 0)).
        rewrite (has_try_map_fields _ (size_fields fs - 1)); [ reflexivity | | ].
        * intros m Hm. apply Hbody. lia.
        * rewrite (proj1 (proj2 open_size_mut)). lia.
      + (* record *)
        apply (has_try_map_fields_bare _ (size_fields fs - 1)); [ intros m Hm; apply IHv; lia | lia ].
      + (* match *)
        f_equal. apply (has_try_map_arms _ _ (size_arms ars - 1)); [ intros m Hm; apply IHv; lia | | lia ].
        intros m Hm. rewrite has_try_close, IHv by (rewrite size_open; lia). apply bare_open.
    - intros av e n He Hn. cbn [go].
      destruct (bare e) eqn:Hb; cbn [negb];
        [ | apply clean_resume; [ exact Hn | rewrite IHv by lia; exact Hb ] ].
      destruct e; try discriminate Hb; cbn [size] in He.
      all: try match goal with
           | |- context [split_parts ?t] =>
               destruct (split_parts t) as [[ps build] | ] eqn:E; [ | discriminate E ];
               destruct (clean_split_parts _ _ _ E) as [Hsize Hbuild]; cbn [size] in Hsize;
               apply (clean_each_part _ f IHg _ _ _ _ (length ps));
                 [ lia | constructor | reflexivity
                 | intros av' vs Hlen Hvs; apply clean_resume; [ exact Hn | apply Hbuild; assumption ] ]
           end.
      + (* let *)
        apply IHg; [ lia | ]. intros av' v Hv. cbn [has_try]. rewrite Hv, has_try_close.
        apply IHg; [ rewrite size_open; lia | exact Hn ].
      + (* letrec *)
        cbn [has_try]. rewrite has_try_close, (proj1 (proj1 (proj2 (marks_close_mut _)) _ 0)).
        rewrite (has_try_map_fields _ (size_fields fs - 1));
          [ apply IHg; [ rewrite size_open; lia | exact Hn ] | | ].
        * intros m Hm. apply Hbody. lia.
        * rewrite (proj1 (proj2 open_size_mut)). lia.
      + (* if *)
        apply IHg; [ lia | ]. intros av' v Hv.
        destruct (bare e2 || bare e3) eqn:E.
        * apply clean_branching; [ exact Hn | ]. intros av'' n' Hn'. cbn [has_try]. rewrite Hv.
          rewrite !IHg by (try exact Hn'; lia). reflexivity.
        * apply clean_resume; [ exact Hn | ]. apply orb_false_iff in E as [E2 E3].
          cbn [has_try]. rewrite Hv, !IHv by lia. rewrite E2, E3. reflexivity.
      + (* match *)
        apply IHg; [ lia | ]. intros av' v Hv.
        destruct (bare_arms ars) eqn:E.
        * apply clean_branching; [ exact Hn | ]. intros av'' n' Hn'. cbn [has_try]. rewrite Hv.
          apply (has_try_map_arms_false _ _ (size_arms ars - 1)); [ | | lia ].
          -- intros m Hm. apply IHg; [ lia | exact Hn' ].
          -- intros m Hm. unfold under. rewrite has_try_close.
             apply IHg; [ rewrite size_open; lia | exact Hn' ].
        * apply clean_resume; [ exact Hn | ]. cbn [has_try]. rewrite Hv. cbn [orb].
          rewrite (has_try_map_arms _ _ (size_arms ars - 1)); [ exact E | | | lia ].
          -- intros m Hm. apply IHv. lia.
          -- intros m Hm. unfold under. rewrite has_try_close, IHv by (rewrite size_open; lia).
             apply bare_open.
      + (* a result's mark *)
        apply IHg; [ lia | ]. intros av' v Hv. apply clean_take; assumption.
      + (* an option's mark *)
        apply IHg; [ lia | ]. intros av' v Hv. apply clean_take; assumption.
  Qed.

  (* Only a mark outside every function is left. *)
  Theorem has_try_untry : forall e, has_try e = true -> has_try (untry W e) = bare e.
  Proof. intros e H. unfold untry. rewrite H. apply clean_rewrite. lia. Qed.

End RewriteClean.
