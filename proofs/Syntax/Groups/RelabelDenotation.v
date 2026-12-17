(* The split group, numbered the way the checker numbers it (phase 8, group
   placement).  `den_group_split` and `den_group_merge` keep the whole group's
   positions as labels: the group of the others `A ++ B` keeps the labels of
   `A` and leaves a gap at the removed member's position `a`, and the inner
   group `[a: v]` is labelled `a`.  The checker numbers the members of each of
   its groups afresh, so the outer group's labels are `0 .. n-2` in order and
   the inner one's is `0`.  The two numberings differ by a permutation of the
   labels in each group, and the body reads both groups by position through
   `bind_group`, so `relabel_letrec_iff` (`Syntax/Groups/RelabelIff.v`) carries
   `typing` across.  The outer map moves the gap to the end (`out_perm`: the
   removed label goes to `n-1`, which no member of the outer group has) and the
   inner one swaps `a` with `0` (`inn_perm`); both are permutations of the
   natural numbers, so the round trip is exact and the equivalence runs both
   ways. *)

From Stdlib Require Import List Lia Arith.
Import ListNotations.
Require Import Metalib.Metatheory.
Require Import Goat.Goat_ott.
Require Import Goat.Calculus.OttLemmas.
Require Import Goat.Calculus.Defs.
Require Import Goat.Soundness.Meta.
Require Import Goat.Soundness.Sound.
Require Import Goat.Completeness.Core.InstanceOrder.
Require Import Goat.Syntax.Groups.Split.
Require Import Goat.Syntax.Groups.Restrict.
Require Import Goat.Syntax.Groups.Body.
Require Import Goat.Syntax.Groups.Rename.
Require Import Goat.Syntax.Groups.Letrec.
Require Import Goat.Syntax.Groups.Denotation.
Require Import Goat.Syntax.Groups.Unrename.
Require Import Goat.Syntax.Groups.Merge.
Require Import Goat.Syntax.Groups.Relabel.
Require Import Goat.Syntax.Groups.RelabelIff.
Require Import Goat.Syntax.Denotation.Denotation.
Open Scope list_scope.

(* ---- the two permutations ---- *)

(* Of the `n` positions of the whole group, the removed one, `a`, goes last
   and each later one moves down by one. *)
Definition out_perm (a n i : nat) : nat :=
  if lt_dec i a then i else if Nat.eq_dec i a then n - 1 else if lt_dec i n then i - 1 else i.

Definition out_inv (a n j : nat) : nat :=
  if lt_dec j a then j else if lt_dec j (n - 1) then j + 1 else if Nat.eq_dec j (n - 1) then a else j.

Definition inn_perm (a i : nat) : nat :=
  if Nat.eq_dec i a then 0 else if Nat.eq_dec i 0 then a else i.

Local Ltac perm_cases :=
  repeat (match goal with
          | |- context [lt_dec ?x ?y] => destruct (lt_dec x y)
          | |- context [Nat.eq_dec ?x ?y] => destruct (Nat.eq_dec x y)
          end; simpl); try lia.

Lemma out_inv_perm : forall a n, a < n -> forall i, out_inv a n (out_perm a n i) = i.
Proof.
  intros a n Han i. unfold out_perm.
  destruct (lt_dec i a); [ | destruct (Nat.eq_dec i a); [ | destruct (lt_dec i n) ] ];
    unfold out_inv; perm_cases.
Qed.

Lemma out_perm_inv : forall a n, a < n -> forall j, out_perm a n (out_inv a n j) = j.
Proof.
  intros a n Han j. unfold out_inv.
  destruct (lt_dec j a); [ | destruct (lt_dec j (n - 1)); [ | destruct (Nat.eq_dec j (n - 1)) ] ];
    unfold out_perm; perm_cases.
Qed.

Lemma inn_perm_inv : forall a i, inn_perm a (inn_perm a i) = i.
Proof.
  intros a i. unfold inn_perm at 2.
  destruct (Nat.eq_dec i a); [ | destruct (Nat.eq_dec i 0) ]; unfold inn_perm; perm_cases.
Qed.

Lemma inn_perm_a : forall a, inn_perm a a = 0.
Proof. intros a. unfold inn_perm. perm_cases. Qed.

(* ---- the shapes the body gives ---- *)

Lemma den_shape : forall names vsA vsB b p,
  Forall lc vsA -> Forall lc vsB -> lc b ->
  (forall v', In v' (vsA ++ vsB) -> forall y,
     index_in y names = Some (length vsA) -> y `notin` fv_exp v') ->
  p `notin` fv_list (vsA ++ vsB) -> p `notin` fv_exp b ->
  po_fields p (open_fields_wrt_exp
    (fs_app (group_fields_from names 0 vsA) (group_fields_from names (S (length vsA)) vsB)) (e_fvar_f p)) /\
  po_exp p (open_exp_wrt_exp (bind_group names b) (e_fvar_f p)).
Proof.
  intros names vsA vsB b p HlA HlB Hb Hnot HpL Hpb. split.
  - apply (proj1 (proj2 (pu_to_po_mut p (length vsA)))).
    unfold open_fields_wrt_exp. rewrite open_fields_app. apply pu_fields_app. split.
    + apply pu_group_fields_from; [ exact HlA | | ].
      * intros v' Hv' Hin. apply HpL. apply (fv_list_in (vsA ++ vsB) v'); [ apply in_or_app; left; exact Hv' | exact Hin ].
      * intros v' Hv' y Hy Hi. exact (Hnot v' (in_or_app _ _ _ (or_introl Hv')) y Hi Hy).
    + apply pu_group_fields_from; [ exact HlB | | ].
      * intros v' Hv' Hin. apply HpL. apply (fv_list_in (vsA ++ vsB) v'); [ apply in_or_app; right; exact Hv' | exact Hin ].
      * intros v' Hv' y Hy Hi. exact (Hnot v' (in_or_app _ _ _ (or_intror Hv')) y Hi Hy).
  - apply po_bind_group; assumption.
Qed.

(* The outer group's name is read only through projections in the inner
   group's body, and the inner group's name in the body once the outer relabelling
   has run. *)
Lemma split_po : forall p p' l e (s : label -> label),
  p' <> p -> p `notin` fv_exp e -> p' `notin` fv_exp e -> p `notin` fv_exp (split_body l e) ->
  po_exp p (open_exp_wrt_exp e (e_fvar_f p)) ->
  po_exp p (open_exp_wrt_exp_rec 1 (e_fvar_f p) (split_body l e)) /\
  po_exp p' (open_exp_wrt_exp (open_exp_wrt_exp_rec 1 (e_fvar_f p) (rlb s 1 (split_body l e))) (e_fvar_f p')).
Proof.
  intros p p' l e s Hne Hp Hp' Hps Hpo.
  pose proof (open_split p p' l e Hp) as Hos.
  assert (Hfv : p' `notin` fv_exp (open_exp_wrt_exp e (e_fvar_f p))) by (apply fv_open_exp; assumption).
  destruct (po_open_body p p' l _ Hpo Hfv Hne) as [Po Po'].
  split.
  - apply (proj1 (po_unopen_mut p p' Hne) _ 0). rewrite Hos. exact Po.
  - unfold open_exp_wrt_exp at 1.
    rewrite (proj1 (open_rlb_mut s p) (split_body l e) 1 Hps).
    rewrite <- (proj1 (rl_open_mut s p p' Hne)), Hos.
    exact (proj1 (po_rl_mut s p p') _ Po').
Qed.

(* ---- the split group, in the two numberings ---- *)

Definition split_group_pos (names : list var) (vsA : list exp) (v : exp) (vsB : list exp) (b : exp) : exp :=
  e_letrec (fs_app (group_fields_from names 0 vsA) (group_fields_from names (S (length vsA)) vsB))
    (e_letrec (fs_cons (length vsA) v fs_nil) (split_body (length vsA) (bind_group names b))).

(* The members of the group of the others, numbered afresh: the labels are
   `0 .. n-2` in order (`fresh_labels`), and the members project them. *)
Definition fresh_outer (names : list var) (vsA vsB : list exp) : fields :=
  lab_fields (out_perm (length vsA) (length vsA + S (length vsB)))
    (rlb_fields (out_perm (length vsA) (length vsA + S (length vsB))) 0
       (fs_app (group_fields_from names 0 vsA) (group_fields_from names (S (length vsA)) vsB))).

(* The checker's numbering of the split group: the outer group as above, the
   inner group's one member labelled `0`. *)
Definition split_group_fresh (names : list var) (vsA : list exp) (v : exp) (vsB : list exp) (b : exp) : exp :=
  e_letrec (fresh_outer names vsA vsB)
    (e_letrec (fs_cons 0 v fs_nil)
       (rlb (inn_perm (length vsA)) 0
          (rlb (out_perm (length vsA) (length vsA + S (length vsB))) 1
             (split_body (length vsA) (bind_group names b))))).

Lemma labels_group_fields_from : forall names vs i,
  fs_labels (group_fields_from names i vs) = seq i (length vs).
Proof.
  intros names vs. induction vs as [|v vs IH]; intros i; simpl; [ reflexivity | ].
  f_equal. apply IH.
Qed.

Lemma map_pred_seq : forall b a, List.map (fun i => i - 1) (seq (S a) b) = seq a b.
Proof.
  induction b as [|b IH]; intros a; simpl; [ reflexivity | ].
  rewrite (IH (S a)). f_equal. lia.
Qed.

(* The outer group's labels are `0 .. n-2`, the numbering the checker gives
   a group of `n-1` members. *)
Lemma fresh_labels : forall names vsA vsB,
  fs_labels (fresh_outer names vsA vsB) = seq 0 (length vsA + length vsB).
Proof.
  intros names vsA vsB. unfold fresh_outer.
  rewrite fs_labels_lab, rlb_fields_labels, fs_labels_app, !labels_group_fields_from, List.map_app.
  rewrite seq_app. f_equal.
  - rewrite (List.map_ext_in _ (fun i => i)).
    + apply List.map_id.
    + intros i Hi. apply in_seq in Hi. unfold out_perm. perm_cases.
  - rewrite (List.map_ext_in _ (fun i => i - 1)).
    + apply map_pred_seq.
    + intros i Hi. apply in_seq in Hi. unfold out_perm. perm_cases.
Qed.

Lemma split_fresh_iff : forall D G names vsA v vsB b T,
  Forall lc vsA -> Forall lc vsB -> lc v -> lc b ->
  (forall v', In v' (vsA ++ vsB) -> forall y,
     index_in y names = Some (length vsA) -> y `notin` fv_exp v') ->
  (typing D G (split_group_pos names vsA v vsB b) T <->
   typing D G (split_group_fresh names vsA v vsB b) T).
Proof.
  intros D G names vsA v vsB b T HlA HlB Hv Hb Hnot.
  unfold split_group_pos, split_group_fresh, fresh_outer.
  set (a := length vsA).
  set (n := length vsA + S (length vsB)).
  assert (Han : a < n) by (unfold a, n; lia).
  set (FS := fs_app (group_fields_from names 0 vsA) (group_fields_from names (S a) vsB)).
  set (E := bind_group names b).
  set (B' := split_body a E).
  set (so := out_perm a n). set (st := out_inv a n). set (si := inn_perm a).
  set (Lf := fv_list (vsA ++ vsB) `union` fv_exp b `union` fv_exp v `union` fv_exp E `union` fv_exp B').
  assert (Hbo : rlb so 0 (e_letrec (fs_cons a v fs_nil) B') = e_letrec (fs_cons a v fs_nil) (rlb so 1 B'))
    by (simpl; rewrite (rlb_lc so v 1 Hv); reflexivity).
  assert (Hout : typing D G (e_letrec FS (e_letrec (fs_cons a v fs_nil) B')) T <->
                 typing D G (e_letrec (lab_fields so (rlb_fields so 0 FS))
                               (e_letrec (fs_cons a v fs_nil) (rlb so 1 B'))) T).
  { rewrite <- Hbo.
    apply (relabel_letrec_iff D G FS (e_letrec (fs_cons a v fs_nil) B') T so st Lf
             (out_inv_perm a n Han) (out_perm_inv a n Han)).
    intros p Hp.
    destruct (atom_fresh (Lf `union` {{p}})) as [p' Hp'].
    assert (HpL : p `notin` fv_list (vsA ++ vsB)) by (clear -Hp; fsetdec).
    assert (Hpb : p `notin` fv_exp b) by (clear -Hp; fsetdec).
    assert (Hpv : p `notin` fv_exp v) by (clear -Hp; fsetdec).
    assert (HpE : p `notin` fv_exp E) by (clear -Hp; fsetdec).
    assert (HpB : p `notin` fv_exp B') by (clear -Hp; fsetdec).
    assert (HpE' : p' `notin` fv_exp E) by (clear -Hp'; fsetdec).
    assert (Hne : p' <> p) by (clear -Hp'; fsetdec).
    destruct (den_shape names vsA vsB b p HlA HlB Hb Hnot HpL Hpb) as [Pf Pe].
    split; [ exact Pf | ].
    rewrite (open_letrec_one a v B' p Hv).
    simpl. split; [ split; [ apply po_notin; exact Hpv | exact I ] | ].
    exact (proj1 (split_po p p' a E so Hne HpE HpE' HpB Pe)). }
  assert (Hin : forall p, p `notin` Lf -> forall G2 T2,
    typing D G2 (open_exp_wrt_exp (e_letrec (fs_cons a v fs_nil) (rlb so 1 B')) (e_fvar_f p)) T2 <->
    typing D G2 (open_exp_wrt_exp (e_letrec (fs_cons 0 v fs_nil) (rlb si 0 (rlb so 1 B'))) (e_fvar_f p)) T2).
  { intros p Hp G2 T2.
    destruct (atom_fresh (Lf `union` {{p}})) as [p' Hp'].
    rewrite (open_letrec_one a v _ p Hv), (open_letrec_one 0 v _ p Hv).
    assert (Hpv : p `notin` fv_exp v) by (clear -Hp; fsetdec).
    assert (HpE : p `notin` fv_exp E) by (clear -Hp; fsetdec).
    assert (HpB : p `notin` fv_exp B') by (clear -Hp; fsetdec).
    assert (HpE' : p' `notin` fv_exp E) by (clear -Hp'; fsetdec).
    assert (Hne : p' <> p) by (clear -Hp'; fsetdec).
    destruct (den_shape names vsA vsB b p HlA HlB Hb Hnot ltac:(clear -Hp; fsetdec) ltac:(clear -Hp; fsetdec))
      as [_ Pe].
    pose proof (relabel_letrec_iff D G2 (fs_cons a v fs_nil)
                  (open_exp_wrt_exp_rec 1 (e_fvar_f p) (rlb so 1 B')) T2 si si
                  (Lf `union` {{p}}) (inn_perm_inv a) (inn_perm_inv a)) as Hi.
    cbn [lab_fields rlb_fields] in Hi.
    rewrite (rlb_lc si v 0 Hv), (rlb_open_gt si p _ 0 1 ltac:(lia)) in Hi.
    replace (si a) with 0 in Hi by (symmetry; apply inn_perm_a).
    apply Hi. intros q Hq.
    assert (Hqv : q `notin` fv_exp v) by (clear -Hq; fsetdec).
    assert (HqE : q `notin` fv_exp E) by (clear -Hq; fsetdec).
    assert (Hqp : q <> p) by (clear -Hq; fsetdec).
    split.
    - rewrite (open_fields_one a v q Hv). simpl. split; [ apply po_notin; exact Hqv | exact I ].
    - exact (proj2 (split_po p q a E so Hqp HpE HqE HpB Pe)). }
  split.
  - intros H. apply Hout in H.
    exact (letrec_body_map D G _ _ _ T Lf (fun p Hp G2 T2 => proj1 (Hin p Hp G2 T2)) H).
  - intros H. apply Hout.
    exact (letrec_body_map D G _ _ _ T Lf (fun p Hp G2 T2 => proj2 (Hin p Hp G2 T2)) H).
Qed.

(* ---- the results for `Den`'s own term ---- *)

(* `den_group_split` with the checker's numbering: `wrap_group` over the whole
   group types at `T` only if the group of the others, around the group of `v`
   alone, numbered afresh, does. *)
Theorem den_group_split_fresh : forall D Sp G xsA x xsB vsA v vsB b T,
  supp_ok D Sp -> uniq G ->
  Forall lc vsA -> Forall lc vsB -> lc v -> lc b ->
  (forall y, y `in` fv_exp v -> index_in y (xsA ++ x :: xsB) = None) ->
  (forall v', In v' (vsA ++ vsB) -> forall y,
     index_in y (xsA ++ x :: xsB) = Some (length vsA) -> y `notin` fv_exp v') ->
  typing D G (wrap_group (xsA ++ x :: xsB) (vsA ++ v :: vsB) b) T ->
  typing D G (split_group_fresh (xsA ++ x :: xsB) vsA v vsB b) T.
Proof.
  intros D Sp G xsA x xsB vsA v vsB b T HS Hu HlA HlB Hv Hb Hfree Hnot H.
  apply (proj1 (split_fresh_iff D G (xsA ++ x :: xsB) vsA v vsB b T HlA HlB Hv Hb Hnot)).
  exact (den_group_split D Sp G xsA x xsB vsA v vsB b T HS Hu HlA HlB Hv Hb Hfree Hnot H).
Qed.

(* `den_group_merge` with the checker's numbering. *)
Theorem den_group_merge_fresh : forall D Sp G xsA x xsB vsA v vsB b T,
  supp_ok D Sp -> uniq G ->
  Forall lc vsA -> Forall lc vsB -> lc v -> lc b ->
  (forall y, y `in` fv_exp v -> index_in y (xsA ++ x :: xsB) = None) ->
  (forall v', In v' (vsA ++ vsB) -> forall y,
     index_in y (xsA ++ x :: xsB) = Some (length vsA) -> y `notin` fv_exp v') ->
  split_rows_apart D G (group_fields_from (xsA ++ x :: xsB) 0 vsA)
    (group_fields_from (xsA ++ x :: xsB) (S (length vsA)) vsB) (length vsA) v ->
  typing D G (split_group_fresh (xsA ++ x :: xsB) vsA v vsB b) T ->
  typing D G (wrap_group (xsA ++ x :: xsB) (vsA ++ v :: vsB) b) T.
Proof.
  intros D Sp G xsA x xsB vsA v vsB b T HS Hu HlA HlB Hv Hb Hfree Hnot Hap H.
  apply (den_group_merge D Sp G xsA x xsB vsA v vsB b T HS Hu HlA HlB Hv Hb Hfree Hnot Hap).
  exact (proj2 (split_fresh_iff D G (xsA ++ x :: xsB) vsA v vsB b T HlA HlB Hv Hb Hnot) H).
Qed.
